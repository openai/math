module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.Cut
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Law

/-!
# The penultimate edge of a path

Apply the edge cutting lemma to paths: meet the path with its endpoint
bit; this gives the same rank as using a fresh row in this bit alone.
The interface just asks for a word avoiding certain vertices as the
prefix of the path.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Coda

open NumberTheory.Langlands

open Mosaic MeasureTheory Probability.Langlands.GridSpectrum Set Function

variable {r : Word → ℝ} {μ : Measure Pattern}

/-- Split the row endpoint (row pair `i`, `i'`) in the path comparison.
Last two edges: `b` to `k` to `j`. -/
public theorem edge_sever (law : ArrayLaw r μ) (cut : EdgeCut μ)
    {i i' k j b : ℕ}
    (hii : i ≠ i') (hik : i ≠ k) (hik' : i' ≠ k) (hjb : j ≠ b)
    (w : Word) (fresh : ∀ e ∈ w.inks, e.1 ≠ i' ∧ e.1 ≠ k ∧ e.2 ≠ j) :
    let p : Word := .inf (.inf w (.var (k, b))) (.var (k, j))
    r (.inf (.var (i, j)) p) = r (.inf (.var (i', j)) p) := by
  intro p

  -- Place i,i' as the extras. All remaining vertices on the left,
  -- except for k,j on the right.
  let rows (u : ℕ) : (ℕ × ℕ) ⊕ Bool :=
    if u = i then .inr false else if u = i' then .inr true else
      .inl ((if u = k then 1 else 0), u)
  let cols (v : ℕ) : ℕ × ℕ := ((if v = j then 1 else 0), v)
  let endpoint (q : Bool) := cond q i' i
  have hr : LeftInverse (Sum.elim Prod.snd endpoint) rows := by
    intro u
    unfold rows
    split
    · subst u; rfl
    split
    · subst u; rfl
    · rfl
  have hc : LeftInverse Prod.snd cols := fun _ => rfl
  let t : Test := ⟨⟨_, Encodable.encode_injective⟩, ⟨_, Encodable.encode_injective⟩⟩
  let z := Mosaic.read (t.row ∘ rows) (t.col ∘ cols)
  have mp : MeasurePreserving z μ μ := law.exchange _ _
    (t.row.injective.comp hr.injective) (t.col.injective.comp hc.injective)

  -- Read all but the penultimate edge from the halves.
  let left (x : Extra × Extra) : Pattern :=
    fun u v => x.1 (if u = i then none else some u) v
  let S : Set (Extra × Extra) := {x | x.2 none j = true} ∩
    left ⁻¹' w.eval light ∩ {x | x.2 (some k) j = true}
  have ms : MeasurableSet S := by
    have ml : Measurable left := by unfold left; fun_prop
    exact ((measurableSet_eq_fun (by fun_prop) measurable_const).inter
      (ml (word_clopen w).1.measurableSet)).inter
        (measurableSet_eq_fun (by fun_prop) measurable_const)
  let edge := {x : Pattern | x (t.row (.inl (1, k))) (t.col (0, b)) = true}
  have read (q : Bool) :
      r (.inf (.var (endpoint q, j)) p) = μ.real (halves t q ⁻¹' S ∩ edge) := by
    rw [← law.word, ← mp.measureReal_preimage
      (word_clopen _).1.measurableSet.nullMeasurableSet]
    apply congrArg
    have stem :
        z ⁻¹' w.eval light = halves t q ⁻¹' (left ⁻¹' w.eval light) := by
      rw [← preimage_comp, Grid.Expr.preimage, Grid.Expr.preimage]
      refine w.eval_congr_inks ?_
      rintro ⟨u, v⟩ he
      obtain ⟨hu, hu', hv⟩ : u ≠ i' ∧ u ≠ k ∧ v ≠ j := fresh _ he
      change {x : Pattern | x (t.row (rows u)) (t.col (cols v)) = true} =
        {x | t.extra 0 false x (if u = i then none else some u) v = true}
      simp only [rows, cols, ite_eq_right hu, ite_eq_right hu', ite_eq_right hv]
      split <;> rfl
    have row1 : rows (endpoint q) = .inr q := by
      cases q <;> simp [rows, endpoint, hii.symm]
    have row2 : rows k = .inl (1, k) := by simp [rows, hik.symm, hik'.symm]
    have e (u v : ℕ) : z ⁻¹' light (u, v) = light (t.row (rows u), t.col (cols v)) := rfl
    change z ⁻¹' (light _ ∩ (w.eval light ∩ light _ ∩ light _)) = _
    simp only [S, preimage_inter, stem, e, row1, row2, cols, ite_eq_left, ite_eq_right hjb.symm]
    rw [← inter_assoc, ← inter_assoc, inter_right_comm]
    rfl
  exact (read false).trans ((cut t k b S ms).trans (read true).symm)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Coda
