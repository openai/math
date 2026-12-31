module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormEdge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Grouping
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ManyTwist

/-!
Evaluation meaning of the sector shifts used in a frame.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open ArithmeticIntersections Arith

variable {R : Arith} {P : R.G} {u : R.Place} {L M N : Form P}

@[expose] public def Faint (e : u.Eval) (L M : Form P) : Prop :=
  L ≤ M ∧ ∀ X, L.Edge M X → u.IsLocal X ∧ e.len X = 0

variable {e : u.Eval}

private theorem Faint.trans' (h : Faint e L M) (k : Faint e M N) : Faint e L N := by
  refine ⟨h.1.trans k.1, fun X ed => ?_⟩
  obtain ⟨V,a,b⟩ := ed.split h.1 k.1
  obtain ⟨a₁,a₂⟩ := h.2 _ a
  obtain ⟨b₁,b₂⟩ := k.2 _ b
  have hx := a₁.of_exact b₁ V.short.exact
  refine ⟨hx,?_⟩
  rw [e.len_exact hx V.short, a₂,b₂,add_zero]

private theorem edge_shift (v : R.Place) (L : Form P) {t : ℝ} (ht : 0 ≤ t) :
    L.Edge (L.shift v t) (v.reduce 0 t L.rep.obj) := by
  have h := (Place.Lat.Edge.scalar v 0 t L.rep).form
  simpa [min_eq_left ht] using h

private theorem faint_zero : Faint e L L := by
  have he := edge_shift u L (t := 0) le_rfl
  rw [Form.shift_zero] at he
  refine ⟨le_rfl,fun X ed => ?_⟩
  obtain ⟨i⟩ := ed.unique he
  refine ⟨(u.isLocal_reduce ..).of_iso i, ?_⟩
  rw [e.isState.iso i, e.len_reduce]
  simp [width]

variable [GroupingEval R] {ι : Type} {v : ι → R.Place}

private theorem faint_fin (g : u.Groups v) (s : Finset ι)
    {x : ι → ℝ} (h : 0 ≤ x) (k : ∀ i, e.Picks (v i) → x i = 0) :
    Faint e L ((∑ i ∈ s, (v i).path (x i)) +ᵥ L) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,zero_vadd]; exact faint_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_vadd]
    apply ih.trans'
    change Faint _ _ (Form.shift _ (v i) (x i))
    by_cases hp : e.Picks (v i)
    · rw [k i hp,Form.shift_zero]; exact faint_zero
    have he := edge_shift (v i) ((∑ j ∈ s, (v j).path (x j)) +ᵥ L) (h i)
    refine ⟨he.le,fun X ed => ?_⟩
    have hx := ((v i).isLocal_reduce ..).of_iso (ed.unique he).some
    exact ⟨(g.sector i).under.isLocal hx,(g.sector i).eval.len_eq_zero hp hx⟩

variable [Finite ι]

private theorem faint_pair (g : u.Groups v) {i : ι} (p : e.Picks (v i))
    {x y : ι → ℝ} (h : x ≤ y) (k : x i = y i) :
    Faint e (manyPath v x +ᵥ L) (manyPath v y +ᵥ L) := by
  let := Fintype.ofFinite ι
  rw [← sub_add_cancel y x,_root_.map_add,add_vadd,manyPath_apply v (y-x)]
  apply faint_fin g _ (sub_nonneg.mpr h)
  intro j q
  rw [(g.unique_pick e).unique q p,Pi.sub_apply,k,sub_self]

omit [GroupingEval R] in
public theorem shift_group (g : u.Groups v) (L : Form P) (a : ℝ) :
    L.shift u a = manyPath v (fun _ => a) +ᵥ L := by
  let := Fintype.ofFinite ι
  rw [Form.shift, ← manyTwist_form, manyTwist_apply, ← g.twist a]
  rfl

omit [GroupingEval R] in
public theorem mono_sector_shift (v : ι → R.Place) (L : Form P) :
    Monotone fun x => manyPath v x +ᵥ L :=
  fun _ _ h => Form.vadd_mono (manyPath_mono _ h) le_rfl

/-- At an evaluation picking the sector i, simultaneous shift agrees
locally, mod length zero, with shifting at the whole place by the
amount for i. -/
public theorem same_sector_shift (g : u.Groups v) {i : ι} (p : e.Picks (v i))
    (L : Form P) (x : ι → ℝ) :
    let N := manyPath v (x ⊔ fun _ => x i) +ᵥ L
    Faint e (manyPath v x +ᵥ L) N ∧ Faint e (L.shift u (x i)) N := by
  let z : ι → ℝ := fun _ => x i
  have k : (x ⊔ z) i = x i := max_self _
  rw [shift_group g]
  exact ⟨faint_pair g p le_sup_left k.symm, faint_pair g p le_sup_right k.symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
