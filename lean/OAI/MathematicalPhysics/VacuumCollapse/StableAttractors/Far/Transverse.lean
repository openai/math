module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Triples
import Mathlib.Algebra.Module.Submodule.Union
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries

/-! # Simultaneous transversality by two shears

Make the columns of each `B` independent. Column one nonzero. Choose
the first link for column two and then second link for column three. At
each step (`choose_link`) want A U⁻¹ v independent of previous columns,
simultaneously across a finite family. Take U a shear. Since last
component of v is nonzero and A invertible, this column (up to scale)
is invertible linear in homogeneous shear parameters (`W_mul`). Thus
only need to avoid finitely many proper subspaces.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Transverse

set_option autoImplicit false

open scoped Entries

/-- Upper triangular shear, with homogeneous shear parameters. -/
private def shear (w : X 3) : Mat 3 :=
  ![![1, 0, -w 0 / w 2], ![0, 1, -w 1 / w 2], ![0, 0, 1]]

private def W (v : X 3) : Mat 3 :=
  ![![v 2, 0, v 0], ![0, v 2, v 1], ![0, 0, v 2]]

private lemma shear_det (w) : (shear w).det = 1 := by
  entries (defs := [shear])

private lemma W_mul (w v : X 3) (hw : w 2 ≠ 0) :
    (W v).mv w = w 2 • (shear w).inv.mv v := by
  rw [← Mat.mv_smul]
  have e : (shear w).mv ((W v).mv w) = w 2 • v := by
    entries (defs := [shear, W]) [hw]
  rw [← e, Mat.inv_mv_mv ((shear_det _).trans_ne one_ne_zero)]

private lemma W_det (v : X 3) (hv : v 2 ≠ 0) : (W v).det ≠ 0 := by
  have e : (W v).det = v 2 ^ 3 := by entries (defs := [W])
  exact e.trans_ne (pow_ne_zero _ hv)

private lemma proper {n : ℕ} (hn : n < 3) (x : Fin n → X 3) :
    Submodule.span ℝ (Set.range x) ≠ ⊤ := by
  have h := finrank_range_le_card (R := ℝ) x
  intro e
  rw [Set.finrank, e, finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at h
  exact hn.not_ge h

/-- Add a new column of the form A U⁻¹ v. -/
private lemma choose_link {ι : Type*} [Finite ι] {n : ℕ} (hn : n < 3)
    (A : ι → Mat 3) (v : ι → X 3)
    {x : ι → Fin n → X 3} (hx : ∀ i, LinearIndependent ℝ (x i))
    (ha : ∀ i, (A i).det ≠ 0) (hv : ∀ i, v i 2 ≠ 0) :
    ∃ U : Mat 3, (U 2 = Mat.one 3 2 ∧ U.det = 1) ∧
      ∀ i, LinearIndependent ℝ (Fin.snoc (x i) ((A i).mv (U.inv.mv (v i)))) := by
  let M i := (A i).mm (W (v i))
  let bad : Option ι → Submodule ℝ (X 3)
    | none => LinearMap.ker (LinearMap.proj 2)
    | some i => (Submodule.span ℝ (Set.range (x i))).comap (M i).clm.toLinearMap
  have hbad : ∀ j, bad j ≠ ⊤ := by
    rintro (_ | i) e
    · have h : (fun _ => 1) ∈ bad none := by rw [e]; trivial
      exact one_ne_zero (h : (1 : ℝ) = 0)
    · have hm : (M i).det ≠ 0 := by
        rw [Mat.det_mm]
        exact mul_ne_zero (ha i) (W_det _ (hv i))
      apply proper hn (x i)
      have surj : Function.Surjective (M i).clm.toLinearMap := Mat.mv_surjective hm
      apply Submodule.comap_injective_of_surjective surj
      rw [Submodule.comap_top]
      exact e
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  have hw₂ : w 2 ≠ 0 := hw none
  refine ⟨shear w, ⟨?_, shear_det w⟩, fun i =>
    linearIndependent_finSnoc.mpr ⟨hx i, ?_⟩⟩
  · funext j; fin_cases j <;> rfl
  intro he
  apply hw (some i)
  change ((A i).mm (W (v i))).mv w ∈ Submodule.span ℝ (Set.range (x i))
  rw [Mat.mm_mv, W_mul w _ hw₂, Mat.mv_smul]
  exact Submodule.smul_mem _ _ he

theorem exists_transv (s : Finset Step) (hok : ∀ p ∈ s, p.Ok) :
    ∃ U V : Mat 3, (U 2 = Mat.one 3 2 ∧ U.det = 1) ∧
      (V 2 = Mat.one 3 2 ∧ V.det = 1) ∧
      ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, ∀ pq qr : Tx, pq.A = U → qr.A = V →
        Triple.det ⟨p, q, r, pq, qr⟩ ≠ 0 := by
  let I := s × s × s
  let p (i : I) : Step := i.1.val
  let q (i : I) : Step := i.2.1.val
  let r (i : I) : Step := i.2.2.val
  have hp (i) : (p i).Ok := hok _ i.1.prop
  have hq (i) : (q i).Ok := hok _ i.2.1.prop
  have hr (i) : (r i).Ok := hok _ i.2.2.prop
  let x i (_ : Fin 1) := (p i).v
  have hx : ∀ i, LinearIndependent ℝ (x i) := fun i =>
    linearIndependent_unique_iff.mpr fun e => (hp i).v_last_ne (congrFun e 2)
  obtain ⟨U, hU, hy⟩ := choose_link (by decide) (fun i => (p i).A) (fun i => (q i).v) hx
    (fun i => (hp i).A_det_ne) (fun i => (hq i).v_last_ne)
  let A i := ((p i).A.mm U.inv).mm (q i).A
  obtain ⟨V, hV, hz⟩ := choose_link (by decide) A (fun i => (r i).v) hy (fun i => by
      rw [Mat.det_mm, Mat.det_mm, Mat.det_inv, hU.2, inv_one, mul_one]
      exact mul_ne_zero (hp i).A_det_ne (hq i).A_det_ne)
    (fun i => (hr i).v_last_ne)
  refine ⟨U, V, hU, hV, ?_⟩
  intro a ha b hb c hc pq qr hpq hqr
  let i : I := (⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩)
  -- Identify columns with the three independent vectors in `hz`.
  simp only [Triple.det, Triple.B, Triple.pqA, Triple.qrA, hpq, hqr, Mat.mm_mv]
  rw [Mat.det, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  have ht := hz i
  simp only [A, Mat.mm_mv] at ht
  refine (congrArg (fun v : Fin 3 → X 3 => LinearIndependent ℝ v) ?_).mp ht
  funext j
  fin_cases j <;> rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Transverse
