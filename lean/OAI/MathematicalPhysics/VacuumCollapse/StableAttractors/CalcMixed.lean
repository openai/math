module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Mixed derivatives on a product

`pds_lr`, `pds_rl` compare joint with iterated derivatives;
`pds_mixed` commutes the two. See also `Calc.Parts` (first-order rules),
`pds_perm`, `CAt.pds_joint` (TapeFacts).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology
open scoped FastAdditive

variable {E F D ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [axE : Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [axD : Axes D κ]
  {n : ℕ}
  {H : E × D → F} {x : E} {y : D} {m : ℕ}

theorem sliceL_eq (h : CAt n H (x, y)) (w : List ι) (hw : w.length ≤ n) :
    (fun z => pds w (fun e => H (e, z)) x) =ᶠ[𝓝 y]
      (fun z => pds (w.map Sum.inl) H (x, z)) := by
  have ht : Tendsto (fun z => (x, z)) (𝓝 y) (𝓝 (x, y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (ht.eventually h.ev_nat).mono fun _ h => pds_left w (h.lower (Nat.cast_le.mpr hw))

theorem sliceR_eq (h : CAt n H (x, y)) (v : List κ) (hv : v.length ≤ n) :
    (fun z => pds v (fun d => H (z, d)) y) =ᶠ[𝓝 x]
      (fun z => pds (v.map Sum.inr) H (z, y)) := by
  have ht : Tendsto (fun z => (z, y)) (𝓝 x) (𝓝 (x, y)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (ht.eventually h.ev_nat).mono fun _ h => pds_right v (h.lower (Nat.cast_le.mpr hv))

include axD in
theorem CAt.sliceL (h : CAt n H (x, y)) (w : List ι) (hw : m + w.length ≤ n) :
    CAt m (fun z => StableAttractors.pds w (fun e => H (e, z)) x) y :=
  ((h.pds (w.map Sum.inl) (l := m) (by simpa [← Nat.cast_add])).chain
    (f := fun z => (x, z)) (by unfold CAt; fun_prop)).congr_of_eventuallyEq
      (sliceL_eq h w (by omega))

include axE in
theorem CAt.sliceR (h : CAt n H (x, y)) (v : List κ) (hv : m + v.length ≤ n) :
    CAt m (fun z => StableAttractors.pds v (fun d => H (z, d)) y) x :=
  ((h.pds (v.map Sum.inr) (l := m) (by simpa [← Nat.cast_add])).chain
    (f := fun z => (z, y)) (by unfold CAt; fun_prop)).congr_of_eventuallyEq
      (sliceR_eq h v (by omega))

theorem pds_lr (w : List ι) (v : List κ) (h : CAt ↑(w.length + v.length) H (x, y)) :
    pds (w.map Sum.inl ++ v.map Sum.inr) H (x, y) =
      pds w (fun z => pds v (fun d => H (z, d)) y) x := by
  rw [pds_congr _ (sliceR_eq h v (by simp)), pds_append, pds_left _ (h.pds _ (by simp))]

theorem pds_rl (v : List κ) (w : List ι) (h : CAt ↑(v.length + w.length) H (x, y)) :
    pds (v.map Sum.inr ++ w.map Sum.inl) H (x, y) =
      pds v (fun z => pds w (fun e => H (e, z)) x) y := by
  rw [pds_congr _ (sliceL_eq h w (by simp)), pds_append, pds_right _ (h.pds _ (by simp))]

theorem pds_mixed (h : CAt n H (x, y)) (w : List ι) (v : List κ)
    (hw : w.length + v.length ≤ n) :
    pds v (fun z => pds w (fun e => H (e, z)) x) y =
      pds w (fun z => pds v (fun d => H (z, d)) y) x := by
  have hv : v.length + w.length ≤ n := by rwa [add_comm]
  rw [← pds_lr w v (h.lower (Nat.cast_le.mpr hw)), ← pds_rl v w (h.lower (Nat.cast_le.mpr hv))]
  exact pds_perm List.perm_append_comm (h.lower (by simpa [← Nat.cast_add]))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
