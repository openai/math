module

import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Pencil
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Cut

/-!
# A joint rigidity certificate for cohomology
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open CategoryTheory.Langlands

open scoped Ac Topology ENNReal
open Arrow Prolongation Filter

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {V : Ac.{0}} [Abel V] [Tensor V]
  {i : TFun H V} {t : CohomTape H} {c : Cohom i t}

/-- A complex endomorphism respecting radices, zero on horizontal lift,
induces zero on both cohomology functors. -/
theorem PencilCertificate.pinned_complex (h : c.PencilCertificate)
    (η : ∀ w, AT (c.Γ w) (c.Γ w))
    (rad : ∀ p ⦃u v⦄, u ≤ v → ∀ X, (c.rad p u v).app X ≫ₐ (η v).app X =
      (η u).app X ≫ₐ (c.rad p u v).app X)
    (lift : ∀ ⦃w⦄ (hw : 0 < w) A,
      c.lift hw A ≫ₐ src.map ((η w).app (i A)) = 0) (w X) :
    ker.map ((η w).app X) = 0 ∧ coker.map ((η w).app X) = 0 := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  let q : Nat.Primes := ⟨3,Nat.prime_three⟩
  have pq : p ≠ q := fun e => (by decide : (2 : ℕ) ≠ 3) (congrArg Subtype.val e)
  have l : ∀ u X, ker.map ((η u).app X) = 0 := by
    refine h.pinned pq (fun u => (η u).post ker) ?_ ?_
    · intro u v huv r _ X
      simp only [rad0,AT.post_app, ← ker.map_seq, rad _ huv]
    · intro u hu A
      apply (h.good.read hu A).hom_epic.cancel.mp
      apply (inc_monic _).cancel.mp
      rw [Mor.seq_zero,Mor.zero_seq,AT.post_app,Mor.seq_assoc,
        ker_map_inc,← Mor.seq_assoc,Good.read_inc,lift]
  refine ⟨l w X, ?_⟩
  let d := coker.map ((η w).app X)
  have zero {u} (hu : 0 ≤ u) : boundary (h.koszul pq) w X hu ≫ₐ d = 0 := by
    suffices boundary (h.koszul pq) w X hu ≫ₐ d = ker.map ((η (w+2*u)).app X) ≫ₐ boundary (h.koszul pq) w X hu by
      rw [this,l,Mor.zero_seq]
    refine δ_natural _ _ _ (bip.map ((η (w+u)).app X)
      ((η (w+u)).app X)) _ ?_ ?_
    · apply bip.ext_in <;> simp [rad _ (le_add_of_nonneg_right hu)]
    · apply bip.ext_out <;> simp [rad _ (by linarith : w+u ≤ w+2*u)]
  apply (Prolongation.faithful H).rk_eq_zero.mp
  rw [Length.rk_eq_quot_ker]
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) bot_le
  obtain ⟨u,hu,a⟩ := ((eventually_ge_atTop 0).and ((h.computes pq).dense w X ε hε)).exists
  exact ((length H).quot_anti (Mor.range_le_ker_iff.mpr (zero hu))).trans (a hu).le
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
