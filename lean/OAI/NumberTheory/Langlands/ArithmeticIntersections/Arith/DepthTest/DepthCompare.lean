module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DepthTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Isogeny.IsogenyBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Comparing depths by tensoring
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

namespace DepthTest

variable {R : Arith} (d : R.DepthTest)

/-- `u` shallower than `v`. -/
def Compare (u v : R.Isogeny) : Prop :=
  d.holds (u.tgt.tensor v.src) (u.src.tensor v.tgt) (u.inv ⊗ₐ v.hom) 0

structure Spectator : Prop where
  lower : ∀ {u r}, d.Lower u r → ∀ A, d.Lower (u.withRight A) r
  upper : ∀ {u r}, 0 ≤ r → d.Upper u r → ∀ A, d.Upper (u.withRight A) r
  of_lower : ∀ {u r} {A : R.Bundle}, 0 < A.rank → d.Lower (u.withRight A) r → d.Lower u r
  of_upper : ∀ {u r} {A : R.Bundle}, 0 ≤ r → 0 < A.rank → d.Upper (u.withRight A) r → d.Upper u r

namespace Basic

variable {d} (h : d.Basic) {u v : R.Isogeny} {r s : ℝ}
include h

theorem lower_zero (u : R.Isogeny) : d.Lower u 0 := h.integral u.integral

theorem lower_mono (hu : d.Lower u r) (hle : s ≤ r) : d.Lower u s :=
  h.mono hu hle

theorem upper_mono (hu : d.Upper u r) (hle : r ≤ s) : d.Upper u s :=
  h.mono hu (neg_le_neg hle)

theorem compare_of_integral (huv : u.Compare v) : d.Compare u v :=
  h.integral ((u.compare_iff v).mp huv)

theorem compare_of_bounds (hT : d.Tensor) (hu : d.Upper u r) (hv : d.Lower v s)
    (hrs : r ≤ s) : d.Compare u v :=
  h.mono (hT.tensor hu hv) (by rw [add_comm]; exact sub_nonneg.mpr hrs)

theorem flipTensor {A B C D : R.Bundle} {f : Mor A.gen B.gen} {g : Mor C.gen D.gen}
    (hfg : d.holds (A.tensor C) (B.tensor D) (f ⊗ₐ g) r) :
    d.holds (C.tensor A) (D.tensor B) (g ⊗ₐ f) r := by
  have := h.seq (h.integral ⟨_, A.map_tBraid_inv C⟩)
    (h.seq hfg (h.integral ⟨_, B.map_tBraid_hom D⟩))
  rwa [tBraid_nat, IsoA.inv_hom_seq, add_zero, zero_add] at this

theorem lower_of_compare (hs : d.Spectator) (pos : 0 < u.rank) (huv : d.Compare u v)
    (hu : d.Lower u r) : d.Lower v r := by
  apply hs.of_lower pos
  have k := hs.lower hu v.tgt
  rw [Lower, Isogeny.withRight_hom] at k ⊢
  have k := h.seq huv k
  rw [tMap_seq_tMap, u.inv_hom, Mor.seq_aid, zero_add] at k
  exact h.flipTensor k

theorem upper_of_compare (hs : d.Spectator) (pos : 0 < v.rank) (huv : d.Compare u v)
    (hr : 0 ≤ r) (hv : d.Upper v r) : d.Upper u r := by
  apply hs.of_upper hr pos
  have k := hs.upper hr hv u.tgt
  rw [Upper, Isogeny.withRight_inv] at k ⊢
  change d.holds (v.tgt.tensor u.tgt) (v.src.tensor u.tgt) _ _ at k
  have k := h.seq (h.flipTensor k) huv
  rw [tMap_seq_tMap, v.inv_hom, Mor.aid_seq, add_zero] at k
  exact k

end Basic
end DepthTest
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
