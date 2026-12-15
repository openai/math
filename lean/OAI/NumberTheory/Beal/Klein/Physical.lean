module

public import OAI.NumberTheory.Beal.Klein.Theory
import OAI.NumberTheory.Beal.Klein.PhysicalFrames
import OAI.NumberTheory.Beal.Klein.PhysicalCovariance
import OAI.NumberTheory.Beal.Klein.PhysicalBounds
import OAI.NumberTheory.Beal.Klein.Lattice
import OAI.NumberTheory.Beal.Klein.Map

/-!
# Theory of the physical Klein model

-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein

open Phys

private lemma integral_j {L : Mat ℝ} {A : Form ℤ} {v}
    (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v)
    (hq : IsZ (q v)) (hh : IsZ (h v)) (ht : IsZ (t v)) : IsZ (j v) := by
  obtain ⟨q',hq⟩ := hq
  obtain ⟨h',hh⟩ := hh
  obtain ⟨t',ht⟩ := ht
  obtain ⟨hk,_,hl⟩ := frameQ vol m hv
  obtain ⟨n,d,hd,hn⟩ := InQ.vol (X := ⟨v,k v,l v⟩) ⟨hv.inQ,hk,hl⟩ vol
  change j v * (d : ℝ) = n at hn
  have dvd : d ∣ n := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    use InvData.rhs q' h' t'
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_pow, ← hn, mul_pow, syzygy, Int.cast_mul, Int.cast_pow,
      (IsMap.intCast ℝ).rhs, hq, hh, ht, mul_comm]
  obtain ⟨z,rfl⟩ := dvd
  refine ⟨z,mul_right_cancel₀ (Int.cast_ne_zero.mpr hd) ?_⟩
  rw [hn, Int.cast_mul, mul_comm]

public theorem physicalTheory : PhysicalTheory where
  syzygy := syzygy
  hom := hom
  upper := upper
  lower := lower
  mainVol := mainVol
  sideVol := sideVol
  mainModel := mainModel
  sideModel := sideModel
  eval _ := eval_model
  changeModel := changeModel
  frameQ := frameQ
  integral_j := integral_j

end OAI.NumberTheory.Beal.Klein
