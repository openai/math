module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Snow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat.ZHatLift

/-!
# Deep fields and positive Weil elements

A positive Weil element is an arithmetic Frobenius over a finite
extension of Qp with inertia subgroup as small as desired. We use
a finite quotient augmented by the degree modulo a sufficiently
divisible integer.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale

open Hodge Filter Topology

variable {p : Nat.Primes}

private lemma dvd_gen_pow {n d : ℕ} (hn : 0 < n)
    (x : Multiplicative ZHat) (h : ZHat.gen ^ d = x ^ n) :
    n ∣ d := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have e := congrArg (ZHat.evalMul ⟨n,hn⟩) h
  rw [ZHat.evalMul_pow, map_pow] at e
  change (d : ZMod n) = n • _ at e
  rw [e, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Realize `w` as a Frobenius at arbitrary inertia depth. -/
lemma deep (w : WeilP p) (hw : 0 < w.deg)
    {U : Set (Gp p)} (hU : U ∈ 𝓝 1) :
    ∃ K : Base p,
      (∃ g, K.iota g = w.gal) ∧ (localDeg ℚ_[p] K : ℤ) = w.deg ∧
      ∀ g, K.iota g ∈ localInertia ℚ_[p] → K.iota g ∈ U := by
  obtain ⟨d,hd,he⟩ : ∃ d : ℕ, 0 < d ∧ w.deg = (d : ℤ) :=
    ⟨_,by omega, (Int.toNat_of_nonneg hw.le).symm⟩
  have deg : localDegreeMap ℚ_[p] w.gal = ZHat.gen ^ d := by
    rw [w.degree, he, zpow_natCast]
  obtain ⟨O,ho,hopen,h1⟩ := mem_nhds_iff.mp hU
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen h1
  let q := QuotientGroup.mk' N.toSubgroup
  let m := orderOf (q w.gal)
  let n : ℕ+ := ⟨d*m,mul_pos hd (orderOf_pos _)⟩
  let f := q.prod ((ZHat.evalMul n).comp (localDegreeMap ℚ_[p])).toMonoidHom
  have hf : Continuous f := QuotientGroup.continuous_mk.prodMk
    (((ZHat.evalMul n).comp (localDegreeMap ℚ_[p])).continuous)
  let S := (Subgroup.zpowers (f w.gal)).comap f
  have : IsOpen (S : Set (Gp p)) := by
    change IsOpen (f ⁻¹' (Subgroup.zpowers (f w.gal) : Set _))
    exact (isOpen_discrete _).preimage hf
  obtain ⟨K,_,hk⟩ := (base p).exists_range_res S this
  rw [Base.res_base] at hk
  obtain ⟨r,hr⟩ : w.gal ∈ K.iota.range := by rw [hk]; exact Subgroup.mem_zpowers _
  have step (g : GalAbs K) (j : ℕ)
      (hj : localDegreeMap ℚ_[p] (K.iota g) = ZHat.gen ^ j) :
      d ∣ j ∧ (j = 0 → K.iota g ∈ U) := by
    have hg : K.iota g ∈ S := by rw [← hk]; exact ⟨_,rfl⟩
    obtain ⟨a,ha⟩ := Subgroup.mem_zpowers_iff.mp hg
    have h2 := congrArg Prod.snd ha
    change ZHat.evalMul n (localDegreeMap ℚ_[p] w.gal) ^ a =
      ZHat.evalMul n (localDegreeMap ℚ_[p] (K.iota g)) at h2
    rw [deg, hj, ZHat.evalMul_pow, ZHat.evalMul_pow] at h2
    change a • (d : ZMod n) = (j : ZMod n) at h2
    rw [zsmul_eq_mul, mul_comm] at h2
    have hh : (n.val : ℤ) ∣ d * a - j := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [h2, sub_self]
    change ((d*m : ℕ) : ℤ) ∣ _ at hh
    rw [Nat.cast_mul] at hh
    constructor
    · have : (d : ℤ) ∣ j :=
        (dvd_sub_right (dvd_mul_right (d : ℤ) a)).mp ((dvd_mul_right _ _).trans hh)
      exact_mod_cast this
    · rintro rfl
      rw [Nat.cast_zero, sub_zero, mul_dvd_mul_iff_left (by positivity)] at hh
      apply ho
      apply hN
      apply (QuotientGroup.eq_one_iff _).mp
      exact (congrArg Prod.fst ha.symm).trans (orderOf_dvd_iff_zpow_eq_one.mp hh)
  refine ⟨K,⟨r,hr⟩,?_,fun g hg => (step g 0 (by
    rw [pow_zero]; exact localDegreeMap_eq_one_iff.mpr hg)).2 rfl⟩
  have u := K.localDegreeMap_iota r
  change K.iota r = _ at hr
  rw [hr, deg] at u
  rw [he, Nat.cast_inj]
  exact Nat.dvd_antisymm (dvd_gen_pow (localDeg_pos _ _) _ u)
    (step (localFrob K) _ (by rw [K.localDegreeMap_iota, localDegreeMap_frob])).1

structure Realizes (K : Base p) (w : WeilP p) : Prop where
  mem : ∃ g, K.iota g = w.gal
  deg : (localDeg ℚ_[p] K : ℤ) = w.deg

lemma Realizes.diff {K : Base p} {w : WeilP p} (h : Realizes K w) :
    ∃ g, K.iota g ∈ localInertia ℚ_[p] ∧
      K.iota (localFrob K) * K.iota g = w.gal := by
  obtain ⟨r,hr⟩ := h.mem
  refine ⟨(localFrob K)⁻¹ * r,?_,by rw [← map_mul, mul_inv_cancel_left, hr]⟩
  rw [← localDegreeMap_eq_one_iff, map_mul, map_inv, hr,
    map_mul, map_inv, w.degree, K.localDegreeMap_iota, localDegreeMap_frob, ← h.deg,
    zpow_natCast, inv_mul_cancel]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale
