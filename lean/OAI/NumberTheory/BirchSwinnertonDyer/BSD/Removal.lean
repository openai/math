module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Clearing denominators in relative cocycles

Also, an unramifiedness criterion.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Removal

open Patch

variable {R : Type*} [CommRing R]

variable {d : R}
variable {I D : Type*}

lemma cancel_vector (hd : IsRegular d) {x y : I → R} (h : d • x = d • y) : x = y :=
  funext fun i => hd.1 (congrFun h i)

lemma cancel (hd : IsRegular d) {z w : D → I → R} (h : d • z = d • w) : z = w :=
  funext fun g => cancel_vector hd (congrFun h g)

variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]

lemma continuous [TopologicalSpace D] {z : D → I → R} (hd : IsRegular d)
    (hc : Continuous (d • z)) :
    Continuous z := by
  let f : (I → R) → (I → R) := (d • ·)
  have hf : Continuous f := (continuous_id (X := I → R)).const_smul d
  exact (hf.isClosedEmbedding (fun _ _ => cancel_vector hd)).isEmbedding.continuous_iff.mpr hc

lemma relative [Fintype I] [DecidableEq I] {S : Finset Nat.Primes} {ρ : RepMat Γ I R}
    {z : Γ → I → R} (hd : IsRegular d) (h : Relative S ρ (d • z)) :
    Relative S ρ z where
  law g g' := cancel_vector hd (by rw [smul_add, ← act_smul]; exact h.law g g')
  continuous := continuous hd h.continuous
  quiet q hq g hg := cancel_vector hd (by rw [smul_zero]; exact h.quiet q hq g hg)
  arch := cancel_vector hd (by rw [smul_zero]; exact h.arch)

end BSD.P6.Removal

namespace BSD.Common.EC

open P6 Patch Filter
open Nat (Primes)

variable (E : EC ℚ) (p : Primes)
variable {R : Type*} [CommRing R] [Algebra ℤ_[p] R] (χ : Γ →* R)

lemma wheel_formula (q : Primes) :
    wheel (E.cof.act p) q (algebraMap ℤ_[p] R) χ =
      (1 - algebraMap ℤ_[p] R (κ p (ratPlace q).arithFrob⁻¹) •
        E.gear p χ (ratPlace q).arithFrob).det := by
  rw [wheel, ← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one,
    pushM_apply, arithDual, starM_apply, gear_apply, inv_inv]
  congr 2
  ext i j
  simp
  ring

end BSD.Common.EC

namespace BSD.P6.Removal

open Patch Common Filter Topology
open Nat (Primes)

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
variable {ρ : RepMat Γ I R} {z : Γ → I → R}

private lemma pow (hz : Law ρ z) {g : Γ} (hg : ρ g = 1) (n : ℕ) :
    z (g ^ n) = (n : R) • z g := by
  induction n with
  | zero => simp [hz.one]
  | succ _ ih =>
    rw [pow_succ, hz, map_pow, hg, one_pow, one_act, ih, Nat.cast_succ, add_smul, one_smul]

variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
variable {p : Primes} [Algebra ℤ_[p] R]

private lemma tame (v : FPlace ℚ) (hp : v.p ≠ p) (ha : Continuous (algebraMap ℤ_[p] R))
    (hρ : ∀ g ∈ v.inertia, ρ g = 1) (hz : Law ρ z) (hc : Continuous z)
    (g : Γ) (hg : g ∈ v.inertia) :
    (ρ v.arithFrob).mulVec (z g) = (v.q : R) • z g := by
  have hw (s : GalAbs v.Completion) (hs : s ∈ localWild _) : z (v.loc s) = 0 := by
    have act := hρ (v.loc s) ⟨s, localWild_le_inertia _ hs, rfl⟩
    let t := {x : ℤ_[p] | ‖x‖ = 1}
    let f := fun x : ℤ_[p] => algebraMap ℤ_[p] R x • z (v.loc s)
    have cl : IsClosed ((z ∘ v.loc) ⁻¹' (f '' t)) :=
      ((isClosed_eq continuous_norm continuous_const).isCompact.image
        (ha.smul continuous_const)).isClosed.preimage (hc.comp v.loc.continuous)
    have : 1 ∈ ((z ∘ v.loc) ⁻¹' (f '' t)) := by
      by_contra he
      have := v.charP_localRes
      have hm : (p.val : LocalRes v.Completion) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff _ v.p.val,
          Nat.prime_dvd_prime_iff_eq v.p.prop p.prop]
        exact fun he => hp (Subtype.ext he)
      obtain ⟨n, hn, hn'⟩ := exists_pow_wild hm hs (cl.isOpen_compl.mem_nhds he)
      apply hn'
      refine ⟨n, ?_, ?_⟩
      · simpa [t] using hn
      dsimp [f]
      rw [map_natCast, map_pow, pow hz act]
    obtain ⟨u, hu, he⟩ := this
    rw [Function.comp_apply, map_one, hz.one] at he
    apply cancel_vector ((PadicInt.isUnit_iff.mpr hu).map (algebraMap _ R)).isRegular
    rwa [smul_zero]
  let F := v.arithFrob
  have hm : z ((g ^ v.q)⁻¹ * (F * g * F⁻¹)) = 0 := by
    obtain ⟨s, hs, hs'⟩ := hg
    change v.loc s = g at hs'
    have e := hw _ (frob_mul_mod_wild hs)
    rw [v.card_localRes, map_mul, map_mul, map_mul, map_inv, map_pow, map_inv, hs'] at e
    exact e
  have hi : F * g * F⁻¹ ∈ v.inertia :=
    (Subgroup.mem_normalizer_iff.mp v.arithFrob_mem_normalizer g).mp hg
  have h1 := hz (g ^ v.q) ((g ^ v.q)⁻¹ * (F * g * F⁻¹))
  rw [mul_inv_cancel_left, hm, act_zero, add_zero, pow hz (hρ _ hg)] at h1
  have h2 := hz (F * g * F⁻¹) F
  rw [inv_mul_cancel_right, hz F g, h1, hρ _ hi, one_act, add_comm] at h2
  exact add_right_cancel h2

end BSD.P6.Removal

namespace BSD.Common.EC

open P6 Patch
open Nat (Primes)

variable (E : EC ℚ) (p : Primes)
variable {R : Type*} [CommRing R] [Algebra ℤ_[p] R] [TopologicalSpace R]
variable [IsTopologicalRing R] [T2Space R]

lemma quiet_of_wheel (χ : Γ →* R) {S : Finset Primes}
    (hp : p ∈ S) (ha : Continuous (algebraMap ℤ_[p] R))
    (hr : Quiet S (E.gear p χ) 1)
    (hw : ∀ q ∉ S, IsRegular (wheel (E.cof.act p) q (algebraMap ℤ_[p] R) χ))
    {z : Γ → E.cofShape → R} (hz : Law (E.gear p χ) z) (hc : Continuous z) :
    Quiet S z 0 := by
  intro q hq g hg
  let v := ratPlace q
  have hv : v.p ≠ p := by
    exact (show q ≠ p from fun e => hq (e ▸ hp))
  have hf := Removal.tame v hv ha (hr q hq) hz hc g hg
  have hs : κ p v.arithFrob = v.q := cyc_arithFrob v hv
  have h := hw q hq
  rw [E.wheel_formula] at h
  apply prod_shaft _ h
  rw [Matrix.mulVec_zero, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    hf, smul_smul, ← map_natCast (algebraMap ℤ_[p] R), ← hs, ← map_mul, ← map_mul,
    inv_mul_cancel, map_one, map_one, one_smul, sub_self]

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
