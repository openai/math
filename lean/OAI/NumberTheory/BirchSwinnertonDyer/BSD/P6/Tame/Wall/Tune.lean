module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Jack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan.Cable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Choice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan.Seq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Signs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GaleTwo.Two

/-!
# A cyclotomic eigenvector forces a Tate parametrization
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Wall

open Common Common.Hodge Module
open scoped LocalNorm
/-- Mark the parametrization with the nonvanishing and eigenvector
properties used to project to the cyclotomic quotient. -/
public structure Beam (E : EC ℚ) (p q : Nat.Primes) extends Torch E p q where
  x_ne : x ≠ 0
  x_eigen (g : GalAbs ℚ_[q]) : (E.cof.atPrime q p).toCRep.ρ g x = (cyc ℚ_[q] p g).val • x

variable {E : EC ℚ} {p q : Nat.Primes}

lemma impossible {k M : Type*} [Field k] [CharZero k] [AddCommGroup M] [Module k M]
    [Module.Finite k M] (f : End k M) (hd : finrank k M = 2) (he : LinearMap.det f = q)
    {v : M} (hv : v ≠ 0) (h : f v = (q : k) • v)
    (a : ℚ) (ha : LinearMap.trace k M f = a) (hb : a^2 ≤ 4 * (q : ℚ)) : False := by
  rw [GaleTwo.trace_of_eigen f hd hv q 1 (by exact_mod_cast q.prop.ne_zero) h (by rwa [mul_one])] at ha
  have e : (q : ℚ) + 1 = a := by exact_mod_cast ha
  have hq : (1:ℚ) < q := by exact_mod_cast q.prop.one_lt
  nlinarith

open _root_.CategoryTheory CategoryTheory in
public theorem beam {v : (E.cof.atPrime q p).V} (hv : v ≠ 0)
    (h : ∀ g, (E.cof.atPrime q p).V.ρ g v = tateChar ℚ_[q] p ℚ_[p] 1 g • v) :
    ∃ (C : E.Capstan q) (t : Beam E p q), C.Theta ∧ t.t = C.t := by
  rcases E.pg_or_capstan q with pg | ⟨C,hc⟩
  · exfalso
    have kit := E.ellKitProof q
    obtain ⟨a,ta,ta',hb⟩ := pg.trace (WeilP.frob q)
    have hb := (hb (by simp)).2
    rw [WeilP.deg_frob,zpow_one] at hb
    by_cases e : p = q
    · subst p
      let χ : Gp q →ₜ* ℤ := 1
      let L := (signLine q χ q).tateTwist q 1
      let i : L ⟶ (E.cof.atPrime q q).V := {
        hom := LinearMap.toSpanSingleton ℚ_[q] _ v
        comm g x := by
          change ((L.ρ g x : ℚ_[q])) • v = (E.cof.atPrime q q).V.ρ g ((x:ℚ_[q]) • v)
          rw [map_smul,h,CRep.tateTwist_ρ,signLine_ρ]
          rw [smul_eq_mul, smul_smul, show χ g = 1 from rfl, Int.cast_one, one_mul, mul_comm]
        cont := LinearMap.continuous_of_finiteDimensional _ }
      have : Nontrivial (Air q L) := nontrivial_of_finrank_pos
        (show 0 < finrank (Snow q) (Air q L) by rw [signLine_twist_dim]; decide)
      obtain ⟨w,hw⟩ := exists_ne (0 : Air q L)
      have hi : Function.Injective i.hom := smul_left_injective _ hv
      refine impossible _ (pg.pcris.finrank_eq.trans (kit.dim q)) (by rw [pg.det, WeilP.deg_frob,zpow_one])
        (show Air.map q i w ≠ 0 from (map_ne_zero_iff _ (Air.map_injective hi)).mpr hw) ?_ a ta hb
      rw [Air.weil_map, Air.weil_signTwist, map_smul]
      simp [χ]
    · refine impossible _ (kit.dim p) ?_ hv ?_ a (ta' p e) hb
      · rw [kit.det,tateChar_weil e]; simp
      · rw [h,tateChar_weil e]; simp
  · have he (g) : C.χ g = 1 :=
      C.trivial_of_eigen p hv (Filter.Eventually.of_forall fun _ => h _) g (h g)
    exact ⟨C, {
      t := C.t
      mul := C.mul
      gal g _ hu := by rw [sail,C.gal g hu,he,one_smul]
      inj := fun _ (hu : ‖_‖ = 1) _ hv =>
        C.inj (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)) (Eq.trans hv hu.symm)
      x := C.axis p
      test := C.test p
      x_ne := C.axis_ne p
      x_eigen g := by rw [C.act_axis, he, one_smul]
    },hc,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Wall
