module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Bay.Hail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationTate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Luff

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite

/-!
# Kummer cup in coordinates

Use actual division points in a common algebraic closure.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common _root_.Matrix Matrix
open scoped Bay LocalNorm
variable (E : EC ℚ) (p q : Nat.Primes)

abbrev Col := E.cofShape → ℤ_[p]
abbrev Seas := GalAbs ℚ_[q] → Col E p

def pair (x y : Col E p) := x ⬝ᵥ (E.luff.castInt ℤ_[p] *ᵥ y)

abbrev sail (g : GalAbs ℚ_[q]) : E.pts (Ω q) →+ E.pts (Ω q) :=
  E.map g.toRingHom (Subsingleton.elim ..)

abbrev toe (n : ℕ) (x : Col E p) : E.pts (Ω q) :=
  E.map (ratPlace q).prolong.toRingHom (Subsingleton.elim ..) (E.tateCofEquiv p x n)

structure Flood (y : Seas E p q) : Prop where
  cont : Continuous y
  law (g h) : y (g*h) = y g +
    (cyc ℚ_[q] p g).val • (E.cof.act p ((ratPlace q).loc g) *ᵥ y h)

variable {q}

abbrev Twin (L : Bay q) := GalAbs L → GalAbs L → Col E p

def Jack (n : ℕ) (L : Bay q) (P : E.pts (Ω q)) (k : Twin E p L) : Prop :=
  ∃ d, p.val ^ n • d = P ∧ ∀ g h,
    toe E p q n (k g h) = sail E q (L.act (g*h)) d - sail E q (L.act g) d

def tide (y : Seas E p q) (n : ℕ) (L : Bay q) (k : Twin E p L) : QModZ :=
  Br.talk L.emb (p.val^n) (fun g h => PadicInt.toZModPow n (pair E p (y (L.act g)) (k g h)))

lemma toe_sub (n : ℕ) (x y : Col E p) :
    toe E p q n (x - y) = toe E p q n x - toe E p q n y := by
  rw [toe,map_sub,Tate.sub_apply,map_sub]

@[no_expose] private def heave (q : Nat.Primes) :
    Col E p ≃ₗ[ℤ_[p]] Tate p (E.pts (Ω q)) :=
  (E.tateCofEquiv p).trans (E.resTp p (L := ℚ_[q]) (ratPlace q).prolong).toLinearEquiv

lemma toe_exists (n : ℕ) (P : E.pts (Ω q)) (hP : p.val ^ n • P = 0) :
    ∃ x, toe E p q n x = P := by
  obtain ⟨t,ht⟩ := (E.toGS.bc (algebraMap ℚ ℚ_[q])).surjective_proj p n ⟨P,hP⟩
  change Tate p (E.pts (Ω q)) at t
  obtain ⟨x,rfl⟩ := (heave E p q).surjective t
  exact ⟨x,congrArg Subtype.val ht⟩

lemma toe_act (n : ℕ) (g : GalAbs ℚ_[q]) (x : Col E p) :
    toe E p q n (E.cof.act p ((ratPlace q).loc g) *ᵥ x) = sail E q g (toe E p q n x) := by
  unfold toe
  rw [E.tateCofEquiv_act]
  exact E.mapPts_galRestrict _ _ _

lemma toe_eq (n : ℕ) (x y : Col E p) (h : toe E p q n x = toe E p q n y) :
    ∃ z, x = y + p.val ^ n • z := by
  have : heave E p q (x-y) n = 0 := by rw [map_sub,Tate.sub_apply]; exact sub_eq_zero.mpr h
  obtain ⟨t,ht⟩ := (Tate.apply_eq_zero_iff _ _).mp this

  obtain ⟨z,rfl⟩ := (heave E p q).surjective t
  rw [← map_nsmul, (heave E p q).injective.eq_iff] at ht
  exact ⟨z,by rw [ht]; abel⟩

variable {E p} {n : ℕ} {L : Bay q}
  {P P' : E.pts (Ω q)} {k k' : Twin E p L}

lemma Jack.sub (h : Jack E p n L P k) (h' : Jack E p n L P' k') :
    Jack E p n L (P-P') (k-k') := by
  obtain ⟨d,rfl,e⟩ := h
  obtain ⟨d',rfl,e'⟩ := h'
  refine ⟨d-d',smul_sub ..,fun g h => ?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,toe_sub,e,e',map_sub,map_sub]
  abel

lemma tide_sub (y : Seas E p q) (k k' : Twin E p L) :
    tide E p y n L (k-k') = tide E p y n L k - tide E p y n L k' := by
  rw [tide,tide,tide,← map_sub]
  refine congrArg _ (funext fun g => funext fun h => ?_)
  simp only [Pi.sub_apply,pair,mulVec_sub,dotProduct_sub,map_sub]

lemma Bay.μ.red_cyc (h : L.μ (p.val ^ n)) (g : GalAbs L) :
    PadicInt.toZModPow n (Common.cyc ℚ_[q] p (L.act g)).val = 1 := by
  rw [← cyc_restrict p g _ L.enter.toRingHom (fun _ => (L.enter_act ..).symm),
    cyc_toZModPow,h.cyc]

variable (E p) in
lemma pair_act (g : GalAbs ℚ_[q]) (x y : Col E p) :
    pair E p (E.cof.act p ((ratPlace q).loc g) *ᵥ x) (E.cof.act p ((ratPlace q).loc g) *ᵥ y) =
      (cyc ℚ_[q] p g).val * pair E p x y := by
  rw [pair,pair,← vecMul_transpose _ x, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec,E.luff_act, smul_mulVec,dotProduct_smul,smul_eq_mul,
    cyc_restrict p g ((ratPlace q).loc g) (ratPlace q).prolong.toRingHom
      (fun _ => (GalAbs.restrict_apply (ratPlace q).prolong ..).symm)]

private lemma red_lc (p : Nat.Primes) (n : ℕ) :
    IsLocallyConstant (PadicInt.toZModPow (p := p.val) n) := by
  simpa only [Function.comp_def,ZMod.natCast_zmod_val] using
    ((IsLocallyConstant.iff_continuous _).mpr
      (Tate.continuous_val_toZModPow (p := p) n)).comp (Nat.cast (R := ZMod (p.val ^ n)))

lemma Jack.tide_zero (w : L.μ (p.val ^ n)) {y : Seas E p q} (hy : Flood E p q y)
    (h : Jack E p n L 0 k) : tide E p y n L k = 0 := by
  obtain ⟨d,hd,e⟩ := h
  obtain ⟨x,rfl⟩ := toe_exists E p n _ hd
  let A := (E.cof.act p).comp (L.res.toMonoidHom)
  let b g := pair E p (y (L.act g)) (A g *ᵥ x)
  have cont : Continuous b := (hy.cont.comp L.act.continuous).dotProduct
    (continuous_const.matrix_mulVec (((E.cof.continuous_act p).comp L.res.continuous).matrix_mulVec
      continuous_const))
  refine Eq.trans (congrArg (Br.talk L.emb (p.val ^ n)) ?_)
    (Br.talk_d L.emb _ (fun g => PadicInt.toZModPow n (-b g))
      ((red_lc p n).comp_continuous cont.neg))
  funext g h
  let z := (cyc ℚ_[q] p (L.act g)).val
  have bb : b (g*h) = pair E p (y (L.act g)) (A (g*h) *ᵥ x) + z * (z * b h) := by
    unfold b
    rw [map_mul L.act, hy.law,pair,add_dotProduct,smul_dotProduct,smul_eq_mul,
      ← pair,← pair,map_mul,← mulVec_mulVec]
    exact congrArg (_ + ·) (congrArg (z * ·) (pair_act E p (L.act g) _ _))
  obtain ⟨s,hs⟩ := toe_eq E p (q := q) n (k g h) (A (g*h) *ᵥ x - A g *ᵥ x) (by
    rw [e, toe_sub, ← toe_act, ← toe_act]; rfl)

  have hz : PadicInt.toZModPow n z = 1 := w.red_cyc _
  rw [w.cyc, one_mul, bb, hs, pair, mulVec_add,mulVec_sub,mulVec_smul,dotProduct_add,
    dotProduct_sub,dotProduct_smul,map_add,map_nsmul,nsmul_eq_mul,ZMod.natCast_self,
    map_sub,map_neg,map_neg,map_add,map_mul _ z,map_mul _ z,hz,map_neg]
  unfold b pair
  ring

lemma Jack.tide_eq (w : L.μ (p.val ^ n)) {y : Seas E p q} (hy : Flood E p q y)
    (h : Jack E p n L P k) (h' : Jack E p n L P k') : tide E p y n L k = tide E p y n L k' := by
  rw [← sub_eq_zero, ← tide_sub]
  exact Jack.tide_zero w hy (by simpa using h.sub h')

variable (E p q)

/-- Torus parametrization. Only data needed for the calculation
(in particular injectivity on units). -/
structure Torch where
  t : Ω q → E.pts (Ω q)
  mul {u v} (hu : u ≠ 0) (hv : v ≠ 0) : t (u * v) = t u + t v
  gal (g) {u : Ω q} (hu : u ≠ 0) : sail E q g (t u) = t (g u)
  inj : Set.InjOn t {u | ‖u‖ = 1}
  x : Col E p
  test (n : ℕ) : t (zeta q (p.val^n)) = toe E p q n x

variable {E p q}

/-- A finite-level representative of the projection Kummer character. -/
def Spark (y : Seas E p q) (x : Col E p) (n : ℕ) (a : ℚ_[q]) : Prop :=
  a ≠ 0 ∧ ∃ b : Ω q, b ^ (p.val ^ n) = algebraMap _ _ a ∧
    ∀ g, zeta q (p.val ^ n) ^ (PadicInt.toZModPow n (pair E p (y g) x)).val = g b / b

namespace Torch

variable (T : Torch E p q) {u v : Ω q}

lemma div (hu : u ≠ 0) (hv : v ≠ 0) : T.t (u / v) = T.t u - T.t v := by
  rw [eq_sub_iff_add_eq, ← T.mul _ hv]

  · rw [div_mul_cancel₀ _ hv]
  · exact div_ne_zero hu hv

lemma pow (hu : u ≠ 0) (n : ℕ) : T.t (u^n) = n • T.t u := by
  induction n with
  | zero => simpa using T.div one_ne_zero one_ne_zero
  | succ n ih => rw [pow_succ,T.mul (pow_ne_zero _ hu) hu,ih,succ_nsmul]

/-- Specialize the cup on a point of the formal torus. -/
lemma hale (w : L.μ (p.val ^ n)) {y : Seas E p q} (hy : Flood E p q y)
    {a : ℚ_[q]} (ha : Spark y T.x n a) (hu : u ≠ 0) (uL : u ∈ L)
    (h : Jack E p n L (T.t u) k) :
    tide E p y n L k = L.hail (p.val ^ n) (algebraMap _ _ a) u := by
  have hU : L.Has u := ⟨uL,hu⟩
  have hA : L.Has (algebraMap _ _ a) :=
    ⟨L.algebraMap_mem _,(map_ne_zero _).mpr ha.1⟩
  obtain ⟨b,hb⟩ := hU.exists_note (p.val ^ n)
  have ha' : L.Note (algebraMap _ _ a) (fun g => PadicInt.toZModPow n (pair E p (y (L.act g)) T.x)) :=
    ha.2.imp fun _ h => ⟨h.1,fun _ => h.2 _⟩
  rw [w.talk hA hU ha' hb]
  let k' : Twin E p L := fun _ g => (b g).val • T.x
  have h' : Jack E p n L (T.t u) k' := by
    obtain ⟨d,hd,e⟩ := hb

    have hd1 : d ≠ 0 := fun h => hu (by rw [← hd,h,zero_pow (NeZero.ne _)])
    have z : zeta q (p.val^n) ≠ 0 := (zeta_primitive ..).ne_zero (NeZero.ne _)
    refine ⟨T.t d, by rw [← T.pow hd1, hd], fun g h => ?_⟩
    have one s : L.act s d ≠ 0 := (map_ne_zero _).mpr hd1
    rw [T.gal _ hd1, T.gal _ hd1, ← T.div (one _) (one _), map_mul,
      AlgEquiv.mul_apply, ← map_div₀, ← e, map_pow, L.act_fix _ w, T.pow z, T.test]
    unfold toe k'
    rw [map_nsmul,Tate.nsmul_apply,map_nsmul]
  rw [Jack.tide_eq w hy h h',tide]
  refine congrArg _ (funext fun g => funext fun h => ?_)
  unfold pair k'
  rw [mulVec_smul,dotProduct_smul,map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]

end Torch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame
