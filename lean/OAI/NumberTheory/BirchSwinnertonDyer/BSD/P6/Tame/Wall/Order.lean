module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Wall.Tune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerQ

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Diagonal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CrossZ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Clean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Upper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalCupKummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Path
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompletionIndex

/-!
# The obstruction

The possible obstruction to the local condition has dimension
dim H⁰(Vp E(-1)). For it to appear we must have a split Tate
parametrization.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Tame.Wall

open Common Common.Hodge P4
open _root_.CategoryTheory CategoryTheory Function Module
open scoped BSD.ModuleTop

variable (E : EC ℚ) (p q : Nat.Primes)

abbrev W := E.cof.shift 1
abbrev lattice := (W E).atPrime q p
abbrev V := (lattice E p q).V
abbrev Vz := (lattice E p q).toCRep
abbrev U := ((E.cof.atPrime q p).V).tateTwist p (-1)
abbrev Uz := ((E.cof.atPrime q p).toCRep).tateTwist p (-1)
abbrev T := tateQ ℚ_[q] p 1
abbrev Tz := tateZ ℚ_[q] p 1

local notation "k" => ℚ_[p]

lemma rank : finrank k (V E p q) = 2 :=
  (finrank_fintype_fun_eq_card k).trans E.card_cof

lemma gap :
    finrank k ((V E p q).H 2) + finrank k ((W E).sheet p q) =
      finrank k (V E p q).H1 := by
  rw [CRep.euler_Qp' _ q, CRep.finrank_H_two_Qp, finrank_self]
  split_ifs with e
  · subst q
    have h : NoCrisFixed (base p) (V E p p) := (SampleSeed.ell E).fixed 1 (by decide) p
    rw [h.invariants, finrank_bot, zero_add, one_mul, Coeff.sheet_self,
      LinearMap.finrank_range_of_inj h.bkExp_injective]
    congr 1
    have hw : (W E).DRWeights 1 2 :=
      (SampleSeed.ell E).low.effective.drWeights.shift 1
    obtain ⟨a,b⟩ := Coeff.drWeights_iff_hodge.mp hw p
    exact (LinearEquiv.ofBijective _ (b.mk_bijective (by decide))).finrank_eq.symm.trans
      a.isDR.finrank_eq
  · have : Subsingleton (V E p q).invariants := (SampleSeed.ell E).h0 1 (by decide) p q
    rw [Coeff.sheet_of_ne _ e, finrank_bot, zero_mul, finrank_zero_of_subsingleton
      (M := (V E p q).invariants), zero_add]

section

open _root_.Matrix Matrix

lemma cross : Coeff.CrossZ p E.cof E.cof (E.luff.castInt ℤ_[p]) :=
  E.luff_act p

def P : CRep.Pair (V E p q) (U E p q) (T p q) :=
  let b : (E.cof.atPrime q p).V.Pair (E.cof.atPrime q p).V (T p q) :=
    (cross E p).pairQAt (ratPlace q).prolong.toRingHom
  { map := b.map
    cont := b.cont
    comm := by
      intro g x y
      rw [E.cof.shift_tate 1, CRep.tateTwist_ρ, CRep.tateTwist_ρ,
        LinearMap.map_smul₂, map_smul, smul_smul, ← tateChar_add]
      rw [Nat.cast_one, add_neg_cancel, tateChar_zero, one_smul]
      exact b.comm g x y }

def Pz : CRep.Pair (Vz E p q) (Uz E p q) (Tz p q) :=
  let b : (E.cof.atPrime q p).toCRep.Pair (E.cof.atPrime q p).toCRep (Tz p q) :=
    (cross E p).pairAt (ratPlace q).prolong.toRingHom
  { map := b.map
    cont := b.cont
    comm := by
      intro g x y
      rw [E.cof.shift_tateInt 1, CRep.tateTwist_ρ, CRep.tateTwist_ρ,
        LinearMap.map_smul₂, map_smul, smul_smul, ← tateChar_add]
      rw [Nat.cast_one, add_neg_cancel, tateChar_zero, one_smul]
      exact b.comm g x y }

abbrev J := (E.luff.castInt ℤ_[p]).map (algebraMap ℤ_[p] k)

lemma P_map (x y : E.cofShape → k) :
    (P E p q).map x y = x ⬝ᵥ J E p *ᵥ y := rfl

lemma Pz_map (x y : Col E p) :
    (Pz E p q).map x y = x ⬝ᵥ E.luff.castInt ℤ_[p] *ᵥ y := rfl

lemma P_inc (x y) :
    (P E p q).map ((lattice E p q).zInc x) ((lattice E p q).zInc y) =
      algebraMap ℤ_[p] k ((Pz E p q).map x y) := by
  -- As in pairQAt_inc.
  rw [P_map, Pz_map, RingHom.map_dotProduct]
  congr 1
  exact funext fun j => ((algebraMap ℤ_[p] k).map_mulVec _ y j).symm

lemma P_bijective : Bijective (P E p q).flip.map := by
  suffices hi : Function.Injective (P E p q).flip.map by
    refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
    rw [finrank_linearMap, show finrank k (T p q) = 1 from finrank_self _, mul_one]
    rfl
  have hJ : IsUnit (J E p) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    change IsUnit (((algebraMap ℤ_[p] k).comp (Int.castRingHom ℤ_[p])).mapMatrix E.luff).det
    rw [← RingHom.map_det, E.det_luff, map_one]
    exact isUnit_one
  intro x y hxy
  apply mulVec_injective_of_isUnit hJ
  funext i
  let v : E.cofShape → k := Pi.single i 1
  have h : (P E p q).map v x = (P E p q).map v y := DFunLike.congr_fun hxy v
  rwa [P_map, P_map, single_dotProduct, single_dotProduct, one_mul, one_mul] at h

end

lemma gap_rank :
    finrank k ((V E p q).H 2) = finrank k (U E p q).invariants := by
  rw [CRep.finrank_H_two_Qp, ← (CRep.h0Equiv _).finrank_eq,
    ← (U E p q).h0Equiv.finrank_eq]
  let j := (P E p q).flip.tateDualIso (P_bijective E p q)
  exact ((CRep.HFunctor _ _ 0).mapIso j.symm).toLinearEquiv.finrank_eq

/-- An obstruction requires a split Tate parametrization. -/
lemma missing (h : (W E).sheet p q ≠ ⊤) :
    ∃ (C : E.Capstan q) (t : Beam E p q), C.Theta ∧ t.t = C.t := by
  have := (V E p q).finite_H1_Qp
  have hi : (U E p q).invariants ≠ ⊥ := by
    intro hh
    apply h
    apply Submodule.eq_top_of_finrank_eq
    rw [← gap E p q, gap_rank, hh, finrank_bot, zero_add]
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  refine beam («v» := v) hne fun g => ?_
  nth_rw 2 [← hv g]
  rw [CRep.tateTwist_ρ, smul_smul, ← tateChar_add, add_neg_cancel, tateChar_zero, one_smul]

variable {E p q} {y : Seas E p q}

def cz (h : Flood E p q y) : (Vz E p q).Z1 := by
  refine ⟨y, h.cont, fun g a => ?_⟩
  rw [h.law, E.cof.shift_tateInt 1, CRep.tateTwist_ρ, Nat.cast_one, tateChar_one]
  rfl

abbrev c (h : Flood E p q y) : (V E p q).Z1 :=
  (lattice E p q).zInc.Z1 (cz h)

lemma meets (h : Flood E p q y) :
    (W E).rowCast p y ∈ (W E).sponge p q ↔ CRep.H1.mk (c h) ∈ (W E).sheet p q :=
  (W E).mem_sponge p q (c h)

end BSD.P6.Tame.Wall

/-!
## Projection to a Tate line

In the obstruction case we have a Tate parametrization.
Use it to project; over the field this gives the exact sequence
with lines (2) and (1).
-/

namespace BSD.P6.Tame.Wall

open Common P4
open _root_.CategoryTheory CategoryTheory Function Module
open scoped BSD.ModuleTop

variable (p q : Nat.Primes)
local notation "k" => ℚ_[p]
local notation "χ" => tateChar ℚ_[q] p k

abbrev L := tateQ ℚ_[q] p 2

lemma zero_map (f : L p q →ₗ[k] k)
    (hf : ∀ g v, f ((L p q).ρ g v) = χ 1 g * f v) : f = 0 := by
  obtain ⟨g,hg⟩ : ∃ g, χ 1 g ≠ 1 := by
    by_cases e : p = q
    · subst q
      obtain ⟨g,-,hg⟩ := cyc_surjective_localInertia p (-1)
      exact ⟨g, by rw [tateChar_one,hg]; norm_num⟩
    · exact ⟨localFrob _, by rw [tateChar_frob e,zpow_one]; exact_mod_cast q.prop.ne_one⟩
  refine LinearMap.ext fun v => ?_
  have h := hf g v
  rw [tateQ_ρ, ← smul_eq_mul (χ 2 g), map_smul, smul_eq_mul,
    show (2 : ℤ) = 1+1 from rfl, tateChar_add, mul_assoc] at h
  have ne := ((Group.isUnit g).map (χ 1)).ne_zero
  exact (mul_left_eq_self₀.mp (mul_left_cancel₀ ne h)).resolve_left hg

lemma no_two : Subsingleton ((L p q).H 2) := by
  have h : ((L p q).tateDual p).invariants = ⊥ := by
    refine bot_unique fun f hf => zero_map p q f fun g v => ?_
    simpa only [hf g] using (L p q).tateDual_ρ_apply p g f v
  have := (L p q).finite_H_Qp 2
  exact (finrank_zero_iff (R := k)).mp (by rw [CRep.finrank_H_two_Qp,h,finrank_bot])

variable {E : EC ℚ} {p q} (t : Beam E p q)
local notation "m" => E.cof.atPrime q p
local notation "χz" => tateChar ℚ_[q] p ℤ_[p]

abbrev vx : E.cofShape → k := (m).zInc t.x

lemma eig_z (g) : ((m).toCRep.ρ g) t.x = χz 1 g • t.x := by
  rw [tateChar_one]
  exact t.x_eigen _

lemma eig (g) : ((m).V.ρ g) (vx t) = χ 1 g • vx t := by
  rw [vx, ← CRep.SHom.comm, eig_z, map_smulₛₗ, tateChar_one, tateChar_one]
  rfl

lemma fixed_z (g) : (Uz E p q).ρ g t.x = t.x := by
  rw [CRep.tateTwist_ρ, eig_z, smul_smul, ← tateChar_add, neg_add_cancel, tateChar_zero, one_smul]

lemma fixed (g) : (U E p q).ρ g (vx t) = vx t := by
  rw [CRep.tateTwist_ρ, eig, smul_smul, ← tateChar_add, neg_add_cancel, tateChar_zero, one_smul]

lemma eig2 (g) : (V E p q).ρ g (vx t) = χ 2 g • vx t := by
  rw [E.cof.shift_tate 1, CRep.tateTwist_ρ, eig, Nat.cast_one, smul_smul, ← tateChar_add]
  rfl

lemma vx_ne : vx t ≠ 0 := by
  intro h
  apply t.x_ne
  exact funext fun i => Subtype.ext (congrFun h i)

def strand : L p q ⟶ V E p q where
  hom := LinearMap.toSpanSingleton k _ (vx t)
  comm g a := by
    change ((L p q).ρ g a : k) • vx t = (V E p q).ρ g ((a : k) • vx t)
    rw [map_smul, eig2, smul_smul, tateQ_ρ, mul_comm]
  cont := LinearMap.continuous_of_finiteDimensional _

def byPoint {A G : Type} [CommRing A] [Group G] [TopologicalSpace G]
    {X Y Z : CRep A G} (b : X.Pair Y Z) (y : Y) (h : ∀ g, Y.ρ g y = y) :
    X ⟶ Z where
  hom := b.flip.map y
  comm g v := by simpa only [h] using b.flip.comm g y v
  cont := b.flip.cont.comp ((continuous_const (y := y)).prodMk continuous_id)

def project : V E p q ⟶ T p q :=
  byPoint (P E p q) (vx t) (fixed t)

def projectZ : Vz E p q ⟶ Tz p q :=
  byPoint (Pz E p q) t.x (fixed_z t)

lemma project_inc (x) :
    project t ((lattice E p q).zInc x) = tateZ.inc ℚ_[q] p 1 (projectZ t x) :=
  P_inc E p q x t.x

lemma ses : CRep.StrictSES (strand t) (project t) := by
  have hi : Function.Injective (strand t).hom := by
    rw [injective_iff_map_eq_zero]
    exact fun (a : k) h => (smul_eq_zero.mp (h : a • vx t = 0)).resolve_right (vx_ne t)
  have hs : Surjective (project t).hom := by
    apply LinearMap.surjective_of_ne_zero
    exact fun h => vx_ne t ((P_bijective E p q).1 (h.trans (map_zero _).symm))
  refine .of_moduleTopology_projective hi ?_ hs
  refine LinearMap.exact_iff.mpr (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro _ ⟨a,rfl⟩
    let f := strand t ≫ project t
    exact DFunLike.congr_fun (zero_map p q f.hom f.comm) a
  · rw [LinearMap.finrank_range_of_inj hi, show finrank k (L p q) = 1 from finrank_self _]
    have h := (project t).hom.finrank_range_add_finrank_ker
    rw [rank, LinearMap.range_eq_top.mpr hs, finrank_top,
      show finrank k (T p q) = 1 from finrank_self _] at h
    omega

lemma onto : Surjective (project t).H1 := by
  have : Subsingleton ((L p q).H (1+1)) := no_two p q
  intro x
  obtain ⟨a,rfl⟩ := (T p q).h1Equiv.surjective x
  obtain ⟨b,hb⟩ := (((ses t).exact₃ 1).ex a).mp (Subsingleton.elim ..)
  exact ⟨_,by rw [← hb]; exact (CRep.h1Equiv_natural _ _).symm⟩

include t in
lemma gap_le : finrank k ((V E p q).H 2) ≤ 1 := by
  have := (T p q).finite_H_Qp 2
  have := no_two p q
  rw [← CRep.finrank_H_two_tateQ p ℚ_[q]]
  refine LinearMap.finrank_le_finrank_of_injective (f := ((project t).H 2).hom) ?_
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨b,rfl⟩ := (((ses t).exact₂ 2).ex a).mp ha
  rw [Subsingleton.elim b 0, map_zero]

lemma criterion (f : (T p q).H1 →ₗ[k] k) (hf : Surjective f)
    (le : (W E).sheet p q ≤ (f.comp (project t).H1).ker) :
    (W E).sheet p q = (f.comp (project t).H1).ker := by
  have := (V E p q).finite_H1_Qp
  apply Submodule.eq_of_le_of_finrank_le le
  have h := (f.comp (project t).H1).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Surjective (f.comp (project t).H1) from hf.comp (onto t)),
    finrank_top, finrank_self, ← gap E p q] at h
  exact Nat.le_of_add_le_add_left (h.trans_le (Nat.add_le_add_right (gap_le t) _))

variable {y : Seas E p q}

def yZ (h : Flood E p q y) : (Tz p q).Z1 := (projectZ t).Z1 (cz h)

lemma yZ_apply (h : Flood E p q y) (g) : yZ t h g = pair E p (y g) t.x := rfl

lemma yZ_inc (h : Flood E p q y) :
    (tateZ.inc ℚ_[q] p 1).H1 (CRep.H1.mk (yZ t h)) =
    (project t).H1 (CRep.H1.mk (c h)) := by
  rw [CRep.SHom.H1_mk, CRep.Hom.H1_mk]
  exact congrArg _ (DFunLike.ext _ _ (fun g => (project_inc t ((cz h) g)).symm))

end BSD.P6.Tame.Wall

/-!
## Order in the quotient

For the split multiplicative case, the local condition amounts
to vanishing order of the class projected to the cyclotomic quotient.
We take this quotient via a Tate parametrization.
-/

namespace BSD.P6.Tame.Wall

open Common Common.Hodge P4
open _root_.CategoryTheory CategoryTheory Function

variable (p q : Nat.Primes)

local notation "k" => ℚ_[p]
local notation "K" => ℚ_[q]
abbrev ori := (ratPlace q).prolong.toRingHom

def val : Additive Kˣ →+ (Unit → ℤ) where
  toFun u _ := Padic.valuation u.toMul.val
  map_zero' := funext fun _ => Padic.valuation_one
  map_add' u v := funext fun _ => Padic.valuation_mul u.toMul.ne_zero v.toMul.ne_zero

def ordZ : (Tz p q).H1 →ₗ[ℤ_[p]] ℤ_[p] :=
  (LinearMap.proj ()).comp <|
    (PadicCompletion.piIntEquiv p Unit).symm.toLinearMap.comp <|
    (PadicCompletion.map p (val q)).comp (tateZ.kummerCompletion p (ori q)).symm.toLinearMap

lemma ordZ_kummer (u : Additive Kˣ) :
    ordZ p q (tateZ.kummer p (ori q) u) = Padic.valuation u.toMul.val := by
  rw [← tateZ.kummerCompletion_of]
  simp only [ordZ, LinearMap.comp_apply, LinearEquiv.coe_coe]
  erw [LinearEquiv.symm_apply_apply, PadicCompletion.map_of, ← PadicCompletion.piIntEquiv_cast,
    LinearEquiv.symm_apply_apply]
  rfl

lemma inverts : InvertsP (tateZ.inc K p 1).H1 := (tateZ.lattice K p 1).invertsP_H1

def ord : (T p q).H1 →ₗ[k] k :=
  (inverts p q).lift ((algebraMap ℤ_[p] k).toSemilinearMap.comp (ordZ p q))

lemma ord_inc (x) :
    ord p q ((tateZ.inc K p 1).H1 x) = ordZ p q x := by
  rw [ord, InvertsP.lift_eq]
  rfl

lemma ord_onto : Surjective (ord p q) := by
  let u := Additive.ofMul (Units.mk0 (q : K) (by exact_mod_cast q.prop.ne_zero))
  have h : Padic.valuation u.toMul.val = 1 := Padic.valuation_p
  intro c
  refine ⟨c • ((tateZ.inc K p 1).H1 (tateZ.kummer p (ori q) u)), ?_⟩
  rw [map_smul, ord_inc, ordZ_kummer, h]
  simp

section Diagonal

lemma ord_exp (x) :
    ord p p (bkExp (base p) (T p p) x) = 0 := by
  obtain ⟨w,hw,hw'⟩ := NormedField.exists_norm_lt k (by norm_num : (0 : ℝ) < 1/2)
  have h : ‖w‖ < ‖(1:k)‖ := by rw [norm_one]; linarith
  have hn := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rw [max_eq_right h.le, norm_one] at hn
  let u := Additive.ofMul (Units.mk0 (w+1) (norm_pos_iff.mp (by rw [hn]; simp)))
  let a : k := -ulog p (w+1)
  have ha : a ≠ 0 := norm_pos_iff.mp <| by
    unfold a
    rwa [norm_neg, ulog_norm p (by simpa using hw'), add_sub_cancel_right]
  obtain ⟨d,rfl⟩ := Tangent.mk_surjective _ _ x
  obtain ⟨b,rfl⟩ := (DR.tate (base p) 1).symm.surjective d
  have hb : b = (b / a) • a := (div_mul_cancel₀ b ha).symm
  -- Use the Kummer class of u as in [the reciprocity proof](../../../Common/Reciprocity.lean).
  have e : bkExp (base p) (T p p) (Tangent.mk _ _ ((DR.tate _ 1).symm a)) =
      (tateZ.inc k p 1).H1 (tateZ.kummer p (ori p) u) := by
    obtain ⟨z,hz⟩ := CRep.H1.mk_surjective (tateZ.kummer p (ori p) u)
    obtain ⟨t,ht,h⟩ := (tateZ.kummer_eq_mk_iff ..).mp hz.symm
    erw [← hz, CRep.SHom.H1_mk, bkExp_eq_iff]
    apply hasLog_path (base p) _ hn t ht.1 ht.2 z
    exact fun g n => ((eq_div_iff (ht.nz n)).mp (h g n)).symm
  rw [hb,map_smul,map_smul,map_smul,map_smul,e,ord_inc,ordZ_kummer]
  have hp : (1:ℝ) < p := by exact_mod_cast p.prop.one_lt
  have hv : Padic.valuation u.toMul.val = 0 := by
    apply neg_eq_zero.mp
    apply (zpow_right_strictMono₀ hp).injective
    beta_reduce
    rw [← Padic.norm_eq_zpow_neg_valuation u.toMul.ne_zero,zpow_zero]
    exact hn
  simp [hv]

end Diagonal

variable {E : EC ℚ} {p q} (t : Beam E p q)

lemma sheet_eq :
    (W E).sheet p q = ((ord p q).comp (project t).H1).ker := by
  apply criterion t _ (ord_onto p q)
  by_cases h : q = p
  · subst q
    rw [Coeff.sheet_self]
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Coeff.bub,
      ← bkExp_map («K» := base p), ord_exp]
  rw [Coeff.sheet_of_ne _ h]
  exact bot_le

variable {y : Seas E p q}

lemma sheet_iff (h : Flood E p q y) :
    CRep.H1.mk (c h) ∈ (W E).sheet p q ↔
    ordZ p q (CRep.H1.mk (yZ t h)) = 0 := by
  rw [sheet_eq t, LinearMap.mem_ker, LinearMap.comp_apply, ← yZ_inc, ord_inc]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

lemma spark (h : Flood E p q y) (n : ℕ) :
    ∃ a, Spark y t.x n a ∧
      PadicInt.toZModPow n (ordZ p q (CRep.H1.mk (yZ t h))) = Padic.valuation a := by
  obtain ⟨u,b,e⟩ := tateZ.exists_kummer_mod p (ori q) n (CRep.H1.mk (yZ t h))
  obtain ⟨z,rfl⟩ := CRep.H1.mk_surjective b
  obtain ⟨s,hs,hs'⟩ :=
    (tateZ.kummer_eq_mk_iff p (ori q) u (yZ t h - p.val^n • z)).mp
      (by rw [map_sub,map_nsmul,e,add_sub_cancel_right])
  refine ⟨u.toMul.val, ⟨u.toMul.ne_zero, s n, hs.pow _, fun g => ?_⟩, ?_⟩
  · erw [← hs' g n, CRep.Z1.sub_apply,CRep.Z1.nsmul_apply,map_sub,map_nsmul,
      nsmul_eq_mul,ZMod.natCast_self,zero_mul,sub_zero,yZ_apply]
    rfl
  · erw [e,map_add,map_nsmul,ordZ_kummer,map_add,map_intCast,map_nsmul,nsmul_eq_mul,
      ZMod.natCast_self,zero_mul,add_zero]
    rfl

lemma of_sparks (h : Flood E p q y)
    (hq : ∃ d : ℕ, 0 < d ∧ ∀ n a, Spark y t.x n a →
      (p.val : ℤ)^n ∣ (d : ℤ) * Padic.valuation a) :
    CRep.H1.mk (c h) ∈ (W E).sheet p q := by
  rw [sheet_iff t]
  obtain ⟨d,hd,e⟩ := hq
  have hd' : (d : ℤ_[p]) ≠ 0 := by exact_mod_cast hd.ne'
  apply (mul_eq_zero_iff_left hd').mp
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  obtain ⟨a,ha,ea⟩ := spark t h n
  rw [map_mul,map_natCast,map_zero,ea, ← Int.cast_natCast (R := ZMod (p.val^n)) d,
    ← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
  exact e n a ha

public lemma reduce (h : Flood E p q y)
    (hq : ∀ (C : E.Capstan q) (t : Torch E p q), C.Theta → t.t = C.t →
      ∃ d : ℕ, 0 < d ∧ ∀ n a, Spark y t.x n a →
        (p.val : ℤ)^n ∣ (d : ℤ) * Padic.valuation a) :
    (E.cof.shift 1).rowCast p y ∈ (E.cof.shift 1).sponge p q := by
  rw [meets h]
  by_cases e : (W E).sheet p q = ⊤
  · rw [e]; trivial
  obtain ⟨C,t,hc,he⟩ := missing E p q e
  exact of_sparks t h (hq C t.toTorch hc he)

end BSD.P6.Tame.Wall

end OAI.NumberTheory.BirchSwinnertonDyer
