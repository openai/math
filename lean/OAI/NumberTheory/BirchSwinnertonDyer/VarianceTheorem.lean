module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Variance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Compat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.StarTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Strong
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Local.Stiff
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

/-!
# Varying just the twist
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Variance
open Common P6 P6.Star

/-! ### Nagell–Lutz test at three -/

section
open Cubic
local notation "L" => ℚ_[3]
local notation "O" => LocalInt L
local notation "k" => LocalRes L
local notation "V" => modelR 5 O

def spike : (E 5).pts ℚ := pt 5 (-4) 6 (by norm_num)

lemma compareAff {W W' : WeierstrassCurve L} [W.IsElliptic] [W'.IsElliptic]
    (h : W = W') {x y x' y' : L} {h₁ : W.toAffine.Equation x y} {h₂ : W'.toAffine.Equation x' y'}
    (hx : x = x') (hy : y = y') :
    IsOfFinAddOrder (Point.affine x y h₁) → IsOfFinAddOrder (Point.affine x' y' h₂) := by
  subst W'; subst x'; subst y'
  exact id

lemma not_torsion : ¬ IsOfFinAddOrder spike := by
  intro ht
  have : CharP k 3 := charP_localRes ..
  have : (V).IsElliptic := elliptic_modelR _ (by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    simp only [map_mul, map_ofNat, Nat.cast_ofNat]
    exact_mod_cast (mt (CharP.cast_eq_zero_iff k 3 (2*5)).mp (by decide)))
  let P : (grp V).pts O := aff V _ (-4) 6 (by
    norm_num [WeierstrassCurve.Affine.equation_iff, modelR, model])
  let i := (grp V).map (algebraMap O L) (f := algebraMap O O) (g := algebraMap O L) (by simp)
  have hi : Function.Injective i :=
    (grp V).map_injective_sep (IsFractionRing.injective O L) _
  have hP : IsOfFinAddOrder P := by
    apply hi.isOfFinAddOrder_iff.mp
    have h := ((E 5).mapPts (IsScalarTower.toAlgHom ℚ ℚ L)).isOfFinAddOrder ht
    rw [spike, map_pt] at h
    unfold i P
    rw [map_aff]
    unfold pt aff at h
    exact compareAff (modelR_eq ..).symm (by simp only [map_neg, map_ofNat])
      (by rw [map_ofNat, map_ofNat]) h
  have hd : P + P = 0 := by
    apply Wheel.Local.noSmallTor _ 3 (by simp) _ _ (hP.add hP)
    rw [map_add]
    unfold P GS.extend GS.mapPts
    rw [map_aff, dup_zero_iff (aff_ne_zero _ _ _ _)]
    rw [y_aff, x_aff]
    have h : (6 : k) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff k 3 6).mpr (by decide)
    rw [map_ofNat, h]
    simp [modelR, model]
  have hh := congrArg i hd
  rw [map_add, map_zero] at hh
  unfold i P at hh
  rw [map_aff, dup_zero_iff (aff_ne_zero _ _ _ _), y_aff] at hh
  norm_num [modelR, model] at hh

lemma rank_pos : 0 < (E 5).rank := by
  apply Nat.pos_of_ne_zero
  intro h
  have := AV.mordellWeil _ (E 5).toAV
  exact not_torsion (isOfFinAddOrder_iff_zsmul_eq_zero.mpr (Module.finrank_eq_zero_iff.mp h spike))

end

/-! ### Quartic character -/

local instance : Fact (1 < 5) := ⟨by decide⟩

abbrev F := CyclotomicField 5 ℚ
local instance : IsCyclotomicExtension {5} ℚ F := by
  rw [show (DivisionRing.toRatAlgebra : Algebra ℚ F) = CyclotomicField.algebra 5 ℚ
    from Subsingleton.elim ..]
  infer_instance
local notation "G" => Gal(F/ℚ)

open scoped ComplexConjugate

section
open IsCyclotomicExtension

def coeffTable (n : ℕ) : ℂ :=
  if n = 1 then 1 else if n = 2 then Complex.I else if n = 3 then -Complex.I else -1

lemma cases5 (i : (ZMod 5)ˣ) :
    i.val.val = 1 ∨ i.val.val = 2 ∨ i.val.val = 3 ∨ i.val.val = 4 := by
  have := ZMod.val_lt i.val
  have := mt (ZMod.val_eq_zero _).mp (Units.ne_zero i)
  omega

def quartic : (ZMod 5)ˣ →* ℂ where
  toFun i := coeffTable i.val.val
  map_one' := by rfl
  map_mul' i j := by
    rw [Units.val_mul, ZMod.val_mul]
    rcases cases5 i with h|h|h|h <;> rcases cases5 j with h'|h'|h'|h' <;>
      rw [h,h'] <;> norm_num [coeffTable]

def χ : G →* ℂ := quartic.comp (Rat.galEquivZMod 5 F).toMonoidHom

local notation "ζ" => zeta 5 ℚ F

def u := 1 + 2 * (ζ + ζ ^ 4)

lemma ζ_pow : ζ ^ 5 = 1 := (zeta_spec 5 ℚ F).pow_eq_one

lemma ζ_sum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
  simpa [Finset.sum_range_succ] using (zeta_spec 5 ℚ F).geom_sum_eq_zero (by decide)

lemma u_sq : u ^ 2 = 5 := by
  unfold u
  linear_combination 4 * ζ_sum + (8 + 4 * ζ^3) * ζ_pow

lemma char_sq (g : G) : g u = u ∧ χ g ^ 2 = 1 ∨ g u = -u ∧ χ g ^ 2 = -1 := by
  change _ ∧ coeffTable (Rat.galEquivZMod 5 F g).val.val ^ 2 = _ ∨
    _ ∧ coeffTable (Rat.galEquivZMod 5 F g).val.val ^ 2 = _
  simp only [u, map_add, map_one, map_mul, map_ofNat, map_pow,
    Rat.galEquivZMod_apply_of_pow_eq _ _ g ζ_pow]
  rcases cases5 (Rat.galEquivZMod 5 F g) with e|e|e|e <;>
    rw [e] <;> norm_num [coeffTable]
  · linear_combination 2 * ζ_sum + 2 * ζ^3 * ζ_pow
  · linear_combination 2 * ζ_sum + 2 * (ζ^7 + ζ^2) * ζ_pow
  · linear_combination (ζ^11 + ζ^6 + ζ) * ζ_pow

def ψ : G →* ℂ := (starRingEnd ℂ).toMonoidHom.comp χ

lemma char_cancel (g : G) : χ g * ψ g = 1 := by
  change let z := coeffTable (Rat.galEquivZMod 5 F g).val.val; z * conj z = 1
  unfold coeffTable
  split_ifs <;> simp

end

local instance : IsGalois ℚ F := IsCyclotomicExtension.isGalois {5} ℚ F

/-! ### Column and test for additional twist -/

local notation "Ω" => AlgebraicClosure ℚ
open scoped TensorProduct RepNotation

abbrev C := (E 1).toAV

attribute [local instance high] AlgebraicClosure.instAlgebra

def i : F →ₐ[ℚ] Ω := IsAlgClosed.lift

def char (α : G →* ℂ) : Representation ℂ G ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp α

def infl (α : G →* ℂ) :=
  (char α).pull (GalAbs.quotient i).toMonoidHom

lemma infl_apply (α : G →* ℂ) (g : GalAbs ℚ) (z : ℂ) :
    infl α g z = α (GalAbs.quotient i g) * z := rfl

def R : C.Reduction (char χ) :=
  .single C (.full _ (.singleton _ _))

lemma column (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    Nonempty (R.X.dual.projρVC ℓ (R.coeff 1) ≃ᵣ (C.ρVC ℓ).tprod (infl χ)) := by
  have h := R.tate i ℓ IsIdempotentElem.one
  rw [AV.dualCoeff_one] at h
  obtain ⟨f,hf⟩ := C.isogenous_dual
  exact ⟨h.some.symm.trans (((rangeRep.equivFull (map_one _)).trans
    (hf.equivVpC ℓ).symm).tensorEquiv (.refl _))⟩

def Test (α : G →* ℂ) (D : AV ℚ) :=
  ∃ j : C.pts Ω ≃+ D.pts Ω,
    ∀ g, ∃ n : ℤ, χ (GalAbs.quotient i g) * α (GalAbs.quotient i g) = n ∧
      ∀ x, g • j x = n • j (g • x)

lemma realize {α : G →* ℂ} {D : AV ℚ} (h : Test α D)
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    Nonempty (((C.ρVC ℓ).tprod (infl χ)).tprod (infl α) ≃ᵣ D.ρVC ℓ) := by
  obtain ⟨j,hj⟩ := h
  let t : C.Tp ℓ ≃ₗ[ℤ_[ℓ]] D.Tp ℓ :=
    .ofLinearMap (Tate.map j.toAddMonoidHom) (Tate.map j.symm.toAddMonoidHom)
      (by ext; simp) (by ext; simp)
  let f := (t.baseChange _ ℚ_[ℓ] _ _).baseChange _ ℂ _ _
  refine ⟨.ofLinearEquiv ((TensorProduct.rid ℂ _).trans
    ((TensorProduct.rid ℂ _).trans f)) ?_⟩
  intro g
  obtain ⟨n, hn, he⟩ := hj g
  have eq (x : C.VpC ℓ) : D.ρVC ℓ g (f x) = n • f (C.ρVC ℓ g x) := by
    induction x using TensorProduct.inductionOn with
    | add _ _ a b => simp [a,b,smul_add]
    | tmul c y =>
      induction y using TensorProduct.inductionOn with
      | add _ _ a b => simp only [TensorProduct.tmul_add, map_add, a,b, smul_add]
      | tmul d z =>
        have e : D.ρT ℓ g (t z) = n • t (C.ρT ℓ g z) := by
          ext k
          exact he _
        simp [f, e, TensorProduct.tmul_smul]
  intro x
  induction x using TensorProduct.inductionOn with
  | add _ _ a b => simp only [map_add, a, b]
  | tmul y b =>
    induction y using TensorProduct.inductionOn with
    | add _ _ a b => simp only [TensorProduct.add_tmul, map_add, a, b]
    | tmul x a =>
      simp [infl_apply, eq, ← mul_smul]
      rw [← Int.cast_smul_eq_zsmul ℂ, ← mul_smul, ← hn]
      congr 1
      ring

lemma euler {α : G →* ℂ} {D : AV ℚ} (h : Test α D) :
    R.X.twistEuler (R.proj 1) (infl α) = D.euler := by
  funext v
  let := padicComplex (auxPrime v)
  exact frobPoly_equiv true
    (((column (auxPrime v)).some.tensorEquiv (.refl _)).trans (realize h _).some) v

/-! ### Curve matches -/

lemma negative : Test ψ C :=
  ⟨.refl _, fun g => ⟨1, by rw [char_cancel, Int.cast_one], by simp⟩⟩

lemma positive : Test χ (E 5).toAV := by
  have h := congrArg i u_sq
  rw [map_pow,map_ofNat] at h
  let f := twist 1 5 (i u) (by rw [show 4 = 2 * 2 from rfl, pow_mul,h]; norm_num)
  refine ⟨f, fun g => ?_⟩
  have hg := (GalAbs.quotient_apply i g u).symm
  rcases char_sq ((GalAbs.quotient i) g) with ⟨hu,hc⟩|⟨hu,hc⟩
  case' inl => refine ⟨1, by simpa [sq] using hc, fun P => ?_⟩
  case' inr => refine ⟨-1, by simpa [sq] using hc, fun P => ?_⟩
  all_goals
    simp only [neg_smul,one_smul]
    rcases eq_or_ne P 0 with rfl|hp
    · simp
    apply xy_ext (by simpa [smul_eq_zero_iff_eq, f.map_eq_zero_iff])
      (by simpa [smul_eq_zero_iff_eq, f.map_eq_zero_iff]) <;>
      simp [f,hg,hu]
  ring

/-! ### Conclusion -/

open BSDSpec BSDSpec.Abelian BSDSpec.P8

def e : R.X.spec.Coeff := (coeffEquiv _).symm (R.proj 1)

lemma idem : IsIdempotentElem e := (R.proj_idem IsIdempotentElem.one).map _

lemma matchCurve {α : G →* ℂ} {D : AV ℚ} (h : Test α D) :
    ∃ L, IsArtin R.X.spec e (char α) L ∧ ∃ c, L.HasLeading D.rank c := by
  refine ⟨ofCovariant D.euler, (isArtin_iff _ _ _ i idem _).mpr ?_, _,
    (leading_iff ..).mpr (P7.strong_bsd D)⟩
  rw [e, AlgEquiv.apply_symm_apply, ← euler h]
  rfl

lemma result : Variance := by
  obtain ⟨L,hL,c,hc⟩ := matchCurve positive
  refine ⟨F, inferInstance, inferInstance, inferInstance, R.X.spec, e, char χ, char ψ,
    ?_, idem, fun g => ?_, ?_, L,hL,_,c, rank_pos,hc⟩
  · exact R.X.spec_isAV
  · change conj (χ g) * 1 = conj (χ g * 1)
    rw [mul_one,mul_one]
  · rw [← show C.rank = 0 from Star.rank_one]
    exact matchCurve negative

end BSD.P8.Variance

public theorem BSDSpec.P8.variance : BSDSpec.P8.Variance := BSD.P8.Variance.result

end OAI.NumberTheory.BirchSwinnertonDyer
