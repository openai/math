module

import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VFlag
import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coefficients.Boundary
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthCriterion
import OAI.AlgebraicGeometry.ZilberPink.Period.TransitionBound

/-!
# Interior brass: a coefficient system on the page

Using the passenger transport. Connection directly by pulling back
logarithmic forms and the marking plot chain rule.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : Pink.System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)
variable {E sng k}
open Tangent Jacobi.Dyadic Period
open Coefficients KaehlerDifferential

namespace Leaf
variable (L : Leaf E k)

def dyad (x y) := L.painted_big.ride (L.mast_loc x) (L.mast_loc y)

abbrev coin (x y) (e : L.V.H.loc x = L.V.H.loc y) :=
  emb _ (L.dyad x y (L.V.H.dock e))

lemma inserts (x y e) :
    L.coin x y e ∈ B.Γ ∧ B.act (L.coin x y e) (L.mast x) = L.mast y := by
  obtain ⟨g,m,h⟩ := (DomainLaws.proj_fiber ..).mp
    (show B.π (L.mast x) = B.π (L.mast y) by rw [L.mast_loc,L.mast_loc,e])
  rw [coin,dyad,L.painted_big.dock _ _ e m h]; exact ⟨m,h⟩

lemma slide (x y e) : ∃ g, GeneralLinearGroup.map (algebraMap ℤ ℂ) g = (L.coin x y e).val :=
  B.dress.crisp.integral (L.inserts ..).1

def slid (x y e) := GeneralLinearGroup.map (algebraMap ℤ ℚ) (L.slide x y e).choose

lemma slide_complex (x y e) :
    GeneralLinearGroup.map (algebraMap ℚ ℂ) (L.slid x y e) = (L.coin x y e).val := by
  rw [slid,← MonoidHom.comp_apply,← GeneralLinearGroup.map_comp, ← IsScalarTower.algebraMap_eq]
  exact (L.slide ..).choose_spec

def raw : ArithmeticSystem 2 L.V.H B.P.n where
  tr x y p := (L.dyad x y p).val
  shift := L.slid
  continuous_tr _ _ := continuous_subtype_val.comp (L.painted_big.continuous_ride _ _)
  tr_trans x y z p q := congrArg Subtype.val (L.painted_big.trans _ (L.mast_loc y) _ p q)
  tr_sail x y p := by
    obtain ⟨a⟩ := p
    exact congrArg Subtype.val (L.painted_big.sail _ _ (a.map _) (a.map L.mast.continuous)
      (fun i => L.mast_loc (a i)))
  tr_dock x y e := dmap_injective (by rw [Scene.dmap_rat,L.slide_complex]; rfl)

lemma shift_complex {x y} (e : L.V.H.loc x = L.V.H.loc y) {g} (m : g ∈ B.Γ)
    (h : B.act g (L.mast x) = L.mast y) :
    GeneralLinearGroup.map (algebraMap ℚ ℂ) (L.raw.shift x y e) = g.val :=
  (L.slide_complex x y e).trans (congrArg Subtype.val (L.painted_big.dock _ _ e m h))

lemma four : LevelFour L.raw :=
  fun _ _ _ => L.painted_big.mem ..

lemma home (x) : k.C.p (L.mast x) = L.canvas (L.openPart.loc.pt (L.V.H.loc x)) := by
  rw [← L.big_eq,← L.mast_loc]; rfl

lemma stage (x) : k.C.p (L.mast x) ∈ k.P.U := by rw [L.home]; exact L.mem _

def bell (x : L.V.H.Mark) : GL B.P.n ℂ := (k.P.unit (L.stage x)).unit

lemma pair_unit : IsUnit L.pairing := by
  rw [Matrix.isUnit_iff_isUnit_det]
  refine unit_hall L.W.H (fun x => ?_)
  change x.toRingHom _ ≠ 0
  rw [← isUnit_iff_ne_zero,x.toRingHom.map_det, ← Matrix.isUnit_iff_isUnit_det]
  change IsUnit (L.pairing.map x)
  rw [L.pairing_eq]; exact k.P.nondeg (L.mem _)

def hole (i) := L.openPart.loc.ψ (L.z i)

lemma holes (x) : L.V.H.eval x ∘ L.hole = k.P.z (k.C.p (L.mast x)) := by
  rw [L.home, ← L.z_eq]; rfl

lemma unit (i) : IsUnit (if i ∈ k.P.b then L.hole i else 1) := by
  split
  · exact isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem L.z ‹_›)) L.openPart.unit
  · exact isUnit_one

def interiorFactor : Matrix B.P.n B.P.n Ω[L.V.H.A⁄ℚ] :=
  of fun i j => ∑ b, (L.openPart.loc.ψ (L.A b i j) * (L.unit b).unit⁻¹.val) •
      D ℚ L.V.H.A (L.hole b)

def brass : Coeff L.V.H B.P.n where
  toArithmeticSystem := L.raw
  w := 0
  grade := k.P.grade
  P := L.bell
  B := B.hp.stage.B
  J := GeneralLinearGroup.map L.openPart.loc.ψ L.pair_unit.unit
  c := 1
  omega := L.interiorFactor

variable (g : PeriodBounds.MarkedSystems.Plot L.V.H)

lemma hol : HolAt (L.mast ∘ g.pt) 0 := by
  have c := ((k.P.chart (L.stage (g.pt 0))).coord.holIsoAt.comp
    (k.C.holIsoAt _)).holImmersionAt
  apply (c.regAt_comp_iff (p := L.mast ∘ g.pt) (z := 0) (L.mast.continuous.continuousAt.comp g.cont)).mp
  simp_rw [Function.comp_def, ← L.holes]
  exact regAt_pi.mpr fun i => holAt_iff.mpr (g.hol (L.hole i))

lemma fits :
    HasDerivAt (fun z => (L.bell (g.pt z)).val)
      ((L.bell (g.pt 0)).val * (L.interiorFactor.map g.hit)) 0 := by
  have h := k.P.conn _ (L.hol g) (L.stage _)
  simp_rw [Function.comp_apply, ← L.holes, Function.comp_apply] at h
  refine h.congr_deriv (congrArg (_ * ·) ?_)
  ext i j
  rw [Matrix.sum_apply, Matrix.map_apply,interiorFactor,of_apply,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul,L.home,← L.A_eq,Matrix.map_apply,
    (g.der _).deriv, g.hit.map_smulₛₗ,map_mul,map_units_inv,IsUnit.unit_spec,
    apply_ite (L.V.H.eval _),map_one,smul_eq_mul,div_eq_mul_inv]
  ac_rfl

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

lemma brass_pure (x) : L.brass.B.Pure (L.brass.flag x) :=
  (congrArg _ (k.P.flag (L.stage x))).mp (B.hp.stage.pure_F _)

lemma good [GrowthCriterion] : L.brass.Good where
  P_eq x y e := by
    obtain ⟨m,h⟩ := L.inserts x y e
    apply Units.ext
    change k.P.e (L.mast y) = (GeneralLinearGroup.map _ (L.slid x y e)).val * k.P.e _
    rw [← h,k.eqvt (L.stage _) m,L.slide_complex]
  anti x := ⟨(L.brass_pure x).positive,fun p v => by
    rw [show L.brass.w - p + 1 = 1 - p by change 0 - _ + _ = _; omega]
    exact (L.brass_pure x).orth_iff.symm⟩
  sign := by
    rw [show L.brass.w = 0 from rfl,zpow_zero,one_smul]
    exact (L.brass_pure L.V.H.zero).symm
  pol x := by
    rw [show L.brass.c.val = 1 from rfl,one_smul]
    exact (k.P.pairing (L.stage x)).trans (by rw [L.home, ← L.pairing_eq]; rfl)
  integral := L.four.integral
  bettiIntegral _ _ _ := ⟨_,rfl⟩
  fits g i j := hasDerivAt_pi.mp (hasDerivAt_pi.mp (L.fits g) i) j
  moderate := GrowthCriterion.interior _ _ L.mast.continuous L.mast_loc _ (fun _ => rfl)
  griff i j h := by
    have e a : L.A a i j = 0 := ext_hall L.W.H fun x => by
      rw [map_zero]
      exact (congrArg (fun M => M i j) (L.A_eq x a)).trans (k.P.griff (L.mem _) _ _ _ h)
    change L.interiorFactor i j = 0
    simp [interiorFactor,e]

end Leaf
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
