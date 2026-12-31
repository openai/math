module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Places
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
public import OAI.NumberTheory.Langlands.EulerBasic
import OAI.NumberTheory.Langlands.EulerData.ExplicitEuler
import OAI.NumberTheory.Langlands.RegBasic
import OAI.NumberTheory.Langlands.FinPlace.Residue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Cutoff
public import OAI.NumberTheory.Langlands.FullArchContact.ArchContact
public import OAI.NumberTheory.Langlands.LocalBasic
public import OAI.ArithmeticGeometry.Langlands.ArchKernel.ShiftLaw.Law
public import OAI.NumberTheory.Langlands.FundamentalCurve.FiniteReg
import OAI.NumberTheory.Langlands.URep.CylChar
import OAI.NumberTheory.Langlands.UOpsOps

/-!
# Character formula (P2 Thm 26.2.1)

We already use the regularized local sum at this stage (P3 §27; `Reg.Laws.field`),
with the calibration performed over ℚ in obtaining the wave identity. Thus the
field character formula is simultaneously the assembly of those local regularized
contributions for the base number field; the finite calculation (`FiniteReg`)
includes discriminant contribution of the omitted time-zero terms outside the
field subgroup. No need here for a separate calibration per field.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open ArithmeticGeometry.Langlands

open _root_.NumberField
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K] (D : EulerData K)

private theorem sum_archHalf (h : ℝ → ℂ) :
    ∑ v, ArchKernel.archHalf (D.arch v) h = ArchKernel.archHalf D.shifts h := by
  classical
  unfold ArchKernel.archHalf shifts
  generalize (Finset.univ : Finset (InfinitePlace K)) = s
  induction s using Finset.induction_on <;> simp_all

theorem placeSum {a : FinPlace K → ℂ}
    (ha : HasSum a (Real.log D.conductor : ℂ))
    (h : ℝ → ℂ) (hs : Summable (D.primeTerm h))
    (hs' : Summable (D.primeTerm (fun x ↦ conj (h (-x)))))
    (B : Place K → ℂ)
    (bf : ∀ v : FinPlace K,
      B v = (∑' m, D.primeTerm h (v,m)) +
        conj (∑' m, D.primeTerm (fun x ↦ conj (h (-x))) (v,m)) - a v * h 0)
    (bi : ∀ v : InfinitePlace K,
      B v = ArchKernel.archHalf (D.arch v) h +
        conj (ArchKernel.archHalf (D.arch v) (fun x ↦ conj (h (-x))))) :
    HasSum B (D.trace h) := by
  let h' := fun x ↦ conj (h (-x))
  let cf := (∑' p, D.primeTerm h p) + conj (∑' p, D.primeTerm h' p) - Real.log D.conductor * h 0
  let ci := ArchKernel.archHalf D.shifts h + conj (ArchKernel.archHalf D.shifts h')
  have eq : D.trace h = cf + ci := by
    simp only [trace, half, cf, ci, ArchKernel.archHalf, h', map_add, map_sub, map_mul,
      map_div₀, Complex.conj_ofReal, map_ofNat, neg_zero, starRingEnd_self_apply]
    ring
  rw [eq]
  have fi : HasSum (fun v : FinPlace K ↦ B v) cf := by
    simp_rw [bf]
    dsimp only [cf, h']
    rw [hs.tsum_prod, hs'.tsum_prod]
    exact (hs.prod.hasSum.add (Complex.hasSum_conj'.mpr hs'.prod.hasSum)).sub (ha.mul_right _)
  have ar : HasSum (fun v : InfinitePlace K ↦ B v) ci := by
    simp_rw [bi]
    dsimp only [ci]
    rw [← sum_archHalf, ← sum_archHalf]
    exact (hasSum_fintype _).add (Complex.hasSum_conj'.mpr (hasSum_fintype _))
  apply Place.equivSum.symm.hasSum_iff.mp
  exact .sum fi ar

end OAI.NumberTheory.Langlands.EulerData

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Langlands

open _root_.NumberField _root_.Filter _root_.MeasureTheory Langlands.TimeGroup
open scoped ContDiff ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} (E : URep.Class (ZF K ι))

private abbrev cf (h : ℝ → ℂ) (z : ZF K ι) : ℂ :=
  h z.1.toAdd * E.dual.char z

private theorem cf_test {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    CylTest (cf E h) :=
  (cylTest_of_time hd hc).mul_right E.dual.urep.cylSmooth_char

private theorem cf_central (h : ℝ → ℂ) (a z : ZF K ι) :
    cf E h (a * z * a⁻¹) = cf E h z := by
  simp only [cf, E.dual.char_conj]
  rw [show (a * z * a⁻¹).1 = z.1 by
    change a.1 * z.1 * a.1⁻¹ = z.1
    rw [mul_comm a.1, mul_inv_cancel_right]]

variable [Stabilizers K] [FullLocal K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

omit [FullLocal K] in
private theorem choice_reg (f : ZF K ι → ℂ) (hf : ∀ a z, f (a*z*a⁻¹) = f z)
    (x y : PlacePt K) (he : x.place ι = y.place ι) :
    x.reg (extend (KF K ι) f) = y.reg (extend (KF K ι) f) := by
  obtain ⟨a,rfl⟩ := (PlacePt.place_eq_place ..).mp he
  rw [PlacePt.reg_smul_pt]
  congr 1
  funext z
  let H := KF K ι
  change extend H f z = extend H f (incl H a * z * (incl H a)⁻¹)
  by_cases hz : z.2 ∈ H
  · obtain ⟨z,rfl⟩ := (mem_range_incl ..).mpr hz
    rw [← map_inv, ← map_mul, ← map_mul, extend_incl, extend_incl, hf]
  · rw [extend_eq_zero _ _ hz, extend_eq_zero]
    intro h
    obtain ⟨z',hz'⟩ := (mem_range_incl ..).mpr h
    refine hz ((mem_range_incl ..).mp ⟨a⁻¹*z'*a, ?_⟩)
    rw [map_mul, map_mul, map_inv, hz']
    group

open ArithmeticGeometry.Langlands.ArchKernel Langlands.LocalWeil

/-- Regularized contribution at a chosen archimedean place. -/
public theorem archReg [FullLocalBasic K] [FullArchContact K] [Reg.Cutoff K] [ShiftLaw]
    {v : InfinitePlace F} (P : Prolong K ι v)
    {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    (absDegree v.Comp : ℂ) * P.pt.reg (extend (KF K ι) (fun z ↦ h z.1.toAdd * E.dual.char z)) =
      archHalf (E.toParam.comp P.locInf).shifts h +
      conj (archHalf (E.toParam.comp P.locInf).shifts (fun x ↦ conj (h (-x)))) := by
  let e := E.comp P.locInf
  have ep : e.toParam = E.toParam.comp P.locInf :=
    Param.ext (by ext; simp [e])
  have idw (w : LocalWeil v.Comp) :
      cf E h (P.locInf w) = h (ntime _ w).toAdd * conj (e.char w) := by
    rw [cf, E.char_dual, E.char_inv, P.time_locInf, show e = _ from rfl,
      E.char_comp]
  have id1 : cf E h 1 = h 0 * conj (e.char 1) := by simpa using idw 1
  apply tendsto_nhds_unique (Reg.Cutoff.infinite v P (cf_test E hd hc))
  rw [← ep]
  refine (ShiftLaw.full _ e h hd hc).congr (fun δ ↦ ?_)
  dsimp only
  congr 1
  · rw [FullArchContact.formula, setIntegral_map
      (measurableSet_lt measurable_const (by fun_prop))
      (cf_test E hd hc).continuous.aestronglyMeasurable
      (map_continuous _).measurable.aemeasurable]
    simp only [Set.preimage_ofPred_eq, P.time_locInf, idw]
  · rw [id1]
    change _ = _ * (2 * normConst δ) * _
    ring

variable (K) in
public theorem characterLaw [Wave K] [PlaceLaw K] [Reg.Laws K] : CharacterLaw K where
  formula {_} _ _ {ι} E h hd hc :=
    (Reg.Laws.field (fun v ↦ (Prolong.std K ι v).pt) (fun _ ↦ Prolong.place _)
      (cf_test E hd hc) (cf_central E h)).trans
      ((PlaceLaw.formula E h hd hc).sum _ (fun _ => Prolong.place _)).tsum_eq

variable [FullLocalBasic K] [PrimeDistribution K] [ParamFamily.EulerTheory]

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] in
public theorem hasSum_finiteLog :
    HasSum (finiteLog E) (Real.log E.euler.conductor : ℂ) := by
  have ha := ParamFamily.eulerLaws.hasSum_augArtin E.toParam.fullFamily_compatibleDim
    E.toParam.fullFamily_almostUnramified
  rw [← ParamFamily.log_euler_conductor] at ha
  refine (Complex.hasSum_ofReal.mpr ha).congr_fun (fun v => ?_)
  rw [finiteLog, Param.augArtin, v.resCard_comp,
    E.toParam.fullFamily_compatibleDim.finite]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast]
  rw [mul_comm (absDiffExp _ : ℂ)]
  rfl

variable [Reg.Cutoff K] [FullArchContact K] [ShiftLaw]
  [FiniteReg K]

variable (K) in
public theorem placeLaw : PlaceLaw K where
  formula {F} _ _ {ι} E h hd hc := by
    have he (v) (x : PlacePt K) (hx : x.place ι = v) :
        placeTerm E h v x = placeTerm E h v (Prolong.std K ι v).pt :=
      congrArg ((absDegree v.Comp : ℂ) * ·) (choice_reg _ (cf_central E h) x _
        (hx.trans (Prolong.place _).symm))
    have hf (v : FinPlace F) (x : PlacePt K) (hx : x.place ι = v) :
        placeTerm E h v x =
          (∑' m, E.euler.primeTerm h (v,m)) +
          conj (∑' m, E.euler.primeTerm (fun z => conj (h (-z))) (v,m)) -
          finiteLog E v * h 0 := by
      rw [he _ x hx]
      have hu (z) : E.toParam.char z⁻¹ = conj (E.toParam.char z) := by
        rw [E.char_toParam, E.char_inv]
      have hreg := FiniteReg.formula (Prolong.std K ι v) E.toParam hu h
      dsimp only at hreg
      rw [show (fun z ↦ h z.1.toAdd * E.toParam.char z⁻¹) = cf E h by
        funext z; rw [cf, E.char_toParam, E.char_dual]] at hreg
      exact hreg (cf_test E hd hc)
    have ha (v : InfinitePlace F) (x : PlacePt K) (hx : x.place ι = v) :
        placeTerm E h v x =
          archHalf (E.euler.arch v) h +
          conj (archHalf (E.euler.arch v) (fun z => conj (h (-z)))) :=
      (he _ _ hx).trans (archReg E (Prolong.std K ι v) hd hc)
    refine ⟨hf, ha, fun x hx => ?_⟩
    exact E.euler.placeSum (hasSum_finiteLog E) h
      (E.euler.summable_primeTerm_of_compact hc)
      (E.euler.summable_primeTerm_of_compact
        ((hc.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero _)))
      _ (fun v => hf v _ (hx v)) (fun v => ha v _ (hx v))

end OAI.NumberTheory.Langlands.FundamentalCurve
