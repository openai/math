module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.BoundaryPeriods
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.PeriodSystem
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthCriterion
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.AdaptedFrame
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.Derivative
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.Connection
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback

/-!
# The Good property for BoundaryPeriods and its pullbacks

 Uses the play/spot derivative and
inverse identities, and the moderate-growth issue is via
`GrowthCriterion`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix Set Filter _root_.Topology

open Pink AG PurePeriod Period
open scoped Matrix.Norms.Operator

variable [DomainLaws] [PureDomainLaws] [HodgeRealization]
  {s : System} {J : PointedDomain} {S B : Flank s}
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {sng : JacobiPresentation s J S B} {k : GeometricPeriods B}
  {r : Scene E sng k} {c : IntegralCoordinates sng.toScore} {t : Tune r c}
  (a : BoundaryPeriods r c t)

abbrev here (x) := r.spot (a.loc x)
abbrev songAt (x) := (here a x).play

lemma good (x) : (songAt a x).Good c.toRateQuotient t.cut := t.good _

abbrev lvl (t : Tune r c) := tone k.P.grade ∘ t.cut.f

open FlagInterpolation

lemma weight_flag (x p) : (a.V.fiber x).W p = std (-c.wt) (-p) := by
  ext v
  rw [a.fiber,c.adapted,mem_std]
  simp

lemma hodge_flag (x) : (a.V.fiber x).F = push (a.V.P x).val (std (lvl t)) := by
  rw [a.fiber,a.period]
  exact (songAt a x).adapted _ _ (good a x)

open KaehlerDifferential

def inkForm (t : Tune r c) : Matrix c.t c.t Ω[r.X.A⁄ℚ] :=
  .of fun i j => ∑ u, t.ink u i j • D ℚ r.X.A (r.w u)

lemma sparse (t : Tune r c) (i j : c.t) (h : lvl t i < lvl t j - 1) : inkForm t i j = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  have : t.ink u i j = 0 := by
    refine ext_hall r.X.H fun p => ?_
    rw [map_zero]
    change (t.ink u).map p i j = _
    rw [t.ink_eq]
    refine t.cut.echo_shift (i := -1) (t.good p) (fun {l m} h' => ?_) ?_
    · exact k.ink_griff (r.side p).mem _ _ l m (by omega)
    · change lvl t i - lvl t j < -1
      omega
  rw [this,zero_smul]

private lemma hit (g : MarkedSystems.Plot r.X.H) :
    (inkForm t).map g.hit =
      t.cut.echo (songAt a (g.pt 0)).A
        (∑ i, deriv (fun z => (here a (g.pt z)).w i) 0 •
          k.ink (here a (g.pt 0)).v (here a (g.pt 0)).w i) := by
  rw [Cut.echo_sum]
  ext j m
  simp only [inkForm, map_apply, of_apply, map_sum, Matrix.sum_apply, Matrix.smul_apply,
    map_smulₛₗ, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  exact congrArg₂ _ (g.der (r.w i)).deriv.symm
    (congrArg (fun M => M j m) (t.ink_eq _ i))

lemma fits : a.V.Fits (inkForm t) := by
  intro g
  suffices d : HasDerivAt (fun z => (a.V.P (g.pt z)).val)
      ((a.V.P (g.pt 0)).val * (inkForm t).map g.hit) 0 from
    fun i => hasDerivAt_pi.mp (hasDerivAt_pi.mp d i)
  simp_rw [a.period]
  rw [hit a]
  refine Play.deriv c.toRateQuotient t.cut (fun z => songAt a (g.pt z)) (good a _) ?_
  exact Spot.stroke (d := fun z => here a (g.pt z))
    (a.f.continuous.continuousAt.comp g.cont)
    (analyticAt_pi_iff.mpr fun i => g.hol (r.w i))

lemma sound : a.V.Sound :=
  sound_of_adapted (fits a) (sparse t) (hodge_flag a)

lemma moderate [GrowthCriterion] : Coefficients.Moderate a.V.P := by
  intro X _ _ _ x hc hs g hg
  obtain ⟨p,q⟩ := GrowthCriterion.shore r a.f a.f.continuous a.loc x hc hs g hg
  have b : g.Pair (fun z => (songAt a (x z)).R) :=
    -- cf. moderate in FlagGeneration.Coefficients.{Tensor,Dual}
    ⟨fun i j => (q j.1 i.1).mul (p i.2 j.2), fun i j => (p j.1 i.1).mul (q i.2 j.2)⟩
  refine ⟨?_,?_⟩
  · exact (((g.mat_const c.β).mul b.1).mul (g.mat_const t.cut.incl)).congr
      (fun z => (a.period _).symm)
  · refine (((hg.mat t.out).mul b.2).mul (g.mat_const c.α)).congr (fun z => ?_)
    change (t.out.map (r.X.H.loc (x z)) * _) * _ = (a.V.P (x z))⁻¹.val
    rw [t.out_eq,Matrix.coe_units_inv (a.V.P _),a.period]
    exact ((songAt a _).inverse _ _ (good a _)).symm

lemma wrap_pull [GrowthCriterion] {H : Hall} (g : Pass H r.X.H) :
    ∃ i, ∃ b : Box i (a.V.pull g), b.X.Good :=
  wrap _ ((sound a).pull g) (Coefficients.Moderate.pull (moderate a) g)
    (fun _ _ _ => a.four _ _ _) c.wt (lvl t)
    (fun _ => weight_flag a _) (fun _ => hodge_flag a _)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
