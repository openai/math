module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.GenericPunctures
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Moderate
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Localization
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.AnalyticCoordinates

/-!
# Analytic meridians at the punctures
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

open Filter _root_.Topology PurePeriod
open scoped Matrix.Norms.Operator

def chart : Option ℂ → ℂ → ℂ
| some c => fun w => c + w
| none => fun w => w⁻¹

variable {s : P.Strip} {p : P.H.Pt} {c : Option ℂ}

open Geo

lemma avoid {g : ℂ[X]} (h : g ≠ 0) : ∀ᶠ z in high, g.eval (chart c (q z)) ≠ 0 := by
  have i : Function.Injective (chart c) := by
    cases c
    · exact inv_injective
    · exact add_right_injective _
  apply (i.tendsto_cofinite.comp (tendsto_q.mono_right (nhdsNE_le_cofinite _)))
    (show {x | g.IsRoot x}ᶜ ∈ cofinite by simpa using finite_setOfPred_isRoot h)

lemma chart_eval (c : Option ℂ) (g : ℂ[X]) :
    MeromorphicAt (fun w => g.eval (chart c w)) 0 ∧
      SA Set.univ (fun w => g.eval (chart c w)) := by
  have h : MeromorphicAt (chart c) 0 ∧ SA Set.univ (chart c) := by
    cases c
    · exact ⟨analyticAt_id.meromorphicAt.inv, SA.self.inv⟩
    · exact ⟨analyticAt_const.meromorphicAt.add analyticAt_id.meromorphicAt, SA.const_univ.add SA.self⟩
  induction g using Polynomial.induction_on' with
  | add _ _ a b =>
    simp_rw [eval_add]
    exact ⟨a.1.add b.1, a.2.add b.2⟩
  | monomial n x =>
    simp_rw [eval_monomial]
    exact ⟨analyticAt_const.meromorphicAt.mul (h.1.pow n),SA.const_univ.mul (h.2.pow n)⟩

variable {a : ℂ → s.total.H.Mark}

lemma Over.eval {y} (o : Over s p y a) :
    ∀ᶠ z in high, ∀ g, s.total.H.eval (a z) (s.ringMap g) =
      (g.map p.toRingHom).eval (y z) := by
  filter_upwards [o] with z hz g
  rw [← hz.1, ← hz.2]
  exact s.ringMap_apply ..

lemma denom (s : P.Strip) (x : s.total.A) :
    ∃ (N : ℕ) (g : P.A[X]), x * s.ringMap (s.poly ^ N) = s.ringMap g := by
  let := s.ringMap.toAlgebra
  let : IsLocalization.Away s.poly s.total.A := s.loc
  obtain ⟨⟨g,⟨_,N,rfl⟩⟩,e⟩ := IsLocalization.surj (Submonoid.powers s.poly) x
  exact ⟨N,g,e⟩

lemma Over.simple (o : Over s p (chart c ∘ q) a) : Simple a := by
  intro x
  obtain ⟨N,g,e⟩ := denom s x
  have b := chart_eval c (g.map p.toRingHom)
  have d := chart_eval c ((s.poly ^ N).map p.toRingHom)
  refine ⟨_,b.1.div d.1,b.2.div d.2,?_⟩
  filter_upwards [o.eval] with z hz
  simp only [Pi.div_apply]
  simp only [Function.comp_apply] at hz
  rw [← hz, ← hz]
  have i : IsUnit (s.ringMap (s.poly ^ N)) := by rw [map_pow]; exact s.unit.pow _
  rw [eq_div_iff (i.map _).ne_zero, ← map_mul, e]

lemma chart_hol (c : Option ℂ) (z : ℂ) :
    AnalyticAt ℂ (chart c ∘ q) z := by
  have t : AnalyticAt ℂ q z := by
    rw [show q = _ from funext q_eq_exp]
    exact (analyticAt_const.mul analyticAt_id).cexp
  cases c
  · exact t.inv (q_ne z)
  · exact analyticAt_const.add t

private lemma hol {x : ℂ → s.total.H.Pt} (e : ∀ᶠ z in high,
    s.base.pt (x z) = p ∧ x z s.z = chart c (q z)) :
    ∀ᶠ z in high, ∀ b, AnalyticAt ℂ (fun u => x u b) z := by
  filter_upwards [high_nhds e] with z hz
  refine s.total.analyticAt ?_
  rintro (_|i)
  · exact (chart_hol c z).congr (hz.mono fun _ e => e.2.symm)
  · refine (show AnalyticAt ℂ (fun _ => P.coord p i) z from analyticAt_const).congr ?_
    filter_upwards [hz] with w hw
    rw [← hw.1, s.base_coord]
    rfl

lemma Over.glass (o : Over s p (chart c ∘ q) a)
    (h : ∀ᶠ z in high, ContinuousAt a z) : ∀ᶠ z in high, Glass a z := by
  filter_upwards [h, hol (x := fun z => s.total.H.loc (a z)) o] with z hz k
  exact ⟨hz,k⟩

lemma meridian (h : s.eval p ≠ 0) (V : ArithmeticSystem 2 s.total.H n) (c : Option ℂ) :
    ∃ a M, Meridian V a M ∧ Over s p (chart c ∘ q) a := by
  classical
  let w := chart c ∘ q
  let X (y) := if k : s.Good p y then s.make p y k else s.total.H.a
  let x := X ∘ w
  have g : ∀ᶠ z in high, s.Good p (w z) := avoid h
  have e : ∀ᶠ z in high, s.base.pt (x z) = p ∧ x z s.z = w z := by
    filter_upwards [g] with z hz
    simp [x,X,hz,s.make_base,s.make_z]
  have ind : IsInducing (fun t : s.total.H.Pt => (t : _ → ℂ)) := ⟨rfl⟩
  have k : ∀ᶠ z in high, ContinuousAt x z := by
    filter_upwards [hol e] with z hz
    exact ind.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun b => (hz b).continuousAt)
  obtain ⟨a,ca,la⟩ := high_lift k
  have pe : ∀ᶠ z in high, s.total.H.loc (a z) = s.total.H.loc (a (z+1)) := by
    filter_upwards [la,high_step.eventually la] with z l r
    simp [l,r,x,w,q_step]
  obtain ⟨M,m⟩ := exists_meridian V ca pe
  refine ⟨a,M,m,?_⟩
  filter_upwards [la,e] with z l hz
  exact ⟨(congrArg _ l).trans hz.1,(congrArg (fun t => t s.z) l).trans hz.2⟩
