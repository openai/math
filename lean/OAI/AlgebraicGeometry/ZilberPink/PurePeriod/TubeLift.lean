module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Radius
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PeriodQuotientBasic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Lift to a tube
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG

/-- Lift from a product of upper half planes with monodromy. -/
structure TubeLift {s : PureDomain} (V : PeriodQuotient s) (I : Type) [DecidableEq I] [Fintype I] where
  f : (I → ℂ) → s.D
  hol : ∀ z, High 0 z → HolAt f z
  γ : I → s.G
  mem : ∀ i, γ i ∈ V.Γ
  step : ∀ z, High 0 z → ∀ i, f (z + Pi.single i 1) = γ i • f z

variable {s : PureDomain}

lemma PeriodQuotient.eqOn {Y : Type*} [TopologicalSpace Y] {U : Set Y} {f g : Y → s.D}
    (V : PeriodQuotient s) (hU : IsPreconnected U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : EqOn (V.p ∘ f) (V.p ∘ g) U) :
    ∃ a ∈ V.Γ, EqOn (fun y => a • f y) g U := by
  rcases U.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · exact ⟨1,V.Γ.one_mem,eqOn_empty ..⟩
  obtain ⟨a,ha,e⟩ := (V.fiber _ _).mp (h hy)
  exact ⟨a,ha,V.cover.eqOn_of_comp_eqOn hU ((s.continuous_smul a).comp_continuousOn hf)
    hg (fun _ hz => (V.p_smul ha _).trans (h hz)) hy e⟩

lemma PeriodQuotient.lift {Y : Type} [TopologicalSpace Y] [Plots Y]
    {U : Set Y} [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (V : PeriodQuotient s) {g : Y → V.X} (hU : IsOpen U) (hg : ∀ y ∈ U, HolAt g y) :
    ∃ f, (∀ y ∈ U, HolAt f y) ∧ EqOn (V.p ∘ f) g U := by
  classical
  have c : Continuous (U.domRestrict g) := continuousOn_iff_continuous_domRestrict.mp
    fun y hy => (hg y hy).continuousAt.continuousWithinAt
  obtain ⟨y⟩ := (inferInstance : Nonempty U)
  obtain ⟨d,hd⟩ := V.surj (g y)
  obtain ⟨a,-,e⟩ := (V.cover.existsUnique_continuousMap_lifts ⟨_,c⟩ y d hd).exists
  let f y := if h : y ∈ U then a ⟨y,h⟩ else d
  have eqn : EqOn (V.p ∘ f) g U := fun z hz => by
    rw [Function.comp_apply, show f z = _ from dite_eq_left hz]
    exact congrFun e ⟨z,hz⟩
  have cf : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict, show U.domRestrict f = a from
      funext fun z => dite_eq_left z.property]
    exact a.continuous
  exact ⟨f, fun z hz => ((V.holIsoAt _).holImmersionAt.regAt_comp_iff
    (cf.continuousAt (hU.mem_nhds hz))).mp
      ((hg z hz).congr (eqn.eventuallyEq_of_mem (hU.mem_nhds hz)).symm),eqn⟩

variable {V : PeriodQuotient s} {I : Type} [DecidableEq I] [Fintype I]

omit [DecidableEq I] [Fintype I] in
lemma convex_high (c : ℝ) : Convex ℝ {z : I → ℂ | High c z} := by
  -- As in OAI.NumberTheory.Transcendence.MumfordTate.Spec.V.Disc
  intro x hx y hy a b ha hb he i
  simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact convex_Ioi c (hx i) (hy i) ha hb he

omit [Fintype I] in
lemma high_step {z : I → ℂ} (hz : High 0 z) (i : I) :
    High 0 (z + Pi.single i 1) := by
  intro j
  rcases eq_or_ne j i with rfl|h
  · simpa using hz j
  · simpa [h] using hz j

omit [Fintype I] in
lemma qexp_step (z : I → ℂ) (i : I) : qexp (z + Pi.single i 1) = qexp z := by
  rw [qexp_eq_iff]
  intro j
  rcases eq_or_ne j i with rfl|h
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp [h]⟩

lemma PeriodQuotient.tunnel (V : PeriodQuotient s) {g : (I → ℂ) → V.X}
    (hg : ∀ z, High 0 z → HolAt g (qexp z)) :
    ∃ t : TubeLift V I, ∀ z, High 0 z → V.p (t.f z) = g (qexp z) := by
  let U := {z : I → ℂ | High 0 z}
  have o : IsOpen U := isOpen_high _
  have c : Convex ℝ U := convex_high _
  have := c.contractibleSpace (Pairing.high_nonempty _)
  have := o.locallyPathConnectedSpace
  obtain ⟨f,hf,e⟩ := V.lift o (fun z hz => (hg z hz).comp (holAt_iff.mpr (analytic_qexp z)))
  have cf : ContinuousOn f U := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have h (i : I) : ∃ a ∈ V.Γ, EqOn (fun z => a • f z) (fun z => f (z + Pi.single i 1)) U :=
    V.eqOn c.isPreconnected cf (cf.comp (by fun_prop) (fun _ h => high_step h i)) (fun z hz => by
      change V.p (f z) = V.p (f _)
      exact (e hz).trans ((congrArg g (qexp_step z i).symm).trans (e (high_step hz i)).symm))
  choose γ mem step using h
  exact ⟨⟨f,hf,γ,mem, fun _ hz i => (step i hz).symm⟩, fun _ hz => e hz⟩

namespace TubeLift

variable (t : TubeLift V I)

lemma commute (i j : I) : Commute (t.γ i) (t.γ j) := by
  obtain ⟨z,hz⟩ := Pairing.high_nonempty (r := I) 0
  apply V.smul_inj (x := t.f z) (V.Γ.mul_mem (t.mem _) (t.mem _)) (V.Γ.mul_mem (t.mem _) (t.mem _))
  rw [mul_smul, mul_smul, ← t.step _ hz, ← t.step _ hz, ← t.step _ (high_step hz _),
    ← t.step _ (high_step hz _), add_right_comm]

lemma variation : s.B.Variation 0 (s.F ∘ t.f) (s.F s.o) :=
  ⟨s.positive _, fun _ _ => ⟨_,s.gauge _⟩, fun z hz => s.horiz _ _ (t.hol z hz)⟩

lemma tube : s.B.Tube (fun i => s.r (t.γ i)) (s.F ∘ t.f) where
  isom _ := s.isom _
  comm i j := (t.commute i j).map _
  pos := t.variation.pos
  horiz := t.variation.horiz
  step z hz i := (congrArg s.F (t.step z hz i)).trans (s.eqvt ..)

end TubeLift
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
