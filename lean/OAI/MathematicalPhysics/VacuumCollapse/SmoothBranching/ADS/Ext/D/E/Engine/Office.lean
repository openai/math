module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVentLaw

/-!
# Locality of the mac solve

ADS dann; F.D9. Through the edited chamber we can read the
equations and optical fees of this solve. It's important that
for these outputs through a region we need not get the mac
input right outside the region: the solve only needs the
spatial germ.

In contrast to locality through a slot for certain outputs,
here we need no restrictions on paid fuels in the given house.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Office

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]
variable {b : Book} {o : Office b}

namespace Wick
open Rotate

private abbrev mac := Ret.mac none
private abbrev Link {I : Type} (U : Set K4) :=
  ProfileMatch .ident U (Shift (0 : Clock I))

section
variable {I : Type} [Finite I] {U : Set K4} {f g : MP I}
omit [Request] [Design] [Forecast] [E.Size] [Socket]

omit [Finite I] in
private theorem link :
    Link U f g ↔ ∀ x ∈ U, ∀ v, f (v, x) = g (v, x) := by
  constructor
  · intro h x hx v
    have e : Shift 0 v v := (add_zero _).symm
    simpa using (h e hx).symm
  · intro h v v' e x hx
    cases e
    simpa using (h x hx v).symm

private theorem agree_mode (h : Link U f g) (x) (hx : x ∈ U) (k) :
    Clock.mode f k x = Clock.mode g k x :=
  congrArg (fun z => fourierCoeffZ z k) (funext (link.mp h x hx))

private theorem by_mode [ClockTheory] {d : Dock I} (safe : d.Safe)
    (hf : d.plan.Basic f) (hg : d.plan.Basic g)
    (h : ∀ x ∈ U, ∀ k, CartInt k → k ≠ 0 → Clock.mode f k x = Clock.mode g k x) :
    Link U f g := by
  apply link.mpr
  intro x hx v
  rw [← Clock.paint_mode hf.toBand safe.calibrated.bounded,
      ← Clock.paint_mode hg.toBand safe.calibrated.bounded]
  refine congrFun (synthZ_congr ?_) v
  intro k i
  by_cases e : k = 0
  · subst k
    rw [hf.spectrum _ i safe.dc, hg.spectrum _ i safe.dc]
  exact h x hx k i e

private theorem ripple {d : Dock I} (safe : d.Safe) (hf : d.plan.Basic f) :
    Clock.osc f = f :=
  Clock.osc_of_mean_zero (by rw [← Clock.mode_DC]; exact hf.spectrum _ .zero safe.dc)

end

variable [ClockTheory] [GraftTheory] [Axis.Theory]
variable {s : Show o.toJar} {τ : Season} {U : Set K4}
variable (sh : o.Shunt s τ)
include sh

/-- Both vacuum operators meet a local test, thanks to the mode
rule in a no-release mac run. -/
private theorem check (safe : o.rig.dock.Safe) (a) :
    o.rig.OpsCheck (o.space s τ) (o.space s τ) mac a a .ident U 0 where
  C {f g} cf cg sf sg h := by
    have hf := sf.1.fineM_basic
    have hg := sg.1.fineM_basic
    refine by_mode safe (safe.C_response mac hf).1 (safe.C_response mac hg).1 ?_
    intro x hx k i e
    obtain ⟨C, _, w⟩ := sh.mode k x i e
    rw [← ripple safe hf, ← ripple safe hg, (w f cf a).1, (w g cg a).1,
        agree_mode h x hx k]
  T {f g} cf cg hf hg h := by
    refine by_mode safe (safe.T_response mac hf).1 (safe.T_response mac hg).1 ?_
    intro x hx k i e
    obtain ⟨_, T, w⟩ := sh.mode k x i e
    rw [← ripple safe hf, ← ripple safe hg, (w f cf a).2, (w g cg a).2,
        agree_mode h x hx k]

end Wick

abbrev kilnRun (o : Office b) :=
  o.rig.solve (.mac none) .bare

structure Daylight (o : Office b) (D : Set K4) (k k' : Fuel (Fin (G.dim b.page))) : Prop where
  wave (a z) : z.2 ∈ D → (o.kilnRun k).y a z = (o.kilnRun k').y a z
  F (a z) : z.2 ∈ D → (o.kilnRun k).F a z = (o.kilnRun k').F a z
  J (a z) : z ∈ o.oracle.Ω → z.1 ∈ D → (o.kilnRun k).J a z = (o.kilnRun k').J a z

/-- The response (oscillations, stress, optical output) depends only on fuel in the region. -/
def Candle (o : Office b) (s : Show o.toJar) (τ : Season) : Prop :=
  let paid := (o.house s τ).Paid (o.rig.furnace (.mac none)) .bare
  ∀ {k k'}, paid k → paid k' → ∀ {D}, WideZ D →
    (∀ a, Set.EqOn (k.1 a) (k'.1 a) D) →
    (∀ a z, z.2 ∈ D → k.2 a z = k'.2 a z) →
    Daylight o D k k'

theorem candle [ClockTheory] [GraftTheory] [Axis.Theory] [VentTheory]
    (fire : o.Hot) (tour : o.Tour)
    {s : Show o.toJar} {τ : Season} (hs : s.Valid) (ht : τ.Valid)
    (sh : o.Shunt s τ) :
    Candle o s τ := by
  intro k k' h h' D wide ground packet
  have r := fire.place hs ht (l := .bare) (t := .mac none) (by simp)
  have m (a) := fire.sound.solve_match r r
    (tour.local_servo (a := a) .bare wide (.inl rfl)) (Wick.check sh fire.sound.safe a) h h'
    (fun x i => by simpa using (ground a i).symm)
    (Wick.link.mpr fun x i v => packet a (v, x) i)
  refine ⟨fun a z i => Wick.link.mp (m a).y _ i _, fun a z i => Wick.link.mp (m a).F _ i _, ?_⟩
  intro a z hz i
  simpa [kilnRun] using ((m a).J ⟨hz, i⟩).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Office
