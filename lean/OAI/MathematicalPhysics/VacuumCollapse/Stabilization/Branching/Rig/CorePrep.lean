module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CorePlacement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreRibbon
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Foundation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Prepared settings

Once the scales and a family of kits have been fixed, we can prepare the
cone charts, the gauge field and macroscopic bounds. Here we collect
the hypotheses the pulse construction can rely on.

Use with `Zoom.Early`, `Slow` and `Bench.Brief`. No `Deep` hypothesis yet:
the prepared settings work uniformly in a range of depths, so we can arrange
both a deep scale and arbitrarily precise single-pulse constructions by
overspill from finite depths.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Filter Set
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise Topology
open scoped SmoothBranching.Render.ModuleShortcut
sb_fix_matrix

variable [Zoom] [Depth] [Bench]

namespace Bench

def hall : Hy Placement.Hall := ⟨period, cap0, cap⟩

/-- Gauge block computed with the pole. -/
def panelField : Hy (Kit → Render.BlockField) := fun d => Pulse.panel d.g (pole d)

end Bench

open Placement

/-- Spectrum at macro scale. -/
structure Spectrum (p : Hy Profile) : Prop where
  good : Ev p.Good
  band : ∃ B : Hy ℝ, Std 2 B ∧ Ev (0 < B ∧ p.Band B)
  jets (ξ : Hy (V 3)) : AllJetAt mac 1 p ξ

/-- Compact stock in a macroscopic gauge for linear solver estimates. -/
def Grove (a : Hy Lot) : Prop :=
  ∀ n : ℕ, ∃ C : Hy (Set (Fabric × Render.BlockField)), Std 2 C ∧
    Ev (((cdGauge n).prod (cdGauge n)).Compact C ∧
      (∀ w ∈ C, Render.Reg cap0 period w.1 ∧ Damping.Ma (1.0001 / S) w.1 ∧
        Echo period w.2 ∧ w.2.Pos ∧ w.2.Adapted w.1) ∧
      ∀ t ∈ a.K, ((a.d t).g, panelField (a.d t)) ∈ C)

/-- Clocks determine the pole in the strong placement. -/
structure PoleSpec (d : Hy Kit) : Prop where
  zero : Ev (pole d 0 = 0)
  echo : Ev (Echo period (pole d))
  jet {z : Hy (V 4)} : Ev (z ∈ X) → Optic.RawJet mac 1 1 (pole d) z
  unit : Ev (∀ z ∈ X, bil (met d.g z) (pole d z) (pole d z) = -1)
  future : Ev (∀ z ∈ X, 0 < pole d z 0)
  clock : weak = false → Ev (∀ z ∈ X, ∃ a : ℝ, 0 < a ∧ d.Y z = a • pole d z)

structure MacroFlash (f : Hy Flash) : Prop where
  freq : rad f.ξ ≐[mac] 1
  re : ‖f.re‖ ≲[mac] 1
  im : ‖f.im‖ ≲[mac] 1

/-- Compactness stock. -/
structure Fair (g : Hy Fabric) : Prop where
  norm (n : ℕ) : met g ≲g[mac,cdGauge n] 1
  range : ∃ C : Hy (Set (Mat 4 4)), Std 2 C ∧ Ev (IsCompact C ∧
    (∀ g ∈ C, Sliced g) ∧ ∀ z ∈ X, met g z ∈ C)

/-- The actual background at the lot point is still drawn from
a compact macroscopic family. -/
def Rung (d : Hy Kit) : Prop :=
  if weak then
    ∃ a : Hy Lot, Std 2 a ∧ (∀ n : ℕ, Ev (WeakRequest n S budget hall a)) ∧
      Ev (∃ t ∈ a.K, d = a.d t)
  else
    ∃ u : Hy (Basis Param), Std 1 u ∧ (∀ n : ℕ, Ev (u.Good n S)) ∧
      Ev (u.hall.period ∣ period ∧ u.contains d)

/-- Macroscopic preparation at a lot point. -/
structure Post (d : Hy Kit) : Prop where
  hall_good : Ev hall.Good
  period_eq : Ev (d.period = period)
  cap0_eq : Ev (d.cap0 = cap0)
  cap_eq : Ev (d.cap = cap)
  rung : Rung d
  reg : Ev (Render.Reg cap0 period d.g)
  damped : Ev (Damping.Ma (1.0001 / S) d.g)
  fake : Ev (Fake period d.f)
  fair : Fair d.g
  fair_f : Fair d.f
  foundation : Optic.Foundation d
  background_f : Optic.Background d.period d.f
  ric : Ev (Optic.RicFlat cap0 d.g)
  strong : weak = false → ∃ p : Hy Profile, Std 2 p ∧
    Ev (StrongProfile p ∧ Strong S budget b r cabin charge p d)
  request : weak = true → Ev (Weak S budget d)
  strongBase : weak = false → Optic.StrongBase d
  weakBase : weak = true → Optic.WeakBase d
  ready : Ev (∀ i ∈ d.slots, Ready cap budget d.g (d.v i))
  spectrum {i : Hy ℕ} : Ev (i ∈ d.slots) → Spectrum (d.profile i)
  beam : Ev (∀ i ∈ d.slots, (d.beam i).Good ∧ Profile.Support (d.profile i) (d.beam i).area)
  amplitude {i : Hy ℕ} : Ev (i ∈ d.slots) → d.amp i ≲[mac] 1
  ramp : d.ramp ≲[mac] 1
  flash1 : weak = true → Ev (cap < 1) → MacroFlash d.flash1
  flash2 : weak = true → Ev (cap < 1) → MacroFlash d.flash2
  axis : PoleSpec d
  block_jet {z : Hy (V 4)} : Ev (z ∈ X) → Optic.RawJet mac 1 1 (panelField d) z
  block_good : Ev (Echo period (panelField d) ∧ panelField d 0 = 0 ∧
    (panelField d).Pos ∧ (panelField d).Adapted d.g)

structure Spot (d : Hy Kit) : Prop extends Post d where
  prism {i : Hy Lift} : Ev (d.has i) → Prism d i
  ribbon : Ribbon d

/-- A lot with prepared charts. -/
structure Sweep (a : Hy Lot) : Prop where
  steady (n : ℕ) : Ev (a.Steady n)
  spot {t : Hy Param} : Ev (t ∈ a.K) → Spot (a.d t)
  profile : Ev (∀ i ∈ a.slots, Profile.Family (fun t => (a.d t).profile i) a.K)
  strong : weak = false → ∃ p : Hy Profile, Std 2 p ∧ Ev (StrongProfile p ∧
    ∀ t ∈ a.K, Strong S budget b r cabin charge p (a.d t))
  thread : Prism.Thread a
  poles (n : ℕ) : Ev (Tracks n a.K (fun t => pole (a.d t)))
  blocks (n : ℕ) : Ev (Tracks n a.K (fun t => panelField (a.d t)))
  grove : Grove a

/-! ## Target of the construction at deep scale

Strong or weak properties per point. Through arbitrary standard orders;
this will suffice also for robustness, as the test order j for robustness
can be large.
-/

/-- Admissible perturbation to test on. -/
structure Adjust (d : Hy Kit) (h : Hy Fabric) : Prop where
  echo : Ev (Echo d.period h)
  jet {z : Hy (V 4)} : Ev (z ∈ X) → Optic.RawJet mac (r ^ 4) 1 h z

structure Final (Ph : ℕ) (a : Hy Lot) (G F : Hy (Param → Fabric)) (H : Hy (Param → Optic.Phases)) : Prop where
  result (k : ℕ) : Ev (Result k S b a G F)
  tracksEnds : weak = false → ∀ J : ℕ, Ev (TracksEnds J a H)
  ends : weak = false → ∀ J : ℕ, Ev (∀ t ∈ a.K, Ends J b (a.d t) (H t))
  power : weak = false → ∀ {t : Hy Param}, Ev (t ∈ a.K) → ∀ {h : Hy Fabric}, Adjust (a.d t) h →
    ∀ {W : Hy ℝ}, Ev (1 ≤ W) → W ≲[mac] 1 → ∀ J : ℕ,
      Ev (Optic.Power J Ph W b r (a.d t) (G t + h) (F t + h) (H t))
  masked : weak = true → Ev (∀ t ∈ a.K, Masked (a.d t) (G t) (F t))
  tests : weak = true → ∀ {t : Hy Param}, Ev (t ∈ a.K) → ∀ {h : Hy Fabric}, Adjust (a.d t) h →
    ∀ {W : Hy ℝ}, Ev (1 ≤ W) → W ≲[mac] 1 → ∀ J : ℕ,
      Ev (WeakTests J W b r (a.d t) (G t + h) (F t + h))

def Finish (a : Hy Lot) : Prop :=
  ∀ Ph, ∃ G F H, Final Ph a G F H

/-! ## Accessors -/

namespace Bench

variable [Brief]

omit [Zoom] [Depth] in
lemma budget_tick : Ev (1 ≤ budget) ∧ budget ≐[mac] 1 := by
  ugrow [budget_std.level_bound, budget_one]

omit [Zoom] [Depth] in
lemma gap_tick : Ev (0 < cap0 - cap) ∧ cap0 - cap ≐[mac] 1 := by
  have h : Std 2 (cap0 - cap) := by ustd [cap0_std, cap_std]
  ugrow [caps, h.level_bound, (h.map (·⁻¹)).level_bound]

omit [Zoom] [Depth] in
lemma cabin_tick : Ev (0 < cabin) ∧ cabin ≐[mac] 1 ∧ cabin ≺[spare] 1 := by
  ugrow [cabin_pos, cabin_small, spare_mac, (cabin_std.map (·⁻¹)).level_bound]

omit [Zoom] [Depth] in
lemma charge_tick : Ev (0 < charge) ∧ charge ≐[mac] 1 ∧ charge ≺[spare] 1 := by
  ugrow [charge_pos, charge_small, spare_mac, (charge_std.map (·⁻¹)).level_bound]

end Bench

omit [Zoom] [Depth] [Bench] in
lemma Fair.air [Flight.TrailTheory] {g : Hy Fabric} (h : Fair g) :
    Flight.Air mac (met g) := by
  obtain ⟨_,s,c⟩ := h.range
  apply Flight.air s c
  intro x hx
  have k := (Optic.cd_iff_raw.mp h.norm).2 x hx
  unfold Optic.RawJet Optic.Raw at k
  simpa only [one_mul] using k

namespace Post

variable {d : Hy Kit} (h : Post d)
include h

lemma echo : Ev (Echo period d.g) := h.reg.mono Render.Reg.echo

lemma good : Ev (Good d.g) := h.foundation.g.good

lemma g_jet {z : Hy (V 4)} (hz : Ev (z ∈ X)) : Optic.RawJet mac 1 1 d.g z :=
  h.foundation.g.jet _ hz

lemma g_bound (n : ℕ) : d.g ≲g[mac,cdGauge n] 1 :=
  Optic.cd_iff_raw.mpr ⟨h.reg.mono (fun h => h.cd.at_zero), fun _ => h.g_jet⟩ n

lemma pole_bound (n : ℕ) : pole d ≲g[mac,cdGauge n] 1 :=
  Optic.cd_iff_raw.mpr ⟨h.axis.zero, fun _ => h.axis.jet⟩ n

lemma panel_bound (n : ℕ) : panelField d ≲g[mac,cdGauge n] 1 :=
  Optic.cd_iff_raw.mpr ⟨h.block_good.mono (fun h => h.2.1), fun _ => h.block_jet⟩ n

lemma strongTests (hs : weak = false) : Ev (d.StrongTests S budget b r cabin) :=
  let ⟨_,_,hp⟩ := h.strong hs
  hp.mono fun h => h.2.tests

lemma charge_bound (hs : weak = false) : Ev (Charge budget b charge d) :=
  let ⟨_,_,hp⟩ := h.strong hs
  hp.mono fun h => h.2.charge

lemma notiny (hs : weak = false) : Ev (d.tiny = ∅) :=
  let ⟨_,_,hp⟩ := h.strong hs
  hp.mono fun h => h.2.tiny

lemma fake_eq (hs : weak = false) : Ev (d.f = d.g) :=
  let ⟨_,_,hp⟩ := h.strong hs
  hp.mono fun h => h.2.fake

lemma weakTests (hw : weak = true) : Ev (d.WeakTests S budget) :=
  (h.request hw).mono Weak.tests

lemma tiny : Ev (d.tiny ⊆ d.slots) := by
  cases hw : weak
  · exact (h.notiny hw).mono fun e => by rw [e]; exact Finset.empty_subset _
  · exact (h.request hw).mono Weak.tiny

variable {i : Hy Lift} (hi : Ev (d.has i))
include hi

lemma vertex : Ev ((d.vertex i).Good (met d.g)) := by
  filter_upwards [h.foundation.vertex, hi] with _ hv hi using hv _ hi

lemma frame : ‖(d.vertex i).E‖ ≲[mac] 1 := h.foundation.frame _ hi

lemma length_tick :
    Ev (0 < (d.vertex i).L ∧ 0 < rad (d.vertex i).x) ∧
    (d.vertex i).L ≐[mac] rad (d.vertex i).x :=
  ⟨(h.vertex hi).mono (fun h => ⟨h.pos, rad_pos_iff.mpr h.mem⟩), h.foundation.length _ hi⟩

omit hi in
lemma site_tick [Brief] {s : Hy ℕ} (hs : Ev (s ∈ d.slots)) :
    rad (d.v s).x ≐[mac] 1 ∧ (d.v s).L ≐[mac] 1 := by
  have g : Ev ((budget⁻¹ ≤ rad (d.v s).x ∧ rad (d.v s).x ≤ budget) ∧
      budget⁻¹ ≤ (d.v s).L ∧ (d.v s).L ≤ budget) := by
    filter_upwards [h.ready, hs] with _ h hi using ⟨(h _ hi).rad, (h _ hi).length⟩
  ugrow [g, budget_tick]

lemma big (hs : weak = false) : Ev (d.big i) := by
  filter_upwards [h.notiny hs, hi] with _ he hi using ⟨hi, by simp [he]⟩

omit hi
variable {s : Hy ℕ}

lemma amp_strong (hs : weak = false) (hi : Ev (s ∈ d.slots)) : amp d s ≲[mac] √b := by
  simp only [amp, hs, Bool.false_eq_true, ↓reduceIte, Kit.strongAmp]
  ugrow [h.amplitude hi]

lemma amp_tiny (hw : weak = true) (hi : Ev (s ∈ d.tiny)) : amp d s ≲[mac] r ^ (1.463 : ℝ) := by
  have hb : Ev (amp d s = r ^ (1.463 : ℝ) * d.amp s) :=
    hi.mono fun hi => by simp [amp, hw, Kit.weakAmp, hi]
  have hi' : Ev (s ∈ d.slots) := by
    filter_upwards [h.tiny, hi] with _ h hi using h hi
  ugrow [h.amplitude hi', hb]

variable [Early] [Slow]

lemma amp_weak (hw : weak = true) (hi : Ev (s ∈ d.slots)) : amp d s ≲[mac] √r := by
  by_cases ht : Ev (s ∈ d.tiny)
  · tempoR [h.amp_tiny hw ht]
  · have hb : Ev (amp d s = √r * d.amp s) :=
      (ev_not.mpr ht).mono fun ht => by simp [amp, hw, Kit.weakAmp, ht]
    ugrow [h.amplitude hi, hb]

lemma amp_bound (hi : Ev (s ∈ d.slots)) : amp d s ≲[mac] √b := by
  cases hw : weak
  · exact h.amp_strong hw hi
  · tempoR [h.amp_weak hw hi]

omit [Slow] in
lemma count : d.slots.card ≲[subp] b⁻¹ := by
  cases hw : weak
  · exact (h.strongBase hw).count
  · tempoB [(h.weakBase hw).count]

omit [Slow] in
lemma spaced [Brief] : Ev (d.Spaced (Kit.clearance b)) := by
  cases hw : weak
  · exact (h.strongBase hw).spaced
  · have he : Ev (Kit.clearance b ≤ budget⁻¹) := by
      have he : Ev (b ≤ budget⁻¹) := by tempoB [budget_tick]
      filter_upwards [he,b_pos,b_lt] with _ he hb hb'
      exact (pow_le_of_le_one hb.le hb'.le (by norm_num)).trans he
    filter_upwards [he, h.weakTests hw] with _ he h i hi j hj ne
    exact (mul_le_mul_of_nonneg_right he (rad_nonneg _)).trans (h.spaced i hi j hj ne)

end Post

namespace Sweep

variable {a : Hy Lot} (h : Sweep a)
include h

lemma compact : Ev (IsCompact a.K) := (h.steady 0).mono KitFamily.Steady.compact

lemma slots : Ev (∀ t ∈ a.K, (a.d t).slots = a.slots) :=
  (h.steady 0).mono KitFamily.Steady.slots

lemma has_iff {t : Hy Param} (ht : Ev (t ∈ a.K)) {i : Hy Lift} :
    Ev ((a.d t).has i) ↔ Ev (i.1 ∈ a.slots) := by
  apply ev_iff.mp
  filter_upwards [h.slots, ht] with _ h ht
  rw [Kit.has, h _ ht]

lemma period_eq : Ev (∀ t ∈ a.K, (a.d t).period = period) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun ht => (h.spot ht).period_eq

end Sweep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
