module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.SingleTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Synthetic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.FourierAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Stages of the pulse construction

Here are the contracts for two internal stages.

* `WKBTheory`: linear waves in a synthetic patch, via short plane WKB
  and far cone WKB (Mj and Xh).
* `PhysicalTheory`: after nonlinear work within the patch (Mk and Xh),
  push to physical space; do gauge analysis; give the single pulses of
  `SingleSpec`.

`Seat` indexes **all** sites within a lot, across members; we apply solvers
to whole families, continuous through every standard order.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4

namespace Pulse
open SmoothBranching.Rig.Pulse

/-- A member and site index. -/
abbrev Seat := Param × ℕ

def seats (a : Lot) : Set Seat := a.K ×ˢ (a.slots : Set ℕ)

def useKit (a : Lot) (t : Seat) : Kit := a.d t.1

/-- We use just this lift (no shift) for a seat; other patches agree by echo. -/
def lift0 (t : Seat) : Lift := (t.2, 0)

section
variable [Zoom] [Depth] [Bench]

def patchSet : Hy (Lot → Seat → Set X) :=
  fun a t => Ω (useKit a t) (lift0 t)

def cloth : Hy (Lot → Seat → Co) :=
  fun a t => Prism.tensor (useKit a t) (lift0 t)

abbrev journey {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Hy Lot) (f : Hy (Seat → X → E)) : Prop :=
  Travels (seats a) (patchSet a) f

end

/-! ## WKB

No support condition yet. Everywhere on the working tube Ω, we need a WKB
wave to arbitrarily high precision; errors can be measured conormally (Thin).
Near the vertex, the leading flat model should approximate the wave up to a
factor R (or R² in the weak array). We only need this at very short effective
distances, e.g., here, through radius η/100 for η = T⁻¹.

We express angular confinement through the `quiet` estimate, off the beam on
either half.
-/

section
variable [Zoom] [Depth] [Bench]

def η : Hy ℝ := T⁻¹

structure WKBAt (u : Hy Kit) (i : Hy Lift) (f : Hy Fabric) (z : Hy X)
    (m : ℕ) : Prop where
  wave : Thin subp r (ε z / tail r z * (r / d r z)^m) f z
  quiet {h : Hy Half} : Ev (OnCone h r z ∧ bearing h z ∉ (u.beam i.1).sector (δ/100)) →
    Thin subp r ((ε z)^m / tail r z) f z
  near : Ev (rad z ≤ η/100) → Thin subp r (ε z * recoil (R r z))
    (f - blow r⁻¹ (Profile.wave (u.profile i.1))) z
  residual : Thin subp r (r^m / tail r z ^ 3) (Lin (Prism.tensor u i) f) z

structure WKBLevel (a : Hy Lot) (f : Hy (Seat → Fabric)) (m : ℕ) : Prop where
  travel : journey a f
  here {t : Hy Seat} {z : Hy X} : Ev (t ∈ seats a) → Ev (z ∈ patchSet a t) →
    WKBAt (useKit a t) (lift0 t) (f t) z m

end

class WKBTheory : Prop where
  wkb [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] (hK : Std 0 Depth.K)
    {a : Hy Lot} (ha : Sweep a) (m : ℕ) : ∃ f, WKBLevel a f m

/-! ## Physical stage

Here the waves have been constructed to nonlinear accuracy and cut off
strictly within the chart domain. We've kept residuals controlled through
latitude `protectMargin` (a little beyond `protect`).

Reference length L and local physical length radius have ratio ~ 1/tail.
Thus the residual sizes here include tail⁻²: converted to physical radius
normalization, they will just have the indicated r etc factors. Strong
nonlinear residual `Op` is smooth, vanishing rapidly at small R.
-/

structure Prelude where
  f₁ : Seat → Fabric
  f₂ : Seat → Fabric
  f : Seat → Fabric
  k₂ : Seat → Fabric
  k : Keys
deriving Inhabited

section
variable [Zoom] [Depth] [Bench]

structure Defects (u : Hy Kit) (i : Hy Lift) (f₁ f₂ f : Hy Fabric) (z : Hy X) : Prop where
  first (m : ℕ) : Pulse.Reg subp r (r^m / tail r z ^ 2) (Lin (Prism.tensor u i) f₁) z
  second : weak = true → Thin subp r (ε z / tail r z ^ 2)
    (Lin (Prism.tensor u i) f₂ + Quad (Prism.tensor u i) f₁) z
  full (m : ℕ) : weak = false →
    Pulse.Reg subp r (b*r*R r z ^ m / tail r z ^ 2) (Op (Prism.tensor u i) f) z

structure Script (u : Hy Kit) (i : Hy Lift) (k : Hy Keys) (k₂ f₁ f₂ f : Hy Fabric) : Prop where
  region : Ev (tsupport f₁ ⊆ (tube u i 1).region ∧ tsupport f₂ ⊆ (tube u i 1).region ∧
    tsupport f ⊆ (tube u i 1).region)
  verse {z : Hy X} : Ev (z ∈ Ω u i) → Verse u i.1 k k₂ f₁ f₂ f z
  defects {z : Hy X} : Ev (z ∈ Ω u i ∧ lat ((chart u i).ψ z) ≤ protectMargin) →
    Defects u i f₁ f₂ f z
  score : Score u i.1 k k₂

structure Staged (a : Hy Lot) (p : Hy Prelude) : Prop where
  travel₁ : journey a p.f₁
  travel₂ : journey a p.f₂
  travel : journey a p.f
  script {t : Hy Seat} : Ev (t ∈ seats a) →
    Script (useKit a t) (lift0 t) p.k (p.k₂ t) (p.f₁ t) (p.f₂ t) (p.f t)

end

class PhysicalTheory : Prop where
  physical [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] (hK : Std 0 Depth.K)
    {a : Hy Lot} (ha : Sweep a) {p : Hy Prelude} (hp : Staged a p) :
    ∃ s, Singly a s

/-! ## Seat helpers -/

section

variable {a : Lot} {t : Seat}

lemma index_constant : ∀ᶠ u in 𝓝[seats a] t, u.2 = t.2 :=
  continuous_snd.continuousWithinAt.eventually
    (show ∀ᶠ n in 𝓝 t.2, n = t.2 by simp)

lemma index_tendsto :
    Tendsto Prod.fst (𝓝[seats a] t) (𝓝[a.K] t.1) :=
  continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun _ h => h.1

lemma seat_tendsto {τ : Param} {j : ℕ} (hj : j ∈ a.slots) :
    Tendsto (fun x => (x,j)) (𝓝[a.K] τ) (𝓝[seats a] (τ,j)) :=
  (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin fun _ h => ⟨h,hj⟩

lemma through_index {E : Type*} [TopologicalSpace E]
    {f : Seat → E} (hf : ContinuousWithinAt (fun x => f (x,t.2)) a.K t.1) :
    ContinuousWithinAt f (seats a) t :=
  (hf.tendsto.comp index_tendsto).congr' <| index_constant.mono fun _ h => by
    rw [Function.comp_apply, ← h]

lemma tends_index {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Seat → E → F} {n : ℕ∞ω} {z : E}
    (hf : TendsCAt n (𝓝[a.K] t.1) (fun x => f (x,t.2)) (f t) z) :
    TendsCAt n (𝓝[seats a] t) f (f t) z := by
  refine (hf.reindex index_tendsto).congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually index_constant] with u hu
  rw [← hu]

end

def music (a : Lot) (t : Seat) : Profile := (useKit a t).profile t.2

/-- Chart family pulled to seats; lift zero. -/
def patch [Bench] : Hy (Lot → Seat → ConePatch) :=
  fun a t => chart (useKit a t) (lift0 t)

end Pulse

namespace Sweep

open Branching.Rig.Pulse SmoothBranching.Rig.Pulse

variable [Zoom] [Depth] [Bench]
variable {a : Hy Lot} (ha : Sweep a) {t : Hy Seat} (ht : Ev (t ∈ seats a))

include ha

lemma compact_seats : Ev (IsCompact (seats a)) :=
  ha.compact.mono fun h => h.prod a.slots.finite_toSet.isCompact

section
include ht

lemma seat_spot : Spot (useKit a t) := ha.spot (t := t.1) (ht.mono fun h => h.1)

lemma seat_has : Ev ((useKit a t).has (lift0 t)) :=
  (ha.has_iff (t := t.1) (ht.mono fun h => h.1)).mpr (ht.mono fun h => h.2)

lemma seat_label : Ev (t.2 ∈ (useKit a t).slots) := ha.seat_has ht

lemma seat_length [Brief] : Ev (0 < ((useKit a t).vertex (lift0 t)).L) ∧
    ((useKit a t).vertex (lift0 t)).L ≐[mac] 1 := by
  refine ⟨((ha.seat_spot ht).length_tick (ha.seat_has ht)).1.mono fun h => h.1, ?_⟩
  simpa only [lift0, Kit.vertex_zero] using ((ha.seat_spot ht).site_tick (ha.seat_label ht)).2

lemma seat_prism : Prism (useKit a t) (lift0 t) := (ha.seat_spot ht).prism (ha.seat_has ht)

lemma seat_spectrum : Spectrum (music a t) := (ha.seat_spot ht).spectrum (ha.seat_label ht)

lemma seat_support : Ev (Profile.Support (music a t) ((useKit a t).beam t.2).area) := by
  filter_upwards [(ha.seat_spot ht).beam, ha.seat_label ht] with i h h' using (h _ h').2

lemma seat_fixed : Ev (∀ᶠ u in 𝓝[seats a] t,
    (useKit a u).beam u.2 = (useKit a t).beam t.2 ∧
    (useKit a u).quiet u.2 = (useKit a t).quiet t.2 ∧
    patchSet a u = patchSet a t ∧ tube (useKit a u) (lift0 u) = tube (useKit a t) (lift0 t)) := by
  filter_upwards [ht, ha.steady 0] with i ht h
  filter_upwards [self_mem_nhdsWithin, index_constant] with u hu e
  simp only [useKit, h.beam _ ht.1, h.beam _ hu.1, h.quiet _ ht.1, h.quiet _ hu.1, patchSet, Ω,
    tube, lift0, e, and_self]

lemma seat_L : Ev (ContinuousWithinAt (fun u => ((useKit a u).vertex (lift0 u)).L) (seats a) t) := by
  filter_upwards [ht, ha.steady 0] with i ht h
  simp only [lift0, Kit.vertex_zero]
  exact through_index (Vertex.continuous_L.continuousAt.comp_continuousWithinAt (h.v _ ht.2 _ ht.1))

lemma seat_amp : Ev (ContinuousWithinAt (fun u => amp (useKit a u) u.2) (seats a) t) := by
  filter_upwards [ht, ha.steady 0] with i ht h
  have hc : ContinuousWithinAt (fun u => (useKit a u).amp u.2) (seats a) t :=
    through_index (h.amp _ ht.2 _ ht.1)
  cases hw : weak
  · simp only [amp, hw, Bool.false_eq_true, ↓reduceIte, Kit.strongAmp]
    exact continuousWithinAt_const.mul hc
  · simp only [amp, hw, ↓reduceIte, Kit.weakAmp]
    refine ContinuousWithinAt.mul ?_ hc
    apply through_index
    refine (continuousWithinAt_const (b := if t.2 ∈ a.tiny then r ^ (1.463:ℝ) else √r)).congr ?_ ?_
    · intro x hx
      simp only [useKit,h.tiny _ hx]
    · simp only [useKit,h.tiny _ ht.1]

end

lemma seat_ψ : journey a (fun t => (Pulse.patch a t).ψ) := by
  intro t ht z hz n
  filter_upwards [ht, ha.seat_has ht, ha.thread.ψ n, hz] with i ht h g hz
  exact tends_index (g _ ht.1 _ h _ hz)

lemma seat_M : journey a (fun t => (Pulse.patch a t).M) := by
  intro t ht z hz n
  filter_upwards [ht, ha.seat_has ht, ha.thread.M n, hz] with i ht h g hz
  exact tends_index (g _ ht.1 _ h _ hz)

lemma seat_back : Travels (seats a) (fun t => (Pulse.patch a t).ψ '' patchSet a t)
    (fun t => back (useKit a t) (lift0 t)) := by
  intro t ht z hz n
  filter_upwards [ht, ha.seat_has ht, ha.thread.back n, hz] with i ht h g hz
  exact tends_index (g _ ht.1 _ h _ hz)

lemma seat_plane : Travels (seats a) (fun _ => bearings ×ˢ nook)
    (fun t p => (Pulse.patch a t).plane p.1 p.2) := by
  intro t ht z hz n
  filter_upwards [ht, ha.seat_has ht, ha.thread.plane n, hz] with i ht h g hz
  exact tends_index (g _ ht.1 _ h _ hz)

lemma seat_planeM : Travels (seats a) (fun _ => bearings ×ˢ nook)
    (fun t p => (Pulse.patch a t).planeM p.1 p.2) := by
  intro t ht z hz n
  filter_upwards [ht, ha.seat_has ht, ha.thread.planeM n, hz] with i ht h g hz
  exact tends_index (g _ ht.1 _ h _ hz)

lemma seat_into : Travels (seats a) (fun t => bearings ×ˢ center (useKit a t) (lift0 t))
    (fun t p => into (useKit a t) (lift0 t) p.1 p.2) := by
  intro t ht z hz n
  filter_upwards [ht, ha.seat_has ht, ha.thread.into n, hz] with i ht h g hz
  exact tends_index (g _ ht.1 _ h _ hz)

end Sweep

namespace Pulse
open SmoothBranching.Rig.Pulse

variable [Zoom] [Depth] [Early] [Slow]

lemma η_tick : Ev (0 < η) ∧ η ≺[mac] 1 ∧ η ≐[subp] 1 := by
  unfold η
  tempoR [T_tick]

lemma η_margin [Bench] [Brief] : Ev (η < δ / 1000) := by
  tempoB [η_tick, δ_tick]

end Pulse
open Branching.Rig.Pulse SmoothBranching.Rig.Pulse

variable [Zoom] [Depth] [Early] [Slow]

lemma Spectrum.band_T {p : Hy Profile} (h : Spectrum p) : Ev (Profile.Band p T) := by
  obtain ⟨B,s,g⟩ := h.band
  have le : Ev (B ≤ T) := by ugrow [s.level_bound,T_tick]
  filter_upwards [g,le] with i g le using g.2.mono g.1 le

omit [Depth] [Slow] in
lemma Spectrum.pulse_band {p : Hy Profile} (h : Spectrum p) : Pulse.Band p where
  good := h.good
  support := by
    obtain ⟨B,s,g⟩ := h.band
    refine ⟨max B 1, (s.map (max · 1)).level_bound.mono mac_subp, ?_⟩
    exact g.mono fun h => ⟨le_max_right .., h.2.mono h.1 (le_max_left ..)⟩
  jet ξ := (h.jets ξ).mono_budget mac_subp

variable [Bench]

lemma Sweep.music_family {a : Hy Lot} (ha : Sweep a) :
    Ev (Profile.Family (music a) (seats a)) := by
  have b : Ev (∀ t ∈ seats a, Profile.Band (music a t) T) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (ha.seat_spectrum ht).band_T
  filter_upwards [ha.profile,b,T_tick.1] with i h b p
  exact ⟨fun t ht => (h _ ht.2).good _ ht.1,⟨T,p,b⟩,
    fun t ht z => tends_index ((h _ ht.2).tends _ ht.1 z)⟩

lemma Sweep.music_arrives {a : Hy Lot} (ha : Sweep a) {t : Hy Seat}
    (ht : Ev (t ∈ seats a)) (ξ : Hy (V 3)) : Arrives (seats a) (music a) t ξ := by
  intro n
  filter_upwards [ha.music_family,ht] with i h ht using (h.tends _ ht _).of_le (WithTop.coe_le_coe.mpr le_top)

lemma Sweep.music_wave [Profile.WaveTheory] {a : Hy Lot} (ha : Sweep a) :
    Streams (seats a) (fun t => Profile.wave (music a t)) := by
  intro t ht z _ n
  filter_upwards [ha.music_family,ht] with i h ht using (h.tends_wave ht _).of_le (WithTop.coe_le_coe.mpr le_top)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
