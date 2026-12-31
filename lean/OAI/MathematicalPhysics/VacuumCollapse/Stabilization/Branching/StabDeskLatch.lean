module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Run.Union
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBArmor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Keyed
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Run.Playable
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Assets
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# The station invariant

Fine specification of stages in the calibration from a high-regularity
seed to the final station; see Xm and Xo.

* `Duet`: exact paired play and stability settings; may be detuned.
* `Decking`: also marks, no damping term, quiet allocator (the stress
  allocator in E). Doesn't yet encode rank.
* `Latch`: decking with controls mounted and rank.
* `Fitted`: also a good physical site (in particular access).
* `Outline`: like decking, but with weaker analytic hypotheses (no
  playback certificate). With controls mounted: `Palette`.

This staging lets us build up the hypotheses by moves and repetitions.
In particular, we first get to `Latch` before inferring key physical
properties like regularity for the cap retraction.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped SmoothBranching.Ultra
open SmoothBranching

@[upar_def] def Turf.palette (θ : Turf) : ℕ := θ.S * 91 / 100

namespace Stab
open SmoothBranching.Stab

open Cal SmoothBranching.Cyl
open scoped ENat SmoothBranching.FastInstances

section

variable [SiteCore] [SiteData] [Cusp.Engine]

/-- Packages stability conditions for the chambers. -/
structure Run.Shielded {θ : Turf} (s : Run θ) : Prop where
  west : Ha.ArmorI θ s.setup s.u s.P
  east : Ha.ArmorE θ s.east s.xi s.cap s.v s.P

structure Duet (e : Env) (laser : Bool) (s : Show e.θ) : Prop where
  story : Story e laser s
  play : s.On
  union : s.Union ⊤ e.θ.pitch
  shielded : s.Shielded

structure Cues (e : Env) (laser : Bool) (s : Show e.θ) : Prop where
  k : s.k = 0
  muted : s.expansion.output s.v = 0
  hem : Hem e laser s
  marks : SiteMarks e s.site

structure Decking (e : Env) (laser : Bool) (s : Show e.θ) : Prop where
  duet : Duet e laser s
  cues : Cues e laser s

structure Outline (e : Env) (laser : Bool) (s : Show e.θ) : Prop where
  story : Story e laser s
  live : s.Live e.θ.palette
  iso : (Ground.Iso e.θ.palette Set.univ).mem s.u
  solves (t : ℝ) (x : V 3) : x ∈ Ha.ki → s.F t x = 0
  union : s.Union e.θ.palette e.θ.palette
  shielded : s.Shielded
  cues : Cues e laser s

structure Palette (e : Env) (laser : Bool) (s : Console e.θ) : Prop where
  outline : Outline e laser s.toShow
  keyed : Keyed e s.site s.cmd

variable [Tracks]

structure Latch (e : Env) (laser : Bool) (s : Console e.θ) : Prop where
  deck : Decking e laser s.toShow
  keyed : Keyed e s.site s.cmd
  playable : s.Playable s.cmd

structure Fitted (e : Env) (laser : Bool) (s : Console e.θ) : Prop where
  latch : Latch e laser s
  good : SiteGood e laser s.site

end

class PaletteAPI [SiteCore] [SiteData] [Cusp.Engine] [Tracks] : Prop where
  outline {e : Env} {laser : Bool} {s : Show e.θ} :
    Decking e laser s → Outline e laser s
  fort {e : Env} {laser : Bool} {s : Show e.θ} :
    Outline e laser s →
    Ha.Fort e.θ s.setup s.east s.xi s.cap s.u s.v (e.θ.S * 90 / 100 : ℕ) s.P
  ready {e : Env} {laser : Bool} {s : Show e.θ} {c : Cmd} :
    Decking e laser s → Keyed e s.site c → s.Ready
  golden {e : Env} {laser : Bool} {s : Show e.θ} {c : Cmd} :
    Decking e laser s → Keyed e s.site c → s.Golden

class PaletteGearAPI [SiteCore] [SiteData] [Cusp.Engine] [Gear.Climate] : Prop where
  mellow {e : Env} {laser : Bool} {s : Console e.θ} :
    Palette e laser s → s.Mellow s.cmd.rack

namespace Decking

export PaletteAPI (outline ready golden)
end Decking

namespace Outline

export PaletteAPI (fort)
end Outline

namespace Palette

export PaletteGearAPI (mellow)
end Palette

class LatchAPI [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Stage] : Prop where
  bare {e : Env} {laser : Bool} {s : Console e.θ} :
    Fitted e laser s → Bare e laser s.toShow
  fitted {e : Env} {laser : Bool} {s : Show e.θ} {c : Cmd} :
    Bare e laser s → Keyed e s.site c → Fitted e laser ⟨s, c⟩
  exists_keyed {e : Env} {laser : Bool} {s : Show e.θ} :
    Bare e laser s → ∃ c, Keyed e s.site c

namespace Fitted

export LatchAPI (bare)
end Fitted

namespace Stage.Bare

export LatchAPI (fitted exists_keyed)
end Stage.Bare

/-! ## Conveniences -/

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks] {e : Env} {laser : Bool}

namespace Decking

variable [PaletteAPI] {s : Show e.θ} {c : Cmd}

lemma palette (h : Decking e laser s) (hk : Keyed e s.site c) : Palette e laser ⟨s, c⟩ :=
  ⟨h.outline, hk⟩

lemma tuned [Gear.Climate] [PaletteGearAPI] (h : Decking e laser s) (hk : Keyed e s.site c) :
    s.Tuned c.rack :=
  ⟨h.duet.play, (h.palette hk).mellow⟩

end Decking

namespace Latch

variable [PaletteAPI] {s : Console e.θ}

lemma palette (h : Latch e laser s) : Palette e laser s :=
  h.deck.palette h.keyed

lemma tuned [Gear.Climate] [PaletteGearAPI] (h : Latch e laser s) : s.Tuned s.cmd.rack :=
  h.deck.tuned h.keyed

lemma ready (h : Latch e laser s) : s.Ready :=
  h.deck.ready h.keyed

lemma golden (h : Latch e laser s) : s.Golden :=
  h.deck.golden h.keyed

end Latch

namespace Stage.Bare

variable [Stage] [LatchAPI] {s : Show e.θ}

lemma exists_fitted (h : Bare e laser s) : ∃ c, Fitted e laser ⟨s, c⟩ := by
  obtain ⟨c, hc⟩ := h.exists_keyed
  exact ⟨c, h.fitted hc⟩

lemma deck (h : Bare e laser s) : Decking e laser s := by
  obtain ⟨_, hc⟩ := h.exists_fitted
  exact hc.latch.deck

lemma circle (h : Bare e laser s) : s.Circle := by
  obtain ⟨_, hc⟩ := h.exists_fitted
  exact hc.latch.playable.circle

variable [PaletteAPI]

lemma ready (h : Bare e laser s) : s.Ready := by
  obtain ⟨_, hc⟩ := h.exists_fitted
  exact hc.latch.ready

lemma golden (h : Bare e laser s) : s.Golden := by
  obtain ⟨_, hc⟩ := h.exists_fitted
  exact hc.latch.golden

lemma exists_tuned [Gear.Climate] [PaletteGearAPI] (h : Bare e laser s) :
    ∃ r, s.Tuned r := by
  obtain ⟨_, hc⟩ := h.exists_fitted
  exact ⟨_, hc.latch.tuned⟩

end Stage.Bare

end Stab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
