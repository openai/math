module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OTuningCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Rule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Grammar before and after eliminating a tone packet

The tones are slowest: after eliminating their packet there's
a terminal grammar, with no clocks. We start from a ground grammar.

* After the packet we take that grammar with charged degrees silent.
* Before the packet we use a *larger* grammar described by a modulation
  rule along with the charge selection rule. It says, after demodulation
  by the tone clock shift:
  - at fixed total phase we have a ground field (no charge silencing);
  - as a function of total phase we have periodicity and good width;
  - we're quiet (constant in the clock variables) outside an air region;
  - the mask slots and carrier conditions of `Morph` hold everywhere.

Here we give the vocabulary and some simple lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc DSL

/-! ## One tone seat -/

namespace Tune.Seat

variable {t : Tune} (s : t.Seat .tone)
abbrev hum : t.Note := s.note (0 : Fin 1)

theorem pre_hum : s.packet.pre = Set.Iio s.hum :=
  s.packet.eq_pre_note _ rfl

theorem post_hum : s.packet.post = Set.Iic s.hum :=
  s.packet.eq_post_note _ rfl

theorem hum_unique {a : t.Note} (h : a.packet = s.packet) : a = s.hum := by
  obtain ⟨i, rfl⟩ := Item.of_packet h
  exact congrArg s.note (Subsingleton.elim (α := Fin 1) ..)

theorem hum_color (a : t.Color) : a.packet ≠ s.packet := by
  intro h
  obtain ⟨i, -⟩ := Item.of_packet h
  exact Fin.elim0 i

/-- All other packets are faster. -/
def Slowest : Prop := ∀ p : t.Packet, p ≤ s.packet

namespace Slowest

variable {s}

theorem post (h : s.Slowest) : s.packet.post = Set.univ :=
  Set.eq_univ_of_forall fun _ => h _

theorem last (h : s.Slowest) (a : t.Note) : a ≤ s.hum := by
  change a ∈ Set.Iic s.hum
  rw [← post_hum, h.post]
  exact Set.mem_univ _

theorem pre (h : s.Slowest) : s.packet.pre = {s.hum}ᶜ := by
  rw [pre_hum]
  exact Set.ext fun a => (h.last a).lt_iff_ne

theorem color (h : s.Slowest) (a : t.Color) : a.packet < s.packet :=
  (h _).lt_of_ne (s.hum_color a)

end Slowest

end Tune.Seat

namespace Tuning

variable [Zoom] [Request] [Design] [Forecast]

/-- The page of an aiming step. -/
structure Page where
  y : Year
  j : Year.Rank

abbrev Page.s (d : Page) := d.y.aim d.j

abbrev Stage (ρ : Type) := (ρ → K) × K4

/-- Modulation and charge data.

See `Play`: we only charge fields by degree, and use `keys` as the set
of active stamps. `air` controls *all* nonzero frequencies (including
the mask). `scene` can vary with the spectator, but not with the
scenario in `β`. -/
structure Film (t : Tune) (σ β ρ ι : Type) where
  seat : t.Seat .tone
  page : Page
  scene : (ρ → K) → Scene
  badge : Badge ι
  air : β × (ρ → K) → Set K4
  keys : Set ι
  charge : MI σ → ι → ℤ

namespace Film

variable {t : Tune} {σ β ρ ι : Type} (c : Film t σ β ρ ι)

abbrev note := c.seat.hum

def shift (z : Stage ρ) : Clock Key :=
  (c.scene z.1).shift z.2

def total (y : Site t.key ρ) : Clock Key :=
  y.1 c.note + c.shift y.2

def reset (X : Clock Key) (z : Stage ρ) : Site t.key ρ :=
  (Pi.single c.note (X - c.shift z), z)

@[simp] theorem total_reset (X : Clock Key) (z : Stage ρ) :
    c.total (c.reset X z) = X := by
  simp only [total, reset, Pi.single_eq_same, sub_add_cancel]

/-- Demodulated sections: fix the **total** phase and vary
spacetime and spectators only. -/
def demod (f : Sheet β t.key ρ) (X : Clock Key) : Ground β ρ :=
  fun b z => f b (c.reset X z)

/-- Modulate: assemble a sheet (function of clock *shifts*)
from its demodulated sections. -/
def modulate (u : Clock Key → Ground β ρ) : Sheet β t.key ρ :=
  fun b y => u (c.total y) b y.2

@[simp] theorem demod_modulate (u : Clock Key → Ground β ρ) :
    c.demod (c.modulate u) = u := by
  funext X b z
  rw [demod, modulate, total_reset]
  rfl

/-- Quieting a ground grammar at charged grades. This makes
the terminal grammar after the packet. -/
def silent (H : GroundGrammar σ β ρ) : GroundGrammar σ β ρ :=
  fun n f => H n f ∧ (c.charge n ≠ 0 → f = 0)

/-- Conditions in the clock variable. These are pointwise in
spacetime, spectators and scenarios. -/
structure Play (n : MI σ) (b : β) (z : Stage ρ) (F : Clock Key → KC) : Prop where
  per : PeriodicZ F
  hol (X) : Hol F (disc (c.page.s 135000) X)
  song : Song (c.scene z.1) c.badge c.keys (c.air (b, z.1)) (c.charge n) z.2 F

/-- Admissibility at a grade before the tone packet.

Here `P` should be the original ground grammar at that grade, not
its silenced version.

The reconstruction identity entails that there's no dependence
on any other clocks. This suits a tone seat that is slowest. -/
structure Mood (n : MI σ) (P : Ground β ρ → Prop)
    (f : Sheet β t.key ρ) : Prop where
  good : Hull.Good f
  reconstruct : c.modulate (c.demod f) = f
  ground (X) : P (c.demod f X)
  play (b z) : c.Play n b z (fun X => c.demod f X b z)

/-- Grammar before the tone packet. -/
abbrev hum (H : GroundGrammar σ β ρ) : Grammar σ β t.key ρ :=
  fun n => c.Mood n (H n)

variable {c} {n : MI σ} {P Q : Ground β ρ → Prop} {f : Sheet β t.key ρ}

theorem modulate_mem {u : Clock Key → Ground β ρ}
    (hg : Hull.Good (c.modulate u)) (hu : ∀ X, P (u X))
    (hp : ∀ b z, c.Play n b z (fun X => u X b z)) : c.Mood n P (c.modulate u) where
  good := hg
  reconstruct := by rw [demod_modulate]
  ground X := by rw [demod_modulate]; exact hu X
  play b z := by simpa only [demod_modulate] using hp b z

namespace Mood

theorem mono (h : c.Mood n P f) (hs : ∀ g, P g → Q g) : c.Mood n Q f :=
  ⟨h.good, h.reconstruct, fun X => hs _ (h.ground X), h.play⟩

theorem value (h : c.Mood n P f) (b : β) (y : Site t.key ρ) :
    f b y = c.demod f (c.total y) b y.2 :=
  congrFun (congrFun h.reconstruct.symm b) y

theorem pair (h : c.Mood n P f) (b : β) (θ : Clocks t.key) (z : Stage ρ) :
    f b (θ, z) = c.demod f (θ c.note + c.shift z) b z :=
  h.value ..

theorem free (h : c.Mood n P f) (b : β) :
    Clocks.Free c.seat.packet.pre (f b) := by
  rw [c.seat.pre_hum]
  intro a ha θ X z
  have hne : c.note ≠ a := ne_of_gt ha
  rw [h.pair, h.pair, Function.update_of_ne hne]

/-- Off-air, even mask frequencies are absent. -/
theorem mute (h : c.Mood n P f)
    {b : β} {z : Stage ρ} (hz : z.2 ∉ c.air (b, z.1)) (θ θ' : Clocks t.key) :
    f b (θ, z) = f b (θ', z) := by
  rw [h.pair, h.pair]
  exact ((h.play b z).song.mute hz _).trans ((h.play b z).song.mute hz _).symm

/-- Scenario agreement comes directly from the original ground
grammar, using independence of modulation shifts. -/
theorem agree (h : c.Mood n P f)
    {b b' : β} {z : Stage ρ} (hz : ∀ g, P g → g b z = g b' z)
    (θ : Clocks t.key) :
    f b (θ, z) = f b' (θ, z) := by
  rw [h.pair, h.pair]
  exact hz _ (h.ground _)

/-- If a grade is silent throughout, so is the sheet here. -/
theorem zero_at (h : c.Mood n P f)
    {b : β} {z : Stage ρ} (hz : ∀ g, P g → g b z = 0)
    (θ : Clocks t.key) :
    f b (θ, z) = 0 := by
  rw [h.pair]
  exact hz _ (h.ground _)

end Mood

/-! ## Regularity after a change of variables -/

theorem lifts_total (hs : Lifts c.shift) : Lifts c.total :=
  (LiftsOn.id.fst.apply c.note).add (LiftsOn.id.snd.post hs)

theorem lifts_reset (hs : Lifts c.shift) :
    Lifts (fun z : Clock Key × Stage ρ => c.reset z.1 z.2) := by
  refine LiftsOn.pair (LiftsOn.pi fun i => ?_) LiftsOn.id.snd
  by_cases hi : i = c.note
  · subst i
    simp only [Pi.single_eq_same]
    exact LiftsOn.id.fst.sub (LiftsOn.id.snd.post hs)
  · simp only [Pi.single_eq_of_ne hi]
    exact LiftsOn.const _

theorem good_modulate {u : Clock Key → Ground β ρ} (hs : Lifts c.shift)
    (hu : ∀ b, Lifts (fun z : Clock Key × Stage ρ => u z.1 b z.2)) :
    Hull.Good (c.modulate u) :=
  fun b => ((lifts_total hs).pair LiftsOn.id.snd).post (hu b)

theorem Mood.lifts (h : c.Mood n P f) (hs : Lifts c.shift) (b : β) :
    Lifts (fun z : Clock Key × Stage ρ => c.demod f z.1 b z.2) :=
  (lifts_reset hs).post (h.good b)

/-- Joint regularity of the demodulation. -/
theorem Mood.hol [ArcTheory] (h : c.Mood n P f)
    (b : β) {U : Set (Stage ρ)} (hp : ∀ g, P g → Hol (g b) U) (X : Clock Key) :
    Hol (fun z : Clock Key × Stage ρ => c.demod f z.1 b z.2)
      (disc (c.page.s 135000) X ×ˢ U) :=
  hol_prod (fun Y _ => hp _ (h.ground Y)) (fun z _ => (h.play b z).hol X)

end Film
end Tuning

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
