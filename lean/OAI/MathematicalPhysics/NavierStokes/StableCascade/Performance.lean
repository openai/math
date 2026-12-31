module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Booth
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Drums
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Drums.Pencils
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Labels

/-!
# The actual performance

Paper IV §GM. Prove the chamber recipe receipt (`Drums.Authority`).
Given actual inputs representing the model wires before the entrance,
and authorized gate calls in the recipe:

1. carry out the literal entrance and restoration (ignition);
2. identify representatives at the actual outputs (packets still
   without analog multipliers), including, in Minus, through exposure;
   also, in Main, the charges for invoking the writer on the actual
   signals (with the required perturbations);
3. play the relay *exactly* for the remaining signals and output
   packets, so get all required representatives and feed equations.

This file:

* both chambers through ignition;
* Minus through pilot departures;
* both chambers on pencils (criterion in `Pencils`);
* tie in the firmware signals and get both receipts.
-/

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.CapsuleExposure

open Analysis.AsymptoticField RegularStages MemoryGeometry Packet
open ResponseSwitch (Phase)
open Studio (current)
open Grimoire (desk)
open scoped FastCol FastVector

section
attribute [local instance] Opera.gates

section

open Slate Booth Drums
open Crew (Worker Player Clerk)
open Cabin VorticityPreparation.LocalizedVorticity.SDK Set Metric Function
open scoped Arrow.RawVS RawVS

variable [Scale] [Params] [Width] [Rental] [Roster] [Fleet] [Grimoire] {i : ℕ} {a : Phase}
local notation "T" => current i
local notation "D" => desk i

/-! ## Through ignition

Organization:

* `Night.Opens`: representative arrivals and weather, model calls
  through restoration (and basic read qualifications).
* `Night.Audience`: the early consequences of these credentials
  at scale, including pencils through entry. Good enough in
  particular to identify survey receipts with the actual digital readings.
* `Night.Performance`: adds strong validity of commands. Indeed,
  actual digital readings represent the model readings; the flash
  call then guarantees these commands parse well.
* Hence the *literal* products `goods` of ignition are issued
  against the indicated tags (EncoreGoods → Album), with analogous
  identification of reps, e.g. of readings including cord gains
  (`Opens.reading`). -/

/-- Weather and arrivals; model tags, digital readings and proxies. -/
structure Night (a : Phase) where
  tags : Tags a
  weather : (Weather a).X
  actual (i : ℕ) : (Weather a).raw i
  port (i : ℕ) : Inlet a i
  cup : (Cup a).X
  first : Fax.X
  second : Fax.X

/-- Exact visibility. -/
abbrev sharp (i : ℕ) : (a : Phase) → (Weather a).raw i → Prop
  | .late, w => w.2 = (Root.system i).τ
  | .early, _ => True

namespace Night

section
variable (n : Night a)

abbrev busy (i : ℕ) (j) := n.port i (.inl j)
abbrev cargo (k : Worker a) (i : ℕ) (j) := n.port i (.inr ⟨k, j⟩)

/-- Qualification at actual arrivals through restoration. -/
structure Opens : Prop where
  weather : Represents n.actual n.weather
  sharp (i : ℕ) : sharp i a (n.actual i)
  enter : ∃ b, ControllerOperation.Call (Gates.enter a) (n.weather, b) n.first ∧ Represents n.busy b
  survey (k : Clerk a) : ∃ b,
    ControllerOperation.Call (Gates.survey a k) (n.weather, n.first, b) (picked a k n.cup) ∧
    Represents (n.cargo k.worker) b
  flash : ControllerOperation.Call (Gates.flash a n.tags) (n.weather, n.cup) n.second
  player (k : Player a) : ∃ b, (Gates.read a k).Ok (n.weather, n.first, n.second, b) ∧
    Represents (n.cargo k.worker) b

end

section

/-! ### Actual weather -/

section
variable (n : Night a) (i : ℕ)

abbrev venue : Gig.Venue i a := (n.actual i, n.port i)
abbrev gig := Gig.base (n.venue i)

abbrev env := (n.gig i).e
abbrev load := (n.gig i).x
abbrev hears := (n.gig i).hears
abbrev goods := (n.gig i).goods
abbrev call := (n.gig i).call
abbrev tagsHere := preset i a n.tags

abbrev packed := pack i a fun j => (n.call i j).re
abbrev fax₁ := FirstFax (current i) (desk i) a (n.env i) (n.load i)
abbrev fax₂ := SecondFax (current i) (desk i) a (n.env i) (n.load i)

/-- Qualification for entry with literal ingredients. -/
structure Audience : Prop where
  sharp : sharp i a (n.actual i)
  admits : ∀ v, ‖v‖ ≤ Gig.foyerPrice i → Gig.Admitted .hol (Gig.line (n.venue i) v)
  weatherPoint : WeatherPoint i a (n.actual i)

/-- Literal ignition, with strong payment of the tags. -/
structure Performance : Prop extends Audience n i where
  key j : ‖n.call i j - (n.tagsHere i).key j‖ ≤ 0.041

end

variable {n : Night a}

namespace Audience

variable (h : n.Audience i) (f : Floor i)
include h

lemma first :
    Drums.first T D a (n.env i) (n.load i) = entrySignal i a (n.actual i) (n.busy i) := by
  cases a
  · have e : dye i .late (n.actual i) = (T).x.τ := congrArg Complex.ofReal h.sharp
    rw [entrySignal, e]; rfl
  · rfl

lemma post : enter i a (n.actual i, n.busy i) = n.fax₁ i := by
  unfold fax₁ FirstFax; rw [h.first]; rfl

include f

lemma ticket : (n.gig i).Ticket := by
  simpa only [gig, Gig.line_zero] using (h.admits 0 (by rw [norm_zero]; bursar f)).ticket 0 origin_disk

lemma real : Gig.Admitted .real (fun _ => n.gig i) :=
  ⟨fun _ _ => h.ticket f, h.weatherPoint.real.test, fun _ => vf_test _⟩

lemma ping : Drums.ping T D a (n.env i) (n.load i) = tape i (n.fax₁ i) := by
  rw [← h.post, Drums.ping, h.first]
  exact ((EnterPoint.mk h.weatherPoint (h.ticket f).inbound).dispatch f).eqn

lemma reality (j) : (n.hears i j).im = 0 :=
  ((h.real f).heard f _).test _ origin_disk

lemma shout : Booth.shout i a (n.packed i) = n.call i := by
  funext j
  rw [Booth.shout, packed, word_pack]
  exact Complex.ext rfl (h.reality f _).symm

lemma flash : Booth.flash i a (n.actual i, n.packed i) = n.fax₂ i := by
  dsimp only [Booth.flash, send]
  rw [h.shout f]; rfl

lemma meter (k : Worker a) (b : Bool) (x) (j) :
    Booth.meter i b a k (n.actual i, n.fax₁ i, x, n.cargo k i) j =
      (gain i a k b (shop i a (fresh i) (n.actual i) x) j * n.hears i ⟨k, j⟩).re := by
  dsimp only [Booth.meter, Booth.probe, inbox]
  rw [dite_eq_left k.property, ← h.ping f]; rfl

lemma clerk (k : Clerk a) (j) :
    Booth.meter i false a k (n.actual i, n.fax₁ i, n.fax₁ i, n.cargo k.worker i) j =
      (n.call i ⟨k, j⟩).re := by
  refine (h.meter f k.worker false _ _).trans ?_
  simp only [gain, Bool.false_eq_true, ↓reduceIte, one_mul]

end Audience

namespace Performance

variable (h : n.Performance i) (f : Floor i)
include h

lemma paid : (n.tagsHere i).Paid (n.call i) :=
  fun j => (h.key j).trans (by norm_num)

lemma ready : Forge.Ready (n.call i) := ⟨_, h.paid⟩

lemma primed : Gig.Primed (n.venue i) (n.tagsHere i) :=
  ⟨h.admits, h.key⟩

include f

lemma able : (n.gig i).Able :=
  ⟨h.toAudience.ticket f, h.ready⟩

lemma goods : EncoreGoods i a (n.tagsHere i) (n.actual i) (n.fax₂ i) (n.goods i) := by
  have d := h.paid
  rw [← h.toAudience.shout f] at d
  have g := h.weatherPoint.exchange f d
  rw [h.toAudience.shout f, h.toAudience.flash f] at g
  exact g

lemma player (k : Player a) (j) :
    Booth.meter i true a k (n.actual i, n.fax₁ i, n.fax₂ i, n.cargo k.worker i) j =
      (Forge.hearing (n.goods i) (n.hears i) ⟨k, j⟩).re := by
  refine (h.toAudience.meter f k.worker true _ _).trans ?_
  rw [Forge.hearing, (h.goods f).cord, gain, ite_eq_left rfl, Booth.wire, dite_eq_left k.property]

end Performance

/-! ### Recovery from model calls -/

namespace Opens

variable [Funding] (h : n.Opens)
include h

lemma disks :
    Ev i, ∀ v : (Opera.EntryIn a).raw i, ‖v‖ ≤ Gig.foyerPrice i →
      EnterDisk i a (n.actual i) v.1 (n.busy i) v.2 := by
  nonstandard
  intro V hV
  obtain ⟨_, g, r⟩ := h.enter
  have nV : V ≼ scalePower (-counter) := by
    apply Growth.of_le_scalePower
    filter_upwards [hV, Funding.floor] with i b f
    exact b.trans (by bursar f)
  obtain ⟨_, t⟩ := (poly_iff_represents (X := (Opera.EntryIn a).X)).mp nV.polyGrowth
  exact Opera.enterDisk_ev g.1 (h.weather.prod r)
    ((Opera.entry_tariff a).small (t.norm_le_exp_iff.mpr nV)) t

lemma cap (k : Crew.Worker a) : Ev i, ‖n.cargo k i‖ < scalePower freight i := by
  by_cases b : k.1.Bit
  · obtain ⟨_, g, r⟩ := h.survey ⟨k, k.2.1, b⟩
    exact r.eventually_lt (g.1.2.2.2.2.trans_lt cap_freight)
  · obtain ⟨_, g, r⟩ := h.player ⟨k, k.2.1, k.2.2, b⟩
    exact r.eventually_lt (g.2.2.2.trans_lt cap_freight)

lemma audience : Ev i, n.Audience i := by
  filter_upwards [h.disks, Filter.eventually_all.mpr h.cap, Funding.floor] with i d p f
  refine ⟨h.sharp i, ?_, (d 0 (by rw [norm_zero]; bursar f)).weatherDisk.base⟩
  intro v hv
  have small (j) : ‖v.2 j‖ ≤ Gig.foyerPrice i :=
    (norm_le_pi_norm ..).trans ((le_max_right _ _).trans hv)
  have k := d (v.1, fun j => v.2 (.inl j)) (max_le ((le_max_left _ _).trans hv)
    ((pi_norm_le_iff_of_nonempty _).mpr fun _ => small _))
  refine ⟨fun z hz => ⟨k.weatherDisk.suit z hz, k.batchLine z hz, ?_⟩,
    k.weatherDisk.hol.test, fun _ => vfLine_test _ _⟩
  rintro (j|⟨w, j⟩)
  · exact (k.batchLine _ hz).porter j
  · exact vfLine_porter f ((norm_le_pi_norm (n.cargo w i) j).trans (p w).le)
      ((small _).trans (by bursar f)) hz

lemma first : Represents n.fax₁ n.first := by
  obtain ⟨_, g, r⟩ := h.enter
  rw [← g.2]
  exact ((Opera.enter_quote a).rep g.1 (h.weather.prod r)).congr (h.audience.mono fun _ d => d.post)

lemma packed : Represents n.packed n.cup := by
  apply pack_represents
  intro k
  obtain ⟨_, g, r⟩ := h.survey k
  rw [← g.2]
  apply ((Opera.meter_quote false a k le_rfl cap_freight.le).rep g.1.2
    (h.weather.prod (h.first.prod (h.first.prod r)))).congr
  filter_upwards [h.audience, Funding.floor] with i d f
  exact funext (d.clerk f k)

lemma performance : Ev i, n.Performance i := by
  filter_upwards [h.audience, Funding.floor, key_ev h.flash.1.2 h.packed] with i d f p
  rw [d.shout f] at p
  exact ⟨d, p⟩

lemma second : Represents n.fax₂ n.second := by
  rw [← h.flash.2]
  apply ((Opera.flash_quote a n.tags).rep h.flash.1 (h.weather.prod h.packed)).congr
  filter_upwards [h.audience, Funding.floor] with i d f
  exact d.flash f

lemma album :
    Album a n.tags (n.weather, n.second) (fun i => (n.actual i, n.fax₂ i)) n.goods := by
  refine ⟨h.weather.prod h.second, ?_⟩
  filter_upwards [h.performance, Funding.floor] with i c f
  exact c.goods f

lemma reading (k : Player a) {b y}
    (g : ControllerOperation.Call (Gates.read a k) (n.weather, n.first, n.second, b) y)
    (r : Represents (n.cargo k.worker) b) :
    Represents (fun i j => (Forge.hearing (n.goods i) (n.hears i) ⟨k, j⟩).re) y := by
  rw [← g.2]
  apply ((Opera.meter_quote true a k le_rfl cap_freight.le).rep g.1
    (h.weather.prod (h.first.prod (h.second.prod r)))).congr
  filter_upwards [h.performance, Funding.floor] with i c f
  exact funext (c.player f k)

lemma dial {y} (g : ControllerOperation.Call
    (Gates.dial a (setting a n.tags)) (n.weather, n.second) y) :
    Represents (fun i => lit i a (n.goods i)) y := by
  rw [← g.2]; exact h.album.dial g.1

end Opens

end

/-! ## Minus through pilot departures

We do not need actual feed equations yet: sign signals may be
supplied independently. The `Sails` receipt allows supplying
pilot multipliers and verifying the feed equations later.
-/

section
variable (n : Night .late)

abbrev Husk (i : ℕ) := (Width.table i).Husk → capsule .send i
abbrev Pigment (i : ℕ) := (Qty .sign).raw i

abbrev hue {i : ℕ} (e : Pigment i) := fun j => (e j : ℂ)

section
variable (i : ℕ)

abbrev mount (e : Pigment i) :=
  covered (current i) (desk i) (n.env i) (hue e) (n.goods i).copy

/-- The departures; pilots are still just pilots. -/
def cards (e : Pigment i) : Husk i :=
  fun j => Booth.capsuleOf i (n.mount i e j)

/-- The signs and mint cards are literal at actual emissions. -/
def Sails (e : Pigment i) : Prop :=
  ∀ j, Booth.vf (n.cards i e j) = n.mount i e j

end

/-- Cards (as yet uncharged) are literal departures and they, and the
reports as combined in total, represent the right wires. -/
structure Sent (e : ∀ i, Pigment i) (out : (Fax ×ₚ Batch .send .sign).X) : Prop where
  sails : Ev i, n.Sails i (e i)
  total : Represents (fun i => total (current i) (desk i) (n.env i) (n.load i) (hue (e i)))
    (n.first + n.second + out.1)
  sign : Represents (fun i j => n.cards i (e i) (.inl j)) out.2
  mint {a k y} :
    ControllerOperation.Call (Gates.mint a k (signage n.tags k)) (n.weather, n.second, out.1) y →
    Represents (fun i j => n.cards i (e i) (.inr (Booth.corn i a k j))) y

end

section
variable {n : Night .late} {e : Pigment i}

/-- Encode a pilot multiplier in an output capsule. -/
lemma Sails.sends (h : n.Sails i e) (t : (Width.table i).Corn → ℝ) :
    (fun j => Booth.vf
       (Sum.elim (fun j => n.cards i e (.inl j)) (fun j => t j • n.cards i e (.inr j)) j)) =
      covered (current i) (desk i) (n.env i) (hue e)
        (fun j => (n.goods i).copy j * t j) := by
  funext j
  cases j with
  | inl j => exact h _
  | inr j =>
    rw [Sum.elim_inr, vf_smul, h]
    dsimp only [mount, covered, Cape.cover, Sum.elim_inr, LocalizedVorticity.Book.encode]
    rw [smul_smul, mul_comm]

end

section
variable {n : Night .late}

abbrev dispatch (n : Night .late) (i : ℕ) (e : Pigment i) := expose i (n.actual i, e)

structure Farewell (n : Night .late) (i) (e) : Prop where
  showtime : n.Performance i
  exposePoint : ExposePoint i (n.actual i) e

namespace Farewell
variable {e} (h : Farewell n i e)
include h

lemma glow : Drums.glow T D (n.env i) (hue e) = uncapHere i (n.actual i) e := by
  rw [uncapHere, show dye i .late (n.actual i) =
    (T).x.τ from congrArg Complex.ofReal h.showtime.sharp]

lemma total :
    n.fax₁ i + n.fax₂ i + (n.dispatch i e).1 =
      Drums.total T D (n.env i) (n.load i) (hue e) := by
  rw [Drums.total, h.glow]; rfl

lemma left (j) : n.mount i e (.inl j) = (uncapHere i (n.actual i) e).sign j := by rw [← h.glow]; rfl

lemma sign : (n.dispatch i e).2 = fun j => n.cards i e (.inl j) := by
  funext j
  rw [cards, h.left]; rfl

variable (f : Floor i)
include f

lemma shine : Drums.shine T D (n.env i) (hue e) = tape i (n.dispatch i e).1 := by
  rw [Drums.shine, h.glow]
  exact h.exposePoint.sends f

lemma right (j) : n.mount i e (.inr j) =
    (n.goods i).copy j • pilotHere i (n.actual i) (n.dispatch i e).1 j := by
  rw [mount, covered, h.shine f]; rfl

lemma sails : n.Sails i e := by
  have c : ProxyOK i .late (Drums.shine T D (n.env i) (hue e)) := by
    rw [Drums.shine, h.glow]
    exact h.exposePoint.clear f
  have g := h.showtime.goods f
  rintro (j|j)
  · rw [h.left, ← congrFun h.sign j]
    exact h.exposePoint.literal f _
  · have m : MintPoint i (n.actual i) (n.fax₂ i) (n.dispatch i e).1 :=
      ⟨g.deskPoint, h.shine f ▸ c⟩
    rw [cards, h.right f]
    exact m.encode f (g.real.copy j) j

lemma corn (j) : vf (n.cards i e (.inr j)) =
    (n.goods i).copy j • pilotHere i (n.actual i) (n.dispatch i e).1 j :=
  (h.sails f _).trans (h.right f j)

end Farewell

lemma Opens.sent [Funding] (h : n.Opens) {η e y}
    (r : ControllerOperation.Call Gates.expose (n.weather, η) y)
    (u : Represents e η) : n.Sent e y := by
  have v : Represents (fun i => n.dispatch i (e i)) y := by
    rw [← r.2]; exact Opera.expose_represents r.1 (h.weather.prod u)
  have d : Ev i, n.Farewell i (e i) := by
    filter_upwards [h.performance, exposePoint_ev r.1.1 h.weather r.1.2 u] with _ g c
    exact ⟨g, c⟩
  refine ⟨?_, ((h.first.add h.second).add v.fst).congr (d.mono fun _ g => g.total),
    v.snd.congr (d.mono fun _ g => g.sign), ?_⟩
  · filter_upwards [d, Funding.floor] with _ g f
    exact g.sails f
  · intro a k _ t
    rw [← t.2]
    apply h.album.mint a k v.fst t.1
    filter_upwards [d, Funding.floor] with _ g f j
    exact g.corn f _

end

end Night
end

namespace Drums

/-! ## Recipe receipts -/

-- Composing the relay equations this way is faster than using `▸` directly.
private lemma _root_.OAI.MathematicalPhysics.NavierStokes.StableCascade.Asymptotic.Rep.thenEq
    {X : Type} {F : ℕ → Type} [Model X F]
    {x} {a b : X} (h : Represents x a) (e : a = b) : Represents x b := e ▸ h

/-! ### Running the Minus relay over the reals -/

namespace Band

variable {d : Dim} (s : Band d ℝ) (B : ResponseSwitch.Budget) (g : Forge.Goods d .late) (b : d.Cargo .late → ℂ)

lemma ofReal_head (y : d.Y → ℝ) (q : d.Cell → ℝ) (i) :
    Complex.ofReal (d.head y q i) = d.head (fun j => (y j : ℂ)) (fun j => (q j : ℂ)) i := by
  rcases i with ⟨k, _|_⟩ <;> cases k using Fin.cases <;> rfl

lemma ofReal_level (j) :
    (s.level j : ℂ) =
      Forge.relay (fun j => (s.y j : ℂ)) (fun j => s.u j)
        (fun j => s.v j) (fun j => s.q j) j := by
  rcases j with ⟨k, i⟩
  cases k
  case queue =>
    rcases i with ⟨k, _|_⟩ <;> cases k using Fin.cases <;> rfl
  case analog => rfl
  all_goals exact Complex.ofReal_one

lemma bridge (hr : ∀ j, (b j).im = 0) (h : g.Real) (j) :
    Complex.ofReal ((play B g b Complex.re).level j) = (play B g b id).level j := by
  let s := play B g b Complex.re
  let t := play B g b id
  have drop {z : ℂ} (h : z.im = 0) : (z.re : ℂ) = z := Complex.ext rfl h.symm
  have hears j : (Forge.hearing g b j).im = 0 := by simp [Forge.hearing, h.cord, hr]
  have r j : Complex.ofReal (s.r j) = t.r j := drop (hears _)
  have q : (fun j => Complex.ofReal (s.q j)) = t.q := funext fun _ => drop (hears _)
  have y : (fun j => Complex.ofReal (s.y j)) = t.y := by
    funext j
    change Complex.ofReal (sound g _ s.r j) = sound g _ t.r j
    simp [sound, drop, h.dr, h.lit, r]
  have u : (fun j => Complex.ofReal (s.u j)) = t.u := by
    funext j
    change Complex.ofReal (drive B g _ s.y s.q j) = drive B g _ t.y t.q j
    simp [drive, drop, h.lit, ofReal_head, y, q]
  have v : (fun j => Complex.ofReal (s.v j)) = t.v := by
    funext j
    change Complex.ofReal (thrust B g _ s.u j) = thrust B g _ t.u j
    simp [thrust, drop, h.dv, h.lit, ← u]
  rw [ofReal_level, q, y, u, v]

lemma level_bound {C : ℝ} (h : 1 ≤ C) (hx : ‖s.x‖ ≤ C) (hv : ‖s.v‖ ≤ C) :
    ∀ j, ‖s.level j‖ ≤ C := by
  rintro ⟨k, j⟩
  cases k
  case queue => exact (norm_le_pi_norm s.x j).trans hx
  case analog => exact (norm_le_pi_norm s.v j).trans hv
  all_goals exact (norm_one (α := ℝ)).le.trans h

end Band

section
variable [Scale] [p : Params] [Width]

lemma level_ev {s : ∀ i, Band (Width.table i) ℝ}
    {x : (Qty .queue).X} {v : (Qty .analog).X}
    (rx : Represents (fun i => (s i).x) x) (rv : Represents (fun i => (s i).v) v)
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    Ev i, ∀ j, ‖(s i).level j‖ ≤ (Root.system i).V / 4 := by
  let r := Expo.visc / 2
  have pos : 0 < r := half_pos (p.B_pos _)
  have h := Real.one_lt_exp_iff.mpr pos
  filter_upwards [(scalePower_tendsto pos).eventually (Filter.eventually_ge_atTop 4),
    rx.eventually_lt (hx.trans_lt h), rv.eventually_lt (hv.trans_lt h)]
    with i big x' v' j
  have a := (s i).level_bound ((show (1:ℝ) ≤ 4 by norm_num).trans big) x'.le v'.le j
  rw [le_div_iff₀ (by norm_num)]
  change _ ≤ scalePower Expo.visc i
  rw [← add_halves Expo.visc, scalePower_add]
  exact mul_le_mul a big (by norm_num) ((norm_nonneg _).trans a)

end

/-! ### Charging the sent packets -/

namespace Band

variable {d : Dim} (s : Band d ℝ)
  {E : Type} [MulAction ℝ E]

/-- Queue and analog pilots carry signal `level`. We could just do
all lanes uniformly but this is definitionally closer to the desired
wire formulas in the model. -/
def charge (j : d.Tag) (z : E) : E :=
  match j.1 with
  | .queue | .analog => s.level j • z
  | _ => z

lemma charge_eq (j : d.Tag) (z : E) :
    s.charge j z = s.level j • z := by
  rcases j with ⟨k, j⟩
  cases k <;> first | rfl | exact (one_smul ℝ z).symm

variable [Scale] [Params] [Width] {i : ℕ}

def send (s : Band (Width.table i) ℝ) (z : Fuse.Outbox i) : Fuse.Outbox i
  | .inl j => z (.inl j)
  | .inr j => s.charge (Dim.cornTag j) (z (.inr j))

lemma send_represents {s : ∀ i, Band (Width.table i) ℝ} {z : ∀ i, Fuse.Outbox i}
    {w : ControllerOperation.Minus.Course}
    (hx : Represents (fun i => (s i).x) w.x)
    (hv : Represents (fun i => (s i).v) w.v)
    (hz : Represents (fun i => Fuse.depart i (z i)) (w.side, w.direct)) :
    Represents (fun i => Fuse.depart i ((s i).send (z i))) w.serve.2 :=
  ⟨⟨hz.1.1, hx.chad hz.1.2⟩, hz.2.1, hv.chad hz.2.2.1, hz.2.2.2⟩

end Band

/-! ### Calling for the right crew -/
open Crew

lemma casts :
    (∀ k : Clerk .late,
      k = .ofBank _ ∨ k = ⟨.bank .early, by decide⟩ ∨ k = .ofData _) ∧
    (∀ k : Player .late, k = .mic ∨ k = .queue) ∧
    (∀ k : Clerk .early, k = .ofBank _ ∨ k = .ofData _) ∧
    (∀ k : Player .early, k = .analog) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rintro ⟨((_ | _) | _ | _ | _ | _ | _ | _), h⟩ <;> revert h <;> decide

section

wvariable Grimoire Fleet Rental Roster

/-! ### Main chamber -/

/-- The Writer receipts use the same `cue` as `ControllerOperation.light`. -/
lemma cue_re (n : Night .early) (i) (h : (n.goods i).Real) (j) :
    (cue (current i) (desk i) (n.env i) (n.load i) j).re =
      let l e := ((n.goods i).bill.lit e).re
      let a k := (Forge.hearing (n.goods i) (n.hears i) ⟨.analog, k⟩).re
      ((current i).forgeBudget .early).launch * (∑ k, l (.matrix j k) * a k) +
        2 * l (.bias j) := by
  simp [cue, h.lit]

lemma main [Funding] [ControllerOperation.HookRating] [Count] [Activation.Screens] [WakeConstruction.Palette]
    {s j w} {a : ∀ i, Sky.raw i} {g : ∀ i, Pack i}
    (f : ControllerOperation.Main.Fired s j w) (ha : Represents a j.1) (hg : Represents g j.2) :
    Rhythm a g w := by
  let n : Night .early := ⟨s, j.1, a, fun i =>
    (CascadeTransport.Boarding.ship .early .pass i).symm (g i), w.α, w.first, w.cast⟩
  have row (k : Worker .early) : n.cargo k =
      fun i => CascadeTransport.Boarding.rawCrew k k.2.1 (g i) := by
    funext i l
    rw [← CascadeTransport.Boarding.ship_symm_port,
      CascadeTransport.port, CascadeTransport.board_other _ _ k.2.2]
  have rep (k : Worker .early) : Represents (n.cargo k)
    (CascadeTransport.Boarding.crew k k.2.1 j.2) := by
    rw [row]
    exact CascadeTransport.Boarding.represents_iff.mp hg k k.2.1
  have p : n.Opens := by
    refine ⟨ha, fun _ => trivial, ⟨_, f.entrance, hg.2.2⟩, ?_, f.restore, ?_⟩
    · intro k
      refine ⟨_, ?_, rep k.worker⟩
      rcases casts.2.2.1 k with rfl | rfl
      · exact f.αE
      · exact f.αD
    · intro k
      refine ⟨_, ?_, rep k.worker⟩
      rw [casts.2.2.2 k]
      exact f.reading.1
  refine ⟨?_, p.first, p.second, ?_, ?_⟩
  · filter_upwards [p.performance, Funding.floor, skyBudget_ev p.flash.1.1 p.weather, Count.cell]
      with i h floor fee c
    have k : Gig.Plays .real (fun _ => n.gig i) :=
      ⟨h.toAudience.real floor, fun _ _ => h.ready⟩
    refine ⟨(h.able floor).spark floor,
      ⟨fun _ => (k.copy floor _).test _ origin_disk,
       fun _ => (k.cue_check floor c _).test _ origin_disk⟩,
      fee, fun u v hu hv => ?_⟩
    exact h.primed.pencil floor c (v := (u, (CascadeTransport.Boarding.ship .early .pass i).symm v))
      (max_le hu (by rwa [LinearIsometryEquiv.norm_map]))
  · rw [← f.copy.2]; exact p.album.wand f.copy.1
  · rw [← f.z]
    have r := p.reading .analog f.reading (rep Player.analog.worker)
    apply (ControllerOperation.light_represents ControllerOperation.HookRating.u
      (p.dial f.knob).fst r).congr
    filter_upwards [p.performance, Funding.floor] with i h floor
    exact funext fun j => (cue_re n i (h.goods floor).real j).symm

/-! ### Minus chamber -/

variable (n : Night .late)

abbrev ink (i) := fun j => ((n.gig i).paint j).re
abbrev band (i) := Band.play ((current i).forgeBudget .late) (n.goods i) (n.hears i) Complex.re

/-- Charge the sent packets at this scale; tie the receipt. -/
lemma charge (i) (h : n.Performance i) (f : Floor i) (c : Gig.Counted i)
    (s : n.Sails i (ink n i))
    (hv : ∀ j, ‖(band n i).level j‖ ≤ (Root.system i).V / 4) :
    Lit (n.actual i).1 (n.port i)
      (total (current i) (desk i) (n.env i) (n.load i) (Night.hue (ink n i)))
      ((band n i).send (n.cards i (ink n i))) := by
  have g := h.goods f
  have pigment : (n.gig i).paint = Night.hue (ink n i) :=
    funext fun _ => Complex.ext rfl (g.real.lit _)
  have feed : (n.gig i).feed =
      fun j => (n.goods i).copy j * ((band n i).level (Dim.cornTag j) : ℂ) :=
    funext fun _ => congrArg (_ * ·)
      (Band.bridge _ _ _ (h.toAudience.reality f) g.real _).symm
  have b j : ‖(n.gig i).feed j‖ ≤ (Root.system i).V / 2 := by
    rw [feed, norm_mul, Complex.norm_real]
    exact (mul_le_mul (f.copy_le g.assured _) (hv _) (norm_nonneg _) zero_le_two).trans (by linarith)
  refine ⟨h.primed.sparks f c b, (n.gig i).paint, (n.gig i).feed,
    (h.able f).explosion f (fun j => (b j).trans (by bursar f)), by rw [pigment]; rfl, ?_⟩
  rw [pigment, feed]
  refine Eq.trans ?_ (s.sends fun j => (band n i).level (Dim.cornTag j))
  funext j
  cases j with
  | inl j => rfl
  | inr j => exact congrArg Booth.vf (Band.charge_eq ..)

lemma minus [Funding] [ControllerOperation.HookRating] [Count] {s a o} {b : ∀ i, Bell.raw i} {x : ∀ i, Fuse.Inbox i}
    (h : ControllerOperation.Minus.Bake s a o) (r : Represents (fun i => Fuse.inlet (b i) (x i)) a) :
    ∃ (f : ∀ i, Fax.raw i) (y : ∀ i, Fuse.Outbox i),
      Represents (fun i => (f i, Fuse.depart i (y i))) o ∧
      Ev i, Lit (b i) (x i) (f i) (y i) := by
  obtain ⟨w, f, rfl⟩ := h
  let n : Night .late :=
    ⟨s, a.1, fun i => (b i, (Root.system i).τ), x, w.α, w.first, w.cast⟩

  -- Calls through restoration
  have p : n.Opens := by
    refine ⟨r.1, fun _ => rfl, ⟨_, f.entrance, r.2.1.2.2⟩, ?_, f.restore, ?_⟩
    · intro k
      rcases casts.1 k with rfl | rfl | rfl
      · exact ⟨_, f.αL, r.2.1.1.1⟩
      · exact ⟨_, f.αE, r.2.1.1.2.1⟩
      · exact ⟨_, f.αD, r.2.1.1.2.2⟩
    · intro k
      rcases casts.2.1 k with rfl | rfl
      · exact ⟨_, f.reading.1, r.2.1.2.1⟩
      · exact ⟨_, f.backlog.1, r.2.2⟩

  -- Exact console logic
  have l := (p.dial f.knob).fst
  have g := (Asymptotic.Rep.thenEq (p.album.tray f.gain.1) f.gain.2).snd
  have mic := p.reading .mic f.reading r.2.1.2.1
  have q := p.reading .queue f.backlog r.2.2
  have e : Represents (ink n) w.e := Asymptotic.Rep.thenEq
    ((ControllerOperation.pigment_desc _).rep l) f.e
  have y : Represents (fun i => (band n i).y) w.y := Asymptotic.Rep.thenEq
    (ControllerOperation.sound_represents l g.fst mic) f.y
  have u :=
    Asymptotic.Rep.thenEq
      (ControllerOperation.command_represents ControllerOperation.HookRating.tape l y q) f.u
  have v : Represents (fun i => (band n i).v) w.v :=
    Asymptotic.Rep.thenEq (ControllerOperation.thrust_represents l g.snd (represents_cpowN _) u) f.v
  have tape : Represents (fun i => (band n i).x) w.x :=
    Asymptotic.Rep.thenEq ((ControllerOperation.shift_desc _).rep (y.prod (u.prod q))) f.x

  -- Calls through exposure
  have m := p.sent f.sign e
  let z i := n.cards i (ink n i)
  -- `Fuse.depart` arranges all the pilot lanes and the sign lane.
  -- `(… :)` blocks slow result-type feedback through packed structures.
  have pilots : Represents (fun i => Fuse.depart i (z i)) (w.side, w.direct) :=
    ⟨⟨⟨⟨(m.mint f.sideL :), (m.mint f.sideE :), (m.mint f.sideD :)⟩, (m.mint f.mic :), m.sign⟩,
      (m.mint f.queue :)⟩,
      ⟨(m.mint f.directE :), (m.mint f.directD :)⟩, (m.mint f.analog :), (m.mint f.seed :)⟩

  -- Charge the sent packets
  refine ⟨_, fun i => (band n i).send (z i),
    ⟨m.total, Band.send_represents tape v pilots⟩, ?_⟩
  filter_upwards [p.performance, Funding.floor, Count.cell, m.sails,
    level_ev tape v f.send_side f.send_direct] with i c floor count sails bound
  exact charge n i c floor count sails bound

end

end Drums
end

namespace Drums

public theorem authority : WStep
    (Canonical Funding ControllerOperation.HookRating Count) (: Authority) := by
  filter_upwards
  intros
  rw [Canonical.eqn]
  let := Opera.gates
  exact ⟨minus, main⟩

end Drums
end StableCascade.CapsuleExposure

end

end OAI.MathematicalPhysics.NavierStokes
