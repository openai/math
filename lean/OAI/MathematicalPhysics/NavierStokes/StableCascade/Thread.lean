module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Game
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposurePayload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Shelf
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedbackStatement


open OAI.Analysis.AsymptoticField.Entropy OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Boot


abbrev Tape (Y U : Type*) (d : ℕ) := Fin (d + 1) → Y × U

/-- Packet state to and from normal-form tape signals. -/
structure Queue (𝕜 Y U Q : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] (d : ℕ) where
  read : Q →L[𝕜] Tape Y U d
  write : Tape Y U d →L[𝕜] Q
  thru : Function.LeftInverse read write

namespace Queue

variable {𝕜 Y U Q : Type*} [NontriviallyNormedField 𝕜] {d : ℕ}

/-- Insert one new entry, with older entries shifted, oldest dropped. -/
def push (yu : Y × U) (r : Tape Y U d) : Tape Y U d :=
  Fin.cases yu (fun j => r j.castSucc)

/-- Inputs to law: y for lags 0,...,d; u for lags 1,...,d + 1. -/
def head (y : Y) (r : Tape Y U d) : Tape Y U d := fun j =>
  (Fin.cases y (fun j => (r j.castSucc).1) j, (r j).2)

variable [NormedAddCommGroup Y] [NormedAddCommGroup U]
variable [NormedSpace 𝕜 Y] [NormedSpace 𝕜 U] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
variable (A : Queue 𝕜 Y U Q d)

/-- Next queue state: depends on age-zero inputs; supplied at issue for child. -/
def next (yu : Y × U) (q : Q) : Q := A.write (push yu (A.read q))

end Queue

open Analysis.AsymptoticField DelayedFeedback
open scoped FastCol DelayedFeedback.FastGL

variable [Scale]

abbrev Register (S : Setup) (d : ℕ) (Q : Type) [NormedAddCommGroup Q] [NormedSpace 𝓡 Q] :=
  Queue 𝓡 S.Y S.U Q d

end StableCascade.Boot

namespace StableCascade.ControllerOperation

open Analysis.AsymptoticField RegularStages
open scoped FastCol

/-! ## Patching oracles -/

section
open ResponseSwitch

variable (d : ℕ → Dim)

abbrev Code (A : ℕ → Type) := Ultra (fun i => A i → (d i).Menu)

abbrev Tone := Ultra (fun i => (d i).Y → Fin 3 → (d i).Menu)
abbrev Ink := Code d (fun i => Color (d i))
abbrev Trim := Code d (fun i => (d i).U)
abbrev Slider := Code d (fun i => (d i).U × (d i).Cell)

/-- All late oracles, split for independent programming. -/
structure Pick where
  tone : Tone d
  ink : Ink d
  trim : Trim d
  law : Slider d

variable {d}

namespace Pick

instance : Inhabited (Pick d) :=
  ⟨⟨Classical.ofNonempty, Classical.ofNonempty, Classical.ofNonempty, Classical.ofNonempty⟩⟩

variable (w : Pick d)

def raw (i) : (d i).Entry .late → (d i).Menu
  | .tune c r => reprSeq w.tone i r c
  | .emit c r => reprSeq w.ink i (c, r)
  | .static r => reprSeq w.trim i r
  | .ctrlY k r a => reprSeq w.law i (r, k, .inl a)
  | .ctrlU k r a => reprSeq w.law i (r, k, .inr a)

def select : Selection .late d := Ultra.mk w.raw

end Pick

variable [Scale] {p : Phase}

variable {A : ℕ → Type} [∀ i, Fintype (A i)]

/-- On any coefficient, can reach $[-1, 1]$. -/
def Adjustable (t : Table p d) : Prop :=
  ∀ x : 𝓡, |x| ≤ 1 → ∀ e, ∃ j, cget (cget t e) j = x

lemma adjustable {t : Table p d} {g l k} (h : Valid t g l k) (tail : Rapid fun i => (d i).tail) :
    Adjustable t := fun _ hx => h.reach_one tail hx

/-- Coefficients within the reachable range. -/
def Within (x : ArrR A) : Prop :=
  ∀ e, |cget x e| ≤ 1

lemma within_of_small {x : ArrR A} (hx : ‖x‖ < 1) : Within x := by
  intro a
  by_contra! h
  have g := norm_mono zero_le_one h.le
  rw [norm_abs_eq_norm, norm_one] at g
  exact hx.not_ge (g.trans (norm_cget_le _ _))

/-- Coefficient panel at the specified code has prescribed value,
in a portion of the table addressed by `band`. -/
def Plays (t : Table p d) (band : ∀ i, A i → (d i).Entry p) (code : Code d A) (x : ArrR A) :=
  Represents (fun i a => reprSeq t i (band i a) (reprSeq code i a)) x

lemma Plays.unique {t : Table p d} {band code} {x y : ArrR A}
    (hx : Plays t band code x) (hy : Plays t band code y) : x = y :=
  Represents.eq hx hy

lemma Plays.get {t : Table p d} {band code} {x : ArrR A}
    (hx : Plays t band code x) (a : Ultra A) :
    cget x a =
      cget (cget t (Ultra.mk fun i => band i (reprSeq a i))) (app code a) :=
  (Represents.cget hx (represents_reprSeq a)).eq
    (((represents_reprSeq t).cget (Ultra.represents_mk _)).cget (Ultra.represents_mk _))

/-- Program a whole band. Pick raw values minimizing distance; pointwise sharp
reachability suffices to see that the errors are negligible. -/
lemma Adjustable.set [∀ i, Nonempty (A i)]
    {t : Table p d} (h : Adjustable t) (band : ∀ i, A i → (d i).Entry p)
    {x : ArrR A} (hx : Within x) :
    ∃ code, Plays t band code x := by
  choose best _ hb using fun i (a : A i) => Finset.univ.exists_min_image
    (fun j => ‖reprSeq t i (band i a) j - reprSeq x i a‖) Finset.univ_nonempty
  refine ⟨Ultra.mk best, ColArray.represents_iff.mpr fun a => ?_⟩
  let r := Ultra.mk (fun i => band i (a i))
  obtain ⟨j, hj⟩ := h _ (hx (Ultra.mk a)) r
  let pick := Ultra.mk (fun i => reprSeq (Ultra.mk best) i (a i))
  have row := (represents_reprSeq t).cget (Ultra.represents_mk (fun i => band i (a i)))
  have val := (represents_reprSeq x).cget (Ultra.represents_mk a)
  have code : Represents _ pick := Ultra.represents_mk _
  have out := row.cget code
  have via := row.cget (represents_reprSeq j)
  have le : ‖cget (cget t r) pick - cget x (Ultra.mk a)‖ ≤
      ‖cget (cget t r) j - cget x (Ultra.mk a)‖ :=
    (out.sub val).norm_le_norm_of_ev (via.sub val)
      ((Ultra.ev_eq (represents_reprSeq _) (Ultra.represents_mk best)).mono fun i hi => by
        rw [hi]
        exact hb i _ _ (Finset.mem_univ _))
  rw [hj, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at le
  rw [← le]
  exact out

namespace Pick

variable (w : Pick d) (t : Table .late d)

abbrev lit := ResponseSwitch.select w.select t

lemma tone_lit_represents (c) {t₀} (ht : Represents t₀ t) :
    Represents (fun i r => t₀ i (.tune c r) (reprSeq w.tone i r c)) (tune d c (w.lit t)) :=
  (tune_desc d c).rep (select_represents (Ultra.represents_mk w.raw) ht)

lemma ink_plays :
    Plays t (fun _ p => .emit p.1 p.2) w.ink (pigment d (w.lit t)) :=
  (pigment_desc d).rep (select_represents (Ultra.represents_mk w.raw) (represents_reprSeq t))

lemma trim_plays :
    Plays t (fun _ => .static) w.trim (static d (w.lit t)) :=
  (static_desc d).rep (select_represents (Ultra.represents_mk w.raw) (represents_reprSeq t))

lemma law_plays :
    Plays t (fun i => slot (d i)) w.law (ctrl d (w.lit t)) :=
  ((ctrl_desc d).rep (select_represents (Ultra.represents_mk w.raw) (represents_reprSeq t))).congr
    (holds_of_all fun _ => funext (by rintro ⟨r, k, a | a⟩ <;> rfl))

variable {w} {w' : Pick d}

lemma tune_eq (h : w.tone = w'.tone) (c) :
    tune d c (w.lit t) = tune d c (w'.lit t) :=
  (tone_lit_represents w t c (represents_reprSeq t)).eq
    (by rw [h]; exact tone_lit_represents w' t c (represents_reprSeq t))

lemma pigment_eq (h : w.ink = w'.ink) :
    pigment d (w.lit t) = pigment d (w'.lit t) :=
  (w.ink_plays t).unique (by rw [h]; exact w'.ink_plays t)

lemma static_eq (h : w.trim = w'.trim) :
    static d (w.lit t) = static d (w'.lit t) :=
  (w.trim_plays t).unique (by rw [h]; exact w'.trim_plays t)

end Pick

namespace Adjustable

variable {t : Table .late d}

lemma ink (h : Adjustable t) {x : (Sign d).X} (hx : Within x) :
    ∃ i, ∀ w : Pick d, w.ink = i → pigment d (w.lit t) = x := by
  obtain ⟨i, h⟩ := h.set (fun _ p => .emit p.1 p.2) hx
  exact ⟨i, fun w hw => h.unique (by rw [← hw]; exact w.ink_plays t) |>.symm⟩

lemma trim (h : Adjustable t) {x : (U d).X} (hx : Within x) :
    ∃ i, ∀ w : Pick d, w.trim = i → static d (w.lit t) = x := by
  obtain ⟨i, h⟩ := h.set (fun _ => .static) hx
  exact ⟨i, fun w hw => h.unique (by rw [← hw]; exact w.trim_plays t) |>.symm⟩

lemma law (h : Adjustable t) {x : (Bank d).X} (hx : Within x) :
    ∃ i, ∀ w : Pick d, w.law = i → ctrl d (w.lit t) = x := by
  obtain ⟨i, h⟩ := h.set (fun i => slot (d i)) hx
  exact ⟨i, fun w hw => h.unique (by rw [← hw]; exact w.law_plays t) |>.symm⟩

end Adjustable

lemma Adjustable.launch {t : Table .early d} (h : Adjustable t)
    {z : (Z d).X} (hz : Within z) {m : (Meter d).X} (hm : Within m) :
    ∃ s, bias d (select s t) = z ∧ grid d (select s t) = m := by
  obtain ⟨k, hk⟩ := h.set (fun _ => .bias) hz
  obtain ⟨l, hl⟩ := h.set (fun _ p => .matrix p.1 p.2) hm
  let raw (i) : (d i).Entry .early → (d i).Menu
    | .bias r => reprSeq k i r
    | .matrix r u => reprSeq l i (r, u)
  have out := select_represents (Ultra.represents_mk raw) (represents_reprSeq t)
  exact ⟨_, ((bias_desc d).rep out).eq hk, ((grid_desc d).rep out).eq hl⟩

end

/-!
## Horizontal moves with oracles

No promotion to literals here.
-/

open CapsuleExposure Width

variable [Scale] [Params] [Width] [Activation.Screens]

abbrev Ticket := Pick panel

namespace Pick
variable (w : Ticket)

/-- The Lit lever with oracles, using menus of this transcript. -/
def read (f : Film) : Dot (Late panel).X :=
  (w.lit f.tray.l.l.val, w.lit f.tray.l.l.vel)

def set (m : Mode) : Mode :=
  { m with knobs := some w.select }

def showInk (f : Film) : Dot (Sign panel).X :=
  (emit panel).run (w.read f)

/-- Put in new oracles, leaving sensed data as is. -/
def refresh (f : Film) : Film :=
  { f with lit := w.read f }

/-- Put in new oracles and remeasure sound. -/
def listen (f : Film) : Film :=
  { f with lit := w.read f
           y := (sense panel).run ⦗w.read f, f.dr, f.micRead⦘ }

/-- Exchange exogenous control for static power. -/
def bargain (f : Film) : Film :=
  { f with
    lit := w.read f
    head := ⦗⦗f.vis, Dot.rest fullStatic⦘, ⦗f.x, 0⦘, f.port⦘ }

end Pick

section
variable [Gates]

/-- Welcome a joined slot: $z$ still overridden; oracles in zero pigment configuration. -/
class Welcome : Prop where
  entry (f : Film) (s : Setting .early) : f.power = 0 → f.u = 0 → f.v = 0 → f.pigment = 0 →
    f.z.vel = 0 → f.tray.vel = 0 →
    (Gates.read .late .mic).At ⦗f.fog, f.enter, f.flash, f.land.r.l⦘ f.micRead →
    (Gates.read .early .analog).At ⦗f.sky, f.enter2, f.flash2, f.land2.r.l⦘ f.analog →
    (Gates.tray .late).At ⦗f.fog, f.flash⦘ f.tray →
    (Gates.dial .early s).At ⦗f.sky, f.flash2⦘ f.dial2 →
    ∃ w : Ticket, ∃ l y m,
      (choose panel (some w.select)).At ⦗f.tray.l.l, f.dial.l⦘ l ∧
      (emit panel).At l f.pigment ∧ (sense panel).At ⦗l, f.dr, f.micRead⦘ y ∧
      (drive panel).At ⦗l, f.dv, f.power, f.u⦘ f.v ∧
      (meter panel).At ⦗f.dial2.l, f.analog, f.dv⦘ m ∧
      (launch panel (some f.z.val)).At ⦗f.dial2.l, f.analog, f.v⦘ f.z

end

variable [Tests.Instrument] [FrameRegistration.Ops] [AmbientField.StageMaps]
  [CascadeTransport.Express] [CascadeTransport.Fleet]
  [Gates] [WakeConstruction.Palette] [Activation.Engine] [PortObservation.Op]

lemma read_at {m f} {w : Ticket} (hv : Valid m f) (hw : m.knobs = some w.select) :
    w.read f = f.lit := by
  have h := hv.lit.2
  rw [hw] at h
  exact h

/-- During signing, the calls on-site can already be paid when
the Ink ticket is changed. -/
structure Strokes (f : Film) (w : Ticket) : Prop where
  lit : (choose panel (some w.select)).At ⦗f.tray.l.l, f.dial.l⦘ (w.read f)
  pigment : (emit panel).At (w.read f) (w.showInk f)
  y : (sense panel).At ⦗w.read f, f.dr, f.micRead⦘ f.y
  v : (drive panel).At ⦗w.read f, f.dv, f.power, f.u⦘ f.v

/-- Horizontal firmware moves with late oracles. -/
class Moves : Prop where
  adjust {m : Mode} {f : Film} : Valid m f → Adjustable f.tray.l.l.val
  sign {m : Mode} {f : Film} {w w' : Ticket} : Valid m f → m.knobs = some w.select →
    w'.tone = w.tone → w'.trim = w.trim →
    Strokes f w'
  freeze {m : Mode} {f : Film} {w w' : Ticket} : Valid m f → m.knobs = some w.select →
    w'.tone = w.tone → w'.ink = w.ink →
    f.power = 0 → Valid (w'.set m) (w'.refresh f)
  listen {m : Mode} {f : Film} {w w' : Ticket} : Valid m f → m.knobs = some w.select →
    w'.ink = w.ink → w'.trim = w.trim →
    Valid (w'.set m) (w'.listen f)
  trade {m : Mode} {f : Film} {w : Ticket} : Valid m f → m.knobs = some w.select →
    f.head.vel = 0 → f.power.val = 0 → ‖f.u.val‖ < ‖(fullStatic : 𝓡)‖ →
    ∃ w' : Ticket, w'.tone = w.tone ∧ w'.ink = w.ink ∧
      Valid (w'.set m) (w'.bargain f)

lemma offered_zero {m f} (hv : Valid m f) (hz : f.head.vel = 0)
    {A t} (ht : Offered m A t) : (t f).vel = 0 := by
  have hit := ht.hit hv
  rw [← hit.vel, ht.reg.push hit.1]
  exact (congrArg _ hz).trans (map_zero _)

/-!
## Horizontal replay

Paper IV, GC. Promotion of one of the private banks to literals,
along a small enough set of tests at stationary packet wires. At
the late promotion we also program an entire law, and we need
agreement of tape replays through first variation.
-/

open ExchangeMoments

abbrev minusView (f : Film) : Dot PVM.X :=
  ⦗f.fog, f.enter, f.flash, f.exit.l⦘

abbrev mainView (f : Film) : Dot PVP.X :=
  ⦗f.sky, f.enter2, f.flash2⦘

section
variable {m : Mode} [Running]

lemma minus_offer : Offered m PVM minusView :=
  let h := Running.offers m
  h.fog.pair (h.enter.pair (h.flash.pair h.exit.l))

lemma main_offer : Offered m PVP mainView :=
  let h := Running.offers m
  h.air.l.pair (h.enter2.pair h.flash2)

lemma air0_offer : Offered m (CascadeTransport.Air .arrive) Film.air0 :=
  (Running.offers m).pose.r.l.r.pair (Running.tides m).l

end

abbrev rePort (p : Port.X) (b : BPort.X) : Port.X :=
  (p.1, p.2.1, b)

abbrev reHead (x : Head.X) (b : BPort.X) : Head.X :=
  (x.1, x.2.1, rePort x.2.2 b)

/-- Early programming. At packet-tied rest with zero analog signal `v`, you
can reprogram the early bank with no launch override, matching head and supplies
(except packets), hitting a prescribed actuator meter, closing packet ties. -/
class EarlyPlay [Seeds] : Prop where
  replay {m f} (target : (Meter Width.panel).X) :
    Valid m f → m.early = Seeds.early →
    f.head.vel = 0 → f.issue.l.val = f.packet.val → f.v.val = 0 →
    Within f.z.val →
    ‖target‖ ≤ 1 →
    (minusView f).val ∈ Shelf.minus →
    (mainView f).val ∈ Shelf.main →
    ∃ s g b, Valid { m with early := s, override := none } g ∧
      g.head = Dot.rest (reHead f.head.val b) ∧
      g.give = Dot.rest (rePort f.give.val b) ∧
      g.main.val = f.main.val ∧
      g.meter.val = target

open Budget CascadeTransport

abbrev Store := Batch .issue .queue

def Pulse.load (f : Film) (p : Store.X) :=
  (Fleet.a.ride .queue).out (f.air0.val, p)

/-- Measured queue letters from incoming packets. -/
def unzip (f : Film) (p : Store.X) : (Tape panel).X :=
  (Gates.read .late .queue).out (f.fog.val, f.enter.val, f.flash.val, Pulse.load f p)

variable [Width.Poly]

abbrev MemoryLaw := DelayedFeedback.Law space depth
abbrev Memory := Boot.Register space depth Store.X

/-- Programmed for this law. The memory queue reads, writes and through-gains
normalize the actual wires. -/
def Programmed (f : Film) (L : MemoryLaw) : Prop :=
  ∃ A : Memory,
    ‖A.read‖ ≤ fee 940 ∧ ‖A.write‖ ≤ fee 940 ∧
    (∀ y p, command panel f.lit.val y (unzip f p) = L (Boot.Queue.head y (A.read p))) ∧
    (∀ y u p, chad (shift panel (y, u, unzip f p)) f.issue.r.val = A.next (y, u) p)

abbrev testBill := 0.004 * Expo.visc
abbrev ReelId := RowVS.X × RowVS.X
abbrev Roll := ReelId → Film

/-- An indexed family of eligible plays. -/
structure Reel (m : Mode) (S : Set ReelId) (l : Roll) : Prop where
  valid {t} : t ∈ S → Valid m (l t)
  head : NearlyInternalOn (fun t => (l t).head) S
  shelf {t} : t ∈ S → (minusView (l t)).val ∈ Shelf.minus ∧ (minusView (l t)).vel ∈ Shelf.minus

/-- A short list of replay experiments. Each experiment a pair of plays,
with left issuing the right's incoming packet. -/
structure Spool (m : Mode) (S : Set ReelId) (l r : Roll) : Prop where
  few : LowBits testBill S .count
  left : Reel m S l
  right : Reel m S r
  link {t} : t ∈ S → (l t).issue.l = (r t).packet

/-- Late programming, preserving shots. Can reprogram
the late bank to cash in oracle selections as well as program a controller,
with the same inputs and response on prescribed tests after editing private
packets (with a linear update rule on tangents). In each pair we replay
the right film. -/
class LatePlay [Seeds] : Prop where
  replay {m S l r x} {w : Ticket} (L : MemoryLaw) :
    Spool m S l r → S.Nonempty →
    (∀ i ∈ S, (l i).head.val = x ∧ (r i).head.val = x) →
    m.late = Seeds.late → m.knobs = some w.select → DelayedFeedback.Allowed glp L →
    ∃ (s : Setting .late) (b : BPort.X) (upd : Head.X →L[𝓡] BPort.X),
      ∀ i ∈ S,
        ∃ g, Valid { m with late := s, knobs := none } g ∧
          g.head.val = reHead (r i).head.val b ∧
          g.head.vel = reHead (r i).head.vel (upd (l i).head.vel) ∧
          g.give.val = rePort (r i).give.val b ∧
          g.give.vel = rePort (r i).give.vel (upd (r i).head.vel) ∧
          g.y = (r i).y ∧
          g.meter.val = (r i).meter.val ∧
          Programmed g L

end StableCascade.ControllerOperation

end

end OAI.MathematicalPhysics.NavierStokes
