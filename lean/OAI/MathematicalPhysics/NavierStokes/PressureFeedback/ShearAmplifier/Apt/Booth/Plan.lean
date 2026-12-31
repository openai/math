module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Lane
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.View.AlgebraOfCellCharges
public import OAI.Analysis.AsymptoticField.BoundsOnDiscs
public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Rehearsal.Aisle
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Visit
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Wander


open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Apt.Booth

open Analysis.AsymptoticField Set
open FinalInsertion NonlinearStack Cadence Sharp Cell MovingDomain
open BufferedCylinder (Day Hall)
open scoped FastCol Estimates
open scoped Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

/-!
## Reseating
-/

abbrev Pt := 𝓡 × Position

/-- Shear angle. -/
abbrev Y (z : Position) := z.2 17
abbrev X (z : Position) := z.2 18

variable [Room] [Stage] [Gates]

scoped notation "atXY" => filmSeat.place

lemma xy (z x y) : atXY z x y =
    (z.1, Function.update (Function.update z.2 18 x) 17 y) := rfl

lemma xy_ne : filmSeat.X ≠ filmSeat.Y := (by decide : (18 : Fin 19) ≠ 17)

@[simp] lemma atXY_17 (z x y) : (atXY z x y).2 17 = y := filmSeat.y ..

@[simp] lemma atXY_18 (z x y) : (atXY z x y).2 18 = x :=
  filmSeat.x _ xy_ne ..

@[simp] lemma atXY_fst (z x y) : (atXY z x y).1 = z.1 := rfl

lemma atXY_step (z v : Position) (u x y a : 𝓡) :
    atXY (z + u • v) x (y + u * a) = atXY z x y + u • atXY v 0 a := by
  refine Prod.ext rfl (funext fun k => ?_)
  by_cases e : k = 17
  · simp [e]
  by_cases d : k = 18
  · simp [d]
  · simp [xy, e, d]

lemma atXY_add (z x y) :
    atXY z x (y + 1) = atXY z x y + Banner.e 17 := by
  exact (filmSeat.place_y z x y 1).trans (by rw [one_smul]; rfl)

lemma xy_le (v : Position) (c : FinalInsertion.Ang) {a : 𝓡} (ha : a ∈ ({0, Y v} : Set 𝓡)) :
    ‖c * (atXY v 0 a).2‖ ≤ ‖c * v.2‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  by_cases e : i = 17
  · rw [e, Pi.mul_apply, atXY_17]
    rcases ha with rfl | rfl
    · simp
    exact norm_le_pi_norm (c * v.2) _
  by_cases d : i = 18
  · simp [d]
  simpa [xy, e, d] using norm_le_pi_norm (c * v.2) i

lemma same_place [InsertionBounds] [Tuned] {z} (hz : z ∈ floor) (x y) : Same z (atXY z x y) :=
  same_last hz rfl (place_early z x y)

/-!
## The testing plan
-/

/-- Spatial line flavor: step with times for testing disc, and optionally hues
(with their own time intervals) for testing glow. -/
structure Test where
  v : Position
  clear : Set 𝓡
  hue : ∀ a b, Hue a b → Prop

def Test.fromPt (l : Test) (z : Position) : Scan Position where
  point u := z + u • l.v
  clear := l.clear
  dirs := {0, Y l.v}
  hue := l.hue

/-- Which venue and which lines (spatial and temporal) to test. -/
structure Plan where
  I : Set 𝓡
  labels : Set AsymptoticVector3
  tests : Set Test
  arc : 𝓡 → Set 𝓡

variable [Recipe]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

namespace Plan
variable (p₀ : Plan)

abbrev lot := p₀.labels ×ˢ (univ : Set FinalInsertion.Ang)
abbrev house := p₀.I ×ˢ p₀.lot

/-- The field's price on this plan. No angle symmetries or probe test included. -/
structure Bill (f : Pt → E) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  ni : NearlyInternalOn f p₀.house
  bound : ∀ q ∈ p₀.house, ‖f q‖ ≤ C
  fare {z t d} : z ∈ p₀.lot → t ∈ p₀.I → d ∈ p₀.arc t →
    Fare (fun u => f (t + u * d, z)) C
  disc {l z t} : l ∈ p₀.tests → z ∈ p₀.lot → t ∈ l.clear →
    Disc (fun u => f (t, z + u • l.v))
  glow {l z a b H} : l ∈ p₀.tests → z ∈ p₀.lot → l.hue a b H →
    Glow H (fun q => f (q.1, z + q.2 • l.v))

/-- As `World.Loops`, just on this plan's venue. -/
def Loops (f : Pt → E) : Prop :=
  ∀ k, ∀ q ∈ p₀.house, f (q + SymbolAlgebra.ea k) = f q

/-- Seam mask for extending back from the pulse lane. -/
def pad : Position → 𝓡 := floor.indicator Recipe.aura

lemma full_pad [Marker] [Keeper] {z} (hp : pad z ≠ 0) : Full z :=
  have hz : z ∈ floor := by_contra fun e => hp (indicator_of_notMem e _)
  aura_full hz (fun e => hp ((indicator_of_mem hz _).trans e)) hz lease_self

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]

/-- Family test requirements through the full pulse mask. -/
def core : View Position where
  toSpan := stint p₀.I
  dom := dom
  line := {s | ∃ l ∈ p₀.tests, ∃ z ∈ dom,
    (∀ u : 𝓡, ‖u‖ < 1 → Full (z + u • l.v)) ∧ s = l.fromPt z}
  arc := p₀.arc

/-- Plan supports entry to and exit from cell rates. -/
structure OK : Prop where
  valid : p₀.core.Valid
  sub : dom ⊆ p₀.lot
  seam : NearlyInternalOn pad p₀.lot
  move {z l} {u : 𝓡} : z ∈ p₀.lot → l ∈ p₀.tests → ‖u‖ < 1 → z + u • l.v ∈ p₀.lot
  step {l} : l ∈ p₀.tests → l.v ∈ steps
  override {l} : l ∈ p₀.tests → ∀ a ∈ ({0, Y l.v} : Set 𝓡),
    { l with v := atXY l.v 0 a } ∈ p₀.tests
  clear {l} : l ∈ p₀.tests → l.clear ⊆ p₀.I
  times {l a b H} : l ∈ p₀.tests → l.hue a b H → Icc a b ⊆ p₀.I

variable {p₀} {f : Pt → E} {C : ℝ}

/-- Direct entry, not turning the angle. -/
lemma OK.pull (h : p₀.OK) (b : p₀.Bill f C) :
    p₀.core.Rate (fun z t _ => f (t, z)) C where
  nonneg := b.nonneg
  joint := b.ni.comp (NearlyInternalOn.id.snd.fst.prod NearlyInternalOn.id.fst)
    fun _ hp => ⟨hp.2.1, h.sub hp.1⟩
  loops _ _ _ _ _ := rfl
  bound _ hz _ ht _ := b.bound _ ⟨ht, h.sub hz⟩
  fare _ hz _ ht _ hd _ := b.fare (h.sub hz) ht hd
  lines := by
    rintro _ ⟨_, hl, _, hz, _, rfl⟩
    exact ⟨fun _ ht _ _ _ => b.disc hl (h.sub hz) ht,
      fun hh _ _ _ => b.glow hl (h.sub hz) hh⟩

/-- Enter, giving the cell its angular line. -/
lemma OK.read (h : p₀.OK) (b : p₀.Bill f C) (lp : p₀.Loops f) (x : 𝓡) :
    p₀.core.Rate (fun z t y => f (t, atXY z x y)) C :=
  have sub {z} (hz : z ∈ dom) (y) : atXY z x y ∈ p₀.lot := ⟨(h.sub hz).1, trivial⟩
  { nonneg := b.nonneg
    joint := by
      refine b.ni.comp (NearlyInternalOn.id.snd.fst.prod
        (NearlyInternalOn.id.fst.fst.prod (NearlyInternalOn.pi ?_)))
        fun p hp => ⟨hp.2.1, sub hp.1 _⟩
      intro k
      simp only [Function.update_apply]
      split
      · exact NearlyInternalOn.id.snd.snd
      split
      · exact .const _
      exact NearlyInternalOn.id.fst.snd.apply _
    loops z hz t ht y := by
      simpa [atXY_add, Banner.e, SymbolAlgebra.ea] using lp 17 (t, atXY z x y) ⟨ht, sub hz _⟩
    bound _ hz _ ht _ := b.bound _ ⟨ht, sub hz _⟩
    fare _ hz _ ht _ hd _ := b.fare (sub hz _) ht hd
    lines := by
      rintro _ ⟨l, hl, z, hz, _, rfl⟩
      constructor
      · rintro t ht y a ha
        simpa only [Test.fromPt, atXY_step] using b.disc (h.override hl a ha) (sub hz y) ht
      · intro _ _ _ hh y a ha
        simpa only [Test.fromPt, atXY_step] using b.glow (h.override hl a ha) (sub hz y) hh }

variable [Marker] [Keeper] [InsertionBounds] [Tuned]

/-- Lines at risk can be tested on the masked lane for their entire length. -/
lemma OK.whole (h : p₀.OK) {z l} (hl : l ∈ p₀.tests) :
    (l.fromPt z ∈ p₀.core.line ∧ ∀ u : 𝓡, ‖u‖ < 1 → Full (z + u • l.v)) ∨
      ∀ u : 𝓡, ‖u‖ < 1 → pad (z + u • l.v) = 0 := by
  refine or_iff_not_imp_right.mpr fun hoff => ?_
  push Not at hoff
  obtain ⟨u, hu, hp⟩ := hoff
  have hz := (full_pad hp).mem
  have s := h.step hl
  have all (v : 𝓡) (hv : ‖v‖ < 1) : Full (z + v • l.v) := by
    refine aura_full hz (fun e => hp ((indicator_of_mem hz _).trans e)) ?_ (lease s hu hv)
    simpa [sub_smul, add_assoc] using region.add_smul hz s
      (show ‖v - u‖ < 1 from by trop [hu, hv])
  exact ⟨⟨l, hl, z, by change Full z; simpa using all 0 (by simp), all, rfl⟩, all⟩

/-- Exit, for fields zero off-pad and agreeing with rated cell output
on the full mask. On all at-risk lines read back on the diagonal
(this uses that one of the cell test speeds is the actual Y speed);
on all other lines read zero. Similar for the temporal tests. For NI
one has agreement on overlapping sets. -/
lemma OK.issue [ModelVectorSpace E E₀] (h : p₀.OK)
    {g : Position → Cloth E} (rate : p₀.core.Rate g C)
    (off : ∀ q ∈ p₀.house, pad q.2 ≠ 1 → f q = 0)
    (eq : ∀ {z}, Full z → ∀ {t}, t ∈ p₀.I → f (t, z) = g z t (Y z)) :
    p₀.Bill f C where
  nonneg := rate.nonneg
  ni := by
    refine niOn_split_mask (h.seam.comp NearlyInternalOn.id.snd fun _ hq => hq.2) ?_
      ((NearlyInternalOn.const 0).congr fun q hq => off q hq.1 hq.2)
    exact (NearlyInternalOn.comp rate.joint
      (NearlyInternalOn.id.snd.prod
        (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.snd.apply 17)))
      fun _ hq => ⟨full_pad hq.2, hq.1.1, trivial⟩).congr fun _ hq => eq (full_pad hq.2) hq.1.1
  bound := by
    rintro ⟨t, z⟩ hq
    by_cases b : pad z = 0
    · rw [off _ hq (show pad z ≠ 1 by simp [b]), norm_zero]; exact rate.nonneg
    rw [eq (full_pad b) hq.1]
    exact rate.bound _ (full_pad b) _ hq.1 _
  fare := by
    intro z t d hz ht hd
    by_cases b : pad z = 0
    · exact ((LineExtensionBound.zero _).mono rate.nonneg).congr
        fun _ hu => off _ ⟨(h.valid.arc _ ht _ hd).2 _ hu, hz⟩ (show pad z ≠ 1 by simp [b])
    exact (rate.fare _ (full_pad b) _ ht _ hd _).congr
      fun _ hu => eq (full_pad b) ((h.valid.arc _ ht _ hd).2 _ hu)
  disc := by
    intro l z t hl hz ht
    have hic := h.clear hl ht
    rcases h.whole (z := z) hl with ⟨inL, all⟩ | blank
    · exact ((rate.lines _ inL).disc _ ht (Y z) (Y l.v) (Or.inr rfl)).congr
        fun _ hu => (eq (all _ hu) hic).symm
    exact (Disc.const 0).congr fun u hu => (off _ ⟨hic, h.move hz hl hu⟩
      (show pad (z + u • l.v) ≠ 1 by simp [blank u hu])).symm
  glow := by
    intro l z a b H hl hz hh
    have hic := h.times hl hh
    rcases h.whole (z := z) hl with ⟨inL, all⟩ | blank
    · exact ((rate.lines _ inL).glow hh (Y z) (Y l.v) (Or.inr rfl)).congr
        fun _ hq => eq (all _ hq.2) (hic hq.1)
    exact (Glow.const 0).congr fun q hq => off _ ⟨hic hq.1, h.move hz hl hq.2⟩
      (show pad (z + q.2 • l.v) ≠ 1 by simp [blank _ hq.2])

end Plan

/-!
## Pantry plan

Spatial rate can jump once (widths increasing).
Test all narrow movements. For stars, test on clear (wide) times
and keep color through dawn. We won't need an independent mixed
spatial test: the jump clause reduces the extra spatial width to
a single axis (`bdisc`).
-/

-- Group consequences by stage of setup.

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore] [InsertionBounds] [Opened]

abbrev L := (pantry false).ledger
abbrev starsAll := (pantry false).stars
abbrev first := Room.world.start
abbrev endpt := (pantry false).stop
abbrev epoch := (Opened.pantry_ok false).epoch

def narrow (v : Position) : Test := ⟨v, stage, fun _ _ _ => False⟩

/-- Times with widest movement. -/
def bright : Set 𝓡 := { t ∈ stage | (Ledger.pet L) t = (Ledger.pet L) endpt }

inductive sees (s : Sky Position) {d : 𝓡} (h : ‖d‖ < s.color.width) :
    ∀ a b, Hue a b → Prop
| lit : sees s h _ _ (s.color.hue h)

def broad (s : Sky Position) {d : 𝓡} (h : ‖d‖ < s.color.width) : Test :=
  ⟨d • s.axis, bright, sees s h⟩

inductive ProbeTest : Test → Prop
| near {v} : v ∈ (Ledger.pet L) first → ProbeTest (narrow v)
| far {s d} : s ∈ starsAll → ∀ h : ‖d‖ < s.color.width, ProbeTest (broad s h)

/-- Full stage, testing the narrow steps and the star steps. -/
def plan : Plan where
  I := stage
  labels := Room.world.W
  tests := {l | ProbeTest l}
  arc := L.clock.width

variable {t : 𝓡} {s : Sky Position} {z v : Position} {l : Test}

omit [Stage] [Gates] [Recipe] [Opened] in
lemma clear (hl : ProbeTest l) : l.clear ⊆ stage := by
  cases hl
  · exact Subset.rfl
  · exact fun _ ht => ht.1

omit [Recipe] [Day] [Hall] [Act] [Encore] [Opened] in
lemma star_dom (hs : s ∈ starsAll) : s.dom = floor := by obtain ⟨_, _, rfl⟩ := hs; rfl

omit [Stage] [Gates] [Recipe] [Day] [Hall] [Act] [Encore] [Opened] in
lemma axis (hs : s ∈ starsAll) : s.axis.2 = 0 := by obtain ⟨_, _, rfl⟩ := hs; rfl

omit [Recipe] [Opened] in
lemma override (hl : ProbeTest l) {a} (ha : a ∈ ({0, Y l.v} : Set 𝓡)) :
    ProbeTest {l with v := atXY l.v 0 a} := by
  cases hl with
  | near hv =>
    exact .near (lt_of_le_of_lt (max_le_max le_rfl (xy_le _ _ ha)) hv)
  | @far s d hs h =>
    have n : (broad s h).v.2 = 0 := by simp [broad, axis hs]
    have : a = 0 := by simpa [Y, n] using ha
    rw [show atXY (broad s h).v 0 a = (broad s h).v from Prod.ext rfl (by simp [xy, n, this])]
    exact .far hs h

variable [Material.Farm]
  [LaunchLabels.Address] [Marker] [Location] [Capsular] [Tuned]

omit [Stage] [Gates] [Opened] [Location] [Tuned] in
lemma clock_dom : L.clock.dom = stage := Capsular.dom 0

omit [Stage] [Gates] [Recipe] [InsertionBounds] [Opened] [Marker] [Capsular] [Tuned] in
lemma first_eq : first = onset := Location.start

omit [Recipe] [Opened] [Marker] [Capsular] [Tuned] in
lemma house_eq : plan.house = L.dom :=
  show stage ×ˢ floor = Room.world.U ×ˢ floor by rw [hours]

omit [Stage] [Gates] [Recipe] [InsertionBounds] [Opened] [Marker] [Capsular] [Tuned] in
lemma world_in {t} (ht : t ∈ stage) : t ∈ Room.world.U := hours.symm ▸ ht

omit [Stage] [Gates] [Opened] [Location] [Tuned] in
lemma stage_in {t} (ht : t ∈ stage) : t ∈ L.clock.dom := clock_dom.symm ▸ ht

omit [Stage] [Gates] [Location] [Tuned] in
lemma pet (hl : ProbeTest l) (ht : t ∈ l.clear) : l.v ∈ (Ledger.pet L) t := by
  cases hl with
  | near hv => exact epoch.narrowest (stage_in ht) hv
  | far hs h => rw [ht.2]; exact epoch.width hs _ h

omit [Stage] [Gates] [Location] [Tuned] in
lemma widest (hl : ProbeTest l) : l.v ∈ (Ledger.pet L) endpt :=
  pet hl (by
    have ht := clock_dom ▸ epoch.stop
    cases hl
    · exact ht
    · exact ⟨ht, rfl⟩)

lemma pet_step (hv : v ∈ (Ledger.pet L) endpt) : v ∈ steps :=
  (Tuned.heading false).cap _ (world_in (clock_dom ▸ epoch.stop)) _ (le_of_lt hv)

lemma end_step (hl : ProbeTest l) : l.v ∈ steps := pet_step (widest hl)

omit [Stage] [Gates] [Location] [Tuned] in
lemma period (hs : s ∈ starsAll) : s.color.period ⊆ stage :=
  by rw [← clock_dom]; exact epoch.period hs

omit [Stage] [Gates] [Location] [Tuned] in
lemma through_arc (ht : t ∈ stage) {d} (hd : d ∈ plan.arc t) :
    ‖d‖ ≤ ‖sp (-1.084)‖ ∧ ∀ u ∈ MovingDomain.slit, t + u * d ∈ plan.I :=
  ⟨(Capsular.width 0 t ht d hd).trans (by trop []),
    fun _ hu => show _ ∈ stage from clock_dom ▸ epoch.ok.clock.mem (stage_in ht)
      (epoch.ok.clock.same_slit (stage_in ht) hd hu)⟩

omit [Recipe] [Opened] [Marker] [Capsular] [Tuned] in
lemma member (hz : z ∈ floor) (ht : t ∈ stage) : (t, z) ∈ L.dom := ⟨world_in ht, hz⟩

/-!
## Pantry and stock

Pure venue rates versus gauge, up to tameness (probe status).
The plan rates combine the daily tests as prices are flat.
-/

section
variable [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
variable {f : Pt → E} {C D : ℝ}

omit [Tuned] in
lemma bill (b : MovingDomain.LineExtensionBound L f C) (lit : ∀ s ∈ starsAll, MovingDomain.Lit s f) :
    plan.Bill f C where
  nonneg := b.nonneg
  ni := b.ni.mono house_eq.subset
  bound _ h := b.bound (house_eq.subset h)
  fare hz ht hd := b.time_fare epoch.ok (member hz ht) hd
  disc hl hz ht := (b.space_fare epoch.ok (member hz (clear hl ht)) (pet hl ht)).bdisc.disc
  glow := by
    intro l z _ _ _ hl hz hh
    cases hl with
    | near => contradiction
    | far hs h =>
      cases hh
      simpa [Sky.line, broad, mul_smul] using lit _ hs ((star_dom hs).symm ▸ hz) h

namespace Plan.Bill
variable (b : plan.Bill f C)
include b

omit [Material.Farm] [LaunchLabels.Address] [Marker] [Location] [Capsular]
  [Tuned] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E] [Recipe] [Opened] in
lemma lit (s) (hs : s ∈ starsAll) : MovingDomain.Lit s f := by
  intro z hz d h
  simpa [Sky.line, broad, mul_smul] using
    b.glow (show ProbeTest _ from .far hs h) ((star_dom hs).subset hz) sees.lit

omit [FiniteDimensional 𝓡 E] in
/-- All paid steps see disc. At wide times we may have to combine
a narrow step with a star step: two separate disc tests give diagonal disc. -/
lemma bdisc (ht : t ∈ stage) (hz : z ∈ floor) (hv : v ∈ (Ledger.pet L) t) :
    BDisc (fun u : 𝓡 => f (t, z + u • v)) C := by
  have test {l} (hl : ProbeTest l) (ht : t ∈ l.clear) {z} (hz : z ∈ floor) :
      BDisc (fun u : 𝓡 => f (t, z + u • l.v)) C :=
    (b.disc hl hz ht).bdisc fun _ hu =>
      b.bound _ ⟨clear hl ht, region.add_smul hz (end_step hl) hu⟩
  rcases epoch.dichotomy (stage_in ht) with e | e
  · exact test (.near (e ▸ hv)) ht hz
  rw [e] at hv
  rcases epoch.jump with e' | ⟨s, hs, jump⟩
  · exact test (.near (e'.symm ▸ hv)) ht hz
  obtain ⟨d, h, rest⟩ := jump v hv
  have := ModelVectorSpace.complete (Y := E)
  have := ModelVectorSpace.ultraDist (Y := E)
  let w := d • s.axis
  conv => arg 1; ext; rw [← sub_add_cancel v w, smul_add, ← add_assoc]
  refine BDisc.diag (g := fun x y => f (t, z + x • (v - w) + y • w))
    (fun y hy => ?_) (fun x hx => ?_)
  · simp_rw [add_right_comm _ (_ • (v - w)) (y • w)]
    exact test (.near rest) ht (region.add_smul hz (end_step (.far hs h)) hy)
  · exact test (.far hs h) ⟨ht, e⟩ (region.add_smul hz (end_step (.near rest)) hx)

/-- Reassembles the price. Conversely `bill`. -/
lemma loan : MovingDomain.LineExtensionBound L f C := by
  apply LineExtensionBound.of_both epoch.ok b.nonneg (b.ni.mono house_eq.symm.subset)
  · intro q h d hd
    have h' := house_eq.symm.subset h
    exact b.fare h'.2 h'.1 hd
  intro q h v hv
  obtain ⟨c, hc, v'⟩ := MovingDomain.cap_dilates (epoch.ok.linear (epoch.ok.time h)) v hv
  have h' := house_eq.symm.subset h
  have ne : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hc)
  simpa [smul_smul, mul_right_comm c⁻¹ _ c, ne] using
    BDisc.fare (b.bdisc h'.1 h'.2 v') (show ‖c⁻¹‖ < 1 by trop [hc])

lemma mono (le : C ≤ D) : plan.Bill f D :=
  bill (b.loan.mono le) b.lit

end Plan.Bill

lemma Plan.Bill.pi {ι : Type} [Fintype ι] [Nonempty ι] {f : Pt → ι → E}
    (b : ∀ i, plan.Bill (fun q => f q i) C) : plan.Bill f C :=
  bill (LineExtensionBound.pi (b (Classical.ofNonempty : ι)).nonneg fun i => (b i).loan)
    fun s hs => Lit.pi fun i => (b i).lit s hs

lemma bill_static {g : Position → E} (ni : NearlyInternalOn g floor)
    (disc : ∀ z ∈ floor, ∀ v ∈ steps, Disc (fun u : 𝓡 => g (z + u • v)))
    (bd : ∀ z ∈ floor, ‖g z‖ ≤ C) :
    plan.Bill (fun q => g q.2) C where
  nonneg := let ⟨x, hx⟩ := Opened.ok.ne; (norm_nonneg _).trans (bd (x, 0) ⟨hx, trivial⟩)
  ni := ni.comp NearlyInternalOn.id.snd fun _ h => h.2
  bound _ h := bd _ h.2
  fare hz _ _ := (LineExtensionBound.const _ _).mono (bd _ hz)
  disc hl hz _ := disc _ hz _ (end_step hl)
  glow hl hz _ := Glow.static ((disc _ hz _ (end_step hl)).bdisc
    fun _ hu => bd _ (region.add_smul hz (end_step hl) hu))

lemma bill_banner {g} (h : Nice g) (bd : ∀ z ∈ floor, ‖g z‖ ≤ C) :
    plan.Bill (fun q => g q.2) C :=
  bill_static h.reg.ni (fun _ hz _ hv => nice_disc h hz hv) bd

variable [PantryAPI]
open Real (exp)

/-- Evaluate K symbol at natural coordinates. -/
abbrev fld (x : Room.world.Sym) := fun q => x (Room.world.here q)

abbrev kit := (Opened.pantry_ok false).kit

lemma Plan.Bill.nice (b : plan.Bill f C) (lp : Room.world.Loops f) : Room.world.Nice f :=
  letI := ModelVectorSpace.ultraDist (Y := E)
  kit.nice b.loan.filed lp

open Rehearsal (rates)

variable {i j : ℤ} {x : Room.world.Sym} {r : ℝ}

omit [Tuned] in
lemma stock_bill (h : ((stock false).test i j).B x r) : plan.Bill (fld x) (exp r) :=
  let b := kit.test.mp h
  bill (LineExtensionBound.of_days epoch.ok (Real.exp_pos _).le b.filed.ni fun t ht => by
    simpa only [rates] using b.day t (world_in (clock_dom ▸ ht))) b.lit

lemma paid (b : plan.Bill (fld x) (exp r)) (tame : (pantry false).tame x) :
    ((stock false).test i j).B x r :=
  kit.test.mpr ⟨⟨tame, b.lit, b.loan.filed⟩, fun _ _ => by rw [rates]; exact b.loan.day _⟩

omit [PantryAPI] [Recipe] [Marker] [Capsular] [Tuned] in
lemma all_loops (x) : plan.Loops (fld x) :=
  fun k q h => Opened.ok.loops x k q (house_eq.subset h)

variable [StationLaw]

omit [PantryAPI] in
lemma Plan.Bill.cabin_filed (b : plan.Bill f C) {j : Port} {g : Position → 𝓡 → E}
    (e : EqOn (fun q => g q.2 q.1) f (window j).dom) :
    FiledLit j g := by
  have incl : cabin j ⊆ floor := fun _ hz => ⟨Sharp.space j hz.1, trivial⟩
  have sub : (window j).sheet.Sub L.sheet :=
    ⟨fun _ h => member (incl h.2) h.1, fun _ => Subset.rfl⟩
  refine ⟨(b.loan.restrict sub).filed.congr e, fun s hs => ?_⟩
  refine Lit.congr ?_ ((Capsular.epoch j).stable hs)
    (e.mono ((Capsular.epoch j).fit hs).sub)
  obtain ⟨s, hs, rfl⟩ := hs
  exact (b.lit s hs).over (incl.trans (star_dom hs).symm.subset)

variable [EdgeProfile] [Shelf] [Commissioned]

abbrev frame (n) (q : Pt) :=
  Room.world.pathM q.2 (Shelf.lead (node n)).1 q.1

omit [StationLaw] in
lemma frame_bill (n) : plan.Bill (frame n) (ShearAmplifier.cap 812.1) :=
  .pi fun i => .pi fun j => stock_bill ((Commissioned.cost n).1 i j)

omit [StationLaw] [EdgeProfile] [Commissioned] [PantryAPI] [Recipe] [Marker] [Capsular] [Tuned] in
lemma frame_loops (n) : plan.Loops (frame n) :=
  fun k q h => Matrix.ext fun _ _ => all_loops _ k q h

/-- Capsule state seen in the pre-frame: hence the needed palette regularity. -/
lemma packed : ∀ j, FiledLit j (fun z t => Packed (stateOf j z t)) :=
  fun j => Capsular.regular j ((frame_bill 14).cabin_filed
    (fun q h => congrArg Prod.fst
      (Align.change 14 (Commissioned.trace _) 0 j q.2 h.2.1 q.1 h.1).symm))

end

/-!
## Tests realized by capsule stars
-/

variable [GridOK]
variable {u : 𝓡}

omit [GridOK] [Stage] [Gates] [Location] [Tuned] in
lemma clear_bright (ht : t ∈ bright) (hu : u ∈ stage) (le : t ≤ u) : u ∈ bright :=
  ⟨hu, (epoch.widest (stage_in hu)).antisymm
    (ht.2.symm.subset.trans (epoch.mono (stage_in ht.1) (stage_in hu) le))⟩

omit [Stage] [Gates] [Opened] [Location] [Tuned] [GridOK] in
lemma dawn_period (hs : s ∈ starsAll) : s.color.period = dawn :=
  Capsular.period 0 (s.over (cabin 0)) ⟨_, hs, rfl⟩

omit [Stage] [Gates] [Location] [Tuned] in
lemma gate_early (hs : s ∈ starsAll) : s.color.period ⊆ showtime.early := by
  intro t ht
  refine ⟨period hs ht, ?_⟩
  rw [dawn_period hs] at ht
  have g : t2.gate (nodeV + 1) ≤ neck := by
    rw [← GridOK.finish₂]
    rcases (Nat.succ_le_of_lt GridOK.v.lt).eq_or_lt with e | h
    · exact (congrArg _ e).le
    exact (GridOK.timed₂.laws.gate_lt h le_rfl).le
  exact ((ht.2.trans g).trans (show neck ≤ t1.launch from sub_le_self _ (by norm_num))).trans
    (GridOK.timed₁.laws.launch_lt GridOK.b.lt.le).le

omit [GridOK] [Stage] [Gates] [Location] [Tuned] in
lemma gate_bright (hs : s ∈ starsAll) : s.color.gate ∈ bright :=
  ⟨clock_dom ▸ epoch.gate_mem hs, epoch.wide hs⟩

omit [Stage] [Gates] [Location] [Tuned] in
lemma gate_late (hs : s ∈ starsAll) : showtime.late ⊆ bright :=
  fun _ ht => clear_bright (gate_bright hs) ht.1
    ((gate_early hs ⟨s.color.ordered, le_rfl⟩).2.trans ht.2)

omit [GridOK] [Stage] [Gates] [Location] [Tuned] in
lemma probe_move (hl : ProbeTest l) (ht : t ∈ l.clear) (hu : ‖u‖ < 1) :
    u • l.v ∈ (Ledger.pet L) t :=
  MovingDomain.cap_move (epoch.ok.linear (stage_in (clear hl ht)))
    (pet hl ht) (MovingDomain.slit_of_norm_lt hu)

omit [Stage] [Gates] [Opened] [Location] [Tuned] [GridOK] in
lemma sunk_times (hl : ProbeTest l) {a b H} (h : l.hue a b H) : Icc a b = dawn := by
  cases hl with
  | near => contradiction
  | far hs => cases h; exact dawn_period hs

variable [WindingPlacement.Interlude] [Screen]
  [HarmonicTransfer.FarApart] [Lights] [Loom.MarkerTiming] [Keeper]

omit [Keeper] [GridOK] [Stage] [Gates] [Location] [Tuned] in
lemma ord_bright : bright.OrdConnected :=
  ⟨fun _ ht _ hu _ h => clear_bright ht (entire.ord.out ht.1 hu.1 h) h.1⟩

omit [Keeper] in
lemma valid_scan (hl : ProbeTest l) (all : ∀ u : 𝓡, ‖u‖ < 1 → Full (z + u • l.v)) :
    plan.core.ValidScan (l.fromPt z) where
  stays := all
  dirs := by
    rintro _ (rfl | rfl)
    · rw [norm_zero]; trop []
    exact step_y (end_step hl)
  zero := Or.inl rfl
  ord := by cases hl; exact entire.ord; exact ord_bright
  sub := clear hl
  late := by
    cases hl with
    | near => exact fun _ ht => ht.1
    | far hs => exact gate_late hs
  reach := by cases hl; exact .inl rfl; exact .inr ⟨_, _, _, sees.lit⟩
  prefix_ok := by
    intro _ _ _ hh
    cases hl with
    | near => contradiction
    | far hs => cases hh; exact ⟨(epoch.launch hs).trans first_eq, gate_bright hs, gate_early hs⟩

lemma ok : plan.OK where
  valid := {
    lines := by rintro _ ⟨_, hl, _, _, a, rfl⟩; exact valid_scan hl a
    arc _ ht _ hd := through_arc ht hd
  }
  sub _ hz := hz.mem
  seam := Keeper.auras.nice.reg.ni.congr (fun _ hz => indicator_of_mem hz _)
  move hz hl hu := region.add_smul hz (end_step hl) hu
  step hl := end_step hl
  override hl _ := override hl
  clear hl := clear hl
  times := by
    intro l _ _ _ hl hh
    cases hl with
    | near => contradiction
    | far hs h => cases hh; exact period hs

variable [StationLaw] [Zoned]

omit [InsertionBounds] [Opened] [Capsular] [Tuned] [GridOK] [WindingPlacement.Interlude]
  [Screen] [FarApart] [Lights] [Loom.MarkerTiming] [StationLaw] in
lemma Full.cabin_mem (hf : Full z) : z ∈ cabin (booth z.1) := ⟨hf.lit.booth_mem, trivial⟩

omit [GridOK] [WindingPlacement.Interlude] [Screen] [FarApart]
  [Lights] [Loom.MarkerTiming] [StationLaw] [Tuned] in
lemma Full.step (hf : Full z) (hl : ProbeTest l) (hu : ‖u‖ < 1) :
    z + u • l.v ∈ cabin (booth z.1) :=
  ((Capsular.epoch _).ok.add_mem (p := (endpt, z))
    ⟨clock_dom ▸ epoch.stop, hf.cabin_mem⟩
    (MovingDomain.cap_move (epoch.ok.linear epoch.stop)
      (widest hl) (MovingDomain.slit_of_norm_lt hu))).2

omit [Opened] [Tuned] [GridOK] [WindingPlacement.Interlude]
  [Screen] [FarApart] [Lights] [Loom.MarkerTiming] [StationLaw] in
lemma Full.sparkle (hf : Full z) : Sparkle (booth z.1) z :=
  Capsular.lit _ z hf.cabin_mem hf.lit.lamp

/-!
## Mounted cell family

Pre-final geometry on each station matches bookshelf and hence
gets all its palette regularity; post-final geometry for the family
criterion is needed only on the pulse lane.
-/

lemma direction : plan.core.Rate (fun z _ _ => (scene z).e) (ShearAmplifier.cap 812.1) := by
  refine .static ok.valid (by trop []) ?_ (fun _ _ _ => rfl)
    (fun _ _ _ => le_trans (le_of_eq (StationLaw.norm _)) (by trop [])) ?_
  · exact niOn_of_pull_cover NearlyInternalOn.id.fst.fst
      (fun (j : Port) => StationLaw.openU (island j))
      (fun _ h => ⟨_, (Full.lit h.1).booth_mem⟩)
      (fun j => (NearlyInternalOn.const (e j)).congr fun _ h => congrArg e (booth_eq h.2))
  rintro _ ⟨l, hl, z, hz, _, rfl⟩ _ _ _
  exact (Disc.const _).congr fun _ hu => congrArg e (booth_eq (Full.step hz hl hu).1).symm

variable [Cheque] [Haul.Shipper]

lemma spin : plan.core.Rate (fun z _ _ => (scene z).spin) (ShearAmplifier.cap 812.1) := by
  refine .static ok.valid (by trop [])
    ((rolling 14).1.comp NearlyInternalOn.id.fst fun _ h => (Full.mem h.1)) (fun _ _ _ => rfl)
    (fun _ hf _ => (Full.lit hf).ready.strength.trans (by trop [])) ?_
  rintro _ ⟨l, hl, z, hz, _, rfl⟩ _ _ _
  exact (rolling 14).2 z (Full.mem hz) _ (end_step hl)

variable [MarkerLaw] [PantryAPI] [EdgeProfile] [Shelf] [Commissioned]

omit [GridOK] [WindingPlacement.Interlude] [Screen] [FarApart]
  [Lights] [Loom.MarkerTiming] [Cheque] [Haul.Shipper] in
lemma family : Familial dom showtime focus key where
  focus := ni_focus.mono fun _ hz => hz.mem
  path := niOn_of_pull_cover NearlyInternalOn.id.fst.fst
    (fun (j : Port) => StationLaw.openU (island j))
    (fun _ hp => ⟨_, (Full.lit hp.1).booth_mem⟩)
    (fun j => ((packed j).1.ni.fst.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst)
      fun _ hp => ⟨hp.1.2, hp.2, trivial⟩).congr fun _ hp => congrFun (key_at hp.2) _)

namespace Full

variable (hf : Full z)
include hf

local notation "j" => booth (Prod.fst z)

omit [Cheque] [Haul.Shipper] [MarkerLaw] [GridOK] [WindingPlacement.Interlude]
  [Screen] [FarApart] [Lights] [Loom.MarkerTiming] in
lemma capture (hl : ProbeTest l) :
    (l.fromPt z).Sees (fun y t _ => Packed (key y t)) where
  disc := by
    obtain ⟨_, loan⟩ := (packed j).1
    exact fun t ht _ _ _ =>
      (loan.space_fare (Capsular.epoch j).ok (p := (t, z)) ⟨clear hl ht, hf.cabin_mem⟩
        (pet hl ht)).bdisc.disc.congr
        fun _ hu => congrArg (Packed <| · t) (key_at (hf.step hl hu).1).symm
  glow := by
    intro _ _ _ hh _ _ _
    cases hl with
    | near => contradiction
    | @far s d hs hd =>
      cases hh
      refine ((packed j).2 (s.over (cabin j)) ⟨_, hs, rfl⟩ hf.cabin_mem hd).congr fun q hq => ?_
      simpa [Sky.line, Sky.over, Test.fromPt, broad, mul_smul] using
        congrArg (Packed <| · q.1) (key_at (hf.step (.far hs hd) hq.2).1)

open scoped Sharp.Rules Cell.Costs in
omit [Cheque] [Haul.Shipper] [WindingPlacement.Interlude] [Screen] [Lights] [Loom.MarkerTiming] in
/-- Lit capsules with regularity on each station give glides:
in particular the close geometry on clear movements, and the
sunk estimate through the early palette. -/
lemma glide (hl : ProbeTest l) :
    plan.core.Glides (l.fromPt z) focus key :=
  have v := end_step hl
  { focus := (soft hf.mem hf.lit.lamp hf.mem v (fun _ => lease_step v)).disc.fst
    time u hu := by
      simp only [Test.fromPt, zero_smul, add_zero]
      exact flat_time hf.mem hf.lit.lamp (lease_step v hu)
    temper u hu := by
      simp only [Test.fromPt, zero_smul, add_zero]
      exact (drift hf.mem (lease_step v hu)).toTempered
    sees := hf.capture hl
    close t ht u hu := by
      simp only [Test.fromPt, zero_smul, add_zero, key_at (hf.step hl hu).1]
      have step := probe_move hl ht hu
      have hic := clear hl ht
      have h := hf.sparkle.pet _ hic _ step
      exact ⟨h.1, h.2.1.trans (by trop []),
        fun late => (h.2.2 late).mono (by trop [])⟩
    sunk hh t ht u hu := by
      have hs := hf.step hl hu
      simp only [Test.fromPt, key_at hs.1]
      trop [Capsular.sunk _ _ hs t (sunk_times hl hh ▸ ht)] }

end Full

variable [Master.Law] [VorticityPreparation.LaunchDepth.Cabinet]
  [Issued] [LongitudeLaw] [Shaped] [Profiled]

open scoped Sharp.Rules Cell.Costs in
/-- Scene geometry passes the family criterion. For the post-frame,
override X to zero (it doesn't matter) and read along Y. -/
lemma mounted : plan.core.Mounted focus key scene where
  valid := ok.valid
  family := family
  run _ hf := Full.run entire hf
  clock _ hf _ ht := ((Full.sparkle hf).clock _ ht).trans (by trop [])
  glides := by
    rintro _ ⟨_, hl, _, hf, _, rfl⟩
    exact Full.glide hf hl
  arcing _ hf _ ht _ hd := (Full.sparkle hf).arc _ ht _ hd
  rig _ hf := Full.rig hf
  direction := direction
  spin := spin
  frame := (ok.read (frame_bill 15) (frame_loops 15) 0).congr ok.valid
    fun z hf _ ht => funext fun y => by
      simpa only [atXY_17] using!
        ((same_place (Full.mem hf) 0 y).clasp (Full.lit hf) ht).frame.symm

variable [FamilyTheory]

lemma charges : plan.core.Charges focus key := FamilyTheory.charges mounted.toGuided
lemma pays : plan.core.Pays scene := FamilyTheory.pays mounted

end PressureFeedback.ShearAmplifier.Apt.Booth

end

end OAI.MathematicalPhysics.NavierStokes
