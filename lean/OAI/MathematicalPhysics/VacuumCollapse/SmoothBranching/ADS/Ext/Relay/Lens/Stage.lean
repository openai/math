module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Shot.Shift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Compass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Fiddle.BStaveFiddle

/-!
# Making the lens

All parts assembled into the K mechanism and its real
renderer. This includes the strictly increasing warp (by
calibrating a Fiddle with prescribed rates). We prove the
joint regularity and liftability for quality inputs. This file also
verifies the wing laws and locality, essentially by following
working-zone formulas back to quantities on the filled corridor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith RealArith
open DSL Stave Wing ZoomCalc Ultra Set
open scoped Matrix

variable [Zoom]

namespace Shot

def fiddle (g : Shot K) : Fiddle K where
  anchor l := shutter (g.ink (l, 0)) * tilt g (l, 0)
  dr a := shutter (g.ink a) * rate g a + (1 - shutter (g.ink a))
  dy a := shutter (g.ink a) * charge g a + (1 - shutter (g.ink a))
  plus := g.plus
  minus := g.minus

def fan (g : Shot K) (z : K) (a : Coord K) :=
  shutter (g.ink a) • plane g (ray g z) a

def beam (g : Shot K) (z : K) (a : Coord K) :=
  shutter (g.ink a) • dyad g (ray g z) a

namespace Recipe

def fiddle (g : Shot ℝ) : Fiddle ℝ where
  anchor l := shutter (g.ink (l, 0)) * tilt g (l, 0)
  dr a := shutter (g.ink a) * rate g a + (1 - shutter (g.ink a))
  dy a := shutter (g.ink a) * charge g a + (1 - shutter (g.ink a))
  plus := g.plus
  minus := g.minus

def fan (g : Shot ℝ) (z : ℝ) (a : Coord ℝ) :=
  shutter (g.ink a) • plane g (ray g z) a

def beam (g : Shot ℝ) (z : ℝ) (a : Coord ℝ) :=
  shutter (g.ink a) • dyad g (ray g z) a

end Recipe
end Shot

def stage : Mechanism K where
  fold := FoldBack.fold
  warp g := g.fiddle.warp
  leg g := g.fiddle.leg
  skew := Shot.skew
  unskew := Shot.unskew
  drift := Shot.drift
  undrift := Shot.undrift
  w := Shot.fan
  pol := Shot.beam

open Shot.Recipe in
def render (t : Fiddle.Renderer) : Mechanism ℝ where
  fold := FoldBack.render
  warp g := t.warp (fiddle g)
  leg g := t.leg (fiddle g)
  skew := skew
  unskew := unskew
  drift := drift
  undrift := undrift
  w := fan
  pol := beam

attribute [local irreducible] High Low Hol

namespace Shot

variable {ρ : Type}
local notation "V" => (ρ → K)
local notation "B" => (V × Coord K)

variable {h : ℝ} {r : Gear} {f : (ρ → K) → Shot K} {g : Shot K}
  {μ ν : K} {a : Coord K}

abbrev wing (g : Shot K) : Wing K :=
  stage.wing g

theorem wing_w (g : Shot K) (z a) (ho : shutter (g.ink a) = 1) :
    g.wing.w z a = g.plane (g.ray z) a :=
  show g.fan z a = _ by rw [fan, ho, one_smul]

theorem wing_pol (g : Shot K) (z a) (ho : shutter (g.ink a) = 1) :
    g.wing.pol z a = g.dyad (g.ray z) a :=
  show g.beam z a = _ by rw [beam, ho, one_smul]

theorem Quality.thin_fee (q : Quality h r f) : h ≤ r.b :=
  by rarith [q.room, q.nonneg]

theorem Solo.chart_legal (q : Solo h r g) : g.chart.Legal :=
  q.chart.legal 0

variable {b : Coord K}

theorem Deck.filled (d : Deck r g a b) {t} (i : g.Filled (a.1,t)) :
    g.Filled (b.1,t) :=
  by rwa [Filled, ←d.ink]

theorem Deck.mirrors (d : Deck r g a b) {t} (i : g.Filled (a.1,t)) :
    Mirrors 1 0 g g (a.1,t) (b.1,t) := by
  filter_upwards [d.hit i] with z hz
  simp [hz]

theorem Deck.bridge (d : Deck r g a b) (q : Solo h r g) {t} (i : g.Filled (a.1,t)) :
    Bridge h r h r 1 0 g g (a.1,t) (b.1,t) :=
  ⟨q.spot i, q.spot (d.filled i), d.q, d.p, d.mirrors i, d.tile, d.u⟩

variable [ArcTheory]

theorem line_transfer {k : ℝ} {r' : Gear} {M : M4} {x : K4} {g' : Shot K}
    (hi : g.ink a = g'.ink b) (hc : g.Filled a → Bridge h r k r' M x g g' a b) :
    shutter (g.ink a) * g.tilt a = shutter (g'.ink b) * g'.tilt b ∧
    g.fiddle.dr a = g'.fiddle.dr b ∧ g.fiddle.dy a = g'.fiddle.dy b := by
  simp only [fiddle, ←hi]
  by_cases i : g.Filled a
  · rw [(hc i).tilt, (hc i).rate, (hc i).charge]; exact ⟨rfl, rfl, rfl⟩
  · rw [dark i]
    simp

theorem Solo.fiddle_deck (q : Solo h r g) : g.fiddle.Deck g.chart := by
  have w {a b} (m : g.chart.Same a b) (t) :=
    line_transfer ((q.meet.deck m).ink t) ((q.meet.deck m).bridge q)
  exact
    { snd := q.chart_legal.deck_snd
      anchor := fun m => (w m 0).1
      dr := fun m t => (w m t).2.1
      dy := fun m t => (w m t).2.2
      plus := fun m => (q.meet.deck m).plus
      minus := fun m => (q.meet.deck m).minus }

/-! ## Producing the Fiddle -/

theorem Spot.speeds (s : Spot h r g a) :
    Fiddle.Speeds (4000*h) r.cost (g.rate a) (g.charge a) :=
  let w : h ≤ 4000*h := by rarith [s.nonneg]
  ⟨s.center.rate_pos, s.center.charge_pos, s.rate.price,
   s.charge.price.mono (by rarith [s.nonneg]), s.center.rate_low.mono w,
   s.center.charge_low.mono w, s.center.gain, s.center.gain_low⟩

theorem Solo.fiddle_legal [Fiddle.Theory] (q : Solo h r g) :
    g.fiddle.Legal (4000*h) r.cost where
  anchor l := by
    simp only [fiddle]
    by_cases i : g.Filled (l,0)
    · exact ((shutter_price _).mul (q.spot i).tilt.price).mono (by rarith [q.nonneg])
    · rw [dark i, zero_mul]; exact .zero
  speeds a :=
    Fiddle.Theory.fade (by rarith [q.nonneg]) q.valid.cost_nonneg
      (shutter_mem _) (fun nz => (q.spot (by_contra (fun ni => nz (dark ni)))).speeds)
  tails {a} ht := by
    have ni : ¬ g.Filled a := fun i => ht ((q.spot i).extent.mono (by rarith [q.nonneg]))
    simp [fiddle, dark ni]
  plus := q.meet.aperture.plus
  minus := q.meet.aperture.minus
  antitone_plus := q.meet.aperture.antitone
  monotone_minus := q.meet.aperture.monotone

namespace View

variable {F : Hy (Shot ℝ)} {A : Hy (Coord ℝ)}

omit [ArcTheory] in
theorem remainder (v : View h r g F) (ha : Reads a A) :
    Reads (1 - shutter (g.ink a)) (1 - Recipe.shutter (F.ink A)) :=
  Reads.one.sub (read_shutter (v.showData.ink.reads trivial ha))

omit [ArcTheory] in
theorem shade {X R : Type} [AddCommGroup X] [AddCommGroup R] [Module K X] [Module ℝ R]
    [Reps X R] [RepsGroup X R] [RepsSMul K ℝ X R]
    (v : View h r g F) (ha : Reads a A)
    {x : X} {y : Hy R} (hx : Spot h r g a → Reads x y) :
    Reads (shutter (g.ink a) • x) (Recipe.shutter (F.ink A) • y) := by
  have hi := v.showData.ink.reads trivial ha
  by_cases i : g.Filled a
  · exact (read_shutter hi).smul (hx (v.solo.spot i))
  · rw [dark i, zero_smul]
    exact Reads.zero.congr <| (ev_shut hi (by karith [dim i])).mono fun e => by
      rw [e, zero_smul]

theorem fiddle [TransferTheory] [FilterTheory] (v : View h r g F) :
    g.fiddle.Renders (Recipe.fiddle F) where
  anchor := fun _ _ _ hl => v.shade (hl.pair .zero) fun s => v.tilt s (hl.pair .zero)
  dr := fun _ _ _ ha => (v.shade ha fun s => v.rate s ha).add (v.remainder ha)
  dy := fun _ _ _ ha => (v.shade ha fun s => v.charge s ha).add (v.remainder ha)
  plus := v.showData.plus
  minus := v.showData.minus

end View

omit [ArcTheory] in
theorem uniform {X A R S : Type} [Reps X R] [Reps A S] [Sub X] [Prices X]
    [Arcs X] [Arcs A] {i : X → A} {p q : ℝ}
    (hi : UniformZ p i) (hp : p ≤ q) : UniformZ q i :=
  ⟨hi.lifts, fun _ => (hi.hol _).mono (disc_anti hp)⟩

variable [Finite ρ]

theorem Quality.look (q : Quality h r f) :
    ∃ F : Hy ((ρ → ℝ) → Shot ℝ),
      ∀ {v : V} {w : Hy (ρ → ℝ)}, Reads v w → View h r (f v) (F w) := by
  obtain ⟨F, hF⟩ := q.render
  exact ⟨F, fun hv => ⟨q.snapshot _, hF hv⟩⟩

variable [ElemTheory]
namespace Quality
variable {x : (ρ → K) × Coord K}

/-- Arc-wise shuttering: we only need arc before fading if the
reference point has ink. -/
theorem shade {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (q : Quality h r f) {y : K → B} (hy : Arc y)
    (my : MapsTo y delta (disc h x))
    {w : K → A} (hw : Site h r f x → Arc w) :
    Arc (fun t => shutter ((f (y t).1).ink (y t).2) • w t) := by
  by_cases i : (f x.1).Filled x.2
  · exact ((q.shutter_hol _).arc hy my).smul (hw ⟨q,i⟩)
  · exact (Arc.const 0).congr fun _ ht => by rw [dark (q.dark_near i (my ht)), zero_smul]

theorem tone (q : Quality h r f) {w : B → K}
    (hw : Site h r f x → FairZ (4000*h) x w) :
    Hol (fun y : B => shutter ((f y.1).ink y.2) * w y) (disc (4000*h) x) := by
  unfold Hol
  intro y hy my
  exact q.shade hy (x := x) (fun _ ht => disc_anti (by rarith [q.nonneg]) (my ht))
    fun s => (hw s).hol.arc hy my

theorem fiddle [TransferTheory] [FilterTheory] [Fiddle.Theory] (q : Quality h r f) :
    Fiddle.Quality (4000*h) r.cost (fun v => (f v).fiddle) := by
  have n := q.nonneg
  have w : h ≤ 4000*h := by rarith [n]
  obtain ⟨F, hF⟩ := q.look
  have rem (x) : Hol (fun y : B => 1 - shutter ((f y.1).ink y.2)) (disc (4000*h) x) :=
    (Hol.const _).sub ((q.shutter_hol _).mono (disc_anti w))
  refine
    { nonneg := n.trans w
      legal := fun v => (q.snapshot v).fiddle_legal
      plus := uniform q.plus w
      minus := uniform q.minus w
      anchor := ?_
      dr := ?_
      dy := ?_ }
  · refine ⟨⟨fun y => (Recipe.fiddle (F y.1)).anchor y.2,
      fun _ _ _ hy => (hF hy.fst).fiddle.anchor.reads trivial hy.snd⟩, fun l => ?_⟩
    exact (q.tone fun s => s.tilt.mono (by rarith [n])).comp
      (Hol.id.fst.pair (Hol.id.snd.pair (.const 0)))
      (fun _ hy => Near.pair (.fst hy) (.pair (.snd hy) .self))
  · exact ⟨⟨fun y => (Recipe.fiddle (F y.1)).dr y.2,
      fun _ _ _ hy => (hF hy.fst).fiddle.dr.reads trivial hy.snd⟩,
      fun x => (q.tone fun s => s.rate).add (rem x)⟩
  · exact ⟨⟨fun y => (Recipe.fiddle (F y.1)).dy y.2,
      fun _ _ _ hy => (hF hy.fst).fiddle.dy.reads trivial hy.snd⟩,
      fun x => (q.tone fun s => s.charge.mono (by rarith [n])).add (rem x)⟩

end Quality

section
variable [TransferTheory] [FilterTheory] [Fiddle.Theory]

theorem Quality.fiddle_good (q : Quality h r f) :
    Fiddle.Good r.b r.cost (fun v => (f v).fiddle) :=
  q.fiddle.good (by rarith [q.nonneg, q.room])

theorem Solo.rich (q : Solo h r g) : g.fiddle.Rich r.b :=
  q.fiddle_good.rich 0

end

/-! ## Wing regularity -/

variable [IntegrationTheory]

omit [ArcTheory] [ElemTheory] in
theorem Solo.ray_high (q : Solo h r g) (z) : High (10^6*h) (g.ray z) :=
  (q.meet.ray_price z).high (by rarith [q.pitch_high, q.nonneg])

namespace Quality

theorem image_hol (q : Quality h r f) (z x)
    {w : K × B → M2}
    (hw : Site h r f x → FairZ (10^6*h) (0,x) w) :
    Hol (fun y : K × B => shutter ((f y.2.1).ink y.2.2) • w ((f y.2.1).ray y.1, y.2))
      (disc r.offset z ×ˢ disc r.b x) := by
  unfold Hol
  intro y hy m
  have ry := q.ray_arc (fun t => (y t).2.1) hy.fst
    (fun _ ht => disc_anti q.sliver_le (m ht).1)
  exact q.shade hy.snd (fun _ ht => disc_anti q.thin_fee (m ht).2) fun s =>
    (hw s).hol.arc (ry.pair hy.snd) fun _ ht =>
      Near.pair (.zero ((q.snapshot _).ray_high _))
        (disc_anti (by rarith [q.room, q.nonneg]) (m ht).2)

theorem phase_hol (q : Quality h r f) (z x) :
    Hol (fun y : K × V × Launch K => (f y.2.1).wing.u y.1 y.2.2)
      (disc (sliver h r) z ×ˢ disc h x) := by
  unfold Hol
  intro y hy m
  have ry := q.ray_arc (fun t => (y t).2.1) hy.fst (fun _ ht => (m ht).1)
  exact (q.hol_u x.1 x.2).arc (ry.pair hy.snd)
    fun _ ht => Near.pair (.zero (((q.snapshot _).ray_high _).mono
      (by rarith [q.nonneg]))) (m ht).2

end Quality

omit [IntegrationTheory] [ArcTheory] [ElemTheory] in
theorem Meets.tinted (m : Meets h r g) (i : Bright (g.chart.light a)) : g.ink a = 1 :=
  m.aperture.extend (bright_pos i)

omit [IntegrationTheory] [ArcTheory] [ElemTheory] in
theorem Meets.nine (m : Meets h r g) (i : Bright (g.chart.light a)) : 9/10 ≤ g.ink a := by
  rw [m.tinted i]
  karith

theorem Site.phase {v} (s : Site h r f (v,a)) (z) :
    Inc h (z,v,a.1) (fun y => (f y.2.1).wing.u y.1 y.2.2) := by
  let x : K × V × Launch K := (z,v,a.1)
  have i (y) (hy : Near h x y) : Price (-h) ((f y.2.1).wing.u y.1 y.2.2 - (f v).u 0 a.1) :=
    s.u.bound ((f y.2.1).ray y.1, y.2)
      (Near.pair (.zero (((s.good.snapshot _).ray_high _).mono (by rarith [s.nonneg]))) hy.snd)
  exact
    { nonneg := s.nonneg
      hol := (s.good.phase_hol z (v,a.1)).mono fun _ hy =>
        ⟨disc_anti (min_le_left ..) (Near.fst hy), Near.snd hy⟩
      bound := fun y hy => (i y hy).sub_trans (i x .self).sub_symm }

omit [IntegrationTheory] [ElemTheory] in
theorem Quality.theta_dif (q : Quality h r f) (v l d) :
    difZ (fun x : V × Launch K => (f x.1).theta x.2) (v,l) d =
      difZ (fun x => (f x.1).tile x.2) (v,l) d / (f v).tau := by
  rw [show (fun x : V × Launch K => (f x.1).theta x.2) =
      (fun x => (f x.1).tile x.2 * (f v).tau⁻¹) from
        funext fun x => by rw [theta, q.tau x.1 v, div_eq_mul_inv]]
  rw [((q.tile.hol _).at_disc mem_disc_self).difZ_mul (.const _),
    difZ_const, mul_zero, add_zero, div_eq_mul_inv]

theorem Quality.wing_rates (q : Quality h r f) {v} (i : Bright ((f v).chart.light a)) :
    Wing.Rates r (fun v => (f v).wing) v a.1 := by
  have s : Site h r f (v,a) := ⟨q, filled_nine ((q.meets _).nine i)⟩
  have g := q.rates s.ink
  refine ⟨fun {d} hd => ?_, fun hd => g.knit i hd, fun hd => g.fine i hd,
    fun z _ hd => ((s.phase z).d_price hd).mono (by rarith [q.room, q.nonneg])⟩
  change Price _ (difZ (fun x : V × Launch K => (f x.1).theta x.2) (v,a.1) d)
  rw [q.theta_dif]
  exact ((g.tile hd).div s.meet.tau.low).mono (by rarith [q.thin_fee])

variable [TransferTheory] [FilterTheory] [GenericTheory] [RenderIntegrationTheory] [Fiddle.Theory]

theorem View.render {t : Fiddle.Renderer} {F : Hy (Shot ℝ)} (v : View h r g F)
    (ht : t.Valid) : g.wing.Renders ((render t).wing F) := by
  have h := ht.valid v.solo.fiddle (v := 0) v.fiddle
  have i := v.showData
  exact
    { chart := i.chart
      warp := h.1
      leg := h.2
      theta := v.theta
      shine := i.shine
      canvas := i.canvas
      hinge := i.hinge
      knit := i.knit
      fine := i.fine
      q := i.q
      p := i.p
      skew := fun _ _ _ hx => v.skew hx.fst hx.snd
      unskew := fun _ _ _ hx => v.unskew hx.fst hx.snd
      drift := fun _ _ _ hx => v.drift hx.fst hx.snd
      undrift := fun _ _ _ hx => v.undrift hx.fst hx.snd
      u := fun x _ _ hx =>
        i.u.reads (a := (g.ray x.1, x.2))
          ((v.solo.ray_high _).mono (by rarith [v.solo.nonneg])) ((v.ray hx.fst).pair hx.snd)
      w := fun _ _ _ hx => v.shade hx.snd fun s => v.plane (s.orbit _) hx.snd (v.ray hx.fst)
      pol := fun _ _ _ hx => v.shade hx.snd fun s => v.dyad (s.orbit _) hx.snd (v.ray hx.fst) }

theorem Quality.wing (q : Quality h r f) : Wing.Quality r (fun v => (f v).wing) := by
  obtain ⟨t, ht⟩ := Fiddle.Theory.renderer
  obtain ⟨F, hF⟩ := q.look
  let W : Hy ((ρ → ℝ) → Wing ℝ) := fun w => (Lens.render t).wing (F w)
  have read {v : V} {w : Hy (ρ → ℝ)} (hv : Reads v w) : (f v).wing.Renders (W w) :=
    (hF hv).render ht
  have sub {z : K} {x : B} :
      disc r.offset z ×ˢ disc r.b x ⊆ disc (sliver h r) z ×ˢ disc (17*h) x :=
    prod_mono (disc_anti q.sliver_le) (disc_anti (by rarith [q.nonneg, q.room]))
  have strip {A X R S : Type} [Reps X R] [Reps A S]
      (i : Wing K → K → X → A) (j : Wing ℝ → ℝ → R → S)
      (hr : ∀ {v : V} {w : Hy (ρ → ℝ)}, (f v).wing.Renders (W w) →
        Models (Function.uncurry (i (f v).wing)) (Function.uncurry (j (W w)))) :
      Lifts (fun y : K × V × X => i (f y.2.1).wing y.1 y.2.2) :=
    ⟨fun y => j (W y.2.1) y.1 y.2.2,
      fun _ _ _ hy => (hr (read hy.snd.fst)).reads trivial (hy.fst.pair hy.snd.snd)⟩
  exact
    { chart := q.chart
      shine := q.shine
      canvas := q.canvas
      hinge := q.hinge
      knit := q.knit
      fine := q.fine
      warp := q.fiddle_good.warp (fun v => (q.snapshot v).fiddle_deck)
      leg := q.fiddle_good.leg
      rates := q.wing_rates
      q := uniform q.q q.thin_fee
      p := uniform q.p q.thin_fee
      theta := uniform
        ⟨⟨fun y => (W y.1).theta y.2, fun _ _ _ hy => (read hy.fst).theta.reads trivial hy.snd⟩,
          q.theta_hol⟩ q.thin_fee
      skew :=
        ⟨strip Wing.skew Wing.skew (·.skew),
          fun z x => (q.skew_hol z x).mono sub⟩
      unskew :=
        ⟨strip Wing.unskew Wing.unskew (·.unskew),
          fun z x => (q.unskew_hol z x).mono sub⟩
      drift :=
        ⟨strip Wing.drift Wing.drift (·.drift),
          fun z x => (q.drift_hol z x).mono sub⟩
      undrift :=
        ⟨strip Wing.undrift Wing.undrift (·.undrift),
          q.undrift_hol⟩
      u :=
        ⟨strip Wing.u Wing.u (·.u),
          fun z x => (q.phase_hol z x).mono (prod_mono (disc_anti q.sliver_le) (disc_anti q.thin_fee))⟩
      w :=
        ⟨strip Wing.w Wing.w (·.w),
          fun z x => q.image_hol z x
            (w := fun y => (f y.2.1).plane y.1 y.2.2) fun s => s.plane.mono (by rarith [q.nonneg])⟩
      pol :=
        ⟨strip Wing.pol Wing.pol (·.pol),
          fun z x => q.image_hol z x
            (w := fun y => (f y.2.1).dyad y.1 y.2.2) fun s => s.dyad⟩ }

end Shot

/-! ## Working in the open-shutter zone -/

namespace Shot
variable {h : ℝ} {r : Gear} {g : Shot K} {a b : Coord K} {z : K}

/-- Our formulas apply in the working zone, up to its boundary in
valuation terms. -/
structure Working (h : ℝ) (r : Gear) (g : Shot K) (a : Coord K) : Prop where
  solo : Solo h r g
  gap {t : K} : High 0 t → 6/10 ≤ g.ink a + t

theorem Solo.work (q : Solo h r g) (ha : 9/10 ≤ g.ink a) : Working h r g a := by
  refine ⟨q, fun {t} ht => ?_⟩
  have i := ht.abs_lt (by zprice [] : Low 0 (1/10:K))
  rw [abs_of_pos (by karith : (0:K) < 1/10)] at i
  karith [ha, (abs_lt.mp i).1]

namespace Working

theorem meet (i : Working h r g a) : Meets h r g := i.solo.meet

theorem bound (i : Working h r g a) : 6/10 ≤ g.ink a := by simpa using i.gap .zero

theorem light (i : Working h r g a) : shutter (g.ink a) = 1 := open_of i.bound

theorem spot (i : Working h r g a) : Spot h r g a :=
  i.solo.spot (bright_of_tenth (by karith [i.bound]))

theorem before (i : Working h r g a) {s} (hs : s ∈ uIcc 0 a.2) :
    Working h r g (a.1,s) :=
  ⟨i.solo, fun ht => by karith [i.gap ht, i.meet.aperture.stretch _ hs]⟩

theorem near [ArcTheory] (i : Working h r g a) (hb : Near h a b) : Working h r g b := by
  refine ⟨i.solo, fun {t} ht => ?_⟩
  have w : High 0 (g.ink b - g.ink a) :=
    i.solo.ink_high (Near.pair (.self (x := 0)) hb)
  karith [i.gap (w.add ht)]

theorem persists [ArcTheory] (i : Working h r g a) : ∀ᶠ b in nhdsZ a, Working h r g b :=
  (disc_mem_nhdsZ h).mono fun _ hb => i.near hb

theorem dr (i : Working h r g a) : g.fiddle.dr a = g.rate a := by simp [fiddle, i.light]
theorem dy (i : Working h r g a) : g.fiddle.dy a = g.charge a := by simp [fiddle, i.light]

theorem w (i : Working h r g a) (z) : g.wing.w z a = g.plane (g.ray z) a :=
  wing_w _ _ _ i.light

theorem pol (i : Working h r g a) (z) : g.wing.pol z a = g.dyad (g.ray z) a :=
  wing_pol _ _ _ i.light

end Working

variable [ArcTheory]

theorem Solo.d_theta (q : Solo h r g) (l d) :
    difZ g.wing.theta l d = difZ g.tile l d / g.tau := by
  have w := q.theta_dif 0 l (0,d)
  rw [difZ_right, difZ_right] at w
  exact w

variable [IntegrationTheory]

/-- Following a leaf in wing coordinates agrees (as a line
germ, not just to first order) with following a leaf in the
displaced shoot. -/
theorem Solo.spawn (q : Solo h r g) (hz : z ∈ r.portal) (l d) :
    ∀ᶠ t : K in nhdsZ 0, g.ray (z + t • difZ g.wing.theta l d) =
      g.ray z + t • difZ g.tile l d := by
  rw [q.d_theta]
  cases ht : r.tiled
  · filter_upwards with t
    rw [(q.meet.plain ht).tile, Pi.zero_def, difZ_const]
    simp
  · rw [Gear.portal, ite_eq_left ht, ← q.meet.port ht] at hz
    have p := q.meet.port_pos
    filter_upwards [Lens.small_ray (sliver h r) (difZ g.tile l d / g.tau)] with t hu
    have dh := hu.abs_lt q.meet.port_low
    rw [abs_of_pos p] at dh
    have hz' : |z| ≤ g.port := abs_le.mpr hz
    rw [q.meet.ray_port ((abs_add_le ..).trans (by karith [hz', dh])),
      q.meet.ray_port (by karith [hz', p]), mul_add, smul_eq_mul, smul_eq_mul,
      mul_left_comm g.tau t, mul_div_cancel₀ _ q.meet.tau_pos.ne']

variable [ElemTheory]

namespace Working

theorem hit (i : Working h r g a) (z) : g.wing.hit z a = g.hit (g.ray z) a :=
  i.spot.land z i.light

theorem jac (i : Working h r g a) (hz : z ∈ r.portal) :
    g.wing.jac z a = g.jac (g.ray z) a := by
  ext k j
  refine congrFun (difZ_congr_line ?_) k
  filter_upwards [Lens.small_ray h (unit j), i.solo.spawn hz a.1 (unit j).1] with t hu hs
  change g.wing.hit (z + t • difZ g.wing.theta a.1 (unit j).1) (a + t • unit j) = _
  rw [(i.near (.add hu)).hit, hs]
  rfl

omit [ElemTheory] in
theorem opt (i : Working h r g a) (hz : z ∈ r.portal) :
    g.wing.opt z a = g.opt (g.ray z) a := by
  funext j
  refine difZ_congr_line ?_
  filter_upwards [i.solo.spawn hz a.1 (unit j).1] with t hs
  exact congrArg (fun μ => g.u μ (a + t • unit j).1) hs

theorem frame (i : Working h r g a) (hz : z ∈ r.portal) :
    g.wing.frame 0 z a = g.frame (g.ray z) a := by
  have inv (M : M4) : clipMat 0 M = M⁻¹ := by
    rw [clipMat, Matrix.inv_def, clipInv, Ring.inverse_eq_inv, zero_pow (by decide),
      max_eq_left (sq_nonneg _)]
    by_cases e : M.det = 0
    · simp [e]
    rw [show M.det / M.det ^ 2 = M.det⁻¹ by field_simp]
  rw [Wing.frame, i.jac hz, inv, Wing.adapt, i.opt hz]
  rfl

theorem screen (i : Working h r g a) (hz : z ∈ r.portal) :
    g.wing.screen g.g 0 z a = g.screen (g.ray z) a := by
  rw [Wing.screen, Wing.metric, i.frame hz, i.hit]
  rfl

end Working

/-! ## Calibration and endpoint formulas -/

def pairing (A : M2) : M2 →ₗ[K] K where
  toFun w := pair w A
  map_add' _ _ := by simp [pair, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [pair, mul_add, mul_assoc]

def gauge (g : Shot K) (A : M2) (a : Coord K) := pairing A (g.plane 0 a)

section
omit [ElemTheory]

omit [IntegrationTheory] [ArcTheory] in
theorem gauge_zero (g : Shot K) (A : M2) (l) : g.gauge A (l,0) = 0 := by
  suffices g.plane 0 (l,0) = 0 by rw [gauge, this, map_zero]
  calc
    _ = ∫ᶻ _ : K in 0..0, g.planeD 0 (l,0) := by
      apply integralZ_congr
      rw [boxZ_set_k]
      simp
    _ = _ := by rw [integralZ_const, boxZ_mass_k, sub_self, zero_smul]

omit [IntegrationTheory] [ArcTheory] in
private theorem along {w : Coord K → K} {x} {l s} (hx : HasDifZ w (l,s) (0,1) x) :
    HasDifZ (fun t => w (l,t)) s 1 x :=
  hx.congr_line (Filter.Eventually.of_forall fun _ => by simp [Prod.smul_mk])

omit [IntegrationTheory] in
theorem Working.d_tilt (i : Working h r g a) :
    HasDifZ g.tilt a (0,1) (g.fiddle.dr a) := by
  rw [i.dr]
  exact ((slice i.spot.tilt).hol.at_disc mem_disc_self).hasDifZ _

variable [TransferTheory] [FilterTheory]

namespace Working

theorem d_gauge (i : Working h r g a) (A : M2) :
    HasDifZ (g.gauge A) a (0,1) (pair (g.screen 0 a)⁻¹ A / 2) := by
  refine (i.spot.halo.d_plane.linear (pairing A)).congr_value ?_
  rw [planeD, map_smul, smul_eq_mul, one_div_mul_eq_div]
  rfl

theorem d_y (i : Working h r g a) :
    HasDifZ (g.gauge (g.q a.1)) a (0,1) (g.fiddle.dy a) := by
  rw [i.dy]
  exact i.d_gauge _

theorem d_x (i : Working h r g a) :
    HasDifZ (g.gauge (g.p a.1)) a (0,1) (g.tilt a * g.fiddle.dy a) :=
  (i.d_gauge _).congr_value (by
    rw [i.dy, charge, tilt, ←mul_div_assoc, div_mul_cancel₀ _ i.spot.pair_low.ne_zero])

theorem tune [RenderIntegrationTheory] (i : Working h r g a) :
    g.fiddle.Match a (fun s => g.tilt (a.1,s))
      (fun s => g.gauge (g.q a.1) (a.1,s)) (fun s => g.gauge (g.p a.1) (a.1,s)) := by
  obtain ⟨F,hF⟩ := i.solo.render
  have v : View h r g F := ⟨i.solo,hF⟩
  obtain ⟨l,hl⟩ := exists_reads a.1
  have lg (A) : LiftsOn (fun s => g.gauge A (a.1,s)) (uIcc 0 a.2) :=
    ⟨fun s => Recipe.pair (Recipe.plane F 0 (l,s)) (rep A),
      fun _ hs _ hu => read_pair
        (v.plane (i.before hs).spot.halo (hl.pair hu) .zero) (.rep A)⟩
  exact
    { lifts_r := ⟨fun s => Recipe.tilt F (l,s),
        fun _ hs _ hu => v.tilt (i.before hs).spot (hl.pair hu)⟩
      lifts_y := lg _
      lifts_x := lg _
      anchor := by simp [fiddle, (i.before left_mem_uIcc).light]
      y_zero := gauge_zero ..
      x_zero := gauge_zero ..
      r := fun _ hs => along (i.before hs).d_tilt
      y := fun _ hs => along (i.before hs).d_y
      x := fun _ hs => along (i.before hs).d_x }

end Working
end

namespace Working

theorem formulas [TransferTheory] [FilterTheory] [RenderIntegrationTheory] [Fiddle.Theory]
    (i : Working h r g a) : Formulas r g g.wing g.ray a := by
  let q := i.solo.rich
  obtain ⟨hr, hy, hx⟩ := q.calibrate i.tune
  change g.tilt a = g.wing.warp.slope a at hr
  have w₀ : g.wing.w 0 a = g.plane 0 a := by rw [i.w, i.meet.ray_zero]
  refine
    { hit := i.hit
      jac := i.jac
      opt := i.opt
      primitive := i.w
      pol := i.pol
      plus := q.plus a
      minus := q.minus a
      slope := hr.symm
      g := by rw [w₀]; exact hy.symm
      leg := ?_
      stretch := (q.stretch a).trans (by rw [i.dr])
      slope_deriv := (q.dif_slope a).trans i.dr
      gain := (q.ratio a).trans (by rw [i.dr, i.dy]; rfl) }
  rw [w₀, hr]
  rw [←sub_sub_self (_*_) (g.wing.leg _)]
  exact congrArg _ hx.symm

theorem drift (i : Working h r g a) (z) :
    Price (r.pitch-r.b) (g.drift z a - (g.ratio a - 1) * FoldBack.fold g.port z) := by
  have hi := i.solo.drift_expansion z a
  rw [kink, i.light, one_mul] at hi
  exact hi.mono (by rarith [i.solo.room, i.solo.nonneg])

theorem estimates (i : Working h r g a) (z) : Estimates r g g.wing g.ray a z := by
  have n := i.solo.nonneg
  have w := i.solo.room
  let f := i.spot.forward z
  let b := i.spot.backward z
  constructor
  · have u := f.expansion
    rw [i.light, mul_one, sub_zero] at u
    exact u.mono (by rarith [w,n])
  · have u := b.expansion
    rw [i.light, mul_one, zero_sub, neg_smul, sub_neg_eq_add] at u
    exact u.mono (by rarith [w,n])
  · rw [ray, mul_div_cancel_left₀ _ i.meet.tau_pos.ne', mul_comm]
    exact i.drift z
  · have u := (f.heading i.light).neg
    rw [zero_sub, neg_smul, sub_neg_eq_add, neg_add, neg_sub, ←sub_eq_add_neg] at u
    exact u.mono (by rarith [w,n])
  · have u := b.heading i.light
    rw [sub_zero] at u
    exact u.mono (by rarith [w,n])

end Working

/-! ## Pose and lens bounds -/

omit [ArcTheory] [IntegrationTheory] [ElemTheory] in
theorem Solo.zero_port (q : Solo h r g) : 0 ∈ r.portal := by
  unfold Gear.portal
  split
  · exact ⟨neg_nonpos.mpr q.valid.port_pos.le, q.valid.port_pos.le⟩
  · trivial

omit [ElemTheory] in
theorem Solo.span {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (q : Solo h r g) {w : K × Coord K → A} {p}
    (hw : FairZ p (0,a) w) (hp : p ≤ 10^6*h) (z) :
    Price (-r.b) (w (g.ray z,a)) ∧ Price (r.pitch-r.b) (w (g.ray z,a) - w (g.ray 0,a)) := by
  have m := q.meet
  have near : Near p (0,a) (g.ray z,a) := .pair (.zero ((q.ray_high z).mono hp)) .self
  have b : 2*p ≤ r.b := by rarith [q.room, hp, q.nonneg]
  rw [m.ray_zero]
  refine ⟨(hw.bound _ near).mono (by rarith [b, hw.nonneg]),
    (hw.price_sub near (q := r.pitch) ?_).mono (by rarith [b])⟩
  rw [Prod.mk_sub_mk, sub_zero, sub_self]
  exact .pair (m.ray_price z) .zero

omit [ArcTheory] [ElemTheory] [IntegrationTheory] in
theorem Inc.center {X A : Type} [Prices X] [Arcs X] [AddCommGroup X] [PriceGroup X]
    [Prices A] [Arcs A] [AddCommGroup A] [PriceGroup A]
    {f : X → A} {x y : X} (hf : Inc h x f) (hy : Near h x y) : Inc h y f :=
  ⟨hf.nonneg, hf.hol.mono (disc_subset hy),
    fun _ hz => (hf.bound _ (disc_subset hy hz)).sub_trans (hf.bound _ hy).sub_symm⟩

theorem Spot.d_u (s : Spot h r g a) (z) (d : K × Launch K) :
    difZ (Function.uncurry g.wing.u) (z,a.1) d =
      difZ (Function.uncurry g.u) (g.ray z,a.1) (difZ g.ray z d.1, d.2) := by
  let x := (z,a.1)
  have h₁ := HolAt.id (x := x)
  have hu := s.u_inc.hol.at_disc (Near.pair (.zero (s.orbit z).small) .self)
  have hr := (Solo.hol_ray s.good z).at_disc mem_disc_self
  have hc := hr.comp h₁.fst
  refine (hu.difZ_comp (f := fun t : K × Launch K => (g.ray t.1,t.2)) (x := x)
    (hc.pair h₁.snd) d).trans ?_
  rw [hc.difZ_pair h₁.snd, hr.difZ_comp h₁.fst, h₁.difZ_fst, h₁.difZ_snd, difZ_id]

theorem Spot.offset_price (s : Spot h r g a) (z) :
    Price (r.pitch-r.b) (difZ (fun t => g.wing.u t a.1) z 1) := by
  have pr := (Solo.hol_ray s.good z).price_difZ_disc
    (fun _ _ => s.meet.ray_price _) mem_disc_self Price.one
  have d := s.d_u z (1,0)
  rw [difZ_left] at d
  rw [show (fun u => Function.uncurry g.wing.u (u, a.1)) = (fun u => g.wing.u u a.1)
    from rfl] at d
  rw [d]
  have c := s.u_inc.center (Near.pair (.zero (s.orbit z).small) .self)
  exact (c.d_price (pr.pair .zero)).mono (by
    rarith [s.good.room, s.nonneg, show sliver h r ≤ h from min_le_left ..])

namespace Working
variable [TransferTheory] [FilterTheory]

theorem pose [GenericTheory] (i : Working h r g a) (hz : z ∈ r.portal) :
    g.wing.Pose r g.g z a := by
  have s := i.spot
  have c := s.orbit z
  have n := s.nonneg
  have p := i.solo.zero_port
  have e : -r.η ≤ -min r.η h := neg_le_neg (min_le_left ..)
  have j := i.solo.span (dropV s.jac) (by rarith [n]) z
  have o := i.solo.span (dropV s.opt) (by rarith [n]) z
  have w := i.solo.span (dropV s.plane) (by rarith [n]) z
  have d := i.solo.span (dropV s.dyad) le_rfl z
  refine
    { jac := by rw [i.jac hz]; exact j.1
      jac_low := by rw [i.jac hz]; exact c.jac.mono (by rarith [n,s.good.room])
      jac_small := by rw [i.jac hz, i.jac p]; exact j.2
      opt := by rw [i.opt hz]; exact o.1
      opt_low := by rw [i.opt hz]; exact c.opt.mono i.solo.thin_fee
      opt_small := by rw [i.opt hz, i.opt p]; exact o.2
      rosen := ?_
      screen := by rw [i.screen hz]; exact c.condition.price.mono e
      screen_inv := by rw [i.screen hz]; exact c.condition.inv.mono e
      orthonormal := by rw [i.screen hz, i.pol]; exact c.orth
      w_symm := by rw [i.w]; exact c.plane_symm
      w := by rw [i.w]; exact w.1
      w_small := by rw [i.w, i.w]; exact w.2
      pol := by rw [i.pol]; exact d.1
      pol_small := by rw [i.pol, i.pol]; exact d.2
      dif_w := ?_
      dif_pol := ?_ }
  · intro u
    rw [Wing.metric, i.frame hz, i.hit]
    exact c.dual.rosen c.opt.ne_zero u
  · rw [i.screen hz]
    exact (difZ_congr (i.persists.mono fun _ b => b.w z) _).trans c.d_plane.difZ
  · dsimp only
    rw [i.screen hz, i.pol]
    have e : g.wing.screen g.g 0 z =ᶠ[nhdsZ a] g.screen (g.ray z) :=
      i.persists.mono fun _ b => b.screen hz
    rw [difZ_congr e]
    exact (difZ_congr (i.persists.mono fun _ b => b.pol z) _).trans c.transport

theorem calibration [RenderIntegrationTheory] [Fiddle.Theory] (i : Working h r g a) :
    g.wing.Calibration r g.g a := by
  have s := i.spot
  have f := i.formulas
  have w := i.solo.thin_fee
  have e : g.wing.screen g.g 0 0 a = g.screen 0 a := by
    rw [i.screen i.solo.zero_port, i.meet.ray_zero]
  refine ⟨s.center.q.mono (neg_le_neg w), s.center.p.mono (neg_le_neg w),
    s.center.q_symm, s.center.p_symm, ?_, ?_, f.g.symm, ?_⟩
  · rw [e]
    exact (div_pos_iff_of_pos_right zero_lt_two).mp s.center.charge_pos
  · rw [e]
    exact s.pair_low.mono w
  · rw [f.leg, f.slope, sub_sub_cancel]
    rfl

end Working

namespace Solo

omit [ArcTheory] [IntegrationTheory] [ElemTheory] in
theorem lit (q : Solo h r g) (ha : Bright (g.chart.light a)) : Working h r g a :=
  q.work (q.meet.nine ha)

theorem aperture [TransferTheory] [FilterTheory] [RenderIntegrationTheory] [Fiddle.Theory]
    (q : Solo h r g) : g.wing.Aperture r := by
  have m := q.meet.aperture
  exact
    { shine := m.shine
      canvas := m.canvas
      hinge := m.hinge
      light := m.light
      between := m.between
      switch := m.switch
      mono := m.mono
      extent := fun i => (q.lit i).spot.extent.mono (neg_le_neg q.thin_fee)
      slope := fun hi => by
        rw [(q.lit hi).formulas.slope]
        exact (q.lit hi).spot.center.tilt hi
      guard_plus := fun i j k => (q.lit i).formulas.plus.trans (m.guard_plus i j k)
      guard_minus := fun i j k => (q.lit i).formulas.minus.trans (m.guard_minus i j k) }

variable [GenericTheory] [TransferTheory] [FilterTheory] [RenderIntegrationTheory]

theorem diagram (q : Solo h r g) : g.wing.Diagram r := by
  have rev {μ ν} (hm : Price r.pitch μ) (hn : Price r.pitch ν) (a) :
      let b := a + g.slide μ ν a
      b + g.slide ν μ b = a := by
    dsimp only
    rw [q.slide_reverse hm hn, add_neg_cancel_right]
  have le := neg_le_neg q.sliver_le
  exact
    { enter_zero := fun a => show a + g.skew 0 a = _ by rw [q.skew_zero, add_zero]
      leave_enter := fun z => rev (q.meet.ray_price z) .zero
      enter_leave := fun z => rev .zero (q.meet.ray_price z)
      skew := q.skew_price
      unskew := q.unskew_price
      drift := fun _ _ => rfl
      send_zero := fun a => show 0 + g.drift 0 a = 0 by rw [q.drift_zero, add_zero]
      recv_send := fun z a => (q.good_offset a).recv_send z
      send_recv := fun z a => (q.good_offset a).send_recv z
      mono := fun a => (q.good_offset a).mono
      send_sec := fun z v a => ((q.good_offset a).send_sec z v).mono le
      recv_sec := fun z v a => ((q.good_offset a).recv_sec z v).mono le
      send_port := fun {a} _ => by
        have i := (abs_le.mp ((q.good_offset a).small r.port)).2
        change r.port + g.drift r.port a ≤ 1/4
        karith [i,q.valid.port_le] }

theorem periods (q : Solo h r g) : g.wing.Periods where
  skew := q.meet.skew_period
  unskew := q.meet.unskew_period
  drift := q.meet.drift_period
  undrift := q.undrift_period
  u := fun z k hk => congrArg g.u (q.meet.ray_period z k hk)
  w := fun z k hk => funext fun a => show g.fan (z+k) a = g.fan z a by
    rw [fan, fan, q.meet.ray_period z k hk]
  pol := fun z k hk => funext fun a => show g.beam (z+k) a = g.beam z a by
    rw [beam, beam, q.meet.ray_period z k hk]

end Solo

section
variable {μ ν : K}

omit [IntegrationTheory] [ElemTheory] in
theorem Spot.static (s : Spot h r g a) (p : g.Plain h) (hn : High h ν) :
    Tube h 1 0 g g 0 ν a a := by
  have hit {z d} (hz : High h z) (hd : High h d) :
      g.hit (ν+z) (a+d) = g.hit (0+z) (a+d) := by
    have i := (s.shift (.add hd)).ink
    rw [zero_add, p.hit i (hn.add hz), p.hit i hz]
  exact
    { hol := s.hit_inc.hol
      hol_tile := s.tile_inc.hol
      hol_u := s.hol_u
      hit_at := fun hz hd => by rw [hit hz hd, Matrix.one_mulVec, add_zero]
      metric_at := fun hz hd => by simp only [hit hz hd, Matrix.transpose_one, one_mul, mul_one]
      tile := fun _ => rfl
      u := fun hz _ => by rw [zero_add, p.u hn, p.u (hn.add hz), p.u hz] }

omit [IntegrationTheory] in
theorem Solo.plain_slide (q : Solo h r g) (p : g.Plain h)
    (hm : Price r.pitch μ) (hn : Price r.pitch ν) (a) :
    g.slide μ ν a = 0 := by
  by_cases i : g.Filled a
  · have hp : h < r.pitch := by rarith [q.nonneg, q.pitch_high]
    refine Pairing.eq_zero ⟨q.spot i, hm, hn⟩ ?_
    rw [mist, mist, p.hit i (high_shutter (hm.high hp)), p.hit i (high_shutter (hn.high hp))]
  · exact dark_slide i

theorem Solo.plain [GenericTheory] [TransferTheory] [FilterTheory] [RenderIntegrationTheory]
    (q : Solo h r g) (ht : r.tiled = false) : g.wing.Plain := by
  have p := q.meet.plain ht
  have u (z a) : g.unskew z a = 0 := q.plain_slide p .zero (q.meet.ray_price z) a
  have d (z a) : g.drift z a = 0 := by rw [drift, u, add_zero, sub_self]
  have m (z) : High h (g.ray z) := (q.ray_high z).mono (by rarith [q.nonneg])
  have w (z a) : g.fan z a = g.fan 0 a ∧ g.beam z a = g.beam 0 a := by
    rw [fan, fan, beam, beam, q.meet.ray_zero]
    by_cases i : g.Filled a
    · have k : Track h 1 0 g g 0 (g.ray z) a a :=
        ⟨rfl, fun h => Spot.static ((q.spot i).before h) p (m z)⟩
      rw [k.plane, k.dyad]
      exact ⟨rfl,rfl⟩
    · simp [dark i]
  exact
    { theta := funext fun l => show g.theta l = 0 by simp [theta,p.tile]
      skew := funext fun z => funext (q.plain_slide p (q.meet.ray_price z) .zero)
      unskew := funext fun z => funext (u z)
      drift := funext fun z => funext (d z)
      undrift := funext fun z => funext fun a => by
        have e : z + g.undrift z a + g.drift (z + g.undrift z a) a = z :=
          (q.good_offset a).send_recv z
        rw [d, add_zero, add_eq_left] at e
        exact e
      u := fun z => (p.u (m z)).trans (p.u (m 0)).symm
      w := fun z => funext fun a => (w z a).1
      pol := fun z => funext fun a => (w z a).2 }

end

/-! ## Locality, affine covariance and decks

The displacement shift has to be compared *even though* constructed by
a fixed-point method instead of an explicit formula. A tube identifies
the solutions **exactly** whenever shutters match. Deck comparisons
at endpoints take place in open shutter. In the global affine comparison,
shutters at equal points agree globally and no change of ruling labels
is needed.
-/

end Shot

namespace Shot

variable {h k : ℝ} {r r' : Gear} {M : M4} {x : K4} {f g : Shot K} {a b : Coord K}

structure Gate (h : ℝ) (r : Gear) (k : ℝ) (r' : Gear) (M : M4) (x : K4)
    (f g : Shot K) (a b : Coord K) : Prop extends Tunnel h r k r' M x f g a b where
  shutter_eq {d} : High (max h k) d → shutter (f.ink (a+d)) = shutter (g.ink (b+d))

namespace Gate
variable (c : Gate h r k r' M x f g a b)
include c

theorem shutter_same : shutter (f.ink a) = shutter (g.ink b) := by
  simpa using c.shutter_eq .zero

theorem ray (z) : f.ray z = g.ray z := by rw [Shot.ray, Shot.ray, c.tau, c.port]

theorem pitch : r.pitch = r'.pitch :=
  (c.tau ▸ c.left.meet.tau : ExactPrice r.pitch g.tau).uniq c.right.meet.tau

theorem half : max h k ≤ r.pitch/2 :=
  max_le (Solo.half c.left.good).le (c.pitch.symm ▸ (Solo.half c.right.good).le)

theorem lt_pitch : max h k < r.pitch :=
  lt_of_le_of_lt c.half (by rarith [c.left.good.safe,c.left.nonneg])

variable [ArcTheory]

theorem mist_at {μ d} (hm : Price r.pitch μ) (hd : High (max h k) d) :
    g.mist μ (b+d) = M *ᵥ f.mist μ (a+d) + x := by
  rw [Shot.mist, Shot.mist, c.shutter_eq hd]
  simpa only [zero_add] using c.bridge.tube.hit_at
    (high_shutter (i := g.ink (b+d)) (hm.high c.lt_pitch)) hd

theorem mist {μ} (hm : Price r.pitch μ) : g.mist μ b = M *ᵥ f.mist μ a + x := by
  simpa using c.mist_at hm .zero

theorem slide [ElemTheory] {μ ν} (hm : Price r.pitch μ) (hn : Price r.pitch ν) :
    f.slide μ ν a = g.slide μ ν b := by
  have l : Pairing h r f a μ ν := ⟨c.left, hm, hn⟩
  have t : Pairing k r' g b μ ν := ⟨c.right, c.pitch ▸ hm, c.pitch ▸ hn⟩
  exact (t.unique (c.pitch ▸ l.high) (by
    rw [c.mist_at hn (l.high.mono c.half), c.mist hm, l.position])).symm

theorem theta {d} (hd : High (max h k) d) :
    f.theta (a.1+d) - f.theta a.1 = g.theta (b.1+d) - g.theta b.1 := by
  unfold Shot.theta
  rw [←sub_div, ←sub_div, c.tau, c.bridge.tube.tile hd]

variable [IntegrationTheory]

omit [ArcTheory] in
theorem reach (z) : High (max h k) (f.ray z) :=
  (c.left.meet.ray_price z).high c.lt_pitch

theorem phase {d} (hd : High (max h k) d) (z) :
    f.wing.u z (a.1+d) - f.wing.u 0 a.1 = g.wing.u z (b.1+d) - g.wing.u 0 b.1 := by
  have e := c.bridge.tube.u (c.reach z) hd
  rw [zero_add] at e
  change f.u (f.ray z) _ - f.u (f.ray 0) _ = g.u (g.ray z) _ - g.u (g.ray 0) _
  rw [←c.ray z, c.left.meet.ray_zero, c.right.meet.ray_zero]
  exact e.symm

theorem fan (z) : f.fan z a = g.fan z b := by
  rw [Shot.fan, Shot.fan, c.shutter_same, ←c.ray, (c.track (c.reach z)).plane]

theorem beam (z) : f.beam z a = g.beam z b := by
  rw [Shot.beam, Shot.beam, c.shutter_same, ←c.ray, (c.track (c.reach z)).dyad]

variable [ElemTheory]

theorem skew (z) : f.skew z a = g.skew z b := by
  rw [Shot.skew, Shot.skew, ←c.ray z, c.slide (c.left.meet.ray_price z) .zero]

theorem unskew (z) : f.unskew z a = g.unskew z b := by
  rw [Shot.unskew, Shot.unskew, ←c.ray z, c.slide .zero (c.left.meet.ray_price z)]

theorem drift (z) : f.drift z a = g.drift z b := by
  rw [Shot.drift, Shot.drift, ←c.unskew]
  have e := congrArg Neg.neg (c.theta ((Spot.backward c.left z).high.mono c.half).fst)
  rw [neg_sub, neg_sub] at e
  exact e

theorem undrift (z) : f.undrift z a = g.undrift z b :=
  congrArg (fun d => Offset.undo d z) (funext c.drift)

end Gate

variable [ArcTheory]

namespace Local

theorem gate (c : Local M x f g a b) (hf : Solo h r f) (hg : Solo k r' g) :
    Gate h r k r' M x f g a b :=
  ⟨c.tunnel hf hg, fun hd =>
    ((hf.work c.first).near (.add (hd.mono (le_max_left ..)))).light.trans
      ((hg.work c.second).near (.add (hd.mono (le_max_right ..)))).light.symm⟩

theorem alike [IntegrationTheory] [TransferTheory] [FilterTheory] [RenderIntegrationTheory]
    [ElemTheory] [Fiddle.Theory] (c : Local M x f g a b)
    (hf : Solo h r f) (hg : Solo k r' g) : Alike M x f.wing g.wing a b := by
  have t := c.gate hf hg
  have l := (hf.work c.first).formulas
  have r := (hg.work c.second).formulas
  have w (z) : f.wing.w z a = g.wing.w z b := t.fan z
  have coord : f.wing.warp.g (f.wing.warp.bend a) = g.wing.warp.g (g.wing.warp.bend b) :=
    by rw [l.g, r.g, c.q, w]
  exact
    { pos := t.bridge.pos
      hit z := by
        rw [l.hit, r.hit, ←t.ray]
        exact (t.bridge.offset (t.reach z)).hit
      u z := by simpa only [add_zero] using t.phase .zero z
      skew := t.skew
      unskew := t.unskew
      drift := t.drift
      undrift := t.undrift
      w := w
      pol := t.beam
      slope := by rw [l.slope, r.slope, t.bridge.tilt]
      coord := coord
      leg := by rw [l.leg, r.leg, coord, t.bridge.tilt, c.p, w] }

end Local

omit [ArcTheory] in
theorem Solo.local_of_same (q : Solo h r g) (he : g.chart.Same a b) :
    Local 1 0 g g a b := by
  have d := q.meet.deck he
  have l : 9/10 ≤ g.ink a := by rw [q.meet.aperture.extend he.left]; karith
  exact
    { first := l
      second := by rw [q.meet.aperture.extend he.right]; karith
      snd := q.chart_legal.deck_snd he
      tau := rfl
      port := rfl
      q := d.q
      p := d.p
      tile := d.tile
      u := d.u
      mirrors := fun hs => d.mirrors ((q.work l).before hs).spot.ink }

variable [IntegrationTheory] [ElemTheory]

theorem Solo.wing_deck [TransferTheory] [FilterTheory] [Fiddle.Theory] (q : Solo h r g)
    (i : Bright (g.chart.light a)) (he : g.chart.Same a b) : g.wing.Deck r a b := by
  have t := (q.local_of_same he).gate q q
  have d := q.meet.deck he
  have w : max h h ≤ r.b := (max_self h).symm ▸ q.thin_fee
  refine
    { shift := d.shift i
      g := q.rich.deck_g q.fiddle_deck he
      leg := q.rich.deck_leg q.fiddle_deck he
      shine := d.shine
      canvas := d.canvas
      hinge := d.hinge
      skew := t.skew
      unskew := t.unskew
      drift := t.drift
      undrift := t.undrift
      q := d.q
      p := d.p
      w := t.fan
      pol := t.beam
      theta := d.theta
      knit := d.knit
      mask := ?_
      theta_shift := fun hd => t.theta (hd.mono w)
      knit_shift := d.knit_shift
      fine_shift := d.fine_shift
      u_shift := fun hd => t.phase (hd.mono w) }
  intro z
  have e := t.phase .zero z
  rw [add_zero, add_zero] at e
  have s : g.wing.u z a.1 - g.wing.u z b.1 = g.u 0 a.1 - g.u 0 b.1 := by
    have zero : g.wing.u 0 = g.u 0 := congrArg g.u q.meet.ray_zero
    rw [zero] at e
    karith [e]
  rw [Wing.mask, Wing.mask, add_sub_add_comm, ←mul_sub, s, mul_sub, sub_add_sub_comm]
  exact d.mask

theorem Solo.legal [GenericTheory] [TransferTheory] [FilterTheory] [RenderIntegrationTheory]
    [Fiddle.Theory] (q : Solo h r g) : g.wing.Legal r g.g where
  chart := q.chart_legal
  warp := q.rich.legal q.fiddle_deck
  g_price := q.rich.g_price
  leg_price := q.rich.leg_price
  dif_leg := q.rich.dif_leg
  aperture := q.aperture
  diagram := q.diagram
  periods := q.periods
  plain := q.plain
  deck := q.wing_deck
  pose := fun hz i => (q.lit i).pose hz
  calibration := fun i => (q.lit i).calibration
  mesh := fun i =>
    let m := q.meet.mesh i
    ⟨m.price, m.det_low, m.inv, m.knit⟩
  dif_offset := fun i => (q.lit i).spot.offset_price

private theorem rigid {chart : Chart K} {metric : K4 → M4} {hit : K → Coord K → K4}
    (hf : Solo h r f) :
    let g := { f with chart := chart, g := metric, hit := hit }
    Solo k r' g →
    (∀ a, f.Filled a → Mirrors M x f g a a) →
    { f.wing with chart := chart } = g.wing := by
  intro g hg hm
  have t {a} (ha : f.Filled a) : Gate h r k r' M x f g a a :=
    { left := hf.spot ha
      right := hg.spot ha
      q := rfl
      p := rfl
      tau := rfl
      port := rfl
      snd := rfl
      tile := Filter.Eventually.of_forall fun _ => rfl
      u := Filter.Eventually.of_forall fun _ => rfl
      mirrors := fun hs => hm _ ((hf.spot ha).before hs).ink
      shutter_eq := fun _ => rfl }
  have fiddle_eq : f.fiddle = g.fiddle := by
    have line (a) := line_transfer (show f.ink a = g.ink a from rfl)
      (fun ha => (t ha).bridge)
    have h₁ : f.fiddle.anchor = g.fiddle.anchor := funext fun l => (line (l,0)).1
    have h₂ := funext fun a => (line a).2.1
    have h₃ := funext fun a => (line a).2.2
    change { f.fiddle with anchor := f.fiddle.anchor, dr := f.fiddle.dr, dy := f.fiddle.dy } = _
    rw [h₁,h₂,h₃]
    rfl
  have sk : f.skew = g.skew := by
    funext z a
    by_cases i : f.Filled a
    · exact (t i).skew z
    · rw [skew, skew, dark_slide i, dark_slide (g := g) i]
  have un : f.unskew = g.unskew := by
    funext z a
    by_cases i : f.Filled a
    · exact (t i).unskew z
    · rw [unskew, unskew, dark_slide i, dark_slide (g := g) i]
  have dr : f.drift = g.drift := by funext z a; rw [drift, drift, un]; rfl
  have ud : f.undrift = g.undrift := by funext z a; rw [undrift, undrift, dr]
  have w : f.fan = g.fan := by
    funext z a
    by_cases i : f.Filled a
    · exact (t i).fan z
    · rw [fan, fan, dark i, zero_smul, zero_smul]
  have pol : f.beam = g.beam := by
    funext z a
    by_cases i : f.Filled a
    · exact (t i).beam z
    · rw [beam, beam, dark i, zero_smul, zero_smul]
  change { f.wing with
    chart := chart, warp := f.fiddle.warp, leg := f.fiddle.leg,
    skew := f.skew, unskew := f.unskew, drift := f.drift, undrift := f.undrift,
    w := f.fan, pol := f.beam } = _
  rw [fiddle_eq, sk, un, dr, ud, w, pol]
  rfl

theorem affine (hf : Solo h r f) (hg : Solo k r' g)
    (he : g = { f with chart := g.chart, g := g.g, hit := g.hit })
    (hm : ∀ a, f.Filled a → Mirrors M x f g a a) :
    g.wing = { f.wing with chart := g.chart } :=
  (congrArg wing he).trans (rigid hf (by rwa [←he]) (by rwa [←he])).symm

end Shot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens
