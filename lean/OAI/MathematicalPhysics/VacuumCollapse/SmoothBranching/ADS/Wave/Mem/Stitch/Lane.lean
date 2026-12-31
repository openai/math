module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Danger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeAPI

/-!
# Lanes of the paired interaction

ADS hmem. Patch formulas. Here the fine and coarse sectors
are treated in parallel, with angular averaging normalized
to probability.

* `Lane`, with `value` (exact) and `center`.
* `Chart`: conditions on a chord to work on a given lane.
* Value estimates, approximation, price of helicity changes,
  analyticity along paths respecting angle or separation.
* `sheet`: the chord to use at two center angles.
* `Spool.cut_flip`, `Spool.cut_mirror`, `Voyage.cut_arc`:
  put together for the exact action. Locations aren't charged
  any additional prices for an angular sweep, even for
  grazing angles. For analyticity in pose we use a different
  sweep in different parts of the calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

open Hunt Edge

/-! ## Lanes -/

inductive Lane
| silk (f : Fabric)
| wool

namespace Lane
variable (k : Lane)

def form (r m : ℝ) : Form :=
  match k with
  | .silk f => fine f r m
  | .wool => coarse r m

def mass (ℓ : K) : K :=
  match k with
  | .silk _ => (fan ℓ)^2
  | .wool => fan ℓ

def weight (ℓ : K) (L M : Line) : K → K :=
  match k with
  | .silk _ => warning ℓ L M
  | .wool => fun _ => 1

def cost (ℓ : K) (c : Chord) := k.weight ℓ c.x.p.L c.y.p.L c.θ

def score (F : Form) (ℓ : K) (c : Chord) : KC :=
  k.mass ℓ • F (c.x.ket ℓ) (c.y.ket ℓ) (c.x.bra ℓ) (c.y.bra ℓ)

def value (r m : ℝ) := k.score (k.form r m)

/-- The `θ`-sensitive part of `value`. -/
def baseForm (r m : ℝ) : Form :=
  match k with
  | .silk .flat => diagBox
  | _ => k.form r m

def base (r m : ℝ) := k.score (k.baseForm r m)

def center (ℓ : K) (c : Chord) : KC :=
  match k with
  | .silk .flat => c.flatLead ℓ
  | .silk .through => c.throughLead ℓ
  | .wool => 0

def entry (r m : ℝ) (ℓ : K) (x : Fold) : KC :=
  cell (k.form r m) ℓ x.a.ket x.b.ket x.a.bra x.b.bra

theorem core [Rack] (r m : ℝ) : BoxCore (k.form r m) := by
  cases k with
  | silk _ => exact boxCore_fine ..
  | wool => exact boxCore_coarse ..

theorem base_core [Rack] (r m : ℝ) : BoxCore (k.baseForm r m) := by
  unfold baseForm
  split
  · exact diag_laws.core
  · exact core ..

end Lane

abbrev Fit (m : ℝ) (d : Dyad) := d.Good (smallW m) (bigW m)

/-- Ruling and angle chart for the two patch centers. -/
structure Zone (k : Lane) (m : ℝ) (L M : Line) (a b : K) : Prop where
  frame : L.frm = M.frm
  gutters : Gutters m L M
  guard : k = .wool → L = M ∧ a = b

structure Chart (k : Lane) (m : ℝ) (c : Chord) : Prop where
  left : Fit m c.x
  right : Fit m c.y
  zone : Zone k m c.x.p.L c.y.p.L c.x.p.α c.y.p.α

variable {k : Lane} {c : Chord}

theorem Chart.good (h : Chart k m c) : c.Good (smallW m) (bigW m) :=
  ⟨h.left,h.right,h.zone.frame⟩

theorem Chart.switch (h : Chart k m c) (i j : Fin 2) : Chart k m (c.switch i j) :=
  ⟨⟨h.left.mild,h.left.band_u,h.left.band_v,h.left.price_u,h.left.price_v⟩,
    ⟨h.right.mild,h.right.band_u,h.right.band_v,h.right.price_u,h.right.price_v⟩,
    h.zone⟩

/-- Amount occurring in `Edge.Law`. -/
abbrev toll (m : ℝ) := 10^29 * bigW m
abbrev tax (m : ℝ) := tick m 60

/-! ## Coarse chart -/

namespace Pair

def front (d : Dyad) : Arrow := ⟨d.p,d.i,d.u⟩
def back (d : Dyad) : Arrow := ⟨d.p,d.j,d.v⟩

theorem bunch (h : Chart .wool m c) :
    Bunch (front c.x) (front c.y) (back c.x) (back c.y) :=
  ⟨h.zone.guard rfl,⟨rfl,rfl⟩,h.zone.guard rfl⟩

end Pair

open Pair

namespace Spool
variable (l : Spool r m ℓ)
include l

variable {d : Dyad}

theorem front_paid (h : Fit m d) : Paid (bigW m) (front d) 1 :=
  ⟨⟨h.mild.mono (by price [l.active]),h.band_u⟩, by rw [one_smul]; exact h.price_u⟩

theorem back_paid (h : Fit m d) : Paid (bigW m) (back d) 1 :=
  ⟨⟨h.mild.mono (by price [l.active]),h.band_v⟩, by rw [one_smul]; exact h.price_v⟩

private theorem front_pull {x : K → Dyad} (h : Dyad.Motion x (toll m))
    (hx : ∀ t ∈ delta, Fit m (x t)) :
    Pull (bigW m) (fun t => front (x t)) :=
  ⟨fun _ ht => (l.front_paid (hx _ ht)).mild,
    move_mono h.move (by price [l.active]),h.arc_u,h.index_i⟩

private theorem back_pull {x : K → Dyad} (h : Dyad.Motion x (toll m))
    (hx : ∀ t ∈ delta, Fit m (x t)) :
    Pull (bigW m) (fun t => back (x t)) :=
  ⟨fun _ ht => (l.back_paid (hx _ ht)).mild,
    move_mono h.move (by price [l.active]),h.arc_v,h.index_j⟩

section

variable [Rack]

theorem ket_nice (h : Fit m d) : RadNice (d.ket ℓ) :=
  l.big (l.front_paid h).mild

theorem bra_nice (h : Fit m d) : RadNice (d.bra ℓ) :=
  l.big (l.back_paid h).mild

private theorem wool_price (h : Chart .wool m c) :
    Save r (3*r - tick m 39) (¬ c.Matched) (Lane.wool.value r m ℓ c) := by
  have g := l.rope_paid (bunch h) (l.front_paid h.left) (l.front_paid h.right)
    (l.back_paid h.left) (l.back_paid h.right)
  simp only [mul_one,one_smul] at g
  refine g.mono le_rfl (fun e => ?_)
  exact (not_and_or.mp e).imp_right Or.inl

omit l [Rack] in
private theorem as_rope (r m : ℝ) (ℓ : K) (c : Chord) :
    Lane.wool.value r m ℓ c = rope r m ℓ (front c.x) (front c.y) (back c.x) (back c.y) :=
  rfl

private theorem wool_arc {x : K → Chord} (h : ∀ t ∈ delta, Chart .wool m (x t))
    (g : Chord.Motion x (toll m)) :
    Arc (fun t => Lane.wool.value r m ℓ (x t)) := by
  simp only [as_rope]
  have a t ht := (h t ht).left
  have b t ht := (h t ht).right
  exact l.arc_rope (l.front_pull g.x a) (l.front_pull g.y b) (l.back_pull g.x a) (l.back_pull g.y b)
    (fun _ ht => ⟨bunch (h _ ht),rfl⟩) (.inr (fun _ _ => by
      simp only [front, back]
      simp only [sub_self]
      zprice []))

end

/-! ## Fine weights -/

theorem edge_pitch : EdgePitch r (smallW m) (bigW m) ℓ (knife r m) :=
  ⟨l.enlarge (by price [l.active]) (by price [l.active]),
    by price [l.active], by price [l.room,l.active], mon_pos _,
    (ExactPrice.mon _).price.mono (by price [l.active]),
    tick m 20, by price [l.active], (ExactPrice.mon _).low⟩

theorem law [EdgeTheory] : Law r (smallW m) (bigW m) ℓ (knife r m) :=
  l.edge_pitch.law

variable [Rack]

theorem weight_hot (k : Lane) (L M : Line) : Hot (k.weight ℓ L M) := by
  cases k with
  | silk f => exact l.danger_hot _
  | wool => exact Hot.one

theorem cost_low (k : Lane) (c : Chord) : Low 0 (k.cost ℓ c) :=
  (l.weight_hot k _ _).low _

abbrev fineCost (ℓ : K) (c : Chord) := danger ℓ c.root c.θ

private theorem through_gain (c : Chord) :
    Low m ((c.throughWeightLoss ℓ)⁻¹ * fineCost ℓ c) := by
  unfold fineCost Chord.throughWeightLoss
  zprice +sign [l.pos,l.active,(l.danger_hot c.root).low c.θ,
    danger_sin l.pos c.root c.θ,danger_cos l.pos c.root c.θ]

private theorem flat_gain [CLogTheory] (h : Chart k m c) :
    Low m ((c.flatWeight ℓ)⁻¹ * fineCost ℓ c) := by
  unfold fineCost Chord.flatWeight
  have d := (l.danger_hot c.root).low c.θ
  have s := danger_sin l.pos c.root c.θ
  split
  · zprice +sign [d,s,l.pos,l.active]
  next ho =>
    have e : Low m ((ℓ + |c.sep|) * danger ℓ c.root c.θ) :=
      warning_sep l.pos l.active.le (h.zone.gutters.resolve_left ho) _
    zprice +sign [d,s,e,l.pos,l.active]

omit [Rack] in
private theorem gain {w f : K} (g : Low m (w⁻¹ * f)) {p : ℝ} {u : KC}
    (h : Price (p - toll m) (w⁻¹ • u)) :
    Price (p - tax m) (f⁻¹ • u) := by
  zprice [g,h,l.active]

/-! ## The local calculation -/

variable [EdgeTheory]

theorem value_price (h : Chart k m c) :
    Price (-(tax m)) (k.value r m ℓ c) := by
  have d : -(tax m) ≤ -(toll m) := by price [l.active]
  match k with
  | .wool => exact (l.wool_price h).1.mono (by price [l.active,l.room])
  | .silk .flat => exact (l.law.flat_price h.good).mono d
  | .silk .through => exact (l.law.through_price h.good).mono d

theorem value_flip (h : Chart k m c) (e : ¬ c.Matched) :
    Price (4*r - tax m) (k.value r m ℓ c) := by
  match k with
  | .wool => exact ((l.wool_price h).2 e).mono (by price [l.active])
  | .silk .flat => exact (l.law.flat_mismatch h.good e).mono (by price [l.active,l.room])
  | .silk .through =>
    change Price _ (c.through ℓ)
    rw [l.law.through_mismatch h.good e]
    zprice []

theorem value_mirror [CLogTheory] (h : Chart k m c) (e : c.Matched)
    (hx : c.x.Centered) (hy : c.y.Centered) (i j : Fin 2) :
    Price (2*r - tax m) ((k.cost ℓ c)⁻¹ •
      (k.value r m ℓ (c.switch i j) - k.value r m ℓ c)) := by
  match k with
  | .wool =>
    simp only [Lane.cost,Lane.weight,inv_one,one_smul]
    exact ((l.wool_price (h.switch i j)).1.sub (l.wool_price h).1).mono
      (by price [l.active,l.room])
  | .silk .flat =>
    exact l.gain (l.flat_gain h) (l.law.flat_centered h.good e hx hy i j)
  | .silk .through =>
    change Price _ (_ • ((c.switch i j).through ℓ - c.through ℓ))
    rw [l.law.through_switch h.good e]
    zprice []

theorem value_error [CLogTheory] (h : Chart k m c) (e : c.Matched)
    (b : c.Opp → c.Cross (smallW m)) :
    Price (r - tax m) ((k.cost ℓ c)⁻¹ • (k.value r m ℓ c - k.center ℓ c)) := by
  match k with
  | .wool =>
    simp only [Lane.cost,Lane.weight,Lane.center,sub_zero,inv_one,one_smul]
    exact (l.wool_price h).1.mono (by price [l.active,l.room])
  | .silk .flat =>
    exact l.gain (l.flat_gain h) (l.law.flat_error h.good e b)
  | .silk .through =>
    exact l.gain (l.through_gain c) (l.law.through_error h.good e)

variable {x : K → Chord} (h : ∀ t ∈ delta, Chart k m (x t)) (g : Chord.Motion x (toll m))
include h g

theorem base_arc (d : ∀ t ∈ delta, (x t).θ = (x 0).θ) :
    Arc (fun t => k.base r m ℓ (x t)) := by
  match k with
  | .wool => exact l.wool_arc h g
  | .silk .flat => exact l.law.diag_arc g (fun _ ht => (h _ ht).good) d
  | .silk .through => exact l.law.through_arc g (fun _ ht => (h _ ht).good) d

omit [Rack] in
theorem remainder_arc (d : k = .silk .flat → Relative (toll m) (fun t => (x t).sep)) :
    Arc (fun t => k.value r m ℓ (x t) - k.base r m ℓ (x t)) := by
  match k with
  | .silk .flat =>
    exact l.law.mixPart_arc g (fun _ ht => (h _ ht).good)
      (fun _ ht => d rfl _ ht _ l.pos)
  | .silk .through | .wool =>
    simp only [Lane.base,Lane.baseForm,Lane.value,sub_self]
    exact .const _

theorem value_arc (d : ∀ t ∈ delta, (x t).θ = (x 0).θ)
    (hs : ∀ t ∈ delta, (x t).sep = (x 0).sep) :
    Arc (fun t => k.value r m ℓ (x t)) := by
  have c := l.remainder_arc h g fun _ t ht ε _ => by
    dsimp only; rw [hs t ht]; zprice []
  simpa only [sub_add_cancel] using c.add (l.base_arc h g d)

end Spool

/-! ## Tickets for paying for rescaled slots -/

abbrev Ticket := K × K
abbrev Bill := Ticket × Ticket

def due (b : Bill) : K := b.1.1*b.1.2*(b.2.1*b.2.2)

def tint (b : Ticket) (d : Dyad) : Dyad :=
  { d with u := b.1 • d.u, v := b.2 • d.v }

def color (b : Bill) (c : Chord) : Chord :=
  ⟨tint b.1 c.x, tint b.2 c.y⟩

theorem tint_one (d : Dyad) : tint 1 d = d := by
  simp [tint]

theorem color_one (c : Chord) : color 1 c = c := by
  simp [color,tint_one]

theorem tinted_centered {d : Dyad} (h : d.Centered) (b : Ticket) :
    (tint b d).Centered := by
  intro t y z
  simp only [tint, Pi.smul_apply,KC.smul_def,map_mul]
  rw [mul_mul_mul_comm, h t y z, mul_mul_mul_comm]

theorem Spool.value_color [Rack] (l : Spool r m ℓ)
    (h : Chart k m c) (b : Bill) :
    k.value r m ℓ (color b c) = due b • k.value r m ℓ c := by
  have e := l.dot_scale (k.core r m)
    (l.front_paid h.left).mild (l.front_paid h.right).mild
    (l.back_paid h.left).mild (l.back_paid h.right).mild
    b.1.1 b.2.1 b.1.2 b.2.2
  unfold Lane.value Lane.score
  rw [smul_comm (due b)]
  exact congrArg (k.mass ℓ • ·) e

def Booked (m : ℝ) (ℓ : K) (x : Wing) (α : K) (b : Ticket) : Prop :=
  Tender m ℓ x.u α b.1 ∧ Tender m ℓ x.v α b.2

/-! ## A wing at a center -/

def swatch (ℓ : K) (x : Wing) (f g : Taper) (α : K) : Dyad :=
  ⟨x.ket.post α,x.hel,x.hel',x.ket.tile ℓ α f,x.bra.tile ℓ α g⟩

section

variable {x : Wing} {α : K} {b : Ticket} {f g : Taper}

theorem swatch_centered (h : x.Mirror) :
    (swatch ℓ x f g α).Centered := by
  obtain ⟨s,e,a,b⟩ := h
  intro t y z
  simp only [swatch,Leaf.tile,Wing.ket,Wing.bra,a,b]
  rcases e with rfl|rfl
  · simp only [one_mul]
  · rw [neg_one_mul,neg_one_mul,mul_neg,mul_neg,map_neg,neg_mul_neg]

namespace Spool
variable (l : Spool r m ℓ)
include l

theorem booked_one (hx : x.Easy r m ℓ) :
    Booked m ℓ x α 1 :=
  ⟨l.tender_one hx.ketEasy.amp _,l.tender_one hx.braEasy.amp _⟩

theorem transverse_tile {w : Leaf} (hx : w.Mild r m ℓ) (f : Taper) (k : K) (t : K) :
    Band (smallW m) (fun y => k • w.tile ℓ α f (t,y)) := by
  have a : m ≤ smallW m := by price [l.active]
  simp only [KC.smul_def,Leaf.tile,← mul_assoc]
  exact (((hx.web.band _).mono a a).const_smul
    (KC.ofK k * f t * chirp ℓ w.g α t))

theorem tinted_cross (hx : x.Easy r m ℓ) (f g : Taper) (b : Ticket) :
    (tint b (swatch ℓ x f g α)).Cross (smallW m) :=
  ⟨l.transverse_tile hx.ketEasy.toMild f b.1,
    l.transverse_tile hx.braEasy.toMild g b.2⟩

theorem tinted_fit [Rack] (hx : x.Easy r m ℓ) (hf : Shade m f) (hg : Shade m g)
    (h : Booked m ℓ x α b) :
    Fit m (tint b (swatch ℓ x f g α)) :=
  have u := l.paid_dart hx.ketEasy.toMild hf h.1
  have v := l.paid_dart hx.braEasy.toMild hg h.2
  ⟨(hx.ketEasy.toMild.post α).mono (by price [l.active]),
    scale_band u.mild.2 _, scale_band v.mild.2 _, u.price,v.price⟩

end Spool

end

/-! ### Angle motion on a uniform wing -/

theorem chirp_const [RibbonTheory] (hl : ℓ ≠ 0) (a α t : K) :
    chirp ℓ (fun _ => a) α t = 1 := by
  rw [chirp_eq, lag, advance,
    (Ribbon.const (p := 0) a).primitive_sub, integralZ_const, boxZ_mass_k,
    add_sub_cancel_left, smul_eq_mul, mul_assoc, mul_div_cancel_left₀ _ hl, mul_comm t,
    sub_self, zero_div, KC.phase_zero]

def UniformHere (x : Wing) (a b : K) : Prop :=
  a = b ∨ x.Uniform

section

variable {x : Wing} {a b : K}

theorem UniformHere.eq (h : UniformHere x a b) :
    x.g a = x.g b ∧ x.u a = x.u b ∧ x.v a = x.v b := by
  rcases h with rfl|h
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨(h _).1.trans (h _).1.symm,(h _).2.1.trans (h _).2.1.symm,
      (h _).2.2.trans (h _).2.2.symm⟩

theorem UniformHere.freq (h : UniformHere x a b) :
    (x.ket.post a).f = (x.ket.post b).f :=
  congrArg (· / x.L.β) h.eq.1

theorem UniformHere.tile [RibbonTheory] (h : UniformHere x a b) (hl : ℓ ≠ 0)
    (f g : Taper) :
    x.ket.tile ℓ a f = x.ket.tile ℓ b f ∧
      x.bra.tile ℓ a g = x.bra.tile ℓ b g := by
  rcases h with rfl|h
  · exact ⟨rfl,rfl⟩
  · have e : x.g = fun _ => x.g 0 := funext fun t => (h t).1
    constructor <;> funext z <;> dsimp only [Leaf.tile,Wing.ket,Wing.bra] <;>
      rw [e,chirp_const hl,chirp_const hl]
    · rw [(h _).2.1,(h (b+_)).2.1]
    · rw [(h _).2.2,(h (b+_)).2.2]

end

theorem Oar.here {x : K → Wing} {a : K → K} (h : Oar m x a)
    {t : K} (ht : t ∈ delta) : UniformHere (x t) (a t) (a 0) :=
  h.fixed.imp (fun e => e t ht) (fun g => g t ht)

namespace Spool
variable [Rack] (l : Spool r m ℓ)
include l

variable {x : K → Wing} (hx : ∀ t ∈ delta, (x t).Easy r m ℓ)
    (g : Glides (glideCost m) (fun t => (x t).ket)) {a : K → K}
include hx g

theorem oar_post (h : Oar m x a) :
    Post.Move (fun t => (x t).ket.post (a t)) (tick m 70) := by
  have p := l.post_fixed (fun _ ht => (hx _ ht).ketEasy.toMild) g (a 0)
  refine ⟨⟨p.arc.1,h.arc,p.arc.2.2.congr fun _ ht => (h.here ht).freq.symm⟩,
    p.frm,p.time,p.radius,
    fun _ ht => (h.inc _ ht).high (by price [l.active]), ?_⟩
  intro t ht; rw [(h.here ht).freq]; exact p.freq t ht

theorem swatch_motion [RibbonTheory]
    (g' : Glides (glideCost m) (fun t => (x t).bra)) {f c : Taper}
    (hf : Shade m f) (hc : Shade m c) (h : Oar m x a) :
    Dyad.Motion (fun t => swatch ℓ (x t) f c (a t)) (toll m) :=
  have ak := l.arc_tile_fixed (fun _ ht => (hx _ ht).ketEasy.toMild) g (a 0) hf.band
  have ab := l.arc_tile_fixed (fun _ ht => (hx _ ht).braEasy.toMild) g' (a 0) hc.band
  ⟨move_mono (l.oar_post hx g h) (by price [l.active]),
    LeafPath.hel g.arc,LeafPath.hel g'.arc,
    ak.congr (fun _ ht => ((h.here ht).tile l.pos.ne' f c).1.symm),
    ab.congr (fun _ ht => ((h.here ht).tile l.pos.ne' f c).2.symm)⟩

end Spool

/-! ## Angle sweeps -/

structure Swirl (f : Spin → KC) : Prop where
  lifts : Lifts f
  left (β : K) : PeriodicAngle (fun α => f (α,β))
  right (α : K) : PeriodicAngle (fun β => f (α,β))

theorem Swirl.sub {f g : Spin → KC} (h : Swirl f) (h' : Swirl g) :
    Swirl (fun z => f z - g z) :=
  ⟨h.lifts.sub h'.lifts,fun β => (h.left β).sub (h'.left β),
    fun α => (h.right α).sub (h'.right α)⟩

section

variable [IntegrationTheory] [GenericTheory]

theorem Swirl.slide {f : Spin → KC} (h : Swirl f) (s : Spin) :
    avg (fun z => f (z+s)) = avg f := by
  let g := fun α => ∫ᶻ β, f (α,β) ∂circleZ
  have hg : Lifts g := LiftsOn.integralZ_finite (h.lifts.restrict _)
  have hp : PeriodicAngle g := fun α _ hn =>
    integralZ_congr' fun β _ => h.left β α hn
  refine Eq.trans (integralZ_congr' ?_) (circleZ_translate s.1 hp hg)
  intro α _
  exact circleZ_translate s.2 (h.right (α+s.1)) ((LiftsOn.pair (.const _) .id).post h.lifts)

theorem avg_arc {f : K → Spin → KC} (h : ∀ t ∈ delta, Lifts (f t))
    (ha : ∀ z, Arc (fun t => f t z)) :
    Arc (fun t => avg (f t)) :=
  arc_integralZ_finite
    (fun _ _ => arc_integralZ_finite (fun _ _ => ha _) (fun _ ht =>
      (LiftsOn.pair (.const _) .id).post (h _ ht)))
    (fun _ ht => .integralZ_finite ((h _ ht).restrict _))

theorem avg_steer {f : K → Spin → KC} (h : ∀ t ∈ delta, Swirl (f t))
    (s : K → Spin) (ha : ∀ z, Arc (fun t => f t (z+s t))) :
    Arc (fun t => avg (f t)) :=
  (avg_arc (fun _ ht => (LiftsOn.id.add (.const _)).post (h _ ht).lifts) ha).congr
    (fun _ ht => (h _ ht).slide _)

end

/-! ## Sheets -/

namespace Lane
variable (k : Lane)

def right : Spin → K :=
  match k with
  | .silk _ => Prod.snd
  | .wool => Prod.fst

theorem right_proj : k.right = Prod.fst ∨ k.right = Prod.snd := by
  cases k; exacts [.inr rfl,.inl rfl]

def pick (m : ℝ) : Taper :=
  match k with
  | .silk _ => thread
  | .wool => wide m

def Guard (x : Fold) : Prop :=
  k = .wool → x.a.L = x.b.L

/-- Chord of a paired patch. -/
def sheet (m : ℝ) (ℓ : K) (x : Fold) (z : Spin) : Chord :=
  ⟨swatch ℓ x.a thread (wide m) z.1,
    swatch ℓ x.b (k.pick m) (wide m) (k.right z)⟩

def Budget (m : ℝ) (ℓ : K) (x : Fold) (z : Spin) (b : Bill) : Prop :=
  Booked m ℓ x.a z.1 b.1 ∧ Booked m ℓ x.b (k.right z) b.2

def stake (m : ℝ) (ℓ : K) (x : Fold) : Stake :=
  fun z s => ∃ b, k.Budget m ℓ x z b ∧ s = due b

theorem sheet_cost (m : ℝ) (ℓ : K) (x : Fold) (z : Spin) :
    k.cost ℓ (k.sheet m ℓ x z) = k.weight ℓ x.a.L x.b.L (z.1-z.2) := by
  cases k <;> rfl

def patch (r m : ℝ) (ℓ : K) (x : Fold) (z : Spin) : KC :=
  k.value r m ℓ (k.sheet m ℓ x z)

end Lane

namespace Spool
variable [Rack] (l : Spool r m ℓ)
include l

theorem pick_shade (k : Lane) : Shade m (k.pick m) := by
  cases k; exacts [l.thin,l.broad]

variable {x : Fold} (hx : x.Easy r m ℓ)
include hx

omit [Rack] in
theorem budget_one (k : Lane) (z : Spin) : k.Budget m ℓ x z 1 :=
  ⟨l.booked_one hx.left,l.booked_one hx.right⟩

theorem sheet_loan (k : Lane) : Loan ℓ (x.Pinch r m) (k.stake m ℓ x) := by
  have a := l.loan hx.left.ketEasy.amp (.inl rfl)
  have b := l.loan hx.left.braEasy.amp (.inl rfl)
  have c := l.loan hx.right.ketEasy.amp k.right_proj
  have d := l.loan hx.right.braEasy.amp k.right_proj
  refine ((a.mul b).mul (c.mul d)).mono id ?_
  rintro z _ ⟨_,_,⟨s,t,hs,ht,rfl⟩,⟨u,v,hu,hv,rfl⟩,rfl⟩
  exact ⟨((s,t),(u,v)),⟨⟨hs,ht⟩,⟨hu,hv⟩⟩,rfl⟩

omit [Rack] in
theorem sheet_zone (e : k.Guard x) (z : Spin) :
    Zone k m x.a.L x.b.L z.1 (k.right z) :=
  ⟨hx.geometry.frame,
    (gutters hx.geometry hx.left.ketEasy.carrier.valid).mono l.active.le,
    fun g => ⟨e g,by subst k; rfl⟩⟩

theorem color_chart (e : k.Guard x) {z : Spin} {b : Bill} (h : k.Budget m ℓ x z b) :
    Chart k m (color b (k.sheet m ℓ x z)) :=
  ⟨l.tinted_fit hx.left l.thin l.broad h.1,
    l.tinted_fit hx.right (l.pick_shade k) l.broad h.2,
    l.sheet_zone hx e z⟩

theorem sheet_chart (e : k.Guard x) (z : Spin) :
    Chart k m (k.sheet m ℓ x z) :=
  by simpa only [color_one] using l.color_chart hx e (l.budget_one hx k z)

theorem sheet_eq (k : Lane) {F : Form} (g : BoxCore F) (z : Spin) :
    k.score F ℓ (k.sheet m ℓ x z) =
      k.mass ℓ • F (stripN ℓ x.a.ket z.1) (strip ℓ x.b.ket (k.pick m) (k.right z))
        (stripB m ℓ x.a.bra z.1) (stripB m ℓ x.b.bra (k.right z)) := by
  refine congrArg (k.mass ℓ • ·)
    (l.unstrip hx.left.ketEasy.toMild hx.right.ketEasy.toMild
      hx.left.braEasy.toMild hx.right.braEasy.toMild g
      l.thin (l.pick_shade k) l.broad l.broad ?_).symm
  dsimp only [Wing.ket,Wing.bra]
  rw [mul_comm (stamp ..),conj_stamp_mul_self,one_mul,mul_comm,conj_stamp_mul_self]

theorem sheet_swirl (k : Lane) {F : Form} (g : BoxCore F) :
    Swirl (fun z => k.score F ℓ (k.sheet m ℓ x z)) := by
  simp only [l.sheet_eq hx _ g,stripN,stripB]
  have a := hx.left.ketEasy.toMild
  have b := hx.right.ketEasy.toMild
  have c := hx.left.braEasy.toMild
  have d := hx.right.braEasy.toMild
  have pa := strip_periodic a l.pos.ne' thread
  have pb := strip_periodic b l.pos.ne' (k.pick m)
  have pc := strip_periodic c l.pos.ne' (wide m)
  have pd := strip_periodic d l.pos.ne' (wide m)
  have r : Lifts k.right := by
    rcases k.right_proj with e|e <;> rw [e]
    exacts [.fst .id,.snd .id]
  refine ⟨(LiftsOn.const _).smul (lifts_form g
    ((l.gang a l.thin.band _).comp (.fst .id) (Set.mapsTo_univ ..))
    ((l.gang b (l.pick_shade k).band _).comp r (Set.mapsTo_univ ..))
    ((l.gang c l.broad.band _).comp (.fst .id) (Set.mapsTo_univ ..))
    ((l.gang d l.broad.band _).comp r (Set.mapsTo_univ ..))),?_,?_⟩
  · intro β α n hn
    rcases k.right_proj with e|e <;> rw [e] <;> dsimp only
    · rw [pa α hn,pb α hn,pc α hn,pd α hn]
    · rw [pa α hn,pc α hn]
  · intro α β n hn
    rcases k.right_proj with e|e
    · rw [e]
    · rw [e]
      dsimp only; rw [pb β hn,pd β hn]

theorem patch_swirl (k : Lane) : Swirl (k.patch r m ℓ x) :=
  l.sheet_swirl hx k (k.core _ _)

theorem patch_avg (k : Lane) :
    avg (k.patch r m ℓ x) = k.entry r m ℓ x := by
  unfold Lane.patch Lane.value Lane.entry
  simp only [avg,l.sheet_eq hx _ (k.core _ _)]
  have a := hx.left.ketEasy.toMild
  have b := hx.right.ketEasy.toMild
  have c := hx.left.braEasy.toMild
  have d := hx.right.braEasy.toMild
  cases k with
  | silk f =>
    have e := l.fine_cell a b c d rfl rfl f
    simp only [sweep,integralZ_smul, smul_smul,← sq] at e
    simp only [integralZ_smul]; exact e.symm
  | wool =>
    have e := l.coarse_cell a b c d
      (twin_of_pair hx.geometry a.carrier.valid)
      (.inl rfl) (.inr rfl) (.inl rfl) (.inr rfl)
    simp only [Lane.right,circleZ_const,integralZ_smul]
    exact e.symm

theorem patch_void (h : ¬ k.Guard x) :
    k.entry r m ℓ x = 0 := by
  by_contra ne
  refine h ?_
  rintro rfl
  have a := hx.left.ketEasy.toMild
  exact (l.coarse_same a hx.right.ketEasy.toMild
    hx.left.braEasy.toMild hx.right.braEasy.toMild
    (twin_of_pair hx.geometry a.carrier.valid)
    (.inl rfl) (.inr rfl) (.inl rfl) (.inr rfl) ne).1.symm

end Spool

theorem cut_eq (r m : ℝ) (ℓ : K) (x : Fold) :
    x.cut .flat ℓ = (Lane.silk .flat).entry r m ℓ x + Lane.wool.entry r m ℓ x :=
  entry_split ..

/-! ## Helicity costs -/

theorem Save.zero {p : ℝ} {loc : Prop} : Save r p loc 0 :=
  ⟨by zprice [],fun _ => by zprice []⟩

private theorem aligned_easy {x : Fold} (h : x.Easy r m ℓ) (i j : Fin 2) :
    (x.aligned i j).Easy r m ℓ := by
  have easy {w : Leaf} (g : w.Easy r m ℓ) (n : Fin 2) :
      ({ w with hel := n } : Leaf).Easy r m ℓ :=
    ⟨⟨g.carrier,g.web⟩,g.amp⟩
  exact ⟨h.geometry,
    ⟨easy h.left.ketEasy i,easy h.left.braEasy i⟩,
    ⟨easy h.right.ketEasy j,easy h.right.braEasy j⟩⟩

namespace Spool
variable [Rack] [EdgeTheory] (l : Spool r m ℓ)
    {x : Fold} (hx : x.Easy r m ℓ)
include l hx

private theorem lane_flip (h : ¬ x.Match) (k : Lane) :
    Save r (4*r-tax m) (x.Pinch r m) (k.entry r m ℓ x) := by
  by_cases e : k.Guard x
  · rw [← l.patch_avg hx]
    refine (l.sheet_loan hx k).save l Hot.one (l.patch_swirl hx k).lifts ?_
    rintro z _ ⟨b,hb,rfl⟩
    rw [inv_one,one_smul,Lane.patch,← l.value_color (l.sheet_chart hx e z)]
    exact l.value_flip (l.color_chart hx e hb) h
  · rw [l.patch_void hx e]; exact .zero

theorem cut_flip (h : ¬ x.Match) (f : Fabric) :
    Save r (4*r-tax m) (x.Pinch r m) (x.cut f ℓ) := by
  cases f with
  | through => exact l.lane_flip hx h (.silk .through)
  | flat => rw [cut_eq r m]; exact (l.lane_flip hx h _).add (l.lane_flip hx h _)

variable [CLogTheory]
    (hm : x.Match) (a : x.a.Mirror) (d : x.b.Mirror) (i j : Fin 2)
include hm a d

private theorem lane_mirror (k : Lane) :
    Save r (2*r-tax m) (x.Pinch r m)
      (k.entry r m ℓ x - k.entry r m ℓ (x.aligned i j)) := by
  have hy := aligned_easy hx i j
  by_cases e : k.Guard x
  · rw [← l.patch_avg hx, ← l.patch_avg hy, ← avg_sub]
    refine (l.sheet_loan hx k).save l (l.weight_hot k x.a.L x.b.L)
      ((l.patch_swirl hx k).lifts.sub (l.patch_swirl hy k).lifts) ?_
    rintro z _ ⟨b,hb,rfl⟩
    rw [← k.sheet_cost m,smul_sub,Lane.patch,Lane.patch,
      ← l.value_color (l.sheet_chart hx e z),
      ← l.value_color (l.sheet_chart hy (k := k) e z),
      ← neg_sub (k.value ..),smul_neg]
    exact (l.value_mirror (l.color_chart hx e hb) hm
      (tinted_centered (swatch_centered a) _) (tinted_centered (swatch_centered d) _) i j).neg
  · rw [l.patch_void hx e,l.patch_void hy (k := k) e,sub_self]
    exact .zero

theorem cut_mirror (f : Fabric) :
    Save r (2*r-tax m) (x.Pinch r m)
      (x.cut f ℓ - (x.aligned i j).cut f ℓ) := by
  cases f with
  | through => exact l.lane_mirror hx hm a d i j (.silk .through)
  | flat =>
    rw [cut_eq r m,cut_eq r m,add_sub_add_comm]
    exact (l.lane_mirror hx hm a d i j _).add (l.lane_mirror hx hm a d i j _)

end Spool

/-! ## On a voyage -/

namespace Voyage
variable {x : K → Fold} (v : Voyage r m ℓ x)
include v

theorem guard_iff {t : K} (ht : t ∈ delta) : k.Guard (x t) ↔ k.Guard (x 0) :=
  imp_congr_right (fun _ => v.line ht)

variable [Rack] [RibbonTheory]

theorem sheet_motion {z : K → Spin}
    (a : Oar m (fun t => (x t).a) (fun t => (z t).1))
    (b : Oar m (fun t => (x t).b) (fun t => k.right (z t))) :
    Chord.Motion (fun t => k.sheet m ℓ (x t) (z t)) (toll m) :=
  ⟨v.spool.swatch_motion (fun _ ht => (v.easy _ ht).left)
    v.motion.aket v.motion.abra v.spool.thin v.spool.broad a,
   v.spool.swatch_motion (fun _ ht => (v.easy _ ht).right)
    v.motion.bket v.motion.bbra (v.spool.pick_shade k) v.spool.broad b⟩

variable [EdgeTheory] [CLogTheory]

private theorem lane_arc (k : Lane) : Arc (fun t => k.entry r m ℓ (x t)) := by
  by_cases e : k.Guard (x 0)
  case neg =>
    exact (Arc.const 0).congr fun _ ht =>
      (v.spool.patch_void (v.easy _ ht) ((v.guard_iff ht).not.mpr e)).symm
  let B := fun t z => k.base r m ℓ (k.sheet m ℓ (x t) z)
  let P := fun t => k.patch r m ℓ (x t)
  have c t ht := v.spool.sheet_chart (v.easy t ht) ((v.guard_iff ht).mpr e)
  have b t (ht : t ∈ delta) : Swirl (B t) :=
    v.spool.sheet_swirl (v.easy t ht) k (k.base_core ..)
  have bm (z : Spin) :=
    v.sheet_motion (k := k) (z := fun _ => z) (oar_const _) (oar_const _)
  have fb : Arc (fun t => avg (B t)) :=
    avg_arc (fun _ ht => (b _ ht).lifts) (fun z =>
      v.spool.base_arc (fun _ ht => c _ ht z) (bm z) (fun _ _ => rfl))
  suffices fr : Arc (fun t => avg (fun z => P t z - B t z)) from
    (fr.add fb).congr fun t ht => by
      dsimp only; rw [avg_sub,sub_add_cancel]
      exact v.spool.patch_avg (v.easy t ht) k
  have sr t (ht : t ∈ delta) : Swirl (fun z => P t z - B t z) :=
    (v.spool.patch_swirl (v.easy t ht) k).sub (b _ ht)
  by_cases f : k = .silk .flat
  · obtain ⟨s,course⟩ := v.course
    subst k
    exact avg_steer sr s fun z =>
      v.spool.remainder_arc (fun _ ht => c _ ht _)
        (v.sheet_motion (course z).left (course z).right)
        (fun _ t ht ε he => ((course z).root t ht ε he).mono (by price [v.spool.active]))
  · exact avg_arc (fun _ ht => (sr _ ht).lifts) fun z =>
      v.spool.remainder_arc (fun _ ht => c _ ht z) (bm z) (fun h => (f h).elim)

theorem cut_arc (f : Fabric) :
    Arc (fun t => (x t).cut f ℓ) := by
  cases f with
  | through => exact v.lane_arc (.silk .through)
  | flat =>
    simp only [cut_eq r m]
    exact (v.lane_arc _).add (v.lane_arc _)

end Voyage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
