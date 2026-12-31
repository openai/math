module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Fiddle.Primitives
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs.Match
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs.Procure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Hammock.API

/-!
# Inverse sheets and chart completion

For a coil (ADS dann) we tag inverse branches to use a hammock
completion. At any lit coordinate we can slide the longitude
by a turn count to reach a tag; on each tag we use the full
chord chart for conditioning and uniqueness. We also verify growth
for recovering the inverses.

Here also the tuning laws for a spindle after making this completion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide DSL

open Relay Relay.Hammock
namespace Shop

section
variable {R : Type} [Field R] [Pulse R] (s : Shop R)

/-- Scratch parameter for recovery of tagged preimages. -/
def dust := s.ℓ ^ 20001 / (1 + s.ribbon.first ^ 2)

def seatWindow (e : Bool) : Window R where
  pos := s.pos e
  tag := s.tag
  origin := 0
  tau := s.dust

end

variable [Zoom] {s : Shop K} {j : Case} {y : K} {a b : Coord K} {l : Launch K}

/-! ## Sheet tags -/

lemma tag_box (s : Shop K) (i a) : UnitI (s.tag i a) :=
  box_mul (s.door_box a) (box_fill _ _ fun _ => box_mul (gate.box _) (gate.box _))

lemma select (x : K) : ∃ n i, IntK n ∧ |(x + n - hub i) * 4| ≤ 1 := by
  obtain ⟨n, hn, f, g⟩ := IntK.exists_floor (x + 1 / 4)
  rcases le_or_gt (x + -n) (1 / 4) with d|d
  · refine ⟨-n, 0, hn.neg, ?_⟩
    rw [hub, ite_eq_left rfl, abs_le]
    constructor <;> linarith only [d, f]
  · refine ⟨-n, 1, hn.neg, ?_⟩
    rw [hub, ite_eq_right (by decide), abs_le]
    constructor <;> linarith only [d, g]

lemma solo {x y q : K} (hx : |x - q| < 1 / 2) (hy : |y - q| < 1 / 2)
    (d : IntK (y - x)) : y - x = 0 := by
  rcases lt_trichotomy (y - x) 0 with e|e|e
  · linarith only [d.add_one_le .zero e, abs_lt.mp hx, abs_lt.mp hy]
  · exact e
  · linarith only [IntK.zero.add_one_le d e, abs_lt.mp hx, abs_lt.mp hy]

namespace Order
variable (h : s.Order)
include h

lemma launch (hy : s.Center y) (g : s.Pure y l) :
    (s.chord y).pos (l, 0) = (s.chord y).vertex y s.d.χ l :=
  (h.safe hy).launch (h.pattern.labels g)

lemma shift (hy : s.Center y) (l t z) :
    s.angle y (l + (s.chord y).shift t z) - s.angle y l =
      z * s.b.pocketUnit / 3 / s.circle := by
  rw [angle, angle, ← sub_div, ← sub_div, ← sub_mul, ← sub_div, Pi.add_apply,
    add_sub_cancel_left]
  change (s.chord y).bz * z / _ * _ / _ / _ = _
  rw [mul_div_cancel_left₀ _ (bz_pos (h.safe hy)).ne']

lemma shift_select (hy : s.Center y) (l) : ∃ z i, Turn (z * s.b.pocketUnit / 3) ∧
    gate ((s.angle y (l + (s.chord y).shift 0 z) - hub i) * 4) = 1 := by
  obtain ⟨n, i, hn, g⟩ := select (s.angle y l)
  let z := n * s.circle * 3 / s.b.pocketUnit
  have e : z * s.b.pocketUnit / 3 / s.circle = n := by
    unfold z
    rw [div_mul_cancel₀ _ h.regular.pocketUnit_pos.ne',
      mul_div_cancel_right₀ _ (by norm_num), mul_div_cancel_right₀ _ h.pos_circle.ne']
  refine ⟨z, i, ?_, gate.one ?_⟩
  · rwa [Turn, ← h.circle, e]
  · rwa [← sub_add_cancel (s.angle y _) (s.angle y l), h.shift hy, e, add_comm n]

end Order

namespace Prep
variable (h : s.Prep j) [Jump]
include h

lemma narrow (hy : s.Center y) (hl : s.Pure y a.1) (d : s.door a ≠ 0) :
    Narrow (s.coil j) y a := by
  have t := h.door_small d
  have w : s.Wavy y a :=
    ⟨hl, show Price s.fee a.2 by zprice +sign [t, h.ord.price_ℓ]⟩
  refine ⟨hy, w, ?_⟩
  obtain ⟨u, hu, e⟩ := (h.ord.safe hy).sec (a := (a.1, 0)) ⟨hl, .zero⟩ w rfl
  simp only [Chord.Y, h.ord.launch hy hl, sub_zero] at e
  let k := s.pat.start y s.k 3
  change (s.chord y).pos a 3 - y - k * a.2 = u * a.2 at e
  have uu : |u| < 1 := by zprice +sign [hu, h.ord.pattern.buffer_pos]
  have kk : k ∈ Set.Icc 0.99 1.01 := (h.rise hy).speed
  have v : |u + k| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith only [kk.1, kk.2, abs_lt.mp uu]
  change |(s.chord y).pos a 3 - y| ≤ 100 * s.ℓ
  rw [sub_eq_iff_eq_add.mp e, ← add_mul, abs_mul]
  exact (mul_le_mul v t.le (abs_nonneg _) (by norm_num)).trans
    (by linarith only [h.ord.pos_ℓ])

lemma tag_info {i} (d : 1 / 10 < s.tag i a) :
    ∃ y, Narrow (s.coil j) y a ∧ |s.angle y a.1 - hub i| < 1 / 2 := by
  have e := lt_trans (by norm_num : (0 : K) < 1 / 10) d
  rw [tag] at e
  obtain ⟨y, hy, g⟩ := lit_fill h.ord.cam (pos_of_mul_pos_right e (s.door_box _).1)
  have b := gate.small (left_ne_zero_of_mul g.ne')
  have t := gate.short (right_ne_zero_of_mul g.ne')
  have p : Price 0 (s.highMark y a.1) := by zprice [b]
  refine ⟨y, h.narrow hy (pure_of_price_crest (h.ord.safe hy) h.ord.pattern p)
    (left_ne_zero_of_mul e.ne'), ?_⟩
  rw [abs_mul, abs_of_pos (by norm_num : (0 : K)<4)] at t
  linarith only [t]

lemma tagged (d : (s.seatWindow j.e).Tagged a) :
    ∃ y, Narrow (s.coil j) y a ∧ Price 0 (s.angle y a.1) := by
  obtain ⟨i, d⟩ := d
  obtain ⟨y, g, f⟩ := h.tag_info d
  have p : Price 0 (hub i : K) := by rw [hub]; split <;> zprice []
  exact ⟨y, g, by zprice +sign [p, f]⟩

lemma tag_full (hy : s.Center y) (ha : s.Wavy y a) (d : 0 < s.light j.t a) {i}
    (e : gate ((s.angle y a.1 - hub i) * 4) = 1) : s.tag i a = 1 := by
  rw [h.light_eq hy ha] at d
  rw [h.ord.tag_eq hy ha.1, e, h.door_one (lit_size (h.rise hy) h.taper ha d).2,
    one_mul, mul_one]
  have g := Signals.heights_of_light h.taper d
  apply gate.one
  rw [abs_le]
  constructor <;> linarith only [g.1, g.2, (Signals.C_range s.roof).1]

variable [ArcTheory]

lemma cover (d : 0 < s.light j.t a) :
    ∃ b i, s.pos j.e a = s.pos j.e b ∧ 9 / 10 ≤ s.tag i b := by
  obtain ⟨y, hy, w⟩ := h.wavy_light d
  obtain ⟨z, i, t, e⟩ := h.ord.shift_select hy a.1
  have k := (h.shell.turn t).forward hy w
  refine ⟨_, i, (k.pos.trans (Rotate.Iso.pos_ident _)).symm, ?_⟩
  rw [h.tag_full hy k.wb (k.long.light.trans_gt d) (by rw [k.fst]; exact e)]
  norm_num

variable [Scanner]

lemma unique (i) (d : 1 / 10 < s.tag i a) (f : 1 / 10 < s.tag i b)
    (e : s.pos j.e a = s.pos j.e b) : a = b := by
  obtain ⟨y, ha, xa⟩ := h.tag_info d
  obtain ⟨y', hb, xb⟩ := h.tag_info f
  obtain ⟨rfl, z, t, k⟩ := h.shell.both ha hb e.symm
  have eq : s.angle y b.1 - s.angle y a.1 = z * s.b.pocketUnit / 3 / s.circle := by
    rw [k.fst]; exact h.ord.shift ha.center ..
  have v := solo xa xb (by rw [eq, h.ord.circle]; exact t)
  rw [eq, div_eq_iff h.ord.pos_circle.ne', zero_mul, div_eq_iff (by norm_num), zero_mul,
    mul_eq_zero] at v
  have ez := v.resolve_right h.ord.regular.pocketUnit_pos.ne'
  subst z
  have m : ((s.coil j).chord y).shift 0 0 = 0 := by
    simp only [Chord.shift, mul_zero, add_zero]
    ext r; fin_cases r <;> rfl
  rw [k.step, Chord.slide, m, add_zero]

lemma coat : CoatChart (s.seatWindow j.e) (s.light j.t) where
  bound := s.light_box j.t
  cover := h.cover
  agree e d f := by
    obtain ⟨_, ha⟩ := h.shell.narrow d
    obtain ⟨_, hb⟩ := f.elim h.shell.narrow (fun t => (h.tagged t).imp (fun _ => And.left))
    obtain ⟨_, _, _, k⟩ := h.shell.both hb ha e
    exact k.long.light
  deck d f e := by
    obtain ⟨_, _, _, k⟩ := h.shell.twins ⟨d, f, e⟩
    refine ⟨k.snd, fun u => (k.tick u).long.light, ?_, ?_⟩
    · intro u hu
      exact ((k.tick u).short (hu.trans_eq (k.tick u).long.light)).pos.trans
        (Rotate.Iso.pos_ident _)
    · funext u
      have g := k.vel u
      rw [Rotate.Iso.m_ident, Matrix.one_mulVec] at g
      exact g

end Prep

/-! ## Growth -/

namespace Order
variable (h : s.Order)
include h

lemma dust_pos : 0 < s.dust :=
  div_pos (pow_pos h.pos_ℓ _) (by positivity)

lemma dust_high : High (10 ^ 4 * (2 * s.fee)) s.dust := by
  unfold dust
  zprice +sign [h.price_ℓ, h.fees, sq_nonneg s.ribbon.first]

lemma dust_first : Price 0 (s.dust * s.ribbon.first) := by
  have b : |s.ribbon.first| ≤ 1 + s.ribbon.first ^ 2 := by
    rw [abs_le]; constructor <;>
      nlinarith only [sq_nonneg (s.ribbon.first + 1 / 2), sq_nonneg (s.ribbon.first - 1 / 2)]
  unfold dust
  rw [div_mul_eq_mul_div, mul_div_assoc]
  zprice +sign [b, sq_nonneg s.ribbon.first, h.price_ℓ, h.fees]

lemma ribbon (hy : s.Center y) : Price (-s.cost) (y - s.ribbon.first) := by
  obtain ⟨v, _, hv, hv', rfl⟩ := hy
  have p : 0 < s.ribbon.step :=
    lt_of_lt_of_le (mul_pos (by norm_num) h.pos_ℓ) h.thread.ribbon.spacing
  have e : v * s.ribbon.step ≤ s.b.a * (2 * K.pi) :=
    (mul_le_mul_of_nonneg_right hv'.le p.le).trans h.thread.ribbon.count_le
  rw [add_sub_cancel_left]
  zprice +sign [hv, p, e, h.regular.a.val]

lemma meridian {p} (hp : p ≤ -s.cost) (fst : Price p s.ribbon.first)
    (hy : s.Center y) (d : s.Pure y l) : Price p (l 2) := by
  have q : Price (2 * s.fee) (l 2 - y) := d
  zprice [hp, fst, h.ribbon hy, q, h.fees]

lemma longitude (hy : s.Center y) (d : Price 0 (s.angle y l)) :
    Price (-(2 * s.cost)) (l 1) := by
  unfold angle at d
  zprice [d, pos_low (unit_pos h.regular), h.price_circle, bz_price (h.safe hy)]

lemma climb [ArcTheory] (hy : s.Center y) (d : s.Wavy y a) :
    High 0 ((s.chord y).pos a - (s.chord y).vertex y s.d.χ a.1) := by
  have w : s.Wavy y (a.1, 0) := ⟨d.1, .zero⟩
  have v : High s.pat.broad (a - (a.1, (0 : K))) :=
    (show High _ (a.1 - a.1) by rw [sub_self]; exact .zero).pair
      (show High _ (a.2 - 0) by rw [sub_zero]; exact d.2.high h.pattern.broad_lt_fee)
  rw [← h.launch hy d.1]
  exact (pos_diff (h.safe hy) (h.pattern.window w) v le_rfl).mono h.pattern.broad_pos.le

lemma correction [MeridianTheory] (hy : s.Center y) (d : s.Pure y l)
    (ang : Price 0 (s.angle y l)) :
    Price (-(2 * s.cost)) ((s.chord y).vertex y s.d.χ l 0 - l 0) := by
  have g := h.safe hy
  have c : Price (2 * s.fee) ((s.chord y).crest y l) := by
    rw [Chord.crest]
    zprice [show Price (2 * s.fee) (l 2 - y) from d, bx_price g]
  obtain ⟨q, t⟩ := PorchLight.angles h.pattern h.thread g
  simp only [Chord.vertex, Matrix.cons_val_zero]
  simp only [sub_right_comm _ _ (l 0), sub_self]
  zprice +sign [c, q, t, h.longitude hy ang, bz_price g, g.by_sm, h.fees, h.price_χ]

lemma growth_price [ArcTheory] [MeridianTheory] (e : Bool) (hy : s.Center y)
    (d : s.Wavy y a) (ang : Price 0 (s.angle y a.1)) {p} (hp : p ≤ -s.cost)
    (fst : Price p s.ribbon.first) (x : Price p (s.pos e a)) :
    Price (p - 2 * s.cost) a := by
  have t := x.apply 0
  rw [h.pos_eq e hy d, land_time h.regular (h.band ((h.safe hy).region
    (h.pattern.window d)))] at t
  constructor
  · intro j; fin_cases j
    · have u : ExactPrice 0 (sign e) := by rw [sign]; split <;> zprice []
      have k : High 0 ((s.chord y).pos a 0 - (s.chord y).vertex y s.d.χ a.1 0) :=
        (h.climb hy d).apply 0
      change Price _ (a.1 0)
      zprice [k, t, u, h.correction hy d.1 ang, pos_low (unit_pos h.regular),
        red_price h.regular, hp, h.fees]
    · exact (h.longitude hy ang).mono (by price [hp, h.fees])
    · exact (h.meridian hp fst hy d.1).mono (by price [h.fees])
  · exact (show Price s.fee a.2 from d.2).mono (by price [hp, h.fees])

end Order

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

lemma size_spec {x : A} {t} :
    Cart.size x ≤ t ↔ 0 ≤ t ∧ ∀ i, |Cart.coord x i| ≤ t := by
  simp [Cart.size, Finset.sup'_le_iff, Option.forall]

lemma size_bounds (x : A) : 0 ≤ Cart.size x ∧ ∀ i, |Cart.coord x i| ≤ Cart.size x :=
  size_spec.mp le_rfl

lemma price_of_size {x : A} {p} (h : Price p (Cart.size x)) : Price p x :=
  Cart.price_iff.mpr (fun i => by zprice +sign [h, (size_bounds x).2 i])

end

lemma Order.growth [ArcTheory] [MeridianTheory] (h : s.Order)
    (e : Bool) (hy : s.Center y) (d : s.Wavy y a) (ang : Price 0 (s.angle y a.1)) :
    Cart.size a ≤ (1 + Cart.size (s.pos e a) + s.dust⁻¹) ^ 2 := by
  have t := (size_bounds (s.pos e a)).1
  have g := h.dust_pos
  have u : 0 < 1 + Cart.size (s.pos e a) + s.dust⁻¹ := by positivity
  obtain ⟨p, f⟩ := exists_exact u.ne'
  have k : Price p s.dust⁻¹ := by zprice +sign [f, t, g]
  have hp : p < -(2 * s.cost) := by zprice [h.dust_high, k, h.fees, g.ne']
  have q := h.growth_price e hy d ang (p := p)
    (by price [hp, h.fees]) (by zprice [k, h.dust_first, g.ne'])
    (price_of_size (by zprice +sign [f, t, g]))
  exact size_spec.mpr ⟨sq_nonneg _, fun i => by zprice +sign [Cart.price_iff.mp q i, f, hp, u]⟩

/-! ## Charter -/

def office (s : Shop K) (t : Taper K) (e : Bool) : Chart K :=
  hammock.chart (s.seatWindow e) (s.light t)

def officeRaw (s : Shop ℝ) (t : Taper ℝ) (e : Bool) : Chart ℝ :=
  Hammock.renderer.chart (s.seatWindow e) (s.light t)

def Outside (x : K4) := ¬ Price 0 (x 1) ∨ ¬ Price 0 (x 2)

lemma Order.outside (h : s.Order) {x : K4} (d : Outside x) : x ∉ s.b.tube := by
  intro m
  have f := (h.regular.locus m).1
  rw [AxK.cylrad] at f
  exact not_and_or.mpr d (by zprice +sign [f])

namespace Prep
variable (h : s.Prep j)
include h

lemma out [Jump] {x} (d : Outside x) (tag : (s.seatWindow j.e).Tagged a)
    (m : (s.seatWindow j.e).pos a = x) : False := by
  obtain ⟨_, n, _⟩ := h.tagged tag
  apply h.ord.outside d
  rw [← m]
  change s.pos j.e a ∈ _
  rw [h.ord.pos_eq _ n.center n.wavy]
  exact land_tube h.ord.regular
    (h.ord.band ((h.ord.safe n.center).region (h.ord.pattern.window n.wavy))) _

variable [ArcTheory] [ElemTheory] [Jump] [PocketTheory] {p : ℝ}
variable {ρ : Type} [Finite ρ]

omit h [ElemTheory] [Jump] [PocketTheory] in
lemma clear_any (w : Window K) (v : ρ → K) (g : HolAt w.pos a)
    (jac : Price (-p) (jac4 w.pos a)) (det : Low p (w.jac a).det) :
    Window.Clear p (fun _ => w) v a where
  jac := det
  rate {u} hu := by
    rw [Current.viewed (z := (v, a)) g u, dif_vec g]
    zprice [jac, vec_price hu.snd]

lemma clear (v : ρ → K) (hp : 32 * s.cost ≤ p) (d : (s.coil j).Wavy a) :
    Window.Clear p (fun _ => s.seatWindow j.e) v a := by
  obtain ⟨y, hy, e⟩ := d
  exact clear_any (s.seatWindow j.e) v (hol_u h.pos a)
    ((h.shell.jac_price hy e).mono (show -p ≤ -(2 * s.cost) by price [hp, h.ord.fees]))
    ((h.shell.jac_det h.ord.det hy e).mono hp)

lemma tag_clear {v : ρ → K} (hp : 32 * s.cost ≤ p) (t : (s.seatWindow j.e).Tagged a) :
    Window.Clear p (fun _ => s.seatWindow j.e) v a :=
  let ⟨_, n, _⟩ := h.tagged t
  h.clear v hp ⟨_, n.center, n.wavy⟩

variable [Scanner] [MeridianTheory]

lemma window :
    Window.Quality (2 * s.fee) (fun _ : ρ → K => s.seatWindow j.e) where
  nonneg := by price [h.ord.fees]
  pos := add_view (mono_u h.pos h.ord.t2.le)
  tag i := by
    obtain ⟨_, _, _, g, _⟩ := h.raw
    exact (g.tag_form i).snap
  origin := .const 0
  tau := .const s.dust
  tau_pos _ := h.ord.dust_pos
  tau_high _ := h.ord.dust_high
  dye _ := s.tag_box
  unique _ i := h.unique i
  clear := h.tag_clear (by price [h.ord.fees])
  growth t := by
    obtain ⟨_, n, d⟩ := h.tagged t
    dsimp only [seatWindow]
    rw [sub_zero]
    exact h.ord.growth j.e n.center n.wavy d

variable [Hammock.Theory]

lemma works :
    WindowWorks hammock.toMechanism Hammock.renderer (2 * s.fee)
      (fun _ : ρ → K => s.seatWindow j.e) :=
  Hammock.valid.window h.window

lemma snap : WindowOK hammock.toMechanism Hammock.renderer (s.seatWindow j.e) :=
  (h.works (ρ := Unit)).snap 0

lemma office_legal : (s.office j.t j.e).Legal :=
  h.snap.chart h.coat

lemma office_quality (d : s.Clear j.t p) :
    Chart.Quality p (1000 * s.cost) (fun _ : ρ → K => s.office j.t j.e) :=
  h.works.sharp (e := 32 * s.cost) (by price [h.ord.fees]) (by price [h.ord.fees])
    (fun t => h.tag_clear le_rfl t) (by price [Clear.fee d, h.ord.fees])
    (add_view (mono_u (h.light d) (by price [h.ord.fees]))) (fun _ => h.coat)
    (by price [h.ord.fees])
    (fun lit => h.clear _ (by price [h.ord.fees]) (h.wavy_light lit))

lemma support {x} (d : Outside x) :
    (s.office j.t j.e).pad x = 0 ∧
    ∀ i, (s.office j.t j.e).back i x = 0 ∧ (s.office j.t j.e).share i x = 0 := by
  constructor
  · have law := h.snap.push h.coat.toCoats
    refine ((law.bound x).1.eq_or_lt.resolve_right fun lt => ?_).symm
    obtain ⟨_, m, t, _⟩ := law.witness lt
    exact h.out d t m
  · intro i
    constructor
    · by_contra e
      obtain ⟨_, t, m⟩ := h.snap.support e
      exact h.out d t m
    · exact ((h.snap.share i x).1.eq_or_lt.resolve_right fun lt =>
        h.out d (h.snap.tagged lt) (h.snap.pos_back lt)).symm

variable {r : Hy (Shop ℝ)} {rawY : K → Hy ℝ}

lemma office_render (g : s.Sound r rawY) {t : Hy (Taper ℝ)} (rt : j.t.Renders t) :
    (s.office j.t j.e).Renders (r.officeRaw t j.e) := by
  obtain ⟨_, d⟩ := clear_exists h.taper
  refine h.snap.renders ?_ (g.light_form d rt).models
  exact {
    pos := (g.pos_form j.e).models
    tag := fun i => (g.tag_form i).models
    origin := .zero
    tau := (g.link.ℓ.pow _).div (.add .one (g.link.thread.ribbon.first.pow 2)) (by positivity) }

end Prep

/-! ## Tuning -/

namespace Current
variable (h : s.Current)
include h

lemma crisp (l) : UniformZ 0 (fun y => s.warp.g (l, y)) ∧ UniformZ 0 (fun y => s.leg (l, y)) := by
  refine ⟨cheap l h.u_g.lifts (fun {y} d =>
    h.a_g (z := fun t => (l, y t)) le_rfl (.const _) d), cheap l h.u_leg.lifts ?_⟩
  intro y d
  have v := h.ord.visit_sl (z := fun t => (l, y t)) (.const _) d
  exact (arc_u h.leg (v.mono (by price [h.ord.fees]))).linear (splitBy (s.d.χ ^ 2))

lemma sensitive [ArcTheory] (a) :
    0 < difZ s.warp.g a (0, 1) ∧ ExactPrice 0 (difZ s.warp.g a (0, 1)) := by
  let b := s.fiddle.warp.unbend (s.Sl a)
  have e : s.fiddle.warp.bend b = s.Sl a :=
    Prod.ext rfl (h.lawful.slope_aff (s.Sl a).1 (s.Sl a).2)
  rw [h.g_der, ← e, h.rich.ratio]
  have g := h.ord.speeds b
  exact ⟨div_pos g.dy_pos g.dr_pos, g.ratio, g.ratio_low⟩

end Current

open Stave
namespace Prep
variable (h : s.Prep j) [ArcTheory] [ElemTheory] [Jump]
include h

lemma fine : (s.coil j).Fine where
  slope := h.current.fine_slope
  g := h.current.fine_g
  plus := h.current.fine_plus
  minus := h.current.fine_minus
  light := h.cheap_light
  crisp := h.current.crisp
  g_price := h.current.price_g
  leg_price := h.current.price_leg
  joint := ⟨h.current.u_g, h.current.u_leg⟩
  sensitive := h.current.sensitive
  g_sec := h.current.g_sec
  slope_sec := h.current.slope_sec

variable [Scanner] [PocketTheory]

lemma legal (hc : (s.chart j).Legal) {r g} (hr : (s.coil j).Fits r)
    (hg : ∀ x, Bright ((s.chart j).pad x) → g x = (s.coil j).model x) :
    (s.wng j).Legal r g := by
  have e : -r.b ≤ -s.slack := by price [Clear.fee hr.fee, h.ord.fees]
  refine {
    chart := hc
    warp := h.current.legal h.shell.soundDeck
    g_price := fun l _ d => (h.current.price_g l d).mono e
    leg_price := fun l _ d => (h.current.price_leg l d).mono e
    dif_leg := h.current.leg_der
    aperture := h.aperture hr
    diagram := diagram hr
    periods := s.periods j
    plain := fun _ => s.plain j
    deck := h.shell.deck hr (h.visible hr)
    pose := fun _ b => (h.poses hr hc hg b).1 _
    calibration := fun b => (h.poses hr hc hg b).2
    mesh := ?_
    dif_offset := ?_ }
  · intro a b
    obtain ⟨_, hy, w⟩ := h.wavy_light (bright_pos b)
    exact h.mesh hr ⟨_, hy, w.1⟩
  · intro a _ z
    change Price _ (difZ (fun _ => s.u a.1) z 1)
    rw [difZ_const]
    exact .zero

variable [Hammock.Theory] [MeridianTheory]

lemma tuned (e : s.chart j = s.office j.t j.e) : (s.coil j).Tuned := by
  have hc := e.symm ▸ h.office_legal
  have q {p} (d : (s.coil j).Clear p) (ρ : Type) [Finite ρ] :
      Chart.Quality p (1000 * s.cost) (fun _ : ρ → K => s.chart j) :=
    e.symm ▸ h.office_quality d
  refine {
    chart_legal := hc
    support := ?_
    warp_legal := h.current.legal h.shell.soundDeck
    first := rfl
    step := rfl
    legal := h.legal hc
    quality := fun hr ρ _ => h.quality h.lit h.shell.soundDeck hr (q hr.fee ρ)
    chart := q
    displays := h.displays
    fine := h.fine
    __ := h.shell }
  have f : (s.coil j).wing.chart = _ := e
  rw [f]
  exact fun _ d => h.support d

end Prep

/-! ## Winding -/

def setting (s : Shop K) (t : Taper K) (e : Bool) : Case :=
  ⟨t, e, s.office t e⟩

def joint (s : Shop K) : JointCoil s.pat s.toThread where
  spindle t e := s.spindle (s.wng (s.setting t e))
  chord := s.chord

def spool (m : Fiddle.Renderer) (r : Shop ℝ) (t : Taper ℝ) (e : Bool) :=
  r.spindle (r.wingRaw m t (r.officeRaw t e))

namespace Sound
variable {r : Hy (Shop ℝ)} {rawY : K → Hy ℝ} (h : s.Sound r rawY)
include h

lemma prep (hc : s.Current) {t : Taper K} (ht : t.Good s.pat) (e : Bool) :
    s.Prep (s.setting t e) :=
  ⟨hc, ht, r, rawY, ⟨rep t.lo, rep t.hi⟩, h, .rep _, .rep _⟩

variable [ArcTheory] [ElemTheory] [Jump] [Scanner] [PocketTheory] [MeridianTheory]
  [Hammock.Theory]

lemma tuned (hc : s.Current) : s.joint.Tuned where
  tune ht e := (h.prep hc ht e).tuned rfl
  partners _ _ e e' := s.partners (s.setting _ e) (s.setting _ e')

lemma spun (hc : s.Current) {m : Fiddle.Renderer} (hm : m.Valid)
    {t : Taper K} {u : Hy (Taper ℝ)} (ht : t.Good s.pat) (tu : t.Renders u) (e : Bool) :
    (s.joint.spindle t e).Renders (spool m r u e) := by
  have g : Plays s r m := hm.valid h.quality (v := 0) h.fiddle_render
  obtain ⟨_, d⟩ := clear_exists ht
  exact h.render g d tu ((h.prep hc ht e).office_render h tu)

end Sound
end Shop

lemma Shop.Sound.current [Zoom] [ArcTheory] [ElemTheory] [IntegrationTheory]
    {s : Shop K} {r y} (h : s.Sound r y) : s.Current where
  ord := h.ord
  good := h.quality.toGood (by norm_num)
  lag_slope a := (h.quality.r_sub 0 a).mono (by norm_num)
  lag_aff a := (h.quality.aff_sub 0 a).mono (by norm_num)
  lag_g a := (h.quality.g_sub 0 a).mono (by norm_num)
  lifts_sw := ⟨r.sw, fun _ _ _ hl => h.sw_read hl⟩

theorem makeStubs [ArcTheory] [ElemTheory] [IntegrationTheory]
    [Fiddle.Theory] [Ray] [Jump] [Scanner] [PocketTheory] [MeridianTheory]
    [Hammock.Theory] [Locate] : Stubs := by
  obtain ⟨ray, hr⟩ := Ray.renderer
  obtain ⟨porch, hp⟩ := Locate.porch
  obtain ⟨m, hm⟩ := Fiddle.Theory.renderer
  refine ⟨⟨fun b d l t => Shop.spool m (raw ray porch b d l t)⟩, ?_⟩
  intro _ p t h k b d l v rb rd rl rv
  obtain ⟨s, _, rfl, rfl, g⟩ := procure hr hp h k rb rd rl rv
  exact ⟨s.joint, g.tuned g.current, g.spun g.current hm⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.Stubs.makeStubs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs
