module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Board
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GRatesFares
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Scanner
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Height and axialization

Day probes, level masks and narrow bands at the end of an era
(`dann`, axial steps in F.D). We single out a few level sets,
using them both to locate support effects and to localize gates.
We can preserve weather even with transitions on the L-diameter
scale here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith RealArith

open ZoomCalc T.Glide G.Wx

variable [Request] [Design] [Forecast] [Zoom]

/-- Natural L, O price and natural H price. -/
abbrev dpi (i : G.Issue) := i.y.f * db i.menu
abbrev floorL (i : G.Issue) := 2 * dpi i
abbrev floorH (i : G.Issue) := Depth.W i.y.x

namespace Floor

variable (i : G.Issue)

theorem pos : 0 < floorH i := by eprice [i.y.pos]
theorem lt : floorH i < floorL i := by eprice [i.y.pos]

theorem W : ExactPrice (floorH i) i.d.W := .mon _

theorem O : ExactPrice (floorL i) i.d.Odiam := by
  rw [floorL, two_mul, Dial.Odiam, sq]
  exact (ExactPrice.mon _).mul (.mon _)

theorem L : ExactPrice (floorL i) i.d.Ldiam := by
  unfold Dial.Ldiam; zprice [O i]

theorem H : ExactPrice (floorH i) i.d.Hdiam := by
  have h := ExactPrice.real (Nat.cast_pos (α:=ℝ) |>.mpr
    (show 0 < c 42 by eprice [])).ne'
  rw [map_natCast] at h
  unfold Dial.Hdiam
  zprice [h, W i]

theorem W_pos : 0 < i.d.W := mon_pos _

theorem O_pos : 0 < i.d.Odiam := sq_pos_of_pos (mon_pos _)

theorem L_pos : 0 < i.d.Ldiam := mul_pos (by karith) (O_pos i)

theorem W_lt_H : 100 * i.d.W < i.d.Hdiam := by
  have n : 200 < c 42 := by eprice []
  have h : (200:K) < (c 42 : K) := by exact_mod_cast n
  exact mul_lt_mul_of_pos_right (by karith [h]) (W_pos i)

theorem H_pos : 0 < i.d.Hdiam :=
  lt_trans (mul_pos (by karith) (W_pos i)) (W_lt_H i)

theorem field_of_price {x} (h : Price (floorL i) x) : x ∈ field i.y := by
  change Fuzzy |x| (2.5 * i.d.Hdiam)
  apply Fuzzy.of_le; ezprice +sign [h.high (lt i), H i, H_pos i]

theorem O_W : 1e30 * i.d.Odiam < i.d.W := by
  ezprice +sign [(O i).price.high (lt i), W i, W_pos i]

end Floor

/-- Geometry at day probe resolution, recorded once. -/
structure Lookout (i : G.Issue) (T B : ℝ) : Prop where
  climate : Climate i.y i.ann
  day : Day i.y T B
  plan : Plan i.y i.ann (dayScope i.y T B)
  air : Airspace i.y i.ann

abbrev Sailor (i : G.Issue) (T B : ℝ) (a : K → KV 3) (X : K → K4) :=
  Trip i.ann (dayScope i.y T B) a X

variable {i : G.Issue} {T B : ℝ} {a : K → KV 3} {X : K → K4}

namespace Lookout

variable (h : Lookout i T B)
include h

theorem level_chart {p} (hp : p ∈ i.ann.pocketBand) :
    i.h.level (i.ann.pocketChart p) = p 2 := by
  obtain ⟨_, -, m⟩ := h.climate
  exact Door.level_chart m hp

theorem lifts_level : Lifts i.h.level := by
  obtain ⟨_, -, m⟩ := h.climate
  exact (LiftsOn.const _).mul (m.pitch_lifts.sub (.const _))

theorem pocket {x} (hx : i.h.level x ∈ field i.y) :
    ∃ p ∈ i.ann.pocketBand, i.ann.pocketChart p = x := by
  obtain ⟨_, -, m⟩ := h.climate
  exact Door.exists_pocket m (h.air.tube hx)

theorem patch {x} (hx : i.h.level x ∈ field i.y) :
    x ∈ G.Wx.patch i.ann (dayScope i.y T B) := by
  obtain ⟨p, hp, rfl⟩ := h.pocket hx
  refine ⟨p, ?_, rfl⟩
  change p 2 ∈ field i.y
  rwa [← h.level_chart hp]

theorem nudge (v : KV 3) {w} (hw : tiny i.y ≤ w)
    {x} (hx : i.h.level x ∈ field i.y)
    (arc : Arc X) (m : Set.MapsTo X delta (disc w x)) :
    Sailor i T B (fun _ => v) X := by
  refine (h.plan.visits (Trip.const v (h.patch hx))).nudge (.const _) arc
    (fun t ht => ?_)
  exact High.pair (show High _ (v-v) by rw [sub_self]; exact .zero)
    ((mem_disc.mp (m ht)).mono hw)

theorem pocket_trip {p x} (g : Probe i.ann (dayScope i.y T B) a p)
    (e : Set.EqOn x (i.ann.pocketChart ∘ p) delta)
    {t} (ht : t ∈ delta) : i.h.level (x t) = p t 2 := by
  rw [e ht]
  exact h.level_chart (h.plan.band (h.plan.stay g.zone (g.move ht)))

theorem arc_level (s : Sailor i T B a X) : Arc (fun t => i.h.level (X t)) := by
  obtain ⟨p, g, e⟩ := s
  exact (arc_pi_iff.mp g.arc 2).congr fun _ ht => (h.pocket_trip g e ht).symm

theorem high_level (s : Sailor i T B a X) {t} (ht : t ∈ delta) :
    High (kappa i.y (i.h.level (X 0))) (i.h.level (X t) - i.h.level (X 0)) := by
  obtain ⟨p, g, e⟩ := s
  rw [h.pocket_trip g e ht, h.pocket_trip g e zero_mem_delta]
  refine (g.move ht 2).mono ?_
  change _ ≤ i.y.nextDialPrices.δ + B + kappa i.y (p 0 2) / 2
  have b := (h.day.width.1)
  have bp : 0 < B := lt_of_lt_of_le (by eprice [i.y.pos]) b
  rarith [bp, kappa_le i.y (p 0 2)]

theorem drift (s : Sailor i T B a X) {t} (ht : t ∈ delta) {p}
    (hp : p ≤ floorL i) (hx : Price p (i.h.level (X t))) {u} (hu : u ∈ delta) :
    High p (i.h.level (X u) - i.h.level (X t)) := by
  have d := h.high_level s ht
  rw [← sub_sub_sub_cancel_right (i.h.level (X u)) (i.h.level (X t)) (i.h.level (X 0))]
  refine ((h.high_level s hu).sub d).mono ?_
  rw [← kappa_congr _ d]
  exact (le_kappa _).mpr ⟨hp, hx⟩

/-- Day probes also enjoy the active control, hence coarse
Cartesian smallness. -/
theorem budget_sailor (s : Sailor i T B a X) {t} (ht : t ∈ delta) :
    High (i.y.x * i.menu.v 230) ((a t, X t) - (a 0, X 0)) := by
  obtain ⟨_, hs, p, g, e⟩ := (h.air.active_day h.day (fun _ _ _ => False)).trip
    (Set.mem_singleton _) s
  rw [e ht, e zero_mem_delta]
  exact (h.air.active_move hs g).2 ht

/-- Trip motion is small even on the width scale of the opposite
factor of the pitch test. -/
theorem high_sailor (s : Sailor i T B a X) {t} (ht : t ∈ delta) :
    High 0 (X t - X 0) :=
  (h.budget_sailor s ht).snd.mono (by eprice [i.y.pos])

/-- Testing analyticity globally at the fine width using day
probes. It suffices that outside the field of the probes the test
object vanishes (no strict support assumed). -/
theorem fine {A : Type} [Zero A] [Arcs A] {f : K4 → A}
    (supported : ∀ x, f x ≠ 0 → i.h.level x ∈ field i.y)
    (tested : ∀ X : K → K4, Sailor i T B (fun _ => 0) X → Arc (f ∘ X))
    {w} (hw : tiny i.y ≤ w) (x) : Hol f (disc w x) := by
  by_cases b : ∀ y ∈ disc w x, f y = 0
  · exact (Hol.const 0).congr fun y hy => (b y hy).symm
  push Not at b
  obtain ⟨y, hy, b⟩ := b

  exact fun _ arc m => tested _ <| h.nudge _ hw (supported _ b) arc
    (fun _ ht => disc_subset (mem_disc.mpr (mem_disc.mp hy).sub_symm) (m ht))

end Lookout

/-! ### Narrow bands -/

/-- A fuzzy closed interval in level. Coefficients specified as
reals to make small amounts of room easy to spend. -/
def row (i : G.Issue) (l u : ℝ) : Set K4 :=
  {x | Fuzzy (K.real l * i.d.Ldiam) (i.h.level x) ∧
    Fuzzy (i.h.level x) (K.real u * i.d.Ldiam)}

namespace Row

variable {l u : ℝ} {x : K4}

theorem widen {l' u'} (h : l' ≤ l) (g : u ≤ u') :
    row i l u ⊆ row i l' u' :=
  fun _ b => ⟨b.1.trans_left (mul_le_mul_of_nonneg_right
    (K.real_strictMono.monotone h) (Floor.L_pos i).le),
    b.2.trans_right (mul_le_mul_of_nonneg_right
    (K.real_strictMono.monotone g) (Floor.L_pos i).le)⟩

theorem price (h : 0 < l) (hx : x ∈ row i l u) :
    Price (floorL i) (i.h.level x) := by
  have hp : 0 ≤ K.real l := by rw [← map_zero K.real]; exact K.real_strictMono.monotone h.le
  exact hx.2.price (hx.1.nonneg (mul_nonneg hp (Floor.L_pos i).le)) (by zprice [Floor.L i])

theorem field_mem (h : 0 < l) (hx : x ∈ row i l u) :
    i.h.level x ∈ field i.y :=
  Floor.field_of_price i (price h hx)

theorem drift {y} (hx : x ∈ row i l u) (hl : l ≠ 0) (hu : u ≠ 0)
    (d : High (floorL i) (i.h.level y - i.h.level x)) :
    y ∈ row i l u :=
  ⟨hx.1.perturb_right (by zprice [Floor.L i, ExactPrice.real hl]) d,
   hx.2.perturb (by zprice [Floor.L i, ExactPrice.real hu]) d⟩

end Row

/-! ### Smooth two-sided masks -/

structure Gap where
  l : ℝ
  u : ℝ
  l' : ℝ
  u' : ℝ
  pos : 0 < l
  lower : l < l'
  upper : u' < u

def pad (l u : ℝ) : ℝ := 2 / (u-l)

def ramp (l u : ℝ) (x : K) : K :=
  K.smoothTransition ((x - K.real l) * K.real (pad l u))

namespace Ramp

omit [Request] [Design] [Forecast]
variable {l u : ℝ} {x : K}

theorem support (lu : l < u) (n : ramp l u x ≠ 0) :
    K.real l < x := by
  have p : 0 ≤ K.real (pad l u) := by
    rw [← map_zero K.real]
    exact K.real_strictMono.monotone (div_nonneg (by karith) (sub_nonneg.mpr lu.le))
  by_contra! h
  exact n (K.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) p))

theorem one (lu : l < u) (hx : Fuzzy (K.real u) x) :
    ramp l u x = 1 := by
  have g : Fuzzy (K.real u * 1) x := by rwa [mul_one]
  have d := g.coeff_lt one_pos (show (u+l)/2 < u by karith [lu])
  rw [mul_one, map_div₀, map_add, map_ofNat] at d
  apply K.smoothTransition.one_of_one_le
  rw [pad, map_div₀, map_sub, map_ofNat, ← mul_div_assoc, le_div_iff₀
    (sub_pos.mpr (K.real_strictMono lu))]
  karith [d]

theorem lifts (l u : ℝ) : Lifts (ramp l u) :=
  ((LiftsOn.id.sub (.const _)).mul (.const _)).smoothTransition

theorem price (l u : ℝ) (x) : Price 0 (ramp l u x) :=
  Price.smoothTransition _

theorem arc [ElemTheory] (l u : ℝ)
    {z : K → K} (hz : Arc z) (p : ∀ t ∈ delta, Price 0 (z t)) :
    Arc (fun t => ramp l u (z t)) := by
  refine Arc.smoothTransition ((hz.sub (.const _)).mul (.const _)) ?_
  intro t ht
  zprice [p t ht, p 0 zero_mem_delta]

end Ramp

def Gap.mask (g : Gap) (i : G.Issue) (x : K4) : K :=
  let y := i.h.level x * i.d.Ldiam⁻¹
  ramp g.l g.l' y * ramp (-g.u) (-g.u') (-y)

namespace Gap
variable (g : Gap) {x : K4}

theorem support (n : g.mask i x ≠ 0) :
    x ∈ row i g.l g.u := by
  have p := Floor.L_pos i
  unfold mask at n
  rw [← div_eq_mul_inv] at n
  have q := Ramp.support (neg_lt_neg g.upper) (right_ne_zero_of_mul n)
  rw [map_neg, neg_lt_neg_iff] at q
  exact ⟨.of_le ((le_div_iff₀ p).mp (Ramp.support g.lower (left_ne_zero_of_mul n)).le),
    .of_le ((div_le_iff₀ p).mp q.le)⟩

theorem one (h : x ∈ row i g.l' g.u') :
    g.mask i x = 1 := by
  have p := Floor.L_pos i
  have lo := h.1.mul_right (inv_pos.mpr p).le
  have hi := h.2.mul_right (inv_pos.mpr p).le
  rw [mul_inv_cancel_right₀ p.ne'] at lo hi
  dsimp only [mask]
  rw [Ramp.one g.lower lo, Ramp.one (neg_lt_neg g.upper), one_mul]
  rw [map_neg]
  exact hi.neg

theorem price (i : G.Issue) : Price 0 (g.mask i) :=
  fun _ => by simpa only [mask, add_zero] using (Ramp.price _ _ _).mul (Ramp.price _ _ _)

theorem field_mem (n : g.mask i x ≠ 0) : i.h.level x ∈ field i.y :=
  Row.field_mem g.pos (g.support n)

variable (h : Lookout i T B) [ElemTheory]
include h

theorem arc (s : Sailor i T B a X) :
    Arc (fun t => g.mask i (X t)) := by
  by_cases b : ∀ t ∈ delta, g.mask i (X t) = 0
  · exact (Arc.const 0).congr (fun _ ht => (b _ ht).symm)
  push Not at b
  obtain ⟨r, hr, n⟩ := b
  have z := Row.price g.pos (g.support n)
  have p (t) (ht : t ∈ delta) : Price 0 (i.h.level (X t) * i.d.Ldiam⁻¹) := by
    have w := (h.drift s hr le_rfl z ht).price.add z
    rw [sub_add_cancel] at w
    zprice [w, Floor.L i]
  exact (Ramp.arc _ _ ((h.arc_level s).mul (.const _)) p).mul
    (Ramp.arc _ _ (((h.arc_level s).mul (.const _)).neg) (fun _ ht => (p _ ht).neg))

theorem uniform {w} (hw : tiny i.y ≤ w) : UniformZ w (g.mask i) where
  lifts :=
    ((Ramp.lifts _ _).comp (h.lifts_level.mul (.const _)) (fun _ _ => trivial)).mul
      ((Ramp.lifts _ _).comp (h.lifts_level.mul (.const _)).neg (fun _ _ => trivial))
  hol := h.fine (fun _ => g.field_mem) (fun _ => g.arc h) hw

end Gap

/-! ### The polarization mask and buffers -/

/-- One on the gate; entirely inside the corridor. -/
def gap : Gap :=
  ⟨1e-16, 10, 2e-16, 6, by karith, by karith, by karith⟩

variable {x y : K4}

omit [Request] [Design] [Forecast] in
theorem sci (n b m) :
    K.real (OfScientific.ofScientific n b m) = OfScientific.ofScientific n b m :=
  map_nnratCast K.real (OfScientific.ofScientific n b m)

theorem corridor_eq (i : G.Issue) :
    corridor (port i) = row i 0.5e-16 11 := by
  rw [row, sci, map_ofNat]
  rfl

theorem stripe_eq (i : G.Issue) :
    stripe (port i) = row i 0.3e-14 4 := by
  rw [row, sci, map_ofNat]
  rfl

theorem mask_support (n : gap.mask i x ≠ 0) :
    x ∈ corridor (port i) := by
  have hx : x ∈ row i 1e-16 10 := gap.support n
  rw [corridor_eq]
  exact Row.widen (by karith) (by karith) hx

theorem mask_one (h : x ∈ stripe (port i)) :
    gap.mask i x = 1 := by
  rw [stripe_eq] at h
  apply Gap.one
  change x ∈ row i 2e-16 6
  exact Row.widen (by karith) (by karith) h

section Projection

open Engine Place

variable [E.Size]

def prism (i : G.Issue) (o : Office (port i)) : Prism (port i).page :=
  ⟨gap.mask i, coin o⟩

/-- Day geometry with the global width in range. -/
structure Sightline (i : G.Issue) (o : Office (port i)) : Prop extends
    Lookout i (finalShow o).time (finalShow o).x where
  wide : tiny i.y ≤ (finalShow o).canvas.w

theorem Sightline.ready [ElemTheory] {o : Office (port i)} (h : Sightline i o)
    {r g c} (b : Board (port i) o r g c) : (prism i o).Ready (finalShow o) := by
  refine b.ready (gap.uniform h.toLookout h.wide) ?_ (gap.price _) (fun _ => mask_support)
  rintro d ⟨v, ξ, p, hp, -, -, eq⟩
  exact gap.arc h.toLookout (a := v) ⟨p, hp, fun t ht => (eq t ht).2.1⟩

end Projection

def lee (i : G.Issue) : Set K4 :=
  {x | Fuzzy (1e-16 * i.d.Ldiam) (i.h.level x) ∧
    (¬ i.d.Admit i.ann 610 x ∨ Fuzzy (10 * i.d.W) (i.h.level x))}

def deep (i : G.Issue) : Set K4 :=
  {x | Fuzzy (128 * i.d.Ldiam) (i.h.level x)}

theorem admit_mono {t t'} (h : i.d.Admit i.ann t x) (g : t' ≤ t) :
    i.d.Admit i.ann t' x := h.mono (mon_pos _).le g

theorem lee_disjoint (hx : x ∈ lee i) (b : x ∈ inlet i) : False := by
  rcases hx.2 with k|k
  · exact k (admit_mono b.2.2 (by karith))
  · have g := (k.trans b.2.1).coeff (mul_nonneg (by karith) (Floor.W_pos i).le)
      (show (1:ℝ) < 1.01 by karith)
    rw [sci] at g
    karith [g, Floor.W_pos i]

theorem deep_disjoint (hx : x ∈ deep i) (a : x ∈ corridor (port i)) : False := by
  change Fuzzy (128 * i.d.Ldiam) (i.h.level x) at hx
  have k : Fuzzy (128 * i.d.Ldiam) (11 * i.d.Ldiam) := hx.trans a.2
  have g := k.two_mul (mul_nonneg (by karith) (Floor.L_pos i).le)
  karith [g, Floor.L_pos i]

/-- Where the more expensive fee is asked, we are deep. -/
theorem deep_of_not (h : ¬ Fuzzy (i.h.level x) (0.42 * i.d.Odiam)) :
    x ∈ deep i := by
  change Fuzzy (128 * i.d.Ldiam) (i.h.level x)
  refine Fuzzy.of_le (le_trans ?_ (lt_of_not_ge (mt Fuzzy.of_le h)).le)
  rw [Dial.Ldiam]
  karith [Floor.O_pos i]

theorem corridor_field (h : x ∈ corridor (port i)) :
    i.h.level x ∈ field i.y := by
  rw [corridor_eq] at h
  exact Row.field_mem (by karith) h

theorem corridor_low (h : x ∈ corridor (port i)) :
    Fuzzy (i.h.level x) (3e-6 * i.d.W) := by
  have k : Fuzzy (i.h.level x) (11 * i.d.Ldiam) := h.2
  apply k.trans_right
  rw [Dial.Ldiam]
  karith [Floor.O_W i, Floor.O_pos i]

theorem stripe_corridor : stripe (port i) ⊆ corridor (port i) := by
  rw [stripe_eq, corridor_eq]
  exact Row.widen (by karith) (by karith)

theorem corridor_halo (h : x ∈ corridor (port i)) :
    Fuzzy |i.h.level x| (2 * i.d.Hdiam) := by
  have hp : 0 ≤ i.h.level x :=
    h.1.nonneg (mul_nonneg (by karith) (Floor.L_pos i).le)
  rw [abs_of_nonneg hp]
  exact (corridor_low h).trans_right (by karith [Floor.W_lt_H i, Floor.W_pos i])

/-- Bat is axially invariant through the corridor (no price). -/
theorem corridor_still {b : Campaign.Bat i} {z venue down} (h : b.Charged z venue down)
    (hx : x ∈ corridor (port i)) (a : Sky) (u : K) :
    b.g (a + Pi.single 1 u) x = b.g a x := by
  simp only [h.same (.inl (corridor_low hx))]
  convert h.h_axis (corridor_field hx) (a 0) (a 1 + u) (a 1) (a 2) using 3 <;>
    funext j <;> fin_cases j <;> simp

theorem inlet_halo (h : x ∈ inlet i) :
    Fuzzy |i.h.level x| (2 * i.d.Hdiam) := by
  rcases le_total (i.h.level x) 0 with e|e
  · rw [abs_of_nonpos e]
    simpa only [neg_neg] using h.1.neg
  rw [abs_of_nonneg e]
  exact h.2.1.trans_right (by karith [Floor.W_lt_H i, Floor.W_pos i])

open Campaign

theorem court_deck : Candle.court i ⊆ deck i :=
  fun _ h => ⟨⟨h.1.1.trans_left (by karith [Floor.L_pos i]), h.1.2⟩, h.2⟩

theorem hull_field (h : Fuzzy |i.h.level x| (2 * i.d.Hdiam)) :
    i.h.level x ∈ field i.y := by
  change Fuzzy |i.h.level x| (2.5 * i.d.Hdiam)
  exact h.trans_right (by karith [Floor.H_pos i])

theorem deck_hull (h : x ∈ deck i) :
    Fuzzy |i.h.level x| (2 * i.d.Hdiam) := by
  rw [abs_of_nonneg (h.1.1.nonneg (by karith [Floor.L_pos i]))]
  exact h.1.2

/-! ### Width for the auxiliary sets -/

abbrev breeze (i : G.Issue) := 3 * dpi i

namespace Lookout

variable (h : Lookout i T B)
include h

omit h in
private theorem cost {w : ℝ} (low : w ≤ i.y.f / i.menu.v 244.95)
    (g : Price (breeze i) (y-x)) :
    High (floorL i + w) (y-x) :=
  g.high (by
    unfold floorL breeze
    have hw : w < dpi i := low.trans_lt (by eprice [i.y.pos])
    rarith [hw])

theorem depth (g : Price (breeze i) (y-x)) :
    High (floorL i) (i.h.level y - i.h.level x) := by
  obtain ⟨w, hw, m⟩ := h.climate
  exact Door.high_level m (cost hw g)

theorem field_width (g : Price (breeze i) (y-x)) (hx : i.h.level x ∈ field i.y) :
    i.h.level y ∈ field i.y :=
  h.air.widen hx ((h.depth g).mono (Floor.lt i).le)

theorem admit_width {r} (g : Price (breeze i) (y-x)) (hx : i.h.level x ∈ field i.y)
    (a : i.d.Admit i.ann r x) :
    i.d.Admit i.ann r y := by
  obtain ⟨w, hw, m⟩ := h.climate
  have p := (Floor.pos i).trans (Floor.lt i)
  have d : ExactPrice (i.y.f * Dial.room i.menu) i.d.Δ := .mon _
  exact a.perturb m p.le (mon_pos _).le (d.low.mono (by eprice [i.y.pos]))
    (cost hw g) (h.air.tube (h.field_width g hx))

theorem row_width {l u} (g : Price (breeze i) (y-x)) (hx : x ∈ row i l u)
    (hl : l ≠ 0) (hu : u ≠ 0) : y ∈ row i l u :=
  Row.drift hx hl hu (h.depth g)

theorem stripe_width (g : Price (breeze i) (y-x))
    (hx : x ∈ stripe (port i)) : y ∈ stripe (port i) := by
  rw [stripe_eq] at *
  exact h.row_width g hx (by karith) (by karith)

theorem deep_width (g : Price (breeze i) (y-x))
    (hx : x ∈ deep i) : y ∈ deep i := by
  change Fuzzy (128 * i.d.Ldiam) (i.h.level x) at hx
  exact hx.perturb_right (by zprice [Floor.L i]) (h.depth g)

theorem lee_width (g : Price (breeze i) (y-x))
    (hx : x ∈ lee i) : y ∈ lee i := by
  have d := h.depth g
  have lo := hx.1.perturb_right (by zprice [Floor.L i]) d
  refine ⟨lo, ?_⟩
  rcases hx.2 with a|a
  · rcases le_total (10 * i.d.W) (i.h.level y) with e|e
    · exact .inr (.of_le e)
    have f : i.h.level y ∈ field i.y := by
      apply hull_field
      rw [abs_of_nonneg (lo.nonneg (by karith [Floor.L_pos i]))]
      exact .of_le (e.trans (by karith [Floor.W_pos i, Floor.W_lt_H i]))
    exact .inl (mt (h.admit_width g.sub_symm f) a)
  · exact .inr (a.perturb_right (by zprice [Floor.W i]) (d.mono (Floor.lt i).le))

theorem wide_deep : WideZ (deep i) :=
  ⟨breeze i, fun _ hx _ g => h.deep_width (mem_disc.mp g).price hx⟩

end Lookout

/-! ### Momentum mask

A weight, conic of degree zero, that isolates the portion of the
corridor away from zero axial momentum. Use two nested slightly
different such masks. We work with the ratio of squared axial
momentum to squared Euclidean spatial momentum.
-/

open Plate

def ratio (z : Pt K) : K :=
  Hall.pPhi z.1 z.2 ^ 2 * (z.2 ⬝ᵥ z.2)⁻¹

namespace Ratio
omit [Request] [Design] [Forecast]
variable {p : KV 3}

theorem dot {r} (hp : ExactPrice r p) : ExactPrice (r+r) (p ⬝ᵥ p) := by
  refine ⟨by zprice [hp], ?_⟩
  intro h
  refine hp.low (high_pi_iff.mpr (fun j => ?_))
  have d : p j * p j ≤ p ⬝ᵥ p :=
    Finset.single_le_sum (f := fun j => p j * p j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)
  have d' : |p j * p j| ≤ |p ⬝ᵥ p| := by
    rw [abs_of_nonneg (mul_self_nonneg _)]
    exact d.trans (le_abs_self _)
  zprice [h.of_abs_le d']

theorem dot0 (hp : ExactPrice 0 p) : ExactPrice 0 (p ⬝ᵥ p) :=
  zero_add (0:ℝ) ▸ dot hp

theorem unit (hp : p ⬝ᵥ p = 1) : ExactPrice 0 p := by
  obtain ⟨r, pr⟩ := exists_exact (show p ≠ 0 from by
    intro e; rw [e, zero_dotProduct] at hp; exact zero_ne_one hp)
  have d := dot pr
  rw [hp] at d
  zprice [pr, d]

theorem lifts : LiftsOn ratio band := by
  have dz := LiftsOn.id (U := band)
  refine (((((dz.fst.apply _).mul (dz.snd.apply _)).sub
    ((dz.fst.apply _).mul (dz.snd.apply _))).pow _).mul ?_)
  exact (LiftsOn.sum (fun _ _ => (dz.snd.apply _).mul (dz.snd.apply _))).inv
    fun _ hp => (dot0 hp).ne_zero

theorem arc [ArcTheory] {z : K → Pt K} (h : Arc z)
    (b : Set.MapsTo z delta band) :
    Arc (ratio ∘ z) := by
  have d : Arc (fun t => (z t).2 ⬝ᵥ (z t).2) :=
    Arc.sum fun j _ => (h.snd.apply j).mul (h.snd.apply j)
  exact ((((h.fst.apply _).mul (h.snd.apply _)).sub
      ((h.fst.apply _).mul (h.snd.apply _))).pow _).mul
    (d.inv (fun _ ht => (dot0 (b ht)).price) (dot0 (b zero_mem_delta)).low)

theorem conic : Conic0 ratio := by
  intro z _ r hr
  have a : Hall.pPhi z.1 (r • z.2) = r * Hall.pPhi z.1 z.2 := by
    simp only [Hall.pPhi, Pi.smul_apply, smul_eq_mul]
    karith
  change Hall.pPhi z.1 (r • z.2)^2 * ((r • z.2) ⬝ᵥ (r • z.2))⁻¹ = _
  rw [a, mul_pow, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
  rfl

end Ratio

namespace Lookout

variable (h : Lookout i T B)
include h

theorem side_price (hx : i.h.level x ∈ field i.y) :
    Price 0 (x 1) ∧ Price 0 (x 2) := by
  obtain ⟨_, -, m⟩ := h.climate
  have a := (m.locus (h.air.tube hx)).1
  have pr : Price 0 (AxK.cylrad x) := by
    have k : |AxK.cylrad x| ≤ |4| := by
      obtain ⟨all, ahi⟩ := abs_lt.mp a
      rw [abs_of_pos (show (0:K) < 4 by karith), abs_le]
      exact ⟨by karith [all], by karith [ahi]⟩
    exact (show Price 0 (4:K) by zprice []).of_abs_le k
  have sq : AxK.cylrad x ^ 2 = x 1 ^ 2 + x 2 ^ 2 :=
    K.sq_sqrt (by karith [sq_nonneg (x 1), sq_nonneg (x 2)])
  have lo : |x 1| ≤ |AxK.cylrad x| :=
    sq_le_sq.mp (by rw [sq]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hi : |x 2| ≤ |AxK.cylrad x| :=
    sq_le_sq.mp (by rw [sq]; exact le_add_of_nonneg_left (sq_nonneg _))
  exact ⟨pr.of_abs_le lo, pr.of_abs_le hi⟩

theorem phi_price {p} (hx : i.h.level x ∈ field i.y) (hp : ExactPrice 0 p) :
    Price 0 (Hall.pPhi x p) := by
  obtain ⟨a, b⟩ := h.side_price hx
  unfold Hall.pPhi
  zprice [hp, a, b]

theorem ratio_price {z} (hz : z ∈ band) (hx : i.h.level z.1 ∈ field i.y) :
    Price 0 (ratio z) := by
  rw [ratio]
  zprice [Ratio.dot0 hz, h.phi_price hx hz]

theorem phi_drift {p q}
    (hx : i.h.level x ∈ field i.y) (hp : ExactPrice 0 p)
    (g : High 0 (y - x)) (k : High 0 (q - p)) :
    High 0 (Hall.pPhi y q - Hall.pPhi x p) := by
  obtain ⟨a, b⟩ := h.side_price hx
  have pq := k.price.add hp.price
  rw [sub_add_cancel] at pq
  rw [show Hall.pPhi y q - Hall.pPhi x p =
    Hall.pPhi (y-x) q + Hall.pPhi x (q-p) by simp only [Hall.pPhi, Pi.sub_apply]; karith]
  unfold Hall.pPhi
  zprice [g, k, pq, a, b]

end Lookout

def screen (i : G.Issue) (g : Gap) (l u : ℝ) (z : Pt K) : K :=
  g.mask i z.1 * ramp l u (ratio z)

namespace Screen

theorem support {g l u z} (n : screen i g l u z ≠ 0) :
    z.1 ∈ row i g.l g.u :=
  g.support (left_ne_zero_of_mul n)

theorem charged {g l u z} (lu : l < u) (n : screen i g l u z ≠ 0) :
    K.real l < ratio z :=
  Ramp.support lu (right_ne_zero_of_mul n)

theorem one {g : Gap} {l u} (lu : l < u)
    {z : Pt K} (hx : z.1 ∈ row i g.l' g.u') (h : Fuzzy (K.real u) (ratio z)) :
    screen i g l u z = 1 := by
  rw [screen, g.one hx, Ramp.one lu h, one_mul]

variable (g : Gap) (l u : ℝ)

theorem price (i : G.Issue) : Paid 0 (screen i g l u) :=
  fun _ _ => zero_add (0:ℝ) ▸ (g.price i _).mul (Ramp.price _ _ _)

variable (h : Lookout i T B) [ArcTheory] [ElemTheory]
include h

theorem sailor {p : K → KV 3} (s : Sailor i T B a X)
    (hp : Arc p) (hp' : ∀ t ∈ delta, ExactPrice 0 (p t)) :
    Arc (fun t => screen i g l u (X t, p t)) :=
  (g.arc h s).mul (Ramp.arc _ _ (Ratio.arc ((h.plan.visits s).arc.pair hp)
    (fun t ht => hp' t ht)) (fun t ht => h.ratio_price (hp' t ht)
      (h.plan.level ((h.plan.visits s).patch ht))))

theorem test {p : K → KV 3} {x} {w} (hw : tiny i.y ≤ w)
    (hx : Arc X) (m : Set.MapsTo X delta (disc w x))
    (hp : Arc p) (hp' : ∀ t ∈ delta, ExactPrice 0 (p t)) :
    Arc (fun t => screen i g l u (X t, p t)) := by
  by_cases b : ∀ t ∈ delta, screen i g l u (X t, p t) = 0
  · exact (Arc.const 0).congr (fun _ ht => (b _ ht).symm)
  push Not at b
  obtain ⟨t, ht, n⟩ := b
  exact sailor g l u h (h.nudge 0 hw (Row.field_mem g.pos (support n))
    hx (fun _ ht' => disc_subset (mem_disc.mpr (mem_disc.mp (m ht)).sub_symm) (m ht'))) hp hp'

theorem sharp (x) {p} (hp : ExactPrice 0 p) :
    Hol (fun q => screen i g l u (x, q)) (disc 0 p) := by
  intro γ arc m
  apply test _ _ _ h le_rfl (.const _) (fun _ _ => mem_disc_self) arc
  intro t ht
  simpa only [add_sub_cancel] using hp.add (mem_disc.mp (m ht))

theorem regular {w} (hw : tiny i.y ≤ w) : Regular0 w (screen i g l u) := by
  have w0 : 0 ≤ w := le_trans (show 0 ≤ 2.10 * dpi i by eprice [i.y.pos]) hw
  refine ⟨w0, ?_, ?_, ?_, (price g l u i).mono (neg_nonpos.mpr w0)⟩
  · intro z hz r hr
    rw [screen, Ratio.conic hz hr]
    rfl
  · intro z hz γ arc m
    rw [disc_prod] at m
    apply test _ _ _ h hw arc.fst (fun _ ht => (m ht).1) arc.snd
    intro t ht
    change ExactPrice 0 z.2 at hz
    simpa only [add_sub_cancel] using hz.add ((mem_disc.mp (m ht).2).mono w0)
  · exact ((g.uniform h hw).lifts.comp (.fst .id) (fun _ _ => trivial)).mul
      ((Ramp.lifts _ _).comp Ratio.lifts (fun _ _ => trivial))

end Screen

/-- Both masks can have support quite concentrated: comparison
will be used only near the apron. -/
def hem : Gap := ⟨2e-11, 4e-9, 4e-11, 2e-9, by karith, by karith, by karith⟩
def belt : Gap := ⟨1e-11, 1e-8, 2e-11, 4e-9, by karith, by karith, by karith⟩

def inner (i : G.Issue) := screen i hem 1e-9 1e-8

def outer (i : G.Issue) := screen i belt 1e-10 1e-9

theorem overlap {z} (n : inner i z ≠ 0) : outer i z = 1 :=
  Screen.one (by karith) (Screen.support n)
    (.of_le (Screen.charged (by karith) n).le)

theorem outer_support {z} (n : outer i z ≠ 0) :
    z.1 ∈ stripe (port i) := by
  have m : z.1 ∈ row i 1e-11 1e-8 := Screen.support n
  rw [stripe_eq]
  exact Row.widen (by karith) (by karith) m

theorem Lookout.phi_exact (h : Lookout i T B) {z} (hz : z ∈ band)
    (n : outer i z ≠ 0) : ExactPrice 0 (Hall.pPhi z.1 z.2) := by
  have a : 1e-10 < ratio z := sci .. ▸ Screen.charged (by karith) n
  have l : Low 0 (ratio z) := by ezprice +sign [a]
  refine ⟨h.phi_price (corridor_field (stripe_corridor (outer_support n))) hz, ?_⟩
  unfold ratio at l
  zprice [Ratio.dot0 hz, l]

/-! ### Comparison region -/

def seam (i : G.Issue) : Set K4 := row i 1e-10 8e-10

theorem seam_stripe : seam i ⊆ stripe (port i) := by
  rw [seam, stripe_eq]
  exact Row.widen (by karith) (by karith)

theorem Lookout.seam_width (h : Lookout i T B)
    (hx : x ∈ seam i) (g : Price (breeze i) (y-x)) : y ∈ seam i :=
  h.row_width g hx (by karith) (by karith)

theorem seam_test (hx : x ∈ seam i) {p} (hp : ExactPrice 0 p) :
    (x, p) ∈ Candle.test i := by
  have m : x ∈ row i 0.7e-14 3 :=
    Row.widen (by karith) (by karith) hx
  rw [row, sci, map_ofNat] at m
  exact ⟨hp, m⟩

namespace Tide
open Engine Place
variable [E.Size] {o : Office (port i)} {z : Slip} {r : Purse} (d : Tide i z o r)
include d

theorem apron (hx : F.apron r (r.h.level x)) :
    x ∈ seam i := by
  rw [F.apron, F.shelf, d.hall, d.next, d.dial,
    show (8:K) * (1e-10 * i.y.nextDial.Ldiam) = 8e-10 * i.y.nextDial.Ldiam by karith] at hx
  rw [seam, row, sci, sci]
  exact hx

theorem stall : {q : K4 | F.apron r (q 2)} ⊆ F.stall r := by
  intro q hq
  change F.apron _ _ at hq
  rw [F.apron, F.shelf, d.next, d.dial] at hq
  rw [F.stall, d.next, d.dial]
  have p : 0 < i.y.nextDial.Ldiam := Floor.L_pos i
  exact ⟨hq.1.trans_left (by karith [p]), hq.2.trans_right (by karith [p])⟩

theorem port_small : r.port 0.65 ≤ 1e-6 := by
  rw [Purse.port, d.hall, d.y, sci, Hall.aperture]
  have g : High 0 (0.65 / i.y.X) := by zprice [d.margin.X_exact, i.y.pos]
  have small : 0.65 / i.y.X ≤ 1e-7 := by ezprice +sign [g]
  karith [small, d.margin.eta_tiny]

theorem cone {p} (hp : p ⬝ᵥ p = 1) (hx : x ∈ seam i)
    (c : r.h.Cone (r.port 0.65) x p) :
    0.001 ≤ |Hall.pPhi x p| := by
  rw [d.hall] at c
  have b := d.reef x ((corridor_halo (stripe_corridor (seam_stripe hx))).trans_right
    (by karith [Floor.H_pos i]))
  exact Campaign.cone_phi d.margin.s_pos b c (d.port_small.trans (by karith)) hp

end Tide

/-- Point around which to compare generators. -/
structure Focus (i : G.Issue) (z : Pt K) : Prop where
  unit : z.2 ⬝ᵥ z.2 = 1
  phi : 0.001 ≤ |Hall.pPhi z.1 z.2|
  seam_mem : z.1 ∈ seam i

theorem Focus.band {z} (p : Focus i z) : z ∈ band := Ratio.unit p.unit

namespace Focus

variable {z z' : Pt K} (p : Focus i z)
include p

private theorem dot_small (d : Price (breeze i) (z' - z)) :
    0 < z'.2 ⬝ᵥ z'.2 ∧ z'.2 ⬝ᵥ z'.2 ≤ 2 := by
  have k : High 0 (z'.2 - z.2) := d.snd.high (show 0 < breeze i by eprice [i.y.pos])
  have hz : ExactPrice 0 z.2 := p.band
  have w := k.price.add hz.price; rw [sub_add_cancel] at w
  have g : High 0 (z'.2 ⬝ᵥ z'.2 - 1) := by
    rw [← p.unit, show z'.2 ⬝ᵥ z'.2 - z.2 ⬝ᵥ z.2 =
      (z'.2 - z.2) ⬝ᵥ z'.2 + z.2 ⬝ᵥ (z'.2 - z.2) by
      rw [sub_dotProduct, dotProduct_sub]; karith]
    zprice [hz, k, w]
  have lo : -(z'.2 ⬝ᵥ z'.2 - 1) < 1 := by ezprice +sign [g]
  have hi : z'.2 ⬝ᵥ z'.2 - 1 < 1 := by ezprice +sign [g]
  exact ⟨by karith [lo], by karith [hi]⟩

theorem inner_one (h : Lookout i T B) (d : Price (breeze i) (z' - z)) :
    inner i z' = 1 := by
  have g := d.high (show 0 < breeze i by eprice [i.y.pos])
  have hi := h.phi_drift (corridor_field (stripe_corridor (seam_stripe p.seam_mem)))
    p.band g.fst g.snd
  have b : |Hall.pPhi z'.1 z'.2 - Hall.pPhi z.1 z.2| ≤ 1e-5 := by ezprice +sign [hi]
  have k : 0.0009 ≤ |Hall.pPhi z'.1 z'.2| := by
    have e := abs_abs_sub_abs_le_abs_sub (Hall.pPhi z'.1 z'.2) (Hall.pPhi z.1 z.2)
    karith [(abs_le.mp (e.trans b)).1, p.phi]
  have sq : (0.0009:K)^2 ≤ Hall.pPhi z'.1 z'.2 ^ 2 := by
    rw [sq_le_sq, abs_of_pos (show (0:K) < 0.0009 by karith)]
    exact k
  obtain ⟨lo, up⟩ := p.dot_small d
  refine Screen.one (by karith) ?_ (.of_le ?_)
  · change z'.1 ∈ row i 4e-11 2e-9
    exact Row.widen (by karith) (by karith) (h.seam_width p.seam_mem d.fst)
  · rw [ratio, sci, ← div_eq_mul_inv, le_div_iff₀ lo]
    karith [up, sq]

end Focus

section Motions
omit [Request] [Design] [Forecast]

theorem rigid_fst (t θ z) :
    (rigid t θ z).1 = AxK.shiftT t (AxK.rot θ z.1) := by
  change AxK.rot θ z.1 + Pi.single 0 t = _
  generalize AxK.rot θ z.1 = X
  funext j
  cases j using Fin.cases <;> simp [AxK.shiftT, ksp]

private theorem phi_turn (t θ z) :
    Hall.pPhi (rigid t θ z).1 (rigid t θ z).2 = Hall.pPhi z.1 z.2 := by
  rw [rigid_fst, Hall.pPhi, Hall.pPhi]
  change (θ.cos * z.1 1 - θ.sin * z.1 2) * (θ.sin * z.2 0 + θ.cos * z.2 1)
    - (θ.sin * z.1 1 + θ.cos * z.1 2) * (θ.cos * z.2 0 - θ.sin * z.2 1) = _
  calc
    _ = (θ.sin^2 + θ.cos^2) * (z.1 1 * z.2 1 - z.1 2 * z.2 0) := by karith
    _ = _ := by rw [K.sin_sq_add_cos_sq, one_mul]

theorem dot_turn (t θ z) :
    (rigid t θ z).2 ⬝ᵥ (rigid t θ z).2 = z.2 ⬝ᵥ z.2 := by
  rw [dotProduct, Fin.sum_univ_three, dotProduct, Fin.sum_univ_three]
  set x := z.2 0
  set y := z.2 1
  change (θ.cos*x - θ.sin*y)*(θ.cos*x - θ.sin*y) +
    (θ.sin*x + θ.cos*y)*(θ.sin*x + θ.cos*y) + z.2 2 * z.2 2 = _
  calc
    _ = (θ.sin^2 + θ.cos^2) * (x*x + y*y) + z.2 2 * z.2 2 := by karith
    _ = _ := by rw [K.sin_sq_add_cos_sq, one_mul]

theorem ratio_turn (t θ z) : ratio (rigid t θ z) = ratio z := by
  unfold ratio
  rw [phi_turn, dot_turn]

end Motions

theorem Lookout.level_turn (h : Lookout i T B) (t θ X) :
    i.h.level (AxK.shiftT t (AxK.rot θ X)) = i.h.level X := by
  obtain ⟨_, -, m⟩ := h.climate
  simp only [Hall.level, Ann.level]
  rw [m.pitch_time, m.pitch_rot]

theorem Lookout.inner_turn (h : Lookout i T B) (t θ z) :
    inner i (rigid t θ z) = inner i z := by
  simp only [inner, screen, Gap.mask]
  rw [rigid_fst, h.level_turn, ratio_turn]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark
