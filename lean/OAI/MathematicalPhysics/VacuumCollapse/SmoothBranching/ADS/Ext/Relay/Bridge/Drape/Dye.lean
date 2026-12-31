module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Drape.Orbit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Drape.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lining
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Portside
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Gallery

/-!
# Dyes for the bridge pencils

Constructing and paying for the masks and dial.

* `Wash`: generic construction of the veil and criteria.
* `Paint`: application; the actual screen and year tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Drape

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped ZoomCalc.KLinear KArith

/-!
# A wash on the slab

Constructing a `Veil`. We have:
* `D`, `E`: launch depths and their widths (top and bottom).
* `gap`: a gap to a boundary. On a mate (`p ≠ .eq`) we also
  use a lower bound on oriented latitude `y` as boundary.
* `dust`: a signal on approaching the far exit, on mates.

Here the formulas. To verify them, including monotonicity of the
dial along even whole lines, we give a geometric criterion `Course`
and use modest regularity (`Ready`). Later, `Surface` takes care
of the stronger regularity checks (width).
-/

section
open Ultra ZoomCalc DSL Silo Stave Stage
open scoped Matrix

namespace Wash

open Veil Thimble

/-- Clock width, stripe width at the gate, delay onset depth. -/
structure Swell (A : Type) where
  beat : A
  stripe : A
  seam : A

structure Brush (A : Type) where
  D : Bool → Q A → A
  E : Bool → Q A → A
  y : Q A → A
  gap : Q A → A
  dust : Q A → A

section
variable {A : Type} [Field A] [Thimble A] [Algebra ℝ A]
  (p : Plate) (s : Swell A) (b : Brush A)

def τ (r : ℝ) (x : A) := sig (10 * (x - algebraMap ℝ A r))

def ratio (t : Bool) (q : Q A) := b.D t q / b.E t q

def L (r : ℝ) (q : Q A) := τ r (ratio b true q) * τ r (ratio b false q)

def rim (r : ℝ) (x : A) := τ r (1000000 * x - 200)

def fringe (r : ℝ) (q : Q A) :=
  let t := algebraMap ℝ A p.start + q 3
  (rim r (q 2 - 0.06) * rim r (0.252 - q 2)) * (rim r (1.249 + t) * rim r (1.249 - t))

def veilGap (r : ℝ) (x : A) := τ r (x / s.stripe - 30)

def bypass (r : ℝ) (y : A) :=
  τ r (100000 * (0.35 + y)) * τ r (100000 * (0.35 - y))

def either (x y : A) := 1 - (1 - x) * (1 - y)

/-- Around low latitudes we can bypass the gap mask, so that we
don't rely on smoothness of gap there. -/
def bar (r : ℝ) (q : Q A) :=
  (if p = .eq then 1 else veilGap s r (b.y q - 0.47)) *
  either (bypass r (b.y q)) (veilGap s r (b.gap q))

def G (r : ℝ) (q : Q A) := fringe p r q * bar p s b r q

/-- Early clock. -/
def tick (q : Q A) := sig (0.5 + q 3 / s.beat)

def hood (q : Q A) := sig (1000 * (b.y q - 0.89))

/-- Late clock: signal at high latitude. -/
def chime (q : Q A) := hood b q * sig (b.dust q - 24)

def delay (q : Q A) :=
  if p = .eq then 0 else sig (b.D true q / s.seam - 1) * sig (10000000 * b.D false q + 2)

def blend (r x y : A) := x + r * (y - x)

/-- Interpolate the switches: on mate interior launches, and
within a slightly enlarged gate, let the late clock take over.
Outside slab use early clock. -/
def dial (q : Q A) := blend (delay p s b q * G p s b (-21) q) (tick s q) (chime b q)

def wash : Veil A := ⟨L b, G p s b, dial p s b⟩

end

/-! ## Masks nesting -/

variable [Zoom]
open ZoomCalc.K.smoothTransition
variable {p : Plate} {s : Swell K} {b : Brush K}
  {q : Q K} {x y : K} {r : ℝ}

lemma τ_bound : τ r x ∈ fades := sig_fade _

lemma τ_pos (h : 0 < τ r x) : K.real r < x := by
  have t : 0 < 10 * (x - K.real r) := sig_pos h
  karith [t]

lemma τ_one (h : K.real r + 0.1 ≤ x) : τ r x = 1 :=
  one_of_one_le (show 1 ≤ 10 * (x - K.real r) by karith [h])

lemma τ_mono (h : x ≤ y) : τ r x ≤ τ r y :=
  monotone (by karith [h])

structure Washable (f : ℝ → K) : Prop where
  bound (r : ℝ) : f r ∈ fades
  nested {r r' : ℝ} : r + 0.1 ≤ r' → 0 < f r' → f r = 1

namespace Washable

variable {f g : ℝ → K}

lemma one : Washable (fun _ => 1) := ⟨fun _ => fades_one, fun _ _ => rfl⟩

lemma mul (a : Washable f) (b : Washable g) : Washable (fun r => f r * g r) where
  bound _ := fades_mul (a.bound _) (b.bound _)
  nested h n := by
    obtain ⟨x, y⟩ := parts (a.bound _) n
    rw [a.nested h x, b.nested h y, mul_one]

lemma join (a : Washable f) (b : Washable g) : Washable (fun r => either (f r) (g r)) where
  bound _ := fades_inv (fades_mul (fades_inv (a.bound _)) (fades_inv (b.bound _)))
  nested {r r'} h n := by
    rcases (a.bound r').1.lt_or_eq with x | x
    · simp [a.nested h x, either]
    rcases (b.bound r').1.lt_or_eq with y | y
    · simp [b.nested h y, either]
    simp [← x, ← y, either] at n

lemma cut : Washable (fun r => τ r x) where
  bound _ := τ_bound
  nested {r r'} h n := by
    exact τ_one (by klinear [τ_pos n, h])

lemma mask {M : ℝ → Q K → K} (h : ∀ q, Washable (fun r => M r q)) : Mask M :=
  ⟨fun _ q => (h q).bound _, fun _ _ => (h _).nested⟩

end Washable

lemma cleanL : Washable (fun r => L b r q) := .mul .cut .cut

lemma cleanF : Washable (fun r => fringe p r q) := .mul (.mul .cut .cut) (.mul .cut .cut)

lemma cleanB : Washable (fun r => bar p s b r q) := by
  unfold bar
  apply Washable.mul _ (.join (.mul .cut .cut) .cut)
  by_cases h : p = .eq
  · simp only [ite_eq_left h]; exact .one
  simp only [ite_eq_right h]; exact .cut

lemma cleanG : Washable (fun r => G p s b r q) := .mul cleanF cleanB

/-- Levels in use (here including a relaxed level −21 for dialing). -/
abbrev tint (r : ℝ) := K.real r ∈ Set.Icc (-21) 44

lemma call : tint (-21) := by klinear (expand := [tint])

lemma tint_of (h : r ∈ levels) : tint r := by
  klinear (expand := [tint, Veil.levels]) [h]

lemma rim_pos (r0 : tint r) (h : 0 < rim r x) : 0.0001 ≤ x := by
  unfold rim at h; karith [τ_pos h, r0.1]

lemma rim_one (r0 : tint r) (h : 0.001 ≤ x) : rim r x = 1 := τ_one (by karith [h, r0.2])

lemma fringe_pos (r0 : tint r) (h : 0 < fringe p r q) : q ∈ p.slab 0.0001 := by
  have w {x : K} : rim r x ∈ fades := τ_bound
  obtain ⟨a, b⟩ := parts (fades_mul w w) h
  obtain ⟨l, u⟩ := parts w a
  obtain ⟨e, f⟩ := parts w b
  refine ⟨⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · karith [rim_pos r0 l]
  · karith [rim_pos r0 u]
  · karith [rim_pos r0 e]
  · karith [rim_pos r0 f]

lemma fringe_one (r0 : tint r) (h : q ∈ p.slab 0.001) : fringe p r q = 1 := by
  obtain ⟨e, f⟩ := abs_le.mp h.2
  dsimp only [fringe]
  rw [rim_one r0, rim_one r0, rim_one r0, rim_one r0] <;> karith [h.1.1, h.1.2, e, f]

lemma fringe_slab (r0 : tint r) (h : 0 < fringe p r q) : q ∈ p.slab 0 :=
  Plate.slab_mono (by norm_num) (fringe_pos r0 h)

lemma G_pos (r0 : tint r) (h : 0 < G p s b r q) : q ∈ p.slab 0 :=
  fringe_slab r0 (parts (cleanF.bound _) h).1

lemma bypass_pos (r0 : tint r) (h : 0 < bypass r y) : |y| ≤ 0.38 := by
  unfold bypass at h
  obtain ⟨a, b⟩ := parts τ_bound h
  klinear [τ_pos a, τ_pos b, r0.1]

lemma bypass_off (r0 : tint r) (hy : ¬|y| ≤ 0.38) : bypass r y = 0 :=
  le_antisymm (le_of_not_gt fun h => hy (bypass_pos r0 h))
    (fades_mul τ_bound τ_bound).1

lemma bypass_one (r0 : tint r) (hy : |y| ≤ 0.34) : bypass r y = 1 := by
  unfold bypass
  rw [τ_one, τ_one, mul_one] <;> klinear [hy, r0.2]

lemma tick_fade : tick s q ∈ fades := sig_fade _

lemma chime_fade : chime b q ∈ fades := fades_mul (sig_fade _) (sig_fade _)

lemma delay_fade : delay p s b q ∈ fades := by
  unfold delay; split
  · exact fades_zero
  exact fades_mul (sig_fade _) (sig_fade _)

lemma blend_fade {a : K} (h : a ∈ fades) (l : x ∈ fades) (m : y ∈ fades) : blend a x y ∈ fades := by
  unfold blend
  have hh := (fades_inv h).1
  constructor
  · karith [hh * l.1, h.1 * m.1]
  · karith [hh * l.2, h.1 * m.2]

lemma dial_fade : dial p s b q ∈ fades :=
  blend_fade (fades_mul delay_fade (cleanG.bound _)) tick_fade chime_fade

/-! ## Criterion -/

def gate (p : Plate) (s : Swell K) (b : Brush K) (q : Q K) :=
  (if p = .eq then b.gap q else min (b.gap q) (b.y q - 0.47)) / s.stripe

def up : Q K := vec4 0 0 0 1

structure Calm (s : Swell K) : Prop where
  beat : 0 < s.beat
  stripe : 0 < s.stripe
  seam : 0 < s.seam

/-- The Arch signal at high latitude: at zero or below where
there's plenty of room; very high by the time the gap is less
than 300 stripes; and its derivative is nonnegative where we
use it to switch. -/
structure Signal (s : Swell K) (b : Brush K) (q : Q K) : Prop where
  past : b.y q ≤ 0.471 → q 3 ≤ -0.001
  future : 0.918 ≤ b.y q → 0.001 ≤ q 3
  low : 0.89 ≤ b.y q → 1e-5 ≤ b.gap q → b.dust q ≤ 0
  high : 0.89 ≤ b.y q → b.gap q ≤ 300 * s.stripe → 100 ≤ b.dust q
  speed : 0.918 ≤ b.y q → b.dust q ∈ Set.Icc 24 25 → 0 ≤ difZ b.dust q up

/-- Required geometry of a slab with gates. -/
structure Course (p : Plate) (s : Swell K) (b : Brush K) (viable : K → Prop) : Prop extends Calm s where
  beat_max : s.beat ≤ 0.001
  stripe_max : s.stripe ≤ 1e-10
  depth (t : Bool) (q : Q K) (u) : b.D t (along q u) = b.D t q
  width (t : Bool) (q : Q K) (u) : b.E t (along q u) = b.E t q
  width_pos (t : Bool) (q : Q K) : 0 < b.E t q
  reach {q : Q K} : (∀ t, -2e-7 ≤ b.D t q) → viable (q 2)
  clear {q : Q K} : viable (q 2) → q ∈ p.slab 0 → (if p = .eq then |b.y q| ≤ 0.38
    else b.y q ∈ Set.Icc 0.47 0.918) → 1e-5 ≤ b.gap q
  inside {q : Q K} : viable (q 2) → q ∈ p.slab 0 → 0 ≤ gate p s b q → q ∈ p.slab 0.001
  trail {q : Q K} : viable (q 2) → q ∈ p.slab 0 → 0 ≤ gate p s b q →
    ∀ u ∈ Set.uIcc 0 (q 3), along q u ∈ p.slab 0 ∧
    min 100 (gate p s b q) ≤ gate p s b (along q u)
  witness {q : Q K} : viable (q 2) → ∃ u ≤ -0.001, ∃ v ≥ 0.001,
    along q u ∈ p.slab 0 ∧ along q v ∈ p.slab 0 ∧
    gate p s b (along q u) = 200 ∧ gate p s b (along q v) = 200
  signal {q : Q K} : p ≠ .eq → viable (q 2) → q ∈ p.slab 0 → 0 ≤ gate p s b q → Signal s b q

namespace Course
variable {V : K → Prop} (c : Course p s b V)

include c

lemma label (r q u) : L b r (along q u) = L b r q := by
  simp only [L, ratio, c.depth, c.width]

lemma timed (q u) : delay p s b (along q u) = delay p s b q := by
  rw [delay, delay, c.depth, c.depth]

lemma viable (r0 : r ∈ levels) (h : 0 < L b r q) : V (q 2) := by
  apply c.reach; intro t
  have h' : 0 < τ r (ratio b t q) := by
    unfold L at h
    cases t
    · exact (parts τ_bound h).2
    exact (parts τ_bound h).1
  have a : 0 < K.real r := by klinear [r0.1]
  have d := (div_pos_iff_of_pos_right (c.width_pos t q)).mp (a.trans (τ_pos h'))
  karith [d]

lemma delayed (h : 0 < delay p s b q) : p ≠ .eq ∧ V (q 2) ∧ s.seam < b.D true q := by
  have hp : p ≠ .eq := by intro e; simp [delay, e] at h
  rw [delay, ite_eq_right hp] at h
  obtain ⟨a, d⟩ := parts (sig_fade _) h
  have l : s.seam < b.D true q := (one_lt_div c.seam).mp (sub_pos.mp (sig_pos a))
  refine ⟨hp, c.reach ?_, l⟩
  intro t; cases t <;> karith [c.seam, l, sig_pos d]

lemma early (h : p = .eq ∨ b.D true q ≤ s.seam) : dial p s b q = tick s q := by
  have z : delay p s b q = 0 := by
    refine le_antisymm (le_of_not_gt fun h' => ?_) delay_fade.1
    have d := c.delayed h'
    exact h.elim d.1 d.2.2.not_ge
  simp [dial, blend, z]

lemma tick_lo (l : q 3 ≤ -0.001) : tick s q = 0 := by
  have d : q 3 / s.beat ≤ -1 := (div_le_iff₀ c.beat).mpr (by karith [c.beat_max, l])
  exact zero_of_nonpos (by karith [d])

lemma tick_hi (l : 0.001 ≤ q 3) : tick s q = 1 := by
  have d : 1 ≤ q 3 / s.beat := (le_div_iff₀ c.beat).mpr (by karith [c.beat_max, l])
  exact one_of_one_le (by karith [d])

/-! ### Reading the gate -/

lemma gap_zero (r0 : tint r) (h : x ≤ 0) : veilGap s r x = 0 :=
  le_antisymm (le_of_not_gt fun d => by
      unfold veilGap at d
      karith [τ_pos d, r0.1, div_nonpos_of_nonpos_of_nonneg h c.stripe.le]) τ_bound.1

lemma gap_one (r0 : tint r) (h : 1e-5 ≤ x) : veilGap s r x = 1 := by
  have l : 100 ≤ x / s.stripe := (le_div_iff₀ c.stripe).mpr (by karith [h, c.stripe_max])
  exact τ_one (by karith [l, r0.2])

lemma gap_mul (r0 : tint r) (h : 1e-5 ≤ x ∨ 1e-5 ≤ y) :
    veilGap s r y * veilGap s r x = veilGap s r (min x y) := by
  rcases le_total x y with e | e
  · rw [min_eq_left e, c.gap_one r0 (h.elim (·.trans e) id), one_mul]
  rw [min_eq_right e, c.gap_one r0 (h.elim id (·.trans e)), mul_one]

lemma bar_eq (r0 : tint r) (v : V (q 2)) (hq : q ∈ p.slab 0) :
    bar p s b r q = τ r (gate p s b q - 30) := by
  have l := c.clear v hq
  unfold bar gate
  by_cases hp : p = .eq
  · rw [ite_eq_left hp] at l
    rw [ite_eq_left hp, ite_eq_left hp, one_mul]
    change either _ _ = veilGap _ _ _
    by_cases h : |b.y q| ≤ 0.38
    · simp [either, c.gap_one r0 (l h)]
    simp [either, bypass_off r0 h]
  rw [ite_eq_right hp] at l
  rw [ite_eq_right hp, ite_eq_right hp]
  change _ = veilGap _ _ _
  rcases le_total (b.y q) 0.47 with h | h
  · rw [c.gap_zero r0 (sub_nonpos.mpr h), zero_mul, c.gap_zero r0
      (min_le_of_right_le (sub_nonpos.mpr h))]
  have bb : ¬|b.y q| ≤ 0.38 := by klinear [h]
  rw [bypass_off r0 bb, either, sub_zero, one_mul, sub_sub_cancel]
  apply c.gap_mul r0
  rcases le_total (b.y q) 0.918 with h' | h'
  · exact .inl (l ⟨h, h'⟩)
  right; karith [h']

lemma G_eq (r0 : tint r) (v : V (q 2)) (hq : q ∈ p.slab 0) :
    G p s b r q = τ r (gate p s b q - 30) := by
  rw [G, c.bar_eq r0 v hq]
  rcases (τ_bound (r := r) (x := gate p s b q - 30)).1.lt_or_eq with h | h
  · have a : 0 ≤ gate p s b q := by karith [τ_pos h, r0.1]
    rw [fringe_one r0 (c.inside v hq a), one_mul]
  rw [← h, mul_zero]

lemma gate_pos (r0 : tint r) (v : V (q 2)) (h : 0 < G p s b r q) : 0 ≤ gate p s b q := by
  rw [c.G_eq r0 v (G_pos r0 h)] at h
  karith [τ_pos h, r0.1]

lemma sign (hp : p ≠ .eq) (g : 0 ≤ gate p s b q) : 0.47 ≤ b.y q := by
  rw [gate, ite_eq_right hp, le_div_iff₀ c.stripe, zero_mul, le_min_iff] at g
  exact sub_nonneg.mp g.2

lemma seen (r0 : r ∈ levels) (h : 0 < (wash p s b).P r q) :
    V (q 2) ∧ q ∈ p.slab 0 ∧ 0 ≤ gate p s b q := by
  change 0 < L b r q * G p s b r q at h
  obtain ⟨l, g⟩ := parts (cleanL.bound _) h
  have v := c.viable r0 l
  exact ⟨v, G_pos (tint_of r0) g, c.gate_pos (tint_of r0) v g⟩

lemma stretch (r0 : r ∈ levels) (u) (hu : u ∈ Set.uIcc 0 (q 3)) :
    (wash p s b).P r q ≤ (wash p s b).P r (along q u) := by
  rcases le_or_gt ((wash p s b).P r q) 0 with h | h
  · exact h.trans (mul_nonneg (cleanL.bound _).1 (cleanG.bound _).1)
  obtain ⟨v, hq, g⟩ := c.seen r0 h
  obtain ⟨a, t⟩ := c.trail v hq g u hu
  have l := tint_of r0
  change L b _ _ * G p s b _ _ ≤ L b _ _ * G p s b _ _
  rw [c.label, c.G_eq l v hq, c.G_eq l (q := along q u) v a]
  apply mul_le_mul_of_nonneg_left _ (cleanL.bound _).1
  rcases min_le_iff.mp t with d | d
  · exact τ_bound.2.trans (τ_one (by karith [d, l.2])).ge
  exact τ_mono (by karith [d])

lemma answered (v : V (q 2)) (hq : q ∈ p.slab 0) (g : 10 ≤ gate p s b q) :
    G p s b (-21) q = 1 := by
  rw [c.G_eq call v hq]
  apply τ_one
  klinear [g]

/-! ### Reading the dial -/

section

variable (hp : p ≠ .eq) (v : V (q 2)) (hq : q ∈ p.slab 0) (g : 0 ≤ gate p s b q)

include hp v hq g

lemma room (l : b.y q ≤ 0.918) : 1e-5 ≤ b.gap q :=
  c.clear v hq (by rw [ite_eq_right hp]; exact ⟨c.sign hp g, l⟩)

lemma silent (l : b.y q ≤ 0.918) : chime b q = 0 := by
  rw [chime]
  rcases le_total (b.y q) 0.89 with a | a
  · have : hood b q = 0 := zero_of_nonpos (by karith [a])
    rw [this, zero_mul]
  have d := (c.signal hp v hq g).low a (c.room hp v hq g l)
  exact mul_eq_zero_of_right _ (zero_of_nonpos (by karith [d]))

omit c hp v hq g in
lemma awake (l : 0.918 ≤ b.y q) : hood b q = 1 := one_of_one_le (by karith [l])

lemma chime_eq :
    chime b q = if b.y q < 0.918 then 0 else sig (b.dust q - 24) := by
  split
  · exact c.silent hp v hq g (le_of_lt ‹_›)
  rw [chime, awake (le_of_not_gt ‹_›), one_mul]

lemma later : chime b q ≤ tick s q := by
  rcases le_total (b.y q) 0.918 with l | l
  · rw [c.silent hp v hq g l]
    exact tick_fade.1
  rw [c.tick_hi ((c.signal hp v hq g).future l)]
  exact chime_fade.2

lemma between : chime b q ≤ dial p s b q ∧ dial p s b q ≤ tick s q := by
  unfold dial blend
  have d := c.later hp v hq g
  have a : delay p s b q * G p s b (-21) q ∈ fades := fades_mul delay_fade (cleanG.bound _)
  constructor
  · karith [(fades_inv a).1 * d]
  · karith [a.1 * d]

lemma close (h : gate p s b q ≤ 300) : chime b q = tick s q := by
  have z := c.signal hp v hq g
  rw [gate, ite_eq_right hp, div_le_iff₀ c.stripe, min_le_iff] at h
  rcases h with h | h
  · have l : 0.918 ≤ b.y q := by
      by_contra! u; karith [c.room hp v hq g u.le, h, c.stripe_max]
    rw [c.tick_hi (z.future l), chime, awake l, one_mul]
    have d := z.high (by karith [l]) h
    exact one_of_one_le (by karith [d])
  have l : b.y q ≤ 0.471 := by karith [h, c.stripe_max]
  rw [c.tick_lo (z.past l), c.silent hp v hq g (by karith [l])]

end

lemma late (hp : p ≠ .eq) (v : V (q 2)) (hq : q ∈ p.slab 0) (g : 10 ≤ gate p s b q)
    (d : 2 * s.seam ≤ b.D true q) (a : -1e-7 ≤ b.D false q) : dial p s b q = chime b q := by
  have y : delay p s b q = 1 := by
    have t : 2 ≤ b.D true q / s.seam := (le_div_iff₀ c.seam).mpr d
    rw [delay, ite_eq_right hp]
    exact Eq.trans (congrArg₂ (· * ·) (one_of_one_le (by karith [t])) (one_of_one_le (by karith [a])))
      (one_mul _)
  rw [dial, y, c.answered v hq g, blend]
  karith

lemma endgame (v : V (q 2)) (l : L b 42.6 q = 1) (hq : q ∈ p.slab 0) (e : gate p s b q = 200) :
    (wash p s b).P 42.6 q = 1 ∧ dial p s b q = tick s q := by
  constructor
  · change L _ _ _ * G _ _ _ _ _ = 1
    rw [l, one_mul, c.G_eq (tint_of canvas) v hq, e]
    exact τ_one (by karith [(tint_of canvas).2])
  by_cases hp : p = .eq
  · exact c.early (.inl hp)
  rw [dial, c.close hp v hq (by karith [e]) (by karith [e]), blend]
  karith

lemma switch (h : 0 < L b 43 q) : ∃ u w,
    (wash p s b).P 42.6 (along q u) = 1 ∧ (wash p s b).P 42.6 (along q w) = 1 ∧
    dial p s b (along q u) = 0 ∧ dial p s b (along q w) = 1 := by
  have v := c.viable shine h
  have l u : L b 42.6 (along q u) = 1 := by rw [c.label]; exact cleanL.nested (by norm_num) h
  obtain ⟨u, a, w, d, j, k, f, z⟩ := c.witness (q := q) v
  have m := c.endgame (q := along q u) v (l _) j f
  have n := c.endgame (q := along q w) v (l _) k z
  exact ⟨u, w, m.1, n.1, m.2.trans (c.tick_lo a), n.2.trans (c.tick_hi d)⟩

end Course

/-! ## Speed of the switch -/

section
variable {X : Type} [AddCommGroup X] [Module K X] {f : X → K} {z v : X}

lemma rising (h : HasDifZ f z v y) (e : ∀ t : K, 0 < t → f z ≤ f (z + t • v)) : 0 ≤ y := by
  by_contra! l
  obtain ⟨a, u⟩ := exists_low l.ne
  obtain ⟨d, w⟩ := h (a + 1)
  have t := mon_pos d
  have n := ((w _ (.mon _) t.ne').high (show a < a + 1 by linarith)).abs_lt u
  rw [smul_eq_mul, abs_of_neg l] at n
  have k := mul_nonneg (inv_nonneg.mpr t.le) (sub_nonneg.mpr (e _ t))
  karith [k, (abs_lt.mp n).2]

lemma resting (h : HasDifZ f z v y) (e : ∀ x, f z ≤ f x) : y = 0 := by
  have a := rising (h.dir_smul (-1)) (fun _ _ => e _)
  exact le_antisymm (by simpa using a) (rising h (fun _ _ => e _))

lemma at_zero (h : HasDifZ f z v y) (e : ∀ x, f x ∈ fades) (l : f z = 0) : y = 0 :=
  resting h (fun _ => l.trans_le (e _).1)

lemma at_one (h : HasDifZ f z v y) (e : ∀ x, f x ∈ fades) (l : f z = 1) : y = 0 :=
  neg_eq_zero.mp (resting h.neg (fun _ => neg_le_neg ((e _).2.trans_eq l.symm)))

end

/-- The clock-blending argument. `A` delay, `C` relaxed gate,
`T` early clock, `U` late. To show the blend still runs with
nonnegative derivative, use that `T` and `U` agree where
`C` transitions. -/
lemma blended_speed {A C T U : Q K → K} {dc dt du : K}
    (a : HasDifZ A q up 0) (c : HasDifZ C q up dc) (t : HasDifZ T q up dt) (u : HasDifZ U q up du)
    (aa : A q ∈ fades) (cc : ∀ q, C q ∈ fades)
    (good : 0 < A q → 0 < C q → 0 ≤ du ∧ (C q = 1 ∨ U q = T q)) (past : 0 ≤ dt) :
    ∃ d : K, 0 ≤ d ∧ HasDifZ (fun z => blend (A z * C z) (T z) (U z)) q up d := by
  refine ⟨_, ?_, t.add ((a.mul c).mul (u.sub t))⟩
  rw [zero_mul, zero_add]
  rcases aa.1.eq_or_lt with h | h
  · simpa [← h]
  rcases (cc q).1.eq_or_lt with g | g
  · simpa [at_zero c cc g.symm, ← g]
  obtain ⟨late, r⟩ := good h g
  have idle : A q * dc * (U q - T q) = 0 := by
    rcases r with l | l
    · rw [at_one c cc l, mul_zero, zero_mul]
    rw [l, sub_self, mul_zero]
  rw [idle]
  have p := fades_mul aa (cc q)
  karith [p.1 * late, (fades_inv p).1 * past]

structure Ready (p : Plate) (s : Swell K) (b : Brush K) : Prop where
  y (q : Q K) : HolAt b.y q
  dust (q : Q K) : HolAt b.dust q
  call (q : Q K) : HolAt (G p s b (-21)) q
  dial : Lifts (dial p s b)

lemma along_up (q : Q K) (t : K) : q + t • up = along q (q 3 + t) := by
  ext i; fin_cases i <;> simp [up, along]

namespace Course
variable {V : K → Prop} (c : Course p s b V)

include c

lemma rest : HasDifZ (delay p s b) q up 0 := by
  intro a; refine ⟨0, fun t _ _ => ?_⟩
  rw [along_up, c.timed, sub_self, smul_zero, sub_self]
  exact Price.zero

variable [ElemTheory] [ArcTheory]

omit c [ArcTheory] in
lemma sig_hol (x : K) : HolAt sig x := ⟨_, hol_smoothTransition _⟩

lemma tick_speed : ∃ d : K, 0 ≤ d ∧ HasDifZ (tick s) q up d := by
  have h : HolAt (tick s) q :=
    (sig_hol _).comp ((HolAt.const _).add ((HolAt.id.apply 3).div (.const _) c.beat.ne'))
  refine ⟨_, ?_, h.hasDifZ _⟩
  apply rising (h.hasDifZ _)
  intro t hp
  rw [along_up]
  apply monotone
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (le_add_of_nonneg_right hp.le) c.beat.le)

variable (m : Ready p s b)

include m

lemma chime_speed :
    ∃ d, HasDifZ (chime b) q up d ∧
      (p ≠ .eq → V (q 2) → q ∈ p.slab 0 → 0 ≤ gate p s b q → 0 ≤ d) := by
  have hood_hol : HolAt (hood b) q :=
    (sig_hol _).comp ((HolAt.const _).mul ((m.y q).sub (.const _)))
  have dh := hood_hol.hasDifZ up
  have du := (((m.dust q).hasDifZ up).sub (HasDifZ.const 24)).comp (sig_hol _)
  rw [sub_zero] at du
  let d := difZ (hood b) q up * sig (b.dust q - 24) +
            hood b q * difZ sig (b.dust q - 24) (difZ b.dust q up)
  have dc : HasDifZ (chime b) q up d := dh.mul du
  refine ⟨d, dc, ?_⟩
  intro hp v hq g
  by_cases z : chime b q = 0
  · exact (at_zero dc (fun _ => chime_fade) z).ge
  by_cases o : chime b q = 1
  · exact (at_one dc (fun _ => chime_fade) o).ge
  have l : 0.918 ≤ b.y q := (lt_of_not_ge (fun h => z (c.silent hp v hq g h))).le
  rw [chime, awake l, one_mul] at z o
  have range : b.dust q ∈ Set.Icc 24 25 := by
    constructor
    · by_contra! a; exact z (zero_of_nonpos (by karith [a]))
    · by_contra! a; exact o (one_of_one_le (by karith [a]))
  dsimp [d]
  rw [at_one dh (fun _ => sig_fade _) (awake l), awake l, zero_mul, zero_add, one_mul]
  apply rising ((sig_hol _).hasDifZ _)
  intro t ht
  exact monotone (le_add_of_nonneg_right (mul_nonneg ht.le ((c.signal hp v hq g).speed l range)))

lemma speed : ∃ d : K, 0 ≤ d ∧ HasDifZ (dial p s b) q up d := by
  obtain ⟨_, past, t⟩ := c.tick_speed (q := q)
  obtain ⟨_, u, late⟩ := c.chime_speed (q := q) m
  refine blended_speed c.rest ((m.call q).hasDifZ _) t u delay_fade (fun _ => cleanG.bound _) ?_ past
  intro a h
  obtain ⟨hp, v, _⟩ := c.delayed a
  have hq := G_pos call h
  have g := c.gate_pos call v h
  refine ⟨late hp v hq g, ?_⟩
  rcases le_total 10 (gate p s b q) with l | l
  · exact .inl (c.answered v hq l)
  exact .inr (c.close hp v hq g (by karith [l]))

variable [IntegrationTheory]

lemma mono (q : Q K) : Monotone (fun u => dial p s b (along q u)) := by
  choose d pos hd using fun u => c.speed (q := along q u) m
  intro x y h
  rcases h.eq_or_lt with rfl | l
  · exact le_rfl
  have lift : LiftsOn (along q) (Set.Icc x y) := by
    apply LiftsOn.pi
    intro i; fin_cases i
    · exact .const (q 0)
    · exact .const (q 1)
    · exact .const (q 2)
    · exact .id
  have der u : HasDifZ (fun u => dial p s b (along q u)) u 1 (d u) := by
    intro a
    obtain ⟨r, w⟩ := hd u a
    refine ⟨r, fun t e n => ?_⟩
    rw [smul_eq_mul (a := t), mul_one]
    have := w t e n
    rw [along_up] at this
    exact this
  obtain ⟨u, _, eq⟩ := mean_valueZ l (m.dial.comp lift (fun _ _ => trivial)) (fun u _ => der u)
  exact sub_nonneg.mp (eq.ge.trans' (mul_nonneg (pos u) (sub_nonneg.mpr h)))

lemma good {e f} (ey : ∀ q, b.y q = Wing.sign e * f.run q 3) :
    Good p e f (wash p s b) where
  L := Washable.mask (fun _ => cleanL)
  G := Washable.mask (fun _ => cleanG)
  dial _ := dial_fade
  mono := c.mono m
  label _ _ _ := c.label ..
  slab r h := let ⟨v, a, g⟩ := c.seen r h; c.inside v a g
  wing r h hp := by
    rw [← ey]
    exact le_trans (by norm_num) (c.sign hp (c.seen r h).2.2)
  stretch r _ := c.stretch r
  switch := c.switch

end Course

/-! ## Symmetry -/

lemma fringe_off (r0 : tint r) (h : q ∉ p.slab 0) : fringe p r q = 0 :=
  le_antisymm (le_of_not_gt fun e => h (fringe_slab r0 e)) (cleanF.bound _).1

lemma matched (s : Swell K) {b' : Brush K} {q' : Q K}
    (rad : q' 2 = q 2) (lap : q' 3 = q 3)
    (d : ∀ t, b'.D t q' = b.D t q) (e : ∀ t, b'.E t q' = b.E t q)
    (run : q ∈ p.slab 0 → b'.y q' = b.y q ∧ b'.gap q' = b.gap q ∧ b'.dust q' = b.dust q) :
    Veil.Match (wash p s b) (wash p s b') q q' := by
  have l r : L b' r q' = L b r q := by simp only [L, ratio, d, e]
  have g {r} (r0 : tint r) : G p s b' r q' = G p s b r q := by
    have same : fringe p r q' = fringe p r q := by simp only [fringe, rad, lap]
    rw [G, G, same]
    by_cases h : q ∈ p.slab 0
    · obtain ⟨y, x, _⟩ := run h
      rw [bar, bar, y, x]
    rw [fringe_off r0 h, zero_mul, zero_mul]
  refine ⟨fun _ => l _, fun r => congrArg₂ (· * ·) (l _) (g (tint_of r)), ?_⟩
  change dial _ _ _ _ = dial _ _ _ _
  have d' : delay p s b' q' = delay p s b q := by simp only [delay, d]
  rw [dial, dial, d', g call, tick, tick, lap]
  by_cases h : q ∈ p.slab 0
  · obtain ⟨y, _, z⟩ := run h
    rw [chime, chime, hood, hood, y, z]
  simp [G, fringe_off call h, blend]

lemma opposite (s : Swell K) (hp : p = .eq) (r0 : r ∈ levels) {b' : Brush K}
    (d : ∀ t, b'.D t (back q) = b.D t q) (e : ∀ t, b'.E t (back q) = b.E t q)
    (run : q ∈ p.slab 0 → b'.y (back q) = -b.y q ∧ b'.gap (back q) = b.gap q) :
    (wash p s b').P r (back q) = (wash p s b).P r q := by
  have same : fringe p r (back q) = fringe p r q := by
    simp [fringe, hp, Plate.eq_start, back]
    left
    rw [← sub_eq_add_neg, mul_comm (rim r (1.249 - q 3))]
  have l : L b' r (back q) = L b r q := by simp only [L, ratio, d, e]
  refine congrArg₂ (· * ·) l ?_
  change G _ _ _ _ _ = G _ _ _ _ _
  rw [G, G, same]
  by_cases h : q ∈ p.slab 0
  · obtain ⟨y, z⟩ := run h
    have flip : bypass r (-b.y q) = bypass r (b.y q) := by
      unfold bypass; rw [← sub_eq_add_neg, sub_neg_eq_add, mul_comm]
    rw [bar, bar, ite_eq_left hp, ite_eq_left hp, y, z, flip]
  rw [fringe_off (tint_of r0) h, zero_mul, zero_mul]

end Wash

end

/-!
# Regularity of the wash

Rendering, and verifying width. Parts sensitive to position
and gaps are only active well inside the slab; the bypass lets
us work around a low-latitude clamp. `Surface` is the
regularity criterion on the inputs.
-/

section
open Ultra ZoomCalc DSL Silo Stave Stage
open scoped Matrix

namespace Wash
open Thimble Veil
variable [Zoom]

/-! ## Rendering -/

structure Swell.Link (s : Swell K) (z : Hy (Swell ℝ)) : Prop where
  beat : Reads s.beat z.beat
  stripe : Reads s.stripe z.stripe
  seam : Reads s.seam z.seam

structure Brush.Link (b : Brush K) (l : Hy (Brush ℝ)) : Prop where
  D (t) : Models (b.D t) (l.D t)
  E (t) : Models (b.E t) (l.E t)
  y : Models b.y l.y
  gap : Models b.gap l.gap
  dust : Models b.dust l.dust

section
variable {x : K} {x' : Hy ℝ}

lemma read_sig (h : Reads x x') : Reads (sig x) (sig x') := h.smoothTransition

lemma read_cut (r : ℝ) (h : Reads x x') : Reads (τ r x) (τ r x') :=
  read_sig ((Reads.ofNat 10).mul (h.sub (.real r)))

lemma read_rim (r : ℝ) (h : Reads x x') : Reads (rim r x) (rim r x') :=
  read_cut _ (((Reads.ofNat _).mul h).sub (.ofNat _))

variable (p : Plate) {s : Swell K} {z : Hy (Swell ℝ)}
  {b : Brush K} {l : Hy (Brush ℝ)}

lemma read_L (paint : b.Link l) (pos : ∀ t q, 0 < b.E t q) (r : ℝ) : Models (L b r) (L l r) := by
  intro q _ _ h
  have d t : Reads (ratio b t q) (ratio l t _) :=
    (paint.D t trivial h).div (paint.E t trivial h) (pos t q).ne'
  exact (read_cut _ (d true)).mul (read_cut _ (d false))

lemma read_fringe (r : ℝ) : Models (fringe (A := K) p r) (fringe p r) := by
  intro _ _ _ h
  have a := h.apply 2
  have t := (Reads.real p.start).add (h.apply 3)
  exact ((read_rim _ (a.sub (Ferry.sci ..))).mul (read_rim _ ((Ferry.sci ..).sub a))).mul
    ((read_rim _ ((Ferry.sci ..).add t)).mul (read_rim _ ((Ferry.sci ..).sub t)))

lemma read_bypass (r : ℝ) (h : Reads x x') : Reads (bypass r x) (bypass r x') :=
  (read_cut _ ((Reads.ofNat _).mul ((Ferry.sci ..).add h))).mul
    (read_cut _ ((Reads.ofNat _).mul ((Ferry.sci ..).sub h)))

variable (calm : Calm s) (link : s.Link z) (paint : b.Link l)

include calm link

lemma read_gap (r : ℝ) (h : Reads x x') : Reads (veilGap s r x) (veilGap z r x') :=
  read_cut _ ((h.div link.stripe calm.stripe.ne').sub (.ofNat _))

include paint

lemma read_G (r : ℝ) : Models (G p s b r) (G p z l r) := by
  intro q _ _ h
  apply (read_fringe p r trivial h).mul
  unfold bar
  have y := paint.y trivial h
  apply Reads.mul
  · by_cases hp : p = .eq
    · simp only [ite_eq_left hp]; exact .one
    simp only [ite_eq_right hp]; exact read_gap calm link _ (y.sub (Ferry.sci ..))
  exact Reads.one.sub ((Reads.one.sub (read_bypass _ y)).mul
    (Reads.one.sub (read_gap calm link _ (paint.gap trivial h))))

lemma read_delay : Models (delay p s b) (delay p z l) := by
  intro q _ _ h
  unfold delay
  by_cases hp : p = .eq
  · simp only [ite_eq_left hp]; exact .zero
  simp only [ite_eq_right hp]
  exact (read_sig (((paint.D true trivial h).div link.seam calm.seam.ne').sub .one)).mul
    (read_sig (((Reads.ofNat _).mul (paint.D false trivial h)).add (.ofNat _)))

lemma read_dial : Models (dial p s b) (dial p z l) := by
  intro q _ _ h
  have c : Reads (tick s q) (tick z _) :=
    read_sig ((Ferry.sci ..).add ((h.apply 3).div link.beat calm.beat.ne'))
  have rose : Reads (chime b q) (chime l _) :=
    (read_sig ((Reads.ofNat _).mul ((paint.y trivial h).sub (Ferry.sci ..)))).mul
      (read_sig ((paint.dust trivial h).sub (.ofNat _)))
  exact c.add (((read_delay p calm link paint trivial h).mul
      (read_G p calm link paint (-21) trivial h)).mul (rose.sub c))

lemma render (pos : ∀ t q, 0 < b.E t q) : Render (wash p s b) (wash p z l) :=
  ⟨fun _ => read_L paint pos _, fun _ => read_G p calm link paint _, read_dial p calm link paint⟩

end

abbrev Fabric := K × Q K

structure Liftable (b : K → Brush K) : Prop where
  D (t) : Lifts (fun z : Fabric => (b z.1).D t z.2)
  E (t) : Lifts (fun z : Fabric => (b z.1).E t z.2)
  y : Lifts (fun z : Fabric => (b z.1).y z.2)
  gap : Lifts (fun z : Fabric => (b z.1).gap z.2)
  dust : Lifts (fun z : Fabric => (b z.1).dust z.2)

variable {p : Plate} {s : Swell K} {b : K → Brush K}

lemma swell_link (s : Swell K) : ∃ z, s.Link z :=
  let ⟨t, d⟩ := exists_reads s.beat
  let ⟨u, e⟩ := exists_reads s.stripe
  let ⟨v, f⟩ := exists_reads s.seam
  ⟨⟨t, u, v⟩, d, e, f⟩

lemma Liftable.link (a : Liftable b) :
    ∃ l : Hy (ℝ → Brush ℝ), ∀ {v : K} {v' : Hy ℝ}, Reads v v' → (b v).Link (l v') := by
  choose D hd using a.D
  choose E he using a.E
  obtain ⟨y, hy⟩ := a.y
  obtain ⟨g, hg⟩ := a.gap
  obtain ⟨d, hz⟩ := a.dust
  refine ⟨fun v => ⟨fun t q => D t (v, q), fun t q => E t (v, q),
      fun q => y (v, q), fun q => g (v, q), fun q => d (v, q)⟩, ?_⟩
  intro v v' h
  exact ⟨fun t _ _ _ r => hd t trivial (h.pair r), fun t _ _ _ r => he t trivial (h.pair r),
      fun _ _ _ r => hy trivial (h.pair r), fun _ _ _ r => hg trivial (h.pair r),
      fun _ _ _ r => hz trivial (h.pair r)⟩

/-! ## Regularity at width -/

/-- Regular on a disc of cost h with changes above price a. -/
structure Still (a h : ℝ) (x : Fabric) (f : Fabric → K) : Prop where
  hol : Hol f (disc h x)
  step {z} : z ∈ disc h x → High a (f z - f x)

variable {a h : ℝ} {x : Fabric}

namespace Still

variable {f g : Fabric → K}

lemma const (c : K) : Still a h x (fun _ => c) :=
  ⟨.const c, fun _ => by simp⟩

lemma mono {t} (n : Still a h x f) (l : t ≤ a) : Still t h x f :=
  ⟨n.hol, fun z => (n.step z).mono l⟩

lemma sub (n : Still a h x f) (d : Still a h x g) : Still a h x (fun z => f z - g z) where
  hol := n.hol.sub d.hol
  step z := by rw [sub_sub_sub_comm]; exact (n.step z).sub (d.step z)

lemma add (n : Still a h x f) (d : Still a h x g) : Still a h x (fun z => f z + g z) where
  hol := n.hol.add d.hol
  step z := by rw [add_sub_add_comm]; exact (n.step z).add (d.step z)

lemma scl (n : Still a h x f) {c} (l : Price 0 c) : Still a h x (fun z => c * f z) where
  hol := (Hol.const _).mul n.hol
  step z := by rw [← mul_sub]; simpa using l.mul_high (n.step z)

lemma scale (n : Still a h x f) {c} (l : Low a c) : Still 0 h x (fun z => f z / c) where
  hol := by simp only [div_eq_mul_inv]; exact n.hol.mul (.const _)
  step z := by rw [← sub_div]; simpa using (n.step z).div l

lemma ratio [ArcTheory] (n : Still a h x f) (d : Still a h x g) (l : Low a (g x))
    (p0 : Price 0 (f x / g x)) : Still 0 h x (fun z => f z / g z) := by
  obtain ⟨t, e⟩ := exists_exact l.ne_zero
  have small := e.price.le l
  have r z (hz : z ∈ disc h x) : ExactPrice t (g z) := by simpa using e.add ((d.step (z := z) hz).mono small)
  refine ⟨n.hol.div d.hol r, ?_⟩
  intro z hz
  have step : High a ((f x / g x) * (g z - g x)) := by simpa using p0.mul_high (d.step hz)
  have eq : f z / g z - f x / g x = ((f z - f x) - (f x / g x) * (g z - g x)) / g z := by
    field_simp [l.ne_zero, (r z hz).ne_zero]
    ring
  rw [eq]
  simpa using ((n.step hz).sub step).div ((r z hz).low.mono small)

variable [ElemTheory]

lemma cut (n : Still 0 h x f) : Hol (fun z => sig (f z)) (disc h x) :=
  (hol_smoothTransition _).comp n.hol (fun _ z => n.step z)

lemma tint (n : Still 0 h x f) (r) : Hol (fun z => τ r (f z)) (disc h x) :=
  ((n.sub (.const _)).scl (.ofNat _)).cut

/-- A smooth step of f/g, even when that ratio would be unbounded.
Key: looking in a disc, either `f/g` regular with very small changes
or there's no transition. -/
lemma cut_ratio [ArcTheory] (n : Still a h x f) (d : Still a h x g)
    (l : Low a (g x)) (pos : ∀ z, 0 < g z) : Hol (fun z => sig (f z / g z)) (disc h x) := by
  by_cases u : f x ≤ -g x
  · apply (Hol.const 0).congr
    intro z hz
    have m := (n.step hz).abs_lt l
    rw [abs_of_pos (pos x)] at m
    exact (K.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by karith [u, (abs_lt.mp m).2]) (pos z).le)).symm
  by_cases v : 2 * g x ≤ f x
  · apply (Hol.const 1).congr
    intro z hz
    have m := ((n.sub d).step hz).abs_lt l
    rw [abs_of_pos (pos x)] at m
    exact (K.smoothTransition.one_of_one_le
      ((le_div_iff₀ (pos z)).mpr (by karith [v, (abs_lt.mp m).1]))).symm
  have small : |f x / g x| ≤ |2| := by
    rw [abs_div, abs_of_pos (pos x), div_le_iff₀ (pos x), show |(2 : K)| = 2 by norm_num, abs_le]
    klinear [u, v]
  exact (n.ratio d l ((Price.ofNat 2).of_abs_le small)).cut

lemma tint_ratio [ArcTheory] (n : Still a h x f) (d : Still a h x g)
    (l : Low a (g x)) (pos : ∀ z, 0 < g z) (r) :
    Hol (fun z => τ r (f z / g z)) (disc h x) := by
  apply (((n.sub (d.scl (.real r))).scl (.ofNat 10)).cut_ratio d l pos).congr
  intro z _
  apply congrArg sig
  change _ = 10 * (f z / g z - K.real r)
  field_simp [(pos z).ne']

end Still

namespace Brush
variable (b : K → Brush K)

abbrev height (t : Bool) (x : Fabric) := (b x.1).D t x.2

abbrev width (t : Bool) (x : Fabric) := (b x.1).E t x.2

abbrev angle (x : Fabric) := (b x.1).y x.2

abbrev clearance (x : Fabric) := (b x.1).gap x.2

abbrev noise (x : Fabric) := (b x.1).dust x.2

end Brush

open Brush

def Inside (p : Plate) (h : ℝ) (x : Fabric) : Prop :=
  ∀ z ∈ disc h x, z.2 ∈ p.slab 0

/-- Width h; changes typically above price a (dust above price zero).
The gap needn't be regular low down. -/
structure Surface (p : Plate) (s : Swell K) (a h : ℝ) (b : K → Brush K) : Prop where
  calm : Calm s
  liftable : Liftable b
  base : 0 ≤ a
  rent : a ≤ h
  beat : Low a s.beat
  seam : Low a s.seam
  stripe : Low a s.stripe
  pos (t) (x : Fabric) : 0 < width b t x
  low (t) (x : Fabric) : Low a (width b t x)
  height_still (t) (x : Fabric) : Still a h x (height b t)
  width_still (t) (x : Fabric) : Still a h x (width b t)
  angle_still {x : Fabric} : Inside p h x → Still a h x (angle b)
  clearance_still {x : Fabric} : Inside p h x → 0.33 ≤ |angle b x| → Still a h x (clearance b)
  noise_still {x : Fabric} : Inside p h x → Still 0 h x (noise b)
  angle_hol (x : Fabric) : HolAt (angle b) x
  noise_hol (x : Fabric) : HolAt (noise b) x

namespace Surface

lemma close {x : K} (hx : High 0 x) : |x| < 0.0001 := by
  have h := hx.abs_lt (ExactPrice.real (by norm_num : (0.0001 : ℝ) ≠ 0)).low
  klinear [h]

lemma inside (hh : 0 ≤ h) {w : Fabric} (hw : w ∈ disc h x) (i : w.2 ∈ p.slab 0.0001) : Inside p h x := by
  intro z hz
  have d : High 0 (z - w) := by
    have := (show High h (z - x) from hz).sub hw
    rw [sub_sub_sub_cancel_right] at this
    exact this.mono hh
  have near t : |z.2 t - w.2 t| < 0.0001 := close (d.snd.apply t)
  klinear (expand := [Plate.slab]) [near 2, near 3, i]

variable (m : Surface p s a h b) {r : ℝ}

include m

lemma slot (t) : Still a h x (fun z => z.2 t) :=
  ⟨Hol.id.snd.apply t, fun hz => ((show High h (_ - x) from hz).snd.apply t).mono m.rent⟩

lemma shut (r0 : tint r) (n : ¬Inside p h x) {z} (hz : z ∈ disc h x) : G p s (b z.1) r z.2 = 0 := by
  have f : fringe p r z.2 = 0 :=
    le_antisymm (le_of_not_gt fun l => n (inside (m.base.trans m.rent) hz (fringe_pos r0 l)))
      (cleanF.bound _).1
  rw [G, f, zero_mul]

variable [ElemTheory]

lemma ticking : Hol (fun z => tick s z.2) (disc h x) :=
  ((Still.const _).add ((m.slot 3).scale m.beat)).cut

lemma delaying : Hol (fun z => delay p s (b z.1) z.2) (disc h x) := by
  by_cases hp : p = .eq
  · simp only [delay, ite_eq_left hp]; exact .const 0
  simp only [delay, ite_eq_right hp]
  exact (((m.height_still true x).scale m.seam).sub (.const 1)).cut.mul
    ((((m.height_still false x).mono m.base).scl (.ofNat _)).add (.const 2)).cut

lemma fringing : Hol (fun z => fringe p r z.2) (disc h x) := by
  have edge {f} (d : Still a h x f) : Hol (fun z => rim r (f z)) (disc h x) :=
    (((d.mono m.base).scl (.ofNat _)).sub (.const _)).tint _
  have lap := (Still.const (K.real p.start)).add (m.slot (x := x) 3)
  exact ((edge ((m.slot 2).sub (.const _))).mul (edge ((Still.const _).sub (m.slot 2)))).mul
      ((edge ((Still.const _).add lap)).mul (edge ((Still.const _).sub lap)))

lemma gaping {f} (d : Still a h x f) : Hol (fun z => veilGap s r (f z)) (disc h x) :=
  ((d.scale m.stripe).sub (.const _)).tint _

lemma barring (r0 : tint r) (i : Inside p h x) : Hol (fun z => bar p s (b z.1) r z.2) (disc h x) := by
  have n := m.angle_still i
  have n0 := n.mono m.base
  unfold bar
  apply Hol.mul
  · by_cases hp : p = .eq
    · simp only [ite_eq_left hp]; exact .const 1
    simp only [ite_eq_right hp]
    exact m.gaping (n.sub (.const _))
  rcases le_total |angle b x| 0.33 with low | high
  · apply (Hol.const 1).congr
    intro z hz
    have yy : |angle b z| ≤ 0.34 := by klinear [low, close (n0.step hz)]
    dsimp only
    rw [bypass_one r0 (y := (b z.1).y z.2) yy, either]
    ring
  have byp : Hol (fun z => bypass r (angle b z)) (disc h x) :=
    ((((Still.const _).add n0).scl (.ofNat _)).tint _).mul
      ((((Still.const _).sub n0).scl (.ofNat _)).tint _)
  exact (Hol.const _).sub (((Hol.const _).sub byp).mul
    ((Hol.const _).sub (m.gaping (m.clearance_still i high))))

lemma hol_G (r0 : tint r) : Hol (fun z => G p s (b z.1) r z.2) (disc h x) := by
  by_cases i : Inside p h x
  · exact m.fringing.mul (m.barring r0 i)
  exact (Hol.const 0).congr (fun _ hz => (m.shut r0 i hz).symm)

lemma hol_dial : Hol (fun z => dial p s (b z.1) z.2) (disc h x) := by
  by_cases i : Inside p h x
  · have hood_m := ((((m.angle_still i).mono m.base).sub (.const 0.89)).scl (.ofNat 1000)).cut
    have note := ((m.noise_still i).sub (.const 24)).cut
    exact m.ticking.add ((m.delaying.mul (m.hol_G call)).mul ((hood_m.mul note).sub m.ticking))
  apply m.ticking.congr; intro z hz
  dsimp only
  rw [dial, blend, m.shut call i hz, mul_zero, zero_mul, add_zero]

variable [ArcTheory]

lemma hol_L : Hol (fun z => L (b z.1) r z.2) (disc h x) :=
  let step t := (m.height_still t x).tint_ratio (m.width_still t x) (m.low t x) (m.pos t) r
  (step true).mul (step false)

lemma wide : Wide h (fun v => wash p s (b v)) := by
  obtain ⟨z, t⟩ := swell_link s
  obtain ⟨l, j⟩ := m.liftable.link
  constructor
  · intro r _
    refine ⟨⟨fun w => L (l w.1) r w.2, ?_⟩, fun _ => m.hol_L⟩
    intro _ _ _ hw
    exact read_L (j hw.fst) (fun t q => m.pos t (_, q)) r trivial hw.snd
  · intro r hr
    exact ⟨⟨fun w => G p z (l w.1) r w.2, fun _ _ _ hw =>
      read_G p m.calm t (j hw.fst) r trivial hw.snd⟩, fun _ => m.hol_G (tint_of hr)⟩
  · exact ⟨⟨fun w => dial p z (l w.1) w.2, fun _ _ _ hw =>
      read_dial p m.calm t (j hw.fst) trivial hw.snd⟩, fun _ => m.hol_dial⟩

lemma ready (v : K) : Ready p s (b v) where
  y q := (m.angle_hol (v, q)).comp (.pair (.const _) .id)
  dust q := (m.noise_hol (v, q)).comp (.pair (.const _) .id)
  call q :=
    let r : HolAt (fun z : Fabric => G p s (b z.1) (-21) z.2) (v, q) := ⟨_, m.hol_G call⟩
    r.comp (.pair (.const _) .id)
  dial := by
    have l : Lifts (fun q : Q K => (v, q)) := .pair (.const _) .id
    have h := m.wide.dial.lifts.comp l (fun _ _ => trivial)
    exact h

end Surface

end Wash

end

/-!
# Applying the bridge dyes

Actual screen and veil tests. Here `broom` is the brush
specialized to `Bridge.Gauge`, Arch rail and dust signal (divide
dust by deep in the brush field `dust`).

* `mill`: make screens.
* `Day`: gather ingredients for one year of use.
* Rendering and symmetries.
* Geometry: the gap and clockwork; testing the dust signal.
* Regularity and year tests.
* Gate stability.
* Assembly.
-/

section
open Ultra ZoomCalc DSL Silo Stave Stage
open scoped Matrix

namespace Paint
open Wash

variable [Request] [Design] [Forecast] [Block] [Grain] [Tube]

/-! ## Screen factory -/
section
variable {A : Type} [Field A] [Algebra ℝ A] [LinearOrder A]

def spool (h : Hall A) : Swell A where
  beat := h.d ^ s 270.5
  stripe := stripe h
  seam := algebraMap ℝ A board.p ^ 6

def broom (g : Gauge A) (rail : A → A) (f : Q A → Q A) (dust : Q A → A)
    (deep : A) (e : Bool) : Brush A :=
  let y := fun q => Wing.sign e * f q 3
  { D := fun t => if t then g.roof else g.bottom
    E := fun t => if t then g.roofPay else g.bottomPay
    y := y
    gap := fun q => f q 2 - rail (max 0.32 (min 0.968 |y q|))
    dust := fun q => dust (f q) / deep }

end

def broomRaw (p : Print) (l : Ledger ℝ) (i : Track) (e : Bool) :=
  broom (gaugeRaw i p.year.width l.graze) (Arch.coreRaw p.card)
    (Tube.raw p l (stick i) e).run
    (Arch.dustRaw ⟨p.card, l⟩ e ∘ cartRaw p.hall.s) p.year.width.deep e

def broomK [Zoom] (h : Hall K) (w : Swatch K)
    (p : Hy Print) (l : Ledger K) (i : Track) (e : Bool) :=
  broom (gaugeK i w l.graze) (Arch.coreK (shadowCard p))
    (Tube.fire p l (stick i) e).run
    (Arch.dustK ⟨shadowCard p, l⟩ e ∘ cart h.s) w.deep e

/-- Make screens. Implementation of `Screen`. -/
@[instance_reducible]
public def mill : Screen where
  raw p l i e := wash (plate i) (spool p.hall) (broomRaw p l i e)
  k p l i e :=
    let c := shadowCard p
    wash (plate i) (spool c.hall) (broomK c.hall c.year.width p l i e)

attribute [local instance] mill

variable [Zoom]

def broomDay (i : Track) (b : Brochure) (e : Bool) (v : K) :=
  broomK b.hall b.slip.width b.print (b.ledger v) i e

lemma broom_D (i b e v t) : (broomDay i b e v).D t = edgeD i b t v := by
  cases t <;> rfl

lemma broom_E (i b e v t) : (broomDay i b e v).E t = edgeE i b t v := by
  cases t <;> rfl

lemma broom_angle (i b e v q) :
    (broomDay i b e v).y q = Wing.sign e * run i b e v q 3 := rfl

lemma broom_gap (i b e v q) :
    (broomDay i b e v).gap q =
      run i b e v q 2 - dock (rail b) ((broomDay i b e v).y q) := rfl

lemma broom_dust (a : Stagebill) (i e v q) :
    (broomDay i a.b e v).dust q =
    Arch.sticker a e (v, cart a.b.hall.s (run i a.b e v q)) / a.b.slip.width.deep := rfl

open Rotate in
omit [Request] [Design] [Forecast] [Block] [Grain] [Tube] in
lemma turn {i : Iso} {f g} (m : NomMatch i Set.univ f g) (x) :
    i.mᵀ * g (i.pos x) * i.m = f x := by
  rw [m trivial, mul_assoc, mul_assoc, i.orth, mul_one, ← mul_assoc, i.orth, one_mul]

lemma broom_gate (i) (b : Brochure) (e v) :
    Wash.gate (plate i) (spool b.hall) (broomDay i b e v) =
    Bridge.gate i b e v := by
  funext q
  simp only [Wash.gate, plate, board.plate_eq_iff]
  rfl

lemma stitch (i b e v t q u) :
    (broomDay i b e v).D t (along q u) = (broomDay i b e v).D t q ∧
    (broomDay i b e v).E t (along q u) = (broomDay i b e v).E t q := by
  cases t <;> exact ⟨rfl, rfl⟩

/-! ## At one year -/

variable [AlmanacTables] [Desk] [Calendar]
variable [Aperture] [Vista] [Bell]

structure Day (p : Province) (a : Stagebill) : Prop where
  event : a.OK p
  tiny : Tiny a.b.hall
  season : Aeon.Season Calendar.dw Calendar.slow a.b
  lamp (i : Track) : Lantern.Glows (stick i) a.b (Lantern.cost a)
  follows (i : Track) : Follows (stick i) a.b
  marks : Arch.Markers a
  dust : Bay.Rising a.b

namespace Day
open scoped PairLift
variable {p : Province} {a : Stagebill} (d : Day p a)
  {i : Track} {e : Bool} {v : K}
local notation "S" => spool a.b.hall
local notation "B" => broomDay i a.b
local notation "f" => run i a.b

include d

lemma locale : Locale a.b := locale_of d.tiny d.marks d.lamp

lemma mill_eq (i e) :
    veil i a.b e = fun v => wash (plate i) S (broomDay i a.b e v) := by
  unfold veil
  change (fun v => wash _ (spool (shadowCard _).hall)
    (broomK (shadowCard _).hall (shadowCard _).year.width _ _ _ _)) = _
  rw [d.event.card, ← d.event.hall]
  rfl

lemma calm : Calm S :=
  ⟨pow_pos d.tiny.d_pos _, d.tiny.stripe_pos, board.posK _⟩

lemma deep : 0 < a.b.slip.width.deep := d.season.card.stamps.deep.pos

lemma pos (t q) : 0 < (B e v).E t q := by
  rw [broom_E]
  exact d.season.edge_pos ..

/-! ## Rendering -/

lemma render [AxK.Theory] {l : Hy (Ledger ℝ)} (hl : (a.b.ledger v).Link l) :
    (veil i a.b e v).Render (Screen.raw a.b.print l i e) := by
  rw [d.mill_eq]
  have date := d.event.edition.date.width
  have s := d.event.edition.link
  have g := d.season.gauge_link i date hl.graze
  have r := ((d.lamp i).render hl e).run
  refine Wash.render _ d.calm ⟨s.d.pow _, s.d.pow _, (Reads.real board.p).pow _⟩ ?_ d.pos
  constructor
  · intro t; cases t
    · exact g.bottom
    · exact g.roof
  · intro t; cases t
    · exact g.bottomPay
    · exact g.roofPay
  · intro q _ _ h
    exact (sign_reads e).mul ((r trivial h).apply 3)
  · intro q _ _ h
    have x := r trivial h
    have y := (sign_reads e).mul (x.apply 3)
    exact (x.apply 2).sub (d.marks.hook (dock_in _)
      ((Ferry.sci ..).max ((Ferry.sci ..).min y.abs)))
  · intro q _ _ h
    exact (d.marks.render hl e trivial (cart_reads s.s (r trivial h))).div date.deep d.deep.ne'

/-! ## Symmetries -/
section
open Rotate

lemma az [AxK.Theory] {w t z} (r : Sym.Az a.b v w t z) (q) :
    Veil.Match (veil i a.b e v) (veil i a.b e w) q (shift t z q) := by
  rw [d.mill_eq]
  refine matched S rfl rfl ?_ ?_ ?_
  · intro k; cases k
    · rfl
    · change topD _ _ _ _ = topD _ _ _ _
      simp [topD, gauge, gaugeK, measure, shift, r.x, r.a]
  · intro k; cases k
    · rfl
    · change topE _ _ _ _ = topE _ _ _ _
      simp [topE, gauge, gaugeK, measure, shift, r.a]
  · intro hq
    have eq : f e w (shift t z q) = shift t z (f e v q) := (d.follows i).az r e hq
    rw [broom_gap, broom_gap, broom_angle, broom_angle, broom_dust, broom_dust, eq, cart_shift]
    refine ⟨rfl, rfl, ?_⟩
    rw [d.marks.spin (v := v)]
    intro x
    rw [← Iso.pos_az_eq, ← Iso.azMat_eq_rotM]
    exact turn r.nom x

lemma rev [AxK.Theory] {w} (r : Sym.Rev a.b v w) (q) :
    Veil.Match (veil i a.b e v) (veil i a.b (!e) w) q (flipQ q) := by
  rw [d.mill_eq, d.mill_eq]
  refine matched S rfl rfl ?_ ?_ ?_
  · intro k; cases k
    · rfl
    · change topD _ _ _ _ = topD _ _ _ _
      simp [topD, gauge, gaugeK, measure, flipQ, r.left, r.right, Grazing.blank]
  · intro k; cases k
    · rfl
    · change topE _ _ _ _ = topE _ _ _ _
      simp [topE, gauge, gaugeK, measure, r.left, r.right, Grazing.blank]
  · intro hq
    let x := f e v q
    have eq : f (!e) w (flipQ q) = flipX x := (d.follows i).rev r e hq
    have y : Wing.sign (!e) * flipX x 3 = Wing.sign e * x 3 := by cases e <;> simp [Wing.sign, flipX]
    rw [broom_gap, broom_gap, broom_angle, broom_angle, broom_dust, broom_dust, eq, y, cart_flip]
    refine ⟨rfl, rfl, ?_⟩
    rw [d.marks.rev (v := v)]
    intro z
    rw [← Iso.pos_rev]
    exact turn r.nom z

lemma opposite (hp : (stick i).plate = .eq) {r} (hr : r ∈ Veil.levels) (q) :
    (veil i a.b (!e) v).P r (back q) = (veil i a.b e v).P r q := by
  rw [d.mill_eq, d.mill_eq]
  refine Wash.opposite S hp hr (fun k => ?_) (fun k => ?_) ?_
  · cases k <;> rfl
  · cases k <;> rfl
  · intro hq
    have hq' : q ∈ Plate.eq.slab 0 := hp ▸ hq
    have eq : f (!e) v (back q) = f e v q := ((d.lamp i).opposite hp v).run hq' e
    have neg : @Wing.sign K _ (!e) = - Wing.sign e := by cases e <;> simp [Wing.sign]
    rw [broom_gap, broom_gap, broom_angle, broom_angle, eq, neg, neg_mul]
    simp [dock]

end

variable {q : Q K}
local notation "X" => f e v q
local notation "Y" => Wing.sign e * X 3
local notation "H" => a.b.hall

/-! ## Geometry on a slab -/

lemma ring (h : q ∈ (plate i).slab 0) :
    2 < 3 + a.b.hall.s * X 2 ∧ |3 + a.b.hall.s * X 2| ≤ 4 := by
  have sh := d.locale.shape i e v
  have rad := sh.ready.radiusBox (sh.view h).lat (sh.view h).label
  have t := d.tiny
  constructor <;> pairlift [t.s_pos, t.s_d.trans t.d_small, rad]

lemma side (h : q ∈ (plate i).slab 0) :
    Portside a.b.hall.s X :=
  ⟨d.tiny.s_pos.ne', (d.ring h).1, ((d.locale.shape i e v).latitude h).le⟩

local notation "W" => Plate.heading (f e v) q
local notation "dz" => K.cos (X 3) * (Wing.sign e * W 3)
local notation "U" => tangent a.b.hall.s X W

lemma rush [AxK.Theory] [GenericTheory] [ArcTheory]
    (h : q ∈ (plate i).slab 0) (viable : board.viable i (q 2)) (north : 0.38 ≤ Y) :
    Bay.Rush H (cart a.b.hall.s X) U := by
  have sh := d.locale.shape i e v
  have line := sh.line h
  have slope := line.slope
  have pace := line.pace
  have lo := (sh.ready.cos_gap (sh.latitude h)).1
  have hi := K.abs_cos_le_one (X 3)
  have rates := ((d.locale.berth h viable e v).speeds north).1
  have err := sh.tiny.2
  have north' : 0.1 ≤ dz := by pairlift [lo, pace.1]
  have vertical : Bay.dz (cart a.b.hall.s X) U = dz := (d.side h).dz (lt_of_lt_of_le (by norm_num) north) _
  constructor <;> rw [vertical]
  · exact le_trans (by norm_num) north'
  · have bounded : Cart.size (bodily a.b.hall.s W) ≤ 10 := by
      refine by_entries (Plate.four _ ?_ ?_ ?_ ?_)
      · change |W 0| ≤ _
        pairlift [line.time, sh.sign_abs, err, K.sqrt_nonneg (27 : K), Plate.sqrt27]
      · change |W 1| ≤ _
        have lon := sh.lonRate h
        unfold Plate.longitudeRate at lon
        pairlift [lon, line.pitch, err]
      · have r : |W 2| ≤ 10 := by pairlift [slope, rates.1, rates.2, pace.1, pace.2, err]
        change |a.b.hall.s * W 2| ≤ _
        pairlift [r, d.tiny.s_one, d.tiny.s_pos]
      · change |W 3| ≤ _
        rw [← one_mul |W 3|, ← sh.sign_abs, ← abs_mul]
        klinear [pace]
    exact (tangent_size (d.ring h).2 W).trans (by klinear [north', bounded])
  · rw [(d.side h).dR]
    constructor <;> pairlift [slope, rates.1, rates.2, pace.1, pace.2, err, lo, hi]

/-! ## The dust signal at a pose -/
local notation "P" => pin i a.b e v q
local notation "w" => a.b.slip.width.deep
local notation "g" => Bridge.gate i a.b e v

lemma speed [AxK.Theory] [ArcTheory] (h : q ∈ (plate i).slab 0) :
    difZ (B e v).dust q up = difZ (Bay.dust a.b e) P (0, U) / w := by
  have k : HasDifZ (pin i a.b e v) q up (0, U) :=
    (HasDifZ.const v).pair
      (cart_speed (((d.locale.shape i e v).hol h).hasDifZ up) _)
  have smooth : HolAt (Bay.dust a.b e) P := ⟨_, (d.marks.width e).hol P⟩
  apply HasDifZ.difZ
  apply ((k.comp smooth).div (HasDifZ.const w) d.deep.ne').congr_value
  field_simp [d.deep.ne']
  simp

lemma clock_ends [ArcTheory] [IntegrationTheory] (m : i ≠ 0)
    (V : board.viable i (q 2)) (h : q ∈ (plate i).slab 0) :
    (Y ≤ 0.471 → q 3 ≤ -0.001) ∧ (0.918 ≤ Y → 0.001 ≤ q 3) := by
  let path := d.locale.path e v V
  have eq : path.y (q 3) = Y := by
    change Wing.sign e * f e v (Plate.atTime q (q 3)) 3 = _
    rw [Plate.atTime_self]
  have z := (board.ready i).range_zero
  have t := (Plate.slab_iff.mp h).2
  rw [← eq]
  rcases le_total (q 3) 0 with lo | hi
  · klinear [lo, path.gain lo t z, path.base_box.1, path.base_box.2.2 m]
  · klinear [hi, path.gain hi z t, path.base_box.1, path.base_box.2.2 m]

/-- The dust signal along the ruling, using the Arch marker
criterion for a motion: when the gate is open on M and we're
high enough in latitude, we meet the test region (`Bay.Front`)
and our heading is polewards with falling radius (`Bay.Rush`). -/
lemma signal [AxK.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory]
    (m : i ≠ 0) (V : board.viable i (q 2)) (h : q ∈ (plate i).slab 0) (hg : 0 ≤ g q) :
    Signal S (B e v) q := by
  obtain ⟨-, lat, rad, mate⟩ := d.locale.on h V hg
  have y := (mate m).1
  have yn : 0 < Y := lt_of_lt_of_le (by norm_num) y
  have absY : Y = |X 3| := by
    rw [← abs_of_pos yn, abs_mul, (d.locale.shape i e v).sign_abs, one_mul]
  have geo := d.side (e := e) (v := v) h
  have south : Bay.south (P).2 = e := geo.south yn
  have r : (H).R (P).2 = X 2 := geo.R
  have crown : Bay.y (P).2 = Y :=
    (geo.crown (lat.le.trans (by norm_num))).trans absY.symm
  have gap : Bay.gap a.b (P).2 = (B e v).gap q := by
    rw [Bay.gap, r, crown]
    rfl
  have front : Bay.Front a.b (P).2 := by
    have nonneg := d.locale.sill_nonneg hg
    rw [sill, ite_eq_right m] at nonneg
    exact ⟨by rw [crown]; klinear [y, absY, lat],
        by rw [gap]; exact le_trans nonneg (min_le_left ..),
        by rw [r]; exact rad⟩
  have mark (u : 0.89 ≤ (B e v).y q) :=
    d.dust P front (by rw [crown]; exact u)
  obtain ⟨past, future⟩ := d.clock_ends (e := e) (v := v) m V h
  refine ⟨past, future, ?_, ?_, ?_⟩
  · intro u far
    have k := (mark u).far (gap.symm ▸ far)
    rw [south] at k
    exact div_nonpos_of_nonpos_of_nonneg k d.deep.le
  · intro u near
    have k := (mark u).near (by
      rw [gap]
      exact near.trans (mul_le_mul_of_nonneg_right (by norm_num) d.calm.stripe.le))
    rw [south] at k
    exact (le_div_iff₀ d.deep).mpr k
  · intro u loud
    have n : 0.38 ≤ Y := le_trans (by norm_num) y
    have level : Bay.dustLevel a.b P = (B e v).dust q := by rw [Bay.dustLevel, south]; rfl
    have k := (mark (le_trans (by norm_num) u)).advance (by rw [level]; klinear [loud])
      U (d.rush h V n)
    rw [south] at k
    rw [d.speed h]
    exact (div_pos k d.deep).le

/-! ## Applying the course criterion -/

lemma reach [GenericTheory] (h : ∀ t, -2e-7 ≤ (B e v).D t q) : board.viable i (q 2) := by
  have lo : -2e-7 ≤ botD i a.b v q := h false
  have hi : -2e-7 ≤ topD i a.b v q := h true
  rw [bottomD] at lo
  klinear (expand := [Board.viable])
    [lo, hi, d.season.top_approx d.tiny i v q, d.tiny.d_slot (s 287) (s_pos (by decide)), d.tiny.d_small]

lemma course [AxK.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory] :
    Course (plate i) S (B e v) (board.viable i) where
  toCalm := d.calm
  beat_max := (d.tiny.d_slot (s 270.5) (s_pos (by norm_num [Slot.Valid]))).trans
    (d.tiny.d_small.trans (by norm_num))
  stripe_max := d.tiny.stripe_small.trans (by norm_num)
  depth t q u := (stitch _ _ _ _ t q u).1
  width t q u := (stitch _ _ _ _ t q u).2
  width_pos := d.pos
  reach := d.reach
  clear := by
    intro q V h
    have seat := d.locale.berth h V e v
    rw [broom_angle]
    split
    · exact fun x => le_trans (by norm_num) (seat.roomy d.locale.dowel x)
    · rename_i h
      intro x
      exact le_trans (by norm_num) (seat.mate_room d.locale.dowel
        ((board.plate_eq_iff i).not.mp h) (by klinear [x]))
  inside V h k := Plate.slab_mono (by norm_num) (d.locale.on h V (by rwa [broom_gate] at k)).1
  trail V h _ u hu := by
    rw [broom_gate]
    obtain ⟨t, n⟩ := d.locale.shave V h e v hu
    exact ⟨t, (min_le_min_right _ (by norm_num)).trans n⟩
  witness := by
    intro q V
    rw [broom_gate]
    obtain ⟨⟨t, ht, pos, et⟩, ⟨u, hu, neg, eu⟩⟩ := d.locale.witness V e v (z := 200) (by norm_num)
    have out (z) (ez : g (Plate.atTime q z) = 200) : 0.01 < |z| := by
      by_contra! small
      have ge : 1e8 ≤ g (Plate.atTime q z) := (d.locale.center (q := Plate.atTime q z) V e v small).2
      klinear [ge, ez]
    have front := board.width₀ i V
    exact ⟨u, by klinear [out u eu, neg], t, by klinear [out t et, pos],
      Plate.atTime_mem front hu, Plate.atTime_mem front ht, eu, et⟩
  signal m V h k := d.signal ((board.plate_eq_iff i).not.mp m) V h (by rwa [broom_gate] at k)

section
variable [AxK.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory]

lemma colors : Colors i a.b e v := by
  have c := d.course (i := i) (e := e) (v := v)
  constructor <;> rw [d.mill_eq]
  · exact fun _ _ => rfl
  · exact fun r => c.viable r
  · exact fun r => G_pos (tint_of r)
  · intro _ _ r V h
    rw [← broom_gate]
    exact c.G_eq (tint_of r) V h
  · intro q h
    exact c.early (h.imp_left (board.plate_eq_iff i).mpr)
  · intro q hi V h k
    rw [← broom_gate] at k
    have hp := (board.plate_eq_iff i).not.mpr hi
    have hg := le_trans (by norm_num : (0 : K) ≤ 10) k
    have eq : chime (B e v) q = rose i a.b e v q := c.chime_eq hp V h hg
    rw [← eq]
    obtain ⟨l, u⟩ := c.between hp V h hg
    exact ⟨l, u, fun lo top => c.late hp V h k top
        (le_trans (by klinear [show (K.real board.p : K) ^ 3 ≤ K.real board.p from
            pow_le_of_le_one p_pos.le (p_small.trans (by norm_num)) (by decide), board.scale.1])
          lo)⟩

lemma seen {r} (hr : r ∈ Veil.levels) (h : 0 < (veil i a.b e v).P r q) :
    board.viable i (q 2) ∧ q ∈ (plate i).slab 0 ∧ 0 ≤ g q ∧ K.real r < g q - 30 := by
  rw [d.mill_eq] at h
  have c := d.course (i := i) (e := e) (v := v)
  obtain ⟨V, s, k⟩ := c.seen hr h
  rw [← broom_gate]
  refine ⟨V, s, k, τ_pos ?_⟩
  rw [← c.G_eq (tint_of hr) V s]
  exact pos_of_mul_pos_right h (cleanL.bound _).1

lemma patch (h : 0 < (veil i a.b e v).P 41 q) : Patch i e X := by
  obtain ⟨V, s, k, -⟩ := d.seen (by constructor <;> norm_num) h
  obtain ⟨-, lat, r, m⟩ := d.locale.on s V k
  exact ⟨by klinear [r], lat.le, fun hi => by klinear [m hi]⟩

end

/-! ## Regularity on pose fabrics -/
open Function

local notation "μ" => Veil.fee a
local notation "dw" => Calendar.dw
local notation "rent" => a.b.slip.fee.deep

structure Budget : Prop where
  base : 0 ≤ μ
  deep : rent ≤ μ
  width : feeSpace dw ≤ μ
  lamp : Lantern.fee (Lantern.cost a) ≤ μ
  booth : Arch.Forge.boothCost dw a.w ≤ μ
  curb : dw * s 607 ≤ μ
  noise : dw * s 623 + rent ≤ μ
  beat : dw * s 270.5 ≤ μ
  stripe : dw * s 621 ≤ μ

lemma budget : Budget (a := a) := by
  constructor
  all_goals
    simp only [Veil.fee, Lantern.fee, Lantern.cost, feeSpace, Arch.Forge.boothCost,
      Arch.Forge.fee, max_le_iff]
    eprice [d.season.card.deep_pos, d.season.dw_nn, d.event.nonneg]

open Wash.Brush

local notation "route" => uncurry (f e)
local notation "loc" => uncurry (pin i a.b e)
local notation "θ" => angle (B e)

lemma run_hol (x : Fabric) : Hol route (disc μ x) :=
  (((d.lamp i).wide e).hol x).mono (disc_anti d.budget.lamp)

lemma angle_hol (x : Fabric) : Hol θ (disc μ x) :=
  (Hol.const _).mul ((d.run_hol x).apply 3)

lemma noise_hol [AxK.Theory] [ArcTheory] (x : Fabric) : HolAt (noise (B e)) x := by
  change HolAt (fun z => Arch.sticker a e (loc z) / w) x
  simp only [div_eq_mul_inv]
  have route_hol : HolAt route x := ⟨_, d.run_hol x⟩
  have step : HolAt loc x := HolAt.id.fst.pair
      (HolAt.comp ⟨_, cart_hol d.season.spin (route x)⟩ route_hol)
  exact (HolAt.comp ⟨_, (d.marks.width e).hol (loc x)⟩ step).mul (.const _)

lemma liftable [ArcTheory] [AxK.Theory] : Liftable (B e) := by
  have r : Lifts route := ((d.lamp i).wide e).lifts
  have y : Lifts θ := (LiftsOn.const _).mul (r.apply 3)
  refine ⟨?_, ?_, y, (r.apply 2).sub (d.locale.dowel.dock_lifts.comp y (fun _ _ => trivial)), ?_⟩
  · intro t; simp only [broom_D]; exact (d.season.edgeD_uniform i t).lifts
  · intro t; simp only [broom_E]; exact (d.season.edgeE_uniform i t).lifts
  · have step : Lifts loc := LiftsOn.id.fst.pair ((cart_lifts _).comp r (fun _ _ => trivial))
    change Lifts (fun z => Arch.sticker a e (loc z) / w)
    simp only [div_eq_mul_inv]
    exact ((d.marks.width e).lifts.comp step (fun _ _ => trivial)).mul (.const _)

open ZoomCalc.Cart
variable {x z : Fabric}

lemma drift [GenericTheory] (h : q ∈ (plate i).slab 0)
    {u : K} (cost : High μ (u - v)) :
    High μ (f e u q - f e v q) := by
  let δ := |u - v|
  have nn : 0 ≤ δ := abs_nonneg _
  have zero : |(0 : K)| ≤ δ := by simpa
  have small : δ ≤ 1 := (Surface.close (cost.mono d.budget.base)).le.trans (by norm_num)
  have r := ((d.lamp i).drift e).le (.inr ⟨le_refl |u - v|, zero, zero, small⟩) h
  rw [Drape.shift_zero, Drape.shift_zero] at r
  apply high_size.mp
  apply cost.of_abs_le
  rw [abs_of_nonneg (size_nonneg _)]
  exact r.trans (mul_le_of_le_one_right nn (pow_le_one₀ d.tiny.d_pos.le d.tiny.d_one))

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]

/-- Width check along the pose fabric, while inside the slab:
despite changes in spectator too, position changes at the same
high price. We use this to verify regularity for both gap (above
low clamp) and dust. -/
lemma run_step (h : Inside (plate i) μ x) (c : z ∈ disc μ x) :
    High μ (route z - route x) := by
  have sx := h x (by simp)
  rw [← sub_add_sub_cancel _ (f e z.1 x.2)]
  exact (((d.locale.shape i e z.1).high (h z c) sx).mpr c.snd).add (d.drift sx c.fst)

lemma still (h : Inside (plate i) μ x) (j) :
    Still μ μ x (fun z => route z j) :=
  ⟨(d.run_hol x).apply j, fun c => (d.run_step h c).apply j⟩

lemma angle (h : Inside (plate i) μ x) : Still μ μ x θ :=
  (d.still h 3).scl (sign_price e)

lemma clearance (h : Inside (plate i) μ x) (lo : 0.33 ≤ |θ x|) :
    Still μ μ x (clearance (B e)) := by
  refine (d.still h 2).sub («g» := fun z => dock (rail a.b) (θ z)) ?_
  have a0 := d.angle h (e := e)
  have close {z} (c : z ∈ disc μ x) := Surface.close ((a0.step c).mono d.budget.base)
  constructor
  · have sh := d.locale.shape i e x.1
    have hi : |θ x| ≤ 0.967 := by
      change |Wing.sign e * route x 3| ≤ _
      rw [abs_mul, sh.sign_abs, one_mul]
      exact (sh.pos (h x (by simp))).latitude
    let clip := fun z => max 0.32 (min 0.968 |θ z|)
    have eq : Set.EqOn clip (fun z => |θ z|) (disc μ x) := by
      intro z c; unfold clip; klinear [lo, hi, close c]
    apply (d.marks.curb (clip x) (dock_in _)).1.comp («f» := clip)
    · apply Hol.congr _ eq.symm
      rcases le_total 0 (θ x) with pos | neg
      · exact a0.hol.congr (fun _ c => by klinear [pos, lo, close c])
      · exact a0.hol.neg.congr (fun _ c => by klinear [neg, lo, close c])
    · intro z c
      rw [eq c, eq (by simp)]
      exact ((a0.step c).of_abs_le (abs_abs_sub_abs_le_abs_sub ..)).mono d.budget.curb
  · intro z c
    exact (a0.step c).of_abs_le (d.locale.dowel.dock_lip _ _)

lemma loc_step (h : Inside (plate i) μ x) (c : z ∈ disc μ x) :
    High μ (loc z - loc x) := by
  have spin : |a.b.hall.s| ≤ 1 := by rw [abs_of_pos d.tiny.s_pos]; exact d.tiny.s_one
  refine High.pair c.fst (high_size.mp ?_)
  have k : High μ (10 * size (route z - route x)) := by
    simpa using (Price.ofNat 10).mul_high (high_size.mpr (d.run_step h c))
  apply k.of_abs_le
  rw [abs_of_nonneg (size_nonneg _)]
  exact (cart_lip spin (d.ring (h z c)).2 (route x)).trans (le_abs_self _)

lemma noise [AxK.Theory] (h : Inside (plate i) μ x) : Still 0 μ x (noise (B e)) := by
  apply Still.scale (a := rent) («f» := fun z => Arch.sticker a e (loc z)) _ d.season.card.stamps.deep.low
  constructor
  · apply ((d.marks.width e).hol (loc x)).comp _ (fun _ c => (d.loc_step h c).mono d.budget.booth)
    exact Hol.id.fst.pair ((cart_hol d.season.spin (route x)).comp (d.run_hol x)
      (fun _ c => (d.run_step h c).mono d.budget.base))
  · intro z c
    have k := (high_size.mpr (d.loc_step (e := e) h c)).div
      (d.season.coins.d.pow (s 623)).low
    exact (k.of_abs_le ((d.marks.lip e (loc z) (loc x)).trans (le_abs_self _))).mono
      (by linarith only [d.budget.noise])

variable [AxK.Theory]

lemma surface : Surface (plate i) S μ μ (B e) where
  calm := d.calm
  liftable := d.liftable
  base := d.budget.base
  «rent» := le_rfl
  beat := (d.season.coins.d.pow (s 270.5)).low.mono d.budget.beat
  seam := by
    change Low _ (K.real board.p ^ 6)
    rw [← map_pow]
    exact (ExactPrice.real (pow_ne_zero _ board.pos.ne')).low.mono d.budget.base
  stripe := (d.season.coins.d.pow (s 621)).low.mono d.budget.stripe
  pos _ _ := d.pos ..
  low t x := by
    rw [width, broom_E]
    exact (d.season.edge_low i t x.1 x.2).mono
      ((d.season.burden_deep i).le.trans d.budget.deep)
  height_still t x := by
    unfold height
    simp_rw [broom_D]
    exact ⟨((d.season.edgeD_uniform i t).hol x).mono (disc_anti d.budget.width),
      fun c => d.season.edgeD_high i t c.fst c.snd⟩
  width_still t x := by
    unfold width
    simp_rw [broom_E]
    exact ⟨((d.season.edgeE_uniform i t).hol x).mono (disc_anti d.budget.width),
      fun c => d.season.edgeE_high i t c.fst c.snd⟩
  angle_still := d.angle
  clearance_still := d.clearance
  noise_still := d.noise
  angle_hol x := ⟨_, d.angle_hol x⟩
  noise_hol := d.noise_hol

lemma year : Veil.Year i (stick i) a.b μ where
  good e v := by
    rw [d.mill_eq]
    exact d.course.good (d.surface.ready v) (fun _ => rfl)
  wide e := by rw [d.mill_eq]; exact d.surface.wide
  render hl _ := d.render hl
  opposite hp _ r _ _ := d.opposite hp r
  az k _ := d.az k
  rev k _ := d.rev k

end

end Day

/-! ## Across years -/
section
variable [ArcTheory] [IntegrationTheory]
  {i : Track} {p : Province} {a a' : Stagebill}
  (d : Day p a) (d' : Day p a')
  {q : Q K} {e : Bool} {v : K}

omit [Request] [Design] [Forecast] [Block] [Grain] [Tube] [Aperture] [Vista] [Bell]
  [AlmanacTables] [Desk] [Calendar] in
lemma sill_step (g : Gate) {r r' y y' : K} {h} (rad : High h (r' - r)) (angle : High h (y' - y)) :
    High h (sill i g r' y' - sill i g r y) := by
  have gap : High h (r' - dock g.rail y' - (r - dock g.rail y)) := by
    rw [sub_sub_sub_comm]
    exact rad.sub (angle.of_abs_le (g.dock_lip y' y))
  unfold sill
  split
  · exact gap
  have m := abs_min_sub_min_le_max (r' - dock g.rail y') (y' - 0.47)
    (r - dock g.rail y) (y - 0.47)
  rw [sub_sub_sub_cancel_right] at m
  exact (le_max_iff.mp m).elim gap.of_abs_le angle.of_abs_le

include d d'

/-- At any fixed slab label, gate depth is stable across years:
the position changes very little even relative to stripe, and
rail doesn't change at all. -/
lemma gate_step (same : Lantern.Abides (stick i) a.b a'.b) (hq : q ∈ (plate i).slab 0) :
    High 0 (gate i a'.b e v q - gate i a.b e v q) := by
  have align : rail a'.b = d.locale.dowel.rail := by
    change rail a'.b = rail a.b
    rw [rail, rail, d.event.card, d'.event.card]
    rfl
  rw [gate_eq i align, d.locale.gate_eq, d'.event.hall.trans d.event.hall.symm, ← sub_div]
  let h := Calendar.dw * s 621
  have run_step : High h (run i a'.b e v q - run i a.b e v q) :=
    (same.run e v hq).high (by
      unfold h Lantern.depth
      eprice [d.season.card.x_base, d.season.dw_nn, a.b.slip.pos])
  rw [← sub_self h]
  apply High.div _ (d.season.coins.d.pow (s 621)).low
  apply sill_step _ (run_step.apply 2)
  rw [← mul_sub]
  simpa using (sign_price e).mul_high (run_step.apply 3)

lemma gate_cross [AxK.Theory] [GenericTheory]
    (same : Lantern.Abides (stick i) a.b a'.b)
    (h : 0 < (veil i a'.b e v).P 42.4 q) :
    (veil i a.b e v).G 42.2 q = 1 := by
  obtain ⟨V, hq, -, s⟩ := d'.seen (by constructor <;> norm_num) h
  have k := Surface.close (gate_step d d' (e := e) (v := v) same hq)
  rw [d.colors.G (by constructor <;> norm_num) V hq]
  exact τ_one (by klinear [s, k])

end

end Paint

end

/-! ## Assembly -/
section
namespace Paint
open ZoomCalc Silo

public theorem single [Request] [Design] [Forecast] [Block] [Grain] [Tube] [Screen]
    [Aperture] [Vista] [Bell] [Rider] [Once] : Single := Once.single

attribute [local instance] mill

variable [Request] [Design] [Forecast] [Block] [Grain] [Tube]
  [Aperture] [Vista] [Bell] [Rider]
  [Geod.RoundTheory] [Margin] [T.Ridge] [T.Glide.Loop] [T.Glide.Cap]
  [T.Bridge.Outlook] [Province.Trust] [Shelf] [Forecast.Ready]
  [Arch.Fastener] [Bay.Pay] [PaidLantern] [OrbitalTheory]

lemma day [AlmanacTables] [Zoom] [Desk] [Calendar]
    {p : Province} {a : Stagebill} (hp : p.OK) (ha : a.OK p) :
    Day p a where
  event := ha
  tiny := ha.hall.symm ▸ tiny hp
  season := Aeon.season hp ha
  lamp i := (PaidLantern.ok hp (stick i) (board.ready i)).glows ha
  follows i := (OrbitalTheory.orbital hp (PaidLantern.ok hp (stick i) (board.ready i))).follows ha
  marks := Arch.Fastener.markers hp ha
  dust := Bay.Pay.ready hp ha

public theorem supply [ArcTheory] [IntegrationTheory] [ElemTheory] [GenericTheory] [AxK.Theory] : Once where
  single := {
    tests := by
      intro _ _ _ _ p hp i
      exact {
        year := fun ha => (day hp ha).year
        gate := fun hn _ _ _ _ => gate_cross (day hp hn.y) (day hp hn.z)
          ((PaidLantern.ok hp (stick i) (board.ready i)).abides hn)
      }
    patch := by
      intro _ _ _ _ p hp _ ha _ _ _ _
      exact (day hp ha).patch
  }
  colors := by
    intro _ _ _ _ p a hp ha _ _ _
    exact (day hp ha).colors

end Paint
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.Drape.Paint.mill
  SmoothBranching.ADS.Ext.Relay.Bridge.Drape.Paint.supply
  SmoothBranching.ADS.Ext.Relay.Bridge.Drape.Paint.single

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Drape
