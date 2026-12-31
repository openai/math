module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Patches

/-!
# Seat and hall

One seat per marker pair (signal, dummy). A seat lives at one ordinary
patch, belongs to one side, and owns an arc of pitches (including pitch
zero if axis seat). Its regular age, horizontal temperature in relative
case, is observed on the arc in the mask.

This is data independent of widths, except for the hidden signals at axis
seats (splittings) and the associated clearing integers, here packaged
as the gear.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter
open scoped Classical Topology

structure Seat where
  patch : Patch
  low : Bool
  arc : Set ℝ
  τ : ℝ → ℝ
  /-- Frame radius. -/
  σ : ℝ

namespace Seat

variable (s : Seat)

/-- Ordinary pull factor. -/
def h (y : ℝ) := if s.low then Real.exp (-y) else 1

lemma h_pos (y) : 0 < s.h y := by unfold h; split <;> positivity

@[fun_prop] lemma continuous_h : Continuous s.h := by
  cases e : s.low <;> unfold h <;> simp [e]
  · exact continuous_const
  · exact Real.continuous_exp.comp continuous_neg

/-- Color none is the raw color. -/
def color : Option Bool :=
  if s.patch = .rel then some s.low else none

structure Nice (D : Deck) : Prop where
  mem : s.patch ∈ D.patches
  axis {i p} : s.patch = .axis i p → s.low = i ∧ 0 ∈ s.arc
  short : ∃ a b, b - a < 1 / 10 ∧ s.arc ⊆ Set.Icc a b
  span : ∀ y ∈ s.arc, |y| ≤ D.span
  measurable : MeasurableSet s.arc
  continuous : Continuous s.τ
  cap (y) : s.τ y ∈ Set.Icc 0 2
  pos : 0 < s.σ

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {k : ℕ}

def life (a : Patch) : Set (a.X C k) :=
  {z | a = s.patch ∧ a.y z ∈ s.arc ∧ a.Mask z}

def depth (a : Patch) : a.X C k → ℝ :=
  (s.life a).indicator (fun z => s.h (a.y z) * s.τ (a.y z))

variable {s} {a : Patch} {z : a.X C k}

lemma depth_of (hz : z ∈ s.life a) : s.depth a z = s.h (a.y z) * s.τ (a.y z) :=
  Set.indicator_of_mem hz _

lemma depth_off (hz : z ∉ s.life a) : s.depth a z = 0 :=
  Set.indicator_of_notMem hz _

namespace Nice
variable {D : Deck} (n : s.Nice D)
include n

lemma zone (hz : z ∈ s.life a) : z ∈ D.zone a :=
  ⟨hz.1 ▸ n.mem, n.span _ hz.2.1⟩

lemma meas (a) : MeasurableSet (s.life (C:=C) (k:=k) a) :=
  (show MeasurableSet {_x : a.X C k | a = s.patch} from by by_cases a = s.patch <;> simp [*]).inter ((a.measurable_y n.measurable).inter a.measurable_mask)

lemma nonneg (a) (z : Patch.X C k a) : 0 ≤ s.depth a z :=
  Set.indicator_nonneg (fun _ _ => mul_nonneg (s.h_pos _).le (n.cap _).1) _

lemma thickness (a) (z : Patch.X C k a) :
    a.fee s.low (a.y z) * s.depth a z ≤ 2 := by
  by_cases hz : z ∈ s.life a
  · rw [depth_of hz, ← mul_assoc, show a.fee s.low (a.y z) * s.h (a.y z) = 1 from ?_, one_mul]
    · exact (n.cap _).2
    cases a
    · simp [Patch.fee, h]; split <;> simp [← Real.exp_add]
    · simp [Patch.fee, Patch.y, h, (n.axis hz.1.symm).1]
  · rw [depth_off hz]; simp

end Nice

/-- Constant temperature on an axis patch when matching. -/
def axisDepth (s : Seat) (j : Bool) (p : Nat.Primes) :=
  if s.patch = .axis j p then s.τ 0 else 0

lemma Nice.axis_depth {D} (n : s.Nice D) (j p) (z : (Patch.axis j p).X C k) :
    s.depth (.axis j p) z = s.axisDepth j p := by
  unfold axisDepth
  split
  · rename_i e
    rw [depth_of ⟨e.symm, (n.axis e).2, trivial⟩]
    simp [Patch.y, h]
  · rename_i e
    exact depth_off fun hz => e hz.1.symm

end Seat

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1}

/-- The exponent associated to a seat color. -/
def expo (B : Movie K n 1) : Option Bool → ℤ
| none => 0
| some true => B.d
| some false => -(B.d : ℤ)

/-- The block size in words. -/
def block (n : ℕ) : ℝ := n * n

/-- The number of hidden words. -/
def bulk (n : ℕ) : ℝ := (n + (n+1)) * n

lemma block_pos (n : ℕ) [NeZero n] : 0 < block n := by
  have := NeZero.pos n
  unfold block; positivity

structure Gear (B : Movie K n 1) where
  den : Nat.Primes → ℕ
  pair (p : Nat.Primes) (k : ℕ) : B.C.Pair B.D n 1 k

namespace Gear

structure Valid (g : Gear B) : Prop where
  pos (p) : 0 < g.den p
  zero : B.τ.w = 0 → ∀ p k, g.den p = 1 ∧ (g.pair p k).ver = B.Y.kick B.τ k
  split : B.τ.w < 0 → ∀ p ∈ B.C.split, ∀ k, B.Y.Splits B.τ p (g.den p) (g.pair p k)

lemma acquire (h : B.SW) : ∃ g : Gear B, g.Valid := by
  rcases h.weight.eq_or_lt with e|e
  · exact ⟨⟨fun _ => 1, fun _ k => ⟨0,B.Y.kick B.τ k⟩⟩,
      fun _ => Nat.one_pos, fun _ _ _ => ⟨rfl,rfl⟩,
      fun h => (h.ne e).elim⟩
  · have (p : Nat.Primes) : ∃ a : ℕ, 0 < a ∧ ∀ k, ∃ R : B.C.Pair B.D n 1 k,
        p ∈ B.C.split → B.Y.Splits B.τ p a R := by
      by_cases hp : p ∈ B.C.split
      · simpa [hp] using h.positive e p hp
      · exact ⟨1,Nat.one_pos,fun _ => ⟨⟨0,0⟩,fun h => (hp h).elim⟩⟩
    choose den hd H using this
    choose R hR using H
    exact ⟨⟨den,R⟩,hd,fun h => (e.ne h).elim,fun _ _ hp _ => hR _ _ hp⟩

/-- Clearing multiplier. -/
def m (g : Gear B) : Patch → ℕ
| .rel => 1
| .axis _ p => g.den p

lemma Valid.m {g : Gear B} (h : g.Valid) (a) : 0 < g.m a := by
  cases a
  · exact Nat.one_pos
  · exact h.pos _

end Gear

namespace Seat

/-- If true seat is of kind D rather than C. -/
def right (s : Seat) (B : Movie K n 1) : Bool :=
  decide (B.τ.w < 0) && !s.low

/-- Complex glow from seat color to raw color. -/
def glow (s : Seat) (B : Movie K n 1) (y : ℝ) :=
  Real.exp ((expo B s.color : ℝ) * y)

/-- Squared weight. -/
def weight (s : Seat) (g : Gear B) (y : ℝ) : ℝ :=
  (g.m s.patch / (s.σ * s.glow B y)) ^ 2

/-- The cost scale (`h` times the weight). -/
def cost (s : Seat) (g : Gear B) (y : ℝ) := s.h y * s.weight g y

lemma glow_pos (s : Seat) (B : Movie K n 1) (y) : 0 < s.glow B y := Real.exp_pos _

@[fun_prop] lemma continuous_glow (s : Seat) (B : Movie K n 1) : Continuous (s.glow B) := by
  unfold glow; fun_prop

@[fun_prop] lemma continuous_weight (s : Seat) (g : Gear B) : Continuous (s.weight g) := by
  by_cases h : s.σ = 0
  · unfold weight; simp [h, continuous_const]
  · exact (continuous_const.div (continuous_const.mul (s.continuous_glow B))
      (fun _ => mul_ne_zero h (s.glow_pos ..).ne')).pow _

@[fun_prop] lemma continuous_cost (s : Seat) (g : Gear B) : Continuous (s.cost g) :=
  s.continuous_h.mul (s.continuous_weight g)

lemma Nice.weight {s : Seat} {D} (h : s.Nice D) {g : Gear B} (hg : g.Valid) (y) :
    0 < s.weight g y := pow_pos (div_pos (by exact_mod_cast hg.m _) (mul_pos h.pos (s.glow_pos ..))) _

end Seat

structure Hall (B : Movie K n 1) (T : Type) extends Deck where
  seat : T → Seat
  gear : Gear B
  /-- Temperature unit, relevant to the capacity price. -/
  t : ℝ
  /-- Catalyst cap per block size. -/
  cap : ℝ
  /-- Kernel cost. -/
  tax : ℝ

namespace Hall

variable {T : Type} (H : Hall B T)

structure Sound : Prop where
  seat (s) : (H.seat s).Nice H.toDeck
  gear : H.gear.Valid
  split : ∀ p ∈ H.primes, p ∈ B.C.split
  pos : 0 < H.t
  cap : 0 ≤ H.cap
  tax : 0 ≤ H.tax

lemma Sound.good {H : Hall B T} (h : H.Sound) {p} (hp : p ∈ H.primes) : p ∈ B.C.good :=
  (h.split _ hp).1

lemma Sound.cost {H : Hall B T} (h : H.Sound) (s y) : 0 < (H.seat s).cost H.gear y :=
  mul_pos ((H.seat s).h_pos _) ((h.seat s).weight h.gear _)

/-- Rank inequality RHS. -/
def target (δ h : ℝ) :=
  H.t * (h + block n * H.cap) + δ

/-- Desk budget after multiplying by the square of the temperature unit. -/
def ceiling (δ h v : ℝ) :=
  H.t * (v + block n * H.cap) + H.t * (H.tax * H.t) * (h + v) + δ

end Hall

end OAI.NumberTheory.Langlands.BlochKato.SW
