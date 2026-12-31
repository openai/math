module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BTune
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tone clock, modulation, charges

Low-level data of tone packets in an optical aiming step (ADS breact).

A packet has a single clock: one (relatively) slow masking variable,
and four carrier variables with much faster frequency scale. Recall
that actual fields are written with the clock variable denoting
*additional shift*. Demodulated fields use the variable for *total
phase*: `Clock Key`, in either case.

For each stamp `i` (e.g. a contribution to be squared), carriers are
tagged by lattice labels `k`. Their physical directions are timelike,
with redshift determined by the stamp's aperture. To avoid
interference, disjoint mask windows are assigned to stamp-label pairs.
The key algebra here:

* Each term has a formal tone charge, a signed multiplicity per stamp;
* a charged scalar satisfies a selection rule at each point (`Morph`):
zero unless the stamp is active and the mask and timelike condition
match a label, in which case its dependence on carrier phase is given
by the corresponding character;
* uncharged scalars are independent of carrier phase;
* this typing is closed under products with addition of charges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate

/-- Packet shape for all tones together. -/
abbrev Voice.tone : Voice := ⟨1, fun _ => 5, 0⟩

namespace Tuning

variable [Zoom]

/-! ## Mask and carrier phases -/

abbrev Key := Fin 5

def roll (mask : K) (carrier : K4) : Clock Key :=
  Fin.cons mask carrier

def back (X : Clock Key) : K4 := fun i => X i.succ

section

variable (t u : K) (y z : K4) (X : Clock Key)

@[simp] theorem roll_head : roll t y 0 = t := rfl

@[simp] theorem roll_succ (i : Fin 4) : roll t y i.succ = y i := Fin.cons_succ ..

@[simp] theorem back_roll : back (roll t y) = y := funext fun _ => roll_succ ..

@[simp] theorem roll_back : roll (X 0) (back X) = X := Fin.cons_self_tail ..

theorem roll_surj : ∃ a b, roll a b = X := ⟨_, _, roll_back _⟩

@[simp] theorem roll_zero : roll 0 0 = 0 := roll_back 0

theorem roll_add : roll (t + u) (y + z) = roll t y + roll u z := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  simp only [Pi.add_apply, roll_succ]

theorem roll_neg : roll (-t) (-y) = - roll t y := by
  rw [eq_neg_iff_add_eq_zero, ← roll_add, neg_add_cancel, neg_add_cancel, roll_zero]

theorem roll_sub : roll (t - u) (y - z) = roll t y - roll u z := by
  simp only [sub_eq_add_neg, roll_add, roll_neg]

end

structure Scale where
  delta : K
  hard : K
  mask : K

/-- Background for tone carriers. `nom` is a nominal metric, and the
carriers are plane waves in the coordinates `map`. -/
structure Scene where
  scale : Scale
  nom : K4 → Matrix (Fin 4) (Fin 4) K
  map : K4 → K4

namespace Scene

variable (s : Scene)

/-- Physical clock phase. -/
def shift (x : K4) : Clock Key :=
  roll (s.scale.mask * x 0) (s.scale.hard • s.map x)

def jac (x : K4) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j => difZ s.map x (Pi.single j 1) i

/-- Normalized carrier covector for lattice label `k`. -/
def carrier (x k : K4) : K4 :=
  s.scale.delta • ((s.jac x)ᵀ *ᵥ k)

def quad (x p : K4) : K := p ⬝ᵥ ((s.nom x)⁻¹ *ᵥ p)

structure Lit (ℓ : ℝ) (x k : K4) : Prop where
  exact : ExactPrice 0 (s.carrier x k)
  timelike : s.quad x (s.carrier x k) < 0
  price : ExactPrice (2 * ℓ) (s.quad x (s.carrier x k))

theorem Lit.ne_zero {s : Scene} {ℓ : ℝ} {x k : K4} (h : s.Lit ℓ x k) : k ≠ 0 := by
  rintro rfl
  exact h.exact.ne_zero (by rw [carrier, Matrix.mulVec_zero, smul_zero])

end Scene

/-! ## Mask slots -/

structure Badge (ι : Type) where
  slot : ι → K4 → Set K
  aperture : ι → ℝ

variable {ι : Type}

def Badge.Disjoint (b : Badge ι) : Prop :=
  ∀ ⦃i i' : ι⦄ ⦃k k' : K4⦄ ⦃t : K⦄, t ∈ b.slot i k → t ∈ b.slot i' k' → i = i' ∧ k = k'

/-! ## Charge selection rule -/

section
omit [Zoom]

open Classical

/-- Charge concentrated at a single stamp. -/
def mark (i : ι) (n : ℤ) : ι → ℤ :=
  Pi.single i n

theorem mark_eq_single [DecidableEq ι] (i : ι) (n : ℤ) : mark i n = Pi.single i n := by
  unfold mark
  congr!

@[simp] theorem mark_self (i : ι) (n : ℤ) : mark i n i = n := Pi.single_eq_same ..

@[simp] theorem mark_zero (i : ι) : mark i 0 = 0 := Pi.single_zero ..

@[simp] theorem mark_eq_zero {i : ι} {n : ℤ} : mark i n = 0 ↔ n = 0 :=
  ⟨fun h => (mark_self i n).symm.trans <| congrFun h i, fun h => by rw [h, mark_zero]⟩

theorem mark_add (i : ι) (n m : ℤ) : mark i (n + m) = mark i n + mark i m := Pi.single_add ..

theorem mark_neg (i : ι) (n : ℤ) : mark i (-n) = -mark i n := Pi.single_neg ..

end

/-- Admissible carrier harmonic given charge, location and mask phase. -/
def Paid (s : Scene) (b : Badge ι) (keys : Set ι)
    (tone : ι → ℤ) (x : K4) (t : K) (j : K4) : Prop :=
  (tone = 0 ∧ j = 0) ∨
  ∃ i ∈ keys, ∃ n : ℤ, n ≠ 0 ∧ tone = mark i n ∧
    ∃ k, t ∈ b.slot i k ∧ s.Lit (b.aperture i) x k ∧ j = n • k

/-- Charge selection rule for demodulated scalars. -/
def Morph (s : Scene) (b : Badge ι) (keys : Set ι)
    (tone : ι → ℤ) (x : K4) (t : K) (f : K4 → KC) : Prop :=
  f = 0 ∨ ∃ j, Paid s b keys tone x t j ∧ ∀ y, f y = waveZ j y * f 0

/-- Charge selection rule and quiet off-air. -/
structure Song (s : Scene) (b : Badge ι) (keys : Set ι) (air : Set K4)
    (tone : ι → ℤ) (x : K4) (F : Clock Key → KC) : Prop where
  morph (t : K) : Morph s b keys tone x t (fun y => F (roll t y))
  mute : x ∉ air → ∀ X, F X = F 0

variable {s : Scene} {b : Badge ι} {keys : Set ι} {air : Set K4} {v w : ι → ℤ}
  {x : K4} {t : K} {j j' : K4}

namespace Paid

theorem zero : Paid s b keys 0 x t 0 := .inl ⟨rfl, rfl⟩

theorem slot {i : ι} (hi : i ∈ keys) (n : ℤ) {k : K4} (ht : t ∈ b.slot i k)
    (hl : s.Lit (b.aperture i) x k) :
    Paid s b keys (mark i n) x t (n • k) := by
  by_cases hn : n = 0
  · rw [hn, mark_zero, zero_smul]
    exact zero
  exact .inr ⟨i, hi, n, hn, rfl, k, ht, hl, rfl⟩

theorem eq_zero_iff (h : Paid s b keys v x t j) : j = 0 ↔ v = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, -, n, hn, rfl, k, -, hl, rfl⟩
  · exact iff_of_true rfl rfl
  · exact iff_of_false (smul_ne_zero hn hl.ne_zero) (mt mark_eq_zero.mp hn)

theorem on_slot (hd : b.Disjoint) (h : Paid s b keys v x t j)
    {i : ι} {k : K4} (ht : t ∈ b.slot i k) : j = (v i) • k := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i', -, n, -, rfl, k', ht', -, rfl⟩
  · rw [Pi.zero_apply, zero_smul]
  rcases hd ht ht' with ⟨rfl, rfl⟩
  rw [mark_self]

theorem unique (hd : b.Disjoint) (h : Paid s b keys v x t j) (h' : Paid s b keys v x t j') :
    j = j' := by
  rcases h' with ⟨rfl, rfl⟩ | ⟨i, -, n, -, rfl, k, ht, -, rfl⟩
  · exact h.eq_zero_iff.mpr rfl
  rw [h.on_slot hd ht, mark_self]

theorem neg (h : Paid s b keys v x t j) : Paid s b keys (-v) x t (-j) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, hi, n, -, rfl, k, ht, hl, rfl⟩
  · rw [neg_zero, neg_zero]; exact zero
  rw [← mark_neg, ← neg_smul]
  exact slot hi _ ht hl

theorem add (hd : b.Disjoint) (h : Paid s b keys v x t j) (h' : Paid s b keys w x t j') :
    Paid s b keys (v+w) x t (j+j') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, hi, n, -, rfl, k, ht, hl, rfl⟩
  · rwa [zero_add, zero_add]
  rcases h' with ⟨rfl, rfl⟩ | ⟨i', -, m, -, rfl, k', ht', -, rfl⟩
  · rw [add_zero, add_zero]
    exact slot hi _ ht hl
  rcases hd ht ht' with ⟨rfl, rfl⟩
  rw [← mark_add, ← add_smul]
  exact slot hi _ ht hl

end Paid

namespace Morph

variable {f g : K4 → KC}

theorem zero : Morph s b keys v x t 0 := .inl rfl

theorem const (c : KC) : Morph s b keys 0 x t (fun _ => c) :=
  .inr ⟨_, Paid.zero, fun _ => by rw [waveZ_zero_left, one_mul]⟩

theorem add (hd : b.Disjoint) (h : Morph s b keys v x t f) (h' : Morph s b keys v x t g) :
    Morph s b keys v x t (f+g) := by
  rcases h with rfl | ⟨j, hj, hf⟩
  · rwa [zero_add]
  refine .inr ⟨j, hj, fun y => ?_⟩
  rcases h' with rfl | ⟨j', hj', hg⟩
  · rw [add_zero]; exact hf y
  rw [Pi.add_apply, Pi.add_apply, hf y, hg y, hj.unique hd hj', mul_add]

theorem «conj» (h : Morph s b keys v x t f) :
    Morph s b keys (-v) x t (fun y => conj (f y)) := by
  rcases h with rfl | ⟨j, hj, hf⟩
  · exact .inl (funext fun _ => map_zero _)
  exact .inr ⟨-j, hj.neg, fun y => by dsimp only; rw [hf y, map_mul, conj_waveZ]⟩

theorem mul (hd : b.Disjoint) (h : Morph s b keys v x t f) (h' : Morph s b keys w x t g) :
    Morph s b keys (v+w) x t (f*g) := by
  rcases h with rfl | ⟨j, hj, hf⟩
  · rw [zero_mul]; exact zero
  rcases h' with rfl | ⟨j', hj', hg⟩
  · rw [mul_zero]; exact zero
  refine .inr ⟨_, hj.add hd hj', fun y => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, hf y, hg y, waveZ_add_left]
  exact mul_mul_mul_comm ..

theorem smul (c : KC) (h : Morph s b keys v x t f) :
    Morph s b keys v x t (c • f) := by
  rcases h with rfl | ⟨j, hj, hf⟩
  · rw [smul_zero]; exact zero
  refine .inr ⟨j, hj, fun y => ?_⟩
  change c * f y = _ * (c * f 0)
  rw [hf y, mul_left_comm]

/-- Neutrality in this slot. -/
theorem quiet (h : Morph s b keys 0 x t f) (y : K4) : f y = f 0 := by
  rcases h with rfl | ⟨j, hj, hf⟩
  · rfl
  rw [hf y, hj.eq_zero_iff.mpr rfl, waveZ_zero_left, one_mul]

theorem zero_of_const (h : Morph s b keys v x t f) (hc : ∀ y, f y = f 0)
    (hv : v ≠ 0) : f = 0 := by
  rcases h with rfl | ⟨j, hj, hf⟩
  · rfl
  obtain ⟨y, hy⟩ := exists_waveZ_neg_one (mt hj.eq_zero_iff.mp hv)
  have he : -(f 0) = f 0 := by rw [← neg_one_mul, ← hy, ← hf, hc]
  have hz : f 0 = 0 := neg_eq_self.mp he
  funext y
  exact (hc y).trans hz

end Morph

namespace Song

variable {F G : Clock Key → KC}

theorem zero : Song s b keys air v x 0 := ⟨fun _ => Morph.zero, fun _ _ => rfl⟩

theorem const (c : KC) : Song s b keys air 0 x (fun _ => c) :=
  ⟨fun _ => Morph.const _, fun _ _ => rfl⟩

theorem add (hd : b.Disjoint) (h : Song s b keys air v x F) (h' : Song s b keys air v x G) :
    Song s b keys air v x (F + G) :=
  ⟨fun t => (h.morph t).add hd (h'.morph t),
   fun hx X => congrArg₂ (· + ·) (h.mute hx X) (h'.mute hx X)⟩

theorem «conj» (h : Song s b keys air v x F) :
    Song s b keys air (-v) x (fun X => conj (F X)) :=
  ⟨fun t => (h.morph t).conj, fun hx X => congrArg _ (h.mute hx X)⟩

theorem mul (hd : b.Disjoint) (h : Song s b keys air v x F) (h' : Song s b keys air w x G) :
    Song s b keys air (v+w) x (F * G) :=
  ⟨fun t => (h.morph t).mul hd (h'.morph t),
   fun hx X => congrArg₂ (· * ·) (h.mute hx X) (h'.mute hx X)⟩

theorem smul (c : KC) (h : Song s b keys air v x F) :
    Song s b keys air v x (c • F) :=
  ⟨fun t => (h.morph t).smul c,
   fun hx X => congrArg (c * ·) (h.mute hx X)⟩

theorem zero_of_mute (h : Song s b keys air v x F) (hx : x ∉ air) (hv : v ≠ 0) : F = 0 := by
  have hm := h.mute hx
  funext X
  obtain ⟨t, y, rfl⟩ := roll_surj X
  exact congrFun ((h.morph t).zero_of_const (fun z => (hm _).trans (hm _).symm) hv) y

end Song

/-! ## Scales -/

variable [Request] [Design] [Forecast]

structure Scale.Good (y : Year) (j : Year.Rank) (c : Scale) : Prop where
  delta_pos : 0 < c.delta
  delta : ExactPrice (y.aim j 100000) c.delta
  hard_pos : 0 < c.hard
  hard : ExactPrice (-y.aim j 400000) c.hard
  mask_pos : 0 < c.mask
  mask : ExactPrice (-y.aim j 200000) c.mask

structure Badge.Good (y : Year) (j : Year.Rank) (b : Badge ι) : Prop where
  disjoint : b.Disjoint
  wide {i k t u} : t ∈ b.slot i k → High (y.aim j 135000) u → t + u ∈ b.slot i k
  lattice {i k t} : t ∈ b.slot i k → ∀ r, IntK (k r)
  price {i k t} : t ∈ b.slot i k → Price (-y.aim j 120000) k
  aperture (i) :
    y.aim j 10000 ≤ b.aperture i ∧ b.aperture i ≤ 2 * y.aim j 10000

end Tuning

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
