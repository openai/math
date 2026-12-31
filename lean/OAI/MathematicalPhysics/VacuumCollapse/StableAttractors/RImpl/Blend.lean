module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Blending cone directions

Directional partitions, for both Grid (Sobolev) and CK extensions.

A grid of direction vectors in the unit cube at mesh a/2. Partition
weights given by successive differences of smooth fog cutoffs for
the sets admitting one of the first i directions. Thus uniform
derivative bounds, and periods of the input domains remain periods.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RImpl

set_option autoImplicit false

open Torus Set Filter
open scoped Topology ContDiff Accelerate FastAdditive

/-- Input data for the directional partition of unity. -/
structure Blend (d : ℕ) where
  sets : Set (Set (X d))
  dirs : Set (X d)
  r : ℝ
  a : ℝ
  rp : 0 < r
  rl : r ≤ 1
  ap : 0 < a
  al : a ≤ 1

variable {d : ℕ}

namespace Blend
open scoped Price VPrice

variable (b : Blend d)

/-! ### Direction grid -/

def width := ⌊4/b.a⌋₊ + 1

def N := Fintype.card (Fin d → Fin b.width)

theorem count : (b.N : ℝ) ≤ 5^d * b.a⁻¹ ^ d := by
  rw [N, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, ← mul_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
  unfold width
  price only [b.ap, b.al]

def index : (Fin d → Fin b.width) ≃ Fin b.N :=
  Fintype.equivFin _

def vec (i : Fin b.N) : X d :=
  fun j => ((b.index.symm i j).val : ℝ) * (b.a / 2) - 1

theorem vec_bound (i) : ‖b.vec i‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  unfold vec
  have hi : (b.index.symm i j).val ≤ ⌊4/b.a⌋₊ :=
    Nat.le_of_lt_succ (b.index.symm i j).isLt
  price only [hi, b.ap]

theorem vec_net (v : X d) (hv : ‖v‖ ≤ 1) :
    ∃ i, dist (b.vec i) v ≤ b.a / 2 := by
  obtain hc := (pi_norm_le_iff_of_nonneg zero_le_one).mp hv
  have aux (j) : ∃ n : Fin b.width, dist ((n.val : ℝ) * (b.a/2) - 1) (v j) ≤ b.a/2 := by
    have h : ⌊2*(v j+1)/b.a⌋₊ < b.width :=
      Nat.lt_succ_of_le (Nat.floor_mono (by price only [hc j, b.ap]))
    exact ⟨⟨_, h⟩, show dist ((⌊2*(v j+1)/b.a⌋₊ : ℝ) * (b.a/2) - 1) (v j) ≤ b.a/2 by
      price only [hc j, b.ap]⟩
  choose n hn using aux
  refine ⟨b.index n, (dist_pi_le_iff (half_pos b.ap).le).mpr ?_⟩
  simpa only [vec, Equiv.symm_apply_apply] using hn

/-! ### Direction sets and smooth partition -/

def ShiftOK (x w : X d) : Prop :=
  w ∈ b.dirs ∧ ∀ s ∈ b.sets, ∀ y ∈ closure s, dist y x ≤ b.r →
    ∀ t ∈ Ioc (0 : ℝ) b.r, y + t • w ∈ interior s

def Good : Prop :=
  ∀ x, ∃ v, ‖v‖ ≤ 1 ∧ ∀ w, dist w v ≤ b.a → b.ShiftOK x w

/-- Where this direction works. Making success conditional on Good lets us
construct a partition unconditionally. -/
def patch (i : Fin b.N) : Set (X d) :=
  {x | b.Good → ∀ w, dist w (b.vec i) ≤ b.a / 2 → b.ShiftOK x w}

theorem cover (x : X d) : ∃ i, x ∈ b.patch i := by
  by_cases h : b.Good
  · obtain ⟨v, hv, h⟩ := h x
    obtain ⟨i, hi⟩ := b.vec_net v hv
    exact ⟨i, fun _ w hw => h w (by vprice only [hw, hi])⟩
  · obtain ⟨i, _⟩ := b.vec_net 0 (by simp)
    exact ⟨i, fun h' => (h h').elim⟩

def stage (n : ℕ) : Set (X d) :=
  {x | ∃ i : Fin b.N, i.val < n ∧ x ∈ b.patch i}

def haze (n : ℕ) := fog (b.stage n) (b.r/8)

def weight (i : Fin b.N) (x) := b.haze (i.val+1) x - b.haze i.val x

private theorem hp : 0 < b.r/8 := by price only [b.rp]

theorem nonneg (i) (x) : 0 ≤ b.weight i x :=
  sub_nonneg.mpr (fog_mono (s := b.stage i.val) (t := b.stage (i.val+1)) b.hp
    (fun _ ⟨j, hj, h⟩ => ⟨j, Nat.lt_succ_of_lt hj, h⟩) x)

theorem smooth (i) : ContDiff ℝ ∞ (b.weight i) :=
  (fog_contDiff b.hp _).sub (fog_contDiff b.hp _)

theorem partition (x) : ∑ i, b.weight i x = 1 := by
  have h0 : b.haze 0 x = 0 :=
    fog_eq_zero b.hp (fun _ ⟨_, h, _⟩ => (Nat.not_lt_zero _ h).elim)
  obtain ⟨i, hi⟩ := b.cover x
  have hN : b.haze b.N x = 1 := fog_of_mem b.hp ⟨i, i.2, hi⟩
  change ∑ i : Fin b.N, (b.haze (i.val+1) x - b.haze i.val x) = 1
  rw [Fin.sum_univ_eq_sum_range (fun j => b.haze (j+1) x - b.haze j x),
    Finset.sum_range_sub (fun j => b.haze j x), hN, h0, sub_zero]

theorem near (i) {x} (hx : x ∈ tsupport (b.weight i)) :
    ∃ y ∈ b.patch i, dist y x ≤ b.r/2 := by
  obtain ⟨p, hp, hpx⟩ := Metric.mem_closure_iff.mp hx (b.r/8) b.hp
  by_contra! hn
  apply hp
  refine sub_eq_zero.mpr (fog_shift_eq b.hp fun z hz => ?_)
  constructor
  · rintro ⟨j, hj, h⟩
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with hji | hji
    · obtain rfl := Fin.ext hji
      vprice only [hpx, hz, hn _ h]
    exact ⟨j, hji, h⟩
  · exact fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩

theorem weight_bound (d k : ℕ) : ∃ C > (0 : ℝ), ∀ (b : Blend d) (i) (x) (w : List (Fin d)),
    w.length ≤ k → ‖pds w (b.weight i) x‖ ≤ C * b.r⁻¹^w.length := by
  obtain ⟨C, hC, h⟩ := fog_bound d k
  refine ⟨2*(C*8^k), by positivity, fun b i x w hw => ?_⟩
  have hc (n) : CAt w.length (b.haze n) x :=
    (fog_cAt b.hp _ _).lower le_top
  have hb (n) : ‖pds w (b.haze n) x‖ ≤ (C*8^k) * b.r⁻¹^w.length := by
    refine (h _ b.hp _ x w hw).trans ?_
    price +logs only [hC, b.rp, hw]
  unfold weight
  rw [pds_sub w (hc _) (hc _), mul_assoc, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hb _) (hb _))

/-! ### Periods -/

theorem period_closure {s : Set (X d)} {p} (h : ∀ y, y+p ∈ s ↔ y ∈ s)
    (y) : y+p ∈ closure s ↔ y ∈ closure s := by
  let e := Homeomorph.addRight p
  change y ∈ e ⁻¹' closure s ↔ _
  rw [e.preimage_closure, show e ⁻¹' s = s from Set.ext h]

theorem period_interior {s : Set (X d)} {p} (h : ∀ y, y+p ∈ s ↔ y ∈ s)
    (y) : y+p ∈ interior s ↔ y ∈ interior s := by
  let e := Homeomorph.addRight p
  change y ∈ e ⁻¹' interior s ↔ _
  rw [e.preimage_interior, show e ⁻¹' s = s from Set.ext h]

theorem periodic {p} (hp : ∀ s ∈ b.sets, ∀ y, y+p ∈ s ↔ y ∈ s)
    (i) : Function.Periodic (b.weight i) p := by
  have h (x w) : b.ShiftOK (x+p) w ↔ b.ShiftOK x w := by
    refine and_congr_right' (forall₂_congr fun s hs => ?_)
    rw [← (Equiv.addRight p).forall_congr_right]
    refine forall_congr' fun y => ?_
    change (y+p ∈ _ → dist (y+p) (x+p) ≤ _ →
      ∀ t ∈ Ioc (0 : ℝ) _, y+p+t • w ∈ _) ↔ _
    simp only [period_closure (hp s hs), dist_add_right,
      add_right_comm y p, period_interior (hp s hs)]
  have hh (n) : Function.Periodic (b.haze n) p :=
    fog_periodic b.hp (fun x => exists_congr fun _ => and_congr_right'
      (imp_congr_right fun _ => forall₂_congr fun w _ => h x w))
  exact fun x => congrArg₂ (· - ·) (hh _ x) (hh _ x)

/-! ### Assigned sampling cones -/

def stub (i : Fin b.N) : Stub d where
  v := (b.r/64) • b.vec i
  r := b.r*b.a/256
  pos := by price only [b.ap, b.rp]
  small := by vprice only [b.vec_bound i, b.rp, b.rl, b.al]

theorem size_le (i) : (b.stub i).size ≤ b.r/16 := by
  change ‖(b.r/64) • b.vec i‖ + b.r*b.a/256 ≤ _
  vprice only [b.vec_bound i, b.rp, b.al]

theorem radius_eq (i) : (b.stub i).r = b.r*b.a/256 := rfl

variable {i : Fin b.N} {x w : X d}

theorem cone (h : b.Good) (hx : x ∈ tsupport (b.weight i))
    (hw : dist w (b.stub i).v ≤ 2 * (b.stub i).r) :
    (b.r/64)⁻¹ • w ∈ b.dirs ∧
      ∀ s ∈ b.sets, ∀ y ∈ closure s, dist y x ≤ b.r/2 →
        ∀ t ∈ Ioc (0 : ℝ) 1, y + t • w ∈ interior s := by
  obtain ⟨z, hz, hzx⟩ := b.near _ hx
  change dist w ((b.r/64) • b.vec i) ≤ 2 * (b.r*b.a/256) at hw
  have hw' : dist ((b.r/64)⁻¹ • w) (b.vec i) ≤ b.a/2 := by
    vprice only [hw, b.rp]
  obtain ⟨hd, hc⟩ := hz h _ hw'
  refine ⟨hd, fun s hs y hy hyx t ht => ?_⟩
  have ht' : t * (b.r/64) ∈ Ioc (0 : ℝ) b.r := by price only [ht, b.rp]
  simpa only [mul_smul, smul_inv_smul₀ (show b.r/64 ≠ 0 by price only [b.rp])]
    using hc s hs y hy (by vprice only [hyx, hzx]) _ ht'

end Blend

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RImpl
