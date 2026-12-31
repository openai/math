module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Workshop.Freezer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTropic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMerge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Booking

Reflecting synthesis, layout. Here we realize the draft as a book
of reservations on integers and prove the key statistics for a
half of a motif.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Workshop

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZRead KArith

section
open scoped ZoomCalc.ZMerge
open ZoomCalc Angle Mem Lock WGeo Arithmetic

/-! ## Integer intervals -/

section
variable [Zoom]

variable {m n a x y : K} {f : K → K}

/-- The ticks bounding `rangeZ n`. -/
abbrev rail (n : K) := (gridBoxZ 0 n).set

theorem rail_iff : x ∈ rail n ↔ IntK x ∧ 0 ≤ x ∧ x ≤ n :=
  mem_gridBoxZ_set_k

theorem rail_lo (h : x ∈ (rangeZ n).set) : x ∈ rail n := by
  obtain ⟨i, p, u⟩ := mem_gridBoxZ_set_k.mp h
  exact rail_iff.mpr ⟨i, p, by karith [u]⟩

theorem rail_hi (h : x ∈ (rangeZ n).set) : x+1 ∈ rail n := by
  obtain ⟨i, p, u⟩ := mem_gridBoxZ_set_k.mp h
  exact rail_iff.mpr ⟨i.add .one, by karith [p], by karith [u]⟩

theorem shorter (h : m ≤ n) : (rangeZ m).set ⊆ (rangeZ n).set := by
  intro x hx
  obtain ⟨i, p, u⟩ := mem_gridBoxZ_set_k.mp hx
  exact mem_gridBoxZ_set_k.mpr ⟨i, p, by karith [u, h]⟩

theorem offset (s : IntK a) (p : 0 ≤ a) (l : a + m ≤ n)
    (h : x ∈ (rangeZ m).set) : a + x ∈ (rangeZ n).set := by
  obtain ⟨i, t, u⟩ := mem_gridBoxZ_set_k.mp h
  exact mem_gridBoxZ_set_k.mpr ⟨s.add i, add_nonneg p t, by karith [l, u]⟩

variable [IntegrationTheory]

theorem lifts_prefix (l : LiftsOn f (rangeZ n).set) :
    LiftsOn (fun m => integralZ (rangeZ m) f) (rail n) :=
  liftsOn_gridBoxZ (.const _) (by zread)
    (fun _ _ => cartInt_k.mpr .zero)
    (fun _ h => cartInt_k.mpr ((rail_iff.mp h).1.sub .one))
    (l.comp (.snd .id) fun _ h => shorter (rail_iff.mp h.1).2.2 h.2)

omit [IntegrationTheory] in
theorem prefix_zero (f : K → K) : integralZ (rangeZ 0) f = 0 := by
  refine Eq.trans ?_ (show integralZ (rangeZ 0) (fun _ => (0:K)) = 0 by simp)
  apply integralZ_congr
  intro x h
  obtain ⟨_, p, u⟩ := mem_gridBoxZ_set_k.mp h
  exfalso; karith [p, u]

theorem prefix_one (f : K → K) : integralZ (rangeZ 1) f = f 0 := by
  rw [rangeZ, sub_self]
  refine gridBoxZ_eq_single (mem_gridBoxZ_set_k.mpr ⟨.zero, le_rfl, le_rfl⟩) fun _ h v => ?_
  obtain ⟨_, p, u⟩ := mem_gridBoxZ_set_k.mp h
  exact (v (le_antisymm u p)).elim

variable [GenericTheory]

theorem prefix_split (ia : IntK a) (pa : 0 ≤ a) (im : IntK m)
    (pm : 0 ≤ m) (eq : a+m=n)
    (l : LiftsOn f (rangeZ n).set) :
    integralZ (rangeZ n) f =
      integralZ (rangeZ a) f + ∫ᶻ x, f (a+x) ∂rangeZ m := by
  have i := eq ▸ ia.add im
  have p : a ≤ n := by karith [eq, pm]
  have lo := digit_slice (f := f) i .zero ia le_rfl (zero_add a) p (l.mono (shorter p))
    fun _ _ _ => congrArg f (zero_add _)
  have hi := digit_slice (f := f) i ia im pa eq le_rfl
    (l.comp (show LiftsOn (fun x => a+x) _ by zread)
      fun _ => offset ia pa eq.le) (fun _ _ _ => rfl)
  change _ = ∫ᶻ x, f (a+x) ∂rangeZ m at hi
  rw [← lo, ← hi, ← integralZ_add]
  apply integralZ_congr; intro x hx; dsimp only
  have g := Digit.of_mem i hx
  simp only [g.nonneg, true_and, g.lt, and_true]
  rcases lt_or_ge x a with h|h
  · rw [ite_eq_left h, ite_eq_right (not_le.mpr h), add_zero]
  · rw [ite_eq_right (not_lt.mpr h), ite_eq_left h, zero_add]

theorem prefix_next (l : LiftsOn f (rangeZ n).set) (h : a ∈ (rangeZ n).set) :
    integralZ (rangeZ (a+1)) f = integralZ (rangeZ a) f + f a := by
  obtain ⟨i, p, _⟩ := mem_gridBoxZ_set_k.mp h
  rw [prefix_split i p .one zero_le_one rfl (l.mono (shorter (rail_iff.mp (rail_hi h)).2.2)),
    prefix_one, add_zero]

theorem increasing {b : K → K} (l : LiftsOn b (rail n))
    (step : ∀ d ∈ (rangeZ n).set, b d ≤ b (d+1)) :
    MonotoneOn b (rail n) := by
  intro x hx y hy h
  obtain ⟨ix, xp, _⟩ := rail_iff.mp hx
  obtain ⟨iy, _, yl⟩ := rail_iff.mp hy
  have g := gridBoxZ_telescope ix iy h (l.mono (by
    intro z hz
    obtain ⟨i, p, v⟩ := mem_gridBoxZ_set_k.mp hz
    exact rail_iff.mpr ⟨i, xp.trans p, v.trans yl⟩))
  have t : (gridBoxZ x (y-1)).set ⊆ (rangeZ n).set := by
    intro z hz
    obtain ⟨i, p, v⟩ := mem_gridBoxZ_set_k.mp hz
    exact mem_gridBoxZ_set_k.mpr ⟨i, xp.trans p, by karith [v, yl]⟩
  apply sub_nonneg.mp; rw [← g]
  zmerge (gridBoxZ x (y-1))
  · exact fun d hd => sub_nonneg.mpr (step d (t hd))
  · exact .const _
  · zread [l]
    · exact fun _ h => rail_hi (t h)
    · exact fun _ h => rail_lo (t h)

end

open Ultra in
/-- On integer inputs, can round liftably (no claim as to which
way in case of ties). -/
theorem snap [Zoom] {U : Set K} {b : K → K} (l : LiftsOn b U)
    (i : ∀ x ∈ U, IntK x) :
    ∃ f, LiftsOn f U ∧ ∀ x ∈ U,
      IntK (f x) ∧ |f x - b x| ≤ 1 ∧ (IntK (b x) → f x = b x) := by
  obtain ⟨g, h⟩ := l
  let F : Hy (ℝ → ℝ) := fun z => round (g (round z))
  let f (x:K) := K.of (F (rep x))
  have goods {x} (hx : x ∈ U) :
      Reads (f x) (F (rep x)) ∧
      (IntK (f x) ∧ |f x - b x| ≤ 1 ∧ (IntK (b x) → f x = b x)) := by
    have r := h hx (round_reads (i x hx) (Reads.rep x))
    have s : Reads (f x) (F (rep x)) := by
      apply Moderate.reads
      obtain ⟨p, bound⟩ := moderate_iff.mp (r.abs.add Reads.one).moderate
      exact moderate_iff.mpr ⟨p, bound.mono fun H => (show ∀ y t : ℝ, abs (|y|+1) ≤ t →
        |(round y:ℝ)| ≤ t from by
          intro y t d; karith [(le_abs_self _).trans d,
            abs_sub_round y, abs_sub_comm y (round y : ℝ),
            abs_sub_abs_le_abs_sub (round y : ℝ) y]) _ _ H⟩
    refine ⟨s, ⟨_, s⟩, ?_, fun bx => s.uniq (round_reads bx r)⟩
    rw [abs_sub_comm]
    exact (r.sub s).abs.le .one (.of_forall ((abs_sub_round _).trans (by norm_num)))

  refine ⟨f, ⟨F, ?_⟩, fun _ hx => (goods hx).2⟩
  intro x hx z r
  refine (goods hx).1.congr ?_
  exact ((round_reads (i x hx) (Reads.rep x)).eq_int_iff (round_reads (i x hx) r)).mp rfl
    |>.mono fun e => by simp only [F, e]

/-! ## Bookings -/

variable [Request] [Design] [Block] [Loom]

abbrev floorZ := rangeZ half

def step (b : K → K) (d : K) := b (d+1) - b d

structure Booking (b : K → K) : Prop where
  lifts : LiftsOn b (rail labels)
  int : ∀ d ∈ rail labels, IntK (b d)
  zero : b 0 = 0
  stop : b labels = half
  slot : ∀ d ∈ rail slotCount, b d = 10*leg*d
  large : ∀ d ∈ labelZ.set, 10*rampScale d ≤ step b d

/-- Sector of the j-th site. -/
def locate (b : K → K) (j : K) : K :=
  ∫ᶻ d, (if b d ≤ j ∧ j < b (d+1) then d else 0) ∂labelZ

namespace Booking

variable {b : K → K} (g : Booking b) {d j u : K}
include g

theorem step_int (hd : d ∈ labelZ.set) : IntK (step b d) :=
  (g.int _ (rail_hi hd)).sub (g.int _ (rail_lo hd))

theorem pos (hd : d ∈ labelZ.set) : 0 < step b d :=
  (mul_pos (by norm_num) scale_pos).trans_le (g.large d hd)

theorem lifts_step : LiftsOn (step b) labelZ.set := by
  unfold step
  zread [g.lifts]
  · exact fun _ => rail_hi
  · exact fun _ => rail_lo

theorem step_slot (hd : d ∈ slotZ.set) : step b d = 10*leg := by
  rw [step, g.slot _ (rail_hi hd), g.slot _ (rail_lo hd)]
  karith

variable [IntegrationTheory] [GenericTheory]

theorem mono : MonotoneOn b (rail labels) :=
  increasing g.lifts fun _ hd => (sub_pos.mp (g.pos hd)).le

theorem bounds (hd : d ∈ rail labels) : b d ∈ rail half := by
  refine rail_iff.mpr ⟨g.int _ hd, ?_, ?_⟩
  · rw [← g.zero]
    exact g.mono (rail_iff.mpr ⟨.zero, le_rfl, labels_pos.le⟩) hd (rail_iff.mp hd).2.1
  · rw [← g.stop]
    exact g.mono hd (rail_iff.mpr ⟨labels_int, labels_pos.le, le_rfl⟩) (rail_iff.mp hd).2.2

theorem inject (hd : d ∈ labelZ.set) (hu : u ∈ (rangeZ (step b d)).set) :
    b d + u ∈ floorZ.set :=
  let h := rail_iff.mp (g.bounds (rail_lo hd))
  offset h.1 h.2.1 (by rw [step, add_sub_cancel]; exact (rail_iff.mp
    (g.bounds (rail_hi hd))).2.2) hu

/-- Sum independently within each sector; use only a telescope law. -/
theorem sum {f : K → K} (l : LiftsOn f floorZ.set) :
    integralZ floorZ f = ∫ᶻ d, (∫ᶻ u, f (b d+u) ∂rangeZ (step b d)) ∂labelZ := by
  have e : LiftsOn (fun d => integralZ (rangeZ (b d)) f) (rail labels) :=
    (lifts_prefix l).comp g.lifts fun _ => g.bounds
  have t := gridBoxZ_telescope .zero labels_int labels_pos.le e
  rw [g.stop, g.zero, prefix_zero, sub_zero] at t

  refine t.symm.trans (integralZ_congr fun d hd => ?_)
  have x := rail_iff.mp (g.bounds (rail_lo hd))
  exact sub_eq_iff_eq_add'.mpr (prefix_split x.1 x.2.1 (g.step_int hd) (g.pos hd).le
    (show b d + step b d = b (d+1) from add_sub_cancel ..)
    (l.mono (shorter (rail_iff.mp (g.bounds (rail_hi hd))).2.2)))

theorem coverage (hj : j ∈ floorZ.set) :
    ∃ d ∈ labelZ.set, b d ≤ j ∧ j < b (d+1) := by
  let f x : K := if x = j then 1 else 0
  have i : ∀ x ∈ floorZ.set, IntK x := fun _ h => (rail_iff.mp (rail_lo h)).1
  have l : LiftsOn f floorZ.set :=
    (Patch.eq .id (.const _) i (fun _ _ => i _ hj)).ite (.const _) (.const _)
  have z : integralZ floorZ f = 1 :=
    (gridBoxZ_eq_single hj fun _ _ v => ite_eq_right v).trans (ite_eq_left rfl)
  by_contra hn
  rw [g.sum l] at z
  apply one_ne_zero (α := K)
  refine z.symm.trans ?_
  zmerge labelZ; intro d hd
  zmerge (rangeZ (step b d)); intro u hu
  apply ite_eq_right
  rintro rfl
  have e := Digit.of_mem (g.step_int hd) hu
  exact hn ⟨_, hd, le_add_of_nonneg_right e.nonneg,
    by karith [(show u < b (d+1) - b d from e.lt)]⟩

theorem locate_eq (hd : d ∈ labelZ.set) (lo : b d ≤ j) (hi : j < b (d+1)) :
    locate b j = d := by
  unfold locate
  rw [gridBoxZ_eq_single hd, ite_eq_left ⟨lo, hi⟩]
  intro x hx h
  apply ite_eq_right; rintro ⟨l, u⟩
  have ix := (rail_iff.mp (rail_lo hx)).1
  have id := (rail_iff.mp (rail_lo hd)).1
  rcases lt_or_gt_of_ne h with v|v
  · exact (g.mono (rail_hi hx) (rail_lo hd) (ix.add_one_le id v)).not_gt
      (lo.trans_lt u)
  · exact (g.mono (rail_hi hd) (rail_lo hx) (id.add_one_le ix v)).not_gt
      (l.trans_lt hi)

theorem locate_add (hd : d ∈ labelZ.set) (hu : u ∈ (rangeZ (step b d)).set) :
    locate b (b d + u) = d :=
  let v := Digit.of_mem (g.step_int hd) hu
  g.locate_eq hd (le_add_of_nonneg_right v.nonneg)
    (by karith [(show u < b (d+1) - b d from v.lt)])

theorem loc (hj : j ∈ floorZ.set) :
    let d := locate b j
    d ∈ labelZ.set ∧ b d ≤ j ∧ j < b (d+1) := by
  obtain ⟨d, hd, l, v⟩ := g.coverage hj
  rw [g.locate_eq hd l v]
  exact ⟨hd, l, v⟩

theorem lifts_locate : LiftsOn (locate b) floorZ.set := by
  apply LiftsOn.integralZ_finite
  have i : ∀ p ∈ floorZ.set ×ˢ labelZ.set, IntK p.1 :=
    fun _ h => (rail_iff.mp (rail_lo h.1)).1
  unfold Function.uncurry
  refine Patch.ite ?_ (by zread) (.const _)
  apply (Patch.le ?_ (by zread) (fun _ h => g.int _ (rail_lo h.2)) i).and
    (Patch.lt (by zread) ?_ i (fun _ h => g.int _ (rail_hi h.2)))
  · zread [g.lifts]; exact fun _ h => rail_lo h.2
  · zread [g.lifts]; exact fun _ h => rail_hi h.2

end Booking

/-! ## Realizing a draft -/

variable [IntegrationTheory] [GenericTheory]

section Realize
variable [Palette] [Ice]

theorem book {len} (D : Draft len) :
    ∃ b, Booking b ∧ ∀ d ∈ rowZ.set, |step b (slotCount+d)-len d| ≤ 2 := by
  let f d := if d < slotCount then 10*leg else len (d-slotCount)
  have l : LiftsOn f labelZ.set :=
    patch_slot.ite (.const _) (D.lifts.comp (by zread) fun _ h => as_row h.1 h.2)
  obtain ⟨b, lb, i⟩ := snap (lifts_prefix l) fun _ h => (rail_iff.mp h).1
  have fr {d} (hd : d ∈ rowZ.set) : f (slotCount+d) = len d := by
    unfold f; rw [ite_eq_right (row_ge hd), add_sub_cancel_left]
  have fs {d} (hd : d ∈ rail slotCount) :
      integralZ (rangeZ d) f = 10*leg*d := by
    obtain ⟨u, p, v⟩ := rail_iff.mp hd
    have e : integralZ (rangeZ d) f = ∫ᶻ _, 10*leg ∂rangeZ d :=
      integralZ_congr fun _ h => ite_eq_left (slot_lt (shorter v h))
    rw [e, integralZ_const, grid_mass_zero u p, smul_eq_mul, mul_comm]
  have total : integralZ labelZ f = half := by
    unfold labelZ labels
    rw [prefix_split slot_int slot_pos.le rows_int rows_pos.le rfl l,
      fs (rail_iff.mpr ⟨slot_int, slot_pos.le, le_rfl⟩),
      integralZ_congr (g := len) (fun _ h => fr h), D.total]
    exact add_sub_cancel ..

  have slot (d) (hd : d ∈ rail slotCount) : b d = 10*leg*d := by
    obtain ⟨u, p, v⟩ := rail_iff.mp hd
    have k := (i d (rail_iff.mpr ⟨u, p, v.trans (le_add_of_nonneg_right rows_pos.le)⟩)).2.2
    rw [fs hd] at k
    exact k (runLength_int.mul u)
  have error (d) (hd : d ∈ labelZ.set) : |step b d - f d| ≤ 2 := by
    have h := (i _ (rail_hi hd)).2.1
    rw [prefix_next l hd] at h
    unfold step; apply abs_le.mpr
    constructor <;> karith [abs_le.mp h, abs_le.mp (i _ (rail_lo hd)).2.1]
  refine ⟨b, ⟨lb, fun d h => (i d h).1, ?_, ?_, slot, ?_⟩, fun d h =>
    by rw [←fr h]; exact error _ (row_inc h)⟩
  · rw [slot _ (rail_iff.mpr ⟨.zero, le_rfl, slot_pos.le⟩), mul_zero]
  · have k := (i _ (rail_iff.mpr ⟨labels_int, labels_pos.le, le_rfl⟩)).2.2
    rw [total] at k
    exact k half_int
  · intro d hd
    unfold rampScale
    split
    next s =>
      rw [step, slot _ (rail_hi (as_slot hd s)), slot _ (rail_lo (as_slot hd s))]
      karith
    next s =>
      have v : 10*shortScale+2 ≤ mon (-0.97*Jj) := by
        unfold shortScale; zprice +sign []
      have w := error d hd
      unfold f at w; rw [ite_eq_right s] at w
      karith [v, (abs_le.mp w).1, D.lower _ (as_row hd s)]
end Realize

/-! ## Averaging through errors near sector edges -/

def leading (b : K → K) (j : K) := b (locate b j)
def trailing (b : K → K) (j : K) := b (locate b j+1)-1
def clearance (b : K → K) (j : K) :=
  min (j - leading b j) (trailing b j - j)

omit [Loom] [GenericTheory] [IntegrationTheory] in
theorem short_pos : 0 < shortScale := mon_pos _

omit [Loom] [GenericTheory] [IntegrationTheory] in
theorem short_price : ExactPrice (-0.96*Jj) shortScale := by unfold shortScale; zprice []

omit [GenericTheory] [IntegrationTheory] in
theorem ramp_long (d : K) : shortScale ≤ rampScale d := by
  unfold rampScale; split
  · zprice +sign [leg_exact, leg_pos, short_price]
  · exact le_rfl

namespace Booking
variable {b : K → K} (g : Booking b) {d j u : K}
include g

theorem clearance_add (hd : d ∈ labelZ.set) (hu : u ∈ (rangeZ (step b d)).set) :
    clearance b (b d + u) = min u (step b d-1-u) := by
  unfold clearance leading trailing
  rw [g.locate_add hd hu, step]
  congr 1 <;> karith

theorem piece (hd : d ∈ labelZ.set) {f : K → K} (l : LiftsOn f (rangeZ (step b d)).set)
    (coarse : ∀ u ∈ (rangeZ (step b d)).set, Price (-0.005*Jj) (f u))
    (fine : ∀ u ∈ (rangeZ (step b d)).set, 2*shortScale ≤ min u (step b d-1-u) →
      Price (0.02*Jj) (f u)) :
    Price (-0.98*Jj) (integralZ (rangeZ (step b d)) f) := by
  let n := step b d
  let a := K.floor (3*shortScale)
  have av : Price (-0.96*Jj) a := (floor_exact (by zprice [short_price]) (by price [])).price
  have lo : 2*shortScale ≤ a := by
    have w : 1 ≤ shortScale := by zprice +sign [short_price, short_pos]
    unfold a; karith [K.lt_floor_add_one (3*shortScale), w]
  let b' := n-a
  let m := b'-a
  have pa : 0 ≤ a := by karith [lo, short_pos]
  have pm : 0 ≤ m := by
    unfold m b' n a
    karith [K.floor_le (3*shortScale), g.large d hd, ramp_long d, short_pos]
  have ab : a + m = b' := add_sub_cancel ..
  have ba : b' + a = n := sub_add_cancel ..
  have pab : a ≤ b' := by karith [ab, pm]
  have bn : b' ≤ n := by karith [ba, pa]
  have pb := pa.trans pab
  have ia : IntK a := .floor _
  have ib : IntK b' := (g.step_int hd).sub ia
  have im : IntK m := ib.sub ia

  have nh : n ≤ half := by
    unfold n step
    karith [(rail_iff.mp (g.bounds (rail_lo hd))).2.1,
      (rail_iff.mp (g.bounds (rail_hi hd))).2.2]
  have vm : Price (-Jj+c 65) (rangeZ m).mass := by
    rw [grid_mass_zero im pm]
    exact half_exact.price.of_le pm (by karith [nh, ab, ba, pa])
  have va : Price (-0.96*Jj) (rangeZ a).mass :=
    (grid_mass_zero ia pa).symm ▸ av
  change Price _ (integralZ (rangeZ n) f)
  rw [prefix_split ib pb ia pa ba l,
    prefix_split ia pa im pm ab (l.mono (shorter bn))]
  refine Price.add (.add ?_ ?_) ?_
  · exact (price_integralZ_finite va (l.mono (shorter (pab.trans bn)))
      (fun _ h => coarse _ (shorter (pab.trans bn) h))).mono (by price [])
  · apply (price_integralZ_finite (q := 0.02*Jj) vm
      (l.comp (show LiftsOn (fun x => a+x) _ by zread)
        (fun _ => offset ia pa (ab.trans_le bn))) _).mono (by price [])
    intro x hx
    refine fine _ (offset ia pa (ab.trans_le bn) hx) ?_
    change _ ≤ min (a+x) (n-1-(a+x))
    obtain ⟨_, p, u⟩ := mem_gridBoxZ_set_k.mp hx
    exact le_min (by karith [lo, p]) (by karith [u, ba, ab, lo])
  · exact (price_integralZ_finite va
      (l.comp (show LiftsOn (fun x => b'+x) _ by zread)
        (fun _ => offset ib pb ba.le))
      (fun _ h => coarse _ (offset ib pb ba.le h))).mono (by price [])

theorem lifts_table {f : K → K} (l : LiftsOn f floorZ.set) :
    LiftsOn (fun d => ∫ᶻ u, f (b d + u) ∂rangeZ (step b d)) labelZ.set :=
  liftsOn_gridBoxZ (.const _) (g.lifts_step.sub (.const _))
    (fun _ _ => cartInt_k.mpr .zero)
    (fun _ h => cartInt_k.mpr ((g.step_int h).sub .one)) (by
      unfold Function.uncurry; zread [l, g.lifts]
      · exact fun _ h => rail_lo h.1
      · exact fun _ h => g.inject h.1 h.2)

/-- The booking has few edges in the sense that a cheap error (even
if costlier near the edges) still sums inexpensively. -/
theorem edge {f : K → K} (l : LiftsOn f floorZ.set)
    (coarse : ∀ j ∈ floorZ.set, Price (-0.005*Jj) (f j))
    (fine : ∀ j ∈ floorZ.set, 2*shortScale ≤ clearance b j → Price (0.02*Jj) (f j)) :
    Price (-0.981*Jj) (integralZ floorZ f) := by
  rw [g.sum l]
  have mass : Price (-256) labelZ.mass :=
    (grid_mass_zero labels_int labels_pos.le).symm ▸ labels_price
  refine (price_integralZ_finite mass (g.lifts_table l) (fun d hd => g.piece hd ?_
    (fun _ hu => coarse _ (g.inject hd hu))
    (fun _ hu v => fine _ (g.inject hd hu) ((g.clearance_add hd hu).symm ▸ v))
    )).mono (by price [])
  zread [l]; exact fun _ => g.inject hd

end Booking

/-! ## Frozen isotropy in a realized half -/

variable [Palette] [Ice]

def reel (b : K → K) (d : K) (x : KS2) :=
  ∫ᶻ u, tray d (step b d) u x ∂rangeZ (step b d)

def frameAt (b : K → K) (j : K) (x : KS2) :=
  let d := locate b j
  tray d (step b d) (j - b d) x

def record (b : K → K) (x : KS2) :=
  ∫ᶻ j, frameAt b j x ∂floorZ

def ideal (len : K → K) (x : KS2) :=
  load x + ∫ᶻ d, len d * endRate (slotCount+d) x ∂rowZ

attribute [local zread] ZMerge.reads_sum

namespace Booking
open scoped ZoomCalc.ZMove.Side

variable {b : K → K} (g : Booking b) {d : K}
include g

omit [IntegrationTheory] [GenericTheory] in
theorem reel_slot (hd : d ∈ slotZ.set) : reel b d = fixedRate d := by
  funext x; rw [reel, g.step_slot hd]; rfl

variable [Vapor] [IceLaw] [Through] [Book] [WGeo.Prime] [PaletteOK]
  [SingleTheory] [FitTheory]

theorem lifts_frameAt :
    LiftsOn (fun p => frameAt b p.1 p.2) (floorZ.set ×ˢ Set.univ) := by
  unfold frameAt; dsimp only; zread [lifts_tray, g.lifts_locate, g.lifts_step, g.lifts]
  all_goals first | exact fun _ h => (g.loc h.1).1
                  | exact fun _ h => rail_lo (g.loc h.1).1
                  | exact fun _ h => ⟨(g.loc h.1).1, trivial, trivial, h.2⟩
                  | zside

theorem lifts_record : Lifts (record b) := by
  unfold record; zread [g.lifts_frameAt]; zside

omit [Vapor] [IceLaw] [Through] [Book] [WGeo.Prime] [PaletteOK] [SingleTheory] [FitTheory] in
theorem reel_formula (hd : d ∈ labelZ.set) (x : KS2) :
    reel b d x = ∫ᶻ u, frameAt b (b d+u) x ∂rangeZ (step b d) := by
  refine integralZ_congr fun u hu => ?_
  simp only [frameAt, g.locate_add hd hu, add_sub_cancel_left]

theorem lifts_reel (x : KS2) :
    LiftsOn (fun d => reel b d x) labelZ.set :=
  (g.lifts_table (f := fun j => frameAt b j x)
    (by zread [g.lifts_frameAt]; zside)).congr (fun _ h => (g.reel_formula h x).symm)

theorem record_as (x : KS2) :
    record b x = load x + ∫ᶻ d, reel b (slotCount+d) x ∂rowZ := by
  have eq : record b x = ∫ᶻ d, reel b d x ∂labelZ :=
    (g.sum (f := fun j => frameAt b j x) (by zread [g.lifts_frameAt]; zside)).trans
      (integralZ_congr fun _ h => (g.reel_formula h x).symm)
  rw [eq]
  unfold labelZ labels
  rw [prefix_split slot_int slot_pos.le rows_int rows_pos.le rfl (g.lifts_reel x)]
  exact congrArg (· + _) (integralZ_congr fun _ h => congrFun (g.reel_slot h) x)

theorem reel_row (hd : d ∈ labelZ.set) (s : ¬ d < slotCount)
    (n : K) (e : |step b d - n| ≤ 2) (x) :
    Price (-0.98*Jj) (reel b d x - n * endRate d x) := by
  rw [← sub_add_sub_cancel (reel b d x) (step b d * endRate d x), ← sub_mul]
  refine Price.add ?_ ?_
  · have eq : step b d * endRate d x =
        ∫ᶻ _, endRate d x ∂rangeZ (step b d) := by
      rw [integralZ_const, grid_mass_zero (g.step_int hd) (g.pos hd).le]; rfl
    rw [eq, reel, ← integralZ_sub]
    refine g.piece hd ?_ ?_ ?_
    · zread [lifts_tray]; zside [hd]
    · intro u _
      exact ((tray_price hd _ u x).sub (end_price hd x)).mono (by price [])
    · intro u _ h
      have r : ramp d (step b d) u = 1 := by
        rw [ramp, rampScale, ite_eq_right s]
        apply K.smoothTransition.one_of_one_le
        rw [le_sub_iff_add_le, le_div_iff₀ short_pos]
        karith [h]
      simp only [tray, r, endRate, sub_self]; exact .zero
  · zprice +sign [e, end_price hd x]

theorem actual [GridLaw] {len} (D : Draft len)
    (e : ∀ d ∈ rowZ.set, |step b (slotCount+d)-len d| ≤ 2) :
    ∃ a : K, ∀ x, Price (-Jj+c 65+Jj/200) (fold (record b) x - a) := by
  have l : Lifts (record b - ideal len) := by
    change Lifts (fun x => record b x - (load x + _))
    have w := loaded.1.lifts
    zread [g.lifts_record, D.lifts, lifts_end, w]
    exact fun _ h _ hd => ⟨row_inc hd, h⟩
  have p : Price (-Jj+c 65+Jj/200) (record b - ideal len) := by
    intro x
    rw [Pi.sub_apply, g.record_as, ideal, add_sub_add_left_eq_sub, ← integralZ_sub]
    have v : Price (-256) rowZ.mass := by
      rw [grid_mass_zero rows_int rows_pos.le]
      exact (channelCount_exact (by price [])).price
    refine (price_integralZ_finite v ?_
      (fun d hd => g.reel_row (row_inc hd) (row_ge hd) _ (e d hd) _)).mono (by price [])
    zread [g.lifts_reel x, D.lifts, lifts_end]
    · exact fun _ h => row_inc h
    · exact fun _ h => ⟨row_inc h, trivial⟩
  obtain ⟨a, v⟩ := D.due
  refine ⟨a, fun x => ?_⟩
  have y := GridLaw.price_fold l p x
  rw [fold_sub, Pi.sub_apply] at y
  rw [← sub_add_sub_cancel _ (fold (ideal len) x)]
  exact y.add (v x)

end Booking
end

section
open ZoomCalc Angle Mem Lock WGeo Arithmetic

variable [Request] [Design] [Block]
variable [Loom]

/-! ## The palindromic layout

Place each motif half as booked, reversing order of traversal
for the second half. Use correction slots only in first halves.
-/

def rev (z : K) := 2*half-1-z

def openPage (z : K) := if z < half then z else rev z

def page (i : Site) := openPage (localCoord i)
def row (b : K → K) (i : Site) := locate b (page i)

def start (r : K) := 2*half*r+1

def below (b : K → K) (i : Site) :=
  if localCoord i < half then b (row b i)
  else rev (b (row b i+1)-1)
def above (b : K → K) (i : Site) :=
  if localCoord i < half then b (row b i+1)-1
  else rev (b (row b i))

def low (b : K → K) (i : Site) := start (copy i) + below b i
def high (b : K → K) (i : Site) := start (copy i) + above b i

abbrev layout (b : K → K) : Script where
  lo := low b
  hi := high b
  scale i := rampScale (row b i)
  port i := key (row b i)
  room i := if localCoord i < half then district (row b i) else none
  chan i := channel (row b i)
  node i := node (row b i)

variable {i k : Site} {r z : K}

theorem rev_rev (z : K) : rev (rev z) = z := sub_sub_cancel ..

theorem rev_int (h : IntK z) : IntK (rev z) := (intra_int.sub .one).sub h

theorem rev_mem (h : z ∈ intraZ.set) : rev z ∈ intraZ.set :=
  let ⟨t, p, v⟩ := mem_intraZ.mp h
  mem_intraZ.mpr ⟨rev_int t, sub_nonneg.mpr v, sub_le_self _ p⟩

theorem rev_lt (h : IntK z) : rev z < half ↔ ¬ z < half := by
  unfold rev
  exact ⟨fun l e => by karith [l, h.add_one_le half_int e],
    fun e => by karith [not_lt.mp e]⟩

theorem openPage_rev (h : IntK z) : openPage (rev z) = openPage z := by
  unfold openPage
  simp only [rev_lt h, rev_rev, ite_not]

theorem openPage_mem (h : z ∈ intraZ.set) : openPage z ∈ floorZ.set := by
  obtain ⟨t, p, _⟩ := mem_intraZ.mp h
  unfold openPage; split
  next e => exact Digit.mem ⟨half_int, t, p, e⟩
  next e => exact Digit.mem ⟨half_int, rev_int t,
    (mem_intraZ.mp (rev_mem h)).2.1, (rev_lt t).mpr e⟩

theorem loc_mem (i : Site) : localCoord i ∈ intraZ.set := by
  rw [local_eq]
  exact (rem_digit intra_int intra_pos (i.int.sub .one)).mem

theorem loc_int (i : Site) : IntK (localCoord i) := (mem_intraZ.mp (loc_mem i)).1

theorem page_mem (i : Site) : page i ∈ floorZ.set :=
  openPage_mem (loc_mem i)

theorem split_site (i : Site) : (i:K) = start (copy i) + localCoord i :=
  (add_sub_cancel ..).symm

theorem page_cell (hr : r ∈ copyZ.set) (hz : z ∈ intraZ.set) :
    page (cell r z) = openPage z := congrArg _ (local_cell hr hz)

theorem copy_int (i : Site) : IntK (copy i) := .floor _

theorem start_int (hr : IntK r) : IntK (start r) := (intra_int.mul hr).add .one

theorem decode_site (hr : IntK r) (hz : z ∈ intraZ.set)
    (e : (i:K) = start r + z) : copy i = r ∧ localCoord i = z := by
  have t : (i:K)-1 = 2*half*r + z := by rw [e, start]; karith
  have d := Digit.of_mem intra_int hz
  rw [local_eq, copy, t]
  exact ⟨quot_join hr d, rem_join hr d⟩

theorem primary_loc : localCoord 0 = 2*half-1 := by
  have v := decode_site (i:=0) IntK.one.neg (rev_mem zero_intraZ) (by
    rw [Site.coe_zero, start, rev]; karith)
  rw [v.2, rev, sub_zero]

theorem floor_last : ¬ (2*half-1 < half) := by
  karith [IntK.zero.add_one_le half_int half_pos]

theorem primary_page : page 0 = 0 := by
  rw [page, primary_loc, openPage, ite_eq_right floor_last, rev, sub_self]

theorem mirror_page (e : (i:K) + k = Loom.N + 1) : page i = page k := by
  have d := decode_site (i:=i) ((Loom.R_int.sub .one).sub (copy_int k))
    (rev_mem (loc_mem k)) (by
      unfold start rev
      have h := split_site k
      unfold start at h
      karith [h, e, half_mul])
  rw [page, d.2, openPage_rev (loc_int k)]
  rfl

theorem space (hr : r ∈ copyZ.set) : 0 < start r ∧ start r + (2*half-1) ≤ Loom.N := by
  obtain ⟨_, p, v⟩ := mem_copyZ.mp hr
  unfold start
  exact ⟨by karith [mul_nonneg intra_pos.le p],
    by karith [mul_le_mul_of_nonneg_left v intra_pos.le, half_mul]⟩

theorem page_bounds (n : i ≠ 0) : page i ≤ i ∧ page i ≤ Loom.N-i := by
  have v := space (copy_mem n)
  have e := split_site i
  unfold page openPage rev; split
  next s =>
    exact ⟨by karith [e, v.1], by karith [e, v.2, (loc_int i).add_one_le half_int s]⟩
  next s =>
    exact ⟨by karith [e, v.1, not_lt.mp s], by karith [e, v.2]⟩

theorem lifts_local : Lifts localCoord := by
  unfold localCoord; zread [Site.lifts_val, lifts_copy]

theorem first_half : Patch Set.univ (fun i => localCoord i < half) :=
  Patch.lt lifts_local (.const _) (fun _ _ => loc_int _) (fun _ _ => half_int)

theorem lifts_page : Lifts page :=
  first_half.ite (by zread [lifts_local]) (by unfold rev; zread [lifts_local])

namespace Booking
variable [IntegrationTheory] [GenericTheory] {b : K → K} (g : Booking b)
include g

theorem row_mem (i : Site) : row b i ∈ labelZ.set :=
  (g.loc (page_mem i)).1

theorem lifts_row : Lifts (row b) :=
  g.lifts_locate.comp lifts_page fun _ _ => page_mem _

structure Extent (b : K → K) (i : Site) : Prop where
  li : IntK (b (row b i))
  ri : IntK (b (row b i+1))
  left : b (row b i) ≤ page i
  right : page i ≤ b (row b i+1)-1
  head : 0 ≤ b (row b i)
  foot : b (row b i+1) ≤ half

theorem extent (i : Site) : Extent b i :=
  let d := g.row_mem i
  let x := rail_iff.mp (g.bounds (rail_lo d))
  let y := rail_iff.mp (g.bounds (rail_hi d))
  let v := g.loc (page_mem i)
  ⟨x.1, y.1, v.2.1, le_sub_iff_add_le.mpr
    ((Digit.of_mem half_int (page_mem i)).int.add_one_le y.1 v.2.2), x.2.1, y.2.2⟩

theorem integer (i : Site) : IntK (low b i) ∧ IntK (high b i) := by
  have e := g.extent i
  have s := start_int (copy_int i)
  unfold low high below above; split
  · exact ⟨s.add e.li, s.add (e.ri.sub .one)⟩
  · exact ⟨s.add (rev_int (e.ri.sub .one)), s.add (rev_int e.li)⟩

theorem span (i : Site) :
    start (copy i) ≤ low b i ∧ low b i ≤ i ∧ (i:K) ≤ high b i ∧
      high b i ≤ start (copy i)+(2*half-1) := by
  obtain ⟨_, _, l, r, x, y⟩ := g.extent i
  unfold low high below above rev
  unfold page openPage rev at l r
  split <;> rename_i h <;> simp only [h, ↓reduceIte] at l r
  all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> karith [l, r, x, y, half_pos, split_site i]

theorem stable (l : low b i ≤ k) (h : (k:K) ≤ high b i) :
    copy k = copy i ∧ row b k = row b i ∧ (localCoord k < half ↔ localCoord i < half) := by
  have p := g.span i
  have m : (k:K)-start (copy i) ∈ intraZ.set :=
    mem_intraZ.mpr ⟨k.int.sub (start_int (copy_int i)), sub_nonneg.mpr (p.1.trans l),
      by karith [h, p.2.2.2]⟩
  have v := decode_site (i:=k) (copy_int i) m (add_sub_cancel ..).symm
  refine ⟨v.1, ?_⟩
  simp only [low, high, below, above, rev] at l h
  change locate b (if localCoord k < half then _ else _) = row b i ∧ _
  have a := (g.extent i).foot
  by_cases s : localCoord i < half
  · rw [ite_eq_left s] at l h
    have t : localCoord k < half := by karith [h, v.2, a]
    rw [ite_eq_left t]
    exact ⟨g.locate_eq (g.row_mem i) (by karith [l, v.2]) (by karith [h, v.2]),
      iff_of_true t s⟩
  · rw [ite_eq_right s] at l h
    have t : ¬ localCoord k < half := by karith [l, v.2, a]
    rw [ite_eq_right t, rev]
    exact ⟨g.locate_eq (g.row_mem i) (by karith [h, v.2]) (by karith [l, v.2]),
      iff_of_false t s⟩

omit [IntegrationTheory] [GenericTheory] g in
theorem inset (b : K → K) (i : Site) :
    letI := layout b
    Script.inset i = clearance b (page i) := by
  change min ((i:K)-low b i) (high b i-i) =
    min (page i - b (row b i)) (b (row b i+1)-1 - page i)
  unfold low high below above page openPage rev
  split
  · congr 1 <;> karith [split_site i]
  · rw [min_comm]; congr 1 <;> karith [split_site i]

def param (b : K → K) (j : K) :=
  let d := locate b j
  ramp d (step b d) (j-b d)

omit [IntegrationTheory] [GenericTheory] g in
theorem time (b : K → K) (i : Site) :
    letI := layout b
    Script.t i = param b (page i) := by
  let := layout b
  change Script.t i = _
  rw [Script.t, inset]
  unfold clearance leading trailing param ramp step
  dsimp only
  rw [show ∀ x y z : K, x-y-1-(z-y) = x-1-z by intros; karith]
  rfl

omit [IntegrationTheory] [GenericTheory] g in
theorem total_span (b : K → K) (i : Site) :
    high b i + 1 - low b i = step b (row b i) := by
  unfold low high below above rev step
  split <;> karith

theorem home (h : (i:K) ≤ mon (-0.8*Jj) ∨ Loom.N-i ≤ mon (-0.8*Jj)) :
    key (row b i) = homePort ∧ param b (page i) = 0 := by
  have p : page i ≤ mon (-0.8*Jj) := by
    by_cases e : i = 0
    · rw [e, primary_page]; exact (mon_pos _).le
    · exact h.elim ((page_bounds e).1.trans) ((page_bounds e).2.trans)
  have ps : page i ≤ rampScale 0 :=
    p.trans ((show mon _ ≤ shortScale by zprice +sign [short_price, short_pos]).trans
      (ramp_long _))
  have z : 0 ∈ labelZ.set := grid_zero labels_int labels_pos
  have e := g.large _ z
  rw [step, g.zero] at e
  have w : locate b (page i) = 0 :=
    g.locate_eq z (by rw [g.zero]; exact (rail_iff.mp (rail_lo (page_mem i))).2.1)
      (by karith [ps, e, scale_pos (d:=0)])
  simp only [row, param, w, g.zero, sub_zero, key_zero, true_and]
  unfold ramp
  exact K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
    ((div_le_one scale_pos).mpr ((min_le_left ..).trans ps)))

omit [IntegrationTheory] [GenericTheory] g in
theorem run_first (b : K → K) (p : localCoord i < half) :
    letI := layout b
    Script.run i = page i - b (row b i) := by
  change (i:K) - low b i = _
  rw [low, below, ite_eq_left p, page, openPage, ite_eq_left p]
  karith [split_site i]

theorem run_bound (i : Site) :
    letI := layout b
    Script.run i ∈ (rangeZ (step b (row b i))).set := by
  have p := g.span i
  change (i:K) - low b i ∈ _
  exact mem_gridBoxZ_set_k.mpr
    ⟨i.int.sub (g.integer i).1, sub_nonneg.mpr p.2.1,
      by karith [p.2.2.1, total_span b i]⟩

theorem slot_state (c) {m k h}
    (hr : r ∈ copyZ.set) (hm : m ∈ (chanZ a₁).set) (hk : k ∈ pitchZ.set)
    (hu : h ∈ runZ.set) :
    letI := layout b
    let i := slotSite c r m k h
    localCoord i < half ∧ row b i = slotNo m k c ∧ Script.run i = h ∧ copy i = r := by
  let := layout b
  let i := slotSite c r m k h
  have v := slot_intra c hm hk hu
  have e : localCoord i = slotLeft m k c + h := local_cell hr v
  have t : localCoord i < half := e.symm ▸ (slot_coord c hm hk hu).lt.trans reserved_lt
  have s := (slot_digit c hm hk).mem
  have pe : page i = b (slotNo m k c) + h := by
    rw [page, openPage, ite_eq_left t, e, g.slot _ (rail_lo s)]
    rfl

  have re : row b i = slotNo m k c := by
    rw [row, pe]
    exact g.locate_add (slot_inc s) (by rw [g.step_slot s]; exact hu)
  refine ⟨t, re, ?_, copy_cell hr v⟩
  change Script.run i = h
  rw [run_first b t, re, pe, add_sub_cancel_left]

theorem lifts_ends : Lifts (low b) ∧ Lifts (high b) := by
  have s : Lifts (fun i => start (copy i)) := by unfold start; zread [lifts_copy]
  have p : Lifts (fun i => b (row b i)) :=
    g.lifts.comp g.lifts_row fun _ _ => rail_lo (g.row_mem _)
  have q : Lifts (fun i => b (row b i+1)-1) :=
    (g.lifts.comp (g.lifts_row.add (.const 1)) fun _ _ => rail_hi (g.row_mem _)).sub (.const _)
  constructor <;> refine s.add (first_half.ite ?_ ?_)
  · zread [p]
  · unfold rev; zread [q]
  · zread [q]
  · unfold rev; zread [p]

theorem correct : (letI := layout b; ScriptOK) := by
  let play := layout b
  have ls : Lifts Script.scale :=
    lifts_scale.comp g.lifts_row (fun _ _ => g.row_mem _)
  change ScriptOK
  exact {
    port_admits i := key_admits (g.row_mem i)
    port_edge i := key_edge (g.row_mem i)
    lifts_lo := g.lifts_ends.1
    lifts_hi := g.lifts_ends.2
    lifts_scale := ls
    lifts_port := lifts_key.comp g.lifts_row (fun _ _ => g.row_mem _)
    lifts_t := by
      have l : Lifts Script.lo := g.lifts_ends.1
      have u : Lifts Script.hi := g.lifts_ends.2
      unfold Script.t Script.inset Script.run
      zread [l, u, Site.lifts_val, ls]
      exact fun _ _ => scale_pos.ne'
    lifts_room := by
      change Lifts (fun i => roomCode (if localCoord i < half then district (row b i) else none))
      simp only [apply_ite roomCode]
      exact first_half.ite ((lifts_district.comp g.lifts_row
        (fun _ _ => g.row_mem _)).mono (Set.subset_univ _)) (.const _)
    lifts_chan := lifts_channel.comp g.lifts_row (fun _ _ => g.row_mem _)
    lifts_node := lifts_node.comp g.lifts_row (fun _ _ => g.row_mem _)
    lo_int i := (g.integer i).1
    hi_int i := (g.integer i).2
    sector i h :=
      let p := g.span i
      let s := space (copy_mem h)
      ⟨s.1.trans_le p.1, p.2.1, p.2.2.1, p.2.2.2.trans s.2⟩
    sector_fixed i j _ l u := by
      obtain ⟨cp, d, v⟩ := g.stable l u
      unfold play layout; dsimp only; simp only [low, high, below, above, cp, d, v, and_self]

    scale_large i _ :=
      (show mon _ ≤ shortScale by zprice +sign [short_price, short_pos]).trans (ramp_long _)
    sector_length i _ := (g.large _ (g.row_mem i)).trans_eq (total_span b i).symm
    room_zero := ite_eq_right (by rw [primary_loc]; exact floor_last)
    home _ h := by rw [time b]; exact g.home h
    repeats _ _ hr hz := by
      rw [time b, time b]
      unfold play layout; dsimp only
      simp only [row, page_cell hr hz, page_cell zero_copyZ hz, and_self]
    palindrome _ _ e := by
      rw [time b, time b]
      unfold play layout; dsimp only
      simp only [row, mirror_page e, and_self]
    slot c r m k h hr hm hk hu := by
      let i := slotSite c r m k h
      obtain ⟨v, d, e, x⟩ := g.slot_state c hr hm hk hu
      have s := (slot_digit c hm hk).mem
      refine ⟨e, ?_, ?_⟩
      · have t := total_span b i
        rw [d, g.step_slot s] at t
        change high b i = low b i + _ - _
        karith [t]
      · obtain ⟨a, j, p⟩ := encode_slot c hm hk
        unfold play layout; dsimp only
        simp only [d, rampScale, key, ite_eq_left (slot_lt s), ite_eq_left v, a, j, p, x, and_self]
    of_room i c h := by
      change (if localCoord i < half then _ else _) = some c at h
      split at h
      next s =>
        have n : i ≠ 0 := by rintro rfl; rw [primary_loc] at s; exact floor_last s
        obtain ⟨d, e⟩ := slot_of_district (g.row_mem i) h
        have v := g.run_bound i
        rw [g.step_slot d] at v
        refine ⟨copy_mem n, channel_slot d, node_mem (g.row_mem i), v, ?_⟩

        have a : slotLeft (Script.chan i) (Script.node i) c = b (row b i) := by
          rw [g.slot _ (rail_lo d)]
          exact congrArg (10*leg * ·) e
        rw [slotSite, a, run_first b s, add_sub_cancel, page, openPage, ite_eq_left s]
        exact cell_local i
      next => contradiction
  }

end Booking

theorem floor_inc (h : z ∈ floorZ.set) : z ∈ intraZ.set :=
  shorter (by karith [half_pos] : half ≤ 2*half) h

theorem open_floor (h : z ∈ floorZ.set) : openPage z = z :=
  ite_eq_left (Digit.of_mem half_int h).lt

theorem open_rev_floor (h : z ∈ floorZ.set) : openPage (rev z) = z :=
  (openPage_rev (Digit.of_mem half_int h).int).trans (open_floor h)

variable [IntegrationTheory] [GenericTheory]

theorem intra_split {f : K → K} (l : LiftsOn f intraZ.set) :
    integralZ intraZ f =
      integralZ floorZ f + ∫ᶻ j, f (rev j) ∂floorZ := by
  rw [prefix_split half_int half_pos.le half_int half_pos.le
    (show half + half = 2*half from (two_mul _).symm) l]
  let s z := rev z - half
  have m : Set.MapsTo s floorZ.set floorZ.set := by
    intro x hx
    obtain ⟨i, p, v⟩ := mem_gridBoxZ_set_k.mp hx
    unfold s
    refine mem_gridBoxZ_set_k.mpr ⟨(rev_int i).sub half_int, ?_, ?_⟩ <;>
      unfold rev <;> karith [p, v]
  have w : Function.Involutive s := by intro x; unfold s rev; karith
  congr 1
  refine (grid_counts ..).table.pack (grid_counts ..) s m w.injective.injOn
    (by unfold s rev; zread)
    (l.comp (show LiftsOn rev _ by unfold rev; zread) fun _ h => rev_mem (floor_inc h))
    ?_ (fun x h _ => ⟨s x, m h, w x⟩)
  intro x _
  exact congrArg f (add_sub_cancel ..)

def share [Palette] [Ice] [Script] (i : Site) :=
  lit (Script.port i) (Script.t i) 0

def Edges [Script] : Prop :=
  ∀ r ∈ copyZ.set, ∀ f : K → K, LiftsOn f intraZ.set →
    (∀ j ∈ intraZ.set, Price (-0.005*Jj) (f j)) →
    (∀ j ∈ intraZ.set, mon (-0.7*Jj) ≤ Script.inset (cell r j) →
      Price (0.02*Jj) (f j)) →
    Price (-0.981*Jj) (integralZ intraZ f)

/-- Additional quality of the layout needed for estimates. -/
class Quality [Palette] [Ice] [Script] : Prop where
  geometry : ScriptOK
  edges : Edges
  frozenIso (r : K) : r ∈ copyZ.set → ∃ a : K, ∀ x,
    Price (-Jj+c 65+Jj/200)
      (fold (fun z => ∫ᶻ j, share (cell r j) z ∂intraZ) x - a)

namespace Booking
variable {b : K → K}

theorem edges (g : Booking b) : (letI := layout b; Edges) := by
  let := layout b
  intro r hr f l coarse fine
  have v : mon (-0.7*Jj) ≤ 2*shortScale := by zprice +sign [short_pos, short_price]
  have h {z} (hz : z ∈ intraZ.set) (d : 2*shortScale ≤ clearance b (openPage z)) :
      Price (0.02*Jj) (f z) :=
    fine z hz (by rw [inset b, page_cell hr hz]; exact v.trans d)
  rw [intra_split l]
  refine Price.add (g.edge (l.mono fun _ => floor_inc) (fun _ hz => coarse _ (floor_inc hz))
    (fun _ hz d => h (floor_inc hz) (by rw [open_floor hz]; exact d))) ?_
  exact g.edge
    (l.comp (show LiftsOn rev _ by unfold rev; zread) fun _ hz => rev_mem (floor_inc hz))
    (fun _ hz => coarse _ (rev_mem (floor_inc hz)))
    (fun _ hz d => h (rev_mem (floor_inc hz)) (by rw [open_rev_floor hz]; exact d))

variable [Palette] [Ice] [Vapor] [IceLaw] [Through] [Book] [WGeo.Prime] [PaletteOK]
  [SingleTheory] [FitTheory]

theorem fullRecord (g : Booking b) (hr : r ∈ copyZ.set) :
    letI := layout b
    (fun z => ∫ᶻ j, share (cell r j) z ∂intraZ) = record b + record b := by
  let := layout b
  have eq (j) (hj : j ∈ intraZ.set) :
      share (cell r j) = frameAt b (openPage j) := by
    rw [share, time b]
    change lit (key (locate b (page (cell r j)))) _ _ = _
    rw [page_cell hr hj]
    rfl

  have o : LiftsOn openPage intraZ.set :=
    (Patch.lt .id (.const half) (fun _ h => (mem_intraZ.mp h).1)
      (fun _ _ => half_int)).ite .id (by unfold rev; zread)
  funext z
  have l : LiftsOn (fun j => frameAt b (openPage j) z) intraZ.set := by
    zread [g.lifts_frameAt, o]; exact fun _ h => ⟨openPage_mem h, trivial⟩
  refine Eq.trans (integralZ_congr fun j hj => congrFun (eq j hj) z)
    ((intra_split l).trans ?_)
  rw [Pi.add_apply]
  unfold record
  refine congrArg₂ _ (integralZ_congr fun j h => ?_) (integralZ_congr fun j h => ?_)
  · rw [open_floor h]
  · rw [open_rev_floor h]

end Booking

/-! ## Selection -/

variable [Palette] [Ice]

omit [IntegrationTheory] [GenericTheory] in
theorem geometry [Script] [Quality] : ScriptOK := Quality.geometry

@[instance_reducible] def program : Script :=
  letI : Nonempty Script := ⟨layout 0⟩
  Classical.epsilon (@Quality _ _ _ _ _ _)

variable [Vapor] [IceLaw] [Through] [Book] [WGeo.Prime] [PaletteOK] [SingleTheory] [FitTheory]
  [GridLaw] [FrostLaw] [Synthesis]

theorem quality : @Quality _ _ _ _ _ _ program := by
  apply Classical.epsilon_spec (p := @Quality _ _ _ _ _ _)
  obtain ⟨len, D⟩ := draft
  obtain ⟨b, g, e⟩ := book D
  let := layout b
  refine ⟨layout b, g.correct, g.edges, fun r hr => ?_⟩
  obtain ⟨a, v⟩ := g.actual D e
  rw [g.fullRecord hr, fold_add]
  refine ⟨a+a, fun x => ?_⟩
  rw [Pi.add_apply, add_sub_add_comm]
  exact (v x).add (v x)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Motif.Workshop.program
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Motif.Workshop.quality
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Motif.Workshop.geometry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Workshop
