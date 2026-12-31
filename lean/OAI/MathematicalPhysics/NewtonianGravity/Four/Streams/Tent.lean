module

public import OAI.MathematicalPhysics.NewtonianGravity.EndLawDefs

/-!
# Tent heights on a slot grid

Geometry for Paper IV, "Long runs of nearly constant period",
"Withdrawing a provisional lower power", and "Distributing time
over blocks". Here is our variant of the schedules. We may work
directly with rational heights on unit-bit blocks, thanks to the
rates interface from Paper I (the later application will convert
to slopes on a finite palette internally). We use slots very long
compared to their start, but don’t need double-exponential growth.

Write `σ` for +1 in the explosive case and −1 in the superhyperbolic
case. We prescribe an absolute height `H` as a function of block index
`j`; for the block model we use `S = σ H`. In each slot:

* Targeting some reciprocal power `y`, **chase** the ray
  `H = incline y * j` with positive slopes. Once caught, ride
  exactly along the ray. This chase profile catches up early
  in the slot (small fraction for late slots).
* Additionally we may request a low endpoint: cut off by an
  affine descent (explosive) or a plateau (superhyperbolic; here
  the endpoint has to be ≥ the start).

This makes the attainment of a target very simple (compare the
rising crossing calculation in "Choosing the height in a slot").
The chase reaches the ray; and if neither this nor any subsequent
endpoint is lower than that height, we attain the exact target in
the ratio model there. As in the paper, the scheduling of low endpoints
is essential for suppressing withdrawn words.

`Figures` applies this geometry to the different command types.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Streams

open Filter Set Topology

noncomputable section

/-! ## Parameters and slot grid -/

def sign : Kind → ℝ
  | .expl => 1
  | .super => -1

/-- Absolute height per block to hit a reciprocal power on a ray. -/
def incline (k : Kind) (y : ℝ) : ℝ :=
  y / (3 + 2 * sign k * y)

/-- Parameters of a schedule on a band `[a, b]`.

* Clamp the chase slopes to `[L, U]`, leaving room on both sides
  of each target ray.
* Choose `D` large enough to catch the ray and `M` large enough for
  sufficiently wide slots.
-/
structure Frame (k : Kind) (a b : ℝ) where
  L : ℝ
  U : ℝ
  D : ℕ
  M : ℕ
  pos : 0 < L
  low : L < incline k a
  high : incline k b < U
  den : ∀ x ∈ Icc a b, 0 < 3 + 2 * sign k * x
  ab : a ≤ b
  small : U < 1
  half : k = .expl → U < 1/2
  large : (2 : ℝ) ≤ D
  gapL : 1 ≤ (incline k a - L) * D
  gapU : 1 ≤ (U - incline k b) * D
  width : D ≤ L * 2 ^ M

variable {k : Kind} {a b : ℝ}

namespace Frame

variable (F : Frame k a b)

/-- Slot boundary (block index). -/
def base (t : ℕ) : ℕ :=
  2 ^ (t * (t+F.M)) - 1

/-- Where the chase has surely caught the ray. -/
def aim (t : ℕ) : ℕ :=
  F.D * (F.base t + 1)

/-- Slot containing a block. -/
def slot (j : ℕ) : ℕ :=
  Nat.findGreatest (fun t => F.base t ≤ j) j

/-- Withdrawal benchmark. Ticket t is small compared to the start
of slot t, but large enough to protect the aim in any earlier slot. -/
def ticket : ℕ → ℕ
  | 0 => 0
  | t+1 => F.aim t

include F

lemma left : a ∈ Icc a b := left_mem_Icc.mpr F.ab
private lemma right : b ∈ Icc a b := right_mem_Icc.mpr F.ab

lemma incline_mono : MonotoneOn (incline k) (Icc a b) := by
  intro x hx y hy hxy
  unfold incline
  rw [div_le_div_iff₀ (F.den _ hx) (F.den _ hy)]
  linear_combination 3 * hxy

lemma low_at {x} (hx : x ∈ Icc a b) : F.L ≤ incline k x :=
  F.low.le.trans (F.incline_mono F.left hx hx.1)

lemma high_at {x} (hx : x ∈ Icc a b) : incline k x ≤ F.U :=
  (F.incline_mono hx F.right hx.2).trans F.high.le

private lemma LU : F.L ≤ F.U :=
  F.low.le.trans (F.high_at F.left)

private lemma L_small : F.L ≤ 1 := F.LU.trans F.small.le

lemma base_zero : F.base 0 = 0 := by rw [base, zero_mul, pow_zero]; rfl

private lemma base_succ_eq (t) : F.base t + 1 = 2 ^ (t * (t+F.M)) :=
  Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))

private lemma double (t) : 2 * (F.base t + (1 : ℝ)) ≤ F.aim t := by
  unfold aim; push_cast
  exact mul_le_mul_of_nonneg_right F.large (by positivity)

lemma base_lt_aim (t) : F.base t < F.aim t := by
  have hD : 2 ≤ F.D := by exact_mod_cast F.large
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ (by omega))

private lemma aim_bound (t) : 2 ^ t * F.aim t ≤ F.L * (F.base (t+1) : ℝ) := by
  have haux : 2 ^ F.M * (2 ^ t * (F.base t + 1)) ≤ F.base (t+1) := by
    rw [F.base_succ_eq, ← pow_add, ← pow_add]
    apply Nat.le_of_lt_succ
    rw [Nat.succ_eq_add_one, F.base_succ_eq]
    refine pow_lt_pow_right₀ (by decide) ?_
    rw [show (t+1)*(t+1+F.M) = F.M + (t + t*(t+F.M)) + t + 1 by ring]
    exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
  unfold aim; push_cast
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_right F.width (by positivity)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ F.pos.le
  exact_mod_cast haux

lemma aim_le (t) : F.aim t ≤ F.L * (F.base (t+1) : ℝ) :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ one_le_two)).trans (F.aim_bound t)

private lemma aim_next (t) : F.aim t ≤ F.base (t+1) :=
  Nat.cast_le.mp <| (F.aim_le t).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) F.L_small)

lemma strict_base : StrictMono F.base :=
  strictMono_nat_of_lt_succ fun t => (F.base_lt_aim t).trans_le (F.aim_next t)

lemma ticket_le (t) : F.ticket t ≤ F.L * (F.base t : ℝ) := by
  cases t with
  | zero => rw [F.base_zero, ticket, Nat.cast_zero, mul_zero]
  | succ t => exact F.aim_le t

lemma strict_ticket : StrictMono F.ticket := by
  apply strictMono_nat_of_lt_succ
  rintro (_|t)
  · exact (Nat.zero_le _).trans_lt (F.base_lt_aim 0)
  · exact (F.aim_next t).trans_lt (F.base_lt_aim (t+1))

lemma aim_top : Tendsto F.aim atTop atTop :=
  tendsto_atTop_mono (fun t => (F.base_lt_aim t).le) F.strict_base.tendsto_atTop

private lemma le_slot {t j} (h : F.base t ≤ j) : t ≤ F.slot j :=
  Nat.le_findGreatest ((F.strict_base.id_le _).trans h) h

lemma slot_left (j) : F.base (F.slot j) ≤ j :=
  Nat.findGreatest_spec (P := fun t => F.base t ≤ j) (Nat.zero_le j)
    (F.base_zero.trans_le (Nat.zero_le j))

lemma slot_right (j) : j < F.base (F.slot j + 1) :=
  lt_of_not_ge fun ge => (F.slot j).lt_succ_self.not_ge (F.le_slot ge)

private lemma slot_eq {j t} (hl : F.base t ≤ j) (hr : j < F.base (t+1)) : F.slot j = t :=
  (Nat.le_of_lt_succ (F.strict_base.lt_iff_lt.mp
    ((F.slot_left j).trans_lt hr))).antisymm (F.le_slot hl)

private lemma slot_base (t) : F.slot (F.base t) = t :=
  F.slot_eq le_rfl (F.strict_base t.lt_succ_self)

lemma slot_top : Tendsto F.slot atTop atTop :=
  tendsto_atTop.mpr fun t =>
    (eventually_ge_atTop (F.base t)).mono fun _ h => F.le_slot h

lemma base_pos {t} (ht : 0 < t) : 0 < (F.base t : ℝ) :=
  Nat.cast_pos.mpr (F.base_zero.symm.trans_lt (F.strict_base ht))

lemma ticket_limit :
    Tendsto (fun t => (F.ticket t : ℝ) / F.base t) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℕ => F.L / 2^t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => by positivity)
    (fun t => ?_)
  rw [div_le_div_iff₀ (F.base_pos (Nat.succ_pos _)) (by positivity), mul_comm]
  exact F.aim_bound t

end Frame

/-! ## Height definition -/

/-- Slot data: target and endpoint. -/
structure Track where
  y : ℕ → ℝ
  finish : ℕ → ℝ

def Track.start (P : Track) : ℕ → ℝ
  | 0 => 0
  | t+1 => P.finish t

namespace Frame

variable (F : Frame k a b) (P : Track)

/-- Ray clamped between lines of slopes L and U through the start.
In particular the chase is on the ray from the aim onward. -/
def chase (t j : ℕ) : ℝ :=
  max (P.start t + F.L * (j - (F.base t : ℝ)))
    (min (P.start t + F.U * (j - (F.base t : ℝ))) (incline k (P.y t) * j))

def cap : ℝ := match k with
  | .expl => F.L
  | .super => 0

private lemma cap_nonneg : 0 ≤ F.cap := by cases k; exact F.pos.le; exact le_rfl

/-- Cut off by final descent or plateau. -/
def tent (t j : ℕ) : ℝ :=
  min (F.chase P t j)
    (P.finish t + F.cap * ((F.base (t+1) : ℝ) - j))

def height (j : ℕ) : ℝ := F.tent P (F.slot j) j

def signed (j : ℕ) : ℝ := sign k * F.height P j

/-- Targets in the band; finish between 0 and target ray.
For superhyperbolic ends don't descend. -/
structure Valid : Prop where
  mem : ∀ t, P.y t ∈ Icc a b
  nonneg : ∀ t, 0 ≤ P.finish t
  le : ∀ t, P.finish t ≤ incline k (P.y t) * F.base (t+1)
  plateau : k = .super → ∀ t, P.start t ≤ P.finish t

/-- Whole chase (no cutoff), finishing on the ray. -/
def Full : Prop :=
  ∀ t, P.finish t = incline k (P.y t) * F.base (t+1)

/-! ## Steps and endpoints -/

section

variable {l u x x' y y' : ℝ}

private lemma min_step (hx : x' - x ∈ Icc l u) (hy : y' - y ∈ Icc l u) :
    min x' y' - min x y ∈ Icc l u := by
  rw [mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add, add_min, add_min]
  exact ⟨min_le_min (le_sub_iff_add_le.mp hx.1) (le_sub_iff_add_le.mp hy.1),
    min_le_min (sub_le_iff_le_add.mp hx.2) (sub_le_iff_le_add.mp hy.2)⟩

private lemma max_step (hx : x' - x ∈ Icc l u) (hy : y' - y ∈ Icc l u) :
    max x' y' - max x y ∈ Icc l u := by
  rw [mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add, add_max, add_max]
  exact ⟨max_le_max (le_sub_iff_add_le.mp hx.1) (le_sub_iff_add_le.mp hy.1),
    max_le_max (sub_le_iff_le_add.mp hx.2) (sub_le_iff_le_add.mp hy.2)⟩

end

namespace Valid

variable {F P} (h : F.Valid P)
include h

lemma range (t) : incline k (P.y t) ∈ Icc F.L F.U :=
  ⟨F.low_at (h.mem t), F.high_at (h.mem t)⟩

private lemma chase_step (t j) : F.chase P t (j+1) - F.chase P t j ∈ Icc F.L F.U := by
  refine max_step ?_ (min_step ?_ ?_)
  · rw [add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right,
      Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one]
    exact left_mem_Icc.mpr F.LU
  · rw [add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right,
      Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one]
    exact right_mem_Icc.mpr F.LU
  · rw [← mul_sub, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one]
    exact h.range t

private lemma chase_mono (t) : Monotone (F.chase P t) :=
  monotone_nat_of_le_succ fun j => sub_nonneg.mp (F.pos.le.trans (h.chase_step t j).1)

private lemma start_nonneg (t) : 0 ≤ P.start t := by
  cases t with
  | zero => exact le_rfl
  | succ t => exact h.nonneg t

private lemma start_le (t) : P.start t ≤ (F.base t : ℝ) := by
  cases t with
  | zero => exact Nat.cast_nonneg _
  | succ t =>
    exact (h.le t).trans <| mul_le_of_le_one_left (Nat.cast_nonneg _)
      ((h.range t).2.trans F.small.le)

-- Ray enters the cone spanned by the lines: the ray's slope has a
-- gap ≥ 1/D from both L and U, so by j ≥ aim = D*(base+1)
-- the gap times j has already paid for initial displacement.
private lemma catch_ray {t j} (hj : F.aim t ≤ j) :
    F.chase P t j = incline k (P.y t) * j := by
  have gap {x d : ℝ} (dx : d ≤ x) (hx : 0 ≤ x) (hd : 1 ≤ d * F.D) :
      F.base t ≤ x * j :=
    calc
      (F.base t : ℝ) ≤ x * F.D * ((F.base t : ℝ) + 1) :=
        (le_add_of_nonneg_right zero_le_one).trans
          (le_mul_of_one_le_left (by positivity)
            (hd.trans (mul_le_mul_of_nonneg_right dx (Nat.cast_nonneg _))))
      _ ≤ x * j := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hx
  have lo := gap
    (sub_le_sub_right (F.incline_mono F.left (h.mem t) (h.mem t).1) _)
    (sub_nonneg.mpr (h.range t).1) F.gapL
  have hi := gap
    (sub_le_sub_left (F.incline_mono (h.mem t) F.right (h.mem t).2) _)
    (sub_nonneg.mpr (h.range t).2) F.gapU
  unfold chase
  rw [min_eq_right, max_eq_right]
  · linear_combination lo + h.start_le t +
      mul_nonneg F.pos.le (Nat.cast_nonneg (F.base t))
  · linear_combination hi + h.start_nonneg t +
      mul_le_of_le_one_left (Nat.cast_nonneg (F.base t)) F.small.le

private lemma tent_left (t) : F.tent P t (F.base t) = P.start t := by
  rw [tent, chase, sub_self, mul_zero, mul_zero, add_zero, max_eq_left (min_le_left _ _)]
  apply min_eq_left
  cases k with
  | expl =>
    rw [cap]
    refine (h.start_le t).trans (le_add_of_nonneg_of_le (h.nonneg t) ?_)
    linear_combination F.double t + F.aim_le t +
      mul_le_of_le_one_left (Nat.cast_nonneg (F.base t)) F.L_small
  | super => rw [cap, zero_mul, add_zero]; exact h.plateau rfl t

private lemma tent_right (t) : F.tent P t (F.base (t+1)) = P.finish t := by
  rw [tent, h.catch_ray (F.aim_next t), sub_self, mul_zero, add_zero, min_eq_right (h.le t)]

lemma height_base (t) : F.height P (F.base t) = P.start t := by
  rw [height, F.slot_base, h.tent_left]

lemma height_next (t) : F.height P (F.base (t+1)) = P.finish t :=
  h.height_base (t+1)

private lemma height_eq {t j} (hl : F.base t ≤ j) (hr : j ≤ F.base (t+1)) :
    F.height P j = F.tent P t j := by
  rcases hr.eq_or_lt with rfl | lt
  · rw [h.height_next, h.tent_right]
  · rw [height, F.slot_eq hl lt]

private lemma height_full (hf : F.Full P) {t j}
    (hl : F.base t ≤ j) (hr : j ≤ F.base (t+1)) :
    F.height P j = F.chase P t j := by
  rw [h.height_eq hl hr]
  refine min_eq_left ((h.chase_mono t hr).trans ?_)
  rw [h.catch_ray (F.aim_next t), hf]
  exact le_add_of_nonneg_right (mul_nonneg F.cap_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hr)))

lemma height_zero : F.height P 0 = 0 := by
  rw [← F.base_zero, h.height_base]
  rfl

lemma height_step (j) : F.height P (j+1) - F.height P j ∈ Icc (-F.cap) F.U := by
  rw [h.height_eq (F.slot_left j).step (F.slot_right j)]
  have neg : -F.cap ≤ F.L := (neg_nonpos.mpr F.cap_nonneg).trans F.pos.le
  refine min_step (Icc_subset_Icc_left neg (h.chase_step _ _)) ?_
  rw [add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_left, Nat.cast_succ,
    ← neg_sub, add_sub_cancel_left, mul_neg_one]
  exact left_mem_Icc.mpr (neg.trans F.LU)

lemma full_step (hf : F.Full P) (j) :
    F.height P (j+1) - F.height P j ∈ Icc F.L F.U := by
  rw [h.height_full hf (F.slot_left j).step (F.slot_right j),
    h.height_full hf (F.slot_left j) (F.slot_right j).le]
  exact h.chase_step _ _

private lemma full_mono (hf : F.Full P) : Monotone (F.height P) :=
  monotone_nat_of_le_succ fun j => sub_nonneg.mp (F.pos.le.trans (h.full_step hf j).1)

private lemma height_le (j) : F.height P j ≤ F.U * j := by
  induction j with
  | zero => rw [h.height_zero, Nat.cast_zero, mul_zero]
  | succ j ih =>
    rw [Nat.cast_succ, mul_add, mul_one]
    exact (sub_le_iff_le_add'.mp (h.height_step j).2).trans (add_le_add_left ih _)

private lemma height_cone {j t} (hl : F.base t ≤ j) (hr : j ≤ F.base (t+1)) :
    min (P.start t + F.L * ((j - F.base t : ℕ) : ℝ))
      (P.finish t + F.cap * ((F.base (t+1) - j : ℕ) : ℝ)) ≤ F.height P j := by
  rw [h.height_eq hl hr, Nat.cast_sub hl, Nat.cast_sub hr]
  exact min_le_min (le_max_left _ _) le_rfl

private lemma le_height {j t} (hl : F.base t ≤ j) (hr : j ≤ F.base (t+1))
    {x : ℝ} (hs : x ≤ P.start t) (hf : x ≤ P.finish t) : x ≤ F.height P j :=
  (le_min
    (le_add_of_le_of_nonneg hs (mul_nonneg F.pos.le (Nat.cast_nonneg _)))
    (le_add_of_le_of_nonneg hf (mul_nonneg F.cap_nonneg (Nat.cast_nonneg _)))).trans
    (h.height_cone hl hr)

lemma height_nonneg (j) : 0 ≤ F.height P j :=
  h.le_height (F.slot_left j) (F.slot_right j).le (h.start_nonneg _) (h.nonneg _)

-- Any steeper ray above the start still bounds us above:
-- both the target and the lower clamp line stay below it.
lemma height_upper {j t} (hl : F.base t ≤ j) (hr : j ≤ F.base (t+1))
    {c : ℝ} (hc : incline k (P.y t) ≤ c) (hs : P.start t ≤ c * F.base t) :
    F.height P j ≤ c * j := by
  rw [h.height_eq hl hr]
  refine (min_le_left _ _).trans (max_le ?_ ((min_le_right _ _).trans
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))))
  have hadd := mul_le_mul_of_nonneg_right ((h.range t).1.trans hc)
    (sub_nonneg.mpr (Nat.cast_le.mpr hl))
  exact (add_le_add hs hadd).trans_eq (by rw [mul_sub, add_sub_cancel _ _])

lemma height_lower (hf : F.Full P) {j t} (hl : F.base t ≤ j) (hr : j ≤ F.base (t+1))
    {c : ℝ} (hc : c ≤ incline k (P.y t)) (hs : c * F.base t ≤ P.start t) :
    c * j ≤ F.height P j := by
  rw [h.height_full hf hl hr]
  refine le_trans (le_min ?_ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))
    (le_max_right _ _)
  have hadd := mul_le_mul_of_nonneg_right (hc.trans (h.range t).2)
    (sub_nonneg.mpr (Nat.cast_le.mpr hl))
  exact le_trans (by rw [mul_sub, add_sub_cancel _ _]) (add_le_add hs hadd)

end Valid

/-! ## Model reciprocal power

Use the infimum of absolute heights in the tail (for a full track
this just uses the current height). We show the inequalities
comparing this ratio to targets, and a lemma ensuring exact
attainment if all the following endpoints are high enough.
-/

def future (j : ℕ) : ℝ := ⨅ i, F.height P (j+i)

def ratio (j : ℕ) : ℝ :=
  3 * F.future P j / (j - 2 * F.signed P j)

lemma le_future {j : ℕ} {x} (h : ∀ i, j ≤ i → x ≤ F.height P i) :
    x ≤ F.future P j :=
  le_ciInf fun _ => h _ (Nat.le_add_right _ _)

namespace Valid

variable {F P} (h : F.Valid P)
include h

lemma future_nonneg (j) : 0 ≤ F.future P j :=
  F.le_future _ fun i _ => h.height_nonneg i

lemma future_le {j i : ℕ} (hj : j ≤ i) : F.future P j ≤ F.height P i := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact ciInf_le (f := fun i => F.height P (j+i))
    ⟨0, forall_mem_range.mpr (fun _ => h.height_nonneg _)⟩ i

lemma full_future (hf : F.Full P) (j) : F.future P j = F.height P j :=
  (h.future_le le_rfl).antisymm (F.le_future _ fun _ h' => h.full_mono hf h')

lemma den_grows : ∃ c, 0 < c ∧ ∀ j : ℕ, c * j ≤ j - 2 * F.signed P j := by
  cases k with
  | expl =>
    refine ⟨1 - 2 * F.U, by linear_combination 2 * F.half rfl, fun j => ?_⟩
    rw [signed, sign, one_mul]
    linear_combination 2 * h.height_le j
  | super =>
    refine ⟨1, one_pos, fun j => ?_⟩
    rw [signed, sign, neg_one_mul]
    linear_combination 2 * h.height_nonneg j

lemma den_pos {j : ℕ} (hj : 0 < j) : 0 < j - 2 * F.signed P j := by
  obtain ⟨c, hc, hl⟩ := h.den_grows
  exact (mul_pos hc (Nat.cast_pos.mpr hj)).trans_le (hl _)

lemma ratio_le {j x} (hj : 0 < j) (hx : x ∈ Icc a b)
    (hle : F.height P j ≤ incline k x * j) :
    F.ratio P j ≤ x := by
  rw [incline, div_mul_eq_mul_div, le_div_iff₀ (F.den _ hx)] at hle
  rw [ratio, div_le_iff₀ (h.den_pos hj), signed]
  linear_combination hle + 3 * (h.future_le (j := j) le_rfl)

lemma le_ratio {j x} (hj : 0 < j) (hx : x ∈ Icc a b)
    (hle : incline k x * j ≤ F.height P j) (hh : F.height P j ≤ F.future P j) :
    x ≤ F.ratio P j := by
  rw [incline, div_mul_eq_mul_div, div_le_iff₀ (F.den _ hx)] at hle
  rw [ratio, le_div_iff₀ (h.den_pos hj), signed]
  linear_combination hle + 3 * hh

/-- Exact attainment if endpoints preserve the aim. -/
lemma hit (t)
    (high : ∀ u ≥ t, incline k (P.y t) * F.aim t ≤ P.finish u) :
    F.ratio P (F.aim t) = P.y t := by
  have peak := h.catch_ray (le_refl (F.aim t))
  have tail (j : ℕ) (hj : F.aim t ≤ j) :
      incline k (P.y t) * F.aim t ≤ F.height P j := by
    rcases le_total j (F.base (t+1)) with le | ge
    · rw [h.height_eq ((F.base_lt_aim t).le.trans hj) le]
      refine le_min (peak.symm.trans_le (h.chase_mono t hj))
        (le_add_of_le_of_nonneg (high t le_rfl) ?_)
      exact mul_nonneg F.cap_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr le))
    · have hl : t < F.slot j := F.le_slot ge
      refine h.le_height (F.slot_left j) (F.slot_right j).le ?_ (high _ hl.le)
      generalize F.slot j = u at *
      cases u with
      | zero => exact (Nat.not_succ_le_zero _ hl).elim
      | succ u => exact high _ (Nat.le_of_succ_le_succ hl)
  have le : F.height P (F.aim t) ≤ incline k (P.y t) * F.aim t := by
    rw [h.height_eq (F.base_lt_aim t).le (F.aim_next t), ← peak]
    exact min_le_left _ _
  have hp := Nat.zero_lt_of_lt (F.base_lt_aim t)
  exact (h.ratio_le hp (h.mem _) le).antisymm
    (h.le_ratio hp (h.mem _) (tail _ le_rfl) (le.trans (F.le_future _ tail)))

end Valid

/-! ## Summing costs -/

end Frame

/-- Cost at height `x`; `p = log 2` for model durations. -/
def bill (p x : ℝ) : ℝ := Real.exp (-p * x)

variable {p : ℝ}

lemma bill_nonneg (p x) : 0 ≤ bill p x := Real.exp_nonneg _

lemma bill_anti (hp : 0 < p) : Antitone (bill p) :=
  fun _ _ h => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hp.le))

lemma bill_min (p x y) : bill p (min x y) ≤ bill p x + bill p y := by
  rcases le_total x y with le | le
  · rw [min_eq_left le]
    exact le_add_of_nonneg_right (bill_nonneg _ _)
  · rw [min_eq_right le]
    exact le_add_of_nonneg_left (bill_nonneg _ _)

private lemma bill_add (p x y) : bill p (x+y) = bill p x * bill p y := by
  rw [bill, mul_add, Real.exp_add]; rfl

lemma summable_bill (hp : 0 < p) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => bill p (c * n)) := by
  have ht : bill p c < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) hc)
  refine (summable_geometric_of_lt_one (bill_nonneg _ _) ht).congr fun n => ?_
  rw [bill, bill, ← Real.exp_nat_mul, mul_comm (n : ℝ), mul_assoc]

/-- A series of charges `f` costing at most `x`. -/
structure Charge {ι : Type} (f : ι → ℝ) (x : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ f i
  summable : Summable f
  total : ∑' i, f i ≤ x

namespace Charge

variable {ι κ : Type} {f g : ι → ℝ} {w : κ → ℝ} {x y : ℝ}

lemma shift (h : Charge f x) (r : κ → ι) (hr : Function.Injective r) :
    Charge (fun i => f (r i)) x :=
  have hs : Summable (fun i => f (r i)) := h.summable.comp_injective hr
  ⟨fun _ => h.nonneg _, hs,
    (hs.tsum_le_tsum_of_inj r hr (fun i _ => h.nonneg i) (fun _ => le_rfl) h.summable).trans
      h.total⟩

lemma of_le (h : Charge f x) (hg : ∀ i, 0 ≤ g i) (hle : ∀ i, g i ≤ f i) :
    Charge g x :=
  have hs := h.summable.of_nonneg_of_le hg hle
  ⟨hg, hs, (hs.tsum_le_tsum hle h.summable).trans h.total⟩

lemma add (hf : Charge f x) (hg : Charge g y) : Charge (fun i => f i + g i) (x+y) :=
  ⟨fun i => add_nonneg (hf.nonneg i) (hg.nonneg i), hf.summable.add hg.summable,
    (hf.summable.tsum_add hg.summable).trans_le (add_le_add hf.total hg.total)⟩

lemma prod (hf : Charge f x) (hw : Charge w y) :
    Charge (fun i : ι × κ => f i.1 * w i.2) (x*y) :=
  have hs := hf.summable.mul_of_nonneg hw.summable hf.nonneg hw.nonneg
  ⟨fun _ => mul_nonneg (hf.nonneg _) (hw.nonneg _), hs,
    (hf.summable.tsum_mul_tsum hw.summable hs).symm.trans_le
      (mul_le_mul hf.total hw.total (tsum_nonneg hw.nonneg)
        ((tsum_nonneg hf.nonneg).trans hf.total))⟩

end Charge

/-- Tail, starting at `t`. -/
def cost (f : ℕ → ℝ) (t : ℕ) : ℝ := ∑' i, f (t+i)

lemma cost_zero (f : ℕ → ℝ) : cost f 0 = ∑' i, f i := by simp [cost]

lemma summable_cost {f : ℕ → ℝ} (hf : Summable f) (t : ℕ) : Summable (fun i => f (t+i)) :=
  hf.comp_injective (add_right_injective t)

lemma charge {f : ℕ → ℝ} (hf : Summable f) (hf' : ∀ i, 0 ≤ f i) (t : ℕ) :
    Charge (fun i => f (t+i)) (cost f t) :=
  ⟨fun _ => hf' _, summable_cost hf t, le_rfl⟩

lemma cost_anti {f : ℕ → ℝ} (hf : Summable f) (hf' : ∀ i, 0 ≤ f i) :
    Antitone (cost f) := by
  intro s t h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [cost, add_assoc]
  exact ((charge hf hf' s).shift _ (add_right_injective r)).total

namespace Frame

/-- Cost of one block in an explosion. -/
def price (F : Frame .expl a b) (P : Track) (p : ℝ) (j : ℕ) : ℝ :=
  bill p (F.height P j)

/-- Cost of a slot's left endpoint. -/
def due (P : Track) (p : ℝ) (t : ℕ) : ℝ :=
  bill p (P.start t)

def factor (F : Frame k a b) (p : ℝ) : ℝ :=
  2 * ∑' i : ℕ, bill p (F.L * i)

lemma factor_nonneg (F : Frame k a b) (p) : 0 ≤ F.factor p :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => bill_nonneg _ _)

namespace Valid

variable {F : Frame .expl a b} {P : Track}

/-- Upper bound. Charge two geometric sums to the endpoints:
one for blocks to the right and one for blocks to the left.
Applies also to tails beginning at any slot boundary. -/
lemma bound (h : F.Valid P) (hp : 0 < p) (hd : Summable (due P p)) (t : ℕ) :
    Charge (fun j => F.price P p (F.base t + j)) (F.factor p * cost (due P p) t) := by
  let n j := F.base t + j
  let u j := F.slot (n j)
  have tu (j) : t ≤ u j := F.le_slot (Nat.le_add_right ..)
  have left (j) : F.base (u j) ≤ n j := F.slot_left _
  have right (j) : n j < F.base (u j + 1) := F.slot_right _
  have tab := (charge hd (fun _ => bill_nonneg _ _) t).prod
    ⟨fun _ => bill_nonneg _ _, summable_bill hp F.pos, le_rfl⟩
  have l := tab.shift (fun j => (u j - t, n j - F.base (u j))) (by
    intro i j e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    have he : u i = u j := by have := tu i; have := tu j; omega
    have hi := left i
    have hj := left j
    rw [he] at e₂ hi
    exact Nat.add_left_cancel (show n i = n j by omega))
  have r := tab.shift (fun j => (u j + 1 - t, F.base (u j + 1) - n j)) (by
    intro i j e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    have he : u i = u j := by have := tu i; have := tu j; omega
    have hi := right i
    have hj := right j
    rw [he] at e₂ hi
    exact Nat.add_left_cancel (show n i = n j by omega))
  rw [factor, mul_assoc, mul_comm _ (cost ..), two_mul]
  refine (l.add r).of_le (fun _ => bill_nonneg _ _) fun j => ?_
  rw [due, due, Nat.add_sub_of_le (tu j), Nat.add_sub_of_le (tu j).step,
    ← bill_add, ← bill_add]
  exact (bill_anti hp (h.height_cone (left j) (right j).le)).trans (bill_min ..)

lemma affordable (h : F.Valid P) (hp : 0 < p) (hd : Summable (due P p)) :
    Charge (F.price P p) (F.factor p * (∑' t, due P p t)) := by
  simpa only [F.base_zero, zero_add, cost_zero] using h.bound hp hd 0

lemma due_le (h : F.Valid P) (hs : Summable (F.price P p)) (t : ℕ) :
    cost (due P p) t ≤ cost (F.price P p) t := by
  -- Direct: endpoint t is itself a block at index ≥ t.
  let f i := F.base (t+i) - t
  have eq (i) : t + f i = F.base (t+i) :=
    Nat.add_sub_of_le ((Nat.le_add_right ..).trans (F.strict_base.id_le _))
  have hi : Function.Injective f := fun i j e =>
    Nat.add_left_cancel (F.strict_base.injective (by rw [← eq i, ← eq j, e]))
  have tab := (charge hs (fun _ => bill_nonneg _ _) t).shift f hi
  simp only [eq, price, h.height_base] at tab
  exact tab.total

end Valid

lemma due_succ (P : Track) (p) (t) : due P p (t+1) = bill p (P.finish t) := rfl

lemma due_funded {P : Track} {x}
    (h : Charge (fun t => bill p (P.finish t)) x) :
    Charge (due P p) (1+x) :=
  have hs := (summable_nat_add_iff 1 (f := due P p)).mp h.summable
  have hz : due P p 0 = 1 := by rw [due, Track.start, bill, mul_zero, Real.exp_zero]
  ⟨fun _ => bill_nonneg _ _, hs, hs.tsum_eq_zero_add.trans_le
    (add_le_add hz.le h.total)⟩

end Frame

end
end OAI.MathematicalPhysics.NewtonianGravity.Four.Streams
