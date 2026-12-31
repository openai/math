module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static.Digit
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Geometry of a sequence of pops

We schedule pops in blocks. For each pair we may choose one driver axis.
Only perform the pops using that pair in that pair's block (and idle there
if no driver is chosen). This schedule serves both repeated pop on one
driver for reading and full drains.

Snapshot formulas use the number of transfers on each pair. The original
offset is rescaled according to this count, still fitting the newly
appropriate room bound. Pops match as lifts upon recording a central
cost (`charge` per step, `total` accumulated) computed locally on the
crossed centers. Compensation will be needed only for drains.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static
open CB

variable {d : ℕ}

def count (h j : ℕ) (i : Fin d) : ℕ := min h (j - i.val * h)

/-- Axis to pop. -/
def someAxis (active : Axis d → Bool) : Option (Axis d) :=
  if h : ∃ a, active a then some h.choose else none

def move (g : Drivers d) (h j : ℕ) : Option (Axis d) :=
  someAxis (fun a => g.selected a && a.pair.val == j / h)

/-- Data for a sequence of blocks with h pops per selected axis. -/
structure Route (d : ℕ) where
  n : ℕ
  g : Drivers d
  h : ℕ
  l : Lens d
  s : Stacks d

namespace Route

variable (r : Route d)

/-- Each selected axis has sufficient height. -/
def Enough : Prop := ∀ a, r.g.selected a → r.h ≤ r.l a

def tally (j : ℕ) (a : Axis d) := count r.h j a.pair

def pitch (j : ℕ) (i : Fin d) := r.g.expo (count r.h j i) i

def height (j : ℕ) : Lens d := fun a =>
  if r.g.selected a then r.l a - r.tally j a
  else if r.g.selected a.swap then r.tally j a + r.l a else r.l a

def word (j : ℕ) : Stacks d := fun a =>
  if r.g.selected a then drop (r.tally j a) (r.s a)
  else if r.g.selected a.swap then
    join (r.tally j a) (rev (r.tally j a) (r.s a.swap)) (r.s a)
  else r.s a

def symbol (j : ℕ) (a : Axis d) := top (r.word j a)

variable (K : Knobs)

def home (j : ℕ) := anchors K r.n (r.height j) (r.word j)

/-- Central fee at pickup on axis a. -/
def tax (j : ℕ) (a : Axis d) : ℝ :=
  if a.isRight then weight K r.n (r.symbol j a) * r.home K j a.swap else 0

def charge (j : ℕ) : ℝ :=
  (move r.g r.h j).elim 0 fun a => r.tax K j a - r.tax K (j + 1) a.swap

def total (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, r.charge K i

def pose (j : ℕ) : Lift d ℂ :=
  Lift.center (fun a => (r.home K j a : ℂ)) * diag (r.pitch j)
    * Lift.central (r.total K j : ℂ)

end Route

/-! ## Block scheduling -/

variable {h j : ℕ} {a : Axis d} {g : Drivers d}

lemma count_zero (h) (i : Fin d) : count h 0 i = 0 := by simp [count]

lemma count_end (h) (i : Fin d) : count h (d * h) i = h := by
  have := Nat.mul_le_mul_right h i.isLt
  rw [Nat.succ_mul] at this
  unfold count
  omega

lemma count_le (h j) (i : Fin d) : count h j i ≤ h := min_le_left ..

lemma count_succ (hh : 0 < h) (j) (i : Fin d) :
    count h (j + 1) i = if i.val = j / h then count h j i + 1 else count h j i := by
  have hit : i.val = j / h ↔ i.val * h ≤ j ∧ j < i.val * h + h := by
    rw [← Nat.succ_mul, ← Nat.le_div_iff_mul_le hh, ← Nat.div_lt_iff_lt_mul hh]
    omega
  unfold count
  rw [if_congr hit rfl rfl]
  split <;> omega

lemma move_info (hm : move g h j = some a) : g.selected a ∧ a.pair.val = j / h := by
  unfold move someAxis at hm
  split at hm
  · rename_i hex
    cases hm
    simpa using hex.choose_spec
  · contradiction

lemma move_none (hm : move g h j = none) (ha : g.selected a) : a.pair.val ≠ j / h := by
  intro he
  unfold move someAxis at hm
  rw [dite_eq_left ⟨a, by simpa [he]⟩] at hm
  contradiction

lemma unselected_swap (ha : g.selected a) : g.selected a.swap = false := by
  cases a <;> simp [Drivers.selected] at ha ⊢ <;> simp [ha]

lemma pair_ne {a c : Axis d} (h : c ≠ a) (hs : c ≠ a.swap) : c.pair ≠ a.pair := by
  cases a <;> cases c <;> intro e <;> cases e
  · exact h rfl
  · exact hs rfl
  · exact hs rfl
  · exact h rfl

namespace Route

variable (r : Route d) (K : Knobs)

lemma tally_swap (j) (a) : r.tally j a.swap = r.tally j a := by simp [tally]

lemma tally_le (j) (a) : r.tally j a ≤ r.h := count_le ..

lemma height_le (j) (a) : r.height j a ≤ r.h + r.l a := by
  have := r.tally_le j a
  unfold height
  split_ifs <;> omega

lemma symbol_lt (j a) : r.symbol j a < alphabet := top_lt ..

lemma pitch_zero : r.pitch 0 = 0 := by
  funext i
  rw [pitch, count_zero, Pi.zero_apply]
  unfold Drivers.expo
  split <;> simp

lemma height_zero : r.height 0 = r.l := by
  funext a
  simp [height, tally, count_zero]

lemma word_zero : r.word 0 = r.s := by
  funext a
  simp [word, tally, count_zero, rev_zero, drop_zero, join]

lemma total_zero : r.total K 0 = 0 := Finset.sum_range_zero _

lemma total_succ (j) : r.total K (j + 1) = r.total K j + r.charge K j :=
  Finset.sum_range_succ ..

lemma pose_zero : r.pose K 0 = place K r.n r.l r.s := by
  rw [pose, home, pitch_zero, height_zero, word_zero, total_zero,
    Complex.ofReal_zero, Lift.central_zero, diag_zero, mul_one, mul_one]
  rfl

lemma pitch_end : r.pitch (d * r.h) = r.g.expo r.h := by
  funext i
  rw [pitch, count_end]

lemma home_end (h : r.l = fun _ => r.h) :
    r.home K (d * r.h) = after K r.n r.h r.s r.g := by
  funext a
  rw [home, after, anchors, height, word, tally, count_end, h]
  cases r.g.selected a
  · cases r.g.selected a.swap
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false, Bool.cond_true]
      rw [revCenter_eq, center_join _ _ _ _ (rev_size ..)]
  · simp [center]

lemma pose_end (h : r.l = fun _ => r.h) :
    r.pose K (d * r.h) = drained K r.n r.h r.s r.g * Lift.central (r.total K (d * r.h) : ℂ) := by
  rw [pose, pitch_end, home_end r K h]
  rfl

lemma height_driver_end (ha : r.g.selected a) :
    r.height (d * r.h) a = r.l a - r.h := by
  rw [height, ite_eq_left ha, tally, count_end]

lemma word_driver_end (ha : r.g.selected a) :
    r.word (d * r.h) a = drop r.h (r.s a) := by
  rw [word, ite_eq_left ha, tally, count_end]

/-! ## Room along the sequence -/

lemma gain_pitch (j a) :
    gain (r.pitch j) a =
      if r.g.selected a then k * (r.tally j a : ℤ)
      else if r.g.selected a.swap then -(k * (r.tally j a : ℤ)) else 0 := by
  cases a <;> rename_i i <;>
    simp only [gain, Sum.elim_inl, Sum.elim_inr, pitch, tally,
      Sum.swap_inl, Sum.swap_inr, Drivers.selected, Drivers.expo,
      Axis.pair_inl, Axis.pair_inr]
  all_goals rcases r.g i with (_ | (_ | _)) <;> simp

variable {r K}

lemma room_pitch (hr : r.Enough) (j a) :
    2 ^ gain (r.pitch j) a * room K r.n (r.l a) = room K r.n (r.height j a) := by
  rw [gain_pitch, height]
  have eq : (2 : ℝ) ^ (k * (r.tally j a : ℤ)) = radix ^ (r.tally j a) := by
    rw [← Int.natCast_mul, zpow_natCast, pow_mul, radix_cast]
  split
  · rename_i ha
    have eqr := room_add K r.n (r.l a - r.tally j a) (r.tally j a)
    rw [Nat.sub_add_cancel ((r.tally_le ..).trans (hr _ ha))] at eqr
    rw [eq, mul_comm, eqr]
  · split
    · rw [zpow_neg, eq, Nat.add_comm, ← room_add K r.n (r.l a) (r.tally j a)]
      rw [mul_comm (room ..), inv_mul_cancel_left₀ (pow_ne_zero _ radix_cast_pos.ne')]
    · rw [zpow_zero, one_mul]

lemma pitch_in_box (hr : r.Enough) (j) {z} (hz : z ∈ box K r.n r.l) :
    (diag (r.pitch j)).f z ∈ box K r.n (r.height j) := by
  intro a
  rw [diag_norm, ← room_pitch hr]
  exact mul_le_mul_of_nonneg_left (hz a) (by positivity)

lemma small (hr : r.Enough) (j) {z} (hz : z ∈ box K r.n r.l) :
    ‖(r.pose K j).f z‖ ≤ K.tablet r.n :=
  place_le K r.n (r.height j) (r.word j) (pitch_in_box hr j hz)

private lemma magnify_tablet (K : Knobs) (n : ℕ) :
    (2 : ℝ) ^ magnify K n * K.tablet n = radix := by
  rw [magnify, pow_add, Knobs.tablet, radix_cast, mul_right_comm,
    mul_inv_cancel₀ (by positivity), one_mul]

lemma exposed (hr : r.Enough) (pos : 0 < r.height j a) :
    Exposed K r.n (box K r.n r.l) (r.pose K j) a (r.symbol j a) := by
  refine ⟨r.symbol_lt .., fun _ => small hr j, ?_⟩
  intro z hz
  let F := magnify K r.n
  obtain ⟨m, e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let tailCost := center m (tail (r.word j a))
  have digitR : (2 : ℝ) ^ F * r.home K j a = r.symbol j a + tailCost := by
    dsimp only [F, tailCost]
    rw [home, anchors, e, center, ← mul_assoc, magnify_tablet,
      mul_div_cancel₀ _ radix_cast_pos.ne', symbol]
  have digitC : (2 : ℂ) ^ F * r.home K j a = r.symbol j a + (tailCost : ℂ) := by
    exact_mod_cast digitR
  let Z := (diag (r.pitch j)).f z a
  have smallZ : 2 ^ F * ‖Z‖ ≤ 1 / 8 := by
    refine le_trans (mul_le_mul_of_nonneg_left (pitch_in_box hr j hz a)
      (pow_nonneg (by norm_num) F)) ?_
    have h : _ ≤ room K r.n 1 := room_anti K r.n pos
    refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
    dsimp only [F]
    rw [room, pow_one, ← mul_div_assoc, magnify_tablet]
    est [radix_cast_pos]
  change ‖2 ^ F * (Z + (r.home K j a : ℂ)) - (r.symbol j a : ℂ)‖ ≤ _
  rw [mul_add, digitC, add_comm ((r.symbol j a : ℂ)), ← add_assoc, add_sub_cancel_right]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have hn : 0 ≤ tailCost := center_nonneg ..
  have hl : tailCost ≤ 1 / 64 := center_le ..
  est [hn, hl, smallZ]

/-! ## Individual steps -/

lemma unchanged_pose (hh : 0 < r.h) (hm : move r.g r.h j = none) :
    r.pose K (j + 1) = r.pose K j := by
  have e (a) (ha : r.g.selected a) :
      count r.h (j + 1) a.pair = count r.h j a.pair := by
    rw [count_succ hh, ite_eq_right (move_none hm ha)]
  have es (a : Axis d) (ha : r.g.selected a.swap) :
      count r.h (j + 1) a.pair = count r.h j a.pair := by simpa using e _ ha
  have home : r.home K (j + 1) = r.home K j := by
    funext a
    simp only [Route.home, anchors, height, word, tally]
    split
    · rw [e a ‹_›]
    · split
      · rw [es a ‹_›]
      · rfl
  have pitch : r.pitch (j + 1) = r.pitch j := by
    funext i
    rw [Route.pitch, Route.pitch]
    rcases h : r.g i with _ | (_ | _)
    · simp [Drivers.expo, h]
    · have e := e (.inl i) (by simp [Drivers.selected, h])
      rw [Axis.pair_inl] at e
      rw [e]
    · have e := e (.inr i) (by simp [Drivers.selected, h])
      rw [Axis.pair_inr] at e
      rw [e]
  have charge : r.charge K j = 0 := by rw [Route.charge, hm]; rfl
  rw [pose, pose, home, pitch, total_succ, charge, add_zero]

section Move
variable (hh : 0 < r.h) (hm : move r.g r.h j = some a)
include hh hm

lemma tally_inc : r.tally (j + 1) a = r.tally j a + 1 := by
  rw [tally, count_succ hh, ite_eq_left (move_info hm).2]
  rfl

lemma height_pull (hr : r.Enough) : r.height j a = r.height (j + 1) a + 1 := by
  have ha := (move_info hm).1
  rw [height, ite_eq_left ha, height, ite_eq_left ha]
  have := (r.tally_le (j + 1) a).trans (hr a ha)
  have := tally_inc hh hm
  omega

lemma word_pull : r.word (j + 1) a = tail (r.word j a) := by
  have ha := (move_info hm).1
  rw [word, ite_eq_left ha, word, ite_eq_left ha, tally_inc hh hm, drop_succ]

lemma height_push : r.height (j + 1) a.swap = r.height j a.swap + 1 := by
  have ha := (move_info hm).1
  simp [height, ha, unselected_swap ha, tally_swap, tally_inc hh hm, Nat.add_right_comm]

lemma word_push : r.word (j + 1) a.swap = push (r.symbol j a) (r.word j a.swap) := by
  have ha := (move_info hm).1
  simp [symbol, word, ha, unselected_swap ha, tally_swap, tally_inc hh hm,
    rev_succ, join_push]

lemma symbol_push : r.symbol (j + 1) a.swap = r.symbol j a := by
  rw [symbol, word_push hh hm, top_push (r.symbol_lt j a)]

lemma home_other {c} (hc : c ≠ a) (hs : c ≠ a.swap) :
    r.home K (j + 1) c = r.home K j c := by
  have e : r.tally (j + 1) c = r.tally j c := by
    rw [tally, count_succ hh, ← (move_info hm).2, ite_eq_right (Fin.val_ne_of_ne (pair_ne hc hs))]
    rfl
  simp only [home, anchors, word, height, e]

lemma home_pull (hr : r.Enough) :
    r.home K j a - weight K r.n (r.symbol j a) = r.home K (j + 1) a / radix := by
  simp only [home, anchors, symbol]
  rw [height_pull hh hm hr, word_pull hh hm, center, add_div, mul_add, weight, add_sub_cancel_left,
    ← mul_div_assoc]

lemma home_push :
    r.home K (j + 1) a.swap - weight K r.n (r.symbol (j + 1) a.swap) = r.home K j a.swap / radix := by
  simp only [home, anchors]
  rw [height_push hh hm, word_push hh hm, symbol_push hh hm,
    center_push _ (r.symbol_lt ..), add_div, mul_add, weight, add_sub_cancel_left,
    ← mul_div_assoc]

lemma pitch_inc : zoom a k + r.pitch j = r.pitch (j + 1) := by
  funext i
  rw [Pi.add_apply, pitch, pitch, count_succ hh, ← (move_info hm).2]
  by_cases he : i = a.pair
  · subst i
    have ha := (move_info hm).1
    cases a <;> simp [Drivers.selected] at ha <;>
      simp [zoom, Drivers.expo, ha, mul_add, add_comm]
  · simp [zoom, he, Fin.val_ne_of_ne he]

end Move

/-! ### Lift compatibility across the picked-up digit -/

def reduced (r : Route d) (K : Knobs) (j : ℕ) (a : Axis d) : Pairs d ℂ :=
  (fun c => (r.home K j c : ℂ)) + Pi.single a (-(weight K r.n (r.symbol j a) : ℂ))

lemma pull_pose (r : Route d) (K : Knobs) (j a) :
    pull K r.n a (r.symbol j a) * r.pose K j =
      Lift.center (r.reduced K j a) * diag (r.pitch j) *
        Lift.central ((r.total K j + r.tax K j a : ℝ) : ℂ) := by
  have fee : (r.tax K j a : ℂ) =
      -(if a.isRight then -(weight K r.n (r.symbol j a) : ℂ) * (r.home K j a.swap : ℂ) else 0) := by
    rw [tax]; split <;> simp
  rw [pull, pose, ← mul_assoc, ← mul_assoc, Lift.center_mul_center, Pairs.pq_single,
    reduced, ← fee, Complex.ofReal_add, add_comm (r.total K j : ℂ), Lift.central_add,
    mul_assoc (Lift.center _), (Lift.central_commute _ (diag _)).eq]
  simp only [mul_assoc]

lemma diag_reduced (hh : 0 < r.h) (hm : move r.g r.h j = some a) (hr : r.Enough) :
    (diag (zoom a k)).f (r.reduced K j a) = r.reduced K (j + 1) a.swap := by
  funext c
  rw [diag_f, gain_zoom, reduced, reduced, Pi.add_apply, Pi.add_apply]
  by_cases he : c = a
  · subst c
    rw [ite_eq_left rfl, zpow_natCast, Pi.single_eq_same, Pi.single_eq_of_ne a.swap_ne_self.symm,
      add_zero]
    have hr' := home_pull (K := K) hh hm hr
    rw [← sub_eq_add_neg, ← Complex.ofReal_sub, hr', radix_cast, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat, mul_div_cancel₀ _ (pow_ne_zero _ (NeZero.ne _))]
  rw [ite_eq_right he, Pi.single_eq_of_ne he, add_zero]
  by_cases hs : c = a.swap
  · subst c
    rw [ite_eq_left rfl, Pi.single_eq_same, zpow_neg, zpow_natCast, ← sub_eq_add_neg,
      ← Complex.ofReal_sub, home_push hh hm, radix_cast, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat, div_eq_inv_mul]
  · rw [ite_eq_right hs, Pi.single_eq_of_ne hs, add_zero, zpow_zero, one_mul, home_other hh hm he hs]

lemma cross (hh : 0 < r.h) (hm : move r.g r.h j = some a) (hr : r.Enough) :
    diag (zoom a k) * (pull K r.n a (r.symbol j a) * r.pose K j) =
      pull K r.n a.swap (r.symbol j a) * r.pose K (j + 1) := by
  rw [pull_pose, ← symbol_push hh hm, pull_pose,
    ← mul_assoc, ← mul_assoc, diag_mul_center, diag_reduced hh hm hr,
    mul_assoc _ (diag (zoom a k)) (diag _),
    ← diag_add, pitch_inc hh hm, total_succ, charge, hm, Option.elim_some, add_assoc, sub_add_cancel]

lemma exposed_driver (hh : 0 < r.h) (hm : move r.g r.h j = some a) (hr : r.Enough) :
    Exposed K r.n (box K r.n r.l) (r.pose K j) a (r.symbol j a) :=
  exposed hr (by rw [height_pull hh hm hr]; exact Nat.zero_lt_succ _)

lemma exposed_partner (hh : 0 < r.h) (hm : move r.g r.h j = some a) (hr : r.Enough) :
    Exposed K r.n (box K r.n r.l) (r.pose K (j + 1)) a.swap (r.symbol j a) := by
  rw [← symbol_push hh hm]
  exact exposed hr (by rw [height_push hh hm]; exact Nat.zero_lt_succ _)

end Route
end OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static

/-!
## Pop sweeps

The formulas for snapshots in `Route` are parallel, with only routing,
digit operations, and arithmetic including polynomial-length sums.
Therefore we get executions for sweeps. In particular we can predict
inside a read of a single bit of a possibly deep stack.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static
open CB Macro NC Filter

variable {d : ℕ} {A : Alphabet d} {α : Type} {C : Ctx α} {m : NC.Mode}

@[nc] lemma runs_count {h j : α → ℕ} {i : α → Fin d}
    (hh : Runs m C h) (hj : Runs m C j) (hi : Runs m C i) :
    Runs m C (fun x => count (h x) (j x) (i x)) := by
  have := hi.finite Fin.val
  unfold count; nc

@[nc] lemma poly_count {l : Filter α} {u h j : α → ℕ} {i : α → Fin d}
    (hh : IsPoly l u h) : IsPoly l u (fun x => count (h x) (j x) (i x)) :=
  hh.mono (.of_forall fun _ => count_le ..)

@[nc] lemma runs_move {g : α → Drivers d} {h j}
    (hg : Runs m C g) (hh : Runs m C h) (hj : Runs m C j) :
    Runs m C (fun x => move (g x) (h x) (j x)) := by
  unfold move
  exact Runs.finite (Runs.pi fun a => by nc) someAxis

namespace Route

@[nc_pred] structure Known (m : NC.Mode) (C : Ctx α) (r : α → Route d) : Prop where
  large : Large C (fun x => (r x).n)
  g : Runs m C (fun x => (r x).g)
  h : Runs m C (fun x => (r x).h)
  l : Runs m C (fun x => (r x).l)
  s : Runs m C (fun x => (r x).s)
  short : ∀ᶠ x in C.l, (r x).h ≤ (r x).n ∧ ∀ a, (r x).l a ≤ (r x).n

namespace Known

variable {r : α → Route d} (known : Known m C r)
include known

lemma lift {β : Type} {F : Ctx β} {p : β → α} (e : Ext C F p) :
    Known m F (fun x => r (p x)) :=
  ⟨known.large.lift e, known.g.lift e, known.h.lift e, known.l.lift e, known.s.lift e,
    e.tendsto.eventually known.short⟩

attribute [local nc] Known.g Known.h Known.l Known.s

lemma poly_h : C.Poly (fun x => (r x).h) :=
  known.large.poly.mono (known.short.mono fun _ => And.left)

lemma poly_l (a : α → Axis d) : C.Poly (fun x => (r x).l (a x)) :=
  known.large.poly.mono (known.short.mono fun _ h => h.2 _)

variable {j : α → ℕ}

@[nc] lemma runs_pitch (hj : Runs m C j) :
    Runs m C (fun x => (r x).pitch (j x)) := by
  unfold pitch; nc

lemma poly_pitch (i : Fin d) :
    C.Poly (fun x => ((r x).pitch (j x) i).natAbs) :=
  poly_expo (poly_count known.poly_h) _

@[nc] lemma runs_height (hj : Runs m C j) :
    Runs m C (fun x => (r x).height (j x)) := by
  unfold height tally; nc

lemma poly_height (a : α → Axis d) :
    C.Poly (fun x => (r x).height (j x) (a x)) :=
  (known.poly_h.add (known.poly_l a)).mono (.of_forall fun _ => height_le ..)

@[nc] lemma runs_word (hj : Runs m C j) :
    Runs m C (fun x => (r x).word (j x)) := by
  unfold word tally; nc [known.poly_h]

@[nc] lemma runs_symbol (hj : Runs m C j) {a} (ha : Runs m C a) :
    Runs m C (fun x => (r x).symbol (j x) (a x)) := by
  unfold symbol; nc

variable (K : Knobs)

@[nc] lemma homeQ (hj : Runs m C j) {a} (ha : Runs m C a) :
    RunsQ m C (fun x => (r x).home K (j x) (a x)) := by
  unfold home anchors; nc [known.large, known.poly_height (j := j) a]

@[nc] lemma taxQ (hj : Runs m C j) (a : Axis d) :
    RunsQ m C (fun x => (r x).tax K (j x) a) := by
  unfold tax; nc [known.large]

@[nc] lemma chargeQ (hj : Runs m C j) :
    RunsQ m C (fun x => (r x).charge K (j x)) := by
  refine RunsQ.eval_finite (f := fun x av => Option.elim av 0 fun a =>
    (r x).tax K (j x) a - (r x).tax K (j x + 1) a.swap) ?_ (by nc)
  rintro (_ | _)
  · exact .zero
  · exact (known.taxQ K hj _).sub (known.taxQ K hj.succ _)

@[nc] lemma totalQ (hj : Runs m C j) (pj : C.Poly j) :
    RunsQ m C (fun x => (r x).total K (j x)) :=
  RunsQ.sum_range hj pj (fun _ _ _ e _ hi _ => (known.lift e).chargeQ K hi.up)

@[nc] lemma runs_pose (hj : Runs m C j) (pj : C.Poly j) :
    RunsLift m C (fun x => (r x).pose K (j x)) :=
  ((RunsLift.center (.pi fun a => (known.homeQ K hj (.const a)).runsR.ofReal)).mul
    (runs_diag (by intro; nc) (known.poly_pitch))).mul
      (.central (known.totalQ K hj pj).runsR.ofReal)

end Known
end Route

/-! ## Transfer sweep -/

variable {E : Engine A} {K : Knobs} (T : Kit E K)
namespace Kit

def slot (n : ℕ) : Option (Axis d) → Plan d
  | none => List.replicate (T.popLen n) .skip
  | some a => T.pop n a

def transfer (n : ℕ) (g : Drivers d) (h : ℕ) : Plan d :=
  sweep (d * h) (fun j => T.slot n (move g h j))

lemma length_slot (n dir) : (T.slot n dir).length = T.popLen n := by
  cases dir
  · exact List.length_replicate
  · exact T.length_pop ..

lemma length_transfer (n g h) : (T.transfer n g h).length = d * h * T.popLen n :=
  length_sweep (fun _ _ => T.length_slot ..)

@[nc] lemma index_slot {n} (hn : Runs .nc C n) (pn : C.Poly n)
    {dir} (hr : Runs .nc C dir) :
    Index .nc C (fun x => T.slot (n x) (dir x)) := by
  apply Index.finite_bind hr
  rintro (_ | a)
  · exact .replicate (T.runs_popLen hn) (.const _)
  · exact T.index_pop hn pn (.const a)

@[nc] lemma index_transfer {n} (hn : Runs .nc C n) (pn : C.Poly n)
    {g h} (hg : Runs .nc C g) (hh : Runs .nc C h) :
    Index .nc C (fun x => T.transfer (n x) (g x) (h x)) :=
  index_sweep ((Runs.const d).mul hh) (T.runs_popLen hn)
    (fun _ _ _ _ => ⟨.of_forall fun _ => T.length_slot .., by nc⟩)

variable {mem : α → ℕ}

include T in
lemma inside_pose {r : α → Route d} (rk : Route.Known m C r)
    (ok : ∀ᶠ x in C.l, (mem x).size ≤ limit K (r x).n ∧ (r x).Enough)
    (j : α → ℕ) :
    ∀ᶠ x in C.l, State.In ⟨mem x, (r x).pose K (j x)⟩
      (fmt E K (r x).n) (box K (r x).n (r x).l) := by
  filter_upwards [ok, rk.large.eventually (T.ready.tablet_eps 1)] with x h he
  rw [one_mul] at he
  exact ⟨h.1.trans limit_le, fun _ hz => (Route.small h.2 _ hz).trans he⟩

lemma step {r : α → Route d} {j} (rk : Route.Known m C r)
    (hm : Runs m C mem)
    (hj : Runs m C j) (pj : C.Poly j)
    (dir : Option (Axis d))
    (ok : ∀ᶠ x in C.l, (mem x).size ≤ limit K (r x).n ∧ (r x).Enough ∧
      0 < (r x).h ∧ move (r x).g (r x).h (j x) = dir) :
    Exec m C (fun x => fmt E K (r x).n)
      (fun x => T.slot (r x).n dir)
      (fun x => box K (r x).n (r x).l)
      (fun x => ⟨mem x, (r x).pose K (j x)⟩)
      (fun x => ⟨mem x, (r x).pose K (j x + 1)⟩) := by
  cases dir with
  | none =>
    refine (Exec.idle (s := fun x => ⟨mem x, (r x).pose K (j x)⟩)
      (T.runs_popLen rk.large.runs) ⟨hm, rk.runs_pose K hj pj⟩
      (T.inside_pose rk (ok.mono fun _ h => ⟨h.1, h.2.1⟩) j)).dst ?_
    filter_upwards [ok] with x h
    rw [Route.unchanged_pose h.2.2.1 h.2.2.2]
  | some a =>
    refine T.exec_pop rk.large (.const a) hm (rk.runs_pose K hj pj)
      (rk.runs_pose K hj.succ pj.succ) (rk.runs_symbol hj (.const a)) ?_
    filter_upwards [ok] with x h
    obtain ⟨hmem, hr, hh, he⟩ := h
    exact ⟨hmem, Route.exposed_driver hh he hr, Route.exposed_partner hh he hr, Route.cross hh he hr⟩

lemma exec_transfer {r : α → Route d} (rk : Route.Known m C r)
    (hg : Runs .nc C (fun x => (r x).g)) (hh : Runs .nc C (fun x => (r x).h))
    (hm : Runs m C mem)
    (ok : ∀ᶠ x in C.l, (mem x).size ≤ limit K (r x).n ∧ (r x).Enough) :
    Exec m C (fun x => fmt E K (r x).n)
      (fun x => T.transfer (r x).n (r x).g (r x).h)
      (fun x => box K (r x).n (r x).l)
      (fun x => ⟨mem x, place K (r x).n (r x).l (r x).s⟩)
      (fun x => ⟨mem x, (r x).pose K (d * (r x).h)⟩) := by
  refine (Exec.sweep_start ((Runs.const d).mul hh) (T.runs_popLen rk.large.runs)
    (fun x i => ⟨mem x, (r x).pose K i⟩)
    ⟨hm, rk.runs_pose K (.const 0) (IsPoly.const 0)⟩
    (T.inside_pose rk ok _) ?_).src (.of_forall fun _ => by simp only [Route.pose_zero])
  intro β F p e i hi bi
  have pi := ((IsPoly.const d).mul (e.poly rk.poly_h)).mono (bi.mono fun _ h => h.le)
  refine ⟨.of_forall fun _ => T.length_slot ..,
    Exec.finite_cases (runs_move (hg.lift e) (hh.lift e) hi) (fun dir => ?_)⟩
  refine (T.step (rk.lift (e.trans (Ext.on F _))) ((hm.lift e).on _)
    (hi.up.on _) ((Ext.on F _).poly pi) dir ?_).plan ?_
  · apply F.eventually_on.mpr
    filter_upwards [bi, e.tendsto.eventually ok] with x hb h hd
    exact ⟨h.1, h.2, Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hb), hd⟩
  · exact F.mem_on.mono fun _ h => congrArg _ h.symm

end Kit

/-! ## Bit reader -/

lemma size_toggle {w mem t : ℕ} (hm : mem.size ≤ w) (ht : t < w) (bit : Bool) :
    (Rev.toggle mem t bit).size ≤ w := by
  cases bit
  · exact hm
  · exact Nat.size_le.mpr (Nat.xor_lt_two_pow (Nat.size_le.mp hm)
      (Nat.size_le.mp (Nat.size_pow.trans_le ht)))

def pointing (a : Axis d) : Drivers d :=
  fun i => if i = a.pair then some a.isRight else none

lemma pointing_selected (a c : Axis d) :
    (pointing a).selected c ↔ c = a := by
  cases a <;> cases c <;> simp [Drivers.selected, pointing]

namespace Kit

def readBit (n : ℕ) (a : Axis d) (j target : ℕ) : Plan d :=
  let path := T.transfer n (pointing a) (j / b)
  path ++ see K n a (j % b) target ++ undo path

/-- Polynomial envelope for the length of in-bounds reads. -/
def readLen (n : ℕ) := 2 * (d * n * T.popLen n) + 1

lemma length_readBit (a) {n j} (hj : j < b * n) (target) :
    (T.readBit n a j target).length ≤ T.readLen n := by
  have h : j / b < n := (Nat.div_lt_of_lt_mul hj)
  have := Nat.mul_le_mul_right (T.popLen n) (Nat.mul_le_mul_left d h.le)
  simp only [readBit, List.length_append, length_transfer, length_undo, see,
    List.length_singleton, readLen]
  omega

@[nc] lemma runs_readLen {n} (hn : Runs m C n) :
    Runs m C (fun x => T.readLen (n x)) := by unfold readLen; nc

@[nc] lemma poly_readLen {l : Filter α} {u n} (hn : IsPoly l u n) :
    IsPoly l u (fun x => T.readLen (n x)) := by unfold readLen; nc

variable {n j t mem : α → ℕ} {a : α → Axis d}

@[nc] lemma index_readBit (hn : Runs .nc C n) (pn : C.Poly n)
    (ha : Runs .nc C a) (hj : Runs .nc C j) (ht : Runs .nc C t) :
    Index .nc C (fun x => T.readBit (n x) (a x) (j x) (t x)) := by
  have := ha.finite pointing
  unfold readBit; nc

lemma exec_readBit {l : α → Lens d} {s : α → Stacks d}
    (hn : Large C n) (ha : Runs .nc C a) (hj : Runs .nc C j) (ht : Runs m C t)
    (hl : Runs m C l) (hs : Runs m C s) (hm : Runs m C mem)
    (ok : ∀ᶠ x in C.l, j x < b * l x (a x) ∧ (∀ c, l x c ≤ n x) ∧
      (mem x).size ≤ limit K (n x) ∧ t x < limit K (n x)) :
    Exec m C (fun x => fmt E K (n x)) (fun x => T.readBit (n x) (a x) (j x) (t x))
      (fun x => box K (n x) (l x))
      (fun x => ⟨mem x, place K (n x) (l x) (s x)⟩)
      (fun x => ⟨Rev.toggle (mem x) (t x) ((s x (a x)).testBit (j x)),
        place K (n x) (l x) (s x)⟩) := by
  let r (x : α) : Route d := ⟨n x, pointing (a x), j x / b, l x, s x⟩
  have short : ∀ᶠ x in C.l, (r x).h < (r x).l (a x) :=
    ok.mono fun _ h => Nat.div_lt_of_lt_mul h.1
  have hg := ha.finite pointing
  have hh := hj.div (.const b)
  have rk : Route.Known m C r :=
    ⟨hn, hg.up, hh.up, hl, hs, (ok.and short).mono fun _ h =>
      ⟨h.2.le.trans (h.1.2.1 _), h.1.2.1⟩⟩
  have hr : ∀ᶠ x in C.l, (r x).Enough := by
    filter_upwards [short] with x h c hc
    rw [(pointing_selected _ _).mp hc]
    exact h.le
  have left := T.exec_transfer rk hg hh hm ((ok.mono fun _ h => h.2.2.1).and hr)
  have clk := (Runs.const d).mul rk.h
  have selected (x) : (r x).g.selected (a x) := (pointing_selected ..).mpr rfl
  have test := T.exec_see hn hm (rk.runs_pose K clk ((IsPoly.const d).mul rk.poly_h))
    (rk.runs_symbol clk ha.up) (hj.mod (.const b)).up ht (a := a) (dom := fun x => box K (n x) (l x)) (by
      filter_upwards [ok, hr, short] with x h he hs
      exact ⟨Nat.mod_lt _ b_pos, h.2.2.2.trans_le limit_le, h.2.2.1.trans limit_le,
        Route.exposed he (by rw [Route.height_driver_end _ (selected x)]; exact Nat.sub_pos_of_lt hs)⟩)
  let new x := Rev.toggle (mem x) (t x) (((r x).symbol (d * (r x).h) (a x)).testBit (j x % b))
  have right := T.exec_transfer rk hg hh (mem := new) test.dst_runs.mem
    ((ok.mono fun _ h => size_toggle h.2.2.1 h.2.2.2 _).and hr)
  refine ((left.append test).append right.rev).dst (.of_forall fun x => ?_)
  dsimp only [new]
  rw [Route.symbol, Route.word_driver_end _ (selected x), testBit_top_drop _ _ (Nat.mod_lt _ b_pos)]
  dsimp only [r]
  rw [Nat.div_add_mod]

end Kit
end OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static
