module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Chip
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.SeatBounds
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CC.PacketSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.JobNC

/-!
# The cleared frame

Geometry and digit expansion for executing a static shear.

After draining the static stacks on its driver axes, we can mint a
shear in the cleared frame; conjugating to offsets gives an exact
shear again. If the desired coefficient in offsets is dyadic with
linear bit bound, so is the coefficient to mint.

For scheduling reasons we will do this one digit at a time: after
reading and deciding on the digit, drain–mint–undrain and then erase
the digit again. Signed-magnitude expansion ensures partial sums
stay on a segment, so we have room at every step.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Static

open Filter CD Two NC

variable {d : ℕ}

theorem degree_bound (s : Shape d) : s.degree ≤ 3 := by cases s <;> rw [Shape.degree] <;> decide

theorem single (s : Shape d) (i : Fin d) :
    (.inr i ∈ s.drivers → .inl i ∉ s.drivers) := by
  cases s with
  | ct => exact fun h => (Finset.notMem_empty _ h).elim
  | lin a | quad a | cubic a =>
    simpa only [Shape.drivers, Finset.mem_singleton] using
      (show Sum.inr i = a → Sum.inl i ≠ a from by rintro rfl; nofun)
  | mix a b =>
    rw [Shape.drivers]
    split
    · exact fun h => (Finset.notMem_empty _ h).elim
    · rename_i h
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl) (e | e) <;> cases e <;> exact h rfl

/-- Draught: choose an axis on each pair to clear. -/
def select (s : Shape d) : Drivers d :=
  fun i => some (decide (.inr i ∈ s.drivers))

theorem selected {s : Shape d} {x} (hx : x ∈ s.drivers) : (select s).selected x := by
  cases x with
  | inr => rw [Drivers.selected, select, decide_eq_true hx]; exact beq_self_eq_true _
  | inl i =>
    rw [Drivers.selected, select, decide_eq_false fun h => single s i h hx]
    exact beq_self_eq_true _

private theorem gain_selected {g : Drivers d} {x} (hx : g.selected x) (h : ℕ) :
    gain (g.expo h) x = (↑(CD.k * h) : ℤ) := by
  rw [Int.natCast_mul]
  cases x <;> rw [Drivers.selected, beq_iff_eq] at hx
  · rw [gain, Sum.elim_inl, Drivers.expo, hx]
  · rw [gain, Sum.elim_inr, Drivers.expo, hx, neg_neg]

variable (k : Knobs) (n : ℕ)

/-- Power of two due to magnification on drivers. -/
def shift (s : Shape d) := (CD.k * CK.depth k n) * s.degree

/-- Static stack lengths. -/
def lengths : Lens d := fun _ => CK.depth k n

def cleared (s : Shape d) (w : Stacks d) : Lift d ℂ :=
  drained k n (CK.depth k n) w (select s)

theorem pull (s : Shape d) (w : Stacks d) (t : ℂ) :
    s.lift t * cleared k n s w =
      cleared k n s w * s.lift (t * 2 ^ shift k n s) := by
  rw [cleared, drained, Commute.left_comm, mul_assoc]
  · congr 1
    rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc, shift, pow_mul, CB.diag]
    apply s.lift_conj
    intro x hx z
    change ((CB.diag _).f z) x = _
    rw [diag_f, gain_selected (selected hx), zpow_natCast]
  · exact Commute.mul_right (Lift.central_commute ..).symm
      (s.lift_commute_translate _ (fun x hx => by
        rw [after, selected hx, Bool.cond_true, Complex.ofReal_zero]))

/-- Coefficient in the cleared frame. -/
def small (s : Shape d) (t : ℝ) : ℝ :=
  t * (2 ^ shift k n s)⁻¹

/-- Strength limit (in the original frame) for the service here. -/
def limit (m : ℕ) : ℝ :=
  scaleL n ^ (((m : ℝ) * 0.79 - 0.1) * k.A)

structure Demand (N : ℕ) (s : Shape d) (t : ℝ) : Prop where
  bound : |t| ≤ limit k n s.degree
  dyad : DyadAt (N * n) t

/-- Precision for the coefficient in the cleared frame. -/
def bits (N n : ℕ) : ℕ := (N + 3) * n

section Bounds

theorem allowance_le (m : ℕ) : allowance k n m ≤ limit k n m := by
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
  split
  · est [show 0 ≤ k.A from (k.lo_pos _).le]
  · rename_i h
    est [show 0 ≤ k.A from (k.lo_pos _).le, show (2 : ℝ) ≤ m from by exact_mod_cast not_lt.mp h]

theorem lower_depth : 0.79 * k.A * n ≤ ((CD.k * CK.depth k n : ℕ) : ℝ) := by
  rw [CK.depth, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  est [(CK.trim_bounds k n).1, show 0 < (CD.k : ℝ) from Nat.cast_pos.mpr CD.k_pos]

theorem upper_depth :
    RateBound atTop id (0.79 * k.A) (fun i => CD.k * CK.depth k i) := by
  have : 0 < (CD.k : ℝ) := Nat.cast_pos.mpr CD.k_pos
  let u : ℝ := 0.79 / (4 * CD.k) * k.A
  have hu : 0 ≤ u := by unfold u; positivity

  rw [show 0.79 * k.A = CD.k * (↑(4 : ℕ) * u) from by
    rw [Nat.cast_ofNat]; unfold u; est [this]]
  exact ((RateBound.ceil_mul hu).nsmul 4).nsmul CD.k

theorem small_le (s : Shape d) (t : ℝ) (h : |t| ≤ limit k n s.degree) :
    |small k n s t| ≤ scaleL n ^ (-0.1 * k.A) := by
  rw [small, abs_mul, abs_inv, abs_of_pos (pow_pos (zero_lt_two (α := ℝ)) (shift k n s)),
    ← div_eq_mul_inv, div_le_iff₀ (pow_pos zero_lt_two _)]
  apply h.trans
  rw [limit, ← Real.rpow_natCast_mul zero_le_two, ← Real.rpow_natCast_mul zero_le_two,
    ← Real.rpow_natCast 2, ← Real.rpow_add zero_lt_two, shift, Nat.cast_mul]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  est [lower_depth k n]

variable {D : Dim} {A : CB.Alphabet D.d}

/-- Clearances for everything needed in the static service. -/
structure Room (E : CB.Engine A) : Prop where
  seats : CK.SeatBounds E k n
  depth : CD.k * CK.depth k n ≤ n
  tablet : k.tablet n ≤ (fmt E k n).unit ^ 3
  strength : scaleL n ^ (-0.1 * k.A) ≤ (2 ^ (6 * (fmt E k n).shift))⁻¹
  files : 8 ≤ k.width n

variable {k n} {E : CB.Engine A}

theorem eventually_room (hs : CK.Seats E k) (hr : Ready E k) :
    ∀ᶠ n in atTop, Room k n E := by
  have d : 0.79 * k.A < 1 := by est [show k.A ≤ 1 from k.lo_le_one _]
  have hshift := (rate_shift (n := id) (f := atTop) E k).nsmul 6
  rw [Nat.cast_ofNat] at hshift
  filter_upwards [hs, (upper_depth k).eventually_lt_mul tendsto_id d, hr.tablet 1,
    hshift.eventually_lt_mul tendsto_id hr.sep,
    k.tendsto_width.eventually (eventually_ge_atTop 8)] with n hs hd ht hr hw
  rw [one_mul] at hd ht
  refine ⟨hs, Nat.cast_le.mp hd.le, ht, ?_, hw⟩
  rw [← Real.rpow_natCast_mul zero_le_two, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  rw [id_eq] at hr
  est [hr]

theorem Room.height (hr : Room k n E) : CK.depth k n ≤ n :=
  (Nat.le_mul_of_pos_left _ CD.k_pos).trans hr.depth

theorem Demand.grid (hr : Room k n E) {N} {s : Shape d} {t} (h : Demand k n N s t) :
    DyadAt (bits N n) (small k n s t) := by
  refine (h.dyad.mul (DyadAt.inv_two_pow _)).mono ?_
  rw [bits, Nat.add_mul, Nat.mul_comm 3]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul hr.depth (degree_bound s))

end Bounds

section Chips

variable (N : ℕ) (s : Shape d) (t : ℝ) (j : ℕ)

/-- Number of digit operations. -/
def count (N n : ℕ) := 2 * (bits N n + 1)

/-- Digit requested at step j. -/
def digit := Chip.onBit (bits N n) (small k n s t) j

/-- Mint depth. -/
def level (N n j : ℕ) := bits N n - j / 2

/-- Action in offsets through j digits. -/
def frame : Lift d ℂ :=
  s.lift ((Chip.part (bits N n) (small k n s t) j * 2 ^ shift k n s : ℝ) : ℂ)

theorem mint_mul (hj : j < count N n) (w : Stacks d) :
    s.lift (if digit k n N s t j then (coin (Chip.parity j) (level N n j) : ℂ) else 0) *
        (cleared k n s w * frame k n N s t j) =
      cleared k n s w * frame k n N s t (j + 1) := by
  rw [← mul_assoc, pull, mul_assoc, frame, frame, ← s.lift_add, Chip.part_coin _ _ _ hj,
    add_mul, Complex.ofReal_add, add_comm]
  simp only [digit, level, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    apply_ite Complex.ofReal, Complex.ofReal_zero]

theorem frame_zero : frame k n N s t 0 = 1 := by
  rw [frame, Chip.part_zero, zero_mul, Complex.ofReal_zero, Shape.lift_zero]

theorem large : small k n s t * 2 ^ shift k n s = t := by
  rw [small, inv_mul_cancel_right₀ (pow_ne_zero _ two_ne_zero)]

private theorem dom_segment {z} (hz : z ∈ domain k n s t)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ‖s.step ((a * t : ℝ) : ℂ) z‖ ≤ radius k n := by
  have hc := convex_closedBall _ _ (mem_closedBall_zero_iff.mpr hz.1)
    (mem_closedBall_zero_iff.mpr hz.2)
    (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel ..)
  rw [Shape.step, smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at hc
  rw [Shape.step, Complex.ofReal_mul, ← Complex.real_smul, smul_assoc]
  exact mem_closedBall_zero_iff.mp hc

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}
variable {k n N s t} {j}

theorem Demand.level (hr : Room k n E) (h : Demand k n N s t) (hb : digit k n N s t j) :
    6 * (fmt E k n).shift ≤ level N n j :=
  Chip.onBit_depth (h.grid hr) ((small_le _ _ _ _ h.bound).trans hr.strength) hb

theorem Demand.frame_end (hr : Room k n E) (h : Demand k n N s t) :
    frame k n N s t (count N n) = s.lift (t : ℂ) := by
  have hx := (small_le _ _ _ _ h.bound).trans (hr.strength.trans
    (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)))
  rw [frame, count, Chip.part_full (h.grid hr) hx, large]

theorem Demand.maps (hr : Room k n E) (h : Demand k n N s t) (j : ℕ) :
    Set.MapsTo (frame k n N s t j).f (domain k n s t) (box k n (lengths k n)) := by
  obtain ⟨a, ha, e⟩ := Chip.part_segment (h.grid hr) j
  intro z hz x
  rw [frame, e, mul_assoc, large, Shape.f_lift]
  exact (norm_le_pi_norm _ x).trans ((dom_segment _ _ _ _ hz ha).trans hr.seats.room)

end Chips

section Easy

variable (N : ℕ) {α : Type} {C : Ctx α} {m : NC.Mode} {n j : α → ℕ} {s : α → Shape d} {t : α → ℝ}

@[nc] theorem runs_lengths (hn : Runs m C n) :
    Runs m C (fun a => lengths (d := d) k (n a)) :=
  Runs.pi fun _ => CK.runs_depth k hn

@[nc] theorem runs_select (hs : Runs m C s) :
    Runs m C (fun a => select (s a)) :=
  hs.finite _

@[nc] theorem runs_bits (hn : Runs m C n) :
    Runs m C (fun a => bits N (n a)) := by
  unfold bits
  nc

@[nc] theorem runs_count (hn : Runs m C n) :
    Runs m C (fun a => count N (n a)) := by
  unfold count
  nc

@[nc] theorem runs_level (hn : Runs m C n) (hj : Runs m C j) :
    Runs m C (fun a => level N (n a) (j a)) := by
  unfold level
  nc

@[nc] theorem runs_shift (hn : Runs m C n) (hs : Runs m C s) :
    Runs m C (fun a => shift k (n a) (s a)) := by
  unfold shift
  nc

variable {f : Filter α} {u : α → ℕ}

@[nc] theorem poly_bits (pn : NC.IsPoly f u n) :
    NC.IsPoly f u (fun a => bits N (n a)) := by
  unfold bits
  nc

@[nc] theorem poly_count (pn : NC.IsPoly f u n) :
    NC.IsPoly f u (fun a => count N (n a)) := by
  unfold count
  nc

@[nc] theorem poly_shift (pn : NC.IsPoly f u n) :
    NC.IsPoly f u (fun a => shift k (n a) (s a)) := by
  have : NC.IsPoly f u (fun a => (s a).degree) :=
    (NC.IsPoly.const _).mono (.of_forall fun _ => degree_bound _)
  unfold shift
  nc

@[nc] theorem runs_small (hn : Runs m C n) (pn : C.Poly n)
    (hs : Runs m C s) (ht : RunsQ m C t) :
    RunsQ m C (fun a => small k (n a) (s a) (t a)) := by
  unfold small
  nc

@[nc] theorem runs_digit (hn : Runs m C n) (pn : C.Poly n)
    (hs : Runs m C s) (ht : RunsQ m C t) (hj : Runs m C j) :
    Runs m C (fun a => digit k (n a) N (s a) (t a) (j a)) := by
  unfold digit
  nc

@[nc] theorem runs_frame (hn : Runs m C n) (pn : C.Poly n)
    (hs : Runs m C s) (ht : RunsQ m C t) (hj : Runs m C j) :
    RunsLift m C (fun a => frame k (n a) N (s a) (t a) (j a)) := by
  have hp : RunsR m C (fun a => (2 : ℝ) ^ shift k (n a) (s a)) := RunsQ.runsR (by nc)
  unfold frame
  nc

end Easy

section Spare

/-- Caller can use this many bits; the next bit is scratch. -/
def spare := k.width n / 4

variable {α : Type} {n : α → ℕ}

@[nc] theorem runs_spare {m : NC.Mode} {C} (hn : Runs m C n) :
    Runs m C (fun a => spare k (n a)) := by
  unfold spare
  nc

@[nc] theorem poly_spare {f u} (pn : NC.IsPoly f u n) :
    NC.IsPoly f u (fun a => spare k (n a)) := by
  unfold spare
  exact (k.poly_width pn).div _

end Spare

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}
variable {k n}

theorem blank_spare {m : ℕ} (h : m.size ≤ spare k n) :
    blank (spare k n) m = m := by
  rw [blank, testBit_of_size_le h]; rfl

theorem read_spare {m : ℕ} (h : m.size ≤ spare k n) (x : Bool) :
    (Rev.Wire.bit (spare k n)).read (Rev.toggle m (spare k n) x) = x := by
  rw [Rev.Wire.read, Rev.testBit_toggle, testBit_of_size_le h, decide_eq_true rfl,
    Bool.and_true, Bool.false_xor]

namespace Room

variable (hr : Room k n E) {m : ℕ}
include hr

theorem spare_lt : spare k n < k.width n / 2 := by
  have := hr.files
  unfold spare
  omega

theorem toggled (h : m.size ≤ spare k n) (x : Bool) :
    (Rev.toggle m (spare k n) x).size ≤ k.width n / 2 := by
  cases x
  · exact h.trans hr.spare_lt.le
  · rw [Nat.size_le]
    exact Nat.xor_lt_two_pow (Nat.size_le.mp (h.trans hr.spare_lt.le))
      (Nat.pow_lt_pow_right (by decide) hr.spare_lt)

theorem valid {w : Stacks D.d} (hm : m.size ≤ spare k n) (hw : Fits (lengths k n) w) :
    ValidQ k n (spare k n) (lengths k n) m w := by
  have h := hr.spare_lt.trans_le (show _ ≤ cap k n from by unfold cap; omega)
  exact ⟨h, fun _ => hr.height, hm.trans h.le, hw⟩

end Room

section Default

variable {S : Setup D} {α : Type} {C : Ctx α} {p : α → Priv D}

/-- The default stacks. -/
def standard (k : Knobs) (p : Priv D) : Stacks D.d :=
  CK.layout k p.n p.s

theorem fits (k : Knobs) (p : Priv D) : Fits (lengths k p.n) (standard k p) :=
  CK.layout_fits k p.n p.s

@[nc] theorem runs_standard (k : Knobs) {m : NC.Mode} (hp : Runs m C p)
    (pn : C.Poly (fun a => (p a).n)) :
    Runs m C (fun a => standard k (p a)) := by
  unfold standard
  nc

/-- Public + stacks give the full programming context. -/
theorem recover (tp : Tendsto p C.l (Priv.ctx S k).l)
    (e : Ext (Job.ctx D) C (fun a => (p a).job))
    (hw : Runs .nc C (fun a => standard k (p a))) :
    Ext (Priv.ctx S k) C p := by
  have hj : Runs .nc C (fun a => (p a).job) := e.inp
  have hn : Large C (fun a => (p a).n) := ⟨e.n, (Priv.tendsto S k).comp tp⟩
  refine ⟨e.n, tp, ?_⟩
  change Runs .nc C p
  change Runs .nc C (fun a => Priv.mk (p a).n (p a).job.rom (p a).s)
  apply Priv.runs_mk hn.runs (Job.runs_rom hj)
  refine (CK.runs_recover k hn.runs hn.poly (Job.runs_head hj) hw).congr ?_
  filter_upwards [hn.eventually (CK.room k), tp.eventually (Priv.good S k)] with a ha hp
  exact CK.recover_layout k _ ha _ hp.setting.fits

end Default

end OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Static
