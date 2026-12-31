module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live.Packing
import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact

/-!
# Layouts

Rail arrangements on the working axes. The layout specifies the
translation carrying live data. A port allows the static reader
to see one top chunk in addition to the static words; we use such
reads and exact lifts of translations to change the layout.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live
open CD NC Mask Lift

/-- A layout specifies a rail on each axis. -/
abbrev Layout (d : ℕ) (k : Knobs) := Axis d → Rail k

variable {d : ℕ}

/-- The packet offset. -/
def shift (k : Knobs) (n : ℕ) (L : Layout d k) (x : State) : Pairs d ℂ :=
  fun a => amount k n (L a) x

/-- The continued packet offset. -/
def motion (k : Knobs) (n : ℕ) (L : Layout d k) (x : State) (t : Finset (Seg k))
    (r : Seg k → ℂ) : Pairs d ℂ :=
  fun a => swing k n (L a) x t r

/-- Placement of the packet in static offsets. -/
def position (k : Knobs) (n : ℕ) (L : Layout d k) (x : State) : Lift d ℂ :=
  translate (shift k n L x)

variable {k : Knobs} {n : ℕ}

section

variable (n : ℕ) (L : Layout d k) (x : State) (t : Finset (Seg k))

theorem diff_motion : Differentiable ℂ (motion k n L x t) :=
  differentiable_pi.mpr fun a => diff_swing (L a) x t n

theorem motion_zero : motion k n L x t 0 = shift k n L x :=
  funext fun a => swing_zero (L a) x t n

theorem motion_mask {s} (h : Disjoint t s) :
    motion k n L x t (mask k n s) = shift k n L (deletion k n s x) :=
  funext fun a => swing_mask (L a) x t n h

variable {n}

theorem Storage.motion_le (h : Storage k n) {r} (hr : ‖r‖ ≤ 2) :
    ‖motion k n L x t r‖ ≤ k.live n :=
  (pi_norm_le_iff_of_nonneg (grain_pos ..).le).mpr (fun _ => h.swing_le _ x t hr)

theorem Storage.load (h : Storage k n) {r} (hr : ‖r‖ ≤ 2) {z} (hz : ‖z‖ ≤ tip k n) :
    ‖(translate (motion k n L x t r)).f z‖ ≤ Live.load k n :=
  (norm_add_le ..).trans (add_le_add hz (h.motion_le _ _ _ hr))

end

@[nc] theorem runs_position (k : Knobs) (L : Layout d k)
    {α : Type} {m : NC.Mode} {C : Ctx α} {n} {x}
    (hn : Runs m C n) (pn : C.Poly n) (hx : Runs m C x) :
    RunsLift m C (fun i => position k (n i) L (x i)) :=
  RunsLift.translate (RunsR.pi fun a => (runs_amount k (L a) hn pn hx).runsR.ofReal)

theorem good_position (n) (L : Layout d k) (x) :
    (position k n L x).Good :=
  .translate (fun a => amount k n (L a) x)

/-! ## Read ports -/

inductive Port (d : ℕ) (k : Knobs)
  | sealed
  | inspect (a : Axis d) (i j : Idx k)

namespace Port

def fits (L : Layout d k) : Port d k → Prop
  | sealed => True
  | inspect a i j => Top (L a) i j

def scope : Port d k → Finset (Seg k)
  | sealed => ∅
  | inspect _ i _ => protects k i

def read (n : ℕ) (x : State) : Port d k → ℕ
  | sealed => 0
  | inspect _ i _ => chunk k n x i

theorem read_stable (n : ℕ) (x : State) (port : Port d k) {s}
    (h : Disjoint port.scope s) :
    port.read n (deletion k n s x) = port.read n x := by
  cases port
  · rfl
  · exact chunk_stable n x h

def lengths (n : ℕ) : Port d k → Lens d
  | sealed => Static.lengths k n
  | inspect a _ j => fun b => if b = a then depth k n j else CK.depth k n

variable {D : Dim}

def write (p : Priv D) (c : ℕ) : Port D.d k → Stacks D.d
  | sealed => Static.standard k p
  | inspect a _ j => fun b => if b = a then
      CD.join (height k p.n j) (Static.standard k p a) c else Static.standard k p b

variable (port : Port D.d k) (p : Priv D) (x : State)

def data := port.write p (port.read p.n x)

/-- Placement including the exposed chunk, understating finer rail data. -/
def placement : Lift D.d ℂ :=
  CD.place k p.n (port.lengths p.n) (port.data p x)

theorem placement_stable {s} (h : Disjoint port.scope s) :
    port.placement p (deletion k p.n s x) = port.placement p x := by
  unfold placement data
  rw [read_stable _ _ _ h]

variable (st : Storage k p.n)
include st

private theorem size (j) (a) :
    (Static.standard k p a).size ≤ CD.b * height k p.n j :=
  (Static.fits k p a).trans (Nat.mul_le_mul_left _ (st.below j))

theorem valid :
    (∀ a, port.lengths p.n a ≤ p.n) ∧ Fits (port.lengths p.n) (port.data p x) := by
  have low : CK.depth k p.n ≤ p.n :=
    (st.below 0).trans ((Nat.le_add_right ..).trans (st.depth_le 0))
  cases port with
  | sealed => exact ⟨fun _ => low, Static.fits k p⟩
  | inspect a i j =>
    constructor
    · intro b
      simp only [lengths]
      split
      · exact st.depth_le j
      · exact low
    · intro b
      simp only [data, read, write, lengths]
      split
      · exact join_size (size p st j a) ((size_chunk ..).trans (Nat.le_mul_of_pos_left _ CD.b_pos))
      · exact Static.fits k p b

private def displacement (n : ℕ) (x : State) (b : Axis d) : Port d k → ℝ
  | sealed => 0
  | inspect a i j => if b = a then move k n j (chunk k n x i) else 0

private theorem anchors_eq (b) :
    anchors k p.n (port.lengths p.n) (port.data p x) b =
      anchors k p.n (Static.lengths k p.n) (Static.standard k p) b +
        port.displacement p.n x b := by
  cases port with
  | sealed => exact (add_zero _).symm
  | inspect a i j =>
    simp only [anchors, lengths, data, read, write, Static.lengths, displacement]
    split
    · subst b
      rw [depth, center_join _ _ _ _ (size p st j a),
        center_of_size (Static.fits k p a) (st.below j), mul_add,
        move, unit, div_mul_eq_mul_div, ← mul_div_assoc]
      rfl
    · rw [add_zero]

private theorem cross (w : Pairs D.d ℂ) (b : Axis D.d) :
    ((port.placement p x)⁻¹ * CE.staticPlace k p).f w b =
      w b - port.displacement p.n x b := by
  change (port.placement p x).f.symm ((CD.place k p.n
    (Static.lengths k p.n) (Static.standard k p)).f w) b = _
  have inv := congrFun ((port.placement p x).f.apply_symm_apply
    ((CD.place k p.n (Static.lengths k p.n) (Static.standard k p)).f w)) b
  rw [placement, place_f, place_f, anchors_eq _ _ _ st, Complex.ofReal_add,
    add_comm (Complex.ofReal (anchors _ _ _ _ _)), ← add_assoc, add_left_inj] at inv
  exact eq_sub_of_add_eq inv

/-- Enter the read placement with offsets including all continued packet
data. The exposed chunk has not changed; finer data are hidden. -/
theorem enter (room₀ : load k p.n ≤ room k p.n (CK.depth k p.n))
    {L : Layout D.d k} (ok : port.fits L)
    {t} (sub : port.scope ⊆ t)
    {r} (hr : ‖r‖ ≤ 2) {z} (hz : ‖z‖ ≤ tip k p.n) :
    ((port.placement p x)⁻¹ * CE.staticPlace k p).f
      ((translate (motion k p.n L x t r)).f z)
      ∈ box k p.n (port.lengths p.n) := by
  intro b
  have le := (norm_le_pi_norm _ b).trans ((st.load L x t hr hz).trans room₀)
  rw [cross _ _ _ st]
  cases port with
  | sealed =>
    rw [displacement, Complex.ofReal_zero, sub_zero]; exact le
  | inspect a i j =>
    simp only [lengths, displacement]
    split
    · subst b
      rw [f_translate, Pi.add_apply, add_sub_assoc]
      exact (norm_add_le ..).trans ((add_le_add
        (((norm_le_pi_norm _ a).trans hz).trans (st.half j))
        (st.residual x hr ok sub)).trans_eq (add_halves _))
    · rw [Complex.ofReal_zero, sub_zero]
      exact le

omit st

variable {α : Type} {m : NC.Mode} {C : Ctx α} {p : α → Priv D} {x : α → State}
variable {n : α → ℕ}

@[nc] theorem runs_lengths (port : Port d k) (hn : Runs m C n) :
    Runs m C (fun i => port.lengths (n i)) := by
  cases port <;> simp only [lengths] <;> nc

@[nc] theorem poly_lengths {l u} (port : Port d k) (pn : NC.IsPoly l u n) (a : Axis d) :
    NC.IsPoly l u (fun i => port.lengths (n i) a) := by
  cases port
  · exact CK.poly_depth k pn
  · rename_i b _ _
    by_cases h : a = b
    · simp only [lengths, ite_eq_left h]
      nc
    · simp only [lengths, ite_eq_right h]
      nc

@[nc] theorem runs_read (port : Port d k) (hn : Runs m C n) (hx : Runs m C x) :
    Runs m C (fun i => port.read (n i) (x i)) := by
  cases port <;> simp only [read] <;> nc

@[nc] theorem runs_write (hp : Runs m C p) (pn : C.Poly (fun i => (p i).n))
    {c} (hc : Runs m C c) :
    Runs m C (fun i => port.write (p i) (c i)) := by
  cases port <;> simp only [write] <;> nc

@[nc] theorem runs_data (hp : Runs m C p) (pn : C.Poly (fun i => (p i).n))
    (hx : Runs m C x) :
    Runs m C (fun i => port.data (p i) (x i)) := by
  unfold data; nc

@[nc] theorem runs_placement (hp : Runs m C p) (pn : C.Poly (fun i => (p i).n))
    (hx : Runs m C x) :
    RunsLift m C (fun i => port.placement (p i) (x i)) := by
  unfold placement; nc

open Filter

/-- With static readout we know the default stacks and exposed chunk. -/
theorem recover (hn : Runs m C (fun i => (p i).n))
    (st : ∀ᶠ i in C.l, Storage k (p i).n)
    (hw : Runs m C (fun i => port.data (p i) (x i))) :
    Runs m C (fun i => Static.standard k (p i)) ∧
      Runs m C (fun i => port.read (p i).n (x i)) := by
  cases port with
  | sealed => exact ⟨hw, Runs.const _⟩
  | inspect a i j =>
    have hh := runs_height k j hn
    constructor
    · apply Runs.pi
      intro b
      by_cases h : b = a
      · subst b
        refine (runs_cut hh (hw.eval a)).congr (st.mono fun z hz => ?_)
        simp only [data, write, ↓reduceIte]
        exact cut_join (size (p z) hz j a) _
      · simpa only [data, write, ite_eq_right h] using hw.eval b
    · refine (runs_drop hh (hw.eval a)).congr (st.mono fun z hz => ?_)
      simp only [data, write, ↓reduceIte]
      exact drop_join (size (p z) hz j a) _

end Port

/-! ## Changing a layout -/

/-- Change on one axis. The conjugate rail is tacitly empty.
`r` is how far to nudge. -/
structure Change (k : Knobs) (n : ℕ) (a : Axis d) (src dst : Layout d k) (x y : State) (r : ℝ) :
    Prop where
  fixed {b} : b ≠ a → amount k n (dst b) y = amount k n (src b) x
  free : amount k n (src a.swap) x = 0
  diff : amount k n (dst a) y - amount k n (src a) x = r

/-- Turn a displacement into a coefficient for the linear Hamiltonian
on the conjugate axis. -/
def time : Axis d → ℝ → ℝ
  | .inl _, r => r
  | .inr _, r => -r

@[nc] theorem runs_time {α : Type} {m : NC.Mode} {C : Ctx α} (a : Axis d)
    {r} (hr : RunsQ m C r) :
    RunsQ m C (fun i => time a (r i)) := by
  cases a
  · exact hr
  · exact hr.neg

variable {a : Axis d} {src dst : Layout d k} {x y : State} {r : ℝ}

theorem Change.rev (h : Change k n a src dst x y r) : Change k n a dst src y x (-r) :=
  ⟨fun e => (h.fixed e).symm, (h.fixed a.swap_ne_self).trans h.free, by rw [← h.diff, neg_sub]⟩

theorem Change.request [NeZero d] (h : Change k n a src dst x y r)
    (st : Storage k n) (hb : Bounds d k n) :
    Request k n (.lin a.swap) (time a r) := by
  rw [← h.diff]
  apply hb.nudge
  · have e : ∀ t, |time a t| = |t| := by
      cases a
      · exact fun _ => rfl
      · exact fun _ => abs_neg _
    rw [e, two_mul]
    exact (abs_sub ..).trans (add_le_add (st.amount_le ..) (st.amount_le ..))
  · have := (st.dyad (dst a) y).sub (st.dyad (src a) x)
    cases a
    · exact this
    · exact this.neg

private theorem move_right (a : Axis d) (r) :
    (time a r : ℂ) * Axis.sign a.swap = r := by
  cases a <;> simp [time, Axis.sign]

theorem Change.act (h : Change k n a src dst x y r) :
    (Shape.lin a.swap).lift (time a r : ℂ) * position k n src x =
      position k n dst y := by
  rw [position, position, Shape.lift_lin, ← translate_add]
  · congr 1
    funext b
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Axis.vec_apply, Sum.swap_swap, shift, shift]
    by_cases e : b = a
    · subst b
      rw [ite_eq_left rfl, move_right, ← h.diff, Complex.ofReal_sub, sub_add_cancel]
    · rw [ite_eq_right e, mul_zero, zero_add, h.fixed e]
  · rw [map_smul, LinearMap.smul_apply, Pairs.bracket_vec_left, shift, h.free,
      Complex.ofReal_zero, smul_zero]

/-! ## Sweeping between two rails -/

/-- Two layouts related by adding a top chunk. -/
structure Push (a : Axis d) (i j : Idx k) (src dst : Layout d k) : Prop where
  top : Top (dst a) i j
  missing : src a j = none
  lower : ∀ l, l ≠ j → dst a l = src a l
  same : ∀ b, b ≠ a → dst b = src b
  free : src a.swap = empty k

theorem Push.change {i j} (h : Push a i j src dst) (n : ℕ) (x : State) :
    Change k n a src dst x x (move k n j (chunk k n x i)) where
  fixed e := by rw [h.same _ e]
  free := by rw [h.free, amount_empty]
  diff := amount_insert n x h.top.here h.missing h.lower

variable [NeZero d]

/-- Home axis, q₁. -/
def home (d : ℕ) [NeZero d] : Axis d := .inl 0

def dock (d : ℕ) [NeZero d] (k : Knobs) : Layout d k :=
  fun a => if a = home d then full k else empty k

theorem change_dock (d : ℕ) [NeZero d] (k : Knobs) (n) (x y) :
    Change k n (home d) (dock d k) (dock d k) x y
      (amount k n (full k) y - amount k n (full k) x) where
  fixed e := by rw [dock, ite_eq_right e, amount_empty, amount_empty]
  free := by rw [dock, ite_eq_right (home d).swap_ne_self, amount_empty]
  diff := by rw [dock, ite_eq_left rfl]

theorem position_dock (d : ℕ) [NeZero d] (k : Knobs) (n : ℕ) (x : State) :
    position k n (dock d k) x = Packet.trans ((packet k).disp k n x) := by
  rw [Packet.trans, Shape.lift_lin, position, disp]
  congr 1
  funext a
  rw [shift, dock, Pi.smul_apply, smul_eq_mul, Axis.vec_apply]
  change _ = _ * (if a = home d then 1 else 0)
  split
  · rw [mul_one]
  · rw [amount_empty, mul_zero, Complex.ofReal_zero]

structure Shuttle (d : ℕ) [NeZero d] where
  axis : Axis d
  diff : axis.pair ≠ (home d).pair

namespace Shuttle

variable (s : Shuttle d)

theorem ne : s.axis ≠ home d := fun e => s.diff (congrArg _ e)

def first (k : Knobs) (j : ℕ) : Rail k :=
  fun i => if j ≤ i.val then some i else none
def second (k : Knobs) (j : ℕ) : Rail k :=
  fun i => if i.rev.val < j then some i.rev else none

def splitAt (k : Knobs) (i j : ℕ) : Layout d k :=
  fun a => if a = home d then first k i
    else if a = s.axis then second k j else empty k

/-- Layout after transferring the first j chunks. -/
def sweep (k : Knobs) (j : ℕ) := s.splitAt k j j

def between (k : Knobs) (j : ℕ) := s.splitAt k (j + 1) j

def endAt (k : Knobs) := s.sweep k (count k)

theorem zero (k : Knobs) : s.sweep k 0 = dock d k := by
  funext a
  rw [dock, sweep, splitAt]
  split
  · funext i; rw [full, first, ite_eq_left (Nat.zero_le _)]
  · split
    · funext i; rw [empty, second, ite_eq_right (Nat.not_lt_zero _)]
    · rfl

theorem away (k : Knobs) {b} (hb : b ≠ s.axis) :
    s.endAt k b = empty k := by
  rw [endAt, sweep, splitAt, ite_eq_right hb]
  split
  · funext i; rw [first, empty, ite_eq_right (Nat.not_le_of_gt i.isLt)]
  · rfl

theorem push_home (i : Idx k) :
    Push (home d) i i (s.between k i.val) (s.sweep k i.val) := by
  have e : (home d).swap ≠ s.axis := by
    intro eq; exact s.diff ((congrArg Axis.pair eq.symm).trans (Axis.pair_swap _))
  unfold sweep between
  constructor
  · rw [splitAt, ite_eq_left rfl]
    exact ⟨fun l hl => by rw [first, ite_eq_right (Nat.not_le_of_gt hl)],
      by rw [first, ite_eq_left le_rfl]⟩
  · rw [splitAt, ite_eq_left rfl, first, ite_eq_right (by omega)]
  · rw [splitAt, splitAt, ite_eq_left rfl, ite_eq_left rfl]
    intro l hl
    rw [first, first]
    have : l.val ≠ i.val := fun e => hl (Fin.ext e)
    simp only [show i.val ≤ l.val ↔ i.val + 1 ≤ l.val from by omega]
  · intro b h
    rw [splitAt, splitAt, ite_eq_right h, ite_eq_right h]
  · rw [splitAt, ite_eq_right (home d).swap_ne_self, ite_eq_right e]

theorem push_other (i : Idx k) :
    Push s.axis i i.rev (s.between k i.val) (s.sweep k (i.val + 1)) := by
  have e : s.axis.swap ≠ home d := by
    intro eq; exact s.diff ((Axis.pair_swap _).symm.trans (congrArg Axis.pair eq))
  unfold sweep between
  constructor
  · rw [splitAt, ite_eq_right s.ne, ite_eq_left rfl]
    constructor
    · intro l hl
      rw [second, ite_eq_right (Nat.not_lt_of_ge (Fin.lt_rev_iff.mp hl))]
    · rw [second, Fin.rev_rev, ite_eq_left (Nat.lt_succ_self _)]
  · rw [splitAt, ite_eq_right s.ne, ite_eq_left rfl, second, Fin.rev_rev, ite_eq_right (Nat.lt_irrefl _)]
  · rw [splitAt, splitAt, ite_eq_right s.ne, ite_eq_right s.ne, ite_eq_left rfl, ite_eq_left rfl]
    intro l hl
    have : l.rev.val ≠ i.val := fun e => hl (Fin.rev_injective ((Fin.ext e).trans i.rev_rev.symm))
    rw [second, second]
    simp only [show l.rev.val < i.val + 1 ↔ l.rev.val < i.val from by omega]
  · intro b h
    rw [splitAt, splitAt, ite_eq_right h, ite_eq_right h]
  · rw [splitAt, ite_eq_right e, ite_eq_right (Axis.swap_ne_self _)]

end Shuttle

/-- We can sweep to an axis that doesn't interfere with the shear:
one of the two axes on the second pair is always free. -/
theorem clearing (hd : 2 ≤ d) (s : Shape d) :
    ∃ sh : Shuttle d, ∀ k n x t,
      Commute (s.lift t) (position k n (sh.endAt k) x) := by
  let i : Fin d := ⟨1, hd⟩
  have diff : i ≠ (home d).pair := fun e => Nat.one_ne_zero (congrArg Fin.val e)
  obtain ⟨sh, hsh⟩ : ∃ sh : Shuttle d, sh.axis ∉ s.drivers := by
    by_cases h : .inr i ∈ s.drivers
    · exact ⟨⟨.inl i, diff⟩, Static.single s i h⟩
    · exact ⟨⟨.inr i, diff⟩, h⟩
  refine ⟨sh, fun k n x t => s.lift_commute_translate _ (fun b hb => ?_)⟩
  rw [shift, sh.away _ (fun e => hsh (e ▸ hb)), amount_empty, Complex.ofReal_zero]

end OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live
