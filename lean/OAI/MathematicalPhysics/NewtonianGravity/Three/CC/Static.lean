module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Static.Clear
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.World
import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Strip
import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac

/-!
# Static shear service

Executing a shear in offsets relative to a placement of static stacks.
We use the drained-frame digit geometry in `Clear`, a loop querying
one bit of the coefficient at a time, and elementary minting.

This is used in three different contexts: terminals, calibration,
and live packets. We also give a register edit routine and prove
the static shear and linear calibration contracts.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Static
open Filter CD NC CD.World Macro

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}
variable {k : Knobs}

public structure Service (E : CB.Engine A) (k : Knobs) : Prop where
  spec : E.Spec
  ready : Ready E k
  seats : CK.Seats E k
  budget : Budget k
  reader : Nonempty (Reader E k)
  drainer : Nonempty (Drainer E k)
  mint (R : ℕ) : Nonempty (Mint D.d R)

public theorem eventually_service (mint : Minting) (st : StaticSpec)
    (band : A.bands = alphabet) (spec : E.Spec) :
    ∀ᶠ k in hierarchy, Service E k := by
  filter_upwards [eventually_ready spec, CK.eventually_seats spec, eventually_budget,
    st D.two_le band E spec] with k h₁ h₂ h₃ h₄
  exact ⟨spec, h₁, h₂, h₃, h₄.1, h₄.2, mint _ D.two_le⟩

variable {α β : Type} {W : World α β}

/-- Make the same preparatory maneuver and undo it afterward,
in a new frame `y` accounting for an operation `g` done in between. -/
theorem sandwich {s t : β → State D.d}
    {dom raw inner : β → Set (Pairs D.d ℂ)} {g : β → Lift D.d ℂ}
    (prep : W.Can E k raw s t)
    (maps : ∀ᶠ i in W.D.l, Set.MapsTo (t i).pose.f (raw i) (inner i))
    (op : W.Can E k inner (fun i => ⟨(t i).mem, 1⟩) (fun i => ⟨(t i).mem, g i⟩))
    {x y} (hx : RunsLift (fast k) W.D x) (hy : RunsLift (fast k) W.D y)
    (mx : ∀ᶠ i in W.D.l, Set.MapsTo (x i).f (dom i) (raw i))
    (my : ∀ᶠ i in W.D.l, Set.MapsTo (y i).f (dom i) (raw i))
    (act : ∀ᶠ i in W.D.l, g i * ((t i).pose * x i) = (t i).pose * y i) :
    W.Can E k dom (fun i => (s i).frame (x i)) (fun i => (s i).frame (y i)) := by
  refine (prep.frame hx mx).trans (Can.trans ?_ (prep.rev.frame hy my))
  obtain ⟨_, _, _, _, _, e⟩ := prep
  refine (op.frame (e.dst_runs.pose.mul hx)
    ((maps.and mx).mono (fun _ h => h.1.comp h.2))).congr ?_
  filter_upwards [act]
  intro i hi
  simp only [State.frame, one_mul, hi, and_self]

@[expose] public def base {d : ℕ} (k : Knobs) (n m : ℕ) (w : Stacks d) : State d :=
  ⟨m, place k n (lengths k n) w⟩

section Issue
variable (S : Service E k) {N : ℕ}
variable {m : β → ℕ} {w : β → Stacks D.d} {s : α → Shape D.d} {t : β → ℝ}
variable (hm : Runs .nc W.D m) (hw : Runs .nc W.D w) (hs : Runs .nc W.C s)
variable (ok : ∀ᶠ i in W.D.l, (m i).size ≤ spare k (W.n i) ∧
  Fits (lengths k (W.n i)) (w i) ∧ Demand k (W.n i) N (s (W.p i)) (t i))
variable (easy : ∀ {γ : Type} {C : Ctx γ} {i}, W.View C i →
  Runs .nc C (fun a => m (i a)) → Runs .nc C (fun a => w (i a)) →
  RunsQ (slow k) C (fun a => t (i a)))
include S hm hw hs ok easy

/-- Use query and drain, mint if enabled, then reverse the preparation. -/
theorem step {j} (hj : Runs .nc W.C j)
    (hj' : ∀ᶠ i in W.D.l, j (W.p i) < count N (W.n i)) :
    W.Can E k (fun i => domain k (W.n i) (s (W.p i)) (t i))
      (fun i => (base k (W.n i) (m i) (w i)).frame
        (frame k (W.n i) N (s (W.p i)) (t i) (j (W.p i))))
      (fun i => (base k (W.n i) (m i) (w i)).frame
        (frame k (W.n i) N (s (W.p i)) (t i) (j (W.p i) + 1))) := by
  have ok' := (W.large.eventually (eventually_room S.seats S.ready)).and ok
  have ht := easy W.view hm hw
  let bit i := digit k (W.n i) N (s (W.p i)) (t i) (j (W.p i))
  let m' i := Rev.toggle (m i) (spare k (W.n i)) (bit i)
  have hm' : Runs (slow k) W.D m' := Rev.runs_toggle hm.up (runs_spare k W.large.runs)
    (runs_digit k N W.large.runs W.large.poly (hs.lift W.ext).up ht (hj.lift W.ext).up)
    (poly_spare k W.large.poly)

  have query := Can.query (bit := bit) S.budget S.reader.some
    (runs_spare k W.largeC.runs) (runs_lengths k W.largeC.runs) hm.up hw.up
    (ok'.mono fun _ h => h.1.valid h.2.1 h.2.2.1) (by
      intro γ C i v mb wi
      apply runs_digit _ _ v.large.runs v.large.poly (hs.lift v.ext).up _ (hj.lift v.ext).up
      exact easy v (mb.congr ((v.tendsto.eventually ok).mono fun _ h => blank_spare h.1)) wi)
  have drain := Can.drain S.budget S.drainer.some
    (CK.runs_depth k W.largeC.runs) (runs_select hs) hm' hw.up
    (ok'.mono fun _ h => ⟨h.1.height, h.1.toggled h.2.1 _, h.2.2.1⟩)
  have prep := query.trans drain

  have wire : Runs .nc W.C (fun a => Rev.Wire.bit (spare k (W.C.n a))) := by nc
  obtain ⟨R, hR⟩ := S.ready.multiple (N + 3)
  have op := Can.mint S.ready (S.mint R).some hs (Chip.runs_parity hj)
    (runs_level N W.largeC.runs hj) wire (S.budget.below.runs hm') (by
      refine ok'.mono ?_
      rintro i ⟨hr, hm, -, h⟩
      have le : k.width (W.n i) / 2 ≤ (fmt E k (W.n i)).width := Nat.div_le_self _ 2
      exact ⟨hr.spare_lt.trans_le le, (hr.toggled hm _).trans le,
        (Nat.sub_le _ _).trans (hR _),
        fun e _ => h.level hr ((read_spare hm (bit i)).symm.trans e)⟩)

  have runs {l} (hl : Runs .nc W.C l) :=
    (runs_frame k N W.large.runs W.large.poly (hs.lift W.ext).up ht (hl.lift W.ext).up).mono
      S.budget.below
  have r₁ := runs hj
  have r₂ := runs (hj.add (.const 1))
  refine sandwich prep (ok'.mono fun _ h z hz => (drained_le _ _ _ _ _ hz).trans h.1.tablet)
    op r₁ r₂
    (ok'.mono fun _ h => h.2.2.2.maps h.1 _) (ok'.mono fun _ h => h.2.2.2.maps h.1 _) ?_
  filter_upwards [ok, hj'] with i hi hj
  dsimp only [m']
  rewrite [show W.C.n (W.p i) = W.n i from rfl, read_spare hi.1]
  exact mint_mul k (W.n i) N (s (W.p i)) (t i) (j (W.p i)) hj (w i)

/-- A static shear with privately specified coefficient, recoverable
at operand rate from stacks and memory together with public data. -/
public theorem Service.issue :
    W.Can E k (fun i => domain k (W.n i) (s (W.p i)) (t i))
      (fun i => base k (W.n i) (m i) (w i))
      (fun i => (base k (W.n i) (m i) (w i)).frame ((s (W.p i)).lift (t i : ℂ))) := by
  have hl : Runs .nc W.C (fun a => count N (W.C.n a)) := by nc
  have ed := W.extD hl.small
  have loopStep := step (W := W.over hl.small) (t := fun i => t i.1) (N := N)
    S (hm.lift ed) (hw.lift ed) (hs.lift (W.extC hl.small)) (ed.tendsto.eventually ok)
    (fun v => easy v.parent) (W.runs_i hl.small) (W.ltD hl.small)
  refine (Can.loop hl (poly_count _ .self) (.of_forall fun _ => Nat.mul_pos (by decide) (Nat.succ_pos _))
    (fun i j => (base k (W.n i) (m i) (w i)).frame (frame k (W.n i) N (s (W.p i)) (t i) j))
    loopStep).congr ?_
  filter_upwards [W.large.eventually (eventually_room S.seats S.ready), ok] with i hr hi
  rewrite [frame_zero, show W.C.n (W.p i) = W.n i from rfl, hi.2.2.frame_end hr,
    State.frame, mul_one]
  exact ⟨rfl, rfl⟩

end Issue

/-! ## Editing memory

Using just queries: two blocks of bits within the available capacity,
write a new value in one via the other and then clear the old value.
-/

namespace Copy

/-- Start of one of two blocks, true for high. -/
def off (hi : Bool) (n : ℕ) := bif hi then n else 0

def slot (hi : Bool) (n x : ℕ) := x <<< off hi n

def get (hi : Bool) (n m : ℕ) := (m >>> off hi n) % 2 ^ n

/-- With `x` placed on the given side, write `j` bits of `y` opposite. -/
def fill (hi : Bool) (n x y j : ℕ) :=
  slot hi n x ^^^ slot (!hi) n (y % 2 ^ j)

variable (hi : Bool) {n x j : ℕ}

lemma off_le : off hi n ≤ n := by cases hi; exact Nat.zero_le _; exact le_rfl

lemma here (n x i : ℕ) :
    (slot hi n x).testBit (off hi n + i) = x.testBit i := by
  rw [slot, Nat.testBit_shiftLeft, decide_eq_true (Nat.le_add_right ..),
    Nat.add_sub_cancel_left, Bool.true_and]

lemma there (hx : x.size ≤ n) (hj : j < n) :
    (slot hi n x).testBit (off (!hi) n + j) = false := by
  rw [slot, Nat.testBit_shiftLeft]
  cases hi <;> simp only [off, Bool.not_false, Bool.not_true, Bool.cond_false, Bool.cond_true,
    Nat.sub_zero, Nat.zero_add]
  · rw [testBit_of_size_le (hx.trans (Nat.le_add_right ..)), Bool.and_false]
  · rw [decide_eq_false (Nat.not_le_of_gt hj), Bool.false_and]

lemma size_slot (hx : x.size ≤ n) :
    (slot hi n x).size ≤ n + n := by
  rw [slot, Nat.size_le, Nat.shiftLeft_eq, pow_add]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.size_le.mp hx) (Nat.two_pow_pos _))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (off_le hi)))

lemma size_slice (y : ℕ) (hj : j < n) :
    (y % 2 ^ j).size ≤ n :=
  (Nat.size_le.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))).trans hj.le

lemma size_fill (y : ℕ) (hx : x.size ≤ n) (hj : j < n) :
    (fill hi n x y j).size ≤ n + n :=
  Nat.size_le.mpr (Nat.xor_lt_two_pow (Nat.size_le.mp (size_slot _ hx))
    (Nat.size_le.mp (size_slot _ (size_slice y hj))))

lemma get_blank (y : ℕ) (hx : x.size ≤ n) (hj : j < n) :
    get hi n (blank (off (!hi) n + j) (fill hi n x y j)) = x := by
  rw [blank, fill, Nat.testBit_xor, here, there hi hx hj, Bool.false_xor,
    Nat.testBit_mod_two_pow, decide_eq_false (Nat.lt_irrefl _), Bool.false_and, Rev.toggle,
      Bool.cond_false]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [get, Nat.testBit_mod_two_pow]
  by_cases h : i < n
  · have h' := there (!hi) (size_slice y hj) h
    rw [Bool.not_not] at h'
    rw [decide_eq_true h, Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_xor,
      here, h', Bool.xor_false]
  · rw [decide_eq_false h, Bool.false_and, testBit_of_size_le (hx.trans (Nat.le_of_not_gt h))]

lemma next (n x y j : ℕ) :
    Rev.toggle (fill hi n x y j) (off (!hi) n + j) (y.testBit j) =
      fill hi n x y (j + 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Rev.testBit_toggle, fill, fill, Nat.testBit_xor, Nat.testBit_xor]
  by_cases h : i = off (!hi) n + j
  · subst i
    rw [decide_eq_true rfl, here, here, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      decide_eq_false (Nat.lt_irrefl _), decide_eq_true (Nat.lt_succ_self _), Bool.false_and,
      Bool.true_and, Bool.xor_false, Bool.and_true]
  · rw [decide_eq_false h, Bool.and_false, Bool.xor_false]
    congr 1
    rw [slot, slot, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases e : i ≥ off (!hi) n
    · have p : i - off (!hi) n < j ↔ i - off (!hi) n < j + 1 := by omega
      simp only [Nat.testBit_mod_two_pow, p]
    · rw [decide_eq_false e, Bool.false_and, Bool.false_and]

lemma fill_zero (n x y : ℕ) :
    fill hi n x y 0 = slot hi n x := by
  rw [fill, pow_zero, Nat.mod_one, slot, slot, Nat.zero_shiftLeft, Nat.xor_zero]

lemma fill_done (x : ℕ) {y : ℕ} (hy : y.size ≤ n) :
    fill hi n x y n = slot hi n x ^^^ slot (!hi) n y := by
  rw [fill, Nat.mod_eq_of_lt (Nat.size_le.mp hy)]

variable {n x y j : α → ℕ} {C : Ctx α}

lemma runs_off (hn : Runs .nc C n) : Runs .nc C (fun a => off hi (n a)) := by
  unfold off; nc

lemma runs_slot (hn : Runs .nc C n) (pn : C.Poly n) (hx : Runs .nc C x) :
    Runs .nc C (fun a => slot hi (n a) (x a)) :=
  hx.shiftLeft (runs_off hi hn) (pn.mono (.of_forall fun _ => off_le hi))

lemma runs_get (hn : Runs .nc C n) (hx : Runs .nc C x) :
    Runs .nc C (fun a => get hi (n a) (x a)) := by
  have := runs_off hi hn
  unfold get; nc

lemma runs_fill (hn : Runs .nc C n) (pn : C.Poly n)
    (hx : Runs .nc C x) (hy : Runs .nc C y) (hj : Runs .nc C j) :
    Runs .nc C (fun a => fill hi (n a) (x a) (y a) (j a)) :=
  (runs_slot _ hn pn hx).xor (runs_slot _ hn pn (by nc))

end Copy

open Copy

public structure Register (W : World α β) (k : Knobs) (x : β → ℕ) : Prop where
  runs : Runs .nc W.D x
  size : ∀ᶠ i in W.D.l, (x i).size ≤ spare k (W.n i)

@[expose] public def Read (W : World α β) {d : ℕ} (w : β → Stacks d) (x y : β → ℕ) : Prop :=
  ∀ {γ : Type} {C : Ctx γ} {i}, W.View C i →
    Runs .nc C (fun a => x (i a)) → Runs .nc C (fun a => w (i a)) →
    Runs .nc C (fun a => y (i a))

section Edit

variable (S : Service E k) {l : α → Lens D.d} {w : β → Stacks D.d}
variable (hl : Runs .nc W.C l) (hw : Runs .nc W.D w)
variable (ok : ∀ᶠ i in W.D.l, (∀ a, l (W.p i) a ≤ W.n i) ∧ Fits (l (W.p i)) (w i))
variable {x y : β → ℕ} (hx : Register W k x) (hy : Register W k y) (fwd : Read W w x y)
include S hl hw ok hx hy fwd

theorem addSlot (hi : Bool) :
    W.Can E k (fun i => box k (W.n i) (l (W.p i)))
      (fun i => ⟨slot hi (spare k (W.n i)) (x i), place k (W.n i) (l (W.p i)) (w i)⟩)
      (fun i => ⟨slot hi (spare k (W.n i)) (x i) ^^^ slot (!hi) (spare k (W.n i)) (y i),
        place k (W.n i) (l (W.p i)) (w i)⟩) := by
  have rlen : Runs .nc W.C (fun a => spare k (W.C.n a)) := by nc
  have pos : ∀ᶠ a in W.C.l, 0 < spare k (W.C.n a) := W.tendsto.eventually
    ((k.tendsto_width.eventually (eventually_ge_atTop 4)).mono fun _ h => Nat.div_pos h (by decide))
  let V := W.over rlen.small
  have ed := W.extD rlen.small
  have inv := (ed.tendsto.eventually (ok.and hx.size)).and (W.ltD rlen.small)
  have ro := runs_off (!hi) (rlen.lift (W.extC rlen.small))
  have rm := runs_fill hi (runs_spare k V.large.runs) (poly_spare k V.large.poly)
    (hx.runs.lift ed) (hy.runs.lift ed) (W.runs_iD rlen.small)

  have ask := Can.query (W := V) (bit := fun i => (y i.1).testBit i.2) S.budget S.reader.some
    (ro.add (W.runs_i rlen.small)) (hl.lift (W.extC rlen.small)) rm.up (hw.lift ed).up (by
      refine inv.mono ?_
      rintro i ⟨⟨⟨hl, hw⟩, hx⟩, hj⟩
      have h : spare k (V.n i) + spare k (V.n i) ≤ cap k (V.n i) := by unfold spare cap; omega
      exact ⟨(Nat.add_lt_add_of_le_of_lt (off_le (!hi)) hj).trans_le h, hl,
        (size_fill hi _ hx hj).trans h, hw⟩) (by
      intro γ C i v hm hw'
      have x' := runs_get hi (runs_spare k v.large.runs) hm
      exact ((fwd v.parent (x'.congr ((v.tendsto.eventually inv).mono
        fun _ h => get_blank hi _ h.1.2 h.2)) hw').testBit v.index).up)

  refine (Can.loop rlen (poly_spare k .self) pos
    (fun i j => ⟨fill hi (spare k (W.n i)) (x i) (y i) j,
      place k (W.n i) (l (W.p i)) (w i)⟩)
    (ask.dst ?_)).congr ?_
  · exact .of_forall fun _ => State.ext (Copy.next ..) rfl
  · exact hy.size.mono fun _ h => ⟨State.ext (fill_zero ..) rfl, State.ext (fill_done _ _ h) rfl⟩

variable (back : Read W w y x)
include back

/-- Change a register, moving it to the second block. -/
theorem cross :
    W.Can E k (fun i => box k (W.n i) (l (W.p i)))
      (fun i => ⟨x i, place k (W.n i) (l (W.p i)) (w i)⟩)
      (fun i => ⟨slot true (spare k (W.n i)) (y i), place k (W.n i) (l (W.p i)) (w i)⟩) := by
  have a := addSlot S hl hw ok hx hy fwd false
  have b := addSlot S hl hw ok hy hx back true
  refine (a.congr ?_).trans b.rev
  exact .of_forall fun _ => ⟨State.ext Nat.shiftLeft_zero rfl, State.ext (Nat.xor_comm ..) rfl⟩

/-- Edit memory when each value is recoverable from the other and stacks. -/
public theorem Service.edit :
    W.Can E k (fun i => box k (W.n i) (l (W.p i)))
      (fun i => ⟨x i, place k (W.n i) (l (W.p i)) (w i)⟩)
      (fun i => ⟨y i, place k (W.n i) (l (W.p i)) (w i)⟩) := by
  have refl : Read W w y y := fun _ h _ => h
  have out := cross S hl hw ok hx hy fwd back
  have ret := cross S hl hw ok hy hy refl refl
  exact out.trans ret.rev

end Edit

end OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Static

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Static
open Filter CD CD.World NC Macro Two

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}

/-! ## One shear for terminals -/

private theorem dyad (c : ℤ) (n : ℕ) : DyadAt n (c / (2 ^ n : ℝ)) :=
  ⟨c, div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)⟩

public theorem shear (mint : Minting) (st : StaticSpec) : ShearTheorem := by
  intro D A E band spec
  have h : ∀ᶠ k in hierarchy, k.lo 32950 < k.lo 32400 ∧ k.lo 32800 ≤ k.lo 32500 := by knobs
  filter_upwards [eventually_service mint st band spec, h] with k svc hk
  intro S s m hs hm ok
  let W := jobWorld S k
  have hn : Large (Priv.ctx S k) Priv.n := W.large
  have ht : RunsQ (slow k) (Priv.ctx S k) (fun p => dy p.n (m p)) := by unfold dy; nc
  have hw := runs_standard k (show Runs .nc (Priv.ctx S k) (fun p => p) from Runs.inp) hn.poly
  have can := svc.issue (W := W) (t := fun p => dy p.n (m p)) (N := 10) (.const 0) hw hs
    (ok.mono fun p hp => ⟨Nat.zero_le _, fits k p, hp.trans (allowance_le ..), dyad ..⟩)
    (fun v _ hw' => ht.lift (recover v.tendsto v.ext hw'))
  have len : Runs .nc W.C (fun j => k.stripLen (W.C.n j)) := by nc
  obtain ⟨plan, i, l, e⟩ := can.pad hk.1 len (.of_forall fun _ => Nat.sub_le ..)
  exact ⟨plan, i, .of_forall l, e.mode hk.2⟩

/-! ## Calibration -/
namespace Calibration

open CE

/-- Reserve a small increase in radius for each of the finitely
many elementary linear transformations. -/
def tier (k : Knobs) (n j : ℕ) :=
  scaleL n ^ (-0.902 * k.A + j * (2 * k.lo 30100))

def bound (k : Knobs) (n : ℕ) := scaleL n ^ k.lo 30100

/-- Separation condition for m roots. -/
def Gap (k : Knobs) (m : ℕ) : Prop :=
  k.lo 30100 ≤ 0.1 * k.A ∧ m * (2 * k.lo 30100) ≤ 0.1 * k.A

theorem eventually_gap (m : ℕ) : ∀ᶠ k in hierarchy, Gap k m := by
  unfold Gap; knobs

variable {n j m : ℕ}

theorem tier_le (h : Gap k m) (hj : j ≤ m) : tier k n j ≤ radius k n := by
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
  est [h.2, k.lo_pos 30100, show 0 ≤ k.A from by positivity,
    show (j : ℝ) ≤ m from Nat.cast_le.mpr hj]

theorem bound_le (h : Gap k m) : bound k n ≤ limit k n 2 := by
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
  est [h.1, show 0 ≤ k.A from by positivity]

theorem bound_large (k : Knobs) : ∀ᶠ n in atTop, 2 ≤ bound k n := by
  filter_upwards [eventually_ge_atTop ⌈(k.lo 30100)⁻¹⌉₊] with n hn
  rw [bound, ← Real.rpow_natCast_mul zero_le_two]
  exact Real.self_le_rpow_of_one_le one_le_two (by est [Nat.ceil_le.mp hn, k.lo_pos 30100])

theorem tier_step (r : Root D.d) (h : 2 ≤ bound k n) {t : ℝ} (ht : |t| ≤ bound k n)
    {z : Pairs D.d ℂ} (hz : ‖z‖ ≤ tier k n j) :
    ‖r.shape.step (t : ℂ) z‖ ≤ tier k n (j + 1) := by
  have e : tier k n (j + 1) = tier k n j * (bound k n * bound k n) := by
    have hp : 0 < scaleL n := pow_pos zero_lt_two _
    rw [tier, tier, bound, ← Real.rpow_add hp, ← Real.rpow_add hp, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, ← add_assoc, two_mul]
  apply (Shape.norm_step_le ..).trans
  rw [e, Root.degree_shape, pow_one, Complex.norm_real, Real.norm_eq_abs]
  est [h, ht, hz]

variable {S : Setup D} {a : Loop}

/-- Recovered coefficient. -/
theorem single (svc : Service E k) (s : Shape D.d) {N} {t : PrivIndex D → ℝ}
    (ht : RunsQ (low k) (a.priv S k) t)
    (ok : ∀ᶠ y in (a.priv S k).l, Demand k y.1.n N s (t y)) :
    (loopWorld S k a).Can E k (fun y => domain k y.1.n s (t y))
      (fun y => ⟨0, staticPlace k y.1⟩)
      (fun y => ⟨0, staticPlace k y.1 * s.lift (t y : ℂ)⟩) := by
  have hw := runs_standard k (a.runs_priv S k).fst (loopWorld S k a).large.poly
  have can := svc.issue (W := loopWorld S k a) (N := N) (t := t) (.const 0) hw (.const s)
    (ok.mono fun y hy => ⟨Nat.zero_le _, fits k y.1, hy⟩)
    (by
      intro γ C i v _ w
      change ((jobWorld S k).over (l := fun j => a.count j.n) (a.small.pull (Job.tendsto D))).View C i at v
      have e := v.of_over (recover v.parent.tendsto v.parent.ext w)
      exact ht.lift e)
  exact can

/-- j factors of the calibration. -/
structure Stage (E : CB.Engine A) (k : Knobs) (S : Setup D) (a : Loop) (j : ℕ)
    (G : PrivIndex D → Lift D.d ℂ) : Prop where
  runs : RunsLift (fast k) (a.priv S k) G
  sends : ∀ᶠ y in (a.priv S k).l, ∀ z ∈ stripBall k y, ‖(G y).f z‖ ≤ tier k y.1.n j
  can : (loopWorld S k a).Can E k (stripBall k)
    (fun y => ⟨0, staticPlace k y.1⟩)
    (fun y => ⟨0, staticPlace k y.1 * G y⟩)

variable (svc : Service E k) (h : Gap k m)
include svc h

theorem zero : Stage E k S a 0 (fun _ => 1) := by
  have sends (y : PrivIndex D) z (hz : z ∈ stripBall k y) : ‖z‖ ≤ tier k y.1.n 0 := by
    rw [tier, Nat.cast_zero, zero_mul, add_zero]
    exact mem_closedBall_zero_iff.mp hz
  refine ⟨.one, .of_forall sends, ?_⟩
  have can := single (S := S) (a := a) svc .ct (N := 0) (t := fun _ => 0) (by nc)
    (.of_forall fun _ => ⟨by rw [abs_zero]; unfold limit scaleL; positivity, DyadAt.zero⟩)
  simp only [Complex.ofReal_zero, Shape.lift_zero] at can
  refine can.mono (.of_forall fun y z hz => ?_)
  have hz' := (sends _ _ hz).trans (tier_le h (Nat.zero_le _))
  exact ⟨hz', by rwa [Complex.ofReal_zero, Shape.step_zero]⟩

theorem next {G} (prev : Stage E k S a j G) (hj : j + 1 ≤ m)
    (r : Root D.d) {c} (hc : Runs (low k) (a.priv S k) c)
    (ok : ∀ᶠ y in (a.priv S k).l, |coeff k y.1.n (c y)| ≤ bound k y.1.n) :
    Stage E k S a (j + 1) (fun y => r.shape.lift (coeff k y.1.n (c y) : ℂ) * G y) := by
  let t y := coeff k y.1.n (c y)
  have hn : Large (a.priv S k) (fun y => y.1.n) := (loopWorld S k a).large
  have ht : RunsQ (low k) (a.priv S k) t := by unfold t coeff CE.bits; nc
  have sends : ∀ᶠ y in (a.priv S k).l, ∀ z ∈ stripBall k y,
      ‖r.shape.step (t y : ℂ) ((G y).f z)‖ ≤ tier k y.1.n (j + 1) := by
    filter_upwards [hn.eventually (bound_large k), ok, prev.sends] with y h' ho hs z hz
    exact tier_step _ h' ho (hs z hz)
  refine ⟨RunsLift.mul (RunsLift.mono (.shape (.const _) ?_) svc.budget.below) prev.runs,
    sends, ?_⟩
  · exact ht.runsR.ofReal
  obtain ⟨N, hN⟩ := exists_nat_ge (k.hi 29500)
  have can := single svc r.shape (N := N) ht (ok.mono fun y hy => ⟨hy.trans (by
    rw [Root.degree_shape]; exact bound_le h), (dyad ..).mono (Nat.ceil_le.mpr (by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _)))⟩)
  have op := can.frame (dom' := stripBall k) prev.runs ((prev.sends.and sends).mono fun y h' z hz =>
    ⟨(h'.1 z hz).trans (tier_le h ((Nat.le_succ j).trans hj)), (h'.2 z hz).trans (tier_le h hj)⟩)
  simp only [State.frame, mul_assoc] at op
  exact prev.can.trans op

theorem whole (roots : Fin j → Root D.d) (hj : j ≤ m)
    (c : PrivIndex D → Fin j → ℤ)
    (hc : ∀ i, Runs (low k) (a.priv S k) (fun y => c y i))
    (ok : ∀ᶠ y in (a.priv S k).l, ∀ i, |coeff k y.1.n (c y i)| ≤ bound k y.1.n) :
    Stage E k S a j (fun y => action roots k y.1.n (c y)) := by
  induction j with
  | zero =>
    simp only [action, word, List.ofFn_zero, List.reverse_nil, List.prod_nil, map_one]
    exact zero svc h
  | succ j ih =>
    have p := ih (fun i => roots i.castSucc) ((Nat.le_succ j).trans hj)
      (fun y i => c y i.castSucc) (fun _ => hc _) (ok.mono fun _ ho _ => ho _)
    have q := next svc h p hj (roots (Fin.last j)) (hc (Fin.last j)) (ok.mono fun _ ho => ho _)
    simp only [action, word, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.prod_cons, map_mul,
      Root.linear_sp]
    exact q

end Calibration

public theorem linear (mint : Minting) (st : StaticSpec) : CE.LinearTheorem := by
  intro D A E band spec m roots
  filter_upwards [eventually_service mint st band spec, eventually_stripBudget spec,
    Calibration.eventually_gap m] with k svc budget gap
  intro S a lane side off c ho hc ok
  have can := (Calibration.whole svc gap roots le_rfl c hc ok).can
  cases side
  · exact can.rev.strip budget ho (.of_forall fun _ => ⟨(mul_assoc ..).symm, rfl⟩)
  · exact can.strip budget ho (.of_forall fun _ => ⟨rfl, (mul_assoc ..).symm⟩)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Static
