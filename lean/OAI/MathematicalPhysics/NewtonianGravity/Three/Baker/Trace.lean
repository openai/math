module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.BakerSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact
public import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonCore
import OAI.MathematicalPhysics.NewtonianGravity.NC.Runs.RawQRuns
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.NC.Tactic.Auto.Automation

/-!
# Ideal traces for word synthesis

Our goal in this part of block CJ is purely *virtual*; the realization
by physical gates on their assigned epochs, the error transports needed
to compare with that realization, etc., are done separately. See
`BakerSpec` for the target theorem.

Here we give the internal invariant used to build the words before
final formatting (fitting schedules and subdividing large coefficients).
A trace realizes an ideal lift on a given complex set of inputs. It is
made up of

* **exact steps** by elementary shears, for which we must bound the
  coefficients and the driver coordinates where used;
* **ghost steps** allowing us to replace a lift by a nearby one. In
  the concrete word such a step is just an idle command.

All ideal steps are by good lifts. This lets us control derivatives
(and inverse derivatives, since we have determinant information) by
having trace estimates on complex tubes; for that purpose we also need
to bound values throughout each ideal path. Our internal invariant
does not track full state bounds: it is enough to bound the drivers
and get total bounds at the end from estimates on increments and
word lengths.

This file includes the basic word combinators including reversal,
correction, and undoing a subroutine around an intervening action.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Baker

open NC

variable {d : ℕ}

def opC (e : Elem d RawQ) : Lift d ℂ := e.1.lift (e.2.toRat : ℂ)

def opp (e : Elem d RawQ) : Elem d RawQ := (e.1, -e.2)

theorem opC_opp (e : Elem d RawQ) : opC (opp e) = (opC e)⁻¹ := by
  simp only [opC, opp, RawQ.toRat_neg, Rat.cast_neg, Shape.lift_neg]

def undo (w : Word d) : Word d := w.reverse.map opp

@[simp]
theorem length_undo (w : Word d) : (undo w).length = w.length := by
  rw [undo, List.length_map, List.length_reverse]

theorem undo_append (w v : Word d) : undo (w ++ v) = undo v ++ undo w := by
  rw [undo, List.reverse_append, List.map_append]; rfl

@[simp]
theorem undo_undo (w : Word d) : undo (undo w) = w := by
  have he : (opp (d := d)) ∘ opp = id := by
    funext e
    simp [Function.comp, opp]
  rw [undo, undo, ← List.map_reverse, List.reverse_reverse, List.map_map, he, List.map_id]

/-- Null command, also used as a placeholder for a ghost step. -/
def idle : Elem d RawQ := (.ct, 0)

/-- Read coordinates of a gate are bounded on the given set. -/
def Reads (B : ℝ) (D : Set (Pairs d ℂ)) (s : Shape d) : Prop :=
  ∀ z ∈ D, ∀ a ∈ s.drivers, ‖z a‖ ≤ B

structure Atom (n : ℕ) (B : ℝ) (D : Set (Pairs d ℂ))
    (e : Elem d RawQ) (M : Lift d ℂ) : Prop where
  coeff : |(e.2.toRat : ℝ)| ≤ B
  good : M.Good
  step : (M = opC e ∧ Reads B D e.1) ∨
    (e.2.toRat = 0 ∧ ∀ z ∈ D, ‖M.f z - z‖ ≤ eps n ∧ ‖M.k z‖ ≤ eps n)

/-- Realization from a given set. -/
inductive Trace (n : ℕ) (B : ℝ) (D : Set (Pairs d ℂ)) : Word d → Lift d ℂ → Prop
  | nil : Trace n B D [] 1
  | snoc {w M e L} : Trace n B D w M → Atom n B (M.f '' D) e L →
      Trace n B D (w ++ [e]) (L * M)

variable {n : ℕ} {B B' : ℝ} {D E : Set (Pairs d ℂ)}
variable {M N : Lift d ℂ} {e : Elem d RawQ} {w v : Word d}

theorem Reads.after {s : Shape d} (h : Reads B D s) (t : ℂ) :
    Reads B ((s.lift t).f '' D) s := by
  rintro _ ⟨z, hz, rfl⟩ a ha
  rw [Shape.f_lift, Shape.step_driver _ _ _ _ ha]
  exact h z hz a ha

namespace Atom

theorem op (hc : |(e.2.toRat : ℝ)| ≤ B) (hr : Reads B D e.1) :
    Atom n B D e (opC e) where
  coeff := hc
  good := by
    rw [opC, ← Complex.ofReal_ratCast]
    exact .shape _ _
  step := Or.inl ⟨rfl, hr⟩

theorem mono (h : Atom n B D e M) (he : E ⊆ D) (hb : B ≤ B') :
    Atom n B' E e M where
  coeff := h.coeff.trans hb
  good := h.good
  step := h.step.imp
    (fun hs => ⟨hs.1, fun z hz a ha => (hs.2 z (he hz) a ha).trans hb⟩)
    (fun hs => ⟨hs.1, fun z hz => hs.2 z (he hz)⟩)

theorem inv (h : Atom n B D e M) :
    Atom n B (M.f '' D) (opp e) M⁻¹ where
  coeff := by simpa only [opp, RawQ.toRat_neg, Rat.cast_neg, abs_neg] using h.coeff
  good := h.good.inv
  step := by
    rcases h.step with ⟨rfl, hr⟩ | ⟨he, hs⟩
    · exact Or.inl ⟨(opC_opp e).symm, hr.after _⟩
    · refine Or.inr ⟨by simp [opp, he], ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rw [Lift.f_inv, Lift.k_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply, norm_sub_rev, norm_neg]
      exact hs z hz

end Atom

namespace Trace

theorem good (h : Trace n B D w M) : M.Good := by
  induction h with
  | nil => exact .one
  | snoc _ ha ih => exact ha.good.mul ih

theorem mono (h : Trace n B D w M) (he : E ⊆ D) (hb : B ≤ B') :
    Trace n B' E w M := by
  induction h with
  | nil => exact .nil
  | snoc _ ha ih => exact .snoc ih (ha.mono (Set.image_mono he) hb)

theorem subset (h : Trace n B D w M) (he : E ⊆ D) :
    Trace n B E w M :=
  h.mono he le_rfl

theorem single (h : Atom n B D e M) : Trace n B D [e] M := by
  rw [← mul_one M]
  exact .snoc .nil (h.mono (by rintro _ ⟨_, hz, rfl⟩; exact hz) le_rfl)

theorem op (hc : |(e.2.toRat : ℝ)| ≤ B) (hr : Reads B D e.1) :
    Trace n B D [e] (opC e) :=
  single (.op hc hr)

theorem step {s : Shape d} {t : RawQ} (hc : |(t.toRat : ℝ)| ≤ B) (hr : Reads B D s) :
    Trace n B D [(s, t)] (s.lift (t.toRat : ℂ)) :=
  op (e := (s, t)) hc hr

theorem append (h : Trace n B D w M) (h' : Trace n B (M.f '' D) v N) :
    Trace n B D (w ++ v) (N * M) := by
  induction h' with
  | nil =>
    rw [List.append_nil, one_mul]
    exact h
  | snoc _ ha ih =>
    rw [← List.append_assoc, mul_assoc]
    rw [Set.image_image] at ha
    exact .snoc ih ha

theorem trans (h : Trace n B D w M) (h' : Trace n B E v N)
    (he : Set.MapsTo M.f D E) :
    Trace n B D (w ++ v) (N * M) :=
  h.append (h'.subset he.image_subset)

theorem inv (h : Trace n B D w M) :
    Trace n B (M.f '' D) (undo w) M⁻¹ := by
  induction h with
  | nil => rw [inv_one]; exact .nil
  | @snoc w M e L _ ha ih =>
    rw [undo_append, mul_inv_rev]
    have ht := single ha.inv
    rw [Set.image_image] at ht
    refine ht.trans ih ?_
    rintro _ ⟨z, hz, rfl⟩
    change (L⁻¹).f (L.f (M.f z)) ∈ _
    rw [Lift.f_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact ⟨z, hz, rfl⟩

/-- Correct an approximate realization by one idle (ghost) step. -/
theorem correct (h : Trace n B D w M) (hn : N.Good) (hb : 0 ≤ B)
    (he : ∀ z ∈ D, ‖N.f z - M.f z‖ ≤ eps n ∧ ‖N.k z - M.k z‖ ≤ eps n) :
    Trace n B D (w ++ [idle]) N := by
  rw [← inv_mul_cancel_right N M]
  refine .snoc h ⟨by simpa [idle], hn.mul h.good.inv, Or.inr ⟨RawQ.toRat_zero, ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [Lift.f_mul, Lift.k_mul, Equiv.Perm.mul_apply, Lift.k_inv, Lift.f_inv,
    Equiv.Perm.inv_def, Equiv.symm_apply_apply, add_comm, ← sub_eq_add_neg]
  exact he z hz

/-- Compute/act/uncompute. Note the subroutine (`w`) must work after
the desired action as well as before (but it may be a different
word `u` realizing that same lift which works there). -/
theorem around {u : Word d} (h : Trace n B D w M) (ha : Trace n B (M.f '' D) v N)
    (hr : Trace n B (N.f '' D) u M) (hc : Commute M N) :
    Trace n B D (w ++ v ++ undo u) N := by
  have ht := h.append ha
  rw [← hc.eq] at ht
  have hu := hr.inv
  rw [Set.image_image] at hu
  have hq := ht.append hu
  rw [inv_mul_cancel_left] at hq
  exact hq

end Trace

/-! ## Interface: threshold tests

The internal landmark before implementing digit reading and editing
is a word family for a test of one pair acting on another
(cf. the tests lemma of block CJ). The action is one of three
flavors of elementary gate with coefficient `lo` or `hi`, selected
by a threshold with margin assumption.

Compare the final `Compiler` interface in `BakerSpec`. Here we do
not yet cap elementary coefficients or format schedules; words
are still polynomial size on bounded-size parameters.
-/

inductive Flavor
  | ct
  | lin
  | quad
  deriving DecidableEq

instance : Fintype Flavor where
  elems := ⟨[Flavor.ct, .lin, .quad], by simp⟩
  complete a := by cases a <;> simp

instance : Encode Flavor := .finite

def Flavor.shape : Flavor → Axis d → Shape d
  | .ct, _ => .ct
  | .lin, a => .lin a
  | .quad, a => .quad a

def Flavor.limit (flavor : Flavor) (Q : ℝ) : ℝ :=
  if flavor = .quad then 1 else Q

structure Window (a : Axis d) (z : Pairs d ℂ) (Q η : ℝ) : Prop where
  first : ‖z a‖ ≤ Q
  second : ‖z a.swap‖ ≤ Q
  im_first : |(z a).im| ≤ η
  im_second : |(z a.swap).im| ≤ η

def Side (x gap : ℝ) (bit : Bool) : Prop :=
  if bit then gap ≤ x else x ≤ -gap

structure Threshold (d : ℕ) where
  /-- Output bound and required imaginary smallness. -/
  K : ℕ
  test (n : ℕ) (a b : Axis d) (f : Flavor) (θ lo hi : RawQ) : Word d

/-- Specification at one size, with input allowance and margin parameter `k`. -/
def Threshold.Spec (T : Threshold d) (k n : ℕ) : Prop :=
  ∀ {a b : Axis d} {θ lo hi : RawQ} {f : Flavor},
    a.pair ≠ b.pair →
    |(θ.toRat : ℝ)| ≤ qp k n →
    |(lo.toRat : ℝ)| ≤ f.limit (qp k n) →
    |(hi.toRat : ℝ)| ≤ f.limit (qp k n) →
    ∀ {D : Set (Pairs d ℂ)} (s : Bool),
      (∀ z ∈ D,
        Window a z (qp k n) (gap T.K n) ∧
        Window b z (qp k n) (gap T.K n) ∧
        Side ((z a).re - θ.toRat) (gap k n) s) →
      Trace n (qp T.K n) D (T.test n a b f θ lo hi)
        ((f.shape b).lift ((if s then hi else lo).toRat : ℂ))

open Filter in
structure Threshold.Correct (T : Threshold d) (k : ℕ) : Prop where
  eventual : ∀ᶠ n in atTop, T.Spec k n
  quad_length (n a b θ lo hi) :
    (T.test n a b .quad θ lo hi).length = (T.test n a b .quad θ 0 0).length
  runs {α : Type} {C : Ctx α} {n a b f θ lo hi} :
    Runs .nc C n → C.Poly n → Runs .nc C a → Runs .nc C b → Runs .nc C f →
    Runs .nc C θ → Runs .nc C lo → Runs .nc C hi →
    Runs .nc C (fun x => T.test (n x) (a x) (b x) (f x) (θ x) (lo x) (hi x))

def ThresholdTheorem : Prop :=
  ∀ d k : ℕ, ∃ T : Threshold d, T.Correct k

/-! ## Growth bounds used on both sides of the interface -/

open Filter

theorem qp_pos (k n : ℕ) : 0 < qp k n :=
  pow_pos (by decide) _

theorem qp_mono {j k : ℕ} (h : j ≤ k) (n : ℕ) : qp j n ≤ qp k n :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (Nat.succ_pos _) h)

theorem qp_ge_self (n : ℕ) : n + 2 ≤ qp 1 n := by
  rw [qp, Nat.pow_one, Nat.pow_add]
  have := Nat.lt_size_self n
  omega

theorem qp_pow_eventually (k t : ℕ) :
    ∀ᶠ n in atTop, qp k n ^ t ≤ qp (k + 1) n := by
  filter_upwards [eventually_ge_atTop (2 ^ t)] with n hn
  rw [qp, qp, ← pow_mul, pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  have : t < n.size := (pow_lt_pow_iff_right₀ (by decide : 1 < 2)).mp
    (hn.trans_lt (Nat.lt_size_self n))
  exact this.le.trans (Nat.le_add_right ..)

theorem qp_dominates {f : ℕ → ℕ} (h : NC.IsPoly atTop (fun x => x) f) :
    ∀ᶠ n in atTop, f n ≤ qp 2 n := by
  obtain ⟨t, ht⟩ := h
  filter_upwards [ht, qp_pow_eventually 1 t] with n hn hp
  exact hn.trans ((Nat.pow_le_pow_left (qp_ge_self n) _).trans hp)

theorem qp_le_pow_eventually (k : ℕ) :
    ∀ᶠ n in atTop, qp k n ≤ 2 ^ n := by
  have h : Polylog atTop (fun x => x) (fun x => (x.size + 2) ^ k) := NC.IsPoly.base k
  obtain ⟨t, ht⟩ := h.rate (1 / 2) (by norm_num)
  filter_upwards [ht, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * t))]
    with n hn hn'
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.cast_le (α := ℝ)).mp (hn.trans (by linarith only [hn']))

theorem gap_pos (k n : ℕ) : 0 < gap k n :=
  one_div_pos.mpr (pow_pos (by norm_num) _)

theorem gap_anti {j k : ℕ} (h : j ≤ k) (n : ℕ) : gap k n ≤ gap j n :=
  one_div_le_one_div_of_le (pow_pos (by norm_num) _)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n h))

theorem gap_le_one (k n : ℕ) : gap k n ≤ 1 :=
  (gap_anti (Nat.zero_le k) n).trans_eq (by simp [gap])

theorem gap_add (j k n : ℕ) : gap (j + k) n = gap j n * gap k n := by
  rw [gap, gap, gap, add_mul, pow_add, div_mul_div_comm, one_mul]

@[nc]
theorem qp_nc {α : Type*} {m : Mode} {C : Ctx α} {f : α → ℕ}
    (k : ℕ) (hf : Runs m C f) :
    Runs m C (fun a => qp k (f a)) := by
  have : C.Poly (fun a => (f a).size) := hf.small
  unfold qp
  nc

/-! ## Further pair and word tools -/

/-- Rename the other coordinate of a pair, to keep the axis type visible. -/
def mate (a : Axis d) : Axis d := a.swap

@[simp] theorem pair_mate (a : Axis d) : (mate a).pair = a.pair := a.pair_swap
@[simp] theorem mate_mate (a : Axis d) : mate (mate a) = a := Sum.swap_swap a

@[simp] theorem vec_mate (a : Axis d) : a.vec (mate a) = (a.sign : ℂ) :=
  Pi.single_eq_same ..

theorem sign_mate (a : Axis d) : (mate a).sign = -(a.sign : ℂ) := by
  cases a with
  | inl => exact (neg_neg 1).symm
  | inr => rfl

theorem sign_mul_self (a : Axis d) : (a.sign : ℂ) * a.sign = 1 := by
  cases a <;> simp [Axis.sign]

variable {a b : Axis d}

theorem other (h : a.pair ≠ b.pair) : a.pair ≠ (mate b).pair :=
  ne_of_ne_of_eq h (pair_mate b).symm

abbrev Phase (d : ℕ) := Pairs d ℂ

@[nc]
theorem runs_undo {α : Type*} {m : Mode} {C : Ctx α} {w : α → Word d} (hw : Runs m C w) :
    Runs m C (fun x => undo (w x)) := by
  unfold undo opp
  nc

@[nc]
theorem runs_mate {α : Type*} {m : Mode} {C : Ctx α} {a : α → Axis d} (ha : Runs m C a) :
    Runs m C (fun x => mate (a x)) :=
  ha.finite mate

end OAI.MathematicalPhysics.NewtonianGravity.Three.Baker
