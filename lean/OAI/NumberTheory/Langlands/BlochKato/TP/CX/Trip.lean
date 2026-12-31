module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Roll
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathMatrix
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor

/-!
# Paths from a roll

On a slot supported on a cut, we can move. The paths here are defined on all
slots (totalizing by zero) to simplify referring to composites.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX
open Studio Twist Fabric.Op _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R]
variable {J D ι : Type}

variable (I K) in
structure Trip (x y : ℕ) where
  line : HS I K
  fee : HD I K

namespace Trip

variable {x y z : ℕ} {F : Fabric R (HD I K)}
variable {s t : Set (HD I K)} {can : Admit I K}

abbrev Ok (a : Trip I K x y) (can : Admit I K) := can x y a.line a.fee

abbrev flag (a : Trip I K x y) : HD I K := seam x y a.line

abbrev rev (a : Trip I K x y) : Trip I K y x := ⟨turn a.line, a.fee⟩

@[simp] theorem rev_fee (a : Trip I K x y) : a.rev.fee = a.fee := rfl

@[simp] theorem rev_flag (a : Trip I K x y) : a.rev.flag = a.flag := by
  unfold flag rev
  simp

@[simp] theorem rev_rev (a : Trip I K x y) : a.rev.rev = a := by simp [rev]

abbrev plus (a : Trip I K x y) (d : HD I K) : Trip I K x y :=
  ⟨a.line, a.fee+d⟩

abbrev double (a : Trip I K x y) : Trip I K x y :=
  ⟨a.line+a.line, a.fee⟩

@[simp] theorem double_fee (a : Trip I K x y) : a.double.fee = a.fee := rfl

theorem double_flag (a : Trip I K x y) :
    a.double.flag = a.flag + a.flag := by
  simp [flag]

abbrev Board (a : Trip I K x y) (F : Fabric R (HD I K)) (s : Set (HD I K)) :=
  F.Covers {a.flag} s

variable {a : Trip I K x y}

theorem board_rev : a.rev.Board F s ↔ a.Board F s := by simp [Board]

theorem board_of_mem (h : a.flag ∈ s) : a.Board F s :=
  F.covers_subset (Set.singleton_subset_iff.mpr h)

variable (a)

open scoped Classical in
@[no_expose] def arr (r : Roll F J) (s : Set (HD I K)) :
    Matrix J J (F.Op F s a.fee) :=
  if h : a.Board F s then r.moveAt x y a.line a.fee h else 0

theorem arr_eq (r : Roll F J) (h : a.Board F s) :
    a.arr r s = r.moveAt x y a.line a.fee h :=
  dite_eq_left h

theorem mrestrict_arr (r : Roll F J) (h : a.Board F s) (k : F.Covers s t) :
    mrestrict (a.arr r s) k = a.arr r t := by
  rw [a.arr_eq r h, a.arr_eq r (h.trans k), Roll.mrestrict_moveAt]

def bar (r : Roll F MonoT) (s : Set (HD I K)) : F.Op F s a.fee :=
  a.arr r s ((), ()) ((), ())

theorem bar_eq (r : Roll F MonoT) (h : a.Board F s) :
    a.bar r s = r.atom x y a.line a.fee h := by rw [bar, a.arr_eq r h]; rfl

theorem restrict_bar (r : Roll F MonoT) (h : a.Board F s) (k : F.Covers s t) :
    restrict (a.bar r s) k = a.bar r t := by
  rw [a.bar_eq r h, a.bar_eq r (h.trans k), Roll.restrict_atom]

def raw (r : Roll F (D × ι)) (s : Set (HD I K)) :
    Matrix ((D × ι) × D) ι (F.Op F s a.fee) :=
  Rotor.gCount (a.arr r s)

theorem mrestrict_raw (r : Roll F (D × ι)) (h : a.Board F s) (k : F.Covers s t) :
    mrestrict (a.raw r s) k = a.raw r t := by
  rw [raw, raw, ← a.mrestrict_arr r h k]
  rfl

def ride [Fintype J] (r : Roll F J) (s : Set (HD I K)) (i : ℤ) :=
  mat (a.arr r s) i

def give [Fintype ι] (r : Roll F (D × ι)) (s : Set (HD I K)) (i : ℤ) :=
  mat (a.raw r s) i

def atom (r : Roll F MonoT) (s : Set (HD I K)) (i : ℤ) :=
  op (a.bar r s) i

@[simp] theorem ride_fee [Fintype J] (r : Roll F J) (s) (i) :
    (a.ride r s i).fee = a.fee := rfl
@[simp] theorem give_fee [Fintype ι] (r : Roll F (D × ι)) (s) (i) :
    (a.give r s i).fee = a.fee := rfl
@[simp] theorem atom_fee (r : Roll F MonoT) (s) (i) :
    (a.atom r s i).fee = a.fee := rfl

theorem cut_ride [Fintype J] (r : Roll F J) (h : a.Board F s) (k : s ⊆ t) (i) :
    (Path.cut F k i).pow J ≫ₛ a.ride r t i = a.ride r s i ≫ₛ (Path.cut F k i).pow J := by
  rw [ride, ← a.mrestrict_arr r h (F.covers_subset k)]
  exact cut_mat ..

theorem cut_give [Fintype ι] (r : Roll F (D × ι)) (h : a.Board F s) (k : s ⊆ t) (i) :
    (Path.cut F k i).pow ι ≫ₛ a.give r t i = a.give r s i ≫ₛ (Path.cut F k i).pow _ := by
  rw [give, ← a.mrestrict_raw r h (F.covers_subset k)]
  exact cut_mat ..

theorem cut_atom (r : Roll F MonoT) (h : a.Board F s) (k : s ⊆ t) (i) :
    Path.cut F k i ≫ₛ a.atom r t i = a.atom r s i ≫ₛ Path.cut F k i := by
  rw [atom, ← a.restrict_bar r h (F.covers_subset k)]
  exact cut_op ..

theorem arr_right (r : Roll F J) (L : Type) [DecidableEq L] (h : a.Board F s) :
    a.arr (r.right L) s = mr L (a.arr r s) := by
  rw [a.arr_eq _ h, a.arr_eq _ h, Roll.moveAt_right]

variable {a}
variable {r : Roll F J} {w : Roll F MonoT}

section Glides
variable [Fintype J] [DecidableEq J] {d : HD I K}

theorem plus_fee_le (a : Trip I K x y) (le : 0 ≤ d) : a.fee ≤ (a.plus d).fee :=
  le_add_of_nonneg_right le

theorem arr_plus (g : r.Glides can)
    (c : a.Ok can) (c' : (a.plus d).Ok can) (h : a.Board F s) (le : 0 ≤ d) :
    (a.plus d).arr r s = mpay (a.arr r s) (a.plus_fee_le le) := by
  rw [(a.plus d).arr_eq r h, a.arr_eq r h,
    g.levelAt c c' h (a.plus_fee_le le) le_rfl, mpay_refl]

theorem ride_plus (g : r.Glides can)
    (c : a.Ok can) (c' : (a.plus d).Ok can) (h : a.Board F s) (le : 0 ≤ d) (i) :
    a.ride r s i ≤ (a.plus d).ride r s i := by
  rw [ride, ride, arr_plus g c c' h le, mat_mpay]
  exact le_pay ..

theorem bar_plus (g : w.Glides can)
    (c : a.Ok can) (c' : (a.plus d).Ok can) (h : a.Board F s) (le : 0 ≤ d) :
    (a.plus d).bar w s = (a.bar w s).pay (a.plus_fee_le le) := by
  rw [bar, arr_plus g c c' h le]
  rfl

theorem ride_back (g : r.Glides can)
    {b : Trip I K y x}
    (ca : a.Ok can) (cb : b.Ok can) (flip : b.line = turn a.line)
    (h : a.Board F s) (le : 0 ≤ a.fee+b.fee) (i) :
    Path.unit _ ≤ a.ride r s i ≫ₛ b.ride r s i := by
  obtain ⟨B,f⟩ := b
  change B = _ at flip
  subst B
  rw [ride, ride, a.arr_eq r h, arr_eq ⟨_, f⟩ r (board_rev.mpr h), ← mat_mcomp]
  rw [g.flipAt ca cb h le, mat_mpay]
  exact (mat_mid ..).ge.trans (le_pay ..)

theorem atom_rev (g : w.Glides can)
    (c : a.Ok can) (c' : a.rev.Ok can)
    (h : a.Board F s) (le : 0 ≤ a.fee+a.fee) (i) :
    Path.unit _ ≤ a.atom w s i ≫ₛ a.rev.atom w s i := by
  rw [atom, atom, a.bar_eq _ h, a.rev.bar_eq _ (board_rev.mpr h), ← op_comp]
  rw [g.flipAtom c c' h le, op_pay]
  exact (op_id ..).ge.trans (le_pay ..)

theorem arr_double (g : r.Glides can)
    (c : a.Ok can) (c' : a.double.Ok can) (hn : 0 ≤ a.line)
    (h : a.Board F s) : a.double.arr r s = a.arr r s := by
  have le : a.line ≤ a.double.line := le_add_of_nonneg_right hn
  have k := (Roll.cover_smaller F x y le hn).trans h
  rw [a.double.arr_eq r k, a.arr_eq r h]
  simpa only [mpay_refl] using g.smallerAt c' c hn le h le_rfl le_rfl

theorem bar_double (g : w.Glides can)
    (c : a.Ok can) (c' : a.double.Ok can) (hn : 0 ≤ a.line)
    (h : a.Board F s) : a.double.bar w s = a.bar w s := by
  rw [bar, bar, arr_double g c c' hn h]

theorem raw_double {r : Roll F (D × ι)}
    [Fintype D] [Fintype ι] [DecidableEq D] [DecidableEq ι] (g : r.Glides can)
    (c : a.Ok can) (c' : a.double.Ok can) (hn : 0 ≤ a.line)
    (h : a.Board F s) : a.double.raw r s = a.raw r s := by
  rw [raw, raw, arr_double g c c' hn h]

end Glides

/-- Split a ride on the target system into the two crystal moves. -/
theorem ride_split [Fintype J] [DecidableEq J] {v : Roll F J}
    (fac : Roll.Factors r w v can)
    (D : Type) [Fintype D] [DecidableEq D]
    (ca : a.Ok can) (cr : a.rev.Ok can) (cp : (a.plus a.fee).Ok can)
    (h : a.Board F s) (i : ℤ) :
    (a.plus a.fee).ride (v.right D) s i =
      a.ride (r.right D) s i ≫ₛ (a.rev.atom w s i).pow _ := by
  have em : (a.plus a.fee).arr v s =
      mcomp (diagMatrix J (a.rev.bar w s)) (a.arr r s) := by
    rw [(a.plus a.fee).arr_eq v h, a.arr_eq r h, a.rev.bar_eq w (board_rev.mpr h)]
    ext j l : 1
    rw [diagMatrix_mcomp_apply]
    simpa only [pay_refl] using (fac.compAt ca cr cp h le_rfl le_rfl j l).symm
  rw [ride, ride, (a.plus a.fee).arr_right v D h, a.arr_right r D h, em,
    ← mcomp_mr, mr_diagMatrix, mat_mcomp, mat_diagMatrix]
  rfl

section Through

variable {d : HD I K}

def Hush (a : Trip I K x y) (r : Roll F J) (o : F.Op F s d) : Prop :=
  ∀ j l, o.comp (a.arr r s j l) = ((a.arr r s j l).comp o).pay (add_comm ..).le

private theorem op_slide {f g : HD I K} (o : F.Op F s f) (b : F.Op F s g)
    (e : o.comp b = (b.comp o).pay (add_comm ..).le) (i : ℤ) :
    op b i ≫ₛ op o i = op o i ≫ₛ op b i := by
  rw [← op_comp, ← op_comp, e, op_pay]
  exact (eq_of_same_fee (le_pay ..) (add_comm ..)).symm

theorem Hush.ride [Fintype J] {o : F.Op F s d} (e : a.Hush r o) (i : ℤ) :
    a.ride r s i ≫ₛ (op o i).pow J = (op o i).pow J ≫ₛ a.ride r s i := by
  refine ((table_mat ..).left _).eq ((table_mat ..).right _) (add_comm ..) ?_
  exact fun j l => op_slide _ _ (e j l) _

theorem Hush.right {o : F.Op F s d} (e : a.Hush r o) (h : a.Board F s)
    (D : Type) [DecidableEq D] : a.Hush (r.right D) o := by
  intro j l
  rw [a.arr_right r D h, mr_apply]
  split
  · exact e _ _
  · simp

theorem Hush.atom {o : F.Op F s d} (e : a.Hush w o) (i : ℤ) :
    a.atom w s i ≫ₛ op o i = op o i ≫ₛ a.atom w s i :=
  op_slide _ _ (e _ _) _

theorem Hush.give [Fintype ι] {r : Roll F (D × ι)} {o : F.Op F s d} (e : a.Hush r o)
    (i : ℤ) : a.give r s i ≫ₛ (op o i).pow _ = (op o i).pow _ ≫ₛ a.give r s i := by
  refine ((table_mat ..).left _).eq ((table_mat ..).right _) (add_comm ..) ?_
  exact fun _ _ => op_slide _ _ (e _ _) _

theorem Hush.restrict {o : F.Op F s d} (e : a.Hush r o) (h : a.Board F s)
    (k : F.Covers s t) : a.Hush r (o.restrict k) := by
  intro j l
  rw [← a.mrestrict_arr _ h k, mrestrict_apply, ← restrict_comp _ _ k k,
    e, restrict_pay, restrict_comp _ _ k k]

abbrev pair (_a : Trip I K x y) : Set ℕ := {x,y}

theorem pass {x' y' : ℕ} {b : Trip I K x' y'}
    (p : Roll.Pass r w can) (ne : a.pair ≠ b.pair)
    (ca : a.Ok can) (cb : b.Ok can) (h : a.Board F s) (k : b.Board F s) :
    a.Hush r (b.bar w s) := by
  intro j l
  rw [a.arr_eq _ h, b.bar_eq _ k]
  exact p.compAt ca cb ne h k j l _ _

end Through

section Triangle

variable {b : Trip I K y z} {c : Trip I K x z}

theorem atom_triangle
    (tri : w.Triangle can x y z a.line b.line c.line)
    (ca : a.Ok can) (cb : b.Ok can) (cc : c.Ok can)
    (h : a.Board F s) (k : b.Board F s) (le : c.fee ≤ b.fee+a.fee) (i : ℤ) :
    c.atom w s i ≤ b.atom w s i ≫ₛ a.atom w s i := by
  rw [atom, atom, atom, a.bar_eq _ h, b.bar_eq _ k, c.bar_eq _ (tri.covers k h), ← op_comp]
  have e := tri.atomAt cb ca cc k h le_rfl le
  rw [pay_refl] at e
  rw [e, op_pay]
  exact le_pay ..

variable [Fintype D] [Fintype ι] [DecidableEq D] {r : Roll F (D × ι)}

private theorem mcomp_gCount {d e : HD I K}
    (f : Matrix (D × ι) (D × ι) (F.Op F s d))
    (g : Matrix (D × ι) (D × ι) (F.Op F s e)) :
    mcomp (mr D f) (Rotor.gCount g) = Rotor.gCount (mcomp f g) := by
  ext j i : 1
  rw [mcomp_apply, Fintype.sum_prod_type]
  change _ = mcomp f g j.1 (j.2,i)
  rw [mcomp_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single j.2]
  · rw [mr_apply, ite_eq_left rfl]
    rfl
  · intro l _ ne
    rw [mr_apply, ite_eq_right (Ne.symm ne)]
    simp
  · simp

set_option backward.isDefEq.respectTransparency.types false in
theorem give_triangle
    (tri : r.Triangle can x y z a.line b.line c.line)
    (ca : a.Ok can) (cb : b.Ok can) (cc : c.Ok can)
    (h : a.Board F s) (k : b.Board F s) (le : c.fee ≤ b.fee+a.fee) (i : ℤ) :
    c.give r s i ≤ b.give r s i ≫ₛ a.ride (r.right D) s i := by
  have e := tri.eqnAt cb ca cc k h le_rfl le
  rw [mcompPay, mpay_refl] at e
  rw [give, give, raw, raw, ride, a.arr_right _ _ h, ← mat_mcomp, mcomp_gCount,
    a.arr_eq _ h, b.arr_eq _ k, c.arr_eq _ (tri.covers k h), e]
  change _ ≤ mat (mpay _ le) _
  rw [mat_mpay]
  exact le_pay ..

end Triangle

end Trip
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
