module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Value
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Stamp


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest

open Raw Recovery P4 _root_.CategoryTheory CategoryTheory

variable {C : Context}

section
open P2 Stars Real
variable (B : Block C) (S : Finset Nat.Primes)

abbrev wheel (S : Finset Nat.Primes) (C : Context) := Wheel C (.glob S)

abbrev vx (S : Finset Nat.Primes) {B : Block C} (i : B.J) : wheel S C :=
  B.vertex i

abbrev dot {B : Block C} (i : B.J) : Spokes := .single i.val

structure Road where
  rt : B.J
  lf : B.J
  ne : rt ≠ lf
  a : wheel S C
  face : a.val.face = {rt.val, lf.val}
  root : a.val.root = rt.val
  c : ℝ
  cap : (a.val.spoke lf.val).height ≤ exp c

namespace Road

variable {B S} (e : Road B S)

abbrev u := e.a.val.spoke e.lf.val

lemma valid : e.u.Valid := e.a.valid.spoke _

lemma same : (dot e.rt).root = e.a.val.root := e.root.symm
lemma move : (dot e.lf).root ≠ e.a.val.root := e.root.trans_ne (different e.ne) |>.symm

lemma rt_mem : e.rt.val ∈ e.a.val.face := by simp [e.face]
lemma lf_mem : e.lf.val ∈ e.a.val.face := by simp [e.face]
lemma le_rt : vx S e.rt ≤ e.a := single_le e.rt_mem
lemma le_lf : vx S e.lf ≤ e.a := single_le e.lf_mem

/-- Vertex cutoff for both endpoints. -/
def t := min 0 (min e.c (e.c - e.u.hi))

lemma small : e.t ≤ 0 := min_le_left ..

lemma rt_switch : (dot e.rt).CanSwitch e.a.val e.t e.c :=
  Aster.canSwitch_same e.same (min_le_of_right_le (min_le_left ..))

lemma lf_switch : (dot e.lf).CanSwitch e.a.val e.t e.c :=
  Aster.canSwitch_move e.move <| e.valid.canSwitch e.cap <|
    le_sub_iff_add_le.mp (min_le_of_right_le (min_le_right ..))

def Deep (D : Sheet C) : Prop :=
  Planted D.width e.lf.val (dot e.rt) e.a.val

lemma cap_self (x : ℝ) : x ≤ exp x := by linarith [Real.add_one_le_exp x]

def ofPair (i j : B.J) (h : i ≠ j) (a : wheel S C)
    (f : a.val.face = {i.val,j.val}) (r : a.val.root = i.val) : Road B S :=
  ⟨i,j,h,a,f,r,_,cap_self _⟩


open Common

/-- Single Gaussian color, short. -/
structure Good : Prop where
  signed : ∃ s, ∀ g t, 0 < e.u g t → gaussChar g = s
  span : e.u.span < Real.log 2

end Road
end

abbrev twoPrime : Nat.Primes := ⟨2,Nat.prime_two⟩

/-- Fixed data (including the primes S, to allow all labelling
through the rational atlas). -/
structure Trial (C : Context) where
  B : Block C
  S : Finset Nat.Primes
  two : twoPrime ∈ S
  P : Mark

namespace Trial

variable (T : Trial C)

abbrev I := ↥T.B.J
abbrev E := Road T.B T.S
abbrev D (_T : Trial C) := Sheet.base C

abbrev arch : Place ℚ := .infinite ratInf

abbrev region := Common.Splaces ℚ T.S

lemma arch_mem : arch ∈ T.region := trivial

lemma vx_valid (i : T.I) : Valid C (dot i) := (vx T.S i).valid

def Fast (e : T.E) : Prop := e.Deep T.D ∧ 3 < Real.exp e.u.lo

/-- The finite list of arcs, including amplifiers. -/
structure Round where
  list : Finset T.E
  good (e) : e ∈ list → Road.Good e
  fast (i : T.I) : ∃ e ∈ list, e.rt = i ∧ T.Fast e

open P2 P4 Stars Filter Real
variable {w : Spoke}

open scoped Pointwise in
private lemma times (w : Spoke) (x : ℝ) :
    (w.shift x).times = w.times + {x} := by
  ext t
  simp [Spoke.times,sub_eq_add_neg]

lemma hi_shift (hw : w.Valid) (h : w ≠ 0) (x : ℝ) :
    (w.shift x).hi = w.hi + x := by
  rw [Spoke.hi, times, csSup_add (Spoke.times_nonempty.mpr h) hw.bddAbove
      (Set.singleton_nonempty _) bddAbove_singleton, csSup_singleton]
  rfl

lemma lo_shift (hw : w.Valid) (h : w ≠ 0) (x : ℝ) :
    (w.shift x).lo = w.lo + x := by
  rw [Spoke.lo, times, csInf_add (Spoke.times_nonempty.mpr h) hw.bddBelow
      (Set.singleton_nonempty _) bddBelow_singleton, csInf_singleton]
  rfl

lemma span_shift (hw : w.Valid) (h : w ≠ 0) (x : ℝ) :
    (w.shift x).span = w.span := by simp [Spoke.span, hi_shift hw h, lo_shift hw h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial
