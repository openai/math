module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegBasic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double
open Wrd Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

abbrev plus : Letter := .plus Primary.tate
abbrev minus : Letter := .minus Primary.tate

variable (c : ℝ)

def ca : ℝ := c + log 0.8
def cb : ℝ := c + log 0.9
def cd : ℝ := c + log 1.1
def ce : ℝ := c + log 1.2

@[simp] lemma exp_ca : exp (ca c) = 0.8 * exp c := by
  rw [ca, exp_add, exp_log (by norm_num), mul_comm]

@[simp] lemma exp_cb : exp (cb c) = 0.9 * exp c := by
  rw [cb, exp_add, exp_log (by norm_num), mul_comm]

@[simp] lemma exp_cd : exp (cd c) = 1.1 * exp c := by
  rw [cd, exp_add, exp_log (by norm_num), mul_comm]

@[simp] lemma exp_ce : exp (ce c) = 1.2 * exp c := by
  rw [ce, exp_add, exp_log (by norm_num), mul_comm]

lemma ca_lt_cb : ca c < cb c := by
  apply exp_lt_exp.mp
  simp only [exp_ca, exp_cb]
  linarith [exp_pos c]

lemma cb_lt : cb c < c := by
  apply exp_lt_exp.mp
  simp only [exp_cb]
  linarith [exp_pos c]

lemma lt_cd : c < cd c := by
  apply exp_lt_exp.mp
  simp only [exp_cd]
  linarith [exp_pos c]

lemma cd_lt_ce : cd c < ce c := by
  apply exp_lt_exp.mp
  simp only [exp_cd, exp_ce]
  linarith [exp_pos c]


lemma ca_lt : ca c < c := (ca_lt_cb c).trans (cb_lt c)
lemma lt_ce : c < ce c := (lt_cd c).trans (cd_lt_ce c)

lemma ce_sub_ca_lt : ce c - ca c < log 2 := by
  rw [sub_lt_iff_lt_add, ← exp_lt_exp, exp_add, exp_log (by norm_num), exp_ce, exp_ca]
  linarith [exp_pos c]

def legI : Leg := Leg.band (ca c) c
def legJ : Leg := Leg.band c (ce c)

lemma legI_nonneg : 0 ≤ legI c := Leg.band_nonneg.mpr (ca_lt c).le
lemma legJ_nonneg : 0 ≤ legJ c := Leg.band_nonneg.mpr (lt_ce c).le

variable {I J : Type}

abbrev A (x : I) (c : ℝ) : Wrd I := ins plus x (ca c)
abbrev B (y : I) (c : ℝ) : Wrd I := ins plus y (cb c)
abbrev C (x : I) (c : ℝ) : Wrd I := ins plus x c
abbrev D (y : I) (c : ℝ) : Wrd I := ins plus y (cd c)
abbrev E (x : I) (c : ℝ) : Wrd I := ins plus x (ce c)
abbrev Y (y : I) (c : ℝ) : Wrd I := B y c * D y c
abbrev M (x y : I) (c : ℝ) : Wrd I := ins minus x c * Y y c

variable (x y : I) (f : I → J)


scoped instance : Unique (ins plus x c).ι := inferInstanceAs (Unique Unit)
scoped instance : Unique (ins minus x c).ι := inferInstanceAs (Unique Unit)
scoped instance : Unique (Y y c).ι := Unique.mk' (Unit × Unit)
scoped instance : Unique (M x y c).ι := Unique.mk' (Unit × Unit × Unit)

lemma axes_Y : (Y y c).axes = {y} := by simp [Y, B, D]
lemma reaxis_Y : (Y y c).reaxis f = Y (f y) c := rfl

lemma axes_M : (M x y c).axes = {x,y} := by
  rw [M, WW.axes_mul, WW.axes_ins, axes_Y]
  exact Set.singleton_union ..
lemma reaxis_M : (M x y c).reaxis f = M (f x) (f y) c := rfl

lemma margin_Y [DecidableEq I] (k : Letter → ℝ) (i : I) :
    (Y y c).margin k i = if y = i then 2 * k plus * exp c else 0 := by
  simp only [Y, B, D, WW.margin_mul, WW.margin_ins, exp_cb, exp_cd]
  split_ifs <;> ring

lemma margin_M [DecidableEq I] (k : Letter → ℝ) (i : I) :
    (M x y c).margin k i =
      (if x = i then k minus * exp c else 0) + (if y = i then 2 * k plus * exp c else 0) := by
  rw [M, WW.margin_mul, WW.margin_ins, margin_Y]
  congr!

section
variable {α : Type*} {u c : α → ℝ}

lemma lin_ca (hc : Lin u c) : Lin u (fun i => ca (c i)) :=
  hc.add (.const ..)

lemma lin_cb (hc : Lin u c) : Lin u (fun i => cb (c i)) :=
  hc.add (.const ..)

lemma lin_cd (hc : Lin u c) : Lin u (fun i => cd (c i)) :=
  hc.add (.const ..)

lemma lin_ce (hc : Lin u c) : Lin u (fun i => ce (c i)) :=
  hc.add (.const ..)

lemma ctrl_Y (hc : Lin u c) : WrdCtrl u (fun i => Y y (c i)) :=
  .mul (.ins _ _ (lin_cb hc)) (.ins _ _ (lin_cd hc))

lemma ctrl_M (hc : Lin u c) : WrdCtrl u (fun i => M x y (c i)) :=
  .mul (.ins _ _ hc) (ctrl_Y y hc)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double
