module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Disk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Pi


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
open CategoryTheory Vol

variable {S : Probe}

namespace Idx

def relC (P Q : Idx) : ℂ := (Q.disk.c - P.disk.c) / P.disk.r
def relR (P Q : Idx) : ℝ := Q.disk.r / P.disk.r

lemma cast_ne_zero (P : Idx) : (P.disk.r : ℂ) ≠ 0 := by exact_mod_cast P.pos.ne'

lemma center_rel (P Q : Idx) : P.disk.c + P.disk.r * P.relC Q = Q.disk.c := by
  rw [relC, mul_div_cancel₀ _ P.cast_ne_zero]
  abel

lemma radius_rel (P Q : Idx) : P.disk.r * P.relR Q = Q.disk.r :=
  mul_div_cancel₀ _ P.pos.ne'

lemma radius_rel' (P Q : Idx) :
    (P.disk.r : ℂ) * P.relR Q = Q.disk.r := by exact_mod_cast radius_rel ..

lemma center_trans (P Q R : Idx) :
    P.relC Q + P.relR Q * Q.relC R = P.relC R := by
  apply mul_left_cancel₀ P.cast_ne_zero
  apply add_left_cancel (a := P.disk.c)
  rw [center_rel, mul_add, ← mul_assoc, radius_rel', ← add_assoc,
    center_rel, center_rel]

lemma radius_trans (P Q R : Idx) :
    P.relR Q * Q.relR R = P.relR R := by
  apply mul_left_cancel₀ P.pos.ne'
  rw [← mul_assoc, radius_rel, radius_rel, radius_rel]

lemma radius_trans' (P Q R : Idx) :
    (P.relR Q : ℂ) * Q.relR R = P.relR R := by exact_mod_cast radius_trans ..

lemma relR_pos (P Q : Idx) : 0 < P.relR Q := div_pos Q.pos P.pos

variable {P Q : Idx}

lemma relC_zero (h : P.disk.c = Q.disk.c) : P.relC Q = 0 := by simp [relC, h]

@[simp] lemma relC_self (P : Idx) : P.relC P = 0 := relC_zero rfl
@[simp] lemma relR_self (P : Idx) : P.relR P = 1 := div_self P.pos.ne'

def rad (P Q : Idx) := ‖P.relC Q‖ + P.relR Q

lemma rad_eq (P Q : Idx) :
    P.rad Q = (dist Q.disk.c P.disk.c + Q.disk.r) / P.disk.r := by
  simp [rad, relC, relR, add_div, dist_eq_norm, abs_of_pos P.pos]

lemma rad_pos (P Q : Idx) : 0 < P.rad Q :=
  add_pos_of_nonneg_of_pos (norm_nonneg _) (relR_pos ..)

lemma rad_cast (P Q : Idx) :
    ‖P.relC Q‖ + ‖(P.relR Q : ℂ)‖ = P.rad Q := by
  simp [rad, abs_of_pos (relR_pos ..)]

lemma rad_lt_one (h : Q.disk.Inside P.disk) : P.rad Q < 1 := by
  rwa [rad_eq, div_lt_one P.pos]

lemma Over.rad_lt (h : P.Over Q.disk) : P.rad Q < Real.exp (-(1 / P.k)) := by
  rwa [rad_eq, div_lt_iff₀' P.pos]

lemma Over.rad_pow (h : P.Over Q.disk) (N : ℕ) :
    P.rad Q ^ (P.n N) ≤ Real.exp (-N) := by
  have hp : (P.k : ℝ) ≠ 0 := by exact_mod_cast P.k_pos.ne'
  calc
    _ ≤ P.rad Q ^ (P.k * N) :=
      pow_le_pow_of_le_one (rad_pos ..).le (rad_lt_one h.inside).le (Nat.le_succ _)
    _ ≤ Real.exp (-(1 / P.k)) ^ (P.k * N) :=
      pow_le_pow_left₀ (rad_pos ..).le h.rad_lt.le _
    _ = _ := by rw [← Real.exp_nat_mul, Nat.cast_mul]; congr 1; field_simp

end Idx

abbrev JetObj (n : ℕ) (X : Ban ℂ S) := Ban.pi (fun _ : Fin n => X)

variable {X Y Z : Ban ℂ S} {n m : ℕ}

open Formal

def jCut (n : ℕ) (f : Series X Y) : X ⟶ JetObj n Y :=
  Ban.liftPi (fun i => f i)

@[reassoc (attr := simp)] lemma jCut_π (f : Series X Y) (i : Fin n) :
    jCut n f ≫ Ban.π _ i = f i := rfl

lemma jCut_eq {f g : Series X Y} :
    jCut n f = jCut n g ↔ ∀ k < n, f k = g k := by
  constructor
  · intro h k hk
    exact congrArg (· ≫ Ban.π _ ⟨k,hk⟩) h
  · intro h; exact Ban.pi_ext fun i => h i i.isLt

lemma jCut_pre (n : ℕ) (a : X ⟶ Y) (f : Series Y Z) :
    jCut n (Formal.const a ≫ f) = a ≫ jCut n f :=
  Ban.pi_ext (by simp)

def basePoly (n : ℕ) (X : Ban ℂ S) : Series (JetObj n X) X :=
  fun k => if h : k < n then Ban.π _ ⟨k,h⟩ else 0

@[simp] lemma basePoly_fin (X : Ban ℂ S) (i : Fin n) :
    basePoly n X i = Ban.π _ i := by simp [basePoly]

lemma basePoly_ge (X : Ban ℂ S) {k : ℕ} (h : n ≤ k) :
    basePoly n X k = 0 := _root_.dite_eq_right h.not_gt

@[simp] lemma jCut_basePoly (n : ℕ) (X : Ban ℂ S) :
    jCut n (basePoly n X) = 𝟙 _ := Ban.pi_ext (by simp)

lemma jCut_basePoly_of_support (f : Series X Y) (h : ∀ k, n ≤ k → f k = 0) :
    Formal.const (jCut n f) ≫ basePoly n Y = f := by
  apply Formal.ext; intro k
  rw [const_comp_apply, basePoly]
  split
  · rfl
  · rw [Limits.comp_zero, h k (by omega)]

lemma ι_basePoly (X : Ban ℂ S) (i : Fin n) :
    Formal.const (Ban.ι _ i) ≫ basePoly n X = monomial i (𝟙 X) := by
  apply Formal.ext; intro k
  rw [const_comp_apply, monomial_apply]
  by_cases he : k = i
  · subst k; simp
  rw [basePoly, _root_.ite_eq_right he]
  split
  · exact Ban.ι_π_ne _ (Ne.symm (fun h => he (congrArg Fin.val h)))
  · simp

variable [S.Saturated]

lemma entire_basePoly (n : ℕ) (X : Ban ℂ S) : IsEntire (basePoly n X) := by
  have e : ∑ k ∈ Finset.range n, monomial k (basePoly n X k) = basePoly n X := by
    apply Formal.ext; intro k
    rw [sum_monomial_apply]
    split
    · rfl
    · exact (basePoly_ge X (by simpa using ‹k ∉ Finset.range n›)).symm
  rw [← e]
  apply IsEntire.sum
  intro k hk
  rw [basePoly, _root_.dite_eq_left (Finset.mem_range.mp hk)]
  exact IsEntire.monomial (Tame.of_ocost_zero (Ban.ocost_π ..)) _

/-- Formal recentering of a series from one chart to another. -/
def recenter (P Q : Idx) (f : Series X Y) : Series X Y :=
  Formal.center f (P.relC Q) (P.relR Q)

lemma entire_recenter (P Q : Idx) {f : Series X Y} (hf : IsEntire f) :
    IsEntire (recenter P Q f) := hf.center _ _

lemma recenter_self (P : Idx) (f : Series X Y) :
    recenter P P f = f := by simp [recenter, center_zero_one]

lemma recenter_trans (P Q R : Idx) {f : Series X Y} (hf : IsEntire f) :
    recenter Q R (recenter P Q f) = recenter P R f := by
  rw [recenter, recenter, recenter, hf.center_center, Idx.center_trans, Idx.radius_trans']

lemma recenter_comp (P Q : Idx) {f : Series X Y} {g : Series Y Z}
    (hf : IsEntire f) (hg : IsEntire g) :
    recenter P Q (f ≫ g) = recenter P Q f ≫ recenter P Q g :=
  hf.center_comp hg _ _

lemma recenter_pre (P Q : Idx) (a : X ⟶ Y) {f : Series Y Z} (hf : IsEntire f) :
    recenter P Q (Formal.const a ≫ f) = Formal.const a ≫ recenter P Q f := by
  apply Formal.ext; intro k
  rw [const_comp_apply, recenter, recenter, center_apply]
  refine ((HasSum.pre a (hf.hasSum_center _ _ k)).congr_fun ?_).tsum_eq
  simp

lemma recenter_concentric {P Q : Idx} (hc : P.disk.c = Q.disk.c) (f : Series X Y) (k : ℕ) :
    recenter P Q f k = (P.relR Q)^k • f k := by
  rw [recenter, Idx.relC_zero hc, center_zero_apply, ← Complex.ofReal_pow]
  rfl

lemma recenter_support (P Q : Idx) {f : Series X Y} (h : ∀ k, n ≤ k → f k = 0) :
    ∀ k, n ≤ k → recenter P Q f k = 0 := by
  intro k hk
  rw [recenter, center_apply]
  trans ∑' _ : ℕ, (0 : X ⟶ Y)
  · refine tsum_congr (fun m => ?_)
    rcases lt_or_ge m k with hm|hm
    · rw [bin_of_lt _ _ hm, zero_smul]
    · rw [h m (hk.trans hm), smul_zero]
  · exact tsum_zero

/-- Change chart coordinates on a polynomial of length `n`, and
extract length `m`. -/
def jump (P Q : Idx) (n m : ℕ) (X : Ban ℂ S) : JetObj n X ⟶ JetObj m X :=
  jCut m (recenter P Q (basePoly n X))

@[simp] lemma jump_self (P : Idx) (n : ℕ) (X : Ban ℂ S) :
    jump P P n n X = 𝟙 _ := by simp [jump, recenter_self]

lemma jump_basePoly (P Q : Idx) (h : n ≤ m) (X : Ban ℂ S) :
    Formal.const (jump P Q n m X) ≫ basePoly m X = recenter P Q (basePoly n X) :=
  jCut_basePoly_of_support _ (recenter_support P Q (fun _ hk => basePoly_ge X (h.trans hk)))

@[reassoc] lemma jump_trans (P Q R : Idx) (h : n ≤ m) (k : ℕ) (X : Ban ℂ S) :
    jump P Q n m X ≫ jump Q R m k X = jump P R n k X := by
  conv_lhs => rhs; rw [jump]
  rw [← jCut_pre, ← recenter_pre _ _ _ (entire_basePoly _ _),
    jump_basePoly _ _ h, recenter_trans _ _ _ (entire_basePoly _ _)]
  rfl

instance (P Q : Idx) (n : ℕ) (X : Ban ℂ S) : IsIso (jump P Q n n X) :=
  ⟨⟨jump Q P n n X, by simp [jump_trans], by simp [jump_trans]⟩⟩

@[reassoc] lemma entry_jump (P Q : Idx) (X : Ban ℂ S) (i : Fin n) (j : Fin m) :
    Ban.ι _ i ≫ jump P Q n m X ≫ Ban.π _ j =
      bin (P.relC Q) (P.relR Q) i j • 𝟙 X := by
  rw [jump, jCut_π, ← const_comp_apply, ← recenter_pre _ _ _ (entire_basePoly _ _),
    ι_basePoly, recenter, center_monomial]

@[reassoc] lemma ι_zero_jump (P Q : Idx) (n m : ℕ) (X : Ban ℂ S) :
    Ban.ι _ 0 ≫ jump P Q (n+1) (m+1) X = Ban.ι (fun _ : Fin (m+1) => X) 0 := by
  apply Ban.pi_ext
  intro j
  rw [Category.assoc, entry_jump, Fin.val_zero]
  by_cases e : 0 = j
  · subst j; simp
  rw [bin_of_lt _ _ (show 0 < (j : ℕ) from Fin.pos_of_ne_zero (Ne.symm e)), zero_smul, Ban.ι_π_ne _ e]

variable {P Q : Idx}

@[reassoc] lemma jump_concentric (hc : P.disk.c = Q.disk.c) (X : Ban ℂ S) (i : Fin n) :
    jump P Q n n X ≫ Ban.π _ i = (P.relR Q)^(i : ℕ) • Ban.π _ i := by
  rw [jump, jCut_π, recenter_concentric hc, basePoly_fin]

lemma jCut_recenter_concentric (hc : P.disk.c = Q.disk.c) (n : ℕ) (f : Series X Y) :
    jCut n (recenter P Q f) = jCut n f ≫ jump P Q n n Y := by
  apply Ban.pi_ext
  intro i
  rw [jCut_π, Category.assoc, jump_concentric hc, Linear.comp_smul, jCut_π,
    recenter_concentric hc]

variable {A B D : Entire (Ban ℂ S)}

/-- Taylor expansion of an entire series in chart coordinates. -/
def expansion (P : Idx) (f : A ⟶ B) : Series A.base B.base :=
  Formal.center f.series P.disk.c P.disk.r

lemma entire_expansion (P : Idx) (f : A ⟶ B) : IsEntire (expansion P f) :=
  f.isEntire.center _ _

lemma expansion_id (P : Idx) (A : Entire (Ban ℂ S)) : expansion P (𝟙 A) = 𝟙 _ :=
  Formal.center_const (𝟙 A.base) _ _

lemma expansion_comp (P : Idx) (f : A ⟶ B) (g : B ⟶ D) :
    expansion P (f ≫ g) = expansion P f ≫ expansion P g :=
  f.isEntire.center_comp g.isEntire _ _

lemma expansion_add (P : Idx) (f g : A ⟶ B) :
    expansion P (f + g) = expansion P f + expansion P g :=
  f.isEntire.center_add g.isEntire _ _

lemma expansion_const (P : Idx) {f : X ⟶ Y} (hf : Tame f) :
    expansion P (Entire.const hf) = Formal.const f :=
  Formal.center_const ..

lemma expansion_head (P : Idx) (f : A ⟶ B) :
    expansion P f 0 = (Entire.eval P.disk.c).map f :=
  Formal.center_apply_zero ..

lemma recenter_expansion (P Q : Idx) (f : A ⟶ B) :
    recenter P Q (expansion P f) = expansion Q f := by
  rw [recenter, expansion, expansion, f.isEntire.center_center, Idx.center_rel, Idx.radius_rel']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
