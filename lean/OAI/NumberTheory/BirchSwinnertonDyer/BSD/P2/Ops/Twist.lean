module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Melody
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Factorial.Factorial


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open Filter

variable {K : Type} {P : K → Pencil}

abbrev Twist (P : K → Pencil) := Multiset (TSec P × ℚ≥0)

def twist (x : TSec P) (a : ℚ≥0) : Twist P := {(x,a)}

namespace Twist

variable {M : Type*}

def mult [CommMonoid M] (t : Twist P) (f : TSec P → ℚ≥0 → M) : M :=
  (t.map (Function.uncurry f)).prod
def total [AddCommMonoid M] (t : Twist P) (f : TSec P → ℚ≥0 → M) : M :=
  (t.map (Function.uncurry f)).sum

section
variable [CommMonoid M]

@[simp] lemma mult_zero (f : TSec P → ℚ≥0 → M) : mult 0 f = 1 := by simp [mult]
@[simp] lemma mult_twist (x : TSec P) (a) (f : TSec P → ℚ≥0 → M) :
    (twist x a).mult f = f x a := by simp [twist,mult]
@[simp] lemma mult_add (t u : Twist P) (f : TSec P → ℚ≥0 → M) :
    (t+u).mult f = t.mult f * u.mult f := by simp [mult]
@[simp] lemma mult_nsmul (t : Twist P) (n : ℕ) (f : TSec P → ℚ≥0 → M) :
    (n • t).mult f = t.mult f ^ n := by
  induction n <;> simp [succ_nsmul,pow_succ, *]
end

section
variable [AddCommMonoid M]
@[simp] lemma total_zero (f : TSec P → ℚ≥0 → M) : total 0 f = 0 := by simp [total]
@[simp] lemma total_twist (x : TSec P) (a) (f : TSec P → ℚ≥0 → M) :
    (twist x a).total f = f x a := by simp [twist,total]
@[simp] lemma total_add (t u : Twist P) (f : TSec P → ℚ≥0 → M) :
    (t+u).total f = t.total f + u.total f := by simp [total]
end

@[elab_as_elim]
lemma induction {p : Twist P → Prop} (zero : p 0)
    (step : ∀ t x a, p t → p (t + twist x a)) (t) : p t := by
  induction t using Multiset.induction with
  | empty => exact zero
  | @cons a t ih => simpa [twist,add_comm t] using step t a.1 a.2 ih


def width (t : Twist P) (k : K) : ℚ := t.total fun x a => a * (x.width k : ℚ)

@[simp] lemma width_zero : width (0 : Twist P) = 0 := by funext; simp [width]
@[simp] lemma width_twist (x : TSec P) (a) :
    (twist x a).width = fun k => a * (x.width k : ℚ) := by funext; simp [width]
@[simp] lemma width_add (t u : Twist P) :
    (t+u).width = t.width + u.width := by funext; simp [width]

lemma width_nonneg (t : Twist P) : 0 ≤ t.width := by
  intro k; induction t using Twist.induction <;> simp
  exact add_nonneg (by assumption) (by positivity)

variable [Fintype K]


def height (t : Twist P) : ℝ := t.total fun x a => a * x.height

@[simp] lemma height_zero : height (0 : Twist P) = 0 := by simp [height]
@[simp] lemma height_twist (x : TSec P) (a) :
    (twist x a).height = a * x.height := by simp [height]
@[simp] lemma height_add (t u : Twist P) :
    (t+u).height = t.height + u.height := by simp [height]

lemma height_nonneg (t : Twist P) : 0 ≤ t.height := by
  induction t using Twist.induction <;> simp
  exact add_nonneg (by assumption) (mul_nonneg (by positivity) (TSec.height_nonneg _))

def box (t : Twist P) := charge t.height (fun k => (t.width k : ℝ))

@[simp] lemma box_zero : box (0 : Twist P) = 0 := by
  ext1 i; cases i <;> simp [box]

@[simp] lemma box_add (t u : Twist P) : box (t+u) = t.box + u.box := by
  have h (t : Twist P) : 0 ≤ fun k => (t.width k : ℝ) := fun k => Rat.cast_nonneg.mpr (t.width_nonneg k)
  rw [box,box,box,charge_add_charge t.height_nonneg (h t) u.height_nonneg (h u)]
  simp; rfl

def copies (a : ℚ≥0) (m : ℕ) : ℕ := ⌊(a : ℚ) * m⌋₊

lemma copies_factorial (a : ℚ≥0) :
    ∀ᶠ n : ℕ in atTop, (copies a n.factorial : ℚ) = a * (n.factorial : ℚ) :=
  Factorial.eventually_floor (by positivity)

/-- Cleared product at sufficiently divisible index. -/
def atIndex (t : Twist P) (m : ℕ) : TSec P :=
  t.mult fun x a => x ^ copies a m

@[simp] lemma atIndex_zero (m) : atIndex (0 : Twist P) m = 1 := by simp [atIndex]
@[simp] lemma atIndex_twist (x : TSec P) (a m) :
    atIndex (twist x a) m = x ^ copies a m := by simp [atIndex]
@[simp] lemma atIndex_add (t u : Twist P) (m) :
    atIndex (t+u) m = atIndex t m * atIndex u m := by simp [atIndex]
@[simp] lemma atIndex_nsmul (t : Twist P) (b m : ℕ) :
    atIndex (b • t) m = atIndex t m ^ b := by simp [atIndex]

omit [Fintype K] in
def Good (t : Twist P) (m : ℕ) : Prop :=
  ∀ x a, (x,a) ∈ t → (copies a m : ℚ) = a * (m : ℚ)

omit [Fintype K] in
@[simp] lemma good_zero (m : ℕ) : Good (0 : Twist P) m := by simp [Good]
omit [Fintype K] in
@[simp] lemma good_twist (x : TSec P) (a m) :
    Good (twist x a) m ↔ (copies a m : ℚ) = a * (m : ℚ) := by simp [Good,twist]
omit [Fintype K] in
@[simp] lemma good_add (t u : Twist P) (m) :
    Good (t+u) m ↔ t.Good m ∧ u.Good m := by simp [Good,or_imp,forall_and]

omit [Fintype K] in
lemma good_factorial (t : Twist P) :
    ∀ᶠ n : ℕ in atTop, t.Good n.factorial := by
  induction t using Twist.induction with
  | zero => simp
  | step t x a h => simpa only [good_add,good_twist] using h.and (copies_factorial a)

lemma atIndex_pow (t : Twist P) {m} (h : t.Good m) (n : ℕ) :
    t.atIndex (m*n) = (t.atIndex m)^n := by
  induction t using Twist.induction with
  | zero => simp
  | step t x a ih =>
    rw [good_add,good_twist] at h
    simp only [atIndex_add,atIndex_twist,ih h.1,mul_pow, ← pow_mul]
    rw [copies,Nat.cast_mul,← mul_assoc,← h.2,← Nat.cast_mul,Nat.floor_natCast]

lemma atIndex_width (t : Twist P) {m} (h : t.Good m) (k) :
    ((t.atIndex m).width k : ℚ) = t.width k * m := by
  induction t using Twist.induction with
  | zero => simp
  | step t x a ih =>
    rw [good_add,good_twist] at h
    simp [ih h.1,h.2]
    ring

def Clears (t u : Twist P) : Prop :=
  ∀ᶠ n : ℕ in atTop, t.atIndex n.factorial = u.atIndex n.factorial

lemma clears_iff {t u : Twist P} :
    t.Clears u ↔ ∃ m, 0 < m ∧ t.Good m ∧ u.Good m ∧ t.atIndex m = u.atIndex m := by
  constructor
  · intro h
    obtain ⟨n,h⟩ := (t.good_factorial.and (u.good_factorial.and h)).exists
    exact ⟨_, n.factorial_pos, h⟩
  · rintro ⟨m,hm,ht,hu,e⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨k,hk⟩ := Nat.dvd_factorial hm hn
    rw [hk,t.atIndex_pow ht,u.atIndex_pow hu,e]

namespace Clears

variable {t u v w : Twist P}

@[refl] lemma refl (t : Twist P) : t.Clears t := .of_forall fun _ => rfl
lemma symm (h : t.Clears u) : u.Clears t := h.mono fun _ => Eq.symm
@[trans] lemma trans (h : t.Clears u) (k : u.Clears v) : t.Clears v :=
  (h.and k).mono fun _ g => g.1.trans g.2

lemma width (h : t.Clears u) : t.width = u.width := by
  obtain ⟨m,hm,ht,hu,e⟩ := clears_iff.mp h
  funext i
  apply mul_right_cancel₀ (by positivity : (m:ℚ) ≠ 0)
  rw [← atIndex_width _ ht,← atIndex_width _ hu,e]

lemma add (h : t.Clears u) (k : v.Clears w) : (t+v).Clears (u+w) := by
  filter_upwards [h,k] with n h k
  simp [h,k]

lemma nsmul (h : t.Clears u) (n : ℕ) : (n • t).Clears (n • u) := by
  filter_upwards [h] with m h; simp [h]

lemma twist_one (a) : (twist (1 : TSec P) a).Clears 0 :=
  .of_forall fun _ => by simp

lemma twist_mul (x y : TSec P) (a) :
    (twist (x*y) a).Clears (twist x a + twist y a) :=
  .of_forall fun _ => by simp [mul_pow]

lemma twist_pow (x : TSec P) (n : ℕ) (a) :
    (twist (x^n) a).Clears (n • twist x a) :=
  .of_forall fun _ => by simp [pow_right_comm]

lemma twist_zero (x : TSec P) : (twist x 0).Clears 0 :=
  .of_forall fun _ => by simp [copies]

lemma twist_add (x : TSec P) (a b) :
    (twist x (a+b)).Clears (twist x a + twist x b) := by
  filter_upwards [copies_factorial a,copies_factorial b,copies_factorial (a+b)] with n h k g
  simp only [atIndex_add,atIndex_twist,← pow_add]
  congr 1
  rw [← Nat.cast_inj (R:=ℚ),g,Nat.cast_add,h,k,NNRat.coe_add,add_mul]

lemma twist_nmul (x : TSec P) (a) (n : ℕ) :
    (twist x (n*a)).Clears (n • twist x a) := by
  induction n with
  | zero => simpa using twist_zero x
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,succ_nsmul]
    exact (twist_add ..).trans (ih.add (refl _))

lemma twist_prod {ι : Type*} (s : Finset ι) (x : ι → TSec P) (a) :
    (twist (∏ i ∈ s, x i) a).Clears (∑ i ∈ s, twist (x i) a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using twist_one (P:=P) a
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (twist_mul ..).trans ((refl _).add ih)

end Clears
end Twist

namespace TSec

variable (P) [Fintype K]

def monomial (x y : K → ℕ) := ofMon P (fun k =>
  ⟨(P k).unit,x k,y k⟩)

lemma monomial_eq (x y : K → ℕ) :
    monomial P x y = ∏ k, X P k ^ x k * Y P k ^ y k := by
  rw [monomial,ofMon_factor]
  have h (k) : gen P k (P k).unit = 1 := by
    unfold gen
    have : MMon.solo P k ((P k).mGen (P k).unit) = MMon.one P := by
      funext i
      rcases eq_or_ne i k with rfl|ne
      · simp; rfl
      · simp [ne]
    rw [this]; apply TSec.ext; rfl
  simp [h]


omit [Fintype K] in
@[simp] lemma monomial_zero : monomial P 0 0 = 1 := TSec.ext rfl

omit [Fintype K] in
@[simp] lemma weight_monomial (x y : K → ℕ) :
    (monomial P x y).weight = x + y := by
  funext k; simp [monomial,MMon.weight,PencilData.weight]

omit [Fintype K] in
lemma monomial_injective {x y x' y' : K → ℕ}
    (h : monomial P x y = monomial P x' y') : x = x' ∧ y = y' := by
  have e := congrArg (fun z => z.s.support) h
  simp [monomial] at e
  constructor
  · exact funext fun k => congrArg PencilMon.x (congrFun e k)
  · exact funext fun k => congrArg PencilMon.y (congrFun e k)

@[simp] lemma height_monomial (x y : K → ℕ) : (monomial P x y).height = 0 := by
  refine le_antisymm ((height_le_mass _).trans ((Mixed.mass_le_iff ..).mpr ?_))
    (height_nonneg _)
  refine ⟨le_rfl,fun v _ => ?_⟩
  have e : (monomial P x y).s = Sec.XY P x y := by
    rw [monomial,s_ofMon,Sec.XY]; congr 1; funext k
    simp [MMon.shift,PencilMon.shift,PencilData.mOne,PencilData.mGen]
  rw [Real.exp_zero,e]
  exact Mixed.norm_XY ..

variable {P}

def box (σ : TSec P) (a : ℚ≥0) :=
  charge (a * σ.height) (σ.widths a)

lemma twist_box (σ : TSec P) (a : ℚ≥0) : (twist σ a).box = σ.box a := by
  unfold Twist.box box widths; simp

end TSec

def Bend.l (J : Bend) : ℚ≥0 := ⟨_,J.a_nonneg⟩
def Bend.r (J : Bend) : ℚ≥0 := ⟨_,J.b_nonneg⟩

@[simp] lemma Bend.coe_l (J : Bend) : (J.l : ℚ) = J.a := rfl
@[simp] lemma Bend.coe_r (J : Bend) : (J.r : ℚ) = J.b := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
