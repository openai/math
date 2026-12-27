module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Tactic.LinearCombination

/-!
# Two infinitesimal shift calculations

We will use the ordinary and divided-power digit basis to calculate invariants.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal

variable {R S : Type} [CommRing R] [CommRing S]

structure Shift (R S : Type) [CommRing R] [CommRing S] where
  i : R →+* S
  t : R →+* S
  e : S
  sq : e*e=0
  inj x : e * i x = 0 → x = 0

namespace Shift

variable (s : Shift R S)

def Der (x y : R) : Prop := s.t x = s.i x + s.e * s.i y

lemma der_zero {x} : s.Der x 0 ↔ s.t x = s.i x := by simp [Der]

variable {s} {x y u v : R}

lemma Der.add (a : s.Der x u) (b : s.Der y v) : s.Der (x+y) (u+v) := by
  unfold Der at a b
  simp only [Der,map_add,a,b]; ring

lemma Der.mul (a : s.Der x u) (b : s.Der y v) : s.Der (x*y) (u*y+x*v) := by
  unfold Der at a b
  simp only [Der,map_add,map_mul,a,b]
  linear_combination (s.i u * s.i v) * s.sq

lemma Der.pow (a : s.Der x u) (n : ℕ) :
    s.Der (x^(n+1)) (((n+1:ℕ):R)*u*x^n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ]
    convert ih.mul a using 1
    rw [pow_succ]; push_cast; ring

lemma Der.eq_zero (a : s.Der x u) (h : s.t x = s.i x) : u = 0 :=
  s.inj _ (by simpa [Der,h] using a)

lemma Der.scale {A : Subring R} (h : ∀ y ∈ A, s.t y = s.i y)
    (d : s.Der x u) (a : A) : s.Der (a • x) (a • u) := by
  change s.Der ((a:R)*x) ((a:R)*u)
  simpa using ((s.der_zero.mpr (h _ a.property)).mul d)

lemma Der.unique (a : s.Der x u) (b : s.Der x v) : u = v := by
  apply sub_eq_zero.mp
  exact s.inj _ (by rw [map_sub,mul_sub,sub_eq_zero]; exact add_left_cancel (a.symm.trans b))

section Chain
variable (s) (A : Subring R) (ha : ∀ y ∈ A, s.t y = s.i y)
variable (b : ℕ → R) (h0 : b 0 = 1)

private def V (n : ℕ) : Submodule A R := Submodule.span A (b '' Set.Iic n)

include ha h0 in
private theorem chain (n : ℕ)
    (h : ∀ m < n, ∃ a : A, IsUnit (a:R) ∧ s.Der (b (m+1)) (a • b m)) :
    ∀ x ∈ V A b n, ∃ y ∈ V A b n, s.Der x y ∧
      ∀ (a:A), y = a • b n → a = 0 ∧ x ∈ A := by
  induction n with
  | zero =>
    intro x hx
    rw [V,show Set.Iic (0:ℕ) = {0} by ext; simp,Set.image_singleton,h0,Submodule.mem_span_singleton] at hx
    obtain ⟨c,rfl⟩ := hx
    have hc : c • (1:R) ∈ A := A.mul_mem c.property A.one_mem
    refine ⟨0,zero_mem _,s.der_zero.mpr (ha _ hc),fun a e => ⟨Subtype.ext ?_,hc⟩⟩
    rw [h0] at e
    exact (mul_one (a:R)).symm.trans e.symm
  | succ n ih =>
    specialize ih fun m hm => h m (by omega)
    obtain ⟨d,hd,hder⟩ := h n (by omega)
    have cancel (a : A) (e : a*d=0) : a = 0 :=
      Subtype.ext (hd.mul_right_cancel (by simpa using congrArg Subtype.val e))
    have ind (a:A) (e : a • b (n+1) ∈ V A b n) : a = 0 := by
      obtain ⟨_,_,dy,h⟩ := ih _ e
      exact cancel _ (h _ ((dy.unique (hder.scale ha a)).trans (mul_smul ..).symm)).1
    intro x hx
    rw [V,show Set.Iic (n+1) = insert (n+1) (Set.Iic n) by ext; simp; omega,
      Set.image_insert_eq,Submodule.mem_span_insert] at hx
    obtain ⟨a,x,hx,rfl⟩ := hx
    obtain ⟨y,my,dy,h⟩ := ih x hx
    have m : a • (d • b n) + y ∈ V A b n := add_mem (Submodule.smul_mem _ _
      ((V A b n).smul_mem _ (Submodule.subset_span ⟨_,show n ≤ n from le_rfl,rfl⟩))) my
    refine ⟨_, (Submodule.span_mono (Set.image_mono
      (Set.Iic_subset_Iic.mpr (Nat.le_succ n)))) m, (hder.scale ha a).add dy,fun c e => ?_⟩
    have ec := ind c (e ▸ m)
    rw [ec,zero_smul] at e
    obtain ⟨z,mx⟩ := h (-(a*d)) (by rw [neg_smul,mul_smul,eq_neg_iff_add_eq_zero,add_comm,e])
    rw [cancel a (neg_eq_zero.mp z),zero_smul,zero_add]
    exact ⟨ec,mx⟩

private lemma span (g : Set R) (V : Submodule A R) (one : (1:R) ∈ V)
    (hm : ∀ z ∈ g, ∀ y ∈ V, z*y ∈ V) (hx : x ∈ Subring.closure ((A:Set R) ∪ g)) :
    x ∈ V := by
  rw [← mul_one x]
  generalize h : (1:R) = y at one ⊢
  clear h
  induction hx using Subring.closure_induction generalizing y with
  | mem z hz =>
    rcases hz with hz|hz
    · exact V.smul_mem ⟨z,hz⟩ one
    · exact hm z hz y one
  | zero => simp
  | one => simpa
  | add _ _ _ _ a b => rw [add_mul]; exact add_mem (a _ one) (b _ one)
  | neg _ _ a => rw [neg_mul]; exact neg_mem (a _ one)
  | mul _ _ _ _ a b => rw [mul_assoc]; exact a _ (b _ one)

private lemma mul_span {g : Set R}
    (h : ∀ y ∈ g, x*y ∈ Submodule.span A g) :
    ∀ y ∈ Submodule.span A g, x*y ∈ Submodule.span A g := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem => exact h _ ‹_›
  | zero => simp
  | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
  | smul c _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ c a

end Chain

variable (p : Nat.Primes) (hp : (p:R)=0)
include hp in
private lemma unit (n : ℕ) (pos : 0 < n) (lt : n < p.val) : IsUnit (n:R) := by
  have h := p.2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos lt)
  have := congrArg (Int.cast (R := R)) (Nat.gcd_eq_gcd_ab p n)
  exact isUnit_iff_exists_inv.mpr ⟨_, by simpa [h.gcd_eq_one,hp] using this.symm⟩

include hp in
/-- Invariance under infinitesimal translation in x leaves only constants (including x^p). -/
theorem horizontal (A : Subring R) (ha : ∀ y ∈ A, s.t y = s.i y)
    (hx : s.Der x 1) (hm : x^p.val ∈ A)
    (hy : y ∈ Subring.closure ((A:Set R) ∪ {x})) (ht : s.t y = s.i y) : y ∈ A := by
  let b (n : ℕ) := x^n
  have pp := p.2.pos
  have h1 : (1:R) ∈ V A b (p.val-1) := Submodule.subset_span ⟨0,Nat.zero_le _,pow_zero _⟩
  have m : y ∈ V A b (p.val-1) := by
    refine span A _ _ h1 ?_ hy
    intro z ez; rw [show z=x from ez]
    apply mul_span
    rintro _ ⟨n,hn,rfl⟩
    change n ≤ _ at hn
    change x*b n ∈ V A b _
    by_cases e : n+1=p.val
    · change x*x^n ∈ _
      rw [← pow_succ',e]
      simpa [Subring.smul_def] using (V A b _).smul_mem ⟨_,hm⟩ h1
    · exact Submodule.subset_span ⟨n+1,show n+1 ≤ p.val-1 by omega,pow_succ' ..⟩
  obtain ⟨_,_,d,h⟩ := chain s A ha b (pow_zero _) (p.val-1) (by
    intro n hn
    refine ⟨⟨(n+1:ℕ),natCast_mem A _⟩,unit p hp _ (by omega) (by omega),?_⟩
    change s.Der _ (((n+1:ℕ):R)*x^n)
    simpa only [mul_one] using hx.pow n) _ m
  exact (h 0 (by rw [zero_smul,d.eq_zero ht])).2

private def digit (j : ℕ → R) (n : ℕ) : R :=
  if _ : n = 0 then 1
  else (j 0)^(n%p.val) * digit (fun i => j (i+1)) (n/p.val)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) p.2.one_lt

variable (j : ℕ → R)

@[simp] private lemma digit_zero : digit p j 0 = 1 := by rw [digit,_root_.dite_eq_left rfl]

private lemma digit_cons (r m : ℕ) (hr : r < p.val) :
    digit p j (r+p.val*m) = (j 0)^r * digit p (fun i => j (i+1)) m := by
  rw [digit]; split
  · rename_i h
    simp [p.2.ne_zero] at h
    simp [h]
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ p.2.pos,Nat.div_eq_of_lt hr,zero_add]

private lemma digits (n : ℕ) : ∃ r m, r < p.val ∧ n = r + p.val*m :=
  ⟨_,_,Nat.mod_lt _ p.2.pos,(Nat.mod_add_div ..).symm⟩

private lemma mul_digit (hj : ∀ i, (j i)^p.val = 0) (i n : ℕ) :
    j i * digit p j n = 0 ∨ ∃ m, j i * digit p j n = digit p j m := by
  induction i generalizing j n with
  | zero =>
    obtain ⟨r,m,hr,rfl⟩ := digits p n
    rw [digit_cons p j _ _ hr,← mul_assoc,← pow_succ']
    rcases Nat.eq_or_lt_of_le hr with e|h
    · left; rw [show r+1=_ from e,hj,zero_mul]
    · exact .inr ⟨_,(digit_cons p j _ _ h).symm⟩
  | succ i ih =>
    obtain ⟨r,m,hr,rfl⟩ := digits p n
    rw [digit_cons p j _ _ hr,mul_left_comm]
    rcases ih (fun i => j (i+1)) (fun _ => hj _) m with e|⟨k,e⟩
    · left; rw [e,mul_zero]
    · rw [e]; exact .inr ⟨_,(digit_cons p j _ _ hr).symm⟩

variable (w : ℕ → R)

private lemma digit_der (hj : ∀ i, (j i)^p.val = 0)
    (hw : ∀ i, w (i+1) = w i * (j i)^(p.val-1))
    (hd : ∀ i, s.Der (j i) (w i))
    (n : ℕ) :
    ∃ a : ℕ, 0 < a ∧ a < p.val ∧
      s.Der (digit p j (n+1)) (a * w 0 * digit p j n) := by
  have pp := p.2.one_lt
  induction n using Nat.strong_induction_on generalizing j w with
  | h n ih =>
    let k := fun i => j (i+1)
    have rec' (m) (h : m < n) := ih m h k (fun i => w (i+1)) (fun _ => hj _) (fun _ => hw _) (fun _ => hd _)
    obtain ⟨r,m,hr,rfl⟩ := digits p n
    rw [digit_cons p j _ _ hr]
    have lt : m ≤ p.val*m := Nat.le_mul_of_pos_left _ p.2.pos
    by_cases e : r+1 = p.val
    · obtain ⟨a,ha,hb,d⟩ := rec' m (by omega)
      rw [hw] at d
      refine ⟨a,ha,hb,?_⟩
      rw [show r+p.val*m+1 = 0+p.val*(m+1) by rw [Nat.mul_add,Nat.mul_one]; omega,
        digit_cons p j _ _ p.2.pos,pow_zero,one_mul,show r=p.val-1 by omega,
        ← mul_assoc, mul_assoc (a:R) (w 0)]
      exact d
    have hi : r+1 < p.val := by omega
    refine ⟨r+1,by omega,hi,?_⟩
    rw [show _ + p.val*m+1 = r+1+p.val*m by omega,digit_cons p j _ _ hi,← mul_assoc]
    cases m with
    | zero =>
      rw [digit_zero,mul_one,mul_one]
      exact (hd 0).pow r
    | succ m =>
      obtain ⟨a,_,_,d⟩ := rec' m (by omega)
      convert ((hd 0).pow r).mul d using 1
      symm; apply add_eq_left.mpr
      have z : j 0 * w (0+1) = 0 := by
        rw [hw, mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega), hj,mul_zero]
      rw [pow_succ,mul_assoc,← mul_assoc (j 0),mul_left_comm (j 0),z]
      simp

include hp in
/-- Invariance under a divided-power infinitesimal translation. -/
theorem vertical (A : Subring R) (ha : ∀ y ∈ A, s.t y = s.i y)
    (hj : ∀ i, (j i)^p.val = 0)
    (h0 : w 0 = 1)
    (hw : ∀ i, w (i+1) = w i * (j i)^(p.val-1))
    (hd : ∀ i, s.Der (j i) (w i))
    (hy : y ∈ Subring.closure ((A:Set R) ∪ Set.range j)) (ht : s.t y = s.i y) : y ∈ A := by
  let b := digit p j
  have m : y ∈ Submodule.span A (Set.range b) := by
    refine span A _ _ (Submodule.subset_span ⟨0,digit_zero ..⟩) ?_ hy
    rintro _ ⟨i,rfl⟩
    apply mul_span
    rintro _ ⟨n,rfl⟩
    rcases mul_digit p j hj i n with e|⟨k,e⟩
    · rw [e]; exact zero_mem _
    · exact Submodule.subset_span ⟨k,e.symm⟩
  obtain ⟨n,m⟩ : ∃ n, y ∈ V A b n := by
    clear ht hy
    have mono : Monotone (V A b) := fun _ _ h =>
      Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h))
    induction m using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨n,rfl⟩ := h
      exact ⟨n,Submodule.subset_span ⟨n,Set.mem_Iic.mpr le_rfl,rfl⟩⟩
    | zero => exact ⟨0,zero_mem _⟩
    | add _ _ _ _ a b =>
      obtain ⟨m,a⟩ := a
      obtain ⟨n,b⟩ := b
      exact ⟨_,add_mem (mono (le_max_left m n) a) (mono (le_max_right m n) b)⟩
    | smul c _ _ a =>
      obtain ⟨n,a⟩ := a
      exact ⟨n,Submodule.smul_mem _ c a⟩
  obtain ⟨_,_,d,h⟩ := chain s A ha b (digit_zero ..) n (by
    intro i _
    obtain ⟨a,h,h',d⟩ := digit_der p j w hj hw hd i
    rw [h0,mul_one] at d
    exact ⟨⟨a,natCast_mem A a⟩,unit p hp a h h',d⟩) _ m
  exact (h 0 (by rw [zero_smul,d.eq_zero ht])).2

end Shift
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal
