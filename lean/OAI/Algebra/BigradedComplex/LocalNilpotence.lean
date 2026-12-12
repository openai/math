import OAI.Algebra.BigradedComplex.DGAlgebra

/-!
For a ring element with locally nilpotent adjoint action, left annihilation implies annihilation on
the right by a power. In particular such idempotents are central. We also study ordered products of
commuting families and their inverses.
-/

namespace OAI.Algebra.BigradedComplex

noncomputable section
section

variable {U V : Type*} [AddCommGroup U] [AddCommGroup V]

def LocallyNilpotent (f : Module.End ℤ U) : Prop :=
  ∀ x : U, ∃ n : ℕ, (f ^ n) x = 0

namespace LocallyNilpotent
variable {f g : Module.End ℤ U}

theorem zero : LocallyNilpotent (0 : Module.End ℤ U) :=
  fun x => ⟨1, by simp⟩

/-- Multiply by an arbitrary commuting factor. -/
theorem mul_left (hg : LocallyNilpotent g) (p : Commute f g) :
    LocallyNilpotent (f*g) := by
  intro x
  obtain ⟨n, hn⟩ := hg x
  exact ⟨n, by rw [p.mul_pow, Module.End.mul_apply, hn, map_zero]⟩

theorem neg (hf : LocallyNilpotent f) : LocallyNilpotent (-f) := by
  rw [← neg_one_mul]
  exact hf.mul_left (Commute.one_left f).neg_left

theorem pow_commutes_apply (p : Commute f g) (x : U) (n : ℕ) :
    (g ^ n) (f x) = f ((g ^ n) x) :=
  congrArg (fun h : Module.End ℤ U => h x) (p.pow_right n).symm.eq

theorem add_pow_apply_eq_zero (p : Commute f g)
    (n m : ℕ) (x : U) (hf : (f ^ n) x = 0) (hg : (g ^ m) x = 0) :
    ((f + g)^(n+m)) x = 0 := by
  induction n generalizing m x with
  | zero => rw [pow_zero, Module.End.one_apply] at hf; rw [hf, map_zero]
  | succ n ih =>
    induction m generalizing x with
    | zero => rw [pow_zero, Module.End.one_apply] at hg; rw [hg, map_zero]
    | succ m ih' =>
      rw [Nat.add_succ, pow_succ, Module.End.mul_apply, LinearMap.add_apply,
        map_add, ih' (g x), add_zero]
      · rw [Nat.succ_add, ← Nat.add_succ]
        rw [pow_succ] at hf
        exact ih _ _ hf ((pow_commutes_apply p _ _).trans (by rw [hg, map_zero]))
      · rw [pow_commutes_apply p.symm, hf, map_zero]
      · rw [pow_succ] at hg
        exact hg

theorem add (hf : LocallyNilpotent f) (hg : LocallyNilpotent g) (p : Commute f g) :
    LocallyNilpotent (f+g) := by
  intro x
  obtain ⟨n, hn⟩ := hf x
  obtain ⟨m, hm⟩ := hg x
  exact ⟨_, add_pow_apply_eq_zero p n m x hn hm⟩

theorem sub (hf : LocallyNilpotent f) (hg : LocallyNilpotent g) (p : Commute f g) :
    LocallyNilpotent (f-g) := sub_eq_add_neg f g ▸ hf.add hg.neg p.neg_right

/-- Closure under intertwined quotients. -/
theorem quotient {t : Module.End ℤ V} (p : U →ₗ[ℤ] V)
    (e : ∀ x, p (f x) = t (p x))
    (h : Function.Surjective p)
    (hf : LocallyNilpotent f) :
    LocallyNilpotent t := by
  intro y
  obtain ⟨x, rfl⟩ := h y
  obtain ⟨n, hn⟩ := hf x
  have h₁ : (t^n) (p x) = p ((f^n) x) := by
    clear hn
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, ih,
          ← e, Module.End.mul_apply]
  exact ⟨n, h₁.trans (by rw [hn, map_zero])⟩

end LocallyNilpotent
end

variable {R : Type*} [Ring R]

def ad (a : R) : Module.End ℤ R :=
  LinearMap.mulLeft ℤ a - LinearMap.mulRight ℤ a

theorem ad_apply (a x : R) : ad a x = a*x - x*a := rfl

/-- Locally nilpotent adjoint action. -/
def AdLocallyNilpotent (a : R) := LocallyNilpotent (ad a)

theorem ad_add (a b : R) : ad (a+b) = ad a + ad b := by
  apply LinearMap.ext
  intro x
  rw [ad_apply, add_mul, mul_add, add_sub_add_comm, LinearMap.add_apply,
    ad_apply, ad_apply]

theorem ad_neg (a : R) : ad (-a) = - ad a := by
  apply LinearMap.ext
  intro x
  rw [ad_apply, neg_mul, mul_neg, LinearMap.neg_apply, ad_apply, neg_sub]
  rw [sub_neg_eq_add, add_comm, sub_eq_add_neg]

theorem ad_sub (a b : R) : ad (a-b) = ad a - ad b := by
  rw [sub_eq_add_neg, ad_add, ad_neg, sub_eq_add_neg]

namespace AdLocallyNilpotent
variable {a b : R}
open LinearMap (mulLeft mulRight)
local notation "L" => mulLeft ℤ
local notation "J" => mulRight ℤ

private theorem commute_mulLeft (h : Commute a b) :
    Commute (L a) (L b) := by
  exact LinearMap.ext fun x =>
    show a*(b*x) = b*(a*x) from by rw [← mul_assoc, h.eq, mul_assoc]

private theorem commute_mulRight (h : Commute a b) :
    Commute (J a) (J b) :=
  LinearMap.ext fun x =>
    show x*b*a = x*a*b from by rw [mul_assoc, ← h.eq, mul_assoc]

private theorem commute_mulLeft_mulRight (a b : R) :
    Commute (L a) (J b) :=
  LinearMap.ext fun x => (mul_assoc a x b).symm

private theorem commute_mulLeft_ad (h : Commute a b) :
    Commute (L a) (ad b) :=
  (commute_mulLeft h).sub_right (commute_mulLeft_mulRight _ _)

private theorem commute_mulRight_ad (h : Commute a b) :
    Commute (J a) (ad b) :=
  (commute_mulLeft_mulRight _ _).symm.sub_right (commute_mulRight h)

theorem commute_ad (h : Commute a b) :
    Commute (ad a) (ad b) :=
  (commute_mulLeft_ad h).sub_left (commute_mulRight_ad h)

theorem add (ha : AdLocallyNilpotent a) (hb : AdLocallyNilpotent b) (h : Commute a b) :
    AdLocallyNilpotent (a+b) := by
  rw [AdLocallyNilpotent, ad_add]
  exact LocallyNilpotent.add ha hb (commute_ad h)

theorem sub (ha : AdLocallyNilpotent a) (hb : AdLocallyNilpotent b) (h : Commute a b) :
    AdLocallyNilpotent (a-b) := by
  rw [AdLocallyNilpotent, ad_sub]
  exact LocallyNilpotent.sub ha hb (commute_ad h)

theorem mul (ha : AdLocallyNilpotent a) (hb : AdLocallyNilpotent b) (h : Commute a b) :
    AdLocallyNilpotent (a*b) := by
  have eq : ad (a*b) = (L a) * ad b + (J b) * ad a :=
    LinearMap.ext fun x => show a*b*x - x*(a*b) = a*(b*x-x*b) + (a*x-x*a)*b
      from by
        simp only [mul_sub, sub_mul, mul_assoc]
        exact (sub_add_sub_cancel ..).symm
  rw [AdLocallyNilpotent, eq]
  have hm : Commute (L a * ad b) (J b * ad a) :=
    ((commute_mulLeft_mulRight _ _).mul_right (commute_mulLeft_ad (Commute.refl a))).mul_left
      ((commute_mulRight_ad (Commute.refl b)).symm.mul_right (commute_ad h.symm))
  exact LocallyNilpotent.add (LocallyNilpotent.mul_left hb (commute_mulLeft_ad h))
    (LocallyNilpotent.mul_left ha (commute_mulRight_ad h.symm)) hm

theorem of_central (h : ∀ x, Commute a x) : AdLocallyNilpotent a := by
  have e : ad a = 0 :=
    LinearMap.ext fun x => (ad_apply a x).trans (sub_eq_zero.mpr (h x).eq)
  rw [AdLocallyNilpotent, e]
  exact LocallyNilpotent.zero

theorem one (R : Type*) [Ring R]  : AdLocallyNilpotent (1 : R) :=
  of_central Commute.one_left

theorem scalar {K : Type*} [CommSemiring K] [_root_.Algebra K R] (k : K) :
    AdLocallyNilpotent ((algebraMap K R) k) :=
  of_central (Algebra.commutes k)

theorem smul {K : Type*} [CommSemiring K] [_root_.Algebra K R] (k : K) (h : AdLocallyNilpotent a) :
    AdLocallyNilpotent (k • a) := by
  rw [Algebra.smul_def]
  exact (scalar k).mul h (Algebra.commutes k a)

theorem inv (a : Rˣ) (h : AdLocallyNilpotent a.val) :
    AdLocallyNilpotent a.inv := by
  have e : ad a.inv = -(L a.inv * (J a.inv * ad a.val)) :=
    LinearMap.ext fun x =>
      show a.inv*x - x*a.inv = -(a.inv*((a.val*x-x*a.val)*a.inv))
      from by
        rw [sub_mul, mul_sub, neg_sub, mul_assoc a.val, mul_assoc x,
          a.val_inv, mul_one, ← mul_assoc a.inv a.val, a.inv_val, one_mul]
  rw [AdLocallyNilpotent, e]
  refine LocallyNilpotent.neg ((LocallyNilpotent.mul_left h (commute_mulRight_ad
          (Units.commute_coe_inv a).symm)).mul_left ?_)
  exact (commute_mulLeft_mulRight _ _).mul_right (commute_mulLeft_ad (Units.commute_coe_inv a).symm)

theorem exists_right_annihilating_pow (h : AdLocallyNilpotent a) (x : R) (hx : a*x = 0) :
    ∃ n : ℕ, x*a^n = 0 := by
  obtain ⟨n, hn⟩ := h x
  refine ⟨n, ?_⟩
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hn
    rw [hn, zero_mul]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ad_apply, hx, zero_sub,
      map_neg, neg_eq_zero] at hn
    rw [pow_succ', ← mul_assoc]
    exact ih (x*a) (by rw [← mul_assoc, hx, zero_mul]) hn

private theorem mul_eq_zero_of_idempotent (h : AdLocallyNilpotent a) (e : a*a = a)
    (x : R) (hx : a*x = 0) :
    x*a = 0 := by
  obtain ⟨n, hn⟩ := h.exists_right_annihilating_pow x hx
  have en : a^n * a = a := by
    clear hn
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih => rw [pow_succ, mul_assoc, e, ih]
  calc
    x*a = x*a^n*a := by rw [mul_assoc, en]
    _ = 0 := by rw [hn, zero_mul]

theorem central_of_idempotent (h : AdLocallyNilpotent a) (e : a*a = a) :
    ∀ x, Commute a x := by
  have h₁ : AdLocallyNilpotent (1-a) := (one R).sub h (Commute.one_left a)
  have e₁ : (1-a)*(1-a) = 1-a :=
    by rw [sub_mul, one_mul, mul_sub, mul_one, e, sub_self, sub_zero]
  intro x
  have l := h₁.mul_eq_zero_of_idempotent e₁ (a*x) (by rw [
    ← mul_assoc, sub_mul, one_mul, e, sub_self, zero_mul])
  have r := h.mul_eq_zero_of_idempotent e (x - a*x) (by rw [
    mul_sub, ← mul_assoc, e, sub_self])
  rw [mul_sub, mul_one, sub_eq_zero] at l
  rw [sub_mul, sub_eq_zero] at r
  exact l.trans r.symm

end AdLocallyNilpotent

end

end OAI.Algebra.BigradedComplex

/-! ## Ordered products and inverses -/

namespace OAI

noncomputable section
namespace Algebra.BigradedComplex.OrderedProduct

section
variable {ι κ R S : Type*} [Monoid R] [Monoid S]

/-- Product in list order. -/
def word (l : List ι) (f : ι → R) := (l.map f).prod

@[simp] theorem word_nil (f : ι → R) : word [] f = 1 := rfl

@[simp] theorem word_cons (x : ι) (l) (f : ι → R) :
    word (x::l) f = f x * word l f :=
  List.prod_cons

@[simp] theorem word_singleton (x : ι) (f : ι → R) :
    word [x] f = f x := by simp

@[simp] theorem word_append (l m : List ι) (f : ι → R) :
    word (l ++ m) f = word l f * word m f :=
  by simp [word]

theorem word_map {m : Type*} [FunLike m R S] [MonoidHomClass m R S]
    (φ : m) (l : List ι) (f : ι → R) :
    φ (word l f) = word l (fun i => φ (f i)) :=
  (List.prod_map_hom l f φ).symm

theorem word_reindex (l : List ι) (u : ι → κ) (f : κ → R) :
    word (l.map u) f = word l (fun i => f (u i)) := by
  unfold word
  rw [List.map_map, Function.comp_def]

theorem word_flatMap (l : List ι) (m : ι → List κ) (f : κ → R) :
    word (l.flatMap m) f = word l (fun x => word (m x) f) := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

theorem word_induction {P : R → Prop} (one : P 1)
    {f : ι → R} (mul : ∀ {a b}, P a → P b → P (a*b))
    (h : ∀ i, P (f i)) (l) :
    P (word l f) := by
  induction l with
  | nil => exact one
  | cons i l ih => rw [word_cons]; exact mul (h i) ih

theorem word_unit {f : ι → R}
    (h : ∀ i, IsUnit (f i)) (l) :
    IsUnit (word l f) :=
  word_induction isUnit_one IsUnit.mul h l

theorem comm_word {a : R} {f : ι → R}
    (h : ∀ i, Commute a (f i)) (l) :
    Commute a (word l f) :=
  word_induction (Commute.one_right a) Commute.mul_right h l

theorem comm_words {f : ι → R} {g : κ → R}
    (h : ∀ i j, Commute (f i) (g j)) (l m) :
    Commute (word l f) (word m g) :=
  (comm_word (fun i => (comm_word (h i) m).symm) l).symm

theorem word_induction_of_commute {P : R → Prop} (one : P 1)
    {f : ι → R} (c : ∀ i j, Commute (f i) (f j))
    (mul : ∀ {a b}, P a → P b → Commute a b → P (a*b))
    (h : ∀ i, P (f i)) (l) :
    P (word l f) := by
  induction l with
  | nil => exact one
  | cons x l ih =>
    rw [word_cons]
    exact mul (h x) ih (comm_word (c x) l)

theorem word_congr (l) {f g : ι → R}
    (h : ∀ i ∈ l, f i = g i) :
    word l f = word l g :=
  congrArg List.prod (List.map_congr_left h)

theorem word_perm (f : ι → R) {l m : List ι} (c : ∀ i j, Commute (f i) (f j))
    (p : l.Perm m) :
    word l f = word m f := by
  apply (p.map f).prod_eq'
  rw [List.pairwise_map]
  induction l generalizing m with
  | nil => exact List.Pairwise.nil
  | cons i l ih =>
    exact List.Pairwise.cons (fun j _ => c i j) (ih (List.Perm.refl l))

theorem word_mul (l : List ι) (f g : ι → R)
    (c : ∀ i j, Commute (f i) (g j)) :
    word l (fun i => f i * g i) = word l f * word l g := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h := (comm_word (fun i => (c i x).symm) l).eq
    rw [word_cons, ih, word_cons, word_cons, mul_assoc, ← mul_assoc (g x),
      h, mul_assoc, mul_assoc]

theorem word_pow (l : List ι) (f : ι → R)
    (c : ∀ i j, Commute (f i) (f j)) (n : ℕ) :
    word l (fun i => f i ^ n) = word l f ^ n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [word_cons, ih, word_cons, (comm_word (c x) l).mul_pow n]

end

variable {ι R : Type*} [Ring R]
open Ring (inverse inverse_mul_cancel mul_inverse_cancel inverse_unit)

theorem comm_inverse {a b : R} (u : IsUnit b)
    (h : Commute a b) :
    Commute a (inverse b) := by
  obtain ⟨b, rfl⟩ := u
  rw [inverse_unit]
  exact h.units_inv_right

theorem adLocallyNilpotent_inverse {a : R}
    (h : AdLocallyNilpotent a) (u : IsUnit a) :
    AdLocallyNilpotent (inverse a) := by
  obtain ⟨a, rfl⟩ := u
  rw [inverse_unit]
  exact AdLocallyNilpotent.inv a h

theorem map_inverse_unit {S F : Type*} [Ring S]
    [FunLike F R S] [MonoidHomClass F R S] (f : F)
    {a : R} (u : IsUnit a) :
    f (inverse a) = inverse (f a) := by
  calc
    _ = _ * (f a * inverse (f a)) := by
      rw [mul_inverse_cancel (f a) (u.map f), mul_one]
    _ = _ := by
      rw [← mul_assoc, ← map_mul, inverse_mul_cancel a u, map_one, one_mul]

end Algebra.BigradedComplex.OrderedProduct
end

end OAI
