module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Approx

/-! The ring of regular functions and its uniform closure property. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
open Fr
variable {p : ℕ} [Fact p.Prime] {Z : Type*}
local notation "A" => AinfC p
local notation "R" => FrameC p

namespace Match

variable {d : ℝ} {m : ℕ} {x y : FrameC p} {a b : AinfC p}

lemma exact_of (h : x - algebraMap A R a ∈ ideal p d) : Match d m x a :=
  ⟨0,by simpa using h⟩

lemma scalar (a : A) : Match d m (algebraMap A R a) a :=
  exact_of (by simp)

lemma congr (hx : Match d m x a) (e : y - x ∈ ideal p d) : Match d m y a := by
  obtain ⟨v,hv⟩ := hx
  exact ⟨v,by simpa only [sub_add_sub_cancel] using Submodule.add_mem _ e hv⟩

lemma adjust (hx : Match d m x a) (e : (p : A)^m ∣ a - b) : Match d m x b := by
  obtain ⟨v,hv⟩ := hx
  obtain ⟨w,hw⟩ := e
  exact ⟨w+v,by rwa [mul_add,← hw,← add_assoc,add_sub_cancel]⟩

lemma add (hx : Match d m x a) (hy : Match d m y b) : Match d m (x + y) (a + b) := by
  obtain ⟨v,hv⟩ := hx
  obtain ⟨w,hw⟩ := hy
  refine ⟨v+w,?_⟩
  rw [mul_add, add_add_add_comm, map_add, add_sub_add_comm]
  exact Submodule.add_mem _ hv hw

lemma neg (hx : Match d m x a) : Match d m (-x) (-a) := by
  simpa using hx.times (-1)

lemma sub (hx : Match d m x a) (hy : Match d m y b) : Match d m (x-y) (a-b) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

lemma mul (hx : Match d m x a) (hy : Match d m y b) : Match d m (x*y) (a*b) := by
  obtain ⟨v,hv⟩ := hx
  have e : x * y - algebraMap A R (a + (p : A)^m * v) * y ∈ ideal p d := by
    rw [← sub_mul]
    exact Ideal.mul_mem_right _ _ hv
  apply ((hy.times _).congr e).adjust
  exact ⟨v*b,by rw [add_mul,add_sub_cancel_left,mul_assoc]⟩

lemma pow (hx : Match d m x a) (n : ℕ) : Match d m (x ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using scalar (d := d) (m := m) (1 : A)
  | succ n ih => simpa only [pow_succ] using ih.mul hx

end Match

open Filter Polynomial

variable {e : ℕ → Z → AinfC p} {f g : Z → FrameC p}

lemma Root.earlier (h : Root e) {n n' : ℕ} (le : n ≤ n') (z) :
    e n z = e n' z ^ (p ^ (n'-n)) := by
  induction n', le using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [show k+1-n = k-n+1 by omega, pow_succ',pow_mul,h.pow]; exact ih

lemma Root.pull {Y : Type*} (h : Root e) (q : Y → Z) : Root (fun n => e n ∘ q) :=
  ⟨fun _ _ => h.pow _ _,fun _ _ => h.frob _ _⟩

namespace Regular

lemma pull {Y : Type*} (hf : Regular e f) (q : Y → Z) :
    Regular (fun n => e n ∘ q) (f ∘ q) := by
  intro d
  obtain ⟨k,hk⟩ := hf d
  refine ⟨k,fun m => ?_⟩
  obtain ⟨n,P,hP⟩ := hk m
  exact ⟨n,P,fun z => hP (q z)⟩

lemma integral (h : ∀ d m, ∃ (n : ℕ) (P : Polynomial A),
    ∀ z, Match d m (f z) (P.eval (e n z))) : Regular e f := by
  intro d; exact ⟨0,fun m => by simpa using h d m⟩

lemma polynomial (n : ℕ) (P : Polynomial A) :
    Regular e (fun z => algebraMap A R (P.eval (e n z))) :=
  integral (fun _ _ => ⟨n,P,fun _ => Match.scalar _⟩)

lemma root (n : ℕ) : Regular e (fun z => algebraMap A R (e n z)) := by
  simpa using polynomial (e := e) n X

lemma const (x : R) : Regular e (fun _ => x) := by
  intro d
  obtain ⟨k,a,h⟩ := (eventually_isInt x d).exists
  exact ⟨k, fun _ => ⟨0,C a,fun _ => Match.exact_of (by simpa using h)⟩⟩

lemma often (h : Root e) (hf : Regular e f) (d : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, ∃ P : Polynomial A,
      ∀ z, Match d m ((p : R)^k * f z) (P.eval (e n z)) := by
  obtain ⟨k,hk⟩ := hf d

  filter_upwards [eventually_ge_atTop k] with k' hk' m
  obtain ⟨n,P,hP⟩ := hk m
  filter_upwards [eventually_ge_atTop n] with n' hn'
  refine ⟨C ((p : A)^(k'-k)) * P.comp (X ^ (p^(n'-n))),fun z => ?_⟩
  rw [eval_mul,eval_C,eval_comp,eval_pow,eval_X,← h.earlier hn']
  simpa only [map_pow,map_natCast,← mul_assoc,← pow_add,Nat.sub_add_cancel hk']
    using (hP z).times ((p : A)^(k'-k))

lemma eventually_int (hf : Regular e f) (d : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ z, IsInt d ((p : R)^k * f z) := by
  obtain ⟨k,hk⟩ := hf d
  obtain ⟨n,P,hP⟩ := hk 0
  filter_upwards [eventually_ge_atTop k] with k' hk' z
  rw [← Nat.sub_add_cancel hk',pow_add,mul_assoc]
  exact ((isInt_natCast _).pow _).mul (hP z).int

lemma add (h : Root e) (hf : Regular e f) (hg : Regular e g) :
    Regular e (fun z => f z + g z) := by
  intro d
  obtain ⟨k,hf',hg'⟩ := ((hf.often h d).and (hg.often h d)).exists
  refine ⟨k,fun m => ?_⟩
  obtain ⟨n,⟨P,hP⟩,⟨Q,hQ⟩⟩ := ((hf' m).and (hg' m)).exists
  exact ⟨n,P+Q,fun z => by rw [eval_add,mul_add]; exact (hP z).add (hQ z)⟩

lemma mul (h : Root e) (hf : Regular e f) (hg : Regular e g) :
    Regular e (fun z => f z * g z) := by
  intro d
  obtain ⟨k,hf',hg'⟩ := ((hf.often h d).and (hg.often h d)).exists
  refine ⟨k+k,fun m => ?_⟩
  obtain ⟨n,⟨P,hP⟩,⟨Q,hQ⟩⟩ := ((hf' m).and (hg' m)).exists
  exact ⟨n,P*Q,fun z => by rw [eval_mul,pow_add,mul_mul_mul_comm]; exact (hP z).mul (hQ z)⟩

lemma neg (hf : Regular e f) : Regular e (fun z => -f z) := by
  intro d
  obtain ⟨k,hk⟩ := hf d
  refine ⟨k,fun m => ?_⟩
  obtain ⟨n,P,hP⟩ := hk m
  exact ⟨n,-P,fun z => by rw [eval_neg,mul_neg]; exact (hP z).neg⟩

lemma sub (h : Root e) (hf : Regular e f) (hg : Regular e g) :
    Regular e (fun z => f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add h hg.neg

lemma close (h : ∀ d, ∃ g, Regular e g ∧ ∀ z, f z - g z ∈ ideal p d) :
    Regular e f := by
  intro d
  obtain ⟨g,hg,h⟩ := h d
  obtain ⟨k,hk⟩ := hg d
  refine ⟨k,fun m => ?_⟩
  obtain ⟨n,P,hP⟩ := hk m
  exact ⟨n,P,fun z => (hP z).congr (by rw [← mul_sub]; exact Ideal.mul_mem_left _ _ (h z))⟩

end Regular

def Root.ring (h : Root e) : Subring (Z → R) where
  carrier := {f | Regular e f}
  one_mem' := Regular.const 1
  zero_mem' := Regular.const 0
  add_mem' h₁ h₂ := Regular.add h h₁ h₂
  mul_mem' h₁ h₂ := Regular.mul h h₁ h₂
  neg_mem' h₁ := Regular.neg h₁

lemma Root.mem_ring (h : Root e) : f ∈ h.ring ↔ Regular e f := Iff.rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
