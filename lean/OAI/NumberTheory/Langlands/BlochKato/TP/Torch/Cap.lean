module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Speck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Grid

/-!
# Slack coefficient budgets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter MPoly MvPolynomial

/-- Local allowance for absolute values of coefficients. -/
def cap (n : ℕ) (p : Pin) (ε : ℝ) (x : PinPoint) :=
  Real.exp (n.factorial * (p x + ε * speck x))

lemma cap_pos (n p ε x) : 0 < cap n p ε x := Real.exp_pos _

variable {n : ℕ} {p q : Pin} {ε δ : ℝ} {x : PinPoint}

lemma cap_le (h : p x + ε * speck x ≤ q x + δ * speck x) :
    cap n p ε x ≤ cap n q δ x :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (fac_pos _).le)

lemma cap_mono (hp : p ≤ q) (h : ε ≤ δ) : cap n p ε x ≤ cap n q δ x :=
  cap_le (add_le_add (hp _) (mul_le_mul_of_nonneg_right h (speck_pos _).le))

lemma cap_zero : cap n 0 0 x = 1 := by simp [cap]

lemma cap_mul : cap n p ε x * cap n q δ x = cap n (p+q) (ε+δ) x := by
  unfold cap
  rw [← Real.exp_add, Voice.add_apply]
  congr 1
  ring

lemma cap_neg : cap n (-p) (-ε) x = (cap n p ε x)⁻¹ := by
  unfold cap
  rw [← Real.exp_neg, Voice.neg_apply]
  congr 1
  ring

lemma cap_raise (hx : x.rational = noon) :
    Real.exp (n.factorial * (δ-ε)) * cap n p ε x = cap n p δ x := by
  unfold cap
  rw [speck_arch hx, ← Real.exp_add]
  congr 1
  ring

lemma cap_add_le {a b : K} (ha : x.abv a ≤ cap n p ε x) (hb : x.abv b ≤ cap n p ε x)
    (h : ε ≤ δ) (hn : 2 ≤ Real.exp (n.factorial * (δ-ε))) :
    x.abv (a+b) ≤ cap n p δ x := by
  by_cases hx : x.rational = noon
  · refine (x.abv.add_le _ _).trans ((add_le_add ha hb).trans ?_)
    rw [← two_mul, ← cap_raise (ε := ε) (δ := δ) hx]
    exact mul_le_mul_of_nonneg_right hn (cap_pos ..).le
  · exact (finite_nonarch hx _ _).trans ((max_le ha hb).trans (cap_mono le_rfl h))

lemma exp_late (h : 0 < δ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ Real.exp (n.factorial * δ) :=
  ((Real.tendsto_exp_atTop.comp (fac_grows.atTop_mul_const h)).eventually
    (eventually_ge_atTop C))

lemma finite_sum_le (hx : x.rational ≠ noon) {ι : Type*} (s : Finset ι) (f : ι → K)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ i ∈ s, x.abv (f i) ≤ C) :
    x.abv (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (finite_nonarch hx _ _).trans (max_le (h _ (Finset.mem_insert_self ..))
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj))))


lemma cap_sum_le {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, x.abv (f i) ≤ cap n p ε x)
    (h : ε ≤ δ) (hn : s.card ≤ Real.exp (n.factorial * (δ-ε))) :
    x.abv (∑ i ∈ s, f i) ≤ cap n p δ x := by
  by_cases hx : x.rational = noon
  · refine (x.abv.sum_le _ _).trans ((Finset.sum_le_sum hf).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← cap_raise (ε := ε) (δ := δ) hx]
    exact mul_le_mul_of_nonneg_right hn (cap_pos ..).le
  · exact (finite_sum_le hx s f (cap_pos ..).le hf).trans (cap_mono le_rfl h)

lemma cap_inf : cap n (p ⊓ q) ε x = min (cap n p ε x) (cap n q ε x) := by
  refine le_antisymm (le_min (cap_mono inf_le_left le_rfl) (cap_mono inf_le_right le_rfl)) ?_
  unfold cap
  rw [Voice.inf_apply]
  rcases min_choice (p x) (q x) with h|h
  · rw [h]; exact min_le_left ..
  · rw [h]; exact min_le_right ..

variable {μ : Type}

/-- Local boundedness for all coefficients. -/
def boundAt (n : ℕ) (p : Pin) (ε : ℝ) (f : Poly μ) : Prop :=
  ∀ x : PinPoint, ∀ e, x.abv (f.coeff e) ≤ cap n p ε x

variable {f g : Poly μ}

lemma boundAt_zero : boundAt n p ε (0 : Poly μ) := by
  intro x e
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero]
  exact (cap_pos ..).le


lemma boundAt.neg (hf : boundAt n p ε f) : boundAt n p ε (-f) := by
  intro x e
  rw [coeff_neg, x.abv.map_neg]
  exact hf _ _

lemma boundAt.mono (hf : boundAt n p ε f) (hp : p ≤ q) (h : ε ≤ δ) :
    boundAt n q δ f := fun _ _ => (hf _ _).trans (cap_mono hp h)

lemma boundAt.meet (hf : boundAt n p ε f) (hg : boundAt n q ε f) :
    boundAt n (p ⊓ q) ε f := fun _ _ => (le_min (hf _ _) (hg _ _)).trans cap_inf.ge

lemma boundAt.add (hf : boundAt n p ε f) (hg : boundAt n p ε g)
    (h : ε ≤ δ) (hn : 2 ≤ Real.exp (n.factorial * (δ-ε))) : boundAt n p δ (f+g) := by
  intro x e
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact cap_add_le (hf _ _) (hg _ _) h hn

lemma boundAt_sum {ι : Type*} (s : Finset ι) (f : ι → Poly μ)
    (hf : ∀ i ∈ s, boundAt n p ε (f i))
    (h : ε ≤ δ) (hn : s.card ≤ Real.exp (n.factorial * (δ-ε))) :
    boundAt n p δ (∑ i ∈ s, f i) := by
  intro x e
  rw [coeff_sum]
  exact cap_sum_le _ _ (fun _ hi => hf _ hi _ _) h hn

lemma boundAt_monomial {a : K} (ha : ∀ x, x.abv a ≤ cap n p ε x) (e : μ →₀ ℕ) :
    boundAt n p ε (monomial e a) := by
  classical
  intro x d
  rw [coeff_monomial]
  split
  · exact ha x
  · rw [map_zero]; exact (cap_pos ..).le


lemma boundAt.monomial_mul (hf : boundAt n q δ f)
    {a : K} (ha : ∀ x, x.abv a ≤ cap n p ε x) (e : μ →₀ ℕ) :
    boundAt n (p+q) (ε+δ) (monomial e a * f) := by
  classical
  intro x d
  rw [coeff_monomial_mul']
  split
  · rw [map_mul, ← cap_mul]
    exact mul_le_mul (ha _) (hf _ _) (x.abv.nonneg _) (cap_pos ..).le
  · rw [map_zero]; exact (cap_pos ..).le

lemma boundAt.mul (hf : boundAt n p ε f) (hg : boundAt n q δ g)
    {s : ℝ} (h : ε+δ ≤ s)
    (hn : f.support.card ≤ Real.exp (n.factorial * (s-(ε+δ)))) :
    boundAt n (p+q) s (f*g) := by
  rw [f.as_sum, Finset.sum_mul]
  exact boundAt_sum _ _ (fun _ _ => hg.monomial_mul (fun x => hf x _) _) h hn

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
