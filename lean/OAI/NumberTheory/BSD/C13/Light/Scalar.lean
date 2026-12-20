module
public import OAI.NumberTheory.BSD.C13.Frame.Defs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD

def WideMono (J : Scope) (f : Width → ℝ) : Prop :=
  ∀ ⦃x p⦄, GoodWidthIn J x → EStep J p → f x ≤ f (x + p)

def WideConvex (J : Scope) (f : Width → ℝ) : Prop :=
  ∀ ⦃x p⦄, GoodWidthIn J x → EStep J p → 2 * f (x + p) ≤ f x + f (x + p + p)

variable {J : Scope}

namespace Split

variable (S : Split J)

def Blind (f : Width → ℝ) : Prop :=
  ∀ ⦃x y⦄, GoodWidthIn J x → GoodWidthIn J y → S.mm x = S.mm y → f x = f y

def SepTwo (b : Axis → ℚ) (d : (Axis → ℚ) → ℝ) : Prop :=
  ∀ ⦃a⦄, S.Positive (a - b) → ∀ i ∈ S.m,
    2 * d (a + Pi.single i 2) = d a + d (a + Pi.single i 2 + Pi.single i 2)

def charge (d : Width → ℝ) (x p : Width) : ℝ :=
  d (S.mm x + S.uu p) - d (S.mm x)

end Split

variable {f g : Width → ℝ}

theorem WideMono.add (hf : WideMono J f) (hg : WideMono J g) : WideMono J (fun x => f x + g x) :=
  fun _ _ h k => add_le_add (hf h k) (hg h k)

theorem WideConvex.add (hf : WideConvex J f) (hg : WideConvex J g) :
    WideConvex J (fun x => f x + g x) := by
  intro x p h k
  rw [mul_add, add_add_add_comm]
  exact add_le_add (hf h k) (hg h k)

namespace Split

variable {S : Split J}

theorem Blind.add (hf : S.Blind f) (hg : S.Blind g) : S.Blind (fun x => f x + g x) := by
  intro x y hx hy h
  simp only [hf hx hy h, hg hx hy h]

theorem Blind.sub (hf : S.Blind f) (hg : S.Blind g) : S.Blind (fun x => f x - g x) := by
  intro x y hx hy h
  simp only [hf hx hy h, hg hx hy h]

variable {b : Axis → ℚ}

private theorem Positive.add_single_aux {i : Axis} {a : Axis → ℚ} {c : ℚ}
    (ha : S.Positive a) (hc : 0 ≤ c) : S.Positive (a + Pi.single i c) := by
  intro j hj
  apply add_pos_of_pos_of_nonneg (ha j hj)
  by_cases h : j = i
  · subst j; simpa
  · simp [h]

theorem positive_bump {a : Axis → ℚ} (ha : S.Positive (a - b)) (i : Axis) :
    S.Positive (a + Pi.single i 2 - b) := by
  rw [add_sub_right_comm]
  exact ha.add_single_aux (by positivity)

variable {d e : (Axis → ℚ) → ℝ}

theorem SepTwo.congr (hd : S.SepTwo b d) (h : ∀ ⦃a⦄, S.Positive (a - b) → d a = e a) :
    S.SepTwo b e := by
  intro a ha i hi
  have h' := positive_bump ha i
  rw [← h ha, ← h h', ← h (positive_bump h' i)]
  exact hd ha i hi

theorem SepTwo.add (hd : S.SepTwo b d) (he : S.SepTwo b e) :
    S.SepTwo b (fun x => d x + e x) := by
  intro a ha i hi
  rw [mul_add, hd ha i hi, he ha i hi, add_add_add_comm]

theorem SepTwo.sub (hd : S.SepTwo b d) (he : S.SepTwo b e) :
    S.SepTwo b (fun x => d x - e x) := by
  intro a ha i hi
  rw [mul_sub, hd ha i hi, he ha i hi, add_sub_add_comm]

theorem SepTwo.sum {ι : Type*} {s : Finset ι} {D : ι → (Axis → ℚ) → ℝ}
    (h : ∀ i ∈ s, S.SepTwo b (D i)) :
    S.SepTwo b (fun a => ∑ i ∈ s, D i a) := by
  intro a ha i hi
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj => h j hj ha i hi

end Split

end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.C13

/-- Secant estimate along a discrete convex ray. -/
theorem convex_ray (f : ℕ → ℝ) (hc : ∀ n, 2 * f (n + 1) ≤ f n + f (n + 1 + 1))
    (n : ℕ) : n * (f 1 - f 0) ≤ f n - f 0 := by
  have hm : Monotone (fun n => f (n + 1) - f n) :=
    monotone_nat_of_le_succ fun n => by linarith only [hc n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    apply (add_le_add ih (hm (Nat.zero_le n))).trans
    rw [add_comm, sub_add_sub_cancel]

theorem secular_le {a b c : ℝ} (h : ∀ n : ℕ, 0 < n → n * (a - b) ≤ c) : a ≤ b := by
  by_contra! hab
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / (a - b)))
  obtain ⟨hn0, hn⟩ := max_lt_iff.mp hn
  exact ((div_lt_iff₀ (sub_pos.mpr hab)).mp hn).not_ge (h n (by exact_mod_cast hn0))

end OAI.NumberTheory.BSD.C13
