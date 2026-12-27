module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ScaledModerate

/-! # Scaled moderate growth -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {α β : Type*} {u T u' T' f g : α → ℝ}

theorem Moderate.scaled (h : Moderate u f) (T : α → ℝ) : ScaledModerate u T f := by
  refine Poly.of_le h fun i => ?_
  rw [abs_div]
  exact div_le_self (abs_nonneg _) ((one_le_scale _).trans (le_abs_self _))

theorem ExpLin.scaled (h : ExpLin u f) (T : α → ℝ) : ScaledModerate u T f := h.moderate.scaled _

theorem Poly.scaled (h : Poly u f) (T : α → ℝ) : ScaledModerate u T f := h.moderate.scaled _

theorem Lin.scaled (h : Lin u f) (T : α → ℝ) : ScaledModerate u T f := h.moderate.scaled _

theorem ScaledModerate.zero_iff :
    ScaledModerate u (fun _ => 0) f ↔ Moderate u f := by
  simp [ScaledModerate, Moderate]

theorem ScaledModerate.one_iff :
    ScaledModerate u (fun _ => 1) f ↔ Moderate u f := by
  simp [ScaledModerate, Moderate]

namespace ScaledModerate

theorem refl (u T : α → ℝ) : ScaledModerate u T u := (Moderate.refl u).scaled T

theorem const (u T : α → ℝ) (c : ℝ) : ScaledModerate u T (fun _ => c) :=
  (Moderate.const _ _).scaled _

theorem comp (h : ScaledModerate u T f) (r : β → α) :
    ScaledModerate (u ∘ r) (T ∘ r) (f ∘ r) := Poly.comp h r

theorem mono (h : ScaledModerate u T f)
    (hu : Poly u' u) (hT : Poly u' (fun i => scale (T i) / scale (T' i))) :
    ScaledModerate u' T' f := by
  refine ((hu.trans h).mul hT).congr fun i => ?_
  field_simp

theorem of_le (h : ScaledModerate u T f) (k : ∀ i, |g i| ≤ |f i|) :
    ScaledModerate u T g := by
  refine Poly.of_le' h fun i => ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ ell (g i) / scale (T i))]
  exact div_le_div_of_nonneg_right (ell_le_iff.mpr (k i)) (scale_pos _).le

theorem add (h : ScaledModerate u T f) (k : ScaledModerate u T g) :
    ScaledModerate u T (fun i => f i + g i) := by
  refine (Poly.add h k).of_le' fun i => ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ ell (f i + g i) / scale (T i)), ← add_div]
  exact div_le_div_of_nonneg_right (ell_add _ _) (scale_pos _).le

theorem mul (h : ScaledModerate u T f) (k : ScaledModerate u T g) :
    ScaledModerate u T (fun i => f i * g i) := by
  refine (Poly.add h k).of_le' fun i => ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ ell (f i * g i) / scale (T i)), ← add_div]
  exact div_le_div_of_nonneg_right (ell_mul _ _) (scale_pos _).le

theorem congr (h : ScaledModerate u T f) (k : ∀ i, f i = g i) : ScaledModerate u T g := funext k ▸ h

theorem of_le' (h : ScaledModerate u T f) (k : ∀ i, |g i| ≤ f i) : ScaledModerate u T g :=
  h.of_le fun i => (k i).trans (le_abs_self _)

theorem neg (h : ScaledModerate u T f) : ScaledModerate u T (fun i => -f i) := h.of_le (by simp)

theorem sub (h : ScaledModerate u T f) (k : ScaledModerate u T g) :
    ScaledModerate u T (fun i => f i - g i) := h.add k.neg

theorem abs (h : ScaledModerate u T f) : ScaledModerate u T (fun i => |f i|) := h.of_le (by simp)

theorem max (h : ScaledModerate u T f) (k : ScaledModerate u T g) :
    ScaledModerate u T (fun i => max (f i) (g i)) := by
  apply (h.abs.add k.abs).of_le'
  intro i; rcases max_choice (f i) (g i) with e|e <;> rw [e] <;> simp

theorem min (h : ScaledModerate u T f) (k : ScaledModerate u T g) :
    ScaledModerate u T (fun i => min (f i) (g i)) := by
  apply (h.abs.add k.abs).of_le'
  intro i; rcases min_choice (f i) (g i) with e|e <;> rw [e] <;> simp

theorem ite (p : α → Prop) [DecidablePred p] (h : ScaledModerate u T f) (k : ScaledModerate u T g) :
    ScaledModerate u T (fun i => if p i then f i else g i) := by
  apply (h.abs.add k.abs).of_le'; intro i; split <;> simp

theorem div_const (h : ScaledModerate u T f) (c : ℝ) : ScaledModerate u T (fun i => f i / c) :=
  h.mul (const _ _ _)

theorem pow (h : ScaledModerate u T f) (n : ℕ) : ScaledModerate u T (fun i => f i ^ n) := by
  induction n with
  | zero => simpa using const u T 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem bound (h : ScaledModerate u T f) :
    ∃ P : Growth, ∀ i, |f i| ≤ Real.exp (scale (T i) * P |u i|) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P, fun i => ?_⟩
  have hk := Real.exp_le_exp.mpr ((div_le_iff₀' (scale_pos _)).mp ((le_abs_self _).trans (hP i)))
  rw [exp_ell] at hk
  exact (le_add_of_nonneg_left zero_le_one).trans hk

theorem of_exp (h : Poly u (fun i => f i / scale (T i))) :
    ScaledModerate u T (fun i => Real.exp (f i)) := by
  refine ((Poly.const u 1).add h.abs).of_le' fun i => ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ ell (Real.exp (f i)) / scale (T i)),
      abs_div, abs_of_pos (scale_pos _)]
  calc
    _ ≤ (1 + |f i|) / scale (T i) :=
      div_le_div_of_nonneg_right (ell_exp _) (scale_pos _).le
    _ ≤ _ := by
      rw [add_div]
      exact add_le_add_left (div_le_self zero_le_one (one_le_scale _)) _

theorem scaled_exp (h : Poly u f) :
    ScaledModerate u T (fun i => Real.exp (scale (T i) * f i)) := by
  refine of_exp (h.congr fun i => ?_)
  rw [mul_div_cancel_left₀ _ (scale_pos _).ne']

theorem envelope (P : Growth) :
    ScaledModerate u T (fun i => Real.exp (scale (T i) * P |u i|)) :=
  scaled_exp ((Poly.refl u).abs.growth P)

theorem of_bound (P : Growth) (h : ∀ i, |f i| ≤ Real.exp (scale (T i) * P |u i|)) :
    ScaledModerate u T f := (envelope P).of_le' h

theorem sum {n : α → Type*} [∀ i, Fintype (n i)] (f : ∀ i, n i → ℝ)
    (hc : ScaledModerate u T (fun i => Fintype.card (n i)))
    (h : ScaledModerate (u ∘ Sigma.fst) (T ∘ Sigma.fst)
      (fun ij : (Σ i, n i) => f ij.1 ij.2)) :
    ScaledModerate u T (fun i => ∑ j, f i j) := by
  obtain ⟨P, hP⟩ := h.bound
  refine (hc.mul (envelope P)).of_le' fun i => (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hP ⟨i, j⟩)

theorem prod {n : α → Type*} [∀ i, Fintype (n i)] (f : ∀ i, n i → ℝ)
    (hc : Poly u (fun i => Fintype.card (n i)))
    (h : ScaledModerate (u ∘ Sigma.fst) (T ∘ Sigma.fst)
      (fun ij : (Σ i, n i) => f ij.1 ij.2)) :
    ScaledModerate u T (fun i => ∏ j, f i j) := by
  obtain ⟨P, hP⟩ := h.bound
  refine (scaled_exp (hc.mul ((Poly.refl u).abs.growth P))).of_le' fun i => ?_
  rw [Finset.abs_prod, mul_left_comm (scale (T i)), Real.exp_nat_mul]
  calc
    _ ≤ ∏ _j : n i, Real.exp (scale (T i) * P |u i|) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hP ⟨i, j⟩)
    _ = _ := by simp

theorem finiteSum {κ : Type*} (s : Finset κ) (f : κ → α → ℝ)
    (h : ∀ k ∈ s, ScaledModerate u T (f k)) : ScaledModerate u T (fun i => ∑ k ∈ s, f k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const u T 0
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (h a (by simp)).add (ih (fun k hk => h k (by simp [hk])))

/-- Finite cover principle. -/
theorem cover {κ : Type*} [Finite κ] (A : κ → Set α) (hc : ∀ i, ∃ k, i ∈ A k)
    (h : ∀ k, ScaledModerate (u ∘ Subtype.val) (T ∘ Subtype.val)
      (f ∘ (Subtype.val : A k → α))) : ScaledModerate u T f := by
  let := Fintype.ofFinite κ
  choose P hP using fun k => (h k).bound
  refine (finiteSum Finset.univ _ (fun k _ => envelope (P k))).of_le' fun i => ?_
  obtain ⟨k, hk⟩ := hc i
  exact (hP k ⟨i, hk⟩).trans
    (Finset.single_le_sum (fun j _ => Real.exp_nonneg (scale (T i) * P j |u i|)) (Finset.mem_univ k))

end ScaledModerate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
