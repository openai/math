module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {α β : Type*} {u v f g : α → ℝ}

theorem Lin.const (u : α → ℝ) (c : ℝ) : Lin u (fun _ => c) :=
  ⟨|c|, by positivity, fun i => by nlinarith [abs_nonneg c, abs_nonneg (u i)]⟩

theorem Lin.refl (u : α → ℝ) : Lin u u :=
  ⟨1, by norm_num, fun _ => by linarith⟩

theorem Lin.poly (h : Lin u f) : Poly u f := by
  obtain ⟨C,hC,H⟩ := h
  exact ⟨Growth.const C * (1 + Growth.id), fun i => by simpa [abs_of_nonneg hC] using H i⟩

theorem Poly.expLin (h : Poly u f) : ExpLin u f := by
  obtain ⟨P,H⟩ := h
  obtain ⟨C,hC,h⟩ := P.ell_le
  refine ⟨C,hC,fun i => ?_⟩
  rw [abs_of_nonneg (ell_nonneg _)]
  calc
    _ ≤ ell (P |u i|) := ell_le_iff.mpr ((H i).trans (le_abs_self _))
    _ ≤ C * (1 + ell (u i)) := by simpa using h |u i|
    _ ≤ _ := by gcongr; exact ell_le _

theorem ExpLin.moderate (h : ExpLin u f) : Moderate u f := Lin.poly h

theorem Lin.expLin (h : Lin u f) : ExpLin u f := h.poly.expLin

theorem Lin.moderate (h : Lin u f) : Moderate u f := h.expLin.moderate

theorem Poly.moderate (h : Poly u f) : Moderate u f := h.expLin.moderate

theorem Lin.comp (h : Lin u f) (r : β → α) : Lin (fun j => u (r j)) (fun j => f (r j)) := by
  obtain ⟨C,hC,H⟩ := h
  exact ⟨C,hC,fun j => H (r j)⟩

theorem Poly.comp (h : Poly u f) (r : β → α) : Poly (fun j => u (r j)) (fun j => f (r j)) := by
  obtain ⟨P,H⟩ := h
  exact ⟨P,fun j => H (r j)⟩

theorem Lin.trans (h : Lin u f) (k : Lin f g) : Lin u g := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  refine ⟨b*(1+a), by positivity, fun i => (k i).trans ?_⟩
  rw [mul_assoc]
  gcongr ?_ * ?_
  linarith [h i, abs_nonneg (u i)]

theorem Poly.trans (h : Poly u f) (k : Poly f g) : Poly u g := by
  obtain ⟨P,h⟩ := h
  obtain ⟨Q,k⟩ := k
  exact ⟨Q.comp P, fun i => (k i).trans (Q.mono (h i))⟩

theorem Lin.of_le (h : Lin u f) (h' : ∀ i, |g i| ≤ |f i|) : Lin u g :=
  h.trans ⟨1, by norm_num, fun i => by linarith [h' i]⟩

theorem Poly.of_le (h : Poly u f) (h' : ∀ i, |g i| ≤ |f i|) : Poly u g :=
  h.trans (((Lin.refl f).of_le h').poly)

theorem Lin.add (h : Lin u f) (k : Lin u g) : Lin u (fun i => f i + g i) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  refine ⟨a+b, by positivity, fun i => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h i) (k i))

theorem Poly.add (h : Poly u f) (k : Poly u g) : Poly u (fun i => f i + g i) := by
  obtain ⟨P,h⟩ := h
  obtain ⟨Q,k⟩ := k
  exact ⟨P+Q, fun i => (abs_add_le _ _).trans (add_le_add (h i) (k i))⟩

theorem Lin.const_mul (c : ℝ) (h : Lin u f) : Lin u (fun i => c * f i) := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨|c| * a, by positivity, fun i => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem Lin.mul_const (h : Lin u f) (c : ℝ) : Lin u (fun i => f i * c) := by
  simpa only [mul_comm c] using h.const_mul c

theorem Lin.div_const (h : Lin u f) (c : ℝ) : Lin u (fun i => f i / c) := h.mul_const _

theorem Poly.mul (h : Poly u f) (k : Poly u g) : Poly u (fun i => f i * g i) := by
  obtain ⟨P,h⟩ := h
  obtain ⟨Q,k⟩ := k
  refine ⟨P*Q, fun i => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h i) (k i) (abs_nonneg _) (P.nonneg _)

theorem Poly.growth (h : Poly u f) (P : Growth) : Poly u (fun i => P (f i)) :=
  h.trans ⟨P, fun _ => (abs_of_nonneg (P.nonneg _)).le.trans (P.mono (le_abs_self _))⟩

theorem Lin.mono (h : Lin v f) (k : Lin u v) : Lin u f := k.trans h

theorem Poly.refl (u : α → ℝ) : Poly u u := (Lin.refl u).poly

theorem Poly.const (u : α → ℝ) (c : ℝ) : Poly u (fun _ => c) := (Lin.const u c).poly

theorem Poly.mono (h : Poly v f) (k : Poly u v) : Poly u f := k.trans h

theorem ExpLin.refl (u : α → ℝ) : ExpLin u u := (Lin.refl u).expLin

theorem ExpLin.const (u : α → ℝ) (c : ℝ) : ExpLin u (fun _ => c) := (Lin.const u c).expLin

theorem ExpLin.mono (h : ExpLin v f) (k : Lin u v) : ExpLin u f := k.trans h

theorem ExpLin.comp (h : ExpLin u f) (r : β → α) :
    ExpLin (fun j => u (r j)) (fun j => f (r j)) := Lin.comp h r

theorem ExpLin.of_le (h : ExpLin u f) (k : ∀ i, |g i| ≤ |f i|) : ExpLin u g := by
  apply Lin.of_le h
  simpa only [abs_of_nonneg (ell_nonneg _), ell_le_iff] using k

theorem ExpLin.add (h : ExpLin u f) (k : ExpLin u g) : ExpLin u (fun i => f i + g i) := by
  apply (Lin.add h k).of_le
  intro i
  rw [abs_of_nonneg (ell_nonneg _)]
  exact (ell_add _ _).trans (le_abs_self _)

theorem ExpLin.mul (h : ExpLin u f) (k : ExpLin u g) : ExpLin u (fun i => f i * g i) := by
  apply (Lin.add h k).of_le
  intro i
  rw [abs_of_nonneg (ell_nonneg _)]
  exact (ell_mul _ _).trans (le_abs_self _)

theorem Moderate.refl (u : α → ℝ) : Moderate u u := (Lin.refl u).moderate

theorem Moderate.const (u : α → ℝ) (c : ℝ) : Moderate u (fun _ => c) := (Lin.const u c).moderate

theorem Moderate.mono (h : Moderate v f) (k : Poly u v) : Moderate u f := k.trans h

theorem Moderate.comp (h : Moderate u f) (r : β → α) :
    Moderate (fun j => u (r j)) (fun j => f (r j)) := Poly.comp h r

theorem Moderate.of_le (h : Moderate u f) (k : ∀ i, |g i| ≤ |f i|) : Moderate u g := by
  apply Poly.of_le h
  simpa only [abs_of_nonneg (ell_nonneg _), ell_le_iff] using k

theorem Moderate.add (h : Moderate u f) (k : Moderate u g) : Moderate u (fun i => f i + g i) := by
  apply (Poly.add h k).of_le
  intro i
  rw [abs_of_nonneg (ell_nonneg _)]
  exact (ell_add _ _).trans (le_abs_self _)

theorem Moderate.mul (h : Moderate u f) (k : Moderate u g) : Moderate u (fun i => f i * g i) := by
  apply (Poly.add h k).of_le
  intro i
  rw [abs_of_nonneg (ell_nonneg _)]
  exact (ell_mul _ _).trans (le_abs_self _)

namespace Lin

theorem congr (h : Lin u f) (k : ∀ i, f i = g i) : Lin u g := funext k ▸ h

theorem of_le' (h : Lin u f) (k : ∀ i, |g i| ≤ f i) : Lin u g :=
  h.of_le fun i => (k i).trans (le_abs_self _)

theorem neg (h : Lin u f) : Lin u (fun i => -f i) := h.of_le (by simp)

theorem sub (h : Lin u f) (k : Lin u g) : Lin u (fun i => f i - g i) := h.add k.neg

theorem abs (h : Lin u f) : Lin u (fun i => |f i|) := h.of_le (by simp)

theorem max (h : Lin u f) (k : Lin u g) : Lin u (fun i => max (f i) (g i)) := by
  apply (h.abs.add k.abs).of_le'
  intro i; rcases max_choice (f i) (g i) with e|e <;> rw [e] <;> simp

theorem min (h : Lin u f) (k : Lin u g) : Lin u (fun i => min (f i) (g i)) := by
  apply (h.abs.add k.abs).of_le'
  intro i; rcases min_choice (f i) (g i) with e|e <;> rw [e] <;> simp

theorem ite (p : α → Prop) [DecidablePred p] (h : Lin u f) (k : Lin u g) :
    Lin u (fun i => if p i then f i else g i) := by
  apply (h.abs.add k.abs).of_le'; intro i; split <;> simp

end Lin

namespace Poly

theorem congr (h : Poly u f) (k : ∀ i, f i = g i) : Poly u g := funext k ▸ h

theorem of_le' (h : Poly u f) (k : ∀ i, |g i| ≤ f i) : Poly u g :=
  h.of_le fun i => (k i).trans (le_abs_self _)

theorem neg (h : Poly u f) : Poly u (fun i => -f i) := h.of_le (by simp)

theorem sub (h : Poly u f) (k : Poly u g) : Poly u (fun i => f i - g i) := h.add k.neg

theorem abs (h : Poly u f) : Poly u (fun i => |f i|) := h.of_le (by simp)

theorem max (h : Poly u f) (k : Poly u g) : Poly u (fun i => max (f i) (g i)) := by
  apply (h.abs.add k.abs).of_le'
  intro i; rcases max_choice (f i) (g i) with e|e <;> rw [e] <;> simp

theorem min (h : Poly u f) (k : Poly u g) : Poly u (fun i => min (f i) (g i)) := by
  apply (h.abs.add k.abs).of_le'
  intro i; rcases min_choice (f i) (g i) with e|e <;> rw [e] <;> simp

theorem ite (p : α → Prop) [DecidablePred p] (h : Poly u f) (k : Poly u g) :
    Poly u (fun i => if p i then f i else g i) := by
  apply (h.abs.add k.abs).of_le'; intro i; split <;> simp

theorem div_const (h : Poly u f) (c : ℝ) : Poly u (fun i => f i / c) := h.mul (const _ _)

theorem pow (h : Poly u f) (n : ℕ) : Poly u (fun i => f i ^ n) := by
  induction n with
  | zero => simpa using const u 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

end Poly

namespace ExpLin

theorem congr (h : ExpLin u f) (k : ∀ i, f i = g i) : ExpLin u g := funext k ▸ h

theorem of_le' (h : ExpLin u f) (k : ∀ i, |g i| ≤ f i) : ExpLin u g :=
  h.of_le fun i => (k i).trans (le_abs_self _)

theorem neg (h : ExpLin u f) : ExpLin u (fun i => -f i) := h.of_le (by simp)

theorem sub (h : ExpLin u f) (k : ExpLin u g) : ExpLin u (fun i => f i - g i) := h.add k.neg

theorem abs (h : ExpLin u f) : ExpLin u (fun i => |f i|) := h.of_le (by simp)

theorem max (h : ExpLin u f) (k : ExpLin u g) : ExpLin u (fun i => max (f i) (g i)) := by
  apply (h.abs.add k.abs).of_le'
  intro i; rcases max_choice (f i) (g i) with e|e <;> rw [e] <;> simp

theorem min (h : ExpLin u f) (k : ExpLin u g) : ExpLin u (fun i => min (f i) (g i)) := by
  apply (h.abs.add k.abs).of_le'
  intro i; rcases min_choice (f i) (g i) with e|e <;> rw [e] <;> simp

theorem ite (p : α → Prop) [DecidablePred p] (h : ExpLin u f) (k : ExpLin u g) :
    ExpLin u (fun i => if p i then f i else g i) := by
  apply (h.abs.add k.abs).of_le'; intro i; split <;> simp

theorem div_const (h : ExpLin u f) (c : ℝ) : ExpLin u (fun i => f i / c) := h.mul (const _ _)

theorem pow (h : ExpLin u f) (n : ℕ) : ExpLin u (fun i => f i ^ n) := by
  induction n with
  | zero => simpa using const u 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

end ExpLin

namespace Moderate

theorem congr (h : Moderate u f) (k : ∀ i, f i = g i) : Moderate u g := funext k ▸ h

theorem of_le' (h : Moderate u f) (k : ∀ i, |g i| ≤ f i) : Moderate u g :=
  h.of_le fun i => (k i).trans (le_abs_self _)

theorem neg (h : Moderate u f) : Moderate u (fun i => -f i) := h.of_le (by simp)

theorem sub (h : Moderate u f) (k : Moderate u g) : Moderate u (fun i => f i - g i) := h.add k.neg

theorem abs (h : Moderate u f) : Moderate u (fun i => |f i|) := h.of_le (by simp)

theorem max (h : Moderate u f) (k : Moderate u g) : Moderate u (fun i => max (f i) (g i)) := by
  apply (h.abs.add k.abs).of_le'
  intro i; rcases max_choice (f i) (g i) with e|e <;> rw [e] <;> simp

theorem min (h : Moderate u f) (k : Moderate u g) : Moderate u (fun i => min (f i) (g i)) := by
  apply (h.abs.add k.abs).of_le'
  intro i; rcases min_choice (f i) (g i) with e|e <;> rw [e] <;> simp

theorem ite (p : α → Prop) [DecidablePred p] (h : Moderate u f) (k : Moderate u g) :
    Moderate u (fun i => if p i then f i else g i) := by
  apply (h.abs.add k.abs).of_le'; intro i; split <;> simp

theorem div_const (h : Moderate u f) (c : ℝ) : Moderate u (fun i => f i / c) := h.mul (const _ _)

theorem pow (h : Moderate u f) (n : ℕ) : Moderate u (fun i => f i ^ n) := by
  induction n with
  | zero => simpa using const u 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

end Moderate

theorem Lin.exp (h : Lin u f) : ExpLin u (fun i => Real.exp (f i)) := by
  apply ((Lin.const u 1).add h.abs).of_le'
  intro i
  rw [abs_of_nonneg (ell_nonneg _)]
  exact ell_exp _

theorem ExpLin.growth (h : ExpLin u f) (P : Growth) : ExpLin u (fun i => P (f i)) := by
  obtain ⟨C, -, H⟩ := P.ell_le
  apply (Lin.const_mul C ((Lin.const u 1).add h)).of_le'
  intro i
  rw [abs_of_nonneg (ell_nonneg _)]
  exact H _

theorem ExpLin.ell (h : ExpLin u f) : Lin u (fun i => ell (f i)) := h

theorem ExpLin.bound (h : ExpLin u f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |f i| ≤ Real.exp (C * (1 + |u i|)) := by
  obtain ⟨C, hC, H⟩ := h
  refine ⟨C, hC, fun i => ?_⟩
  have e := Real.exp_le_exp.mpr ((le_abs_self _).trans (H i))
  dsimp at e
  rw [exp_ell] at e
  linarith

theorem Poly.exp (h : Poly u f) : Moderate u (fun i => Real.exp (f i)) := by
  apply ((Poly.const u 1).add h.abs).of_le'
  intro i
  rw [abs_of_nonneg (ell_nonneg _)]
  exact ell_exp _

theorem Moderate.growth (h : Moderate u f) (P : Growth) : Moderate u (fun i => P (f i)) := by
  obtain ⟨C, -, H⟩ := P.ell_le
  apply ((Poly.const u C).mul ((Poly.const u 1).add h)).of_le'
  intro i
  rw [abs_of_nonneg (ell_nonneg _)]
  exact H _

theorem Moderate.ell (h : Moderate u f) : Poly u (fun i => ell (f i)) := h

theorem Moderate.bound (h : Moderate u f) :
    ∃ P : Growth, ∀ i, |f i| ≤ Real.exp (P |u i|) := by
  obtain ⟨C, H⟩ := h
  refine ⟨C, fun i => ?_⟩
  have e := Real.exp_le_exp.mpr ((le_abs_self _).trans (H i))
  dsimp at e
  rw [exp_ell] at e
  linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
