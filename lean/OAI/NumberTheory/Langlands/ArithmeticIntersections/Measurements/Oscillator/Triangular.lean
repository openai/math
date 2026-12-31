module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gauss

/-!
Triangular changes of variables.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {σ : Type}

abbrev PolyEnd (p : ℕ) [Fact p.Prime] (σ : Type) := Poly p σ →ₐ[QpBar p] Poly p σ

/-- Each `f (X x)` is `X x` plus a polynomial in strictly lower variables. -/
def Triangular (r : σ → ℕ) (f : PolyEnd p σ) : Prop :=
  ∀ x, Uses (f (X x) - X x) {y | r y < r x}

namespace Triangular

variable {r : σ → ℕ} {f g : PolyEnd p σ}

lemma uses_image_le (hf : Triangular r f) (x : σ) :
    Uses (f (X x)) {y | r y ≤ r x} := by
  nth_rw 1 [← sub_add_cancel (f (X x)) (X x)]
  apply Uses.add
  · exact (hf x).mono fun _ hy ↦ Nat.le_of_lt hy
  · simp

lemma uses_image_lt (hf : Triangular r f) {P : Poly p σ} {n : ℕ}
    (h : Uses P {x | r x < n}) : Uses (f P) {x | r x < n} :=
  h.map fun x hx ↦ (hf.uses_image_le x).mono fun _ hy ↦ Nat.lt_of_le_of_lt hy hx

lemma comp (hf : Triangular r f) (hg : Triangular r g) : Triangular r (f.comp g) := by
  intro x
  have h := (hf.uses_image_lt (hg x)).add (hf x)
  rwa [map_sub, sub_add_sub_cancel] at h

lemma id (r : σ → ℕ) : Triangular (p := p) r (.id _ _) := by intro; simp

private def approx (f : PolyEnd p σ) : ℕ → PolyEnd p σ
  | 0 => .id _ _
  | n+1 => bind₁ fun x ↦ X x - approx f n (f (X x) - X x)

private lemma approx_next (n : ℕ) (x : σ) :
    approx f (n+1) (X x) = X x - approx f n (f (X x) - X x) := by
  rw [approx, bind₁_X_right]

private lemma stable (hf : Triangular r f) (n : ℕ) :
    ∀ (m : ℕ) (_ : n ≤ m) (x : σ) (_ : r x < n),
      approx f n (X x) = approx f m (X x) := by
  induction n with
  | zero => intro _ _ _ hx; exact absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    intro m hm x hx
    cases m with
    | zero => omega
    | succ m =>
      rw [approx_next, approx_next]
      exact congrArg (X x - ·) ((hf x).congr fun y hy ↦
        ih m (Nat.le_of_succ_le_succ hm) y (lt_of_lt_of_le hy (Nat.le_of_lt_succ hx)))

private lemma inv_exists (hf : Triangular r f) :
    ∃ g : PolyEnd p σ, g.comp f = .id _ _ := by
  let g := bind₁ fun x ↦ approx f (r x + 1) (X x)
  have gx (x) : g (X x) = approx f (r x + 1) (X x) := bind₁_X_right ..
  refine ⟨g, ?_⟩
  apply MvPolynomial.algHom_ext
  intro x
  change g (f (X x)) = X x
  have h : g (f (X x) - X x) = approx f (r x) (f (X x) - X x) :=
    (hf x).congr fun y hy ↦ (gx y).trans (stable hf _ _ hy y (Nat.lt_succ_self _))
  rw [← sub_add_cancel (f (X x)) (X x), map_add, h, gx, approx_next]
  abel

lemma injective (hf : Triangular r f) : Function.Injective f := by
  obtain ⟨g,hg⟩ := inv_exists hf
  exact Function.LeftInverse.injective (g := g) (fun P ↦ DFunLike.congr_fun hg P)

lemma sub_image_inv (h : Function.LeftInverse g f) (x : σ) :
    g (X x) - X x = -g (f (X x) - X x) := by
  rw [map_sub, h _, neg_sub]

lemma triangular_inv (hf : Triangular r f) (h : Function.LeftInverse g f) :
    Triangular r g := by
  intro x
  induction x using (measure r).wf.induction with
  | h x ih =>
    rw [sub_image_inv h x]
    apply Uses.neg
    refine (hf x).map fun y hy ↦ ?_
    rw [← sub_add_cancel (g (X y)) (X y)]
    apply Uses.add
    · exact (ih y hy).mono fun _ hz ↦ Nat.lt_trans hz hy
    · exact uses_X.mpr hy

lemma bijective (hf : Triangular r f) : Function.Bijective f := by
  obtain ⟨g,hg⟩ := inv_exists hf
  have h : Function.LeftInverse g f := fun P ↦ DFunLike.congr_fun hg P
  exact ⟨h.injective, fun P ↦ ⟨g P, (hf.triangular_inv h).injective (h _)⟩⟩

lemma uses_inv (hf : Triangular r f) (h : Function.LeftInverse g f)
    {S : Set σ} (hs : ∀ x ∈ S, Uses (f (X x)) S) :
    ∀ x ∈ S, Uses (g (X x)) S := by
  intro x
  induction x using (measure r).wf.induction with
  | h x ih =>
    intro hx
    rw [← sub_add_cancel (g (X x)) (X x), sub_image_inv h x]
    have hx' : Uses (p := p) (X x) S := uses_X.mpr hx
    exact (((hf x).inter ((hs x hx).sub hx')).map (f := g)
      fun y hy ↦ ih y hy.1 hy.2).neg.add hx'

lemma gauss_inv (hf : Triangular r f) (h : Function.LeftInverse g f)
    {b : σ → ℝ} (hb : ∀ x, Gauss b (f (X x)) (b x)) :
    ∀ x, Gauss b (g (X x)) (b x) := by
  intro x
  induction x using (measure r).wf.induction with
  | h x ih =>
    rw [← sub_add_cancel (g (X x)) (X x), sub_image_inv h x]
    exact (((hb x).sub (gauss_X x)).map_on (f := g) (hf x) ih).neg.add (gauss_X x)

end Triangular
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
