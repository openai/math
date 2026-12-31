module

public import OAI.NumberTheory.Langlands.ED.Code.Phases

/-!
# Unary code laws

Riemann–Roch, operations, divisors, residue presentation and deck
decomposition on finite-level theta codes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion

variable [Phases] [Division] [TorsionData]

/-- Evaluation on a list of points. -/
def eval (d : ℤ) (u : P) {ι : Type} (t : ι → P) :
    code d u →ₗ[K0] (ι → K0) where
  toFun f i := f.val (t i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma eval_apply (d : ℤ) (u : P) {ι : Type} (t : ι → P) (f : code d u) (i : ι) :
    eval d u t f i = f.val (t i) := rfl

class UnaryLaws : Prop where
  /-- Non-degeneracy of the period pairing. -/
  phase_detect (x : P) :
    Period x ↔ ∀ l, Period l → phase l x ^ 2 = 1
  finite (d u) : FiniteDimensional K0 (code d u)
  finrank {d} (hd : 0 < d) (u) : Module.finrank K0 (code d u) = d.toNat
  code_zero {u} (hu : Period u) :
    code 0 u = Submodule.span K0 ({phase u} : Set (P → K0))
  code_zero_of_not {u} (hu : ¬ Period u) : code 0 u = ⊥
  code_neg {d} (hd : d < 0) (u) : code d u = ⊥

  code_no_twist (d) : code d 0 = sectionSpace d
  theta_shift (u) : (fun x => thetaFn (x + u)) ∈ code 1 u
  code_add_mul {d e u v f g} (hf : f ∈ code d u) (hg : g ∈ code e v) :
    f * g ∈ code (d+e) (u+v)
  code_shift {d u f} (hf : f ∈ code d u) (a) :
    (fun x => f (x+a)) ∈ code d (u + d*a)
  code_scale {d u f} (hf : f ∈ code d u) (n : ℤ) :
    (fun x => f (n*x)) ∈ code (n^2*d) (n*u)
  code_descend {d u f} (hf : HasMultiplier d u f) {n : ℤ} (hn : n ≠ 0)
      (hf' : (fun x => f (n*x)) ∈ code (n^2*d) (n*u)) :
    f ∈ code d u
  code_phase {d u f} (hf : f ∈ code d u) {v : P} (hv : Period v) :
    f * phase v ∈ code d (u+v)
  code_prod {ι : Type} {s : Finset ι} {d : ι → ℤ} {u : ι → P} {f : ι → P → K0}
      (hf : ∀ i ∈ s, f i ∈ code (d i) (u i)) :
    (∏ i ∈ s, f i) ∈ code (∑ i ∈ s, d i) (∑ i ∈ s, u i)

  code_div {d u f} (hf : f ∈ code d u) {ι : Type} [Fintype ι] {t : ι → P}
      (ht : Function.Injective (red ∘ t)) (hv : ∀ i, f (t i) = 0) :
    ∃! g, g ∈ code (d - Fintype.card ι) (u + ∑ i, t i) ∧
      ∀ x, f x = g x * ∏ i, thetaFn (x - t i)
  eval_injective {d : ℤ} (u) {ι : Type} [Fintype ι] {t : ι → P}
      (ht : Function.Injective (red ∘ t)) (h : d < Fintype.card ι) :
    Function.Injective (eval d u t)
  eval_surjective {d : ℤ} (u) {ι : Type} [Fintype ι] {t : ι → P}
      (ht : Function.Injective (red ∘ t)) (h : Fintype.card ι < d) :
    Function.Surjective (eval d u t)
  eval_injective_iff {d : ℤ} (u) {ι : Type} [Fintype ι] {t : ι → P}
      (ht : Function.Injective (red ∘ t)) (h : d = Fintype.card ι) :
    Function.Injective (eval d u t) ↔ ¬Period (u + ∑ i, t i)
  /-- Residue weights and duality (one choice of weights works across all
  degrees and twists). -/
  exists_residue {ι : Type} [Fintype ι] {t : ι → P}
      (ht : Function.Injective (red ∘ t)) :
    ∃ w : ι → K0, (∀ i, w i ≠ 0) ∧
      (∀ f ∈ code (Fintype.card ι) (-(∑ i, t i)), ∑ i, w i * f (t i) = 0) ∧
      ∀ d u x, x ∈ LinearMap.range (eval d u t) ↔
        ∀ g ∈ code (Fintype.card ι - d) (-(∑ i, t i) - u),
          ∑ i, w i * x i * g (t i) = 0

  /-- Spanning in positive integral degree. -/
  code_span {ι : Type} [Fintype ι] [Nonempty ι] (u : P) :
    code (Fintype.card ι) u = Submodule.span K0
      {f | ∃ v : ι → P, (∑ i, v i) = u ∧ ∀ x, f x = ∏ i, thetaFn (x + v i)}

  /-- Deck decomposition, for an enumeration of twists. -/
  code_deck {d : ℤ} {u : P} {n : ℤ} (hn : n ≠ 0)
      {ι : Type} [Fintype ι] {u' : ι → P}
      (hi : Function.Injective (red ∘ u')) (hc : Fintype.card ι = n ^ 2)
      (hp : ∀ i, Period (u - n*u' i)) {f} (hf : f ∈ code (n^2*d) u) :
    ∃! g : ι → P → K0, (∀ i, g i ∈ code d (u' i)) ∧
      ∀ x, f x = ∑ i, phase (u - n*u' i) x * g i (n*x)

attribute [instance] UnaryLaws.finite
export UnaryLaws
  (phase_detect code_zero code_zero_of_not code_neg code_no_twist theta_shift code_add_mul
    code_shift code_scale code_descend code_phase code_prod code_div eval_injective eval_surjective
    eval_injective_iff exists_residue code_span code_deck)

end OAI.NumberTheory.Langlands.ED.Code
