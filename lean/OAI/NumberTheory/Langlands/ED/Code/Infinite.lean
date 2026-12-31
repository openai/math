module

public import OAI.NumberTheory.Langlands.ED.Code.Unary

/-!
# Theta at infinite level

Generators, relations and interpolation matrices on unary tower
sections, realized as functions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion

variable [Phases] [Division] [TorsionData]

/-- Theta-pair relations on elements of a possibly non-commutative algebra. -/
structure IsPair {R : Type} [Ring R] [Algebra K0 R] (F : P → R) : Prop where
  commute (x y) : Commute (F x) (F y)
  deck (x) {l} (hl : Period l) :
    F (x+l) = (delta l * phase l x) • F x
  relation (u : P) (L : R →ₗ[K0] K0) :
    (fun x => L (F x * F (u-x))) ∈ code 2 (-u)

/-- Extension to a multiplicative evaluation on *integer* widths. We keep
the linear maps total on functions for convenience. -/
structure Evaluates {R : Type} [Ring R] [Algebra K0 R] (F : P → R)
    (ev : ℤ → (P → K0) →ₗ[K0] R) : Prop where
  one : ev 0 1 = 1
  mul {d e : ℤ} {f g} (hf : f ∈ unary d) (hg : g ∈ unary e) :
    ev (d+e) (f*g) = ev d f * ev e g
  theta (s : P) : ev 1 (thetaBar s) = F s

/-- Shifted evaluation of a degree-`d` codeword with twist `u`. Here
`d>0`; as a function of `y` this is an arrow of width `1/d` on the
tower. As a function of `t` it encodes interpolation. -/
def interpolate (d : ℤ) (u t : P) : (P → K0) →ₗ[K0] P → K0 where
  toFun f y := f (t + y/d) / phase (t + u/d) y
  map_add' _ _ := funext fun _ => add_div ..
  map_smul' _ _ := funext fun _ => mul_div_assoc ..

omit [Division] [TorsionData] in
lemma interpolate_apply (d : ℤ) (u t : P) (f : P → K0) (y : P) :
    interpolate d u t f y = f (t + y/d) / phase (t + u/d) y := rfl

class InfiniteLaws : Prop where
  unary_span {ι : Type} [Fintype ι] :
    unary (Fintype.card ι) =
      Submodule.span K0 {f | ∃ v : ι → P, f = ∏ i, thetaBar (v i)}
  unary_neg {r : ℚ} (hr : r < 0) : unary r = ⊥
  unary_mul_ne {r s} {f g} (hf : f ∈ unary r) (hg : g ∈ unary s)
      (hn : f ≠ 0) (hm : g ≠ 0) :
    f * g ≠ 0
  thetaBar_mem (s) : thetaBar s ∈ unary 1
  thetaBar_generate {s t : P} (hst : red s ≠ red t) {r : ℚ} (hr : 2 < r)
      {f} (hf : f ∈ unary r) :
    ∃ g ∈ unary (r-1), ∃ h ∈ unary (r-1), f = thetaBar s * g + thetaBar t * h
  unary_mul_span {r s : ℚ} (hr : 0 < r) (hs : 0 < s) :
    unary (r+s) =
      Submodule.span K0 {f | ∃ g ∈ unary r, ∃ h ∈ unary s, f = g*h}

  pair_iff {R : Type} [Ring R] [Algebra K0 R] {F : P → R} :
    IsPair F ↔ ∃ ev, Evaluates F ev
  evaluates_unique {R : Type} [Ring R] [Algebra K0 R] {F : P → R} {ev ev'}
      (h : Evaluates F ev) (h' : Evaluates F ev') {d : ℤ} {f} (hf : f ∈ unary d) :
    ev d f = ev' d f

  interpolate_mem {d : ℤ} {u} (hd : 0 < d) {f} (hf : f ∈ code d u) (t) :
    interpolate d u t f ∈ unary (1/d)
  interpolate_deck {d : ℤ} {u} (hd : 0 < d) {f} (hf : f ∈ code d u) (t y)
      {l} (hl : Period l) :
    interpolate d u (t+l) f y = multiplier d u l t * interpolate d u t f y
  interpolate_det {d : ℤ} {u} (hd : 0 < d) {ι : Type} [Fintype ι] [DecidableEq ι]
      (b : Module.Basis ι K0 (code d u)) {t : ι → P} (ht : Function.Injective (red ∘ t)) :
    ∃ c : K0, c ≠ 0 ∧ ∀ y : P,
      Matrix.det (Matrix.of (fun i j => interpolate d u (t i) (b j).val y)) =
        c * thetaBar (u + ∑ i, t i) y
  /-- Interpolation splits after multiplication by any section of width >2.
  That is, write any functional times that section as a linear combination
  of rows. -/
  interpolate_split {d : ℤ} {u} (hd : 0 < d) {ι : Type} [Fintype ι] {t : ι → P}
      (ht : Function.Injective (red ∘ t)) (hi : d < Fintype.card ι)
      (l : code d u →ₗ[K0] K0) {r : ℚ} (hr : 2 < r) {g} (hg : g ∈ unary r) :
    ∃ a : ι → P → K0, (∀ i, a i ∈ unary (r-1/d)) ∧ ∀ f : code d u,
      ∑ i, a i * interpolate d u (t i) f.val = (l f) • g

export InfiniteLaws
  (unary_span unary_neg unary_mul_ne thetaBar_mem thetaBar_generate unary_mul_span pair_iff
    evaluates_unique interpolate_mem interpolate_deck interpolate_det interpolate_split)

end OAI.NumberTheory.Langlands.ED.Code
