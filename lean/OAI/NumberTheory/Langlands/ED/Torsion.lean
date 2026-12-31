module

public import OAI.NumberTheory.Langlands.ED.Division

/-!
# Torsion evaluations of division arrows

Unary theta-code input. Evaluate all arrows on powers of a dense plane of
torsion-derived tower points indexed by Gaussian rationals P. Choose frames
depending on the point and width and compatible with multiplication *and*
Gaussian pullback, giving a strict functional calculus on P. Also specify
the subspaces of unary sections at finite level (on E itself).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open Division

namespace Torsion

abbrev P := GaussRat

def Period (x : P) : Prop := ∃ z : GaussianInt, GaussRat.ofInt z = x

end Torsion
open Torsion

variable [Division]

class TorsionData where
  arEval {d : Type} [Fintype d] {W V : Width d} :
    Arrow W V →ₗ[K0] ((d → P) → K0)
  thetaFn : P → K0
  thetaX : P → K0
  sectionSpace : ℤ → Submodule K0 (P → K0)

namespace Torsion

export TorsionData (arEval thetaFn thetaX sectionSpace)

variable [TorsionData]

/-- Section space on the tower, realized as functions. -/
def gamma {d : Type} [Fintype d] (W : Width d) : Submodule K0 ((d → P) → K0) :=
  LinearMap.range (arEval (W := 0) (V := W))

/-- Unary tower sections in rational width. -/
def unary (r : ℚ) : Submodule K0 (P → K0) :=
  (gamma (r • (1 : Width Unit))).comap ({
    toFun := fun f x => f (x ())
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  } : (P → K0) →ₗ[K0] ((Unit → P) → K0))

lemma mem_unary (r : ℚ) (f : P → K0) :
    f ∈ unary r ↔ (fun x => f (x ())) ∈ gamma (r • (1 : Width Unit)) := Iff.rfl

end Torsion

open scoped Matrix

class TorsionLaws [TorsionData] : Prop where
  injective {d : Type} [Fintype d] (W V : Width d) :
    Function.Injective (arEval (W := W) (V := V))
  eval_id {d : Type} [Fintype d] (W : Width d) : arEval (Division.id W) = 1
  eval_comp {d : Type} [Fintype d] {W V U : Width d} (f : Arrow W V) (g : Arrow V U) :
    arEval (comp f g) = arEval f * arEval g
  eval_tensor {d : Type} [Fintype d] {W V U X : Width d}
      (f : Arrow W V) (g : Arrow U X) :
    arEval (tensor f g) = arEval f * arEval g
  eval_pull {d e : Type} [Fintype d] [Fintype e] {W V : Width d}
      (T : Matrix d e GaussRat) (f : Arrow W V) (x) :
    arEval (pull T f) x = arEval f (T *ᵥ x)
  eval_box {d e : Type} [Fintype d] [Fintype e] {W V : Width d} {U X : Width e}
      (f : Arrow W V) (g : Arrow U X) (x) :
    arEval (box f g) x = arEval f (x ∘ Sum.inl) * arEval g (x ∘ Sum.inr)

  eval_s {d : Type} [Fintype d] (W : Width d) (i : d) (x) :
    arEval (s W i) x = thetaFn (x i) ^ 2
  eval_t {d : Type} [Fintype d] (W : Width d) (i : d) (x) :
    arEval (t W i) x = thetaX (x i)

  zero_iff (x) : thetaFn x = 0 ↔ Period x
  rotate : ∃ c : K0, c ≠ 0 ∧ ∀ x, thetaFn (GaussRat.I * x) = c * thetaFn x
  nonvanishing (x) : thetaFn x ≠ 0 ∨ thetaX x ≠ 0

  theta_mem : thetaFn ∈ sectionSpace 1
  thetaX_mem : thetaX ∈ sectionSpace 2
  shifts {ι : Type} [Fintype ι] (s : ι → P) (hs : ∑ i, s i = 0) :
    (fun x => ∏ i, thetaFn (x + s i)) ∈ sectionSpace (Fintype.card ι)
  mul {f g : P → K0} {m n}
      (hf : f ∈ sectionSpace m) (hg : g ∈ sectionSpace n) :
    f * g ∈ sectionSpace (m + n)
  scale {f : P → K0} {n} (hf : f ∈ sectionSpace n) (m : ℤ) :
    (fun x => f (m * x)) ∈ sectionSpace (m ^ 2 * n)
  zero : sectionSpace 0 = Submodule.span K0 ({1} : Set (P → K0))
  neg {n} (h : n < 0) : sectionSpace n = ⊥
  finite (n) : FiniteDimensional K0 (sectionSpace n)
  dim_le {n} (h : 0 < n) : Module.finrank K0 (sectionSpace n) ≤ n.toNat

  tower (n : ℤ) : sectionSpace n ≤ unary n
  descend {n : ℤ} {f : P → K0} (hf : f ∈ unary n) :
    ∃ m : ℕ, 0 < m ∧ (fun x => f (m * x)) ∈ sectionSpace ((m : ℤ) ^ 2 * n)

end OAI.NumberTheory.Langlands.ED
