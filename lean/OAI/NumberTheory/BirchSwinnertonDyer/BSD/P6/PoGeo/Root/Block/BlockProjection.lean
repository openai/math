module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Root.Block.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Complement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.U.UAnalytic
public import Mathlib.Analysis.Complex.Basic

/-!
# Projection from determinant block with continuous section

Target punctured affine plane × multiplicative group.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate
open scoped BSD.Common.Analytic ComplexConjugate

namespace BSD.P6.PoGeo.Root.Block

@[expose] public section
variable (K : Type) [Field K]
variable {R : Type} [CommRing R] (a : K →+* R)

lemma one_eval (x) : ((one K).bc a).eval x = x 0 := by
  simp [one, Poly.eval_bc]

lemma det_eval (x) :
    ((det K).bc a).eval x = x 0 * x 1 + x 2 * x 3 := by
  simp [det, Poly.eval_bc]

/-- Origin in affine space. -/
def origin (n : ℕ) : QP.trivial K ⟶ QP.affine K (Fin n) :=
  ⟨⟨fun _ _ _ => 0, fun i _ _ => funext fun _ => (map_zero i).symm⟩⟩

lemma range_origin {n} (x : Fin n → R) :
    x ∈ Set.range ((origin K n).hom.app a) ↔ x = 0 :=
  ⟨by rintro ⟨_,rfl⟩; rfl, fun h => ⟨(),h.symm⟩⟩

lemma one_compl : QP.Complement (origin K 1) (U.ι (one K)) where
  closed := inferInstance
  opened := inferInstance
  field {L} _ {a} x := by
    rw [range_origin]
    constructor
    · rintro ⟨y,rfl⟩ e
      have h := y.property
      rw [one_eval, ← U.ι_app, e] at h
      exact h.ne_zero rfl
    · intro hx
      refine ⟨⟨x,?_⟩,rfl⟩
      rw [one_eval]
      exact isUnit_iff_ne_zero.mpr (fun h => hx (funext fun i => by rw [Subsingleton.elim i 0]; exact h))

/-- Punctured plane. -/
abbrev plane := (origin K 2).outside

/-- Target of projection. -/
abbrev target := (plane K).prod (U (one K))

def coords : Fin 2 → Fin 4 := ![0,2]

def projPt (p : (U (det K)).space.pt a) : (target K).space.pt a :=
  (⟨fun i => p.val (coords i), by
    intro L _ b
    rw [range_origin]
    intro e
    have e0 : b (p.val 0) = 0 := congrFun e 0
    have e2 : b (p.val 2) = 0 := congrFun e 1
    have h := p.property.map b
    rw [det_eval, map_add, map_mul, map_mul, e0, e2, zero_mul, zero_mul, add_zero] at h
    exact h.ne_zero rfl⟩,
   ⟨fun _ => p.val 0 * p.val 1 + p.val 2 * p.val 3, by
    rw [one_eval, ← det_eval K a p.val]; exact p.property⟩)

def proj : U (det K) ⟶ target K :=
  ⟨⟨projPt K, fun i h p => Prod.ext (Subtype.ext rfl) (Subtype.ext (funext fun _ => by
    change i (p.val 0) * i (p.val 1) + i (p.val 2) * i (p.val 3) = i _
    rw [map_add, map_mul, map_mul]))⟩⟩

variable (a : K →+* ℂ)
variable (z : (target K).space.pt a)

def vec (z : (target K).space.pt a) (i : Fin 2) : ℂ := z.1.val i
def valT (z : (target K).space.pt a) : ℂ := z.2.val 0
def sumT (z : (target K).space.pt a) : ℝ := Complex.normSq (vec K a z 0) + Complex.normSq (vec K a z 1)

lemma sumT_ne : (sumT K a z : ℂ) ≠ 0 := by
  norm_cast
  have ne : z.1.val ≠ (0 : Fin 2 → ℂ) := by
    have h := z.1.property (.id ℂ)
    rwa [range_origin] at h
  intro e
  apply ne
  rw [sumT, add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _),
    Complex.normSq_eq_zero, Complex.normSq_eq_zero] at e
  funext i
  fin_cases i
  · exact e.1
  · exact e.2

def secVec (z : (target K).space.pt a) : Fin 4 → ℂ :=
  ![vec K a z 0, conj (vec K a z 0) * (valT K a z / sumT K a z),
    vec K a z 1, conj (vec K a z 1) * (valT K a z / sumT K a z)]

lemma sec_det : ((det K).bc a).eval (secVec K a z) = valT K a z := by
  simp [det_eval, secVec]
  rw [← mul_assoc, ← mul_assoc, ← add_mul, Complex.mul_conj, Complex.mul_conj,
    ← Complex.ofReal_add]
  exact mul_div_cancel₀ _ (sumT_ne K a z)

def sec (z : (target K).space.pt a) : (U (det K)).space.pt a :=
  ⟨secVec K a z, by
    rw [sec_det]
    have h := z.2.property
    rw [one_eval] at h
    exact h⟩

lemma proj_sec : (proj K).hom.app a (sec K a z) = z := by
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun i => ?_))
  · fin_cases i <;> rfl
  · fin_cases i
    have e := sec_det K a z
    rw [det_eval] at e
    exact e

lemma continuous_vec (i) : Continuous (fun z => vec K a z i) :=
  ((continuous_apply i).comp (Sch.AffineSpace.homeo _ a).continuous).comp
    ((QP.prodFst (plane K) (U (one K)) ≫ (origin K 2).outsideι).hom.continuous_app a)

lemma continuous_valT : Continuous (valT K a) :=
  ((continuous_apply (0 : Fin 1)).comp (U.isOpenEmbedding_val (one K) a).continuous).comp
    ((QP.prodSnd (plane K) (U (one K))).hom.continuous_app a)

lemma continuous_sec : Continuous (sec K a) := by
  have c : Continuous (sumT K a) :=
    (Complex.continuous_normSq.comp (continuous_vec K a 0)).add
      (Complex.continuous_normSq.comp (continuous_vec K a 1))
  have u := (continuous_valT K a).div (Complex.continuous_ofReal.comp c) (sumT_ne K a)
  refine (U.isOpenEmbedding_val _ _).isInducing.continuous_iff.mpr (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_vec K a 0
  · exact (Complex.continuous_conj.comp (continuous_vec K a 0)).mul u
  · exact continuous_vec K a 1
  · exact (Complex.continuous_conj.comp (continuous_vec K a 1)).mul u

end
end BSD.P6.PoGeo.Root.Block

end OAI.NumberTheory.BirchSwinnertonDyer
