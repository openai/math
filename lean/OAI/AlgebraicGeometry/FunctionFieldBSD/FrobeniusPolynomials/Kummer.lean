module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Division
public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Dual Tate inside H¹

We apply deck characters to division coverings. For a smooth
geometrically connected commutative group over an algebraically
closed field this gives a functorial embedding of the dual Tate
module into étale H¹.
-/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Deep Et Module
open Function (Injective)

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Kummer

variable {k : Type} [Field k] [IsAlgClosed k] (hl : (ℓ : k) ≠ 0)
variable {G H : AGp (Sp k)} (a : G.Good) (b : H.Good)

local notation "t" => Tate.tower G.ratPt ℓ
local notation "D" => Dual ℤ_[ℓ] (Tate.T G.ratPt ℓ)

include hl a in
lemma surj (n) : Function.Surjective ((t).proj n) :=
  Tate.proj_surjective _ _ (surj_smul a _ hl) _

private def red (χ : D) (n) :
    {g : Tate.T G.ratPt ℓ →+ ZMod (ℓ^n) // ((t).proj n).toAddMonoidHom.ker ≤ g.ker} :=
  ⟨((ATower.base ℓ).proj n ∘ₗ ATower.baseLift ℓ ∘ₗ χ).toAddMonoidHom, by
    intro x hx
    obtain ⟨y,rfl⟩ := Tate.strict _ _ n x hx
    rw [AddMonoidHom.mem_ker,map_nsmul]
    exact (ATower.base ℓ).kill n _⟩

include hl a

def char (χ : D) (n) : t n →+ ZMod (ℓ^n) :=
  AddMonoidHom.liftOfSurjective _ (surj hl a n) (red χ n)

lemma char_eval (χ : D) (n) (x : Tate.T G.ratPt ℓ) :
    char hl a χ n (x n) = ATower.baseLift ℓ (χ x) n :=
  congrArg (fun u => u.val x)
    ((AddMonoidHom.liftOfSurjective _ (surj hl a n)).symm_apply_apply (red χ n))

omit a [IsAlgClosed k] [Fact ℓ.Prime] in
private lemma ok (n : ℕ) : ((ℓ^n : ℕ) : k) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hl

def raw (χ : D) : cohomZ G.alg.X ℓ 1 where
  val n := (division a (ok hl n)).cl (char hl a χ n)
  compat := by
    intro n m e
    have h : ((ATower.base ℓ).map e).comp (char hl a χ m) =
        (char hl a χ n).comp ((t).map e) := by
      apply AddMonoidHom.ext
      rintro x
      obtain ⟨x,rfl⟩ := surj hl a m x
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        ATower.proj_apply, char_eval, ATower.Lim.compat, ATower.Lim.compat, char_eval]
    change (post _ ((ATower.base ℓ).map e)).H 1 _ = _
    rw [← Deck.cl_post, h, division_cl_pull a _ a (ok hl n) _
      (((ℓ ^ (m-n)) : ℕ) : G.End) (𝟙 _) ?_ ?_, AGp.id_alg, SFT.id_hom, pull_id, Cx.Hom.id_H]
    · rfl
    · rw [Category.comp_id,← AGp.end_mul,← Nat.cast_mul,← pow_add,Nat.add_sub_of_le e]
    · intro x
      rw [AGp.natCast_pt]
      rfl

public def integral : D →ₗ[ℤ_[ℓ]] cohomZ G.alg.X ℓ 1 :=
  adicLinear ℓ (.mk' (raw hl a) (fun χ ψ => by
    ext n
    dsimp only [raw, ATower.Lim.add_apply]
    rw [← map_add]
    congr 1
    apply AddMonoidHom.ext
    rintro x
    obtain ⟨x,rfl⟩ := surj hl a n x
    rw [AddMonoidHom.add_apply, ATower.proj_apply, char_eval,char_eval,char_eval,
      LinearMap.add_apply,map_add,ATower.Lim.add_apply]))

public lemma integral_inj : Injective (integral hl a) := by
  have := a.geo
  have := a.smooth
  have := GeometricallyConnected.connectedSpace G.alg.π G.alg.π.isOpenMap
  intro χ ψ h
  apply LinearMap.ext
  intro x
  apply (ATower.baseLift_bijective _).1
  ext n
  have hχ : char hl a χ n = char hl a ψ n :=
    (division a (ok hl n)).cl_inj (congrArg ((tower _ _ _).proj n) h)
  rw [← char_eval hl a,← char_eval hl a,hχ]

include b in
public lemma integral_pull (f : G ⟶ H) (χ) :
    integral hl a ((Tate.towerMap ℓ (f.pt _)).lim.dualMap χ) =
      pullZ ℓ 1 f.alg.hom (integral hl b χ) := by
  ext n
  let u := Tate.towerMap ℓ (f.pt (Sp.pt (.id k)))
  change (division a (ok hl n)).cl (char hl a (u.lim.dualMap χ) n) =
    (pull _ f.alg.hom).H 1 ((division b (ok hl n)).cl (char hl b χ n))
  rw [← division_cl_pull a (ok hl n) b (ok hl n) (u.f n) f f ?_ (fun _ => rfl)]
  · congr 1
    apply AddMonoidHom.ext
    rintro x
    obtain ⟨x,rfl⟩ := surj hl a n x
    rw [ATower.proj_apply,char_eval]
    exact (char_eval hl b χ n (u.lim x)).symm
  · rw [AGp.end_natCast, AGp.end_natCast, Preadditive.nsmul_comp,
      Preadditive.comp_nsmul,Category.comp_id,Category.id_comp]

open scoped TensorProduct

omit hl a [IsAlgClosed k] in
private lemma bc : IsBaseChange ℚ_[ℓ] (t).toRat := TensorProduct.isBaseChange ..

private def equiv :
    ℚ_[ℓ] ⊗[ℤ_[ℓ]] D ≃ₗ[ℚ_[ℓ]] Dual ℚ_[ℓ] (Tate.V G.ratPt ℓ) :=
  have := Tate.finiteT _ _ (finite_torsion a (Sp.pt (.id k)) hl)
  have := Tate.freeT _ _ (finite_torsion a (Sp.pt (.id k)) hl)
  bc.toDualBaseChange

private lemma equiv_tmul (q) (χ) (x) :
    equiv hl a (q ⊗ₜ χ) ((t).toRat x) = q * algebraMap ℤ_[ℓ] ℚ_[ℓ] (χ x) := by
  have := Tate.finiteT _ _ (finite_torsion a (Sp.pt (.id k)) hl)
  have := Tate.freeT _ _ (finite_torsion a (Sp.pt (.id k)) hl)
  exact bc.toDualBaseChange_tmul ..

/-- Dual Tate embeds into H¹. -/
public def rational :
    Dual ℚ_[ℓ] (Tate.V G.ratPt ℓ) →ₗ[ℚ_[ℓ]] cohomQ G.alg.X ℓ 1 :=
  (integral hl a).baseChange ℚ_[ℓ] ∘ₗ (equiv hl a).symm.toLinearMap

public lemma rational_inj : Injective (rational hl a) := by
  have := IsLocalization.flat ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
  exact (Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[ℓ]) _
    (integral_inj hl a)).comp (equiv hl a).symm.injective

private lemma rational_tmul (q) (χ) :
    rational hl a (equiv hl a (q ⊗ₜ χ)) = q ⊗ₜ integral hl a χ := by
  simp [rational]

include b in
public lemma rational_pull (f : G ⟶ H) (χ : Dual ℚ_[ℓ] (Tate.V H.ratPt ℓ)) :
    rational hl a ((Tate.map ℓ (f.pt _)).dualMap χ) =
      pullQ ℓ 1 f.alg.hom (rational hl b χ) := by
  obtain ⟨χ,rfl⟩ := (equiv hl b).surjective χ
  induction χ using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul q χ =>
    let φ := f.pt (Sp.pt (.id k))
    have e : (Tate.map ℓ φ).dualMap (equiv hl b (q ⊗ₜ χ)) =
        equiv hl a (q ⊗ₜ (Tate.towerMap ℓ φ).lim.dualMap χ) := by
      apply LinearMap.ext
      intro x
      obtain ⟨r,x,rfl⟩ := ATower.exists_smul_toRat _ x
      rw [map_smul,map_smul,LinearMap.dualMap_apply,Tate.map_toRat,equiv_tmul,equiv_tmul]
      rfl
    rw [e,rational_tmul,rational_tmul,integral_pull hl a b]
    exact (ATower.Hom.rat_tmul ..).symm

end Kummer

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
