module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Physical realization of operators

We transport complex scalar operators to real vector-valued fields, using a basis.
For operators respecting conjugation, all linear projections intertwine exactly,
implying basis independence. Includes a contraction construction for bilinear
operators, applicable e.g. to paraproducts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Physical

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Finset
open scoped FastInstances FastInstances.Normed

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-! ## Realization of operators -/

variable {X Y I : Type}

def ccoord (i : Fin (Module.finrank ℝ E)) : (X → E) →ₗ[ℝ] Arr X :=
  (Complex.ofRealLI.toLinearMap ∘ₗ (Module.finBasis ℝ E).coord i).compLeft X

theorem ccoord_apply (f : X → E) (i) (x) :
    ccoord i f x = ((Module.finBasis ℝ E).coord i (f x) : ℂ) := rfl

theorem star_ccoord (f : X → E) (i) : star (ccoord i f) = ccoord i f :=
  funext fun _ => Complex.conj_ofReal _

/-- Expand a scalar projection in basis components. -/
theorem project_expand (L : E →ₗ[ℝ] ℂ) (f : X → E) :
    L ∘ f = ∑ i, L (Module.finBasis ℝ E i) • ccoord i f := by
  funext x
  rw [Finset.sum_apply]
  conv_lhs =>
    rw [Function.comp_apply, ← (Module.finBasis ℝ E).sum_repr (f x), map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, ccoord_apply, Module.Basis.coord_apply, Complex.real_smul,
    mul_comm, smul_eq_mul]

/-- Real vector realization of a complex-linear operator. Intended for
operators commuting with pointwise conjugation. -/
def act : Op X Y →ₗ[ℝ] (X → E) →ₗ[ℝ] (Y → E) :=
  LinearMap.mk₂ ℝ (fun T f y => ∑ i, Complex.reLm (T (ccoord i f) y) • Module.finBasis ℝ E i)
    (fun T U f => funext fun _ => by
      simp only [LinearMap.add_apply, Pi.add_apply, map_add, add_smul, sum_add_distrib])
    (fun a T f => funext fun _ => by
      simp only [LinearMap.smul_apply, Pi.smul_apply, map_smul, smul_assoc, smul_sum])
    (fun T f g => funext fun _ => by
      simp only [map_add, Pi.add_apply, add_smul, sum_add_distrib])
    (fun a T f => funext fun _ => by
      simp only [map_smul, T.map_smul_of_tower, Pi.smul_apply, smul_assoc, smul_sum])

theorem act_apply (T : Op X Y) (f : X → E) (y : Y) :
    act T f y = ∑ i, (T (ccoord i f) y).re • Module.finBasis ℝ E i := rfl

attribute [irreducible] act

theorem act_project {T : Op X Y} (hT : ∀ g, star (T g) = T (star g))
    (L : E →ₗ[ℝ] ℂ) (f : X → E) :
    L ∘ act T f = T (L ∘ f) := by
  rw [project_expand L f, map_sum]
  funext y
  rw [Function.comp_apply, act_apply, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  have h := hT (ccoord i f)
  rw [star_ccoord] at h
  rw [map_smul, map_smul, Pi.smul_apply, Complex.real_smul,
    Complex.conj_eq_iff_re.mp (congrFun h y), smul_eq_mul, mul_comm]

theorem ext_proj {f g : X → E} (h : ∀ L : E →ₗ[ℝ] ℂ, L ∘ f = L ∘ g) : f = g := by
  funext x
  let b := Module.finBasis ℝ E
  calc
    _ = _ := (b.sum_repr (f x)).symm
    _ = _ := ?_
    _ = _ := b.sum_repr (g x)
  refine sum_congr rfl fun i _ => ?_
  have he := congrFun (h (Complex.ofRealLI.toLinearMap ∘ₗ b.coord i)) x
  have he' : b.repr (f x) i = b.repr (g x) i := Complex.ofReal_injective he
  rw [he']

theorem act_natural {T : Op X Y} (hT : ∀ g, star (T g) = T (star g))
    (p : E →ₗ[ℝ] F) (f : X → E) :
    p ∘ act T f = act T (p ∘ f) := by
  apply ext_proj
  intro L
  rw [act_project hT L]
  exact act_project hT (L ∘ₗ p) f

def column (e : E) : (X → E →L[ℝ] F) →ₗ[ℝ] X → F where
  toFun a x := a x e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Contract a bilinear operator with vector-valued inputs of suitable shape. -/
def contract (B : Arr X →ₗ[ℂ] Op X Y) :
    (X → E →L[ℝ] F) →ₗ[ℝ] (X → E) →ₗ[ℝ] (Y → F) :=
  LinearMap.mk₂ ℝ
    (fun a f => ∑ i, act (B.flip (ccoord i f)) (column (Module.finBasis ℝ E i) a))
    (fun _ _ _ => by simp only [map_add, sum_add_distrib])
    (fun _ _ _ => by simp only [map_smul, smul_sum])
    (fun _ _ _ => by simp only [map_add, LinearMap.add_apply, sum_add_distrib])
    (fun _ _ _ => by
      simp only [map_smul, B.flip.map_smul_of_tower, LinearMap.smul_apply, smul_sum])

theorem contract_apply (B : Arr X →ₗ[ℂ] Op X Y) (a : X → E →L[ℝ] F) (f : X → E) :
    contract B a f = ∑ i, act (B.flip (ccoord i f)) (column (Module.finBasis ℝ E i) a) := rfl

attribute [irreducible] contract

theorem contract_project {B : Arr X →ₗ[ℂ] Op X Y}
    (hB : ∀ g h, star (B g h) = B (star g) (star h))
    (a : X → E →L[ℝ] F) (f : X → E) (L : F →ₗ[ℝ] ℂ) :
    L ∘ contract B a f =
      ∑ i, B (fun x => L (a x (Module.finBasis ℝ E i))) (ccoord i f) := by
  rw [contract_apply]
  funext y
  rw [Function.comp_apply, Finset.sum_apply, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  have ht (g) : star (B.flip (ccoord i f) g) = B.flip (ccoord i f) (star g) := by
    rw [LinearMap.flip_apply, hB, star_ccoord]
    rfl
  exact congrFun (act_project ht L (column _ a)) y

/-- To identify a projection of the result, it suffices to have related
coefficients (coefficient multiplication commutes with projections). -/
theorem contract_project_sum {B : Arr X →ₗ[ℂ] Op X Y}
    (hB : ∀ g h, star (B g h) = B (star g) (star h))
    (a : X → E →L[ℝ] F) (f : X → E) (L : F →ₗ[ℝ] ℂ)
    [Fintype I] (p : I → E →ₗ[ℝ] ℂ) (m : I → Arr X)
    (h : ∀ x e, L (a x e) = ∑ i, m i x * p i e) :
    L ∘ contract B a f = ∑ i, B (m i) (p i ∘ f) := by
  have he (e) : (fun x => L (a x e)) = ∑ i, p i e • m i := by
    funext x
    rw [h, Finset.sum_apply]
    exact sum_congr rfl fun _ _ => mul_comm ..
  rw [contract_project hB]
  simp only [he, map_sum, LinearMap.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [project_expand (p i) f, map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_smul, LinearMap.smul_apply, map_smul]

theorem contract_natural {B : Arr X →ₗ[ℂ] Op X Y}
    (hB : ∀ g h, star (B g h) = B (star g) (star h))
    {E' F' : Type}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (a : X → E →L[ℝ] F) (a' : X → E' →L[ℝ] F')
    (p : E →ₗ[ℝ] E') (q : F →ₗ[ℝ] F')
    (h : ∀ x e, q (a x e) = a' x (p e)) (f : X → E) :
    q ∘ contract B a f = contract B a' (p ∘ f) := by
  apply ext_proj
  intro L
  rw [contract_project hB a']
  let b := Module.finBasis ℝ E'
  exact contract_project_sum hB a f (L ∘ₗ q)
    (fun i => Complex.ofRealLI.toLinearMap ∘ₗ b.coord i ∘ₗ p)
    (fun i x => L (a' x (b i))) (by
      intro x e
      rw [LinearMap.comp_apply, h]
      conv_lhs =>
        rw [← b.sum_repr (p e), map_sum, map_sum]
      exact sum_congr rfl fun i _ => by
        rw [map_smul, map_smul, Complex.real_smul, mul_comm]
        rfl)

variable {n : ℕ}

/-- Physical realization of a scalar Fourier-side operator, lifted to
real vector-valued fields. Intended for operators commuting with `flipConj`. -/
def lift : Op (Λ n) (Λ n) →ₗ[ℝ] (V n → E) →ₗ[ℝ] (V n → E) where
  toFun T := act (synth ∘ₗ T ∘ₗ analyze)
  map_add' T U := by rw [LinearMap.add_comp, LinearMap.comp_add, map_add]
  map_smul' c T := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, map_smul, RingHom.id_apply]

theorem lift_eq (T : Op (Λ n) (Λ n)) :
    lift (E := E) T = act (synth ∘ₗ T ∘ₗ analyze) := rfl

attribute [irreducible] lift

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Physical
