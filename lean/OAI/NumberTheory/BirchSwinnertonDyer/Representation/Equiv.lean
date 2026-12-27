module

public import OAI.NumberTheory.BirchSwinnertonDyer.RepBasic
public import Mathlib.RepresentationTheory.Invariants

/-!
# Functoriality of operations on representations

We use suffixes `Map` and `Equiv` (e.g. `baseChangeEquiv`) since
`Representation.Equiv` already inherits both intertwining map
and linear-equivalence operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped RepNotation TensorProduct

namespace Representation
open _root_.Representation

variable {R G H V W : Type*} [Monoid H]
    [AddCommMonoid V] [AddCommMonoid W]

section Semiring

variable [Semiring R] [Monoid G] [Module R V] [Module R W]
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ →ᵣ σ) (e : ρ ≃ᵣ σ) (φ : H →* G)

/-- Pull back an intertwining map. -/
def IntertwiningMap.pullMap : ρ.pull φ →ᵣ σ.pull φ :=
  .ofLinearMap f.toLinearMap (fun g => f.comm (φ g))

@[simp] theorem IntertwiningMap.pullMap_apply (v : V) :
    f.pullMap φ v = f v := rfl

def Equiv.pullEquiv : ρ.pull φ ≃ᵣ σ.pull φ :=
  .ofLinearEquiv e.toLinearEquiv (fun g => e.comm (φ g))

@[simp] theorem Equiv.pullEquiv_apply (v : V) :
    e.pullEquiv φ v = e v := rfl

def Equiv.ofEq {ρ' : Representation R G V} (h : ρ = ρ') :
    ρ ≃ᵣ ρ' :=
  .ofLinearEquiv (.refl _ _) (by subst h; intros; rfl)

@[simp] theorem Equiv.ofEq_apply {ρ' : Representation R G V} (h : ρ = ρ') (v : V) :
    Equiv.ofEq h v = v := rfl

include e in
lemma Equiv.apply_eq_one_iff (g : G) : ρ g = 1 ↔ σ g = 1 := by
  constructor
  · intro h
    ext w
    obtain ⟨v, rfl⟩ := EquivLike.surjective e w
    rw [← e.comm, h]
    rfl
  · intro h
    ext v
    apply EquivLike.injective e
    rw [e.comm, h]
    rfl

section

variable {V' W' : Type*} [AddCommMonoid V'] [AddCommMonoid W']
    [Module R V'] [Module R W'] {ρ' : Representation R G V'} {σ' : Representation R G W'}
    (e' : ρ' ≃ᵣ σ')

def Equiv.prodEquiv : ρ.prod ρ' ≃ᵣ σ.prod σ' :=
  .ofLinearEquiv (e.toLinearEquiv.prodCongr e'.toLinearEquiv)
    (fun g x => Prod.ext (e.comm g x.1) (e'.comm g x.2))

@[simp] theorem Equiv.prodEquiv_apply (x : V × V') :
    e.prodEquiv e' x = (e x.1, e' x.2) := rfl

end

section Pi

variable {ι : Type*} {V' W' : ι → Type*}
    [∀ i, AddCommMonoid (V' i)] [∀ i, AddCommMonoid (W' i)]
    [∀ i, Module R (V' i)] [∀ i, Module R (W' i)]
    {ρ' : ∀ i, Representation R G (V' i)} {σ' : ∀ i, Representation R G (W' i)}

def IntertwiningMap.piMap (f' : ∀ i, ρ' i →ᵣ σ' i) : pi ρ' →ᵣ pi σ' :=
  .ofLinearMap (LinearMap.piMap fun i => (f' i).toLinearMap)
    (fun _ x => funext fun i => (f' i).comm _ (x i))

@[simp] theorem IntertwiningMap.piMap_apply (f' : ∀ i, ρ' i →ᵣ σ' i)
    (x : ∀ i, V' i) (i : ι) :
    piMap f' x i = f' i (x i) := rfl

def Equiv.piEquiv (e' : ∀ i, ρ' i ≃ᵣ σ' i) : pi ρ' ≃ᵣ pi σ' :=
  .ofLinearEquiv (LinearEquiv.piCongrRight fun i => (e' i).toLinearEquiv)
    (fun _ x => funext fun i => (e' i).comm _ (x i))

@[simp] theorem Equiv.piEquiv_apply (e' : ∀ i, ρ' i ≃ᵣ σ' i)
    (x : ∀ i, V' i) (i : ι) :
    piEquiv e' x i = e' i (x i) := rfl

end Pi

end Semiring

variable [CommSemiring R] [Module R V] [Module R W]

section

variable [Monoid G]
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ →ᵣ σ) (e : ρ ≃ᵣ σ) (χ : G →* R)

section

variable {V' W' : Type*} [AddCommMonoid V'] [AddCommMonoid W']
    [Module R V'] [Module R W'] {ρ' : Representation R G V'} {σ' : Representation R G W'}
    (e' : ρ' ≃ᵣ σ')

def Equiv.tensorEquiv : ρ.tprod ρ' ≃ᵣ σ.tprod σ' :=
  .ofLinearEquiv (_root_.TensorProduct.congr e.toLinearEquiv e'.toLinearEquiv)
    (e.toIntertwiningMap.tensor e'.toIntertwiningMap).comm

@[simp] theorem Equiv.tensorEquiv_tmul (x : V) (y : V') :
    e.tensorEquiv e' (x ⊗ₜ y) = e x ⊗ₜ e' y := rfl

@[simp] theorem Equiv.symm_tensorEquiv :
    (e.tensorEquiv e').symm = e.symm.tensorEquiv e'.symm := rfl

end

def IntertwiningMap.twistMap : ρ.twist χ →ᵣ σ.twist χ :=
  .ofLinearMap f.toLinearMap (by simp [f.comm])

def Equiv.twistEquiv : ρ.twist χ ≃ᵣ σ.twist χ :=
  .ofLinearEquiv e.toLinearEquiv (e.toIntertwiningMap.twistMap χ).comm

@[simp] theorem Equiv.twistEquiv_apply (x : V) :
    e.twistEquiv χ x = e x := rfl

variable (ρ) in
/-- Tensoring by a line is twisting. -/
def tprodLine : ρ.tprod (line χ) ≃ᵣ ρ.twist χ :=
  .mk (_root_.TensorProduct.rid R V) (by
    intro g
    ext
    simp)

variable (ρ) in
@[simp] theorem tprodLine_tmul (x : V) (a : R) :
    tprodLine ρ χ (x ⊗ₜ a) = a • x := rfl

variable (S : Type*) [Semiring S] [Algebra R S]

def IntertwiningMap.baseChangeMap : ρ.baseChange S →ᵣ σ.baseChange S :=
  ⟨f.toLinearMap.baseChange S, fun g => by
    rw [baseChange_apply, baseChange_apply, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp, f.isIntertwining']⟩

@[simp] theorem IntertwiningMap.baseChangeMap_tmul (s : S) (x : V) :
    f.baseChangeMap S (s ⊗ₜ x) = s ⊗ₜ f x := rfl

def Equiv.baseChangeEquiv : ρ.baseChange S ≃ᵣ σ.baseChange S :=
  .ofLinearEquiv (LinearEquiv.baseChange R S V W e.toLinearEquiv) (e.toIntertwiningMap.baseChangeMap S).comm

@[simp] theorem Equiv.baseChangeEquiv_tmul (s : S) (x : V) :
    e.baseChangeEquiv S (s ⊗ₜ x) = s ⊗ₜ e x := rfl

@[simp] theorem Equiv.symm_baseChangeEquiv :
    (e.baseChangeEquiv S).symm = e.symm.baseChangeEquiv S := rfl

end

variable [Group G]
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ →ᵣ σ) (e : ρ ≃ᵣ σ)

include e in
lemma Equiv.ker_eq : ρ.ker = σ.ker := SetLike.ext fun g => e.apply_eq_one_iff g

def IntertwiningMap.dualIntertwining : σ.dual →ᵣ ρ.dual :=
  .ofLinearMap f.toLinearMap.dualMap (fun g x => LinearMap.ext fun y =>
    congrArg x (f.comm g⁻¹ y).symm)

@[simp] theorem IntertwiningMap.dualIntertwining_apply (x : Module.Dual R W) (y : V) :
    f.dualIntertwining x y = x (f y) := rfl

def Equiv.dualEquiv : σ.dual ≃ᵣ ρ.dual :=
  .ofLinearEquiv e.toLinearEquiv.dualMap e.toIntertwiningMap.dualIntertwining.comm

@[simp] theorem Equiv.dualEquiv_apply (x : Module.Dual R W) (y : V) :
    e.dualEquiv x y = x (e y) := rfl

end Representation

namespace Representation
open _root_.Representation

variable {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ →ᵣ σ) (e : ρ ≃ᵣ σ)

def IntertwiningMap.invariantsMap : ρ.invariants →ₗ[R] σ.invariants :=
  f.toLinearMap.restrict (fun _ h g => (f.comm g _).symm.trans (congrArg f (h g)))

@[simp] theorem IntertwiningMap.invariantsMap_coe (x : ρ.invariants) :
    (f.invariantsMap x : W) = f x := rfl

def Equiv.invariantsEquiv : ρ.invariants ≃ₗ[R] σ.invariants where
  __ := e.toIntertwiningMap.invariantsMap
  invFun := e.symm.toIntertwiningMap.invariantsMap
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

@[simp] theorem Equiv.invariantsEquiv_coe (x : ρ.invariants) :
    (e.invariantsEquiv x : W) = e x := rfl

@[simp] theorem Equiv.symm_invariantsEquiv :
    e.invariantsEquiv.symm = e.symm.invariantsEquiv := rfl

lemma invariants_pull {H : Type*} [Group H] (φ : H →* G) (hφ : Function.Surjective φ)
    (ρ : Representation R G V) :
    (ρ.pull φ).invariants = ρ.invariants := by
  ext x
  simp only [mem_invariants, pull_apply]
  symm
  exact hφ.forall

end Representation

open TensorProduct.AlgebraTensorModule

namespace Representation
open _root_.Representation

variable {R G V W : Type*} [CommSemiring R] [Monoid G]
    [AddCommMonoid V] [AddCommMonoid W] [Module R V] [Module R W]
    (S : Type*) [CommSemiring S] [Algebra R S]

section

variable (T : Type*) [CommSemiring T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (ρ : Representation R G V)

/-- Transitivity of base change. -/
def baseChangeBaseChange :
    (ρ.baseChange S).baseChange T ≃ᵣ ρ.baseChange T :=
  .ofLinearEquiv (cancelBaseChange R S T T V) (by
    intro g x
    induction x with
    | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | tmul t y =>
      induction y with
      | add _ _ ih₁ ih₂ =>
        rw [_root_.TensorProduct.tmul_add]
        simp only [map_add, ih₁, ih₂]
      | tmul => simp)

@[simp] theorem baseChangeBaseChange_tmul (t : T) (s : S) (x : V) :
    ρ.baseChangeBaseChange S T (t ⊗ₜ (s ⊗ₜ x)) = (s • t) ⊗ₜ x :=
  cancelBaseChange_tmul ..

@[simp] theorem baseChangeBaseChange_symm_tmul (t : T) (x : V) :
    (ρ.baseChangeBaseChange S T).symm (t ⊗ₜ x) = t ⊗ₜ (1 ⊗ₜ x) :=
  cancelBaseChange_symm_tmul ..

end

variable (ρ : Representation R G V) (σ : Representation R G W)

/-- Base change commutes with tensor product. -/
def baseChangeTprod :
    (ρ.tprod σ).baseChange S ≃ᵣ (ρ.baseChange S).tprod (σ.baseChange S) :=
  .ofLinearEquiv (distribBaseChange R S V W) (by
    intro g x
    induction x with
    | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | tmul s y =>
      induction y with
      | add _ _ ih₁ ih₂ =>
        rw [_root_.TensorProduct.tmul_add]
        simp only [map_add, ih₁, ih₂]
      | tmul => simp)

@[simp] theorem baseChangeTprod_tmul (s : S) (x : V) (y : W) :
    baseChangeTprod S ρ σ (s ⊗ₜ (x ⊗ₜ y)) = (s ⊗ₜ x) ⊗ₜ (1 ⊗ₜ y) :=
  distribBaseChange_tmul ..

@[simp] theorem baseChangeTprod_symm_tmul (s t : S) (x : V) (y : W) :
    (baseChangeTprod S ρ σ).symm ((s ⊗ₜ x) ⊗ₜ (t ⊗ₜ y)) = (s * t) ⊗ₜ (x ⊗ₜ y) :=
  distribBaseChange_symm_tmul ..

lemma baseChange_pull {H : Type*} [Monoid H] (φ : H →* G) :
    (ρ.pull φ).baseChange S = (ρ.baseChange S).pull φ := rfl

end Representation

end OAI.NumberTheory.BirchSwinnertonDyer
