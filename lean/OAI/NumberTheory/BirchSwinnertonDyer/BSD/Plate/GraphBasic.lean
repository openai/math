module
public import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import Mathlib.Basic.Complex.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ExtQ.ExtQ

/-!
# Rational systems with graph actions

For rational Betti cohomology we want a single system that records
both the mixed Hodge structure and the Galois actions at all primes.
The system must also retain their action on extensions.

The spaces are rational. Transport along edges is only complex
linear. A morphism has to respect *all* the actions simultaneously.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open scoped TensorProduct
open ExtQ Function

/-- Directed graph with a scalar parameter (Tate action) per edge. -/
structure Mesh where
  V : Type
  E : V → V → Type
  wave : ∀ {v w}, E v w → ℂˣ

/-- Morphism of meshes. -/
structure Mesh.Map (G H : Mesh) where
  vert : G.V → H.V
  edge : ∀ {v w}, G.E v w → H.E (vert v) (vert w)
  wave {v w} (e : G.E v w) : H.wave (edge e) = G.wave e

/-- Finite-dimensional rational spaces, at vertices, with complex-linear transports.
No relations between the transports are required. -/
structure Cord (G : Mesh) where
  fiber : G.V → Type
  [add : ∀ v, AddCommGroup (fiber v)]
  [mod : ∀ v, Module ℚ (fiber v)]
  [finite : ∀ v, Module.Finite ℚ (fiber v)]
  fly : ∀ {v w}, G.E v w → (ℂ ⊗[ℚ] fiber v) ≃ₗ[ℂ] (ℂ ⊗[ℚ] fiber w)

namespace Cord

variable {G H : Mesh} (X Y Z : Cord G)

instance : CoeFun (Cord G) (fun _ => G.V → Type) where
  coe := fiber

attribute [instance] add mod finite

/-- The morphism predicate on rational maps. -/
structure Hom (f : ∀ v, X v →ₗ[ℚ] Y v) : Prop where
  comm {v w} (e : G.E v w) (x) :
    (f w).baseChange ℂ (X.fly e x) = Y.fly e ((f v).baseChange ℂ x)

/-- Morphism predicate applied to isomorphisms. -/
abbrev Over (f : ∀ v, X v ≃ₗ[ℚ] Y v) : Prop :=
  X.Hom Y fun v => (f v).toLinearMap

/-- Pairing of cords. -/
structure Pair (f : ∀ v, X v →ₗ[ℚ] Y v →ₗ[ℚ] Z v) : Prop where
  comm {v w} (e : G.E v w) (x y) :
    ext₂ ℂ (f w) (X.fly e x) (Y.fly e y) = Z.fly e (ext₂ ℂ (f v) x y)

/-- Stability of a subsystem; transports must identify the subspaces exactly. -/
structure Stable (p : ∀ v, Submodule ℚ (X v)) : Prop where
  mem {v w} (e : G.E v w) (x) :
    X.fly e x ∈ (p w).baseChange ℂ ↔ x ∈ (p v).baseChange ℂ

/-- Invariant vector. -/
structure Fixed (x : ∀ v, X v) : Prop where
  eq {v w} (e : G.E v w) : X.fly e (emb ℂ (x v)) = emb ℂ (x w)

/-- Short exact sequence. -/
structure Seq (i : ∀ v, X v →ₗ[ℚ] Y v) (p : ∀ v, Y v →ₗ[ℚ] Z v) : Prop where
  left : X.Hom Y i
  right : Y.Hom Z p
  inj (v) : Injective (i v)
  ex (v) : Function.Exact (i v) (p v)
  surj (v) : Surjective (p v)

/-! ## Operations -/

/-- Tate twist. -/
@[instance_reducible] def twist (n : ℤ) : Cord G where
  fiber := X
  fly e := (X.fly e).trans (LinearEquiv.smulOfUnit (G.wave e ^ n))

/-- Restriction along mesh map. -/
@[instance_reducible] def restrict (m : H.Map G) : Cord H where
  fiber v := X (m.vert v)
  fly e := X.fly (m.edge e)

section
variable (G)

/-- Constant system. -/
@[instance_reducible] def const (A : Type) [AddCommGroup A] [Module ℚ A] [Module.Finite ℚ A] :
    Cord G where
  fiber _ := A
  fly _ := LinearEquiv.refl _ _

abbrev unit : Cord G := const G ℚ

abbrev tate (n : ℤ) : Cord G := (unit G).twist n

end

/-- Transport to new underlying spaces via isomorphisms. -/
@[instance_reducible] def map {W : G.V → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℚ (W v)]
    (u : ∀ v, X v ≃ₗ[ℚ] W v) : Cord G where
  fiber := W
  finite v := Module.Finite.equiv (u v)
  fly {v w} e := ((u v).baseChange ℚ ℂ _ _).symm.trans
    ((X.fly e).trans ((u w).baseChange ℚ ℂ _ _))

/-- Tensor product. -/
@[instance_reducible] def tensor : Cord G where
  fiber v := X v ⊗[ℚ] Y v
  fly e := (cross ℂ _ _).symm ≪≫ₗ
    TensorProduct.congr (X.fly e) (Y.fly e) ≪≫ₗ
    cross ℂ _ _

/-- Binary direct sum. -/
@[instance_reducible] def prod : Cord G where
  fiber v := X v × Y v
  fly e := TensorProduct.prodRight ℚ ℂ ℂ _ _ ≪≫ₗ
    (X.fly e).prodCongr (Y.fly e) ≪≫ₗ
    (TensorProduct.prodRight ℚ ℂ ℂ _ _).symm

/-- Finite product. -/
@[instance_reducible] def pi {ι : Type} [Finite ι] (W : ι → Cord G) : Cord G where
  fiber v := ∀ i, W i v
  fly e := BC.pi ℚ ℂ _ ≪≫ₗ
    LinearEquiv.piCongrRight (fun i => (W i).fly e) ≪≫ₗ
    (BC.pi ℚ ℂ _).symm

end Cord

namespace ExtQ
variable (k : Type) [Field k] [CharZero k]
variable (V W : Type) [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W]

/-- Internal Hom scalar extension. -/
@[no_expose] def arrows [Module.Finite ℚ V] :
    (k ⊗[ℚ] (V →ₗ[ℚ] W)) ≃ₗ[k] (k ⊗[ℚ] V →ₗ[k] k ⊗[ℚ] W) :=
  (IsBaseChange.linearMapLeftRight (TensorProduct.isBaseChange ..)
    (TensorProduct.isBaseChange ..)).equiv

variable {V W}

theorem arrows_emb [Module.Finite ℚ V] (f : V →ₗ[ℚ] W) :
    arrows k V W (emb k f) = f.baseChange k := by
  apply BC.hom_ext
  intro x
  simp [arrows, emb, IsBaseChange.equiv_tmul]
  exact IsBaseChange.linearMapLeftRightHom_comp_apply (TensorProduct.isBaseChange ..)
    (TensorProduct.mk ℚ k W 1) f x

/-- Quotient space scalar extension. -/
@[no_expose] def quotient (p : Submodule ℚ V) :
    ((k ⊗[ℚ] V) ⧸ (p.baseChange k)) ≃ₗ[k] k ⊗[ℚ] (V ⧸ p) :=
  Submodule.quotEquivOfEq _ _ (BC.ker_bc_mkQ k p).symm ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ (BC.bc_mkQ_surjective k p)

theorem quotient_mk (p : Submodule ℚ V) (x : k ⊗[ℚ] V) :
    quotient k p (Submodule.Quotient.mk x) = p.mkQ.baseChange k x := by
  simp [quotient]

end ExtQ

namespace Cord
variable {G : Mesh} (X Y : Cord G)

/-- Internal Hom, on the space of rational linear maps. -/
@[instance_reducible] def homObj : Cord G where
  fiber v := X v →ₗ[ℚ] Y v
  fly e := arrows ℂ _ _ ≪≫ₗ
    LinearEquiv.arrowCongr (X.fly e) (Y.fly e) ≪≫ₗ
    (arrows ℂ _ _).symm

abbrev dual := X.homObj (unit G)

theorem Stable.map_fly {X} {p} (hp : @Stable G X p) {v w} (e : G.E v w) :
    ((p v).baseChange ℂ).map (X.fly e).toLinearMap = (p w).baseChange ℂ := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  obtain ⟨x,rfl⟩ := (X.fly e).surjective x
  simp [hp.mem]

/-- Stable subspace. -/
@[instance_reducible] def sub (p) (h : X.Stable p) : Cord G where
  fiber v := p v
  fly e := BC.subspace ℂ _ ≪≫ₗ
    (X.fly e).ofSubmodules _ _ (h.map_fly e) ≪≫ₗ
    (BC.subspace ℂ _).symm

/-- Quotient by a stable subspace. -/
@[instance_reducible] def quot (p) (h : X.Stable p) : Cord G where
  fiber v := X v ⧸ p v
  fly e := (quotient ℂ _).symm ≪≫ₗ
    Submodule.Quotient.equiv _ _ (X.fly e) (h.map_fly e) ≪≫ₗ
    quotient ℂ _

/-! ## Extension classes -/

/-- Cochains representing extensions of X by Y.
Use end vertex coordinates on both sides (right-multiply
the off-diagonal block by inverse transport). -/
abbrev Edge :=
  ∀ ⦃v w⦄, G.E v w → (ℂ ⊗[ℚ] X w →ₗ[ℂ] ℂ ⊗[ℚ] Y w)

def delta : (∀ v, X v →ₗ[ℚ] Y v) →ₗ[ℚ] X.Edge Y where
  toFun f {_ _} e :=
    (Y.fly e).toLinearMap ∘ₗ (f _).baseChange ℂ ∘ₗ (X.fly e).symm.toLinearMap -
      (f _).baseChange ℂ
  map_add' f g := by funext v w e; apply LinearMap.ext; intro x; simp; abel
  map_smul' a f := by funext v w e; apply LinearMap.ext; intro x; simp [smul_sub, map_rat_smul]

theorem delta_fly (f : ∀ v, X v →ₗ[ℚ] Y v) {v w} (e : G.E v w) (x) :
    X.delta Y f e (X.fly e x) =
      Y.fly e ((f v).baseChange ℂ x) - (f w).baseChange ℂ (X.fly e x) := by
  simp [delta]

/- Keep the quotient construction abstract: this helps control
definitional equality cost. -/
structure ExtData where
  val : Type
  [add : AddCommGroup val]
  [mod : Module ℚ val]
  rep : X.Edge Y →ₗ[ℚ] val
  ker : rep.ker = (X.delta Y).range
  surj : Surjective rep

opaque extData : ExtData X Y := {
  val := X.Edge Y ⧸ (X.delta Y).range
  rep := Submodule.mkQ _
  ker := Submodule.ker_mkQ _
  surj := Submodule.mkQ_surjective _
}

/-- Classes of extensions of X by Y. -/
def Ext : Type := (extData X Y).val

instance : AddCommGroup (X.Ext Y) := (extData X Y).add

instance : Module ℚ (X.Ext Y) := (extData X Y).mod

def Ext.mk : X.Edge Y →ₗ[ℚ] X.Ext Y := (extData X Y).rep

theorem Ext.mk_surj : Surjective (Ext.mk X Y) := (extData X Y).surj

theorem Ext.ker_mk : (Ext.mk X Y).ker = (X.delta Y).range := (extData X Y).ker

theorem Ext.mk_eq_zero (r : X.Edge Y) :
    Ext.mk X Y r = 0 ↔ ∃ f, X.delta Y f = r := by
  rw [← LinearMap.mem_ker, Ext.ker_mk]
  rfl

theorem Ext.mk_eq (r s : X.Edge Y) :
    Ext.mk X Y r = Ext.mk X Y s ↔ ∃ f, X.delta Y f = r - s := by
  rw [← sub_eq_zero, ← map_sub, Ext.mk_eq_zero]

@[simp] theorem Ext.mk_delta (f : ∀ v, X v →ₗ[ℚ] Y v) :
    Ext.mk X Y (X.delta Y f) = 0 := (Ext.mk_eq_zero ..).mpr ⟨f,rfl⟩

theorem delta_eq_zero (f : ∀ v, X v →ₗ[ℚ] Y v) :
    X.delta Y f = 0 ↔ X.Hom Y f := by
  constructor
  · intro h
    refine ⟨fun e x => ?_⟩
    symm
    rw [← sub_eq_zero, ← delta_fly, h]
    exact LinearMap.zero_apply _
  · intro h
    funext v w e
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := (X.fly e).surjective x
    rw [delta_fly, h.comm, sub_self]
    rfl

end Cord

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
