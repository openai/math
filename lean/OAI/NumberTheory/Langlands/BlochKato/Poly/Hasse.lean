module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.View
public import OAI.NumberTheory.Langlands.BaseExtend

/-!
# Coefficient-field descent: Hasse interface
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

structure Model (k G : Type) [Field k] [Group G] where
  V : Type
  [add : AddCommGroup V]
  [module' : Module k V]
  ρ : Representation k G V

namespace Model

open Langlands

attribute [instance] add module'

variable {k G : Type} [Field k] [Group G] (X Y : Model k G)

instance : CoeSort (Model k G) Type := ⟨V⟩
attribute [coe] V

abbrev of {V : Type} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : Model k G := ⟨V, ρ⟩

def Iso : Prop := Nonempty (X.ρ.Equiv Y.ρ)

@[refl] lemma Iso.refl : X.Iso X := ⟨.refl _⟩
@[symm] lemma Iso.symm {X Y : Model k G} : X.Iso Y → Y.Iso X
  | ⟨e⟩ => ⟨e.symm⟩
lemma Iso.trans {X Y Z : Model k G} : X.Iso Y → Y.Iso Z → X.Iso Z
  | ⟨e⟩, ⟨f⟩ => ⟨e.trans f⟩
instance : Trans (@Iso k G _ _) Iso Iso := ⟨Iso.trans⟩

@[instance_reducible]
def baseChange (l : Type) [Field l] [Algebra k l] : Model l G :=
  of (X.ρ.extendScalars l)

@[instance_reducible]
def map {l : Type} [Field l] (i : k →+* l) : Model l G :=
  letI := i.toAlgebra
  X.baseChange l

def mult (τ : FRep k G) : ℕ := τ.multIn X.ρ

structure Sound [TopologicalSpace G] : Prop where
  smooth : X.ρ.Smooth
  admissible : X.ρ.Admissible

lemma Iso.mult {X Y : Model k G} (h : X.Iso Y) (τ) : X.mult τ = Y.mult τ :=
  τ.multIn_congr h.some

lemma Sound.baseChange [TopologicalSpace G] {X : Model k G} (h : X.Sound)
    (l : Type) [Field l] [Algebra k l] : (X.baseChange l).Sound :=
  ⟨h.smooth.extendScalars l, h.admissible.extendScalars l⟩

lemma Sound.map [TopologicalSpace G] {X : Model k G} (h : X.Sound)
    {l : Type} [Field l] (i : k →+* l) : (X.map i).Sound :=
  letI := i.toAlgebra
  h.baseChange l

open scoped TensorProduct

lemma Iso.baseChange {X Y : Model k G} (h : X.Iso Y) (l : Type) [Field l] [Algebra k l] :
    (X.baseChange l).Iso (Y.baseChange l) := by
  obtain ⟨e⟩ := h
  refine ⟨.mk (e.toLinearEquiv.baseChange k l X Y) fun g => LinearMap.ext fun z => ?_⟩
  induction z using TensorProduct.inductionOn with
  | add _ _ ih jh => rw [map_add,map_add,ih,jh]
  | tmul a x =>
    exact congrArg (fun y => a ⊗ₜ[k] y) (DFunLike.congr_fun (e.isIntertwining' g) x)

lemma Iso.map {X Y : Model k G} (h : X.Iso Y) {l : Type} [Field l] (i : k →+* l) :
    (X.map i).Iso (Y.map i) :=
  letI := i.toAlgebra
  h.baseChange l

lemma map_algebraMap (l : Type) [Field l] [Algebra k l] :
    X.map (algebraMap k l) = X.baseChange l := by
  have : (algebraMap k l).toAlgebra = ‹Algebra k l› := Algebra.algebra_ext _ _ fun _ => rfl
  exact congrArg (@baseChange k G _ _ X l _) this

lemma baseChange_baseChange (l t : Type) [Field l] [Field t]
    [Algebra k l] [Algebra l t] [Algebra k t] [IsScalarTower k l t] :
    ((X.baseChange l).baseChange t).Iso (X.baseChange t) := by
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange k l t t X
  refine ⟨.mk e fun g => LinearMap.ext fun z => ?_⟩
  induction z using TensorProduct.inductionOn with
  | add _ _ ih jh => rw [map_add,map_add,ih,jh]
  | tmul a y =>
    induction y using TensorProduct.inductionOn with
    | add _ _ ih jh => rw [TensorProduct.tmul_add,map_add,map_add,ih,jh]
    | tmul b x =>
      change e (a ⊗ₜ[l] (b ⊗ₜ[k] X.ρ g x)) = (X.baseChange t).ρ g (e (a ⊗ₜ[l] (b ⊗ₜ[k] x)))
      simp only [e, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
      rfl

lemma map_map {l t : Type} [Field l] [Field t] (i : k →+* l) (j : l →+* t) :
    ((X.map i).map j).Iso (X.map (j.comp i)) :=
  letI := i.toAlgebra
  letI := j.toAlgebra
  letI := (j.comp i).toAlgebra
  haveI : IsScalarTower k l t := IsScalarTower.of_algebraMap_eq' rfl
  X.baseChange_baseChange l t

lemma mult_map {l : Type} [Field l] (i : k →+* l) (τ : FRep k G) :
    (X.map i).mult (τ.map i) = X.mult τ :=
  letI := i.toAlgebra
  τ.multIn_extendScalars l X.ρ

end Model
end OAI.NumberTheory.Langlands.BlochKato.Poly

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

variable {E G : Type} [Field E] [NumberField E] [Group G]

variable (E G) in
abbrev Shadows := ∀ v : FinPlace E, Model v.Comp G

namespace Shadows

variable (m : Shadows E G)

def mult (x : View E) (χ : FRep ℂ G) : ℕ := ((m x.v).map x.cast).mult χ

variable [TopologicalSpace G]

structure Consistent : Prop where
  sound : ∀ v, (m v).Sound
  compat (x y : View E) : x.foot = y.foot → ∀ χ : FRep ℂ G, χ.OpenKer →
    m.mult x χ = m.mult y χ
  parity : (E →+* ℝ) → ∀ x χ, χ.OpenKer → HasAlt χ 1 → Even (m.mult x χ)

structure Realizes (s : Model E G) : Prop where
  sound : s.Sound
  iso : ∀ v : FinPlace E, (s.baseChange v.Comp).Iso (m v)

variable {m} {s : Model E G}

lemma Realizes.mult_eq (h : m.Realizes s) (x : View E) (χ) :
    (s.map x.foot).mult χ = m.mult x χ := by
  have e := (s.map_map (algebraMap E x.v.Comp) x.cast).symm
  rw [Model.map_algebraMap] at e
  exact (e.trans ((h.iso _).map _)).mult _

end Shadows

def HasseTheorem : Prop :=
  ∀ {E G : Type} [Field E] [NumberField E] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G],
    ∀ m : Shadows E G, m.Consistent →
    ∃ s : Model E G, m.Realizes s ∧ ∀ t, m.Realizes t → s.Iso t

end OAI.NumberTheory.Langlands.BlochKato.Poly
