module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.ModuleTop
public import OAI.NumberTheory.BirchSwinnertonDyer.RepBasic

/-!
# Constructors for finite continuous representations

For reps on finite modules with their module topology
(`[Module.Finite R X] [IsModuleTopology R X]`). These hypotheses
automatically propagate through our constructors, which are transparent at
reducible transparency (`X.baseChange S` has underlying space `S ⊗[R] X`,
etc.).

`open scoped OAI.NumberTheory.BirchSwinnertonDyer.BSD.ModuleTop` for topology instances on tensor products and
linear maps matching these constructors; intended for p-adic applications.
See ModuleTop.

Continuity of any morphism is automatic, so quite often we can just work
with the underlying `Representation`s (`X.ρ`). Simp typically reduces
projections to the underlying representation already; e.g. to simplify
`(X.tensor Y).ρ g (x ⊗ₜ y)`, use
`simp only [Representation.tprod_apply, TensorProduct.map_tmul]`. For
tensor induction on `t : X.tensor Y`, first `change X ⊗[R] Y at t`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ModuleTop RepNotation TensorProduct

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {X Y : CRep R G}

/-- A morphism of continuous representations as an intertwining map. -/
abbrev Hom.intertwine (f : X ⟶ Y) : X.ρ →ᵣ Y.ρ :=
  .ofLinearMap f.hom f.comm

variable [TopologicalSpace R]

section Morphism
variable [IsModuleTopology R X] [ContinuousSMul R Y]

abbrev Hom.ofModuleTopology (f : X →ₗ[R] Y)
    (h : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) : X ⟶ Y :=
  ⟨f, h, IsModuleTopology.continuous_of_linearMap f⟩

abbrev Hom.ofIntertwine (f : X.ρ →ᵣ Y.ρ) : X ⟶ Y :=
  Hom.ofModuleTopology f.toLinearMap f.comm

end Morphism

abbrev isoOfRepEquiv [IsModuleTopology R X] [IsModuleTopology R Y]
    (e : X.ρ ≃ᵣ Y.ρ) : X ≅ Y where
  hom := Hom.ofIntertwine e.toIntertwiningMap
  inv := Hom.ofIntertwine e.symm.toIntertwiningMap
  hom_inv_id := hom_ext e.symm_apply_apply
  inv_hom_id := hom_ext e.apply_symm_apply

section Twist

variable (χ : G →ₜ* R) (X Y) [ContinuousSMul R X] [ContinuousSMul R Y]

/-- Twist by a continuous character. -/
abbrev twist : CRep R G :=
  of (X.ρ.twist χ) <|
    (χ.continuous.comp continuous_fst).smul X.cont

lemma twist_ρ : (X.twist χ).ρ = X.ρ.twist χ := rfl

variable {X Y}

abbrev Hom.twist (f : X ⟶ Y) :
    X.twist χ ⟶ Y.twist χ :=
  ⟨f.hom, fun g x => by
    change f.hom (χ g • X.ρ g x) = χ g • Y.ρ g (f.hom x)
    rw [map_smul, f.comm], f.cont⟩

end Twist

variable [IsTopologicalRing R]

/-- Bundle a rep on a finite module with its module topology,
assuming only continuity of orbits. -/
abbrev ofModuleTopology {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [Module.Finite R M] [IsModuleTopology R M]
    (ρ : Representation R G M) (h : ∀ x : M, Continuous (fun g => ρ g x)) :
    CRep R G :=
  letI := _root_.IsModuleTopology.isTopologicalAddGroup R M
  of ρ (IsModuleTopology.continuous_family ρ h)

/-- Line with action through a character. -/
abbrev line (χ : G →ₜ* R) : CRep R G :=
  of (Representation.line χ) <|
    (χ.continuous.comp continuous_fst).mul continuous_snd

lemma line_ρ (χ : G →ₜ* R) : (line χ).ρ = Representation.line χ := rfl

variable [Module.Finite R X] [IsModuleTopology R X]
  [Module.Finite R Y] [IsModuleTopology R Y]

section Tensor
variable (X Y)

/-- Tensor product of finite continuous reps. -/
abbrev tensor : CRep R G :=
  ofModuleTopology (X.ρ.tprod Y.ρ) (fun t => by
    induction t with
    | tmul x y =>
      change Continuous (fun g => X.ρ g x ⊗ₜ[R] Y.ρ g y)
      exact Continuous.tmul R (continuous_ρ continuous_id' continuous_const)
        (continuous_ρ continuous_id' continuous_const)
    | add a b ha hb => simp only [map_add]; exact ha.add hb)

lemma tensor_ρ : (X.tensor Y).ρ = X.ρ.tprod Y.ρ := rfl

variable {X Y} {X' Y' : CRep R G} [Module.Finite R X'] [IsModuleTopology R X']
  [Module.Finite R Y'] [IsModuleTopology R Y']

abbrev Hom.tensor (f : X ⟶ X') (g : Y ⟶ Y') : X.tensor Y ⟶ X'.tensor Y' :=
  Hom.ofModuleTopology (TensorProduct.map f.hom g.hom)
    (fun σ t => (f.intertwine.tensor g.intertwine).comm σ t)

lemma Hom.tensor_hom (f : X ⟶ X') (g : Y ⟶ Y') :
    (f.tensor g).hom = TensorProduct.map f.hom g.hom := rfl

end Tensor

section BaseChange
variable (S : Type) [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [Algebra R S] [ContinuousSMul R S]
  (X)

/-- Extension of scalars on a finite continuous rep. -/
abbrev baseChange : CRep S G :=
  ofModuleTopology (X.ρ.baseChange S) (fun t => by
    induction t with
    | tmul s x =>
      change Continuous (fun g => s ⊗ₜ[R] X.ρ g x)
      exact Continuous.tmul R continuous_const (continuous_ρ continuous_id' continuous_const)
    | add a b ha hb => simp only [map_add]; exact ha.add hb)

lemma baseChange_ρ : (X.baseChange S).ρ = X.ρ.baseChange S := rfl

variable {X}

abbrev Hom.baseChange (f : X ⟶ Y) : X.baseChange S ⟶ Y.baseChange S :=
  Hom.ofModuleTopology (f.hom.baseChange S) (fun g t => by
    change (f.hom.baseChange S) ((X.ρ.baseChange S) g t) =
      (Y.ρ.baseChange S) g ((f.hom.baseChange S) t)
    change S ⊗[R] X at t
    induction t with
    | tmul s x =>
      simp only [Representation.baseChange_tmul, LinearMap.baseChange_tmul, f.comm]
    | add a b ha hb => simp only [map_add, ha, hb])

lemma Hom.baseChange_hom (f : X ⟶ Y) :
    (f.baseChange S).hom = f.hom.baseChange S := rfl

end BaseChange

section Dual
variable [IsTopologicalGroup G] (X Y) [Module.Free R X]

/-- Hom of finite continuous reps, with free source. -/
abbrev linHom : CRep R G :=
  ofModuleTopology (X.ρ.linHom Y.ρ) (fun f =>
    IsModuleTopology.continuous_linearMap _ (fun x => by
      change Continuous (fun g => Y.ρ g (f (X.ρ g⁻¹ x)))
      exact continuous_ρ continuous_id' <|
        (IsModuleTopology.continuous_of_linearMap f).comp
          (continuous_ρ continuous_id'.inv continuous_const)))

lemma linHom_ρ : (X.linHom Y).ρ = X.ρ.linHom Y.ρ := rfl

/-- Dual of a finite free continuous rep. -/
abbrev dual : CRep R G :=
  ofModuleTopology X.ρ.dual (fun f =>
    IsModuleTopology.continuous_linearMap _ (fun x => by
      change Continuous (fun g => f (X.ρ g⁻¹ x))
      exact (IsModuleTopology.continuous_of_linearMap f).comp
        (continuous_ρ continuous_id'.inv continuous_const)))

lemma dual_ρ : X.dual.ρ = X.ρ.dual := rfl

variable {X Y} [Module.Free R Y]

abbrev Hom.dual (f : X ⟶ Y) : Y.dual ⟶ X.dual :=
  Hom.ofModuleTopology f.hom.dualMap (fun g u => LinearMap.ext fun x =>
    congrArg u (f.comm g⁻¹ x).symm)

lemma Hom.dual_hom (f : X ⟶ Y) : f.dual.hom = f.hom.dualMap := rfl

end Dual

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
