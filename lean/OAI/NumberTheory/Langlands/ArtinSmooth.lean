module

public import Mathlib.RepresentationTheory.Invariants
public import OAI.NumberTheory.Langlands.FRep.OpenKer

/-!
# Smooth and admissible representations; multiplicities
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands

/-!
## Smooth and admissible representations

For Paper 9, in which the coefficients aren't always `ℂ`, and we'll be
interested especially in profinite groups. Just properties of unbundled
representations. "Admissible" here does not include "smooth".
-/

namespace OAI.NumberTheory.Langlands.Representation
open _root_.Representation

open Filter Topology

variable {k G H V : Type*} [Field k] [Group G] [Group H] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V)

/-- Restriction along a homomorphism. Just `ρ.comp i`, but typed as a representation. -/
abbrev along (i : H →* G) : Representation k H V :=
  ρ.comp i

/-- The fixed subspace. -/
abbrev fixed (S : Subgroup G) : Submodule k V :=
  (ρ.along S.subtype).invariants

lemma mem_fixed (S) (x) : x ∈ ρ.fixed S ↔ ∀ g ∈ S, ρ g x = x := Subtype.forall

lemma fixed_range (i : H →* G) : ρ.fixed i.range = (ρ.along i).invariants := by
  ext x
  rw [mem_fixed, mem_invariants]
  refine ⟨fun h g => h _ ⟨g, rfl⟩, ?_⟩
  rintro h _ ⟨g,rfl⟩; exact h g

variable [TopologicalSpace G]

/-- Every vector has open stabilizer. -/
def Smooth : Prop :=
  ∀ x, ∀ᶠ g in 𝓝 1, ρ g x = x

/-- Every open subgroup has finite dimensional fixed space. -/
def Admissible : Prop :=
  ∀ S : Subgroup G, IsOpen (S : Set G) → FiniteDimensional k (ρ.fixed S)

lemma admissible_of_finite [FiniteDimensional k V] : ρ.Admissible :=
  fun _ _ => inferInstance

variable {ρ} [TopologicalSpace H]

lemma Smooth.along (h : ρ.Smooth) (i : H →* G) (hi : Continuous i) :
    (ρ.along i).Smooth := by
  have t : Tendsto i (𝓝 1) (𝓝 1) := by simpa using hi.tendsto 1
  exact fun x => t.eventually (h x)

lemma Admissible.along (h : ρ.Admissible) (i : H →* G) (hi : IsOpenMap i) :
    (ρ.along i).Admissible := by
  intro S hS
  have e : (ρ.along i).fixed S = ρ.fixed (S.map i) := by
    ext x
    rw [mem_fixed, mem_fixed]
    constructor
    · rintro h' _ ⟨g, hg, rfl⟩
      exact h' g hg
    · exact fun h' g hg => h' _ ⟨g, hg, rfl⟩
  rw [e]
  exact h _ (hi _ hS)

end OAI.NumberTheory.Langlands.Representation

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G V : Type*} [Group G] [AddCommGroup V] [Module k V]

/-- Multiplicity by dimension of intertwiners (zero if infinite). -/
def multIn (τ : FRep k G) (ρ : Representation k G V) : ℕ :=
  Module.finrank k (τ.ρ.IntertwiningMap ρ)

lemma OpenKer.smooth [TopologicalSpace G] {τ : FRep k G} (h : τ.OpenKer) : τ.ρ.Smooth :=
  fun x => h.eventually.mono fun _ e => by rw [e]; rfl

end OAI.NumberTheory.Langlands.FRep

/-!
## Intertwiners into a level

An embedding which contains the image of every intertwiner from τ
induces an equivalence on spaces of intertwiners. This applies e.g. to
the fixed space for a normal subgroup contained in ker τ.
-/

namespace OAI.NumberTheory.Langlands.Representation
open _root_.Representation

variable {k G U V W : Type*} [Field k] [Group G]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {τ : Representation k G U} {ρ : Representation k G V} {σ : Representation k G W}

open IntertwiningMap

lemma llcomp_bijective (i : ρ.IntertwiningMap σ) (hi : Function.Injective i)
    (h : ∀ f : τ.IntertwiningMap σ, ∀ t, ∃ v, i v = f t) :
    Function.Bijective (llcomp τ ρ σ i) := by
  constructor
  · exact fun f g e => DFunLike.ext _ _ fun t => hi (DFunLike.congr_fun e t)
  · intro f
    choose v hv using h f
    let l : U →ₗ[k] V :=
      { toFun := v
        map_add' := fun x y => hi (by rw [hv, map_add, map_add, hv, hv])
        map_smul' := fun a x => hi (by rw [hv, map_smul, map_smul, hv]; rfl) }
    have hl (g : G) (x : U) : v (τ g x) = ρ g (v x) :=
      hi (by rw [hv, i.isIntertwining, hv, f.isIntertwining])
    exact ⟨⟨l, fun g => LinearMap.ext (hl g)⟩, DFunLike.ext _ _ hv⟩

def homIntoEquiv (i : ρ.IntertwiningMap σ) (hi : Function.Injective i)
    (h : ∀ f : τ.IntertwiningMap σ, ∀ t, ∃ v, i v = f t) :
    τ.IntertwiningMap ρ ≃ₗ[k] τ.IntertwiningMap σ :=
  LinearEquiv.ofBijective _ (llcomp_bijective i hi h)

variable (τ) in
def homIntoCongr (e : ρ.Equiv σ) :
    τ.IntertwiningMap ρ ≃ₗ[k] τ.IntertwiningMap σ :=
  homIntoEquiv e.toIntertwiningMap e.injective (fun _ _ => e.surjective _)

lemma map_mem_fixed_of_le_ker {S : Subgroup G} (h : S ≤ τ.ker)
    (f : τ.IntertwiningMap ρ) (x) : f x ∈ ρ.fixed S :=
  fun g => show ρ g.val (f x) = f x by
    rw [← f.isIntertwining, show τ g.val = 1 from h g.property]; rfl

/-- Passing from level to tower does not change multiplicity if ker τ contains S. -/
def homIntoTower (ρ : Representation k G V) {τ : Representation k G U} {S : Subgroup G} [S.Normal] (h : S ≤ τ.ker) :
    τ.IntertwiningMap (ρ.toInvariants S) ≃ₗ[k] τ.IntertwiningMap ρ :=
  homIntoEquiv ⟨(ρ.fixed S).subtype, fun _ => rfl⟩ Subtype.val_injective
    (fun f t => ⟨⟨f t, map_mem_fixed_of_le_ker h f t⟩, rfl⟩)

lemma intertwining_finite (τ : Representation k G U) (ρ : Representation k G V)
    [FiniteDimensional k U] [FiniteDimensional k V] :
    FiniteDimensional k (τ.IntertwiningMap ρ) :=
  FiniteDimensional.of_injective (toLinearMapl ..) (toLinearMap_injective _ _)

end OAI.NumberTheory.Langlands.Representation

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} {G V W : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}

lemma multIn_congr (τ : FRep k G) (e : ρ.Equiv σ) : τ.multIn ρ = τ.multIn σ :=
  (τ.ρ.homIntoCongr e).finrank_eq

lemma multIn_level (ρ : Representation k G V) {τ : FRep k G} {S : Subgroup G} [S.Normal]
    (h : S ≤ τ.ρ.ker) :
    τ.multIn (ρ.toInvariants S) = τ.multIn ρ :=
  (ρ.homIntoTower h).finrank_eq

lemma OpenKer.intertwining_finite [TopologicalSpace G] {τ : FRep k G}
    (h : τ.OpenKer) (hρ : ρ.Admissible) :
    FiniteDimensional k (τ.ρ.IntertwiningMap ρ) := by
  have := hρ _ h
  have := τ.ρ.intertwining_finite (ρ.toInvariants τ.ρ.ker)
  exact (ρ.homIntoTower (τ := τ.ρ) le_rfl).finiteDimensional

end OAI.NumberTheory.Langlands.FRep

/-!
## Smooth vectors of an arbitrary representation
-/

namespace OAI.NumberTheory.Langlands.Representation
open _root_.Representation

open Topology Filter

variable {k G H V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k G V)

def smoothVectors : Submodule k V where
  carrier := {x | ∀ᶠ g in 𝓝 1, ρ g x = x}
  zero_mem' := .of_forall fun _ => map_zero _
  add_mem' := fun hx hy => (hx.and hy).mono fun g ⟨h,h'⟩ => by rw [map_add,h,h']
  smul_mem' := fun a _ hx => hx.mono fun g h => by rw [map_smul, h]

def smoothPart : Representation k G ρ.smoothVectors :=
  ρ.subrepresentation _ (fun g x hx => by
    have t : Tendsto (fun h => g⁻¹ * h * g) (𝓝 1) (𝓝 1) := by
      have : Continuous (fun h => g⁻¹ * h * g) := by fun_prop
      simpa using this.tendsto 1
    change ∀ᶠ h in 𝓝 1, ρ h x = x at hx
    refine (t.eventually hx).mono fun h hh => ?_
    simpa [mul_assoc] using congrArg (ρ g) hh)

lemma smooth_smoothPart : ρ.smoothPart.Smooth := by
  rintro ⟨x,hx⟩
  exact (show ∀ᶠ g in 𝓝 1, ρ g x = x from hx).mono fun _ h => Subtype.ext h

variable [Group H] [TopologicalSpace H] (i : H →* G)

variable {U : Type*} [AddCommGroup U] [Module k U] {τ : Representation k H U}

/-- Passing to smooth vectors doesn't change intertwiners from a smooth
source, also after restricting along an open map. -/
def smoothPartHom (hi : IsOpenMap i) (h : τ.Smooth) :
    τ.IntertwiningMap (ρ.smoothPart.along i) ≃ₗ[k] τ.IntertwiningMap (ρ.along i) :=
  homIntoEquiv ⟨ρ.smoothVectors.subtype, fun _ => rfl⟩ Subtype.val_injective (fun f t => by
    have e : ∀ᶠ g in 𝓝 1, ρ g (f t) = f t := by
      have he : 𝓝 1 ≤ Filter.map i (𝓝 1) := by simpa using hi.nhds_le 1
      refine he (eventually_map.mpr ((h t).mono fun a ha => ?_))
      exact (f.isIntertwining _ _ a t).symm.trans (congrArg f ha)
    exact ⟨⟨_, e⟩, rfl⟩)

omit [TopologicalSpace H] in
/-- Fixed spaces for open subgroups. -/
def smoothPartFixed (hi : IsOpen (i.range : Set G)) :
    (ρ.along i).invariants ≃ₗ[k] ρ.smoothPart.fixed i.range where
  toFun x :=
    have h : ∀ g ∈ i.range, ρ g x = x.val := by rintro _ ⟨a, rfl⟩; exact x.property a
    have he : ∀ᶠ g in 𝓝 1, g ∈ i.range := hi.mem_nhds i.range.one_mem
    ⟨⟨x, he.mono h⟩, fun g => Subtype.ext (h _ g.property)⟩
  invFun x := ⟨x.val.val, fun g => congrArg Subtype.val (x.property ⟨i g, g, rfl⟩)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end OAI.NumberTheory.Langlands.Representation

/-!
## Representation on a level regarded as a quotient-group representation
-/

namespace OAI.NumberTheory.Langlands.Representation
open _root_.Representation

variable {k G H V W : Type*} [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (i : G →* H) (hi : Function.Surjective i)
    {S : Subgroup G} (hS : i.ker = S) (e : W ≃ₗ[k] ρ.fixed S)

include hi hS

theorem exists_descending :
    ∃ σ : Representation k H W, ∀ g x, (e (σ (i g) x)).val = ρ g (e x) := by
  subst S
  let q := QuotientGroup.quotientKerEquivOfSurjective i hi
  let f := ρ.quotientToInvariants i.ker
  refine ⟨(e.symm.conjAlgEquiv k).toMonoidHom.comp (f.comp q.symm.toMonoidHom), fun g x => ?_⟩
  change (e (e.symm (f (q.symm (q g)) (e x)))).val = _
  rw [q.symm_apply_apply, e.apply_symm_apply]
  rfl

/-- The fixed space representation transported through `e`, as a
representation of the quotient. -/
def descending : Representation k H W :=
  (ρ.exists_descending i hi hS e).choose

lemma descending_apply (g x) :
    (e (ρ.descending i hi hS e (i g) x)).val = ρ g (e x) :=
  (ρ.exists_descending i hi hS e).choose_spec g x

variable {U : Type*} [AddCommGroup U] [Module k U] (τ : Representation k H U)

/-- Maps into a level induce maps into the tower. -/
def fromLevel :
    τ.IntertwiningMap (ρ.descending i hi hS e) →ₗ[k]
      (τ.along i).IntertwiningMap ρ where
  toFun f := ⟨(ρ.fixed S).subtype ∘ₗ e.toLinearMap ∘ₗ f.toLinearMap,
    fun g => LinearMap.ext fun t => by
      change (e (f (τ (i g) t))).val = ρ g (e (f t))
      rw [f.isIntertwining, descending_apply]⟩
  map_add' f f' := DFunLike.ext _ _ fun t => congrArg Subtype.val (e.map_add (f t) (f' t))
  map_smul' a f := DFunLike.ext _ _ fun t => congrArg Subtype.val (map_smul e a (f t))

lemma fromLevel_bijective : Function.Bijective (ρ.fromLevel i hi hS e τ) := by
  constructor
  · exact fun _ _ he => DFunLike.ext _ _ fun t =>
      e.injective (Subtype.ext (DFunLike.congr_fun he t))
  · intro f
    have hk : S ≤ (τ.along i).ker := by
      rw [← hS]
      intro g hg
      change τ (i g) = 1
      rw [show i g = 1 from hg, map_one]
    let l := e.symm.toLinearMap ∘ₗ f.toLinearMap.codRestrict _ (map_mem_fixed_of_le_ker hk f)
    have hl (t) : (e (l t)).val = f t := congrArg Subtype.val (e.apply_symm_apply _)
    have he (h t) : l (τ h t) = ρ.descending i hi hS e h (l t) := by
      obtain ⟨g,rfl⟩ := hi h
      refine e.injective (Subtype.ext ?_)
      rw [descending_apply, hl, hl]
      exact f.isIntertwining _ _ g t
    exact ⟨⟨l, fun h => LinearMap.ext (he h)⟩, DFunLike.ext _ _ hl⟩

def fromLevelEquiv :
    τ.IntertwiningMap (ρ.descending i hi hS e) ≃ₗ[k]
      (τ.along i).IntertwiningMap ρ :=
  LinearEquiv.ofBijective _ (ρ.fromLevel_bijective i hi hS e τ)

lemma fromLevelEquiv_apply (f t) :
    ρ.fromLevelEquiv i hi hS e τ f t = (e (f t)).val := rfl

lemma fromLevelEquiv_symm_apply (f t) :
    (e ((ρ.fromLevelEquiv i hi hS e τ).symm f t)).val = f t :=
  DFunLike.congr_fun ((ρ.fromLevelEquiv i hi hS e τ).apply_symm_apply f) t

end OAI.NumberTheory.Langlands.Representation
