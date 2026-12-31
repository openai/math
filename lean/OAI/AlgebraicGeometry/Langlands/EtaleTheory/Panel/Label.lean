module

public import OAI.NumberTheory.Langlands.FRep.HTTrace
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Compare
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Hull.Evaluation
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Images

/-!
# Extracting de Rham compatibility of Galois representations

Assume filtered comparison, with the source filters spanned by
vectors that compare to G-invariants. Compare with `DdR` via
evaluation of period tensors at a chosen coefficient embedding.
Projection to the corresponding fibre preserves evaluation. Thus
the filtered comparison vectors are in the image of the filtered
fibre pieces. Conversely, full fibre dimension is known and comparison
is strict on the source, so this matches the whole filtrations. Apply
to traces.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Panel

open NumberTheory.Langlands

open Function Hull

set_option autoImplicit false

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (X : FRep ℚ_[p] G) (i : G →* Gp p)
    {D : Layers (QpBar p)} (P : Panel X D)

local notation "E" => QpBar p
local notation "Y" => X.baseChange (QpBar p)

@[expose] public def Based : Prop :=
  ∀ a, D.fil a ≤ Submodule.span E
    {x | x ∈ D.fil a ∧ ∀ g, both (i g) (X.ρ g) (P.φ x) = P.φ x}

private lemma put_period {z : Hull p X}
    (hz : ∀ g, both (i g) (X.ρ g) z = z) :
    put X z ∈ (Y).DdR i := by
  intro g
  exact (put_map X (X.ρ g) (BdR.rep i g) z).trans (congrArg (put X) (hz g))

namespace Based

variable {X i P} (h : Based X i P)
include h

open scoped TensorProduct in
public lemma admissible : (Y).DRAdmissible i := by
  let S := Submodule.span (E ⊗[ℚ_[p]] BdR p) ((Y).DdR i : Set (Board p X))
  have scale (b : BdR p) (x : Hull p X) (hx : put X x ∈ S) :
      put X (b • x) ∈ S := by
    rw [put_smul, ← PT.one_tmul_smul]
    exact S.smul_mem _ hx
  change S = ⊤
  apply top_unique
  rintro z -
  refine Hull.induct X z ?_ (fun _ _ => S.add_mem) (fun c _ => S.smul_of_tower_mem c)
  intro x
  induction P.span.ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  | smul b x _ hx => exact scale b x hx
  | mem x hx =>
    obtain ⟨x,rfl⟩ := hx
    induction h 0 (show x ∈ D.fil 0 by rw [D.zero]; trivial)
        using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add,map_add]; exact S.add_mem hx hy
    | smul b x _ hx =>
      rw [map_smul, ← algebraMap_smul (BdR p)]
      exact scale _ _ hx
    | mem x hx => exact Submodule.subset_span (put_period X i hx.2)

variable [PeriodRingFacts] (hi : IsOpen (Set.range i))
    (σ : Gp p) (τ : fixedBase i →ₐ[ℚ_[p]] QpBar p)
    (e : ∀ c, σ (τ c) = (c : QpBar p))

include hi e

set_option backward.isDefEq.respectTransparency.types false in
private lemma reach {a : ℤ} {x} (hx : x ∈ D.fil a) :
    ∃ y ∈ (Y).filteredFiber i τ a, read X σ y = P.φ x := by
  let S := (Y).filteredFiber i τ a
  have := fixedBase.finite hi
  have hx' := h a hx
  clear hx
  induction hx' using Submodule.span_induction with
  | zero => exact ⟨0,S.zero_mem,by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨x,hx,ex⟩ := hx
    obtain ⟨y,hy,ey⟩ := hy
    exact ⟨_,S.add_mem hx hy,by rw [map_add,map_add,ex,ey]⟩
  | smul b _ _ hx =>
    obtain ⟨x,hx,ex⟩ := hx
    obtain ⟨b,rfl⟩ := σ.surjective b
    exact ⟨_,S.smul_mem b hx,by rw [map_smulₛₗ,map_smul,ex]; rfl⟩
  | mem x hx =>
    have u := put_period X i hx.2
    have v := put_mem X ((P.strict _ _).mpr hx.1)
    have u' := PT.project_mem_of_stable _ (h.admissible.comparison hi).const τ u
    refine ⟨_,⟨⟨u',PT.project_mem (BdR.base i) τ _⟩,u',PT.project_mem_of_stable _ ?_ τ v⟩,?_⟩
    · intro b x hx
      have hh := PT.rmul_mem_fil (BdR.bar_mem_fil b.val) hx
      rw [zero_add] at hh
      exact hh
    · rw [read_project X σ τ e,read_put]

private lemma complete :
    Injective (fun x : (Y).DdRFiber i τ => read X σ x.val) ∧
    ∀ x : (Y).DdRFiber i τ, ∃ y, read X σ x.val = P.φ y := by
  have := P.finite
  have := h.admissible.finiteDdRFiber hi τ
  refine Images.match_of_finrank ((read X σ).comp ((Y).DdRFiber i τ).subtype)
    P.φ P.inj ?_ ?_
  · intro y
    obtain ⟨x,hx,he⟩ := h.reach hi σ τ e (show y ∈ D.fil 0 by rw [D.zero]; trivial)
    exact ⟨⟨x,hx.1⟩,he⟩
  · rw [h.admissible.finrank_DdRFiber hi τ, FRep.dim_baseChange, P.dim]
    rfl

private lemma filtered
    (u : (Y).Hom Y) (u₀ : Module.End ℚ_[p] X)
    (hu : u.toLinearMap = u₀.baseChange E)
    (f : D.Op)
    (comm : ∀ x, u₀.baseChange (BdR p) (P.φ x) = P.φ (f.fn x)) (a : ℤ) :
    σ ((Y).filteredTrace i τ a u) = f.trFil a := by
  have := P.finite
  obtain ⟨hinj, hs⟩ := h.complete hi σ τ e
  refine Images.trace ((read X σ).comp ((Y).filteredFiber i τ a).subtype)
    (P.φ.comp (D.fil a).subtype) (P.inj.comp (D.fil a).subtype_injective)
    ?_ σ.surjective ?_ ?_ (FRep.filteredFiberMap i τ a u) (f.part a) ?_
  · intro y
    obtain ⟨x,hx,he⟩ := h.reach hi σ τ e y.property
    exact ⟨⟨x,hx⟩,he⟩
  · exact fun x y q => Subtype.ext (congrArg (fun z : (Y).DdRFiber i τ => z.val)
      (@hinj ⟨x.val,x.property.1⟩ ⟨y.val,y.property.1⟩ q))
  · intro x
    obtain ⟨y,hy⟩ := hs ⟨x.val,x.property.1⟩
    refine ⟨⟨y,(P.strict _ _).mp ?_⟩,hy⟩
    rw [← hy]
    exact read_mem _ _ x.property.2.2
  · intro x y q
    change read X σ x.val = P.φ y.val at q
    change read X σ (PT.map u.toLinearMap LinearMap.id x.val) = P.φ (f.fn y.val)
    rw [hu,read_map,q,comm]

public lemma label
    (u : (Y).Hom Y) (u₀ : Module.End ℚ_[p] X)
    (hu : u.toLinearMap = u₀.baseChange E)
    (f : D.Op)
    (comm : ∀ x, u₀.baseChange (BdR p) (P.φ x) = P.φ (f.fn x)) (a : ℤ) :
    σ ((Y).labelTrace i τ u (-a)) = f.tr a := by
  have := P.finite
  rw [FRep.labelTrace,neg_neg,map_sub,
    h.filtered hi σ τ e u u₀ hu f comm,
    h.filtered hi σ τ e u u₀ hu f comm, f.tr_eq]

end Based

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Panel
