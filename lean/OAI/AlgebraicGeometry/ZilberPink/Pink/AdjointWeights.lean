module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.HodgeWeights
import OAI.NumberTheory.Transcendence.Groups.Lie.Generate
import OAI.AlgebraicGeometry.ZilberPink.Pink.GroupQuotients

/-!
# Hodge weights on the adjoint representation

We use the Lie algebra itself as a type, and test type restrictions
and weight conditions on individual vectors.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

variable (G : QGrp)

abbrev ad := adjointRep G.sub

lemma ad_val (g : G) (X : G.lie) :
    (G.ad g X).val = G.mat g * X.val * G.mat g⁻¹ :=
  (congrArg Subtype.val (adjointRep_apply _ _)).trans (coe_lieConj _ _)

abbrev inLie : G.lie →ₗ[ℂ] G.Mat := G.lie.toSubmodule.subtype

/-- Portion of Lie algebra in the Lie algebra of a subgroup. -/
def slice (N : Subgroup (GL G.n ℂ)) : Submodule ℂ G.lie :=
  (lieOf N).toSubmodule.comap G.inLie

lemma slice_map {N : Subgroup (GL G.n ℂ)} (h : N ≤ G.sub) :
    (G.slice N).map G.inLie = (lieOf N).toSubmodule :=
  le_antisymm (Submodule.map_comap_le _ _) (fun _ hX => ⟨⟨_, lieOf_mono h hX⟩,hX,rfl⟩)

lemma ad_slice {N : Subgroup (GL G.n ℂ)} (g : G)
    (hg : g.val ∈ Subgroup.normalizer (N : Set (GL G.n ℂ))) {X : G.lie}
    (hX : X ∈ G.slice N) : G.ad g X ∈ G.slice N := by
  change (G.ad g X).val ∈ lieOf N
  rw [ad_val]
  exact conj_mem_lieOf_of_normalizer hg hX

end QGrp

namespace Hodge
variable {G H : QGrp} (h : Hodge G)

def adj : DeligneAction G.lie where
  act := G.ad.comp h.hom
  regular := coeffRegular_adjointRep.comp h.regular

lemma adj_mem_piece {i : DeligneAction.HodgeIndex} {X : G.lie} :
    X ∈ h.adj.piece i ↔ ∀ s, G.ad (h s) X = char i.1 i.2 s • X := h.adj.mem_piece

lemma adjEig_eq (p q : ℤ) :
    h.adjEig p q = (h.adj.piece (p,q)).map G.inLie := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro X ⟨hX,hc⟩
    refine ⟨⟨X,hX⟩, h.adj_mem_piece.mpr (fun s => Subtype.ext ?_), rfl⟩
    rw [G.ad_val]
    exact hc s
  · rintro _ ⟨X,hX,rfl⟩
    refine Submodule.subset_span ⟨X.property,fun s => ?_⟩
    exact (G.ad_val _ _).symm.trans (congrArg Subtype.val (h.adj_mem_piece.mp hX s))

lemma adjW_eq (n : ℤ) : h.adjW n = (h.adj.W n).map G.inLie := by
  simp [adjW, adjEig_eq, DeligneAction.W, part, iSup_prod, DeligneAction.HodgeIndex]

lemma adjF_eq (p : ℤ) : h.adjF p = (h.adj.F p).map G.inLie := by
  simp only [adjF, adjEig_eq, DeligneAction.F, Submodule.map_iSup, part, iSup_prod, DeligneAction.HodgeIndex]
  refine iSup_congr fun q => ?_
  rw [iSup_comm]

lemma types_iff :
    h.Types ↔ ∀ (i : DeligneAction.HodgeIndex) (X : G.lie), X ∈ h.adj.piece i → X ≠ 0 →
      -1 ≤ i.1 ∧ -1 ≤ i.2 ∧ i.1+i.2 ≤ 0 := by
  have inj : Function.Injective (Submodule.map G.inLie) :=
    Submodule.map_injective_of_injective Subtype.val_injective
  have bot (A : Submodule ℂ G.lie) : A.map G.inLie = ⊥ ↔ A = ⊥ := by rw [← inj.eq_iff, Submodule.map_bot]
  simp only [Types,adjEig_eq,ne_eq,bot]
  constructor
  · rintro a ⟨p,q⟩ X hX hne
    exact a p q ((Submodule.ne_bot_iff _).mpr ⟨X,hX,hne⟩)
  · intro a p q hne
    obtain ⟨X,hX,hne⟩ := (Submodule.ne_bot_iff _).mp hne
    exact a (p,q) X hX hne

variable {U : Subgroup (GL G.n ℂ)}

lemma weights_iff₁ (hU : U ≤ G.sub) :
    h.Weights U ↔ ∀ n, h.adj.W n =
      if n < -2 then ⊥
      else if n = -2 then G.slice U
      else if n = -1 then G.slice G.W
      else ⊤ := by
  have inj : Function.Injective (Submodule.map G.inLie) :=
    Submodule.map_injective_of_injective Subtype.val_injective
  refine forall_congr' fun n => ?_
  rw [h.adjW_eq, ← inj.eq_iff]
  split_ifs
  · rw [Submodule.map_bot]
  · rw [G.slice_map hU]
  · rw [G.slice_map (unipotentRadical_le _)]
  · rw [← LinearMap.range_eq_map, QGrp.inLie, Submodule.range_subtype]

structure Shape (U : Subgroup (GL G.n ℂ)) : Prop where
  types : h.Types
  low : h.adj.W (-2) = G.slice U
  mid : h.adj.W (-1) = G.slice G.W

lemma shape_iff_weights (hU : U ≤ G.sub) :
    h.Shape U ↔ h.Types ∧ h.Weights U := by
  rw [h.weights_iff₁ hU]
  constructor
  · rintro ⟨ht,hl,hm⟩
    refine ⟨ht, fun n => ?_⟩
    split_ifs with hn hlow hmid
    · refine h.adj.part_eq (fun i => i.1+i.2 ≤ n) _ (GradedSub.bot _) ?_
      intro i X hX hne
      have := h.types_iff.mp ht i X hX hne
      exact iff_of_false hne (by omega)
    · exact hlow.symm ▸ hl
    · exact hmid.symm ▸ hm
    · refine h.adj.part_eq (fun i => i.1+i.2 ≤ n) _ h.adj.internal.gradedSub_top ?_
      intro i X hX hne
      have := h.types_iff.mp ht i X hX hne
      exact iff_of_true trivial (by omega)
  · rintro ⟨ht,hw⟩
    exact ⟨ht, by simpa using hw (-2), by simpa using hw (-1)⟩

lemma graded_slice {N : Subgroup (GL G.n ℂ)}
    (hn : G.sub ≤ Subgroup.normalizer (N : Set (GL G.n ℂ))) :
    GradedSub h.adj.piece (G.slice N) :=
  h.adj.graded _ (fun _ _ hX => G.ad_slice _ (hn (h _).property) hX)

lemma Shape.test {h : Hodge G} (hs : h.Shape U) {i : DeligneAction.HodgeIndex} {X : G.lie}
    (hX : X ∈ h.adj.piece i) (hne : X ≠ 0) :
    -1 ≤ i.1 ∧ -1 ≤ i.2 ∧ i.1+i.2 ≤ 0 ∧
      (X ∈ G.slice U ↔ i.1+i.2 ≤ -2) ∧
      (X ∈ G.slice G.W ↔ i.1+i.2 ≤ -1) := by
  rw [← hs.low, ← hs.mid]
  obtain ⟨h₁,h₂,h₃⟩ := h.types_iff.mp hs.types i X hX hne
  exact ⟨h₁,h₂,h₃,h.adj.mem_part_iff hX hne _,h.adj.mem_part_iff hX hne _⟩

lemma shape_of_test
    (hn : G.sub ≤ Subgroup.normalizer (U : Set (GL G.n ℂ)))
    (ht : ∀ i (X : G.lie), X ∈ h.adj.piece i → X ≠ 0 →
      -1 ≤ i.1 ∧ -1 ≤ i.2 ∧ i.1+i.2 ≤ 0 ∧
        (X ∈ G.slice U ↔ i.1+i.2 ≤ -2) ∧
        (X ∈ G.slice G.W ↔ i.1+i.2 ≤ -1)) : h.Shape U where
  types := h.types_iff.mpr (fun i X hX hne =>
    let ⟨a,b,c,_⟩ := ht i X hX hne
    ⟨a,b,c⟩)
  low := h.adj.part_eq _ _ (h.graded_slice hn) (fun _ _ a b => (ht _ _ a b).2.2.2.1)
  mid := h.adj.part_eq _ _ (h.graded_slice G.theory.radical_normal) (fun _ _ a b => (ht _ _ a b).2.2.2.2)

lemma map_adj_piece (f : G.Hom H) (k : Hodge H) (e : ∀ t, k t = f (h t)) (i) :
    (h.adj.piece i).map f.d.toLinearMap ≤ k.adj.piece i :=
  h.adj.map_piece k.adj _ (fun t X => by
    change f.d (G.ad (h t) X) = H.ad (k t) (f.d X)
    rw [e, QGrp.ad, QGrp.ad, adjointRep_apply, adjointRep_apply]
    exact lieMap_conj ..) i

lemma map_adj_part (f : G.Hom H) (k : Hodge H) (e : ∀ t, k t = f (h t)) (p) :
    (part h.adj.piece p).map f.d.toLinearMap =
      f.d.toLinearMap.range ⊓ part k.adj.piece p :=
  h.adj.internal.strict_part k.adj.internal (h.map_adj_piece f k e) p

lemma map_adj_piece_eq (f : G.Hom H) (k : Hodge H) (e : ∀ t, k t = f (h t)) (i) :
    (h.adj.piece i).map f.d.toLinearMap =
      f.d.toLinearMap.range ⊓ k.adj.piece i :=
  h.adj.internal.strict k.adj.internal (h.map_adj_piece f k e) i
