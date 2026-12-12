module

import Mathlib.Topology.Algebra.Group.Units
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalSubgroups
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean

/-!
# Matrix and group limits
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

lemma exists_lim_closed {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsClosedEmbedding f) (l : Filter ι) [l.NeBot] (g : ι → X) :
    (∃ x, Tendsto g l (𝓝 x)) ↔ ∃ y, Tendsto (fun i => f (g i)) l (𝓝 y) := by
  simp_rw [hf.tendsto_nhds_iff]
  refine ⟨by rintro ⟨x,h⟩; exact ⟨_,h⟩, ?_⟩
  rintro ⟨y,h⟩
  obtain ⟨x,rfl⟩ := hf.isClosed_range.mem_of_tendsto h (.of_forall (fun _ => ⟨_,rfl⟩))
  exact ⟨x,h⟩

lemma exists_lim_matrix {m n ι : Type} [Fintype n] (l : Filter ι) (f : ι → Matrix m n ℂ) :
    (∃ A, Tendsto f l (𝓝 A)) ↔
    ∀ x, ∃ y, Tendsto (fun i => f i *ᵥ x) l (𝓝 y) := by
  classical
  constructor
  · rintro ⟨A,h⟩ x
    exact ⟨_, ((continuous_id'.matrix_mulVec continuous_const).tendsto A).comp h⟩
  · intro h
    choose y hy using h
    refine ⟨.of (fun i j => y (Pi.single j 1) i), ?_⟩
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [mulVec_single_one] using! tendsto_pi_nhds.mp (hy (Pi.single j 1)) i

namespace QGrp

lemma closedEmbedding_std (G : QGrp) : IsClosedEmbedding G.std :=
  G.closed.isClosed_euclidean.isClosedEmbedding_subtypeVal

lemma exists_lim_iff {G : QGrp} {ι : Type}
    (l : Filter ι) [l.NeBot] (f : ι → G) :
    (∃ g, Tendsto f l (𝓝 g)) ↔
      (∃ A, Tendsto (fun i => G.mat (f i)) l (𝓝 A)) ∧
      (∃ B, Tendsto (fun i => G.mat (f i)⁻¹) l (𝓝 B)) := by
  have c : Continuous G.mat := Units.continuous_val.comp G.closedEmbedding_std.continuous
  refine ⟨fun ⟨_,h⟩ => ⟨⟨_,(c.tendsto _).comp h⟩,⟨_,(c.tendsto _).comp h.inv⟩⟩, ?_⟩
  rw [exists_lim_closed G.closedEmbedding_std, exists_lim_closed Units.isClosedEmbedding_embedProduct]
  rintro ⟨⟨A,hA⟩,⟨B,hB⟩⟩
  exact ⟨_,hA.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp hB)⟩

lemma Hom.closedEmbedding {G H : QGrp} (f : G.Hom H) (hf : Function.Injective f) :
    IsClosedEmbedding f := by
  obtain ⟨g,h₁,h₂⟩ := f.toIm.inverse ⟨fun _ _ h => hf (congrArg f.im.inc.hom h), f.surj_toIm⟩
  let e : G ≃ₜ f.im.group := ⟨⟨_,_,h₁,h₂⟩,f.toIm.continuous,g.continuous⟩
  exact .of_comp H.closedEmbedding_std.isEmbedding
    (f.im.group.closedEmbedding_std.comp e.isClosedEmbedding)
