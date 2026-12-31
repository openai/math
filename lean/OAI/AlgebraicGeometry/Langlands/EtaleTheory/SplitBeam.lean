module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverCompact
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CurveBeam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Margin
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Pane
public import OAI.NumberTheory.Langlands.AG.LineFacts
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Trim
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial

/-!
# Projective-line finiteness after splitting boundary sections
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Sh
set_option autoImplicit false

variable {X U Y S : Spc} {ℓ : ℕ}

lemma SplitBoundary.beam [Concrete] [IntegralBC] [IsScheme X] [IsScheme S]
    {f : X ⟶ S} {j : U ⟶ X} (b : SplitBoundary f j)
    (sep : Separated f) (hj : OpenImm j)
    {A : Sh etale X} (h : A.Constructible) (z : (A.pull j).Blank) :
    A.Beam f 0 := by
  refine Margin.beam (margin_of b.d b.over (fun p hp => ?_)) sep h
  have : p.Hit j := by
    rw [hit_immersion hj.immersion]
    by_contra n
    apply hp
    rw [← Set.mem_iUnion,← b.complement]
    exact n
  obtain ⟨q,rfl⟩ := this
  exact z q

lemma SplitBoundary.residue_cut [CurveBeam] [Concrete] [IntegralBC] [IsScheme S]
    [Fact ℓ.Prime] {f : X ⟶ S} {j : U ⟶ X} (b : SplitBoundary f j)
    (hf : Curve f) (hj : OpenImm j) (inv : InvertibleOn S ℓ) :
    ((residue etale X ℓ).cut (Spatial.chart hj)).Beam f 2 := by
  have := hf.proper.finiteType.locallyFiniteType.representable.scheme
  exact (rim_ses _ _).beam_left (CurveBeam.beam hf inv)
    (b.beam hf.proper.separated hj ((residue_lisse ..).constructible.rim _) (rim_blank _ _)) (by decide)

lemma SplitCompact.beam [CurveBeam] [Concrete] [IntegralBC] [LynFacts] [IsScheme S]
    [Fact ℓ.Prime] {j : U ⟶ Lyn S} {g : Y ⟶ U}
    (b : SplitCompact j g) (hj : OpenImm j) (inv : InvertibleOn S ℓ)
    {A : Sh etale (Lyn S)} (h : A.Extension j ((residue etale Y ℓ).image g 0)) :
    A.Beam (Lyn.π S) 2 := by
  have := (Lyn.facts S).proper.finiteType.locallyFiniteType.representable.scheme
  have := hj.scheme
  have hi := hj.base b.sq.flip
  intro t
  obtain ⟨a,e⟩ := pane ((residue etale b.C ℓ).cut_extension (Spatial.chart hi)) h
    b.sq b.finite hj.immersion (Lyn.π S) t
  exact (b.above.residue_cut b.curve hi inv t).sub a (fun p => (e p).injective)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
