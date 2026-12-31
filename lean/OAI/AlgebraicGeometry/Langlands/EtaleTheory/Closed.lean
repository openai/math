module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomSupport
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Support along a closed immersion -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Function CategoryTheory NumberTheory.Langlands.AG Space

variable {X Y : Spc} {f : X ⟶ Y}

lemma open_etChart (h : OpenImm f) : etale.Chart f := etChart h.etale

lemma embedded_open (h : OpenImm f) : etale.Embedded f := by
  have := h.mono
  exact Site.embedded_chart (open_etChart h)

section

variable [IntegralBC] [IsScheme Y]

lemma closedEmbed_integral (h : IntegralMap f)
    (i : Injective (fun p : etale.Pt X => p.map f)) :
    etale.ClosedEmbed f where
  inj := i
  review A := IntegralBC.review h A i
  support A := IntegralBC.supported h A 0
  higher := IntegralBC.higher h

lemma closedEmbed (h : ClosedImm f) : etale.ClosedEmbed f := by
  have := h.mono
  exact closedEmbed_integral h.finiteMap.integralMap (Site.Pt.map_inj_mono ..)

lemma embedded (h : Immersion f) : etale.Embedded f := by
  obtain ⟨Z,i,j,hi,hj,rfl⟩ := h
  have : IsScheme Z := hj.scheme
  exact (closedEmbed hi).embedded.comp (embedded_open hj)

end

namespace Site.Pt

variable {S : Site} [S.Geo] {p : S.Pt Y}

lemma Hit.loc (h : p.Hit f) : p.loc ∈ Set.range (ptMap f) := by
  obtain ⟨q,rfl⟩ := h
  rw [loc_map]
  exact Set.mem_range_self _

lemma hit_lft (h : LocallyFiniteType f) :
    p.Hit f ↔ p.loc ∈ Set.range (ptMap f) :=
  ⟨Hit.loc, S.lift_lft h p⟩

lemma hit_integral (h : IntegralMap f) :
    p.Hit f ↔ p.loc ∈ Set.range (ptMap f) :=
  ⟨Hit.loc, S.lift_integral h p⟩

lemma hit_immersion (h : Immersion f) :
    p.Hit f ↔ p.loc ∈ Set.range (ptMap f) :=
  hit_lft (by
    obtain ⟨_,_,_,hi,hj,rfl⟩ := h
    exact hi.finiteMap.finiteType.locallyFiniteType.comp
      hj.etale.smooth.locallyFinitePresentation.locallyFiniteType)

lemma hit_open (h : OpenImm f) :
    p.Hit f ↔ p.loc ∈ Set.range (ptMap f) :=
  hit_immersion h.immersion

lemma hit_closed (h : ClosedImm f) :
    p.Hit f ↔ p.loc ∈ Set.range (ptMap f) :=
  hit_immersion h.immersion

lemma hit_compl (h : ClosedImm f) {Z : Spc} {j : Z ⟶ Y} (hj : OpenImm j)
    (e : Set.range (ptMap j) = (Set.range (ptMap f))ᶜ) (p : S.Pt Y) :
    p.Hit j ↔ ¬ p.Hit f := by
  rw [hit_open hj, hit_closed h,e,Set.mem_compl_iff]

end Site.Pt

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
