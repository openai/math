module

public import OAI.NumberTheory.Langlands.AG.MiniEtale
public import OAI.NumberTheory.Langlands.AG.Extra
public import OAI.NumberTheory.Langlands.AG.MorphismsAPI
import OAI.NumberTheory.Langlands.AG.Diagonal
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Building mini-étale spaces over perfect-QP -/
namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space _root_.CategoryTheory

public lemma mini_sprout {k : Type} [Field k] [ChartedAPI k] [ChartedExtra k]
    [EtaleSourceAPI k]
    {X Y : Space k} {f : X ⟶ Y}
    (hs : FpqcSheaf X) (hc : CompactSpace X.Pt) (hy : PerfectQP Y)
    (hd : OpenImm (diagonal f))
    (cover : ∀ x : X.Pt, ∃ (U : Space k) (g : U ⟶ X), PQPChart (g ≫ f) ∧
      x ∈ Set.range (ptMap g)) :
    Charted X ∧ MiniEtale f := by
  have hcY := hy.charted
  have hDiag : Immersion (diagonal (toPt X)) :=
    Diag.comp Immersion hd.immersion hcY.diagonal
  have et {U : Space k} {g : U ⟶ X} (h : PQPChart (g ≫ f)) : Etale g :=
    Diag.cancel Etale h.etale hd.etale
  have q := hy
  obtain ⟨p,_,_,_,_⟩ := q
  constructor
  · apply Charted.of_charts p hs hDiag hc
    intro x
    obtain ⟨U,g,h,r⟩ := cover x
    exact ⟨_,g,⟨h.domain,et h⟩,r⟩

  · intro U u hu
    have := hu.domain.qcSepScheme
    have := hy.qcSepScheme
    refine ⟨hu.domain,EtaleSourceAPI.local_of (representable _) ?_⟩
    intro x
    obtain ⟨V,g,h,r⟩ := cover (ptMap u x)
    have sq := pb.isPullback g u
    refine ⟨_, pb.snd g u, ChartedAPI.etale_base (et h) sq,
      by rw [sq.flip.range_ptMap];exact r,?_⟩
    rw [← Category.assoc,← sq.w,Category.assoc]
    exact ChartedAPI.etale_comp (ChartedAPI.etale_base hu.etale sq.flip) h.etale

end OAI.NumberTheory.Langlands.AG
