module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Ink
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Targets
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Entree
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas.Fade
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Studio.Palette
import OAI.NumberTheory.Langlands.StalkSmooth
import OAI.NumberTheory.Langlands.AG.IntegralChart

/-! # Support property of de Rham first Chern classes -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG

public theorem support [Entree] (K : Type) [Field K] : (ink K).Support := by
  intro B E b _ s j hd
  clear * - b s j hd
  induction j using arrow_induction with
  | step f =>
    intro h n m l x k
    subst m
    have := qc b
    obtain ⟨P,d,⟨e⟩,c⟩ := Studio.find b.smooth s.L
    change cup (self full) B rfl x ((ink K).chern B s.L.cls) = 0
    erw [cup_comm, ink_chern B d.cover e]
    have hx := b.smooth.reduced (reduced_spec (aff K))
    exact (congrArg _ (Canvas.vanish B.hom d s e h hd hx c x k)).trans (smul_zero _)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
