module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Marker
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.PaintSource
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Ribbon
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Universal
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Curve.CurveOps
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.MuSteps
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.PaintRibbon
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.PointCycle.PaintUniversal

/-!
# Using PaintSource for both cycle-map applications
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.PaintSource

set_option autoImplicit false

open CategoryTheory NumberTheory.Langlands.AG Space

variable [Concrete] [LynFacts] [CurveAPI] [CurveBeam] [CoverCompactAPI] [CarouselTheory]

theorem universal [ProperBC] (w : PaintSource) : UniversalCycle where
  get {Y _ ℓ _} inv := by
    have v := CurveAPI.lyn Y
    let f := Lyn.π Y
    have := v.proper.finiteType.representable.scheme
    have c := v.snd f
    have := c.proper.finiteType.representable.scheme
    have e : diagonal f ≫ pb.snd f f = 𝟙 _ := rfl
    obtain ⟨a,g⟩ := w ((inv.pull f).pull (pb.snd f f))
      v.proper.separated.diagonal _ (fun j => c.off e j)
    apply PointCycle.painted inv a
    intro K t u sq
    refine g u (fun y hy => ?_)
    obtain ⟨s,l,r⟩ := sq.exists_lift (t ≫ diagonal f) (𝟙 _) rfl
    rw [c.pull_base sq e r l] at hy
    exact (Fact.out (p := ℓ.Prime)).not_dvd_one
      ((CurveAPI.lyn _).order_general r ((one_smul ℕ _).trans hy))

theorem ribbon [IntegralBC] [MarkerAPI] (w : PaintSource) : RibbonTheorem where
  get {ℓ _ k Ω _ _ _ _} inv {U j} hj hu {P f π u} sq := by
    have p := Fact.out (p := ℓ.Prime)
    have := (CurveAPI.lyn (spec k)).proper.finiteType.representable.scheme
    obtain ⟨m⟩ := MarkerAPI.marker hj.pt.isOpen_range (Set.range_nonempty _) p
    obtain ⟨a,g⟩ := w (inv.pull (Lyn.π _)) m.closed _ (fun j => m.off j)
    obtain ⟨b,s⟩ := Mu.compatible_basis (inv.pull u) π
    have su : Function.Surjective (ptMap (m.x ≫ Lyn.π _)) := by
      have : Subsingleton (spec k).Pt := (ptSpec _).injective.subsingleton
      exact fun _ => ⟨(ptSpec _).symm ⊥,Subsingleton.elim ..⟩
    refine painted_ribbon (inv.pull u) sq b s hj a (g _ ?_) m.finite su m.range
    intro y hy
    rw [map_nsmul,Pic.pull_cls,Lyn.pull_O1,← CurveAPI.pole _ 0] at hy
    have d := (CurveAPI.lyn (spec Ω)).order_general rfl hy
    exact p.not_dvd_one ((m.coprime.dvd_of_dvd_mul_left) (by simpa))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.PaintSource
