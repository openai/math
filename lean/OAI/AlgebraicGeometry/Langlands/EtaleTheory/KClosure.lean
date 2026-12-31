module

public import OAI.NumberTheory.Langlands.AG.ChowLemma
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Residue
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverCompact
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Marker
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ProperConstructible.Arch
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cover
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CurveBeam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynBasis
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynBeam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Ribbon
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Universal
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ArchCore
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Heart.CurveHeart
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.KummerPaint
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynCore
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.MarginAbs
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.MuBound
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.PaintSource.PaintBridge
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.PaintDetect
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Line
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Residue

/-!
# Separator proofs for K

Dependencies as in statement headers. Early unconditional theorems: `EarlyClosure`.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Sh

set_option autoImplicit false

theorem curveBeam [Concrete] [ProperBC] [ResidueKunneth] [CurveAPI] [PicDescent] :
    CurveBeam := by
  refine Heart.curveBeam {
    c := fun b => (b.toResidue.H 2).comp (Mu.c b.inv)
    nom := fun b f x => ?_
    ker := fun b x h => ?_ }
  · rw [AddMonoidHom.comp_apply,Hom.pullH,Mu.pull_c,AddMonoidHom.comp_apply,Mu.Basis.pull_to]
    rfl
  · obtain ⟨y,e⟩ := (Mu.c_eq_zero b.inv x).mp
      ((b.bijective_to.H 2).injective (h.trans (map_zero _).symm))
    exact ⟨y,e.symm⟩

theorem lynBeam [Concrete] [ProperBC] [LynFacts] [CurveBeam] [CoverCompactAPI]
    [CarouselTheory] : LynBeam := by
  exact lyn_of_curve

theorem properConstructible [Concrete] [ProperBC] [LynFacts] [LynBeam] [ChowLemma] :
    ProperConstructible := by
  exact arch_of_lyn

theorem lynBasis [Concrete] [LynFacts] [CurveAPI] [CurveBeam] [PicDescent] :
    LynBasis := by
  constructor
  · intro ℓ _ K _ _ inv n i h h'
    have nz := inv.atField (𝟙 (spec K))
    refine Mu.powerVanish ?_ n
    by_cases t : i = 1
    · subst i
      exact Mu.vanish_lyn nz
    have s := (CurveBeam.beam (CurveAPI.lyn _) inv i).vanish (by omega) ⟨GeoFld.of K,𝟙 _⟩
    obtain ⟨ζ,hζ⟩ := Mu.primitive_exists ℓ nz
    let b := (Mu.Basis.ofRoot ζ hζ).pull (Lyn.π _)
    exact ((injective_edge_here _ (Lyn.π _) i).comp
      (b.bijective_to.H i).injective).subsingleton
  · intro _ ℓ _ K _ _ inv n
    have iv := (inv.pull (Lyn.π _)).pow (n+1)
    have v := CurveAPI.lyn (spec K)
    have := v.proper.finiteType.representable.scheme
    obtain ⟨ζ,hζ⟩ := Mu.primitive_exists ℓ (inv.atField (𝟙 (spec K)))
    let b := (Mu.Basis.ofRoot ζ hζ).pull (Lyn.π _)
    have e := (Nat.card_congr (Equiv.ofBijective _ (b.bijective_to.H 2))).trans
      (lyn_residue_card inv)
    refine Mu.powerBasis (Nat.finite_of_card_ne_zero (e.symm ▸ NeZero.ne ℓ)) e.le n _ ?_
    intro a ha
    obtain ⟨y,hy⟩ := (Mu.c_eq_zero iv _).mp ((map_nsmul _ _ _).trans ha)
    rw [← CurveAPI.pole _ 0] at hy
    exact v.order_general rfl hy.symm

theorem universalCycle [Concrete] [ProperBC] [LynFacts] [CurveAPI] [CurveBeam] [PicDescent]
    [CoverCompactAPI] [CarouselTheory] : UniversalCycle := by
  exact kummerPaint.universal

theorem ribbonTheorem [Concrete] [IntegralBC] [LynFacts] [CurveAPI] [CurveBeam] [PicDescent]
    [CoverCompactAPI] [CarouselTheory] [MarkerAPI] : RibbonTheorem := by
  exact kummerPaint.ribbon

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
