module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocCh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ShImpl.SlotShGeneral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotPre
import OAI.NumberTheory.BirchSwinnertonDyer.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Square.Square
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CechCRT

/-!
# Slot localization

After localizing at a chart, the section complex of a sheaf is concentrated:
the localized Čech diagram inverts the chart. Global slot bounds thus apply
to the ordinary slot complex on each chart. For pullbacks we need this result
for pair slots.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2.ShImpl
open SharedCat _root_.HomologicalComplex HomologicalComplex Functor
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped Cut

variable {I T : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {W : Type} [AddCommGroup W] [PartialOrder W] (r : RayData I W T)
variable {C : Type*} [Category* C] [Abelian C]

variable [HasColimitsOfShape (Cut W) C] in
private def localField (R : ChDiagram T C) (c : Chart I) : ChDiagram T C :=
  r.loc R ⋙ (evaluation _ _).obj c

private lemma slot_exact [IsOrderedAddMonoid W] [IsDirectedOrder W]
    [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
    (R : ChDiagram T C) (ps : List (Cut T)) (n)
    (h : ∀ t, ((KSlot R ps).obj t).ExactAt n) (c d) :
    ((KSlot (localField r R c) ps).obj d).ExactAt n := by
  let F := slotFormal ps
  let Y := F.shifts.obj d ⋙ r.paths ⋙ (evaluation _ _).obj c ⋙
    (whiskeringRight _ _ _).obj R
  apply RayData.exactAt_colimit (isColimitOfPreserves F.cell.totalFunctor
    (pointwiseIsColimit Y.flip))
  intro w
  let τ := TMap.translate (r.bump c w)
  change ((KSlot (τ.functor ⋙ R) ps).obj d).ExactAt n
  apply (exactAt_iff_of_quasiIsoAt ((KSlot.precomp τ R ps).app d).hom n).mpr
  rw [show ps.map τ.cut = ps from List.map_id _]
  exact h _

variable {r} in
lemma localized [IsOrderedAddMonoid W] [IsDirectedOrder W]
    [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
    [LinearOrder I] {X : Sh I T C} (h : r.IsSheaf X) (c d) :
    InZero (((r.loc (RΓ X)).obj d).obj c) := by
  refine InZero.rel (A := (cech I).cochain (r.locChart d c X))
    ⟨inferInstance,(h.localizes d c).isLE⟩ (.iso ?_)
  exact (isColimitOfPreserves (cech I).cochainFunctor
    (pointwiseIsColimit (r.path d c ⋙ X))).coconePointUniqueUpToIso
      (colimit.isColimit _)

variable [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
variable {r} [LinearOrder I] {X : Sh I T C} {p q : Cut T}

private def chartIso (h : r.IsSheaf X) (c : Chart I) :
    H0 (localField r (RΓ X) c) ≅ X ⋙ (evaluation _ _).obj c :=
  isoWhiskerRight (r.locCohom (RΓ X) 0 ≪≫
    r.localization.mapIso (ΓzeroIso X) ≪≫ h.recon) ((evaluation _ _).obj c)

theorem cartSq (h : r.IsSheaf X) (hp : SlotNonneg (RΓ X) [p,q]) : CartSq X p q := by
  intro d
  apply IsPullback.of_forall_isPullback_app
  intro c
  refine CartSq.of_iso (p := p) (q := q) (fun t => ?_) (chartIso h c) d
  have w (t) : InZero ((localField r (RΓ X) c).obj t) := localized h c t
  exact (Square.pair_ge_iff (p := p) (q := q) rfl rfl rfl _ _ _ _
    (w _) (w _) (w _) (w _)).mp
      ((CochainComplex.isGE_iff _ _).mpr fun i hi => slot_exact r _ _ i (fun t =>
        (CochainComplex.isGE_iff _ _).mp (hp t) i hi) c _)

theorem cocartSq (h : r.IsSheaf X) (hp : SlotAcyclic (RΓ X) [p,q]) :
    CoCartSq X p q := by
  intro d
  apply IsPushout.of_forall_isPushout_app
  intro c
  refine CoCartSq.of_iso (p := p) (q := q) (fun t => ?_) (chartIso h c) d
  have w (t) : InZero ((localField r (RΓ X) c).obj t) := localized h c t
  exact ((Square.pair_acyclic_iff (p := p) (q := q) rfl rfl rfl _ _ _ _
    (w _) (w _) (w _) (w _)).mp
      (fun i => slot_exact r _ _ i (fun t => hp t i) c _)).2

end BSD.P2.ShImpl

end OAI.NumberTheory.BirchSwinnertonDyer
