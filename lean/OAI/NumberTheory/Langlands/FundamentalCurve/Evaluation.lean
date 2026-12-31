module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.DisplayMap.RestrictSh
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.Unrestricted
public import OAI.NumberTheory.Langlands.FundamentalCurve.BoardChart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.PullBase

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


/-!
# Evaluation on the unseparated curve

`fc:topos:evaluation`. We model sheaves on Y_c directly on the stage site.
See also `BoardChart` (chart criterion); the row colimit statement uses its universal
property on this slice.
-/

variable {k Z : Type} [CommRing k] [Group Z]
namespace Frame

variable (F : Frame k Z) {c d : Context Z}

theorem evalMap_sub {X Y : F.site.Test} {s : F.idx X ⟶ c} {t : F.idx Y ⟶ c}
    (u : c ⟶ d) (f : X ⟶ Y) (h : F.subst f ≫ t = s)
    (hu : F.subst f ≫ t ≫ u = s ≫ u) :
    F.evalMap f hu ≫ F.P.mult t u rfl (F.fiber Y) =
      F.P.mult s u rfl (F.fiber X) ≫ (F.P.map u).map (F.evalMap f h) := by
  unfold evalMap
  rw [Category.assoc, F.P.mult_nat, ← Category.assoc,
    ← F.P.assoc (F.subst f) t u h rfl rfl hu, DisplayMap.map_comp, Category.assoc]

noncomputable def evalSub (u : c ⟶ d) :
    ((F.sub false u).comp (F.eval d)).functor ≅ ((F.eval c).comp (F.P.map u)).functor :=
  let a (X : (F.stage false c).Test) :=
    asIso (F.P.mult (F.label X) u rfl (F.fiber (F.under X)))
  NatIso.ofComponents a (fun f =>
    F.evalMap_sub u _ (F.agrees_false f) (F.agrees_false ((F.sub false u).map f)))

theorem evalSub_app (u : c ⟶ d) (X : (F.stage false c).Test) :
    (F.evalSub u).hom.app X = F.P.mult (F.label X) u rfl (F.fiber (F.under X)) := rfl

variable [F.Vertical]

/-- Evaluation pullback to our Y_c slice presentation. Since the display map preserves
the underlying base, it preserves anything given from the base (see pullBaseIso), in
particular structural functions. -/
abbrev evaluation (c : Context Z) : (F.P.obj c).Sh ⥤ (F.stage false c).Sh :=
  (F.eval c).restrictSh

/-- Compatible with substitution. The comparison is pointwise the compositor of the
original pseudo-diagram (whose unit and associativity laws thus also give the coherence
for nested substitutions). -/
noncomputable def evaluationSub (u : c ⟶ d) :
    F.evaluation d ⋙ (F.sub false u).restrictSh ≅
      (F.P.map u).restrictSh ⋙ F.evaluation c :=
  DisplayMap.restrictShIso (F.evalSub u)

set_option backward.isDefEq.respectTransparency.types false in
theorem evaluation_allow (c : Context Z) :
    F.unrestricted.evaluation c ⋙ (F.allowStage false c).restrictSh = F.evaluation c := rfl

/-- When the fiber is full the right adjoint itself comes from a site map, and
the unit is an isomorphism. -/
abbrev evaluationAdj (h : F.FullAt c) :
    F.evaluation c ⊣ (F.returnHome h).restrictSh :=
  DisplayMap.restrictShAdjunction (F.evalAdj h)

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game
open Sites CategoryTheory

variable {k : Type} [Field k] {G : Ground} (g : Game G k)
variable (res : Bool) (c : Context G.Z)
local notation "F" => g.curve res

/-- Both kinds of adjunctions, hence preserves all colimits and limits. -/
theorem evaluation_exact :
    ((F).evaluation c).IsLeftAdjoint ∧ ((F).evaluation c).IsRightAdjoint :=
  ⟨inferInstance, inferInstance⟩

/-- Preserves global sections. -/
theorem evaluation_sections (X : ((F).P.obj c).Sh) :
    Function.Bijective
      (((F).eval c).functor.op.sectionsPrecomp :
        X.obj.sections → (((F).evaluation c).obj X).obj.sections) :=
  Functor.bijective_sectionsPrecomp _ _

theorem evaluation_ideals :
    Function.Bijective (fun I : ((F).P.obj c).Eqn => I.restrict ((F).eval c)) :=
  Display.Eqn.bijective_restrict_of_final _

theorem evaluation_opens :
    Function.Bijective (fun U : ((F).P.obj c).Patch => U.restrict ((F).eval c)) :=
  Display.Patch.bijective_restrict_of_final _

theorem fullAt_curve (h : res = false ∨ ∀ i j, c.part.r i j) : (F).FullAt c := by
  rcases h with rfl|h
  · exact fun _ => trivial
  · exact g.good_close res h

/-- Right adjoint also exact, unit is an iso. -/
theorem evaluationAdj_exact (h : (F).FullAt c) :
    IsIso ((F).evaluationAdj h).unit ∧
    ((F).returnHome h).restrictSh.IsLeftAdjoint ∧
    ((F).returnHome h).restrictSh.IsRightAdjoint :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
