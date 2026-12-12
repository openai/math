import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions
import OAI.Geometry.ExoticSphere.SlotActions.GeometricActions

/-!
Generation in the perfect hull gives a lift of the map on localized objects.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

attribute [local irreducible] Cochain.coh Morita.QuasiFunctor.mapCohomology
  Morita.QuasiFunctor.compose

lemma CategoryTheory.BigradedDG.Morita.BundledCategory.Generates.unit_center
    (b : Morita.FractionCalculus) {I : Type} {S : Morita.BundledCategory} {k : I → S}
    (g : S.Generates k) (z : S.Center)
    (step : ∀ i, IsUnit (z.at (k i))) : IsUnit z := by
  rw [Center.unit_iff]
  intro x
  rw [Morita.DegreeZeroEnd.unit_iff_invH, ← S.identity_h (z.at x).cls]
  apply (g.builtFrom x).invert_center b z S.identity.underlying
  rintro _ ⟨i, rfl⟩
  change Morita.IsInvertible (S.identity.mapCohomology _)
  rw [S.identity_h]
  exact (Morita.DegreeZeroEnd.unit_iff_invH _).mp (step i)

namespace Geometry.ExoticSphere.SlotActions
variable {H : Morita.PerfectHulls} {p q : SlotSystem}

lemma LocalizedActions.localScalars (a : LocalizedActions H p) (b : Morita.FractionCalculus) :
    a.localizedHull.LocalScalars where
  slot n :=
    a.includeHull_gen.unit_center b _ (fun i => by
      rw [← a.includeHullPreservesMark.slot]
      exact ((Center.unit_iff _).mp (a.localized_localScalars.slot n) i).map _)
  vertex {j _} n :=
    (a.includeHull_genV j).unit_center b _ (fun i => by
      rw [← a.includeHullPreservesMark.vertex]
      exact ((Center.unit_iff _).mp (a.localized_localScalars.vertex n) i).map _)

end Geometry.ExoticSphere.SlotActions

namespace CategoryTheory.BigradedDG.Morita.PolynomialLocalization
variable {I J L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {D : Set (PolynomialRing L)}

def lift (b : FractionCalculus) (s : PolynomialLocalization A D) (t : PolynomialLocalization B D)
    {f} (j : Morita.QuasiFunctor A B f)
    (e : ∀ p i, j.mapCohomology (s.eval i p).val = (t.eval (f i) p).val) :
    LocalizationLift s.map (j.compose t.map) :=
  b.extendAlong s.isLocalization _ (by
    rintro _ ⟨p, n, rfl⟩ i
    have eq : (j.compose t.map).onEnd i (s.eval i p) = t.localizedEval (f i) p :=
      show (j.compose t.map).mapCohomology (s.eval i p).val = _ by
        rw [QuasiFunctor.compose_h, e]
        rfl
    rw [eq]; exact t.isUnit _ n)

end CategoryTheory.BigradedDG.Morita.PolynomialLocalization

namespace Geometry.ExoticSphere.SlotActions
variable {p q : SlotSystem} {j : ActionMap p.toSlotCategories q.toSlotCategories}

def PreservesMark.descendedMap (k : PreservesMark p q j) (b : Morita.FractionCalculus)
    (s : Localizations p) (t : Localizations q) : DescendedMap s t j :=
  let u := s.slot.lift b t.slot j.slots.underlying (fun f x => by
    rw [s.slot_pre, t.slot_pre]
    exact congrArg Morita.DegreeZeroEnd.cls (k.slot f x))
  let v (i) := (s.vertex i).lift b (t.vertex i) (j.vertices i).underlying (fun f x => by
    rw [s.vertex_pre, t.vertex_pre]
    exact congrArg Morita.DegreeZeroEnd.cls (k.vertex i f x))
  ⟨u.lift, fun i => (v i).lift, u.commutes, fun i => (v i).commutes⟩

end Geometry.ExoticSphere.SlotActions

end

end OAI
