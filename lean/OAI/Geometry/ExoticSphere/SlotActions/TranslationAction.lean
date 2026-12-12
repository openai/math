import OAI.CategoryTheory.BigradedDG.Morita.CenterExtension
import OAI.Geometry.ExoticSphere.SlotActions.CircleTranslations

/-!
The geometric translation identity propagates along the slot action.
-/

namespace OAI

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

attribute [local irreducible] Cochain.coh Morita.QuasiFunctor.mapCohomology
  Morita.QuasiFunctor.compose

variable {S T : Morita.BundledCategory} {i : S ⥤ₕ T}

lemma Geometry.ExoticSphere.SlotActions.FractionCriterion.extendsCenter {D : Type}
    {G : Set (Morita.PolynomialRing D)} {a b}
    (f : Geometry.ExoticSphere.SlotActions.FractionCriterion G a b i) : i.ExtendsCenter := by
  refine Morita.BundledCategory.QuasiFunctor.ExtendsCenter.from_image f.dense ?_
  intro z x y u
  obtain ⟨p, hp, r, e⟩ := (f.homFractions x y).clearsDenominators u
  apply ((f.homFractions x y).action_bijective p hp).1
  dsimp only
  rw [← Morita.cohomComp_assoc, (b p).nat, Morita.cohomComp_assoc,
    ← Morita.cohomComp_assoc _ u, e, ← i.h_mul, z.nat, i.h_mul]

end

end OAI

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

namespace SlotActions
open Decomposition Skein.EnhancedSewing OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.IntertwinesCenters
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Charge.Collar Incidence Manifold.TorusGluing

attribute [local irreducible] Cochain.coh Morita.QuasiFunctor.mapCohomology

variable {p q : SlotSystem}

namespace TranslationAction

lemma tensor_intertwinesCenters (t : TranslationAction p) (v) :
    p.tensor.IntertwinesCenters ((t.slot v).tensorHom (t.slot v)) (t.slot v) :=
  fun _ => t.stack _ _ _

lemma leg_intertwinesCenters (t : TranslationAction p) {i} (d : IncidentSlots i) :
    (p.leg d).IntertwinesCenters ((t.vertex i).tensorHom (t.slot Skein.TorusSlopes.firstSlope))
      (t.vertex i) :=
  fun _ => t.leg d _ _

lemma turn_intertwinesCenters (t : TranslationAction p) (l v) :
    (p.turn l).IntertwinesCenters (t.slot v) (t.slot (transform l v)) :=
  t.turn l v

variable {j : ActionMap p.toSlotCategories q.toSlotCategories}

section
variable (t : TranslationAction q) (k : PreservesMark p q j)
variable (f : j.slots.underlying.FullyFaithful) (g : ∀ i, (j.vertices i).underlying.FullyFaithful)
include k

def pull : TranslationAction p where
  slot v := j.slots.pullCenter f (t.slot v)
  vertex i := (j.vertices i).pullCenter (g i) (t.vertex i)
  zero := by rw [t.zero,map_one]
  add _ _ := by rw [t.add,map_mul]
  vertex_unit i := (t.vertex_unit i).map _
  slot_vac v := vac_pull (j.slots.pull_intertwinesCenters f _) f k.vac (t.slot_vac v)
  vertex_vac i := vac_pull ((j.vertices i).pull_intertwinesCenters (g i) _) (g i) (k.vacV i) (t.vertex_vac i)
  stack v x y :=
    let u := j.slots.pull_intertwinesCenters f (t.slot v)
    square_pull k.stack (u.tensor u) u f (t.tensor_intertwinesCenters v) (x, y)
  leg {i} d x y :=
    let u := (j.vertices i).pull_intertwinesCenters (g i) (t.vertex i)
    square_pull (k.leg d) (u.tensor (j.slots.pull_intertwinesCenters f _)) u (g i) (t.leg_intertwinesCenters d) (x, y)
  turn l v := square_pull (k.turn l)
    (j.slots.pull_intertwinesCenters f _) (j.slots.pull_intertwinesCenters f _) f (t.turn_intertwinesCenters l v)

lemma pull_preservesTranslations : PreservesTranslations (t.pull k f g) t j :=
  ⟨fun _ => j.slots.pull_intertwinesCenters f _, fun i => (j.vertices i).pull_intertwinesCenters
      (g i) _⟩

end

variable (t : TranslationAction p) (k : PreservesMark p q j)
variable (f : j.slots.ExtendsCenter) (g : ∀ i, (j.vertices i).ExtendsCenter)

def push : TranslationAction q where
  slot v := f.center (t.slot v)
  vertex i := (g i).center (t.vertex i)
  zero := by rw [t.zero,map_one]
  add _ _ := by rw [t.add,map_mul]
  vertex_unit i := (t.vertex_unit i).map _
  slot_vac v := vac_push (f.center_intertwinesCenters _) k.vac (t.slot_vac v)
  vertex_vac i := vac_push ((g i).center_intertwinesCenters _) (k.vacV i) (t.vertex_vac i)
  stack v x y :=
    let u := f.center_intertwinesCenters (t.slot v)
    square_push k.stack (u.tensor u) u (f.retracts.tensor f.retracts)
      (t.tensor_intertwinesCenters v) (x, y)
  leg {i} d x y :=
    let u := (g i).center_intertwinesCenters (t.vertex i)
    square_push (k.leg d) (u.tensor (f.center_intertwinesCenters _)) u
      ((g i).retracts.tensor f.retracts) (t.leg_intertwinesCenters d) (x, y)
  turn l v := square_push (k.turn l)
    (f.center_intertwinesCenters _) (f.center_intertwinesCenters _) f.retracts (t.turn_intertwinesCenters l v)

lemma push_preservesTranslations : PreservesTranslations t (t.push k f g) j :=
  ⟨fun _ => f.center_intertwinesCenters _, fun i => (g i).center_intertwinesCenters _⟩

end TranslationAction

variable {H : Morita.PerfectHulls}

def PerfectLocalization.localizedTranslations {a : ActionLocalization H p}
    {E : SlotOperations (p.full H)}
    (w : PerfectLocalization a E) (t : TranslationAction w.perfectHull) :
    LocalizedTranslations w where
  raw := t.pull w.includeHullPreservesMark w.ff w.ffV
  perfectHull := t
  localizedHull := t.push w.localizeHullPreservesMark w.localizeHull_slot.extendsCenter (fun i => (w.localizeHull_vertex i).extendsCenter)
  includePerfect := t.pull_preservesTranslations _ _ _
  localizeHull := t.push_preservesTranslations _ _ _

variable {R : PhasedCategories} {F : Skein.TangleOperad.PerfectAction H R} {K : F.action.OperadLaws}
variable {r : HeightSplitting} {M : AnnularWords.Models} {P : SeamDecomposition r}
  {m : PlacementData M P} {b : CylinderOps}
variable {a : GeometricActions H R b m .bare}

def TranslationClasses.geometricTranslations (B : TranslationClasses K) (w : a.PerfectComparison K)
    {T} (h : m.Equivariant T) :
    GeometricTranslations w T :=
  let d := w.localizedTranslations (B.translationAction w h)
  ⟨B, h, d.raw, d.localizedHull, d.includePerfect, d.localizeHull⟩

end SlotActions

end

end OAI.Geometry.ExoticSphere
