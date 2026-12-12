import OAI.CategoryTheory.BigradedDG.Morita.BimoduleFractions
import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions
import OAI.Geometry.ExoticSphere.SlotActions.PerfectHullActions

/-!
A central polynomial action gives a fraction criterion on morphisms of the slot and vertex
categories.
-/

/-! ## Central polynomial denominator fractions -/

namespace OAI

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.Geometry.ExoticSphere.Charge.Collar OAI.Geometry.ExoticSphere.Decomposition

attribute [local irreducible] Cochain.coh Morita.QuasiFunctor.mapCohomology
  Morita.QuasiFunctor.compose

namespace CategoryTheory.BigradedDG.Morita.FractionCriterion

variable {X X' Y Y' D : Type} [Zero X] [Zero X'] [Zero Y] [Zero Y']
variable {S : Set D} {a : D → X → X} {b : D → Y → Y} {f : X → Y}

lemma transport_iff
    {a' : D → X' → X'} {b' : D → Y' → Y'} {f' : X' → Y'}
    {l : X → X'} {r : Y → Y'}
    (hl : Bijective l) (hr : Bijective r)
    (zl : l 0 = 0) (zr : r 0 = 0) (eq : ∀ x, f' (l x) = r (f x))
    (ax : ∀ s x, l (a s x) = a' s (l x))
    (by' : ∀ s y, r (b s y) = b' s (r y)) :
    FractionCriterion S a b f ↔ FractionCriterion S a' b' f' := by
  refine ⟨fun h => h.transport hl hr zl zr eq ax by', fun h => ?_⟩

  constructor
  · intro s hs
    rw [← Bijective.of_comp_iff' hr, show r ∘ b s = b' s ∘ r from funext (by' s)]
    exact (h.action_bijective _ hs).comp hr
  · intro x hx
    obtain ⟨s, hs, p⟩ := h.kernel_torsion (l x) (by rw [eq, hx, zr])
    exact ⟨s, hs, hl.1 (by rw [ax, p, zl])⟩
  · intro y
    obtain ⟨s, hs, x', p⟩ := h.clearsDenominators (r y)
    obtain ⟨x, rfl⟩ := hl.2 x'
    exact ⟨s, hs, x, hr.1 (by rw [by', p, eq])⟩

lemma along_image {D' : Type} (T : Set D') (p : D' → D) :
    FractionCriterion (p '' T) a b f ↔ FractionCriterion T (a <| p ·) (b <| p ·) f := by
  constructor
  · intro h
    refine h.transportAlong bijective_id bijective_id rfl rfl (fun _ => rfl)
      (fun s t => s = p t) (by rintro _ ⟨t, m, rfl⟩; exact ⟨t, m, rfl⟩)
      (fun t m => ⟨_, ⟨t, m, rfl⟩, rfl⟩) ?_ ?_ <;> rintro _ t rfl _ <;> rfl
  · intro h
    refine h.transportAlong bijective_id bijective_id rfl rfl (fun _ => rfl)
      (fun t s => s = p t)
      (fun t m => ⟨_, ⟨t, m, rfl⟩, rfl⟩)
      (by rintro _ ⟨t, m, rfl⟩; exact ⟨t, m, rfl⟩) ?_ ?_ <;>
      rintro t _ rfl _ <;> rfl

end CategoryTheory.BigradedDG.Morita.FractionCriterion

namespace Geometry.ExoticSphere.SlotActions

variable {S T U : Morita.BundledCategory} {D : Type}

abbrev PolynomialAction (D : Type) (S : Morita.BundledCategory) :=
  Morita.PolynomialRing D →ₐ[ℂ] S.Center

namespace PolynomialAction

def evals (a : PolynomialAction D S) (x : S) :
    Morita.PolynomialRing D →ₐ[ℂ] Morita.CohomologyEnd S.underlying x :=
  (Morita.degreeZeroSubalgebra S.underlying x).val.comp ((Center.proj S x).comp a)

def palette (a : PolynomialAction D S) (G : Set (Morita.PolynomialRing D)) :
    Set (Morita.EndFamily S.underlying) :=
  (fun p x => a.evals x p) '' G

lemma ore (a : PolynomialAction D S) (G : Submonoid (Morita.PolynomialRing D)) :
    Morita.OreSystem (a.palette G) := by
  have e : a.palette G = Center.family S '' (G.map a : Set S.Center) :=
    Set.image_image (Center.family S) a G |>.symm
  rw [e]
  exact Center.ore _

end PolynomialAction

abbrev LocalizesHoms (G : Set (Morita.PolynomialRing D)) (a : PolynomialAction D S) (i : S ⥤ₕ T)
    (x y : S) :
    Prop :=
  Morita.FractionCriterion G (fun p h => (a p).cls y ⋄ h)
    (fun p h => i.mapCohomology ((a p).cls y) ⋄ h)
    (fun h : S.cohomology x y => i.mapCohomology h)

variable {G : Set (Morita.PolynomialRing D)} {a : PolynomialAction D S} {x y : S}

lemma localizesHoms_fellow {i j : S ⥤ₕ T} (p : CohomologyNatIso i j) :
    LocalizesHoms G a i x y ↔ LocalizesHoms G a j x y := by
  refine Morita.FractionCriterion.transport_iff bijective_id ((p.app x).transportHom_bijective
      (p.app y)) rfl (map_zero _)
    (fun h => (p.naturality h).transportHom.symm) (fun _ _ => rfl) ?_
  intro f h
  rw [Morita.CohomologyIso.transportHom_mul _ (p.app y), (p.naturality _).transportHom]

lemma localizesHoms_pre (i : S ⥤ₕ T) (j : T ⥤ₕ U) {b : PolynomialAction D T}
    (ff : i.underlying.FullyFaithful)
    (realizes_colors : ∀ p, i.mapCohomology ((a p).cls y) = (b p).cls (i.obj y)) :
    LocalizesHoms G a (j.after i) x y ↔ LocalizesHoms G b j (i.obj x) (i.obj y) := by
  refine Morita.FractionCriterion.transport_iff (l := i.mapCohomology) (ff x y) bijective_id
    (map_zero _) rfl
    (fun h => (j.after_h i h).symm) ?_ ?_
  · intro f h
    rw [i.h_mul, realizes_colors]
  · intro f h
    rw [QuasiFunctor.after_h, realizes_colors]; rfl

lemma localizesHoms_post (i : S ⥤ₕ T) (j : T ⥤ₕ U) (ff : j.underlying.FullyFaithful) :
    LocalizesHoms G a i x y ↔ LocalizesHoms G a (j.after i) x y := by
  refine Morita.FractionCriterion.transport_iff bijective_id (r := j.mapCohomology) (ff _ _) rfl
    (map_zero _)
    (j.after_h i) (fun _ _ => rfl) ?_
  intro f h
  rw [j.h_mul, QuasiFunctor.after_h]

/-- Comparing two localizations on a particular pair. -/
lemma localizesHoms_comparison (i : S ⥤ₕ T) (j : T ⥤ₕ U)
    (h : LocalizesHoms G a i x y) (k : LocalizesHoms G a (j.after i) x y) :
    Bijective (j.mapCohomology (x := i.obj x) (y := i.obj y)) := by
  have lift {w : T.cohomology (i.obj x) (i.obj y)} (p) :
      j.mapCohomology (i.mapCohomology ((a p).cls y) ⋄ w) =
      (j.after i).mapCohomology ((a p).cls y) ⋄ j.mapCohomology w := by rw [j.h_mul,QuasiFunctor.after_h]
  constructor

  · intro r s eq
    have nz : j.mapCohomology (r-s) = 0 := by rw [map_sub,eq,sub_self]
    obtain ⟨p, m, u, e⟩ := h.clearsDenominators (r-s)
    change i.mapCohomology ((a p).cls y) ⋄ (r-s) = i.mapCohomology u at e
    obtain ⟨q, n, d⟩ := k.kernel_torsion u (by rw [QuasiFunctor.after_h, ← e, lift, nz, map_zero])
    change (a q).cls y ⋄ u = 0 at d
    have ui : i.mapCohomology u = 0 :=
      (h.action_bijective q n).1 (by dsimp only; rw [← i.h_mul, d, map_zero, map_zero])
    exact sub_eq_zero.mp ((h.action_bijective p m).1 (by dsimp only; rw [e, ui, map_zero]))
  · intro w
    obtain ⟨p, m, u, e⟩ := k.clearsDenominators w
    obtain ⟨z, d⟩ := (h.action_bijective p m).2 (i.mapCohomology u)
    refine ⟨z, (k.action_bijective p m).1 ?_⟩
    apply Eq.trans _ e.symm
    dsimp only at d ⊢
    rw [← lift, d, QuasiFunctor.after_h]

section
variable {B : Morita.IndexedCategory S}

lemma loc_palette (a : PolynomialAction D S) (G : Submonoid (Morita.PolynomialRing D))
    (i : Morita.QuasiFunctor S.underlying B id) :
    Morita.IsLocalization (a.palette G) i ↔ ∀ x y, LocalizesHoms (T := B.bundled) G a
      ⟨_, i⟩ x y := by
  constructor
  · intro h x y
    exact (Morita.FractionCriterion.along_image _ _).mp (h.post x y)
  · intro h
    refine ⟨a.ore G, ?_, fun x y => (Morita.FractionCriterion.along_image _ _).mpr (h x y)⟩
    rintro _ ⟨p, m, rfl⟩ x
    exact (Morita.invertible_iff_isUnit _).mp ((Morita.invertible_iff_bijective _ _).mpr
        (fun y => (h y x).action_bijective p m))

abbrev PolynomialAction.tap (a : PolynomialAction D S) (G : Submonoid (Morita.PolynomialRing D))
    (i : Morita.QuasiFunctor S.underlying B id)
    (h : ∀ x y, LocalizesHoms (T := B.bundled) G a ⟨_, i⟩ x y) :
    Morita.PolynomialLocalization S.underlying (G : Set (Morita.PolynomialRing D)) where
  eval := a.evals
  degree p x := (a p).gr x
  target := B
  map := i
  isLocalization := (loc_palette a G i).mpr h

end

lemma localizesHoms_tap (a : PolynomialAction D S)
    (t : Morita.PolynomialLocalization S.underlying G)
    (matchup : ∀ y p, (t.eval y p).val = (a p).cls y) (x y) :
    LocalizesHoms (T := t.target.bundled) G a ⟨_, t.map⟩ x y := by
  have h := (Morita.FractionCriterion.along_image _ _).mp (t.isLocalization.post x y)
  dsimp only at h
  simp only [matchup] at h
  exact h

def slotDenominators : Submonoid (Morita.PolynomialRing Unit) where
  carrier := NonzeroPolynomials
  one_mem' := one_ne_zero
  mul_mem' := mul_ne_zero

def denominators {K : Type} (π : D → K) : Submonoid (Morita.PolynomialRing D) where
  carrier := Morita.NonvanishingPolynomials π
  one_mem' := by change MvPolynomial.rename π 1 ≠ 0; rw [map_one]; exact one_ne_zero
  mul_mem' {p q} hp hq := by
    change MvPolynomial.rename π (p*q) ≠ 0
    rw [map_mul]; exact mul_ne_zero hp hq

abbrev legDenominators (i) := denominators (incidentCap i)

lemma Localizations.localizesHoms_slot {p : SlotSystem} (t : Localizations p) (x y) :
    LocalizesHoms NonzeroPolynomials p.slot t.localize.slots x y :=
  localizesHoms_tap p.slot t.slot t.slot_pre x y

lemma Localizations.localizesHoms_vertex {p : SlotSystem} (t : Localizations p) (i x y) :
    LocalizesHoms (seamDenominators i) (p.vertex i) (t.localize.vertices i) x y :=
  localizesHoms_tap (p.vertex i) (t.vertex i) (t.vertex_pre i) x y

end Geometry.ExoticSphere.SlotActions

end

end OAI

/-! Fraction test at generating pairs implies test everywhere for an inverting op. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

namespace SlotActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open Charge.Collar Decomposition

attribute [local irreducible] Cochain.coh Morita.QuasiFunctor.mapCohomology
  Morita.QuasiFunctor.compose
variable {S T : Morita.BundledCategory} {D : Type} {I : Type*} {k : I → S}

lemma localizesHoms_everywhere (B : Morita.FractionCalculus)
    {G : Submonoid (Morita.PolynomialRing D)}
    {a : PolynomialAction D S} {i : S ⥤ₕ T}
    (inv : Morita.InvertsAll (a.palette G) i.underlying)
    (gen : S.Generates k)
    (test : ∀ u v, LocalizesHoms G a i (k u) (k v))
    (x y : S) : LocalizesHoms G a i x y := by
  let t := B.localize _ (a.ore G)
  let l : S ⥤ₕ t.target.bundled := ⟨_, t.map⟩
  let e := B.extendAlong t.isLocalization i.underlying inv
  let j : t.target.bundled ⥤ₕ T := ⟨_, e.lift⟩
  let p : CohomologyNatIso (j.after l) i := .ofDerivedIso _ _ e.commutes.1
  have sl (x y : S) : LocalizesHoms G a l x y := (loc_palette _ _ _).mp t.isLocalization x y
  have ff : j.underlying.FullyFaithful :=
    (gen.transOp l (fun _ h => h)).fullyFaithful j.underlying fun u v =>
      localizesHoms_comparison l j (sl ..) ((localizesHoms_fellow p).mpr (test u v))
  exact (localizesHoms_fellow p).mp ((localizesHoms_post l j ff).mp (sl x y))

variable {a : PolynomialAction D S} {b : PolynomialAction D T} {i : S ⥤ₕ T}

lemma fractionCriterion_of_test (B : Morita.FractionCalculus)
    {G : Submonoid (Morita.PolynomialRing D)}
    (done : S.IsComplete) (done' : T.IsComplete)
    (agree : ∀ p x, i.mapCohomology ((a p).cls x) = (b p).cls (i.obj x))
    (unit : ∀ p ∈ G, IsUnit (b p))
    (gen : S.Generates k)
    (gen' : T.Generates i.obj)
    (test : ∀ u v, LocalizesHoms G a i (k u) (k v)) :
    FractionCriterion (G : Set (Morita.PolynomialRing D)) a b i := by
  have hu (p) (hp : p ∈ G) (t) : IsUnit ((b p).at t) :=
    ((Center.unit_iff _).mp (unit p hp) t)
  have inv : Morita.InvertsAll (a.palette G) i.underlying := by
    rintro _ ⟨p, hp, rfl⟩ x
    exact (show i.underlying.onEnd x (a.evals x p) = ((b p).at (i.obj x)).val
      from agree p x).symm ▸ (Morita.DegreeZeroEnd.unit_iff _).mp (hu p hp _)
  have wash (x y) := localizesHoms_everywhere B inv gen test x y
  refine ⟨agree, unit _, fun x y => ?_, ?_⟩
  · have e := wash x y
    unfold LocalizesHoms at e
    simp only [agree] at e
    exact e
  · refine QuasiFunctor.FullUpToIso.dense ?_ done done' gen'
    intro x y w
    obtain ⟨p, hp, z, hz⟩ := (wash x y).clearsDenominators w
    rw [agree] at hz
    obtain ⟨c, hc⟩ := (Morita.DegreeZeroEnd.unit_iff_invH _).mp (hu p hp (i.obj y))
    exact ⟨⟨_, (b p).gr _, c, Morita.DegreeZeroEnd.inverse_gr hc ((b p).gr _), hc⟩, z, hz.symm⟩

lemma fractionCriterion_of_hull (B : Morita.FractionCalculus)
    (G : Submonoid (Morita.PolynomialRing D))
    {U : Morita.IndexedCategory S} (r : Morita.QuasiFunctor S.underlying U id)
    (d : Morita.PerfectHull S.underlying) (v : Morita.PerfectHull U) {w : d.category ⥤ₕ v.category}
    {c : PolynomialAction D d.category} {e : PolynomialAction D v.category}
    (p : CohomologyNatIso (w.after d.inclusionFunctor) (v.inclusionFunctor.after (S := S) ⟨_, r⟩))
    (agree : ∀ f x, w.mapCohomology ((c f).cls x) = (e f).cls (w.obj x))
    (unit : ∀ f ∈ G, IsUnit (e f))
    (dry : ∀ f x, d.inclusionFunctor.mapCohomology ((a f).cls x) = (c f).cls (d.includeObj x))
    (wash : ∀ x y, LocalizesHoms (T := U.bundled) G a ⟨_, r⟩ x y) :
    FractionCriterion (G : Set (Morita.PolynomialRing D)) c e w := by
  apply fractionCriterion_of_test B d.perfect v.perfect agree unit d.generates
  · refine generates_iff.mpr fun t => (v.generates.builtFrom t).bind ?_
    rintro _ ⟨x, rfl⟩
    exact BuiltFrom.isomorphic (.of ⟨_, rfl⟩) (p.isomorphic x)
  intro x y
  apply (localizesHoms_pre d.inclusionFunctor w d.fullyFaithful (dry · y)).mp
  exact (localizesHoms_fellow p).mpr ((localizesHoms_post _ v.inclusionFunctor v.fullyFaithful).mp
      (wash x y))

variable {H : Morita.PerfectHulls} {p : SlotSystem} {E : SlotOperations (p.full H)}

def HullCompatibility.perfectLocalization (c : HullCompatibility p E) (B : Morita.FractionCalculus)
    (t : ActionLocalization H p)
    (e : PreservesActions E t.localizedHullE t.localizeHull) : PerfectLocalization t E where
  toHullCompatibility := c
  localizeHullPreservesActions := e
  localizeHull_slot := fractionCriterion_of_hull (a := p.slot)
    B slotDenominators t.localize.slots.underlying (H.hull _) (H.hull _) t.localizedInclusion.slots
    (fun f x => congrArg Morita.DegreeZeroEnd.cls ((c.localizationPreservesMark t.toLocalizedActions e).slot f x))
    (fun _ => t.localizedHull_localScalars.slot)
    (fun f x => congrArg Morita.DegreeZeroEnd.cls (c.includeHullPreservesMark.slot f x))
    t.localizesHoms_slot
  localizeHull_vertex i := fractionCriterion_of_hull (a := p.vertex i)
    B (legDenominators i) (t.localize.vertices i).underlying (H.hull _) (H.hull _) (t.localizedInclusion.vertices i)
    (fun f x => congrArg Morita.DegreeZeroEnd.cls ((c.localizationPreservesMark t.toLocalizedActions e).vertex i f x))
    (fun _ => t.localizedHull_localScalars.vertex)
    (fun f x => congrArg Morita.DegreeZeroEnd.cls (c.includeHullPreservesMark.vertex i f x))
    (t.localizesHoms_vertex i)

end SlotActions

end

end OAI.Geometry.ExoticSphere
