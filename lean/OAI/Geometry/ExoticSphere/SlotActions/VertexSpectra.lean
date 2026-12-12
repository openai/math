import OAI.Geometry.ExoticSphere.Charge.VertexReflection
import OAI.Geometry.ExoticSphere.SlotActions.AxialWords

/-!
A double translation around the regular circle detects the vertex character and the odd-charge
orthogonality relation.
-/

/-!
## Vertex spectra and odd orthogonality

The central test on the split tower is translation twice around the regular-circle
direction, read on each leg and multiplied.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotActions

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open Decomposition Charge.Collar Incidence Manifold.TorusGluing
open OAI.CategoryTheory.Graded.ScalarExtension

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity

open Skein.TorusSlopes
open OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory (component)

attribute [local irreducible] GradedCategory.CentralFamily.rootExtension GradedCategory.Karoubi
  GradedCategory.CentralFamily.baseChange
  GradedCategory.PreservesBoth.extendFunctor GradedCategory.PreservesFamily.extendFunctor
attribute [local irreducible] SlotSystem.splitTensor SlotSystem.actAtPort SlotSystem.changeBasis
  SlotSystem.slotDiscriminant SlotSystem.vertexDiscriminants
  GradedCategory.CentralFamily.karoubiRoot GradedCategory.CentralFamily.conjugateKaroubi GradedCategory.CentralFamily.extendKaroubiCenter SlotSystem.splitSlotsCenterMap SlotSystem.splitVertexCenterMap TranslationAction.splitAction TranslationAction.splitVertex
  SlotSystem.slotRatio SlotSystem.legRatio

variable {i : Seam} {p : SlotSystem}

namespace TranslationWeights
variable (L : TranslationWeights p)

def productCentralUnits (i) := ∏ d : IncidentSlots i, L.legCentralUnit d

def legMonomial (p : SlotSystem) (n : IncidentSlots i → ℤ) := ∏ d, p.legRatio d ^ n d

def translationSquare (i) := (L.translations.splitVertex i)^2

def HasVertexCharacter (x : p.splitVertex i) (r : (p.splitVertex i).Center) : Prop :=
  component x (L.translationSquare i) = component x r

def Base (r : (p.splitVertex i).Center) : Prop :=
  ∀ d : IncidentSlots i, (p.actAtPort d).SendsL r r

lemma hasVertexCharacter_vac (i) : L.HasVertexCharacter (p.splitVertexVac i) 1 := by
  rw [HasVertexCharacter, translationSquare, map_pow, L.translations.splitVertex_vac, map_one,
      one_pow]

lemma base_one : Base (1 : (p.splitVertex i).Center) :=
  fun _ _ => .one

lemma Base.mul {r s : (p.splitVertex i).Center} (e : Base r) (f : Base s) :
    Base (r*s) := fun d y => (e d y).mul (f d y)

lemma base_scalar (a : ℂ) :
    Base (algebraMap ℂ (p.splitVertex i).Center a) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact fun _ _ => GradedCategory.GradedFunctor.Sends.one.smul a

lemma base_productCentralUnits (n : ℤ) : Base (p := p) (i := i) ↑(L.productCentralUnits i ^ n) := by
  intro d y
  apply GradedCategory.GradedFunctor.Sends.zpow
  unfold productCentralUnits
  generalize (Finset.univ : Finset (IncidentSlots i)) = s
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty,Units.val_one]; exact .one
  | @insert c s g ih =>
    rw [Finset.prod_insert g, Units.val_mul]
    exact (L.actAtPort_centralUnitL d c y).mul ih

lemma base_vertexTensor {r : (p.splitVertex i).Center} (e : Base r)
    (h : component (p.splitVertexVac i) r = 1) (z) :
    component (p.vertexTensor z) r = 1 := by
  unfold SlotSystem.vertexTensor SlotSystem.splitActAtAllPorts
  generalize p.splitVertexVac i = x at *
  induction Charge.Collar.incidentSlots i generalizing x with
  | nil => exact h
  | cons d l ih =>
    rw [p.splitActAtPorts_cons]
    apply ih
    exact (e d (z d) x).symm.trans (by rw [h, map_one])

lemma hasVertexCharacter_inner {y : p.vertices i} {flag} (k : L.translations.Inner flag y) :
    ∃ a, L.HasVertexCharacter ((p.raiseVertex i).obj y) (algebraMap ℂ _ a) := by
  obtain ⟨_, a, e⟩ := k
  have t :
      component ((p.raiseVertex i).obj y) (L.translations.splitVertex i) = algebraMap ℂ _ a := by
    apply GradedCategory.EndZero.ext
    rw [L.translations.splitVertex_at, e, map_smul, Algebra.algebraMap_eq_smul_one,
        GradedCategory.EndZero.smul_cls,
      GradedCategory.EndZero.one_cls]
    exact congrArg (a • ·) ((p.raiseVertex i).iden _)
  exact ⟨a^2, by rw [HasVertexCharacter, translationSquare, map_pow, t, AlgHom.commutes, map_pow]⟩

def legCharacter (d : IncidentSlots i) (b c : TorusLabel) :=
  L.legCentralUnit d ^ b.2 * p.legRatio d ^ c.2

lemma base_legCharacter (d : IncidentSlots i) (b c) :
    Base (p := p) (i := i) ↑(L.legCharacter d b c) :=
  fun j y => ((L.actAtPort_centralUnitL j d y).zpow _).mul ((p.actAtPort_legRatioL j d y).zpow _)

lemma braid_translationSquare (d : IncidentSlots i) :
    (p.actAtPort d).PreservesCenterProduct (L.translationSquare i) (L.test firstSlope)
      (L.translationSquare i) := by
  rw [translationSquare, test, _root_.sq, _root_.sq]
  exact (L.translations.splitVertex_actAtPort d).mul (L.translations.splitVertex_actAtPort d)

lemma actAtPort_legCharacter (d : IncidentSlots i) (b c : TorusLabel) :
    (p.actAtPort d).SendsR (L.character b c firstSlope) (L.legCharacter d b c) := by
  have e (a) : intersectionNumber a firstSlope = a.2 := by simp [intersectionNumber,firstSlope]
  rw [character, e, e]
  exact fun x => ((L.actAtPort_centralUnitR d x).zpow _).mul ((p.actAtPort_slotRatioR d x).zpow _)

lemma hasVertexCharacter_splitActAtPorts {l : List (IncidentSlots i)} {x r z}
    {b c : IncidentLabels i}
    (nd : l.Nodup) (e : Base r) (h : L.HasVertexCharacter x r)
    (w : ∀ d, L.HasWeight (z d) (b d) (c d)) :
    L.HasVertexCharacter (p.splitActAtPorts l x z) (r * (∏ d ∈ l.toFinset,
          L.legCharacter d (b d) (c d)).val) := by
  induction l generalizing x r with
  | nil =>
    rw [List.toFinset_nil, Finset.prod_empty, Units.val_one, mul_one]
    exact h
  | cons d l ih =>
    obtain ⟨n, s⟩ := List.nodup_cons.mp nd
    rw [p.splitActAtPorts_cons, List.toFinset_cons, Finset.prod_insert (by simpa), Units.val_mul,
        ← mul_assoc]
    exact ih s (e.mul (L.base_legCharacter d _ _))
      ((L.braid_translationSquare d).spectrum (e d) (L.actAtPort_legCharacter d _ _) h (w d firstSlope))

lemma hasVertexCharacter_splitActAtAllPorts {x : p.splitVertex i} {r z} {b c : IncidentLabels i}
    (e : Base r) (h : L.HasVertexCharacter x r)
    (w : ∀ d, L.HasWeight (z d) (b d) (c d)) {n} (g : ∀ d, (b d).2 = n) :
    L.HasVertexCharacter (p.splitActAtAllPorts x z)
      (r * ((L.productCentralUnits i ^ n) * legMonomial p (fun d => (c d).2)).val) := by
  have t := L.hasVertexCharacter_splitActAtPorts (incidentSlots_nodup _) e h w
  have eq : (Charge.Collar.incidentSlots i).toFinset = Finset.univ := by ext; simp [mem_incidentSlots]
  simp only [eq, legCharacter, g, Finset.prod_mul_distrib, Finset.prod_zpow] at t
  exact t

end TranslationWeights

namespace ChargeDecomposition
open TranslationWeights

variable (L : ChargeDecomposition p)

lemma vertexCharge_character (f : IncidentLabels i) :
    L.HasVertexCharacter (L.vertexCharge f) (legMonomial p (fun d => 2 * (f d).2)) := by
  have t := L.hasVertexCharacter_splitActAtAllPorts (b := 0) (z := L.pureCharge ∘ f) (c := f+f)
    base_one (L.hasVertexCharacter_vac i) (fun d => L.pureCharge_hasWeight _) (fun _ => rfl)
  simpa [two_mul] using t

lemma drum_vac (W : VertexBounds p L.chargeLabels i) :
    component (p.splitVertexVac i) ↑(L.productCentralUnits i ^ (4 : ℤ)) = 1 := by
  obtain ⟨b, g, e⟩ := W.four
  let z := L.doubleCharge ∘ b
  have h :
      (p.splitVertex i).TotalZeroSpan (p.splitVertexVac i) (p.vertexTensor (L.splitDoubleCharge ∘
            b)) := by
    change (p.splitVertex i).TotalZeroSpan _ (p.vertexTensor (fun d => p.raiseSlot.obj (z d)))
    rw [p.vertexTensor_enter z]
    exact p.raise_via (W.pure_charge_bound _ g (fun d => L.hasLabel_doubleCharge _))
  have w (d) : L.HasWeight ((L.splitDoubleCharge ∘ b) d) ((b+b) d) ((0 : IncidentLabels i) d) := by
    simpa using (L.doubleCharge_hasChargeClass (b d)).hasWeight
  have t := L.hasVertexCharacter_splitActAtAllPorts base_one (L.hasVertexCharacter_vac i) w (n := 4)
    (by intro d; simp [e])
  have a : L.HasVertexCharacter (p.splitVertexVac i) ↑(L.productCentralUnits i ^ (4 : ℤ)) := by
    apply h.component
    simpa [legMonomial, HasVertexCharacter, SlotSystem.vertexTensor] using t
  rw [← a, L.hasVertexCharacter_vac i, map_one]

lemma fourthPower_on_vertexCharge (W : VertexBounds p L.chargeLabels i) (f : IncidentLabels i)
    (n : ℤ) :
    component (L.vertexCharge f) (↑(L.productCentralUnits i ^ n) ^ 4 : (p.splitVertex i).Center) =
      1 := by
  let F := Units.map (component (L.vertexCharge f)).toMonoidHom
  have t : F (L.productCentralUnits i ^ (4 : ℤ)) = 1 :=
    Units.ext (base_vertexTensor (L.base_productCentralUnits (i := i) 4) (L.drum_vac W) _)
  have b : F ((L.productCentralUnits i ^ n) ^ (4 : ℤ)) = 1 := by
    rw [← zpow_mul, mul_comm, zpow_mul, map_zpow, t, one_zpow]
  exact congrArg Units.val b

def normalizedVertexCharacter (i) (n : ℤ) :=
  (L.translationSquare i * (L.productCentralUnits i ^ (-n)).val)^4

def fourthPowerMonomial (p : SlotSystem) (k : IncidentSlots i → ℤ) : (p.splitVertex i).Center :=
  ↑(legMonomial p (fun d => 4 * k d))

lemma fourthPowerMonomial_eq (k : IncidentSlots i → ℤ) :
    fourthPowerMonomial p k = (legMonomial p k).val ^ 4 := by
  unfold fourthPowerMonomial legMonomial
  conv_lhs => arg 1; arg 2; ext d; dsimp only; rw [mul_comm, zpow_mul]
  rw [Finset.prod_zpow]; rfl

lemma normalizedCharacter_vertexCharge (W : VertexBounds p L.chargeLabels i) (f : IncidentLabels i)
    (n : ℤ) :
    component (L.vertexCharge f) (L.normalizedVertexCharacter i n) =
      component (L.vertexCharge f) (fourthPowerMonomial p (fun d => 2 * (f d).2)) := by
  rw [fourthPowerMonomial_eq, normalizedVertexCharacter, mul_pow, map_mul,
      L.fourthPower_on_vertexCharge W, mul_one, map_pow, map_pow, L.vertexCharge_character f]

lemma normalizedVertexCharacter_peek {x : p.splitVertex i} {n : ℤ} {k : IncidentSlots i → ℤ} {a : ℂ}
    (h : L.HasVertexCharacter x (algebraMap ℂ _ a * ((L.productCentralUnits i ^ n) *
            legMonomial p k).val)) :
    component x (L.normalizedVertexCharacter i n) = component x
      (a^4 • fourthPowerMonomial p k) := by
  rw [normalizedVertexCharacter, map_pow, map_mul, h, ←map_mul, mul_assoc, ←Units.val_mul, zpow_neg,
      mul_right_comm (L.productCentralUnits i ^ n), mul_inv_cancel, one_mul, ←map_pow, mul_pow,
      ←map_pow, fourthPowerMonomial_eq, Algebra.smul_def]

lemma cable_cup (k : VertexCharge.cable i = true) : Function.Injective (incidentCap i) :=
  fun {_ _} => (by decide : ∀ j, OAI.Geometry.ExoticSphere.VertexCharge.cable j = true → ∀ d e : OAI.Geometry.ExoticSphere.Decomposition.IncidentSlots j, incidentCap j d = incidentCap j e → d = e) i
    k _ _

lemma card_incidentSlots : Fintype.card (IncidentSlots i) = if VertexCharge.cable i then 2 else 3 :=
  (by decide : ∀ j, Fintype.card (OAI.Geometry.ExoticSphere.Decomposition.IncidentSlots j) = if OAI.Geometry.ExoticSphere.VertexCharge.cable j then 2 else 3) i

lemma odd_sum (g : VertexCharge.cable i = false) {n : IncidentSlots i → ℤ} (o : ∀ d, Odd (n d)) :
    Odd (∑ d, n d) := by
  choose a e using o
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_incidentSlots, g,
    ite_eq_right (by decide : false ≠ true),←Finset.mul_sum]
  exact ⟨(∑ d, a d)+1, by simp; omega⟩

include L in
lemma fourthPowerMonomial_separate (f : IncidentLabels i) {k} (o : ∀ d, Odd (k d)) (a : ℂ) :
    IsUnit (fourthPowerMonomial p (fun d => 2 * (f d).2) - a • fourthPowerMonomial p k) := by
  cases e : VertexCharge.cable i
  · apply L.localScalars.symmetrizedRatio_sep_odd _ (by decide)
    rw [←Finset.sum_sub_distrib]
    exact odd_sum e (fun d => (even_two_mul _).sub_odd (o d))
  · apply L.localScalars.symmetrizedRatio_sep (cable_cup e)
    obtain ⟨d⟩ : Nonempty (IncidentSlots i) := Fintype.card_pos_iff.mp (by simp [card_incidentSlots, e])
    intro eq
    obtain ⟨r, t⟩ := o d
    have := congrFun eq d
    dsimp at this
    omega

variable (W : VertexBounds p L.chargeLabels i)
include W

lemma vertexCharge_orthogonal {f g : IncidentLabels i} (d) (ne : (f d).2 ≠ (g d).2) :
    (p.splitVertex i).Orthogonal (L.vertexCharge f) (L.vertexCharge g) := by
  cases e : VertexCharge.cable i
  · exact L.product_cut W e d ne
  refine (L.translationSquare i).orthogonal ?_ (L.vertexCharge_character f)
    (L.vertexCharge_character g)
  have n : (fun d => 2 * (f d).2) ≠ (fun d => 2 * (g d).2) := by
    intro eq
    have := congrFun eq d
    omega
  simpa only [one_smul, legMonomial] using L.localScalars.symmetrizedRatio_sep (cable_cup e) n 1

lemma odd_cut {u v : IncidentLabels i} {z} (s : ∀ d, L.HasChargeClass (u d) (v d) (z d))
    {flag} {y : p.vertices i} (k : L.translations.Inner flag y)
    {n} (g : ∀ d, ((u+v) d).2 = n) (o : Odd n) (f : IncidentLabels i) :
    (p.splitVertex i).Orthogonal (p.splitActAtAllPorts ((p.raiseVertex i).obj y) z)
      (L.vertexCharge f) := by
  obtain ⟨a, h⟩ := L.hasVertexCharacter_inner k
  have t :=
    L.hasVertexCharacter_splitActAtAllPorts (c := u-v) (base_scalar _) h
      (fun d => (s d).hasWeight) g
  exact ((L.normalizedVertexCharacter i n).orthogonal
    (L.fourthPowerMonomial_separate f (by
      intro d
      obtain ⟨r, b⟩ := o
      have := g d
      exact ⟨r-(v d).2, by dsimp at *; omega⟩) _)
    (L.normalizedCharacter_vertexCharge W f n) (L.normalizedVertexCharacter_peek t)).symm

omit W

def OrthogonalToCharges (x : p.splitVertex i) : Prop :=
  ∀ f, (p.splitVertex i).Orthogonal x (L.vertexCharge f)

lemma orthogonalToCharges_occurs {x : p.splitVertex i} {P}
    (h : (p.splitVertex i).GeneratedInTotalZero x P)
    (g : ∀ y, P y → L.OrthogonalToCharges y) :
    L.OrthogonalToCharges x :=
  fun f => h.orthogonal (fun y m => g y m f)

lemma orthogonalToCharges_via {x y : p.splitVertex i} (h : (p.splitVertex i).TotalZeroSpan x y)
    (g : L.OrthogonalToCharges y) :
    L.OrthogonalToCharges x :=
  fun f => h.orthogonal (g f)

lemma orthogonalToCharges_pureCharge {x : p.splitVertex i} (h : L.OrthogonalToCharges x)
    (d : IncidentSlots i) (u) :
    L.OrthogonalToCharges ((p.actAtPort d).obj x (L.pureCharge u)) := by
  intro f
  apply GradedCategory.GradedFunctor.Reflects.orthogonal (L.pureCharge_detects d (-u))
  have t := (((p.actAtPort_assoc d).equivalentShift x _ _).transL
    ((p.actAtPort d).equivalentShiftR _ (L.pureCharge_cancel u))).transL ((p.actAtPort_unit d).equivalentShift x)
  exact t.1.orthogonal ((L.vertexCharge_portAction f d (-u)).orthogonal (h _).symm).symm

lemma orthogonalToCharges_extremalShifts {x : p.splitVertex i} (h : L.OrthogonalToCharges x)
    (d : IncidentSlots i) {u y}
    (a : L.ExtremalShifts u y) :
    L.OrthogonalToCharges ((p.actAtPort d).obj x y) := by
  intro f
  apply (a.generatedBy.map ((p.actAtPort d).right x)).orthogonal
  rintro _ _ ⟨_, ⟨_, v, _, rfl⟩, rfl⟩
  exact L.orthogonalToCharges_pureCharge h d v f

lemma actAtAllPorts_stipend {b : IncidentLabels i} {z : IncidentSlots i → p.slots}
    (a : ∀ d, ∃ ps, L.chargeLabels.HasLabel (b d) ps (z d)) (y : p.vertices i) :
    (p.splitVertex i).GeneratedInTotalZero ((p.raiseVertex i).obj (p.actAtAllPorts y z)) (fun x =>
      ∃ u v : IncidentLabels i, b = u+v ∧
      ∃ w, (∀ d, L.HasChargeClass (u d) (v d) (w d)) ∧ x = p.splitActAtAllPorts ((p.raiseVertex i).obj y) w) := by
  choose ps g using a
  let z' d := p.toBalanced (L.balanced (g d))
  rw [show z = fun d => (z' d).val from rfl, ← p.splitActAtAllPorts_enter y z']
  apply (p.splitActAtAllPorts_occurs _ (fun d => L.generated_by_chargeClasses (x := z' d)
        (g d))).mono
  rintro _ ⟨w, t, rfl⟩
  choose u v e s using t
  exact ⟨u, v, funext e, w, s, rfl⟩

include W

/-- One parity for an elementary object, even prior to splitting it into lines. -/
lemma orthogonal_or_generated {flag x} (m : W.BalancedPresentation L.translations L.chargeLabels
      flag x) :
    L.OrthogonalToCharges ((p.raiseVertex i).obj x) ∨
      (flag = false ∧ (p.splitVertex i).GeneratedInTotalZero ((p.raiseVertex i).obj x)
          (Set.range L.vertexCharge)) := by
  obtain ⟨b, k, y, g, z, a, t⟩ := m
  have h := (p.raise_via t).mapGeneration_next (L.actAtAllPorts_stipend a y)
  obtain ⟨n, e, f⟩ := W.common k
  rcases Int.even_or_odd n with o|o
  · obtain rfl : flag = false := by
      simpa using f.not.mpr (fun q => (Int.not_odd_iff_even.mpr o) q.2)
    right
    refine ⟨rfl, h.trans ?_⟩
    rintro _ ⟨u, v, rfl, w, s, rfl⟩
    obtain ⟨r, j⟩ := L.regenerate_even W k s (fun d => by rw [e]; exact o)
    exact (p.splitActAtAllPorts_via (p.raise_via (g.1 rfl).diagonalRetract)
        (fun _ => .refl _)).mapGeneration_next
      (j.use ⟨r, rfl⟩)
  · left
    apply L.orthogonalToCharges_occurs h
    rintro _ ⟨u, v, rfl, w, s, rfl⟩
    exact L.odd_cut W s g e o

end ChargeDecomposition

end SlotActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open Decomposition Charge.Collar Incidence Manifold.TorusGluing
open OAI.CategoryTheory.Graded.ScalarExtension

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity

namespace SlotActions
open Skein.TorusSlopes
open OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory (component)

attribute [local irreducible] GradedCategory.CentralFamily.rootExtension GradedCategory.Karoubi
  GradedCategory.CentralFamily.baseChange
  GradedCategory.PreservesBoth.extendFunctor GradedCategory.PreservesFamily.extendFunctor
attribute [local irreducible] SlotSystem.splitTensor SlotSystem.actAtPort SlotSystem.changeBasis
  SlotSystem.slotDiscriminant SlotSystem.vertexDiscriminants
  GradedCategory.CentralFamily.karoubiRoot GradedCategory.CentralFamily.conjugateKaroubi GradedCategory.CentralFamily.extendKaroubiCenter SlotSystem.splitSlotsCenterMap SlotSystem.splitVertexCenterMap TranslationAction.splitAction TranslationAction.splitVertex
  SlotSystem.slotRatio SlotSystem.legRatio

variable {i : Seam} {q p : SlotSystem} {j : ActionMap q.toSlotCategories p.toSlotCategories}

namespace ExtremalRepresentatives
variable (C : ExtremalRepresentatives (q := q) (p := p) j)

abbrev vertexObject (f : IncidentLabels i) : q.vertices i :=
  q.actOnVacuum (C.extremalObject ∘ f)

abbrev layer (x : q.vertices i) (d : IncidentSlots i) (l : TorusLabel) : q.vertices i :=
  (q.leg d).obj₂ x (C.extremalObject l)

abbrev OrthogonalToCharges (x : q.vertices i) : Prop :=
  ∀ f, (q.vertices i).Orthogonal x (C.vertexObject f)

lemma vertexObject_unit : (q.vertices i).Isomorphic (C.vertexObject 0) (q.vertexVacuum i) := by
  rw [vertexObject, show C.extremalObject ∘ (0 : IncidentLabels i) = (fun _ => q.slotUnit)
    from funext fun _ => C.extremalObject_zero]
  exact q.actAtAllPorts_vac _

lemma vertexObject_crack (f g : IncidentLabels i) (d : IncidentSlots i) (b : g d = 0)
    (o : ∀ j, j ≠ d → g j = f j) :
    (q.vertices i).Isomorphic (C.vertexObject f) (C.layer (C.vertexObject g) d (f d)) :=
  q.actAtAllPorts_fray (z := C.extremalObject ∘ f) (z' := C.extremalObject ∘ g) d _
    (by rw [Function.comp_apply, b, C.extremalObject_zero]; exact .refl ..)
    (fun c n => by rw [Function.comp_apply, Function.comp_apply, o c n]; exact .refl ..)

lemma vertexObject_grow (f : IncidentLabels i) (d : IncidentSlots i) (l) :
    (q.vertices i).RetractOfShifts (C.layer (C.vertexObject f) d l) (fun x e => e.1 + e.2 = 0 ∧
      ∃ g a b, x = C.vertexObject g ∧ (∀ j, j ≠ d → g j = f j) ∧
        EqualUpToSign (f d) a ∧ EqualUpToSign l b ∧ g d = a+b) := by
  let t := Function.update f d 0
  have split (h : IncidentLabels i) (e : ∀ j, j ≠ d → h j = f j) :=
    C.vertexObject_crack h t d (Function.update_self ..)
      (fun j n => (Function.update_of_ne n ..).trans (e j n).symm)
  have r : (q.vertices i).Isomorphic (C.layer (C.vertexObject f) d l)
      ((q.leg d).obj₂ (C.vertexObject t) (q.tensor.obj₂ (C.extremalObject (f d)) (C.extremalObject l))) :=
    ((q.leg d).isomorphic (split f (by simp)) (.refl ..)).trans
      ⟨(q.legAssoc d).app ..⟩
  apply r.retractOfCopies.retractOfShifts_zero
  apply ((C.extremalObject_stack (f d) l).map ((q.leg d).right (C.vertexObject t))).trans
  rintro _ _ ⟨_, ⟨a, b, u, v, rfl, rfl⟩, rfl⟩
  let g := Function.update f d (a+b)
  have gd : g d = a+b := Function.update_self ..
  have w : ∀ j, j ≠ d → g j = f j := fun j n => Function.update_of_ne n ..
  have y := (split g w).symm
  rw [gd] at y
  exact y.retractOfCopies.use ⟨by simp [degreeShift], g, a, b, rfl, w, u, v, gd⟩

abbrev liftedVertex (_ : ExtremalRepresentatives (q := q) (p := p) j) (x : q.vertices i) :=
  (p.raiseVertex i).obj ((j.vertices i).obj x)

lemma raised_vertexObject (f : IncidentLabels i) :
    (p.splitVertex i).EquivalentShift (C.liftedVertex (C.vertexObject f))
      (p.vertexTensor (C.splitLift ∘ f)) 0 := by
  change (p.splitVertex i).EquivalentShift _
    (p.vertexTensor (fun d => p.raiseSlot.obj (C.balancedLift (f d)))) _
  rw [p.vertexTensor_enter]
  exact p.raise_isomorphic (C.preservesMark.actOnVacuum (C.extremalObject ∘ f))

lemma raised_layer (x : q.vertices i) (d : IncidentSlots i) (l) :
    (p.splitVertex i).EquivalentShift (C.liftedVertex (C.layer x d l))
      ((p.actAtPort d).obj (C.liftedVertex x) (C.splitLift l)) 0 := by
  change (p.splitVertex i).EquivalentShift _ ((p.actAtPort d).obj
    ((p.raiseVertex i).obj _) (p.raiseSlot.obj (C.balancedLift l))) _
  rw [p.actAtPort_enter]
  exact p.raise_isomorphic ((C.preservesMark.leg d).isomorphic (x, C.extremalObject l))

lemma vertexObject_generatedInTotalZero (f : IncidentLabels i) :
    (p.splitVertex i).GeneratedInTotalZero (C.liftedVertex (C.vertexObject f)) (fun x =>
      ∃ g, EqualAbsCharge f g ∧ x = C.vertexCharge g) := by
  apply (C.raised_vertexObject f).1.totalZeroSpan_zero.mapGeneration_next
  have h (d) : p.splitSlots.GeneratedInTotalZero ((C.splitLift ∘ f) d) (fun y =>
      ∃ v, |(f d).2| = |v.2| ∧ y = C.pureCharge v) := by
    apply (C.extremalObject_extremalShifts (f d)).generatedBy.mono
    rintro _ _ ⟨rfl, v, s, rfl⟩
    exact ⟨⟨v,by rcases ChargeDecomposition.same_symm s with rfl|rfl <;> simp,rfl⟩, rfl⟩
  apply (p.splitActAtAllPorts_occurs _ h).mono
  rintro _ ⟨w, t, rfl⟩
  choose g e r using t
  exact ⟨g, e, congrArg p.vertexTensor (funext r)⟩

lemma vertexCharge_retract (f : IncidentLabels i) :
    (p.splitVertex i).TotalZeroSpan (C.vertexCharge f) (C.liftedVertex (C.vertexObject f)) :=
  ((p.vertexTensor_byOne (fun d => C.extremalObject_lower (f d))).transL
    (C.raised_vertexObject f).symm_zero.1).totalZeroSpan_zero

variable (r : (j.vertices i).HomRetraction)
include r

lemma raised_apart {x y} :
    (p.splitVertex i).Orthogonal (C.liftedVertex x) (C.liftedVertex y) ↔
      (q.vertices i).Orthogonal x y :=
  (p.vertexDiscriminants i).orthogonal_baseChange.trans r.orthogonal

lemma rest_iff (x : q.vertices i) :
    C.OrthogonalToCharges x ↔ C.toChargeDecomposition.OrthogonalToCharges (C.liftedVertex x) := by
  constructor
  · intro e f
    exact ((C.vertexCharge_retract f).orthogonal ((C.raised_apart r).mpr (e f)).symm).symm
  · intro e f
    apply (C.raised_apart r).mp
    exact ((C.vertexObject_generatedInTotalZero f).orthogonal (by rintro _ ⟨g, _, rfl⟩; exact (e g).symm)).symm

lemma rest_stable (x : q.vertices i) (h : C.OrthogonalToCharges x) (d l) :
    C.OrthogonalToCharges (C.layer x d l) := by
  rw [C.rest_iff r] at h ⊢
  exact C.orthogonalToCharges_via (C.raised_layer ..).1.totalZeroSpan_zero
    (C.orthogonalToCharges_extremalShifts h d (C.extremalObject_extremalShifts l))

variable (W : VertexBounds p C.chargeLabels i)
include W

lemma vertexObject_cut (f g : IncidentLabels i) (n : ¬ EqualAbsCharge f g) :
    (q.vertices i).Orthogonal (C.vertexObject f) (C.vertexObject g) := by
  apply (C.raised_apart r).mp
  apply (C.vertexObject_generatedInTotalZero f).apart₂ (C.vertexObject_generatedInTotalZero g)
  obtain ⟨d, t⟩ := not_forall.mp n
  rintro _ ⟨_, e, rfl⟩ _ ⟨_, w, rfl⟩
  exact C.vertexCharge_orthogonal W d (fun a => t (by rw [e d, w d, a]))

omit r in
lemma vertexCharge_retract_of_agree {f g : IncidentLabels i} (m : EqualAbsCharge f g) :
    (p.splitVertex i).TotalZeroSpan (C.vertexCharge f) (C.liftedVertex (C.vertexObject g)) := by
  have t (d) : ∃ v : TorusLabel, (f d).2 = v.2 ∧ EqualUpToSign v (g d) := by
    rcases abs_eq_abs.mp (m d) with e|e
    · exact ⟨g d, e, .inl rfl⟩
    · exact ⟨-g d, e, .inr rfl⟩
  choose u e s using t
  apply (C.toChargeDecomposition.vertexCharge_retract W f u e).trans
  have a : C.vertexObject u = C.vertexObject g :=
    congrArg q.actOnVacuum (show C.extremalObject ∘ u = C.extremalObject ∘ g from funext fun d => C.extremalObject_same (s d))
  rw [←a]
  exact C.vertexCharge_retract u

lemma vertexObject_regrade (f g : IncidentLabels i) (m : EqualAbsCharge f g) :
    (q.vertices i).DiagonalRetract (C.vertexObject f) (C.vertexObject g) := by
  apply r.diagonalRetract.mp
  apply (p.vertexDiscriminants i).descendTotalZeroSpan
  apply (C.vertexObject_generatedInTotalZero f).totalZeroSpan
  rintro _ ⟨a, e, rfl⟩
  exact C.vertexCharge_retract_of_agree W (fun d => (e d).symm.trans (m d))

lemma visor_vertexObject {flag} {x : q.vertices i}
    (a : W.BalancedPresentation C.translations C.chargeLabels flag ((j.vertices i).obj x)) :
    C.OrthogonalToCharges x ∨ (flag = false ∧ (q.vertices i).DiagonalGenerated x
        (Set.range C.vertexObject)) := by
  rcases C.orthogonal_or_generated W a with h|⟨e,h⟩
  · exact .inl ((C.rest_iff r _).mpr h)
  right
  refine ⟨e, r.diagonalGenerated.mp ?_⟩
  change (p.vertices i).gradedHomCategory.GeneratedInTotalZero _ (fun z => ∃ y,
      Set.range C.vertexObject y ∧ z = (j.vertices i).obj y)
  apply (p.vertexDiscriminants i).descendGeneratedTotalZero
  apply h.trans
  rintro _ ⟨f, rfl⟩
  exact (C.vertexCharge_retract f).use ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, rfl⟩

lemma vertexObject_gen (g : W.GeneratesByBalanced C.translations C.chargeLabels (j.vertices i)) :
    (q.vertices i).Generates (Sum.elim C.vertexObject (@Subtype.val _ C.OrthogonalToCharges)) := by
  apply generates_iff.mpr
  intro x
  apply (generates_iff.mp g x).bind
  rintro _ ⟨⟨y, flag, h⟩, rfl⟩
  rcases C.visor_vertexObject r W h with e|⟨_,a⟩
  · exact .of ⟨.inr ⟨y, e⟩, rfl⟩
  · exact (a.mono (by rintro _ ⟨f, rfl⟩; exact ⟨.inl f, rfl⟩)).builtFrom

end ExtremalRepresentatives

open Skein.EnhancedSewing Annulus.MixedDiagrams

namespace PhasedActions.ChargedRepresentatives
variable {R : PhasedCategories} {H : Morita.PerfectHulls}
variable {r : HeightSplitting} {P : SeamDecomposition r} {m : PlacementData AnnularWords.models P}
  {b : CylinderOps}
variable {d : PhaseErasure R} {pin : Morita.DegreeZeroClass
    (AnnularWords.vacuumEnd AnnularWords.models R) ()}
variable {s : PhasedActions H b pin m (rawForgetPhase AnnularWords.models P d)}
  (C : s.ChargedRepresentatives)

lemma vertexBlockLaws (rtn : s.GradedRetractions) (W : VertexBounds s.bare.actionLocalization.localizedHull
      C.chargeLabels i)
    (g : W.GeneratesByBalanced C.translations C.chargeLabels
        (s.localizationMap.localizedHull.vertices i)) :
    (s.vertex i).BlockLaws C.tiles where
  generates := C.vertexObject_gen (rtn.vertex i) W g
  unit := C.vertexObject_unit
  stable := C.rest_stable (rtn.vertex i)
  cut := C.vertexObject_cut (rtn.vertex i) W
  regrade := C.vertexObject_regrade (rtn.vertex i) W
  generated_by_layers := C.vertexObject_grow
  factor_at_slot := C.vertexObject_crack

lemma visor_occurs (rtn : s.GradedRetractions)
    (W : VertexBounds s.bare.actionLocalization.localizedHull C.chargeLabels i)
    {flag} {x : (s.vertex i).category}
    (a : W.BalancedPresentation C.translations C.chargeLabels flag
        ((s.localizationMap.localizedHull.vertices i).obj x)) :
    (s.vertex i).OrthogonalComplement C.tiles x ∨ (flag = false ∧
      (s.vertex i).category.DiagonalGenerated x (Set.range ((s.vertex i).block C.tiles))) :=
  C.visor_vertexObject (rtn.vertex i) W a

end PhasedActions.ChargedRepresentatives
end SlotActions

namespace Charge.Offset

open SlotActions Skein.EnhancedSewing Annulus.MixedDiagrams
variable {R : PhasedCategories} {H : Morita.PerfectHulls}
variable {r : HeightSplitting} {P : SeamDecomposition r} {m : PlacementData AnnularWords.models P}
  {b : CylinderOps}
variable {d : PhaseErasure R} {pin : Morita.DegreeZeroClass
    (AnnularWords.vacuumEnd AnnularWords.models R) ()}
variable (s : PhasedActions H b pin m (rawForgetPhase AnnularWords.models P d))
variable {F : Skein.TangleOperad.PerfectAction H R} {K : F.action.OperadLaws}

def GeneratorBound (g : MixedEvaluation F.action) (T : ∀ i, VertexCharge.SeamModel P i)
    (t : TorusLines s.slotLocalization) :
    Prop :=
  ∀ {i flag a x}, (T i).NormalForm flag a →
    x ∈ g.val (VertexAction.ActionComparison.markedSite P i) 0 a →
    (s.vertex i).OrthogonalComplement t ((s.lit.actionLocalization.localizeHull.vertices i).obj x) ∨
      (flag = false ∧
      (s.vertex i).category.DiagonalGenerated ((s.lit.actionLocalization.localizeHull.vertices i).obj x) (Set.range ((s.vertex i).block t)))

variable {s} {g : MixedEvaluation F.action} {T : ∀ i, VertexCharge.SeamModel P i}

private lemma of_chargeAction (C : s.ChargedRepresentatives) (rtn : s.GradedRetractions)
    {p t} (gauge : C.chargeLabels = p) (song : C.translations = t)
    (W : ∀ i, VertexBounds s.bare.actionLocalization.localizedHull p i)
    (grain : ∀ i, (W i).GeneratesByBalanced t p (s.localizationMap.localizedHull.vertices i))
    (visor : ∀ {i flag a x}, (T i).NormalForm flag a → x ∈
        g.val (VertexAction.ActionComparison.markedSite P i) 0 a →
      (W i).BalancedPresentation t p flag ((s.localizationMap.localizedHull.vertices i).obj ((s.lit.actionLocalization.localizeHull.vertices i).obj x))) :
    (∀ i, (s.vertex i).BlockLaws C.tiles) ∧ GeneratorBound s g T C.tiles := by
  subst p
  subst t
  exact ⟨fun i => C.vertexBlockLaws rtn (W i) (grain i),
    fun e f => C.visor_occurs rtn _ (visor e f)⟩

lemma of_blockData (C : s.ChargedRepresentatives) (rtn : s.GradedRetractions)
    {w : ActionComparison s K} (B : VertexAction.BlockData g T w)
      (y : GeometricTranslations w.bare T)
    (gauge : C.chargeLabels = s.bare.localizedLabels g)
    (song : C.translations = y.localizedHull) :
    (∀ i, (s.vertex i).BlockLaws C.tiles) ∧ GeneratorBound s g T C.tiles :=
  of_chargeAction C rtn gauge song B.chargeAction (B.generated y)
    (fun e f => B.charge_test_marked y e f)

end Charge.Offset

end

end OAI.Geometry.ExoticSphere
