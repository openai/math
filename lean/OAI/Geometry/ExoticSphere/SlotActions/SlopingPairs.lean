import OAI.Geometry.ExoticSphere.SlotActions.WeightMonoid

/-!
Pairs of opposite slopes decompose into charge classes determined by their geometric
representatives.
-/

/-! The charge decomposition of paired opposite slopes, with geometric picture assumptions
separated out. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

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

open AnnularWords (writheShift writheShift_zero writheShift_add writheShift_neg)

namespace ChargeLabels
variable {S : Morita.BundledCategory}

structure ChargeRules (c : ChargeLabels S) : Prop where
  unique_label : c.Uniq
  doubleCharge (b) : ∃ x, c.HasLabel (b+b) [] x
  parity {ps x y b b'} :
    c.HasLabel b ps x → c.HasLabel b' ps y → ∃ r, b = b' + (r+r)
  flip {ps qs b k x} :
    List.Forall₂ EqualUpToSign ps qs → c.assigned b ps k x → c.assigned b qs k x
  cross {v w u} : intersectionNumber w v = 1 → Primitive u →
    Skein.ResolutionCube.CrossingTriangle (c.assigned 0 [v+w, u]) (c.assigned 0 [v, w, u]) (c.assigned 0 [v-w, u])

namespace ChargeRules
variable {c : ChargeLabels S} (E : c.ChargeRules)
include E

lemma signs {ps qs b x} (r : List.Forall₂ EqualUpToSign ps qs) (h : c.HasLabel b ps x) :
    c.HasLabel b qs x :=
  h.elim (fun k t => ⟨k, E.flip r t⟩)

lemma neg {v b x} (h : c.HasLabel b [v] x) :
    c.HasLabel b [-v] x :=
  E.signs (.cons (.inr (neg_neg v).symm) .nil) h

lemma neg_eq (b v ps) :
    c.assigned b (-v :: ps) = c.assigned b (v :: ps) := by
  have s : List.Forall₂ EqualUpToSign ps ps := by
    induction ps with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (.inl rfl) ih
  funext k x
  exact propext ⟨E.flip (.cons (.inr rfl) s), E.flip (.cons (.inr (neg_neg v).symm) s)⟩

lemma cross_back {v w u} (basis : intersectionNumber w v = 1) (g : Primitive u) :
    Skein.ResolutionCube.CrossingTriangle (c.assigned 0 [v-w, u]) (c.assigned 0 [w, v, u])
      (c.assigned 0 [v+w, u]) := by
  have t :=
    E.cross (show intersectionNumber v (-w) = 1 by rw [meet_skew, meet_neg_left, basis, neg_neg]) g
  rw [show -w + v = v-w by abel, show -w-v = -(v+w) by abel, E.neg_eq, E.neg_eq] at t
  exact t

omit E in
lemma sent {T : Morita.BundledCategory} (E : c.ChargeRules) (f : S ⥤ₕ T) (h : S.Shift)
    (exactTri : ∀ {x y z}, S.FormsTriangle x y z → T.FormsTriangle (f.obj x) (f.obj y) (f.obj z)) :
    (c.sent f h).ChargeRules := by
  constructor
  · exact E.unique_label.sent ..
  · intro b
    obtain ⟨x, k, e⟩ := E.doubleCharge b
    exact ⟨_, k, x, e, Isomorphic.refl ..⟩
  · rintro _ _ _ _ _ ⟨k, x, e, _⟩ ⟨l, y, g, _⟩
    exact E.parity (c.hasLabel e) (c.hasLabel g)
  · rintro _ _ _ _ _ r ⟨x, e, i⟩
    exact ⟨x, E.flip r e, i⟩
  · intro v w u a b k
    have t := E.cross a b k
    constructor
    · rintro x ⟨x', e, i⟩
      obtain ⟨y, z, l, r, u⟩ := t.left e
      exact ⟨_, _, ⟨y, l, .refl ..⟩, ⟨z, r, .refl ..⟩, (exactTri u).isomorphic i (.refl ..)
          (.refl ..)⟩
    · rintro x ⟨x', e, i⟩
      obtain ⟨y, z, l, r, u⟩ := t.middle e
      exact ⟨_, _, ⟨y, l, .refl ..⟩, ⟨z, r, .refl ..⟩, (exactTri u).isomorphic (.refl ..) i
          (.refl ..)⟩
    · rintro x ⟨x', e, i⟩
      obtain ⟨y, z, l, r, u⟩ := t.right e
      exact ⟨_, _, ⟨y, l, .refl ..⟩, ⟨z, r, .refl ..⟩, (exactTri u).isomorphic (.refl ..)
          (.refl ..) i⟩

end ChargeRules
end ChargeLabels

structure ChargeDecomposition (p : SlotSystem) extends TranslationWeights p where
  chargeLabels : ChargeLabels p.slots
  chargeRules : chargeLabels.ChargeRules
  compatibleSlotOperations : chargeLabels.CompatibleSlotOperations p.toSlotOperations
  axial : DualWeightObjects toTranslationWeights firstSlope
  hasLabel_axial (e) : chargeLabels.HasLabel (duoLabel firstSlope e) [duoLabel firstSlope e] (axial.raw e)
  neutralLabel_axial : chargeLabels.NeutralLabel [firstSlope, -firstSlope] (p.tensor.obj₂ (axial.raw true) (axial.raw false))

namespace ChargeDecomposition
variable {p : SlotSystem} (L : ChargeDecomposition p)
variable {v w : TorusLabel}

def pair (h : Primitive v) : DualWeightObjects L.toTranslationWeights v :=
  L.axial.turned h.turn.choose_spec.1 h.turn.choose_spec.2

lemma hasLabel_pair (h : Primitive v) (e) :
    L.chargeLabels.HasLabel (duoLabel v e) [duoLabel v e] ((L.pair h).raw e) := by
  have a := L.compatibleSlotOperations.hasLabel_turn h.turn.choose (L.hasLabel_axial e)
  rw [ChargeLabels.swung, ite_eq_left h.turn.choose_spec.1, List.map_cons,
    ← duoLabel_move, h.turn.choose_spec.2] at a
  exact a

lemma neutralLabel_pair (h : Primitive v) :
    L.chargeLabels.NeutralLabel [v, -v] (p.tensor.obj₂ ((L.pair h).raw true)
        ((L.pair h).raw false)) := by
  have a := L.compatibleSlotOperations.turn h.turn.choose L.neutralLabel_axial
  rw [move_zero, ChargeLabels.swung, ite_eq_left h.turn.choose_spec.1, List.map_cons, List.map_cons,
    move_neg, h.turn.choose_spec.2] at a
  exact L.chargeLabels.isomorphic a ⟨(p.pos _ h.turn.choose_spec.1).app _ _⟩

lemma hasLabel_blue (h : Primitive v) :
    L.chargeLabels.HasLabel v [v] ((L.pair h).raw true) :=
  L.hasLabel_pair h true

lemma hasLabel_back (h : Primitive v) :
    L.chargeLabels.HasLabel (-v) [v] ((L.pair h).raw false) := by
  simpa [duoLabel] using L.chargeRules.neg (L.hasLabel_pair h false)

lemma via {ps x y} (a : L.chargeLabels.HasLabel v ps x) (b : L.chargeLabels.HasLabel v ps y) :
    p.slots.DiagonalRetract x y := by
  obtain ⟨d, ⟨g⟩⟩ := L.chargeRules.unique_label.change a b
  exact g.diagonalRetract (add_neg_cancel d)

lemma induction
    (P : TorusLabel → List TorusLabel → p.slots → Prop)
    (vac : P 0 [] p.slotUnit)
    (blue : ∀ {v} (h : Primitive v), P v [v] ((L.pair h).raw true))
    (red : ∀ {v x}, Primitive v → L.chargeLabels.HasLabel (v+v) [] x → P (v+v) [] x)
    (stack : ∀ {v ps x w qs y}, L.chargeLabels.HasLabel v ps x → L.chargeLabels.HasLabel w qs y →
      P v ps x → P w qs y → P (v+w) (ps++qs) (p.tensor.obj₂ x y))
    (via : ∀ {v ps x y}, L.chargeLabels.HasLabel v ps x → L.chargeLabels.HasLabel v ps y →
      P v ps x → P v ps y)
    {ps x} (a : L.chargeLabels.HasLabel v ps x) : P v ps x := by
  let Q v ps := ∃ x, L.chargeLabels.HasLabel v ps x ∧ P v ps x
  have q0 : Q 0 [] := ⟨_, L.chargeLabels.hasLabel L.compatibleSlotOperations.eye, vac⟩
  have mul {v ps w qs} : Q v ps → Q w qs → Q (v+w) (ps++qs) := by
    rintro ⟨x, b, e⟩ ⟨y, c, f⟩
    exact ⟨_, L.compatibleSlotOperations.stack b c, stack b c e f⟩
  have reds (w) : Q (w+w) [] := by
    obtain ⟨u, h, n, rfl⟩ := multiple w
    obtain ⟨y, b⟩ := L.chargeRules.doubleCharge u
    have once : Q (u+u) [] := ⟨_, b, red h b⟩
    rw [← smul_add]
    induction n with
    | zero => rw [zero_smul]; exact q0
    | succ n ih => rw [succ_nsmul]; exact mul ih once
  have chain {ls : List TorusLabel} (g : ∀ v ∈ ls, Primitive v) : Q ls.sum ls := by
    induction ls with
    | nil => simpa using q0
    | cons b ls ih =>
      obtain ⟨h, label⟩ := List.forall_mem_cons.mp g
      rw [List.sum_cons]
      exact mul (show Q b [b] from ⟨_, L.hasLabel_blue h, blue h⟩) (ih label)
  obtain ⟨y, b, _⟩ := chain a.valid
  obtain ⟨r, e⟩ := L.chargeRules.parity a b
  have ok : Q v ps := by
    rw [e]
    simpa using mul (chain a.valid) (reds r)
  obtain ⟨_, j, k⟩ := ok
  exact via j a k

lemma localizesHoms (h : Primitive v) {x} (a : L.chargeLabels.HasLabel (v+v) [] x) :
    L.chargeLabels.HasLabel v [v] (p.tensor.obj₂ x ((L.pair h).raw false)) := by
  simpa using L.compatibleSlotOperations.stack a (L.hasLabel_back h)

theorem balanced {ps x} (a : L.chargeLabels.HasLabel v ps x) : p.Balanced x := by
  have stack {x y} (g : p.Balanced x) (k : p.Balanced y) : p.Balanced (p.tensor.obj₂ x y) :=
    fun b => (g b).tensor (k b)
  refine L.induction (fun _ _ x => p.Balanced x) p.balanced_vac
    (fun h => ((L.pair h).balancedSlots true).property) ?_ (fun _ _ => stack)
    (fun e g => p.balanced_via (L.via g e)) a
  intro v x h b
  have t := ((L.pair h).balancedSlots true).property
  have s := p.balanced_via (L.via (L.localizesHoms h b) (L.hasLabel_blue h)) t
  apply p.balanced_one ((p.unitR.isomorphic x).symm.retractOfCopies.transL
    (((L.pair h).overhang false).map (p.tensor.right x)))
  exact p.balanced_one (Isomorphic.retractOfCopies ⟨(p.assoc.app x _ _).symm⟩) (stack s t)

def doubleCharge (v : TorusLabel) : p.balancedSlots :=
  (⟨_, L.balanced (L.chargeRules.doubleCharge v).choose_spec⟩ : {x // p.Balanced x})

lemma hasLabel_doubleCharge (v) : L.chargeLabels.HasLabel (v+v) [] (L.doubleCharge v).val :=
  (L.chargeRules.doubleCharge v).choose_spec

lemma exists_shift {ps} {x y : p.balancedSlots} (a : L.chargeLabels.HasLabel v ps x.val)
    (b : L.chargeLabels.HasLabel v ps y.val) :
    ∃ d, p.splitSlots.EquivalentShift (p.raiseSlot.obj x) (p.raiseSlot.obj y) (writheShift d) := by
  obtain ⟨d, ⟨e⟩⟩ := L.chargeRules.unique_label.change a b
  exact ⟨-d, (p.slots.gradedRestriction_mutuallyGenerate _ e.mutuallyGenerate).map _⟩

lemma rate_exact {ps k} {x y : p.balancedSlots}
    (a : L.chargeLabels.assigned 0 ps k x.val)
    (b : L.chargeLabels.assigned 0 ps k y.val) :
    p.splitSlots.EquivalentShift (p.raiseSlot.obj x) (p.raiseSlot.obj y) 0 :=
  (p.slots.gradedRestriction_mutuallyGenerate _ (L.chargeRules.unique_label.isomorphic a
        b).mutuallyGenerate).map _

end ChargeDecomposition

namespace DualWeightObjects
variable {p : SlotSystem} {w : TranslationWeights p} {v} (d : DualWeightObjects w v)

lemma doubleCharge_generates {r m}
    (h : p.splitSlots.EquivalentShift (p.splitTensor.obj r (d.splitObject false)) (d.splitObject true) m)
      (c) :
    p.splitSlots.GeneratedByOne r (p.splitTensor.obj (d.splitObject true) (d.line true c)) m := by
  have k :
      p.splitSlots.GeneratedByOne p.splitSlotsVac (p.splitTensor.obj (d.splitObject false)
          (d.line true c)) 0 :=
    (d.dual false c).symm_zero.1.transL (p.splitTensor.generatedByOneL ((d.realizesWeights false).occurs _) _)
  exact (p.tensor_unitR.equivalentShift r).symm_zero.1.transL
    ((p.splitTensor.generatedByOneR _ k).transL
      ((p.tensor_assoc.equivalentShift ..).symm_zero.1.transL (p.splitTensor.generatedByOneL h.1 _)))

lemma doubleCharge_hasWeight {r m} (n : v ≠ 0)
    (h : p.splitSlots.EquivalentShift (p.splitTensor.obj r (d.splitObject false))
        (d.splitObject true) m) :
    w.HasWeight r (v+v) 0 := by
  have s (c) := (d.realizesWeights true).tensorL ((d.realizesWeights true).hasWeight c)
  have a : p.splitSlots.GeneratedBy r (fun y _ => ∃ i, w.HasWeight y (v+v) (duoLabel v i + v)) :=
    (d.doubleCharge_generates h true).mapGeneration_next ((s true).generatedBy.mono (by
      rintro _ _ ⟨_, i, rfl⟩
      exact ⟨i, (s true).hasWeight i⟩))
  have ne (i) : duoLabel v i + -v ≠ v+v := by
    intro e
    have x := congrArg Prod.fst e
    have y := congrArg Prod.snd e
    apply n
    cases i <;> simp [duoLabel] at x y <;> ext <;> dsimp <;> omega
  have miss := (s false).excludesWeight ne
  refine w.hasWeight_of_generates _ _ (a.filter (Q := fun x _ => w.HasWeight x (v+v) 0) ?_)
    (fun _ _ g => g)
  rintro y _ ⟨i, t⟩ not
  cases i
  · exact (not (by simpa [duoLabel] using t)).elim
  · exact (d.doubleCharge_generates h false).orthogonal (miss _ t).symm

lemma doubleCharge_lines {r m} (n : v ≠ 0)
    (h : p.splitSlots.EquivalentShift (p.splitTensor.obj r (d.splitObject false)) (d.splitObject true)
        (writheShift m)) (c) :
    p.splitSlots.EquivalentShift r (p.splitTensor.obj (d.line true (!c)) (d.line true c))
      (writheShift m) := by
  have g := (d.realizesWeights false).tensorR (d.doubleCharge_hasWeight n h)
  rw [show v+v + duoLabel v false = v by simp [duoLabel]] at g
  have f : ∀ i, (0 : TorusLabel) + duoLabel (-v) i = duoLabel v (!c) ↔ i = c := by
    intro i
    have a : duoLabel (-v) i = -duoLabel v i := by cases i <;> rfl
    rw [zero_add, a, duoLabel_neg, neg_inj]
    exact (duoLabel_injective n).eq_iff
  have k := g.focus (d.realizesWeights true) (.of_mutuallyGenerate h) c (!c) f
    (fun _ => (duoLabel_injective n).eq_iff)
  refine (p.tensor_unitR.equivalentShift r).symm_zero.transL ?_
  refine (p.splitTensor.equivalentShiftR _ (d.dual false c).symm_zero).transL ?_
  exact (p.tensor_assoc.equivalentShift ..).symm_zero.transL (p.splitTensor.equivalentShiftL k _)

end DualWeightObjects

namespace ChargeDecomposition
variable {p : SlotSystem} (L : ChargeDecomposition p)
variable {v : TorusLabel}

abbrev splitDoubleCharge (v) := p.raiseSlot.obj (L.doubleCharge v)

lemma doubleCharge_splitObject (h : Primitive v) :
    ∃ m, p.splitSlots.EquivalentShift (p.splitTensor.obj (L.splitDoubleCharge v)
        ((L.pair h).splitObject false))
      ((L.pair h).splitObject true) (writheShift m) := by
  unfold splitDoubleCharge DualWeightObjects.splitObject
  rw [p.tensor_enter]
  exact L.exists_shift (L.localizesHoms h (L.hasLabel_doubleCharge v)) (L.hasLabel_blue h)

lemma splitDoubleCharge_hasWeight (h : Primitive v) : L.HasWeight (L.splitDoubleCharge v) (v+v) 0 :=
  (L.pair h).doubleCharge_hasWeight h.ne_zero (L.doubleCharge_splitObject h).choose_spec

abbrev weightObject (h : Primitive v) (c) := (L.pair h).line true c

abbrev negativeWeightObject (h : Primitive v) (c) := (L.pair h).line false c

abbrev shiftUnit (h : Primitive v) (c) := (L.pair h).shiftUnit true c

lemma splitDoubleCharge_neutralLabel (h : Primitive v) :
    ∃ m, ∀ c, p.splitSlots.EquivalentShift (L.splitDoubleCharge v)
      (p.splitTensor.obj (L.weightObject h (!c)) (L.weightObject h c)) (writheShift m) :=
  ⟨_, (L.pair h).doubleCharge_lines h.ne_zero (L.doubleCharge_splitObject h).choose_spec⟩

lemma commute (h : Primitive v) : Commute (L.shiftUnit h true) (L.shiftUnit h false) := by
  obtain ⟨m, g⟩ := L.splitDoubleCharge_neutralLabel h
  have a := (g false).symm.trans (g true)
  rw [neg_add_cancel] at a
  have e := p.shiftClass_eq.mpr a
  rw [p.shiftClass_tensor, p.shiftClass_tensor] at e
  exact Units.ext e

lemma opposite (h : Primitive v) :
    ∃ m, ∀ c, p.splitSlots.EquivalentShift (L.weightObject h.neg c) (L.negativeWeightObject h c)
      (writheShift m) := by
  obtain ⟨m, r⟩ :=
    L.exists_shift (x := (L.pair h.neg).balancedSlots true) (y := (L.pair h).balancedSlots false)
    (L.hasLabel_blue h.neg) (L.hasLabel_pair h false)
  refine ⟨m, ((L.pair h.neg).realizesWeights true).align
    ((L.pair h).realizesWeights false) r (duoLabel_injective h.neg.ne_zero)⟩

lemma shiftUnit_neg (h : Primitive v) :
    ∃ m, ∀ c, L.shiftUnit h.neg c = p.invertibleShift m * (L.shiftUnit h c)⁻¹ := by
  obtain ⟨m, g⟩ := L.opposite h
  exact ⟨m, fun c => Units.ext (p.shiftClass_eq_unitShift.mpr (g c))⟩

end ChargeDecomposition

end SlotActions

end

end OAI.Geometry.ExoticSphere

/-! ## Single-crossing calculation -/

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

open AnnularWords (writheShift writheShift_zero writheShift_neg writheShift_add)

namespace ChargeDecomposition
variable {p : SlotSystem} (L : ChargeDecomposition p)

lemma agreesOff_of_triangle (x y z : p.balancedSlots) (h : p.slots.FormsTriangle x.val y.val z.val) :
    p.splitSlots.AgreesOff (p.raiseSlot.obj x) (p.raiseSlot.obj y) (p.raiseSlot.obj z) ∧
    p.splitSlots.AgreesOff (p.raiseSlot.obj y) (p.raiseSlot.obj z) (p.raiseSlot.obj x) := by
  have k : p.balancedSlots.ExactTriangle x y z ∧ p.balancedSlots.ExactTriangle y z x :=
    p.slots.gradedRestriction_edge _ h
  exact ⟨(k.1.splitExtension _).agreesOff, (k.2.splitExtension _).agreesOff⟩

def ComparisonBounds (main first second other : p.splitSlots) : Prop :=
  ∃ m n : ℤ,
    (∀ c, L.ExcludesWeight other 0 c →
      L.WeightBound 0 c first main m ∧ L.WeightBound 0 c second main n) ∧
    (∀ c, L.ExcludesWeight main 0 c →
      L.WeightBound 0 c first second (m - n - 2))

variable {v w u : TorusLabel}

lemma crossing {main first second other : p.balancedSlots}
    (basis : intersectionNumber w v = 1) (g : Primitive u)
    (M : L.chargeLabels.NeutralLabel [v+w, u] main.val)
    (F : L.chargeLabels.HasLabel 0 [v,w,u] first.val)
    (S : L.chargeLabels.HasLabel 0 [w, v, u] second.val)
    (O : L.chargeLabels.HasLabel 0 [v-w, u] other.val) :
    L.ComparisonBounds (p.raiseSlot.obj main) (p.raiseSlot.obj first)
      (p.raiseSlot.obj second) (p.raiseSlot.obj other) := by
  obtain ⟨a, b, A, B, h⟩ := (L.chargeRules.cross basis g (-1)).left (x := main.val) (by rw [neg_add_cancel]; exact M)
  obtain ⟨d, c, D, C, k⟩ := (L.chargeRules.cross_back basis g 1).right (z := main.val) (by rw [sub_self]; exact M)
  have AA := L.chargeLabels.hasLabel A
  have BB := L.chargeLabels.hasLabel B
  have CC := L.chargeLabels.hasLabel C
  have DD := L.chargeLabels.hasLabel D
  let α : p.balancedSlots := (⟨a, L.balanced AA⟩ : {x // p.Balanced x})
  let β : p.balancedSlots := (⟨b, L.balanced BB⟩ : {x // p.Balanced x})
  let γ : p.balancedSlots := (⟨c, L.balanced CC⟩ : {x // p.Balanced x})
  let δ : p.balancedSlots := (⟨d, L.balanced DD⟩ : {x // p.Balanced x})
  have i := agreesOff_of_triangle main α β h
  have j := agreesOff_of_triangle δ γ main k
  obtain ⟨m,f⟩ := L.exists_shift (x:=first) (y:=α) F AA
  obtain ⟨n, s⟩ := L.exists_shift (x := second) (y := γ) S CC
  obtain ⟨_, bO⟩ := L.exists_shift (x := β) (y := other) BB O
  obtain ⟨_, dO⟩ := L.exists_shift (x := δ) (y := other) DD O
  have bd :
      p.splitSlots.EquivalentShift (p.raiseSlot.obj β) (p.raiseSlot.obj δ) (writheShift (-2)) := by
    obtain ⟨l, r, ⟨g⟩⟩ := L.chargeRules.unique_label B D
    obtain rfl : l = 2 := by specialize r rfl; omega
    rw [writheShift_neg]
    apply GradedCategory.EquivalentShift.map
    exact p.slots.gradedRestriction_mutuallyGenerate _ g.mutuallyGenerate
  refine ⟨m, n, ?_, ?_⟩
  · intro v miss
    have bM : L.ExcludesWeight (p.raiseSlot.obj β) 0 v :=
      fun z e => (bO.1.orthogonal (miss z e).symm).symm
    have dM : L.ExcludesWeight (p.raiseSlot.obj δ) 0 v :=
      fun z e => (dO.1.orthogonal (miss z e).symm).symm
    constructor
    · rw [← add_zero m]
      exact TranslationWeights.WeightBound.trans (.of_mutuallyGenerate f)
        (.of_agreesOff i.1.symm bM)
    · rw [← add_zero n]
      exact TranslationWeights.WeightBound.trans (.of_mutuallyGenerate s) (.of_agreesOff j.2 dM)
  · intro v miss
    rw [show m-n-2 = m + (0 + (-2 + (0 + -n))) by omega]
    exact TranslationWeights.WeightBound.trans (.of_mutuallyGenerate f)
      (.trans (.of_agreesOff i.2 miss)
      (.trans (.of_mutuallyGenerate bd) (.trans (.of_agreesOff j.1 miss) (.symm (.of_mutuallyGenerate s)))))

abbrev positiveObject (h : Primitive v) := (L.pair h).splitObject true

abbrev negativeObject (h : Primitive v) := (L.pair h).splitObject false

lemma comparisonBounds (h : intersectionNumber w v = 1) :
    let s := L.negativeObject (primitive_sum h)
    L.ComparisonBounds (p.splitTensor.obj (L.positiveObject (primitive_sum h)) s)
      (p.splitTensor.obj (p.splitTensor.obj (L.positiveObject (primitive_right h))
            (L.positiveObject (primitive_left h))) s)
      (p.splitTensor.obj (p.splitTensor.obj (L.positiveObject (primitive_left h))
            (L.positiveObject (primitive_right h))) s)
      (p.splitTensor.obj (p.splitTensor.obj (L.positiveObject (primitive_diff h)) (L.splitDoubleCharge w))
          s) := by
  simp only [positiveObject, negativeObject, DualWeightObjects.splitObject, splitDoubleCharge,
      p.tensor_enter]
  have S := L.hasLabel_pair (primitive_sum h) false
  have V := L.hasLabel_blue (primitive_right h)
  have W := L.hasLabel_blue (primitive_left h)
  apply L.crossing h (primitive_sum h).neg (L.neutralLabel_pair (primitive_sum h))
  · have g := L.compatibleSlotOperations.stack (L.compatibleSlotOperations.stack V W) S
    rw [duoLabel, add_neg_cancel] at g; exact g
  · have g := L.compatibleSlotOperations.stack (L.compatibleSlotOperations.stack W V) S
    rw [duoLabel, show w + v + -(v+w) = 0 by abel] at g; exact g
  · have g :=
      L.compatibleSlotOperations.stack (L.compatibleSlotOperations.stack (L.hasLabel_blue (primitive_diff h)) (L.hasLabel_doubleCharge w)) S
    rw [duoLabel, show v-w + (w+w) + -(v+w) = 0 by abel] at g; exact g

end ChargeDecomposition

namespace BalancedCrossing

def key (v w : TorusLabel) (b c : Bool) :=
  duoLabel v b + duoLabel w c + duoLabel (-(v+w)) (!b)

def triple (v w : TorusLabel) (i : (Bool × Bool) × Bool) :=
  duoLabel v i.1.1 + duoLabel w i.1.2 + duoLabel (-(v+w)) i.2

def both (v w : TorusLabel) (i : Bool × Bool) :=
  duoLabel (v+w) i.1 + duoLabel (-(v+w)) i.2

def odd (v w : TorusLabel) (i : Bool × Bool) :=
  duoLabel (v-w) i.1 + 0 + duoLabel (-(v+w)) i.2

variable {v w : TorusLabel} (h : intersectionNumber w v = 1)
include h

lemma key_standard (b c) :
    key v w b c = transform (unimodularPair h) (key firstSlope secondSlope b c) := by
  simp only [key, move_add, ← duoLabel_move, move_neg, unimodularPair_firstSlope,
      unimodularPair_secondSlope]

lemma through (b c i) : triple v w i = key v w b c ↔ i = ((b, c), (!b)) := by
  have g : triple v w i = transform (unimodularPair h) (triple firstSlope secondSlope i) := by
    simp only [triple, move_add, ← duoLabel_move, move_neg, unimodularPair_firstSlope,
        unimodularPair_secondSlope]
  rw [key_standard h, g, (move_injective _).eq_iff]
  clear g
  revert b c i
  decide

lemma reverse (b c : Bool) (i : (Bool × Bool) × Bool) :
    duoLabel w i.1.1 + duoLabel v i.1.2 + duoLabel (-(v+w)) i.2 = key v w b c ↔
      i = ((c, b), (!b)) := by
  obtain ⟨⟨z, u⟩, r⟩ := i
  rw [add_comm (duoLabel w _)]
  change triple v w ((u, z), r) = _ ↔ _
  rw [through h]
  simp [and_comm]

lemma both_standard (i) :
    both v w i = transform (unimodularPair h) (both firstSlope secondSlope i) := by
  simp only [both, move_add, ← duoLabel_move, move_neg, unimodularPair_firstSlope,
      unimodularPair_secondSlope]

lemma main (b i) : both v w i = key v w b b ↔ i = (b, (!b)) := by
  rw [key_standard h, both_standard h, (move_injective _).eq_iff]
  revert b i; decide

lemma no_mix (b i) : both v w i ≠ key v w b (!b) := by
  rw [key_standard h, both_standard h, Ne, (move_injective _).eq_iff]
  revert b i; decide

lemma no_plain (b i) : odd v w i ≠ key v w b b := by
  have g : odd v w i = transform (unimodularPair h) (odd firstSlope secondSlope i) := by
    simp only [odd, add_zero, move_add, move_sub, ← duoLabel_move, move_neg,
        unimodularPair_firstSlope, unimodularPair_secondSlope]
  rw [g, key_standard h, Ne, (move_injective _).eq_iff]
  clear g; revert b i; decide

end BalancedCrossing

namespace ChargeDecomposition
variable {p : SlotSystem} (L : ChargeDecomposition p) {v w : TorusLabel}

lemma show_positiveObject (h : Primitive v) :
    L.RealizesWeights v (L.positiveObject h) (duoLabel v) (L.weightObject h) :=
  (L.pair h).realizesWeights true

lemma show_negativeObject (h : Primitive v) :
    L.RealizesWeights (-v) (L.negativeObject h) (duoLabel (-v)) (L.negativeWeightObject h) :=
  (L.pair h).realizesWeights false

lemma turnstile (h : intersectionNumber w v = 1) :
    let x := L.weightObject (primitive_right h)
    let y := L.weightObject (primitive_left h)
    let z := L.weightObject (primitive_sum h)
    ∃ m n, ∀ c,
      p.splitSlots.EquivalentShift (p.splitTensor.obj (x c) (y c)) (z c) (writheShift m) ∧
      p.splitSlots.EquivalentShift (p.splitTensor.obj (y c) (x c)) (z c) (writheShift n) ∧
      p.splitSlots.EquivalentShift (p.splitTensor.obj (x c) (y (!c))) (p.splitTensor.obj (y (!c)) (x c))
        (writheShift (m-n-2)) := by
  obtain ⟨m, n, plain, mixed⟩ := L.comparisonBounds h
  refine ⟨m, n, fun c => ?_⟩
  have x := L.show_positiveObject (primitive_right h)
  have y := L.show_positiveObject (primitive_left h)
  have z := L.show_positiveObject (primitive_sum h)
  have s := L.show_negativeObject (primitive_sum h)
  have d :=
    (L.show_positiveObject (primitive_diff h)).tensorL (L.splitDoubleCharge_hasWeight
        (primitive_left h))
  rw [show v-w + (w+w) = v+w by abel] at d
  have F := (x.tensor y).tensor s
  have B := (y.tensor x).tensor s
  have M := z.tensor s
  have O := d.tensor s
  rw [add_neg_cancel] at F M O
  rw [show w+v + -(v+w) = 0 by abel] at B
  obtain ⟨f, b⟩ :=
    plain (BalancedCrossing.key v w c c) (O.excludesWeight (BalancedCrossing.no_plain h c))
  have a := mixed (BalancedCrossing.key v w c (!c)) (M.excludesWeight (BalancedCrossing.no_mix h c))
  have unit : IsUnit (p.shiftClass (L.negativeWeightObject (primitive_sum h) (!c))) :=
    (L.pair _).unit _ _
  exact ⟨p.cancel_right_of_isUnit unit (F.focus M f ((c,c),(!c)) (c,(!c))
      (BalancedCrossing.through h c c) (BalancedCrossing.main h c)),
    p.cancel_right_of_isUnit unit (B.focus M b ((c,c),(!c)) (c,(!c))
      (BalancedCrossing.reverse h c c) (BalancedCrossing.main h c)),
    p.cancel_right_of_isUnit unit (F.focus B a ((c,!c),(!c)) (((!c),c),(!c))
      (BalancedCrossing.through h c (!c)) (BalancedCrossing.reverse h c (!c)))⟩

lemma shiftUnit_add_of_intersection_one (h : intersectionNumber w v = 1) :
    let x := L.shiftUnit (primitive_right h)
    let y := L.shiftUnit (primitive_left h)
    let z := L.shiftUnit (primitive_sum h)
    ∃ m n, ∀ c,
      x c * y c = p.invertibleShift m * z c ∧
      y c * x c = p.invertibleShift n * z c ∧
      x c * y (!c) = p.invertibleShift (m-n-2) * (y (!c) * x c) := by
  obtain ⟨m, n, e⟩ := L.turnstile h
  refine ⟨m, n, fun c => ?_⟩
  obtain ⟨a, b, d⟩ := e c
  rw [← p.shiftClass_eq_unitShift, p.shiftClass_tensor] at a b d
  rw [p.shiftClass_tensor] at d
  exact ⟨Units.ext a, Units.ext b, Units.ext d⟩

end ChargeDecomposition

end SlotActions

end

end OAI.Geometry.ExoticSphere
