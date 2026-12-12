import OAI.Geometry.ExoticSphere.SlotActions.ChargeNormalForm

/-!
The support of a parallel stack is an integer interval, with both extremal classes attained.
-/

/-! ## Exact supports on a parallel stack -/

namespace OAI

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.Geometry.ExoticSphere.Decomposition OAI.Geometry.ExoticSphere.Charge.Collar
  OAI.Geometry.ExoticSphere.Incidence OAI.Geometry.Manifold.TorusGluing
open OAI.CategoryTheory.Graded.ScalarExtension

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity

namespace Geometry.ExoticSphere.SlotActions
open Skein.TorusSlopes
open OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory (component)

attribute [local irreducible] GradedCategory.CentralFamily.rootExtension GradedCategory.Karoubi
  GradedCategory.CentralFamily.baseChange
  GradedCategory.PreservesBoth.extendFunctor GradedCategory.PreservesFamily.extendFunctor
attribute [local irreducible] SlotSystem.splitTensor SlotSystem.actAtPort SlotSystem.changeBasis
  SlotSystem.slotDiscriminant SlotSystem.vertexDiscriminants
  GradedCategory.CentralFamily.karoubiRoot GradedCategory.CentralFamily.conjugateKaroubi GradedCategory.CentralFamily.extendKaroubiCenter SlotSystem.splitSlotsCenterMap SlotSystem.splitVertexCenterMap TranslationAction.splitAction TranslationAction.splitVertex
  SlotSystem.slotRatio SlotSystem.legRatio

namespace ChargeLabels
variable {S : Morita.BundledCategory}

def ParallelStack (c : ChargeLabels S) (v : TorusLabel) (n : ℕ) (x : S) : Prop :=
  c.NeutralLabel (List.replicate (n*2) v) x

variable {c : ChargeLabels S} {v} {n : ℕ} {x y}

lemma ParallelStack.isomorphic (h : c.ParallelStack v n x) (i : S.Isomorphic x y) :
    c.ParallelStack v n y :=
  c.isomorphic h i

variable {vac : S} {pair : S → S → S} {turn : TorusMatrix → S → S}
  (p : c.Compatible vac pair turn)
include p

lemma Compatible.parallelStack_vac (v) : c.ParallelStack v 0 vac := p.eye

lemma Compatible.parallelStack_pair {m}
    (h : c.ParallelStack v n x) (k : c.ParallelStack v m y) :
    c.ParallelStack v (n+m) (pair x y) := by
  rw [ParallelStack, _root_.add_mul, List.replicate_add]
  simpa using p.neutralLabel h k

lemma Compatible.parallelStack_turn (t) (h : c.ParallelStack v n x) :
    c.ParallelStack (transform t v) n (turn t x) := by
  simpa [swung, ParallelStack, move_zero] using p.turn t h

end ChargeLabels

namespace ChargeDecomposition
variable {p : SlotSystem} (L : ChargeDecomposition p)
variable {v u : TorusLabel} {m n : ℕ}

structure ChargeRange (v : TorusLabel) (n : ℕ) (x : p.splitSlots) : Prop where
  generatedBy : p.splitSlots.GeneratedBy x (fun y d => d = 0 ∧ ∃ k : ℤ, k.natAbs ≤ n ∧ y = L.pureCharge (k • v))
  east : p.splitSlots.GeneratedByOne (L.pureCharge (n • v)) x 0
  west : p.splitSlots.GeneratedByOne (L.pureCharge (-(n • v))) x 0

lemma ChargeRange.across {L : ChargeDecomposition p} {x y}
    (h : L.ChargeRange v n x) (e : p.splitSlots.EquivalentShift y x 0) :
    L.ChargeRange v n y where
  generatedBy := e.1.mapGeneration_zero h.generatedBy
  east := h.east.transR e.symm_zero.1
  west := h.west.transR e.symm_zero.1

lemma ChargeRange.tensor {L : ChargeDecomposition p} {x y}
    (h : L.ChargeRange v n x) (k : L.ChargeRange v m y) :
    L.ChargeRange v (n+m) (p.splitTensor.obj x y) where
  generatedBy := by
    refine p.splitTensor.mapGeneration_next h.generatedBy k.generatedBy ?_
    rintro _ _ ⟨rfl, i, a, rfl⟩ _ _ ⟨rfl, j, b, rfl⟩
    have e := L.pureCharge_parallel (u := i • v) (v := j • v)
      (by rw [meet_zsmul_left, meet_zsmul_right, meet_self, _root_.MulZeroClass.mul_zero, _root_.MulZeroClass.mul_zero])
    exact e.1.use ⟨by simp, i+j, by omega, by rw [add_smul]⟩
  east := by
    rw [add_nsmul]
    exact (L.pureCharge_parallel (by rw [meet_nsmul_left,meet_nsmul_right,meet_self,
      _root_.MulZeroClass.mul_zero, _root_.MulZeroClass.mul_zero])).symm_zero.1.transL (p.splitTensor.generatedByOne₀ h.east k.east)
  west := by
    rw [add_nsmul, neg_add]
    exact (L.pureCharge_parallel (by rw [meet_neg_left,meet_neg_right,neg_neg,
      meet_nsmul_left, meet_nsmul_right, meet_self, _root_.MulZeroClass.mul_zero, _root_.MulZeroClass.mul_zero])).symm_zero.1.transL
      (p.splitTensor.generatedByOne₀ h.west k.west)

lemma vac_chargeRange (v) : L.ChargeRange v 0 p.splitSlotsVac where
  generatedBy := L.vacuum_equivalent_zeroCharge.1.use ⟨rfl, 0, le_rfl, by rw [zero_smul]⟩
  east := by rw [zero_smul]; exact L.vacuum_equivalent_zeroCharge.symm_zero.1
  west := by rw [zero_smul,neg_zero]; exact L.vacuum_equivalent_zeroCharge.symm_zero.1

lemma pair_chargeRange (h : Primitive v) :
    L.ChargeRange v 1 (p.splitTensor.obj ((L.pair h).splitObject true)
        ((L.pair h).splitObject false)) := by
  let s := (L.pair h).realizesWeights
  constructor
  · refine p.splitTensor.mapGeneration_next (s true).generatedBy (s false).generatedBy ?_
    rintro _ _ ⟨rfl, c, rfl⟩ _ _ ⟨rfl, b, rfl⟩
    by_cases e : c = b
    · subst b
      exact (((L.pair h).dual true c).transL L.vacuum_equivalent_zeroCharge).1.use
        ⟨by simp, 0, by decide, by rw [zero_smul]⟩
    cases c <;> cases b <;> try contradiction
    · exact (L.unitEnd_negative h).equivalentShift_pureCharge.1.use ⟨by simp, -1, by decide, by simp⟩
    · exact (L.unitEnd_positive h).equivalentShift_pureCharge.1.use ⟨by simp, 1, by decide, by simp⟩
  · rw [one_smul]
    exact (L.unitEnd_positive h).equivalentShift_pureCharge.symm_zero.1.transL
      (p.splitTensor.generatedByOne₀ ((s true).occurs _) ((s false).occurs _))
  · rw [one_smul]
    exact (L.unitEnd_negative h).equivalentShift_pureCharge.symm_zero.1.transL
      (p.splitTensor.generatedByOne₀ ((s true).occurs _) ((s false).occurs _))

lemma pair_parallelStack (h : Primitive v) :
    L.chargeLabels.ParallelStack v 1 (p.tensor.obj₂ ((L.pair h).raw true) ((L.pair h).raw false)) :=
  L.chargeRules.flip (.cons (.inl rfl) (.cons (.inr rfl) .nil)) (L.neutralLabel_pair h)

lemma exists_parallelStack (h : Primitive v) (n) :
    ∃ x : p.balancedSlots, L.chargeLabels.ParallelStack v n x.val ∧ L.ChargeRange v n
      (p.raiseSlot.obj x) := by
  induction n with
  | zero => exact ⟨p.balancedUnit,L.compatibleSlotOperations.parallelStack_vac _,L.vac_chargeRange _⟩
  | succ n ih =>
    obtain ⟨x, a, b⟩ := ih
    refine ⟨p.balancedTensor.obj x (p.balancedTensor.obj ((L.pair h).balancedSlots _)
          ((L.pair h).balancedSlots _)),
      L.compatibleSlotOperations.parallelStack_pair a (L.pair_parallelStack h), ?_⟩
    rw [← p.tensor_enter, ← p.tensor_enter]
    exact b.tensor (L.pair_chargeRange h)

lemma chargeRange (h : Primitive v) {x : p.balancedSlots}
    (a : L.chargeLabels.ParallelStack v n x.val) :
    L.ChargeRange v n (p.raiseSlot.obj x) := by
  obtain ⟨_, b, t⟩ := L.exists_parallelStack h n
  exact t.across (L.rate_exact a b)

lemma parallelStack_balanced {x} (a : L.chargeLabels.ParallelStack v n x) : p.Balanced x :=
  L.balanced (L.chargeLabels.hasLabel a)

lemma doubled_ne {u v : TorusLabel} (n : u ≠ v) : u+u ≠ v+v := by
  intro e
  have x := congrArg Prod.fst e
  have y := congrArg Prod.snd e
  apply n
  ext <;> dsimp at * <;> omega

lemma pureCharge_orthogonal {u v : TorusLabel} (n : u ≠ v) :
    p.splitSlots.Orthogonal (L.pureCharge u) (L.pureCharge v) :=
  (L.pureCharge_hasWeight u).orthogonal (L.pureCharge_hasWeight v) (doubled_ne n)

lemma changeBasis_pureCharge (t : TorusMatrix) (v) :
    p.splitSlots.GeneratedByOne ((p.changeBasis t).obj (L.pureCharge v))
      (L.pureCharge (t.det • transform t v)) 0 := by
  have s := (L.pureCharge_hasWeight v).changeBasis_zero t
  rw [move_add, smul_add] at s
  obtain ⟨u, h, n, rfl⟩ := multiple v
  obtain ⟨x, a, b⟩ := L.exists_parallelStack h n
  have e := b.east.map (p.changeBasis t)
  rw [p.changeBasis_enter] at e
  have c := L.chargeRange (x := (p.balancedTurn t).obj x) (h.map t) (L.compatibleSlotOperations.parallelStack_turn t a)
  apply (e.mapGeneration_zero c.generatedBy).filter
  rintro _ _ ⟨rfl, k, _, rfl⟩ no
  exact s.orthogonal (L.pureCharge_hasWeight _) (doubled_ne fun eq =>
    no ⟨congrArg L.pureCharge eq.symm, rfl⟩)

def symmetrizedRatio (n : ℤ) : p.splitSlots.Center :=
  ↑(p.slotRatio ^ n) + (↑(p.slotRatio ^ (-n)) : p.splitSlots.Center)

lemma symmetrizedRatio_neg (n : ℤ) :
    symmetrizedRatio (p:=p) (-n) = symmetrizedRatio n := by rw [symmetrizedRatio,symmetrizedRatio,neg_neg,add_comm]

lemma symmetrizedRatio_mirror (n : ℤ) :
    p.slotDiscriminant.conjugateKaroubi.Sends (symmetrizedRatio n) (symmetrizedRatio n) := by
  have e := (p.mirror_slotRatio.zpow n).add (p.mirror_slotRatio.zpow (-n))
  rw [←zpow_neg_one, ←zpow_mul, ←zpow_mul,
    neg_one_mul, neg_one_mul, neg_neg] at e
  rw [add_comm (↑(p.slotRatio ^ (-n)) : p.splitSlots.Center)] at e
  exact e

lemma symmetrizedRatio_sep (L : ChargeDecomposition p) {n k : ℤ} (h : n ≠ k) (g : n ≠ -k) :
    IsUnit (symmetrizedRatio (p := p) n - symmetrizedRatio k) := by
  let X := p.slotRatio ^ n
  let Y := p.slotRatio ^ k
  let Z := p.slotRatio ^ (-k)
  let W := p.slotRatio ^ (-n)
  have yz : (Y : p.splitSlots.Center) * Z = 1 := by
    unfold Z Y; rw [zpow_neg, Units.mul_inv]
  have xw : (X : p.splitSlots.Center) * W = 1 := by
    unfold X W; rw [zpow_neg, Units.mul_inv]
  have e :
      (X : p.splitSlots.Center) * (symmetrizedRatio n - symmetrizedRatio k) =
        ((X : p.splitSlots.Center) - Y.val) * ((X : p.splitSlots.Center) - Z.val) := by
    change (X : p.splitSlots.Center) * (((X : p.splitSlots.Center) + W.val) -
        ((Y : p.splitSlots.Center) + Z.val)) = _
    linear_combination xw - yz
  apply isUnit_of_mul_isUnit_right (x := (X : p.splitSlots.Center))
  rw [e]
  exact (L.localScalars.slotRatio_sep h).mul (L.localScalars.slotRatio_sep g)

def symmetrizedTest (u : TorusLabel) : p.splitSlots.Center := L.test u + L.test (-u)

lemma symmetrizedTest_mirror (u) :
    p.slotDiscriminant.conjugateKaroubi.Sends (L.symmetrizedTest u) (L.symmetrizedTest u) := by
  have e (w) : p.slotDiscriminant.conjugateKaroubi.Sends (L.test w) (L.test w) := by
    rw [TranslationWeights.test, TranslationAction.splitAction]
    exact (p.conjugateKaroubi_fixes_splitSlotsCenter _).pow _
  exact (e u).add (e (-u))

lemma symmetrizedTest_eq (a : intersectionNumber v u = 1) (k : ℤ) :
    component (L.pureCharge (k • v)) (L.symmetrizedTest u) =
      component (L.pureCharge (k • v)) (symmetrizedRatio ((k.natAbs : ℤ)*2)) := by
  have f := L.pureCharge_hasWeight (k • v)
  rw [symmetrizedTest, map_add, f u, f (-u), L.character_charge, L.character_charge,
    meet_neg_right, meet_add_left, meet_zsmul_left, a, mul_one, ←map_add]
  change component _ (symmetrizedRatio (k+k)) = _
  rcases (show k+k = (k.natAbs : ℤ)*2 ∨ k+k = -((k.natAbs : ℤ)*2) by omega)
    with g|g
  · rw [g]
  · rw [g, symmetrizedRatio_neg]

lemma select_more (h : Primitive v) (n i : ℕ) (g : i ≤ n) :
    ∃ z, p.slotDiscriminant.conjugateKaroubi.Sends z z ∧
      (∀ k : ℤ, k.natAbs = n → component (L.pureCharge (k • v)) z = 1) ∧
      (∀ k : ℤ, k.natAbs < i → component (L.pureCharge (k • v)) z = 0) := by
  induction i with
  | zero =>
    exact ⟨1, .one, fun _ _ => map_one _, fun _ _ => by omega⟩
  | succ i ih =>
    obtain ⟨z, m, e, w⟩ := ih (by omega)
    obtain ⟨u, a⟩ : ∃ u, intersectionNumber v u = 1 := by
      obtain ⟨u, a⟩ := h.bezout
      exact ⟨-u, by rw [meet_neg_right, meet_skew, a, neg_neg]⟩
    obtain ⟨r, t⟩ := L.symmetrizedRatio_sep (n := n*2) (k := i*2) (by omega) (by omega)
    have s : p.slotDiscriminant.conjugateKaroubi.Sends r r := by rw [t]; exact (symmetrizedRatio_mirror _).sub (symmetrizedRatio_mirror _)
    refine ⟨z * ((L.symmetrizedTest u - symmetrizedRatio (i*2)) * (r⁻¹).val),
      m.mul (((L.symmetrizedTest_mirror u).sub (symmetrizedRatio_mirror _)).mul s.inv), ?_, ?_⟩
    · intro k b
      rw [map_mul, e k b, one_mul, map_mul, map_sub, L.symmetrizedTest_eq a, b, ←map_sub, ← t,
        ←map_mul, Units.mul_inv, map_one]
    · intro k b
      rw [map_mul]
      rcases (show k.natAbs < i ∨ k.natAbs = i by omega) with c | c
      · rw [w k c, _root_.MulZeroClass.zero_mul]
      · rw [map_mul, map_sub, L.symmetrizedTest_eq a, c, sub_self, _root_.MulZeroClass.zero_mul,
            _root_.MulZeroClass.mul_zero]

structure ExtremalShifts (u : TorusLabel) (x : p.splitSlots) : Prop where
  generatedBy : p.splitSlots.GeneratedBy x (fun y d => d = 0 ∧ ∃ v, EqualUpToSign u v ∧ y = L.pureCharge v)
  occurs (v : TorusLabel) : EqualUpToSign u v → p.splitSlots.GeneratedByOne (L.pureCharge v) x 0

end ChargeDecomposition
end Geometry.ExoticSphere.SlotActions

namespace CategoryTheory.Graded.ScalarExtension.GradedCategory

/-- x splits an endomorphism of y. -/
def Splits (S : GradedCategory) (x y : S) (e : S.EndZero y) : Prop :=
  ∃ (i : S.h x y) (p : S.h y x), S.IsHomogeneous 0 i ∧ S.IsHomogeneous 0 p ∧
    p ▪ i = S.one x ∧ i ▪ p = e.cls

namespace Splits
variable {S T : GradedCategory} {x y b : S} {e : S.EndZero y} {z : S.Center}

lemma map (h : S.Splits x y e) (F : S.GradedFunctor T) :
    T.Splits (F.obj x) (F.obj y) (F.endZero y e) := by
  obtain ⟨i, p, g, k, a, b⟩ := h
  exact ⟨_,_,F.grade g,F.grade k, by rw [←F.comp,a,F.iden],
    by rw [←F.comp,b,F.endZero_cls]⟩

lemma map_generation (h : S.Splits x y e) : S.GeneratedByOne x y 0 := by
  obtain ⟨i, p, g, k, a, _⟩ := h
  exact .single (by rwa [neg_zero]) k a

lemma full (h : S.Splits x y (component y z)) : component x z = 1 := by
  obtain ⟨i, p, _, _, a, b⟩ := h
  apply EndZero.ext
  rw [EndZero.one_cls, ← S.mul_one (component x z).cls, ←a,
    ← S.assoc, z.nat, ←b, ← S.assoc, a, S.one_mul, a]

lemma away (h : S.Splits x y (component y z)) (n : component b z = 0) : S.Orthogonal x b :=
  z.orthogonal (z := 1) (w := 0) (by simp) (by rw [map_one, h.full]) (by rw [map_zero, n])

lemma generatedTotalZero (h : S.Splits x y (component y z)) (n : component b z = 1)
    (a : S.GeneratedByOne b y 0) : S.GeneratedByOne b x 0 := by
  obtain ⟨i, p, g, k, _, e⟩ := h
  unfold GeneratedByOne
  refine GeneratedByList.map_generation (a.map_generation.test _ .zero
      (fun _ _ => GeneratedByList.add) ?_)
  rintro _ _ j q ⟨rfl, rfl⟩ gj gq
  have f : (q ▪ i) ▪ (p ▪ j) = q ▪ j := by
    rw [S.assoc, ← S.assoc i, e, z.nat, n, EndZero.one_cls, S.mul_one]
  rw [←f]
  exact .factor ⟨rfl, rfl⟩ (k.mulL gj) (gq.mulR g)

end Splits

lemma CentralFamily.cut_back {S} {P : CentralFamily S Unit} (x : S) {z : P.splitExtension.Center}
    (m : P.conjugateKaroubi.Sends z z)
    (h : IsIdempotentElem (component (P.baseChange.obj x) z)) :
    ∃ e : S.EndZero x, IsIdempotentElem e ∧
      (∀ a : S.h x x, e.cls ▪ a = a ▪ e.cls) ∧
      ∀ y, S.Splits y x e → P.splitExtension.Splits (P.baseChange.obj y) (P.baseChange.obj x)
        (component (P.baseChange.obj x) z) := by
  obtain ⟨e, t⟩ := P.descendCenter m x
  refine ⟨e, EndZero.ext ?_, ?_, fun _ k => by rw [← t]; exact k.map _⟩
  · apply P.baseChange_injective
    rw [←P.baseChange.endZero_cls, map_mul, ←P.baseChange.endZero_cls, t, h.eq]
  · intro a
    apply P.baseChange_injective
    rw [P.baseChange.comp, P.baseChange.comp, ←P.baseChange.endZero_cls, t, z.nat]

end CategoryTheory.Graded.ScalarExtension.GradedCategory

namespace Geometry.ExoticSphere.SlotActions
open Skein.TorusSlopes
open OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory (component)

attribute [local irreducible] GradedCategory.CentralFamily.rootExtension GradedCategory.Karoubi
  GradedCategory.CentralFamily.baseChange
  GradedCategory.PreservesBoth.extendFunctor GradedCategory.PreservesFamily.extendFunctor
attribute [local irreducible] SlotSystem.splitTensor SlotSystem.actAtPort SlotSystem.changeBasis
  SlotSystem.slotDiscriminant SlotSystem.vertexDiscriminants
  GradedCategory.CentralFamily.karoubiRoot GradedCategory.CentralFamily.conjugateKaroubi GradedCategory.CentralFamily.extendKaroubiCenter SlotSystem.splitSlotsCenterMap SlotSystem.splitVertexCenterMap TranslationAction.splitAction TranslationAction.splitVertex
  SlotSystem.slotRatio SlotSystem.legRatio

namespace ChargeDecomposition
variable {v u w : TorusLabel}

lemma same_symm : EqualUpToSign u v → EqualUpToSign v u
  | .inl e => .inl e.symm
  | .inr e => .inr (by rw [e,neg_neg])

lemma same_trans (h : EqualUpToSign u v) (k : EqualUpToSign v w) : EqualUpToSign u w := by
  rcases h with rfl|rfl; exact k
  rcases k with rfl|rfl
  · exact .inr rfl
  · exact .inl (neg_neg _)

lemma same_turn (t : TorusMatrix) (h : EqualUpToSign u v) :
    EqualUpToSign (transform t u) (t.det • transform t v) := by
  apply same_trans (v := transform t v)
  · rcases h with rfl|rfl
    · exact .inl rfl
    · exact .inr (move_neg ..)
  · rcases det_or t with e|e
    · exact .inl (by rw [e, one_smul])
    · exact .inr (by rw [e, neg_one_smul, neg_neg])

lemma same_end (v) {k : ℤ} {n : ℕ} (g : k.natAbs = n) : EqualUpToSign (n • v) (k • v) := by
  rcases (show k = (n:ℤ) ∨ k = -(n:ℤ) by omega) with rfl|rfl
  · exact .inl (by simp)
  · exact .inr (by simp)

variable {p : SlotSystem} (L : ChargeDecomposition p)

/-- Project onto the two endpoints. -/
lemma project (h : Primitive v) {n} {x : p.balancedSlots}
    (a : L.chargeLabels.ParallelStack v n x.val) :
    ∃ e : p.balancedSlots.EndZero x, IsIdempotentElem e ∧
      (∀ b : p.balancedSlots.h x x, p.balancedSlots.mul e.cls b = p.balancedSlots.mul b e.cls) ∧
      ∀ y, p.balancedSlots.Splits y x e → L.ExtremalShifts (n • v) (p.raiseSlot.obj y) := by
  have d := L.chargeRange h a
  obtain ⟨z, m, yes, no⟩ := L.select_more h n n le_rfl
  have f : IsIdempotentElem (component (p.raiseSlot.obj x) z) := by
    rw [IsIdempotentElem, ← map_mul]
    apply d.generatedBy.component
    rintro _ _ ⟨_, k, i, rfl⟩
    rw [map_mul]
    rcases i.eq_or_lt with g|g
    · rw [yes k g, one_mul]
    · rw [no k g, _root_.MulZeroClass.zero_mul]
  obtain ⟨e, r, s, t⟩ := GradedCategory.CentralFamily.cut_back x m f
  refine ⟨e, r, s, fun y i => ?_⟩
  have c := t y i
  constructor
  · apply (c.map_generation.mapGeneration_zero d.generatedBy).filter
    rintro _ _ ⟨rfl, k, j, rfl⟩ bad
    rcases j.eq_or_lt with g|g
    · exact (bad ⟨rfl, _, same_end v g, rfl⟩).elim
    · exact c.away (no k g)
  · intro u g
    rcases same_symm g with rfl|rfl
    · exact c.generatedTotalZero (by rw [show n • v = (n : ℤ) • v by simp]; exact yes _ (by simp)) d.east
    · exact c.generatedTotalZero (by rw [show -(n • v) = (-(n : ℤ)) • v by simp]; exact yes _ (by simp)) d.west

lemma vac_extremalShifts : L.ExtremalShifts 0 p.splitSlotsVac where
  generatedBy := L.vacuum_equivalent_zeroCharge.1.use ⟨rfl, _, .inl rfl, rfl⟩
  occurs v g := by
    obtain rfl : v = 0 := by rcases same_symm g with rfl|rfl <;> simp
    exact L.vacuum_equivalent_zeroCharge.symm_zero.1

namespace ExtremalShifts
variable {L} {x y : p.splitSlots}

lemma across (h : L.ExtremalShifts u x) (e : p.splitSlots.EquivalentShift y x 0) :
    L.ExtremalShifts u y where
  generatedBy := e.1.mapGeneration_zero h.generatedBy
  occurs v g := (h.occurs v g).transR e.symm_zero.1

lemma same (h : L.ExtremalShifts u x) (s : EqualUpToSign u v) :
    L.ExtremalShifts v x where
  generatedBy := h.generatedBy.mono (by
    rintro _ _ ⟨rfl, _, g, rfl⟩
    exact ⟨rfl, _, same_trans (same_symm s) g, rfl⟩)
  occurs _ g := h.occurs _ (same_trans s g)

lemma orth (h : L.ExtremalShifts u x) (k : L.ExtremalShifts v y) (n : ¬ EqualUpToSign u v) :
    p.splitSlots.Orthogonal x y := by
  apply h.generatedBy.apart₂ k.generatedBy
  rintro _ _ ⟨_, _, a, rfl⟩ _ _ ⟨_, _, b, rfl⟩
  exact L.pureCharge_orthogonal (by rintro rfl; exact n (same_trans a (same_symm b)))

lemma changeBasis (h : L.ExtremalShifts u x) (t : TorusMatrix)
    (k : L.ExtremalShifts (transform t u) y) :
    p.splitSlots.GeneratedByOne ((p.changeBasis t).obj x) y 0 := by
  apply (h.generatedBy.map (p.changeBasis t)).trans
  rintro _ _ ⟨_, ⟨rfl, _, a, rfl⟩, rfl⟩
  exact ((L.changeBasis_pureCharge t _).transL (k.occurs _ (same_turn t a))).use ⟨rfl, zero_add _⟩

lemma tensor (h : L.ExtremalShifts u x) (k : L.ExtremalShifts v y) {P}
    (f : ∀ a b, EqualUpToSign u a → EqualUpToSign v b → ∃ z, L.ExtremalShifts (a+b) z ∧
        P z (degreeShift a b)) :
    p.splitSlots.GeneratedBy (p.splitTensor.obj x y) P := by
  refine p.splitTensor.mapGeneration_next h.generatedBy k.generatedBy ?_
  rintro _ _ ⟨rfl, a, i, rfl⟩ _ _ ⟨rfl, b, j, rfl⟩
  obtain ⟨z, r, m⟩ := f a b i j
  exact ((L.pureCharge_tensor a b).1.transR (r.occurs _ (.inl rfl))).use (by simpa)

lemma unit_ne_zero (h : L.ExtremalShifts u x) (v : p.splitSlots.one p.splitSlotsVac ≠ 0) :
    p.splitSlots.one x ≠ 0 := by
  intro dead
  have pay := (L.pureCharge_cancel u).symm_zero.1.transL
    (p.splitTensor.generatedByOneL (h.occurs u (.inl rfl)) _)
  have empty : p.splitSlots.GeneratedBy p.splitSlotsVac (fun _ _ => False) := by
    refine pay.mapGeneration_zero (.of_zero ?_)
    rw [← show (p.splitTensor.left (L.pureCharge (-u))).obj x = p.splitTensor.obj x
        (L.pureCharge (-u)) from rfl,
      ← GradedCategory.GradedFunctor.iden, dead, map_zero]
  exact v (empty.detects_out (by simp))

end ExtremalShifts
end ChargeDecomposition
end Geometry.ExoticSphere.SlotActions
end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Geometry.ExoticSphere.SlotActions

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

structure ExtremalRepresentatives {q p : SlotSystem}
    (j : ActionMap q.toSlotCategories p.toSlotCategories) extends ChargeDecomposition p where
  preservesMark : PreservesMark q p j
  gradedRetraction : j.slots.HomRetraction
  perfect : q.slots.IsComplete
  unit_ne_zero : p.slots.one p.slotUnit ≠ 0
  axial_pair_lifts : ∃ x, chargeLabels.ParallelStack firstSlope 1 (j.slots.obj x)
  generated_by_neutral (x) : q.slots.BuiltFrom (fun y => ∃ ps, chargeLabels.HasLabel 0 ps (j.slots.obj y)) x

namespace SlotSystem
variable (p : SlotSystem)

abbrev toBalanced {x} (h : p.Balanced x) : p.balancedSlots := (⟨x, h⟩ : {x // p.Balanced x})

abbrev splitLift {x} (h : p.Balanced x) : p.splitSlots := p.raiseSlot.obj (p.toBalanced h)

variable {x y}

lemma splitLift_mutuallyGenerate (h : p.Balanced x) (k : p.Balanced y) {d}
    (e : p.slots.MutuallyGenerate x y d) : p.splitSlots.EquivalentShift (p.splitLift h)
      (p.splitLift k) d := by
  unfold splitLift
  exact (p.slots.gradedRestriction_mutuallyGenerate (Subtype.val (p := p.Balanced))
      (x := p.toBalanced h) (y := p.toBalanced k) e).map p.raiseSlot

lemma splitLift_apart (h : p.Balanced x) (k : p.Balanced y) :
    p.splitSlots.Orthogonal (p.splitLift h) (p.splitLift k) ↔ p.slots.Orthogonal x y :=
  p.slotDiscriminant.orthogonal_baseChange

lemma lower (h : p.Balanced x) {P}
    (e : p.splitSlots.GeneratedBy (p.splitLift h) (fun z d => ∃ y, P y d ∧ ∃ k : p.Balanced y,
          z = p.splitLift k)) :
    p.slots.RetractOfShifts x P := by
  have s : p.balancedSlots.GeneratedBy (p.toBalanced h) (fun y d => P y.val d) := by
    apply p.slotDiscriminant.descend
    exact e.mono (by rintro _ _ ⟨y, m, k, rfl⟩; exact ⟨p.toBalanced k, m, rfl⟩)
  exact s.map_to (p.slots.gradedRestrictionIn _) (fun _ _ a => a)

lemma splitLift_zero (h : p.Balanced x) :
    p.splitSlots.one (p.splitLift h) = 0 ↔ p.slots.one x = 0 := by
  unfold splitLift
  rw [← p.raiseSlot.iden, ← map_zero (p.raiseSlot.h (x := p.toBalanced h) (y := p.toBalanced h))]
  exact (p.slotDiscriminant.baseChange_injective ..).eq_iff

end SlotSystem

variable {q p : SlotSystem} {j : ActionMap q.toSlotCategories p.toSlotCategories}

namespace ExtremalRepresentatives
variable (C : ExtremalRepresentatives (q := q) (p := p) j)
variable {x y : q.slots} {u v : TorusLabel}

include C in
lemma forgetPhase {Q} (h : p.Balanced (j.slots.obj x))
    (e : p.splitSlots.GeneratedBy (p.splitLift h) (fun z d => ∃ y, Q y d ∧
      ∃ k : p.Balanced (j.slots.obj y), z = p.splitLift k)) :
    q.slots.RetractOfShifts x Q := by
  apply C.gradedRetraction.reflectsRetractsOfShifts.mp
  apply p.lower h
  exact e.mono (by rintro _ _ ⟨y, a, k, rfl⟩; exact ⟨_, ⟨y, a, rfl⟩, k, rfl⟩)

include C in
lemma forgetPhase_from {a} (i : p.slots.Isomorphic (j.slots.obj x) a) (h : p.Balanced a) {Q}
    (e : p.splitSlots.GeneratedBy (p.splitLift h) (fun z d => ∃ y, Q y d ∧
      ∃ k : p.Balanced (j.slots.obj y), z = p.splitLift k)) :
    q.slots.RetractOfShifts x Q :=
  C.forgetPhase (p.balanced_via i.diagonalRetract h)
    ((p.splitLift_mutuallyGenerate _ _ i.mutuallyGenerate).1.mapGeneration_zero e)

include C in
lemma forgetPhase_cut (h : p.Balanced (j.slots.obj x)) {e : p.balancedSlots.EndZero
      (p.toBalanced h)}
    (t : IsIdempotentElem e)
    (c : ∀ b, p.balancedSlots.mul e.cls b = p.balancedSlots.mul b e.cls) :
    ∃ y, ∃ k : p.Balanced (j.slots.obj y), p.balancedSlots.Splits (p.toBalanced k) _ e := by
  have g : Morita.Homogeneous 0 e.cls := e.grade
  have m : e.cls ⋄ e.cls = e.cls := congrArg GradedCategory.EndZero.cls t.eq
  obtain ⟨y, i, w⟩ :=
    C.perfect.split x (C.gradedRetraction.retractMap e.cls) (C.gradedRetraction.retractMap_gr g)
    (by rw [←C.gradedRetraction.retractMap_comp, m])
  let l := i.map j.slots
  refine ⟨y, p.balanced_one l.retractOfCopies h, l.inl, l.out, l.deg_inl, l.deg_out, l.id, ?_⟩
  change j.slots.mapCohomology i.inl ⋄ j.slots.mapCohomology i.out = _
  rw [← j.slots.underlying.mapCohomology_mul, w]
  exact C.gradedRetraction.retractMap_proj _ g m (fun b _ => c b)

include C in
lemma has_parallelStack (h : Primitive v) (n) :
    ∃ x, C.chargeLabels.ParallelStack v n (j.slots.obj x) := by
  obtain ⟨t, _, rfl⟩ := h.turn
  obtain ⟨z, a⟩ := C.axial_pair_lifts
  have s : C.chargeLabels.ParallelStack _ _ (j.slots.obj ((q.turn t).obj z)) :=
    (C.compatibleSlotOperations.parallelStack_turn t a).isomorphic ((C.preservesMark.turn t).symm.isomorphic z)
  induction n with
  | zero => exact ⟨q.slotUnit,(C.compatibleSlotOperations.parallelStack_vac _).isomorphic C.preservesMark.vac.symm⟩
  | succ n ih =>
    obtain ⟨x, g⟩ := ih
    exact ⟨q.tensor.obj₂ x ((q.turn t).obj z),
      (C.compatibleSlotOperations.parallelStack_pair g s).isomorphic (C.preservesMark.stack.symm.isomorphic (x, (q.turn t).obj z))⟩

structure RealizesExtrema (v : TorusLabel) (x : q.slots) : Prop where
  balanced : p.Balanced (j.slots.obj x)
  extremalShifts : C.ExtremalShifts v (p.splitLift balanced)

lemma vac_realizesExtrema : C.RealizesExtrema 0 q.slotUnit where
  balanced := p.balanced_via C.preservesMark.vac.diagonalRetract p.balanced_vac
  extremalShifts := C.vac_extremalShifts.across (p.splitLift_mutuallyGenerate _ p.balanced_vac C.preservesMark.vac.mutuallyGenerate)

lemma has_realizesExtrema (v) : ∃ x, C.RealizesExtrema v x := by
  obtain ⟨u, h, n, rfl⟩ := multiple v
  obtain ⟨x, a⟩ := C.has_parallelStack h n
  obtain ⟨e, r, s, t⟩ := C.project h (x := p.toBalanced (C.parallelStack_balanced a)) a
  obtain ⟨y, k, c⟩ := C.forgetPhase_cut _ r s
  exact ⟨y, k, t _ c⟩

lemma realizesExtrema_same (s : EqualUpToSign u v) (h : C.RealizesExtrema u x) :
    C.RealizesExtrema v x :=
  ⟨h.balanced, h.extremalShifts.same s⟩

def extremalObject (v : TorusLabel) : q.slots :=
  if v = 0 then q.slotUnit else (C.has_realizesExtrema v).choose

lemma extremalObject_zero : C.extremalObject 0 = q.slotUnit := by
  rw [extremalObject, ite_eq_left rfl]

lemma extremalObject_realizesExtrema (v) : C.RealizesExtrema v (C.extremalObject v) := by
  by_cases g : v = 0
  · subst v; rw [C.extremalObject_zero]; exact C.vac_realizesExtrema
  · rw [extremalObject, ite_eq_right g]; exact (C.has_realizesExtrema v).choose_spec

lemma extremalObject_neg (v) : C.extremalObject (-v) = C.extremalObject v := by
  have e : C.RealizesExtrema (-v) = C.RealizesExtrema v :=
    funext fun _ => propext ⟨C.realizesExtrema_same (.inr rfl), C.realizesExtrema_same (.inr (neg_neg _).symm)⟩
  unfold extremalObject
  simp only [neg_eq_zero, e]

lemma extremalObject_same (s : EqualUpToSign u v) : C.extremalObject u = C.extremalObject v := by
  rcases s with rfl|rfl
  · rfl
  · exact C.extremalObject_neg _

abbrev balancedLift (v) := p.toBalanced (C.extremalObject_realizesExtrema v).balanced

abbrev splitLift (v) := p.splitLift (C.extremalObject_realizesExtrema v).balanced

lemma extremalObject_extremalShifts (v) : C.ExtremalShifts v (C.splitLift v) :=
  (C.extremalObject_realizesExtrema v).extremalShifts

lemma extremalObject_lower (v) : p.splitSlots.GeneratedByOne (C.pureCharge v) (C.splitLift v) 0 :=
  (C.extremalObject_extremalShifts v).occurs v (.inl rfl)

include C in
lemma vacuum_unit_ne_zero : p.splitSlots.one p.splitSlotsVac ≠ 0 :=
  (p.splitLift_zero p.balanced_vac).not.mpr C.unit_ne_zero

lemma extremalObject_unit_ne_zero (v) : q.slots.one (C.extremalObject v) ≠ 0 :=
  C.gradedRetraction.zero.not.mp ((p.splitLift_zero _).not.mp
      ((C.extremalObject_realizesExtrema v).extremalShifts.unit_ne_zero C.vacuum_unit_ne_zero))

lemma extremalObject_orth (u v) (n : ¬ EqualUpToSign u v) :
    q.slots.Orthogonal (C.extremalObject u) (C.extremalObject v) :=
  C.gradedRetraction.orthogonal.mp ((p.splitLift_apart _ _).mp
      ((C.extremalObject_realizesExtrema u).extremalShifts.orth
        (C.extremalObject_realizesExtrema v).extremalShifts n))

lemma extremalObject_turn (t : TorusMatrix) (v) :
    q.slots.RetractOfCopies ((q.turn t).obj (C.extremalObject v)) (C.extremalObject (transform t v))
      0 := by
  apply C.forgetPhase_from ((C.preservesMark.turn t).isomorphic (C.extremalObject v))
    ((p.balancedTurn t).obj (C.balancedLift v)).property
  change p.splitSlots.GeneratedBy (p.raiseSlot.obj ((p.balancedTurn t).obj (C.balancedLift v))) _
  rw [←p.changeBasis_enter]
  exact ((C.extremalObject_extremalShifts v).changeBasis t (C.extremalObject_extremalShifts _)).use
    ⟨_, ⟨rfl, rfl⟩, _, rfl⟩

lemma extremalObject_stack (u v) :
    q.slots.RetractOfShifts (q.tensor.obj₂ (C.extremalObject u) (C.extremalObject v))
    (fun x d => ∃ a b, EqualUpToSign u a ∧ EqualUpToSign v b ∧ x = C.extremalObject (a+b) ∧ d =
        degreeShift a b) := by
  apply C.forgetPhase_from (C.preservesMark.stack.isomorphic (C.extremalObject u,
        C.extremalObject v))
    (p.balancedTensor.obj (C.balancedLift u) (C.balancedLift v)).property
  change p.splitSlots.GeneratedBy (p.raiseSlot.obj (p.balancedTensor.obj (C.balancedLift u)
        (C.balancedLift v))) _
  rw [←p.tensor_enter]
  apply (C.extremalObject_extremalShifts u).tensor (C.extremalObject_extremalShifts v)
  intro a b s t
  exact ⟨_, C.extremalObject_extremalShifts _, _, ⟨a, b, s, t, rfl, rfl⟩, _, rfl⟩

lemma hasLabel_occurs {ps} (a : C.chargeLabels.HasLabel 0 ps (j.slots.obj x)) :
    q.slots.DiagonalGenerated x (Set.range C.extremalObject) := by
  have g := C.balanced a
  apply C.forgetPhase g
  refine (C.stipend_nil (x := p.toBalanced g) a).map_generation.trans ?_
  rintro _ _ ⟨⟨v, rfl⟩, m⟩
  exact (C.extremalObject_lower v).use ⟨C.extremalObject v, ⟨⟨v, rfl⟩, by rwa [add_zero]⟩, _, rfl⟩

lemma parallelStack_occurs (h : Primitive v) {n} (a : C.chargeLabels.ParallelStack v n
      (j.slots.obj x)) :
    q.slots.RetractOfShifts x (fun y d => d = 0 ∧ ∃ k : ℤ, k.natAbs ≤ n ∧ y =
        C.extremalObject (k • v)) := by
  have g := C.parallelStack_balanced a
  apply C.forgetPhase g
  refine (C.chargeRange h (x := p.toBalanced g) a).generatedBy.trans ?_
  rintro _ _ ⟨rfl, k, i, rfl⟩
  exact (C.extremalObject_lower _).use ⟨_, ⟨zero_add _, k, i, rfl⟩, _, rfl⟩

lemma extremalObject_gen : q.slots.Generates C.extremalObject := by
  apply generates_iff.mpr
  intro x
  apply (C.generated_by_neutral x).bind
  rintro _ ⟨_, a⟩
  exact (C.hasLabel_occurs a).builtFrom

end ExtremalRepresentatives

end Geometry.ExoticSphere.SlotActions

end

end

end OAI
