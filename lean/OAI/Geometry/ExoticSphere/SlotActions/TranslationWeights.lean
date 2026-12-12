import OAI.CategoryTheory.Graded.TraceRoots
import OAI.Geometry.ExoticSphere.SlotActions.GradedRestriction

/-!
Total signed weight and charge specify the two labels used to split translations.
-/

/-! ## The trace-ratio parameter -/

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

attribute [local irreducible] GradedCategory.CentralFamily.rootExtension GradedCategory.Karoubi
  GradedCategory.CentralFamily.baseChange
  GradedCategory.PreservesBoth.extendFunctor GradedCategory.PreservesFamily.extendFunctor
attribute [local irreducible] SlotSystem.splitTensor SlotSystem.actAtPort SlotSystem.changeBasis
  GradedCategory.CentralFamily.karoubiRoot GradedCategory.CentralFamily.conjugateKaroubi GradedCategory.CentralFamily.extendKaroubiCenter

namespace TraceRatio

def half (A : Type) [Ring A] [Algebra ℂ A] : A := algebraMap ℂ A ((2 : ℂ)⁻¹)

lemma twice_half (A : Type) [Ring A] [Algebra ℂ A] : 2 * half A = 1 := by
  simpa only [half, map_mul, map_one, map_ofNat] using congrArg (algebraMap ℂ A)
    (show 2 * (2 : ℂ)⁻¹ = 1 by norm_num)

lemma half_twice (A : Type) [Ring A] [Algebra ℂ A] : half A * 2 = 1 := by
  rw [mul_two, ← two_mul, twice_half]

lemma two_unit (A : Type) [Ring A] [Algebra ℂ A] : IsUnit (2 : A) :=
  ⟨⟨2, _, twice_half A, half_twice A⟩, rfl⟩

variable {A : Type} [CommRing A] [_root_.Algebra ℂ A]

def ratio (t z : A) := half A * (t - 2 + z)

lemma ratio_mul {t z : A} (h : z^2 = t*(t-4)) :
    ratio t z * ratio t (-z) = 1 := by
  unfold ratio
  linear_combination -(half A)^2 * h + (2 * half A + 1) * twice_half A

lemma ratio_sum (t z : A) : ratio t z + ratio t (-z) = t - 2 := by
  unfold ratio
  linear_combination (t - 2) * twice_half A

lemma ratio_quad {t z : A} (h : z^2 = t*(t-4)) :
    (t+z)^2 = 4*t*ratio t z := by
  unfold ratio
  linear_combination h - 2*t*(t-2+z) * twice_half A

def ratioUnit (t z : A) (h : z^2 = t*(t-4)) : Aˣ :=
  ⟨ratio t z, ratio t (-z), ratio_mul h, (mul_comm ..).trans (ratio_mul h)⟩

lemma ratioUnit_trace (t z : A) (h) :
    ↑(ratioUnit t z h) + ↑((ratioUnit t z h)⁻¹) = t - 2 :=
  ratio_sum t z

variable {S T : GradedCategory}

lemma sends_half (F : S.GradedFunctor T) : F.Sends (half _) (half _) := by
  intro x
  simp only [half, AlgHom.commutes]

lemma sends_ratioUnit {F : S.GradedFunctor T} {t z t' z'} (ht : F.Sends t t') (hz : F.Sends z z')
    {h h'} : F.Sends ↑(ratioUnit t z h) ↑(ratioUnit t' z' h') := by
  change F.Sends (ratio t z) (ratio t' z')
  exact (sends_half F).mul ((ht.sub (.num 2)).add hz)

lemma sends_inverse {F : S.GradedFunctor S} {t z} (ht : F.Sends t t) (hz : F.Sends z (-z))
    {h} : F.Sends ↑(ratioUnit t z h) ↑((ratioUnit t z h)⁻¹) := by
  change F.Sends (ratio t z) (ratio t (-z))
  exact (sends_half F).mul ((ht.sub (.num 2)).add hz)

end TraceRatio

namespace SlotSystem
variable (p : SlotSystem)

lemma splitSlots_sq :
    (p.slotDiscriminant.karoubiRoot ())^2 = p.splitSlotsScalarAction p.t *
      (p.splitSlotsScalarAction p.t - 4) := by
  rw [p.slotDiscriminant.karoubiRoot_sq]
  change p.splitSlotsScalarAction p.discriminant = _
  rw [discriminant, map_mul, map_sub, map_ofNat]

lemma splitVertex_sq {i} (j : IncidentSlots i) :
    ((p.vertexDiscriminants i).karoubiRoot j)^2 = p.splitVertexScalarAction j p.t *
      (p.splitVertexScalarAction j p.t - 4) := by
  rw [(p.vertexDiscriminants i).karoubiRoot_sq]
  change p.splitVertexScalarAction j p.discriminant = _
  rw [discriminant, map_mul, map_sub, map_ofNat]

def slotRatio : p.splitSlots.Centerˣ :=
  TraceRatio.ratioUnit _ _ p.splitSlots_sq

def legRatio {i} (j : IncidentSlots i) : (p.splitVertex i).Centerˣ :=
  TraceRatio.ratioUnit _ _ (p.splitVertex_sq j)

attribute [local irreducible] slotDiscriminant vertexDiscriminants

lemma tensor_slotRatioL : p.splitTensor.SendsL p.slotRatio p.slotRatio :=
  fun y => TraceRatio.sends_ratioUnit (p.tensor_scalarActionL p.t y) (p.tensor_shardL y)

lemma tensor_slotRatioR : p.splitTensor.SendsR p.slotRatio p.slotRatio :=
  fun x => TraceRatio.sends_ratioUnit (p.tensor_scalarActionR p.t x) (p.tensor_shardR x)

lemma actAtPort_legRatioL {i} (j k : IncidentSlots i) :
    (p.actAtPort j).SendsL (p.legRatio k) (p.legRatio k) :=
  fun y => TraceRatio.sends_ratioUnit (p.actAtPort_scalarActionL j k p.t y)
    (p.actAtPort_shardL j k y)

lemma actAtPort_slotRatioR {i} (j : IncidentSlots i) :
    (p.actAtPort j).SendsR p.slotRatio (p.legRatio j) :=
  fun x => TraceRatio.sends_ratioUnit (p.actAtPort_scalarActionR j p.t x) (p.actAtPort_shardR j x)

lemma changeBasis_slotRatio (l) : (p.changeBasis l).Sends p.slotRatio p.slotRatio := by
  have h := p.changeBasis_scalarAction l p.t
  rw [turnUnitEnd_t] at h
  exact TraceRatio.sends_ratioUnit h (p.changeBasis_shard l)

lemma mirror_scalarAction (a) :
    p.slotDiscriminant.conjugateKaroubi.Sends (p.splitSlotsScalarAction a)
      (p.splitSlotsScalarAction a) :=
  p.slotDiscriminant.conjugateKaroubi_extendKaroubiCenter (p.faceScalarAction a)

lemma conjugateKaroubi_fixes_splitSlotsCenter (z) :
    p.slotDiscriminant.conjugateKaroubi.Sends (p.splitSlotsCenterMap z) (p.splitSlotsCenterMap z) :=
  p.slotDiscriminant.conjugateKaroubi_extendKaroubiCenter (p.face z)

lemma mirror_slotRatio : p.slotDiscriminant.conjugateKaroubi.Sends p.slotRatio ↑(p.slotRatio⁻¹) :=
  TraceRatio.sends_inverse (p.mirror_scalarAction p.t)
    (p.slotDiscriminant.conjugateKaroubi_karoubiRoot ())

lemma slotRatio_trace : ↑p.slotRatio + ↑(p.slotRatio⁻¹) = p.splitSlotsScalarAction p.t - 2 :=
  TraceRatio.ratioUnit_trace _ _ p.splitSlots_sq

lemma slotRatio_quad : (p.splitSlotsScalarAction p.t + p.slotDiscriminant.karoubiRoot ())^2 =
    4 * p.splitSlotsScalarAction p.t * (↑p.slotRatio : p.splitSlots.Center) :=
  TraceRatio.ratio_quad p.splitSlots_sq

lemma slotRatio_inv_quad : (p.splitSlotsScalarAction p.t - p.slotDiscriminant.karoubiRoot ())^2 =
    4 * p.splitSlotsScalarAction p.t * (↑(p.slotRatio⁻¹) : p.splitSlots.Center) := by
  rw [sub_eq_add_neg]
  exact TraceRatio.ratio_quad (by rw [neg_sq, p.splitSlots_sq])

lemma legRatio_trace {i} (j : IncidentSlots i) :
    ↑(p.legRatio j) + ↑((p.legRatio j)⁻¹) = p.splitVertexScalarAction j p.t - 2 :=
  TraceRatio.ratioUnit_trace _ _ (p.splitVertex_sq j)

attribute [local irreducible] slotRatio legRatio

namespace LocalScalars
variable {p} (h : p.LocalScalars)
open MvPolynomial

def slotClarity (h : p.LocalScalars) :
    TraceSpecialization (id : Unit → Unit) p.splitSlots.Center where
  specialize := p.splitSlotsCenterMap.comp p.slot
  unit {f} n := by
    have nf : f ≠ 0 := fun g => n (by rw [g, map_zero])
    exact (h.slot nf).map p.splitSlotsCenterMap
  traceRoot _ := p.slotRatio
  trace i := by
    rw [AlgHom.comp_apply, p.slot_X]
    exact p.slotRatio_trace

def legClarity (h : p.LocalScalars) (i) :
    TraceSpecialization (incidentCap i) (p.splitVertex i).Center where
  specialize := (p.splitVertexCenterMap i).comp (p.vertex i)
  unit n := (h.vertex n).map (p.splitVertexCenterMap i)
  traceRoot j := p.legRatio j
  trace j := by
    rw [AlgHom.comp_apply, p.vertex_X]
    exact p.legRatio_trace j

include h

lemma slotRatio_sep {m n : ℤ} (ne : m ≠ n) :
    IsUnit ((↑(p.slotRatio ^ m) : p.splitSlots.Center) - ↑(p.slotRatio ^ n)) :=
  h.slotClarity.separate_pow ne

lemma symmetrizedRatio_sep {i} (inj : Function.Injective (incidentCap i))
    {n m : IncidentSlots i → ℤ}
    (ne : n ≠ m) (g : ℂ) :
    IsUnit ((↑(∏ j, p.legRatio j ^ n j) : (p.splitVertex i).Center) -
      g • (↑(∏ j, p.legRatio j ^ m j) : (p.splitVertex i).Center)) :=
  (h.legClarity i).separate_inj inj ne g

lemma symmetrizedRatio_sep_odd {i} {n m : IncidentSlots i → ℤ} (o : Odd ((∑ j, n j) - ∑ j, m j))
    {r : ℤ} (nz : r ≠ 0) (g : ℂ) :
    IsUnit ((↑(∏ j, p.legRatio j ^ (r * n j)) : (p.splitVertex i).Center) -
      g • (↑(∏ j, p.legRatio j ^ (r * m j)) : (p.splitVertex i).Center)) :=
  (h.legClarity i).separate_odd o nz g

lemma parameter_isUnit : IsUnit p.t :=
  (p.coeff_X () ▸ h.coeff (X_ne_zero ()))

lemma sub_four_isUnit : IsUnit (p.t - 4) := by
  have n : X () - 4 ≠ (0 : Morita.PolynomialRing Unit) := by
    intro k
    apply_fun (aeval (fun _ => (0 : ℂ))) at k
    rw [map_sub, map_ofNat, map_zero, aeval_X] at k
    norm_num at k
  have g := h.coeff n
  rwa [map_sub, p.coeff_X, map_ofNat] at g

lemma delta_unit : IsUnit p.discriminant :=
  h.parameter_isUnit.mul h.sub_four_isUnit

end LocalScalars
end SlotSystem

end SlotActions

end

end OAI.Geometry.ExoticSphere

/-! ## Splitting labels -/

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

variable {p : SlotSystem}

structure TranslationWeights (p : SlotSystem) where
  localScalars : p.LocalScalars
  translations : TranslationAction p
  scalarUnit : p.gradedTensor.UnitEndˣ
  scalar_invariant (l : TorusMatrix) : l.det = 1 → p.turnUnitEnd l scalarUnit = scalarUnit

namespace TranslationWeights
variable (w : TranslationWeights p)

def centralUnit : p.splitSlots.Centerˣ :=
  Units.map p.splitSlotsScalarAction.toMonoidHom w.scalarUnit

def legCentralUnit {i} (j : IncidentSlots i) : (p.splitVertex i).Centerˣ :=
  Units.map (p.splitVertexScalarAction j).toMonoidHom w.scalarUnit

def test (v : TorusLabel) := w.translations.splitAction v ^ 2

def character (b c v : TorusLabel) : p.splitSlots.Centerˣ :=
  w.centralUnit ^ intersectionNumber b v * p.slotRatio ^ intersectionNumber c v

def HasWeight (x : p.splitSlots) (b c : TorusLabel) : Prop :=
  ∀ v, component x (w.test v) = component x (w.character b c v)

lemma zero_test : w.test 0 = 1 := by
  unfold test TranslationAction.splitAction
  rw [w.translations.zero, map_one, one_pow]

lemma add_test (v z) : w.test (v+z) = w.test v * w.test z := by
  unfold test TranslationAction.splitAction
  rw [w.translations.add, map_mul, mul_pow]

lemma braid_test (v) : p.splitTensor.PreservesCenterProduct (w.test v) (w.test v) (w.test v) := by
  rw [test, _root_.sq]
  exact (w.translations.splitSlots_tensor v).mul (w.translations.splitSlots_tensor v)

lemma turn_test (l v) : (p.changeBasis l).Sends (w.test v) (w.test (transform l v)) :=
  (w.translations.splitSlots_changeBasis l v).pow _

lemma tensor_centralUnitL : p.splitTensor.SendsL w.centralUnit w.centralUnit := p.tensor_scalarActionL _

lemma tensor_centralUnitR : p.splitTensor.SendsR w.centralUnit w.centralUnit := p.tensor_scalarActionR _

lemma actAtPort_centralUnitL {i} (j k : IncidentSlots i) :
    (p.actAtPort j).SendsL (w.legCentralUnit k) (w.legCentralUnit k) :=
  p.actAtPort_scalarActionL j k w.scalarUnit

lemma actAtPort_centralUnitR {i} (j : IncidentSlots i) :
    (p.actAtPort j).SendsR w.centralUnit (w.legCentralUnit j) :=
  p.actAtPort_scalarActionR j w.scalarUnit

lemma changeBasis_centralUnit {l : TorusMatrix} (g : l.det = 1) :
    (p.changeBasis l).Sends w.centralUnit w.centralUnit := by
  have h := p.changeBasis_scalarAction l w.scalarUnit
  rw [w.scalar_invariant _ g] at h
  exact h

lemma characterL (b c v) :
    p.splitTensor.SendsL (w.character b c v) (w.character b c v) :=
  fun y => ((w.tensor_centralUnitL y).zpow _).mul ((p.tensor_slotRatioL y).zpow _)

lemma characterR (b c v) :
    p.splitTensor.SendsR (w.character b c v) (w.character b c v) :=
  fun x => ((w.tensor_centralUnitR x).zpow _).mul ((p.tensor_slotRatioR x).zpow _)

lemma changeBasis_character {l : TorusMatrix} (g : l.det = 1) (b c v) :
    (p.changeBasis l).Sends (w.character b c v) (w.character b c v) :=
  ((w.changeBasis_centralUnit g).zpow _).mul ((p.changeBasis_slotRatio l).zpow _)

lemma character_zero (v) : w.character 0 0 v = 1 := by
  simp [character, meet_zero_left]

lemma character_charge (c v) : w.character 0 c v = p.slotRatio ^ intersectionNumber c v := by
  simp [character, meet_zero_left]

lemma character_add (b c b' c' v) :
    w.character (b+b') (c+c') v = w.character b c v * w.character b' c' v := by
  simp only [character, meet_add_left, zpow_add]
  exact mul_mul_mul_comm ..

lemma character_walk (b c v z) :
    w.character b c (v+z) = w.character b c v * w.character b c z := by
  simp only [character, meet_add_right, zpow_add]
  exact mul_mul_mul_comm ..

lemma character_sep (b) {c c' v} (ne : intersectionNumber c v ≠ intersectionNumber c' v) :
    IsUnit ((↑(w.character b c v) : p.splitSlots.Center) - ↑(w.character b c' v)) := by
  rw [character, character, Units.val_mul, Units.val_mul, ← mul_sub]
  exact Units.isUnit _ |>.mul (w.localScalars.slotRatio_sep ne)

/-- To check spectrum, test translations along a basis. -/
lemma of_basis (x b c) {r s : TorusLabel} (g : intersectionNumber r s = 1)
    (e : component x (w.test r) = component x (w.character b c r))
    (f : component x (w.test s) = component x (w.character b c s)) :
    w.HasWeight x b c := by
  let A : AddSubgroup TorusLabel :=
    { carrier := {v | component x (w.test v) = component x (w.character b c v)}
      add_mem' := by
        intro v z e' f'
        dsimp at *
        rw [w.add_test, w.character_walk, map_mul, Units.val_mul, map_mul, e', f']
      zero_mem' := by simp [character,meet_zero_right,zero_test]
      neg_mem' := by
        intro v e'
        dsimp at *
        apply ((w.character b c v).isUnit.map (component x)).mul_left_cancel
        rw [← map_mul (component x) ↑(w.character b c v) ↑(w.character b c (-v)),
          ← e', ← map_mul, ← w.add_test, ← Units.val_mul, ← w.character_walk]
        simp [zero_test, character, meet_zero_right] }
  intro v
  rw [← bezout_coords g v]
  exact A.add_mem (A.zsmul_mem (show s ∈ A from f) _) (A.zsmul_mem (show r ∈ A from e) _)

lemma colorless : w.HasWeight p.splitSlotsVac 0 0 := by
  intro v
  rw [test, w.character_zero, map_pow, w.translations.splitSlots_vac, one_pow, Units.val_one,
      map_one]

namespace HasWeight
variable {w} {x y : p.splitSlots} {b b' c c' : TorusLabel}

lemma tensor (h : w.HasWeight x b c) (k : w.HasWeight y b' c') :
    w.HasWeight (p.splitTensor.obj x y) (b+b') (c+c') := by
  intro v
  rw [w.character_add, Units.val_mul]
  exact (w.braid_test v).spectrum (w.characterL _ _ _) (w.characterR _ _ _) (h v) (k v)

lemma changeBasis (h : w.HasWeight x b c) {l : TorusMatrix} (g : l.det = 1) :
    w.HasWeight ((p.changeBasis l).obj x) (transform l b) (transform l c) := by
  intro z
  obtain ⟨v, rfl⟩ := move_surjective l z
  rw [character, meet_move, meet_move, g, one_mul, one_mul]
  exact (w.turn_test l v).component_eq (w.changeBasis_character g b c v) (h v)

lemma changeBasis_zero (h : w.HasWeight x 0 c) (l : TorusMatrix) :
    w.HasWeight ((p.changeBasis l).obj x) 0 (l.det • transform l c) := by
  intro z
  obtain ⟨v, rfl⟩ := move_surjective l z
  rw [w.character_charge, meet_zsmul_left, meet_move, ← mul_assoc, det_det, one_mul]
  refine (w.turn_test l v).component_eq ((p.changeBasis_slotRatio l).zpow _) ?_
  rw [← w.character_charge c v]
  exact h v

lemma orthogonal (h : w.HasWeight x b c) (k : w.HasWeight y b c') (ne : c ≠ c') :
    p.splitSlots.Orthogonal x y := by
  obtain ⟨v, g⟩ := not_forall.mp (mt meet_ext_left ne)
  exact (w.test v).orthogonal (w.character_sep _ g) (h v) (k v)

lemma byOne (h : w.HasWeight y b c) {d} (k : p.splitSlots.GeneratedByOne x y d) :
    w.HasWeight x b c := fun v => k.component (h v)

end HasWeight

lemma hasWeight_of_generates (b c) {x P} (k : p.splitSlots.GeneratedBy x P)
    (f : ∀ y d, P y d → w.HasWeight y b c) :
    w.HasWeight x b c :=
  fun v => k.component (fun y d m => f y d m v)

end TranslationWeights

end SlotActions

end

end OAI.Geometry.ExoticSphere
