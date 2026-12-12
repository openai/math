import OAI.CategoryTheory.BigradedDG.SquareZero.CellDiagrams

/-!
A filtered realization on cells determines the base functor and its action on the square-zero ideal.
-/

/-! ## Square-zero cells -/

namespace OAI.CategoryTheory.BigradedDG.SquareZero

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG _root_.CategoryTheory MonoidalCategory
open BigradedDG
universe v u

variable {J : Type u} [Category.{v} J] [HasProjections J]

open FilteredDG
variable {c : GradingBounds}

open Subquotient
open Category

/-- Here the short axis carries the first weight. -/
abbrev twoStepWeight := GradingBounds.gradedFiltered.truncateFirst

abbrev idealWeight : Weight := (1, 0)

lemma map_differential {V W : Cochain} (f : V ⟶ W) (x) : f (V.d x) = W.d (f x) :=
  f.comm _

lemma level {V W : Cochain} (f : V ⟶ W) (i) (x) :
    f (V.cx.proj i x) = W.cx.proj i (f x) :=
  Algebra.BigradedComplex.Grading.map_proj V.cx.toGrading W.cx.toGrading f.map
    (@fun _ _ h => f.preservesDegree h) i x

namespace ExtensionFiltration

variable {A : SplitDiagram J DG.DGCat} (b : ExtensionFiltration A)
  {x : J} {i j k : Label A x}

abbrev ideal (i j : Label A x) := b.all.component true x i j

abbrev slice (n : ℕ) (i j : Label A x) := (b.part n).component true x i j

abbrev filterInclusion (n) (i j : Label A x) : b.slice n i j ⟶ b.ideal i j :=
  (b.send n).app true x i j

/-- The square-zero extension cell. -/
def directSum (i j : Label A x) : Cochain := SquareZeroExtension.sum (cell A i j) (b.ideal i j)

def projectBase (i j : Label A x) : b.directSum i j ⟶ cell A i j :=
  SquareZeroExtension.left _ _

def idealProjection (i j : Label A x) : b.directSum i j ⟶ b.ideal i j :=
  SquareZeroExtension.right _ _

def baseInclusion (i j : Label A x) : cell A i j ⟶ b.directSum i j :=
  SquareZeroExtension.liftL _ _

def idealInclusion (i j : Label A x) : b.ideal i j ⟶ b.directSum i j :=
  SquareZeroExtension.liftR _ _

lemma both {z z' : b.directSum i j}
    (l : b.projectBase i j z = b.projectBase i j z') (r : b.idealProjection i j z =
        b.idealProjection i j z') :
    z = z' := Prod.ext l r

lemma projectBase_baseInclusion (i j : Label A x) (u) :
    b.projectBase i j (b.baseInclusion i j u) = u := rfl

lemma projectBase_idealInclusion (i j : Label A x) (u) :
    b.projectBase i j (b.idealInclusion i j u) = 0 := rfl

lemma idealProjection_baseInclusion (i j : Label A x) (u) :
    b.idealProjection i j (b.baseInclusion i j u) = 0 := rfl

lemma idealProjection_idealInclusion (i j : Label A x) (u) :
    b.idealProjection i j (b.idealInclusion i j u) = u := rfl

lemma eq_base_add_ideal (z : b.directSum i j) :
    z = b.baseInclusion i j (b.projectBase i j z) + b.idealInclusion i j
      (b.idealProjection i j z) :=
  SquareZeroExtension.sum_eq ..

def bimodule (x : J) : Bimodule (A.obj x) (A.obj x) where
  C := b.ideal
  leftAct := b.all.left true x
  rightAct := b.all.right true x
  assocLeft _ _ _ _ _ _ _ := b.all.laws.left_left ..
  assocRight _ _ _ _ := b.all.laws.right_right ..
  assoc' _ _ _ := (b.all.laws.left_right ..).symm

def multiplication (i j k : Label A x) :
    Pairing (b.directSum j k) (b.directSum i j) (b.directSum i k) :=
  SquareZeroExtension.compose (b.bimodule x) i j k

lemma base_multiplication (i j k : Label A x) (u v) :
    b.projectBase i k ((b.multiplication i j k).e u v) =
      (cell_pair A i j k).e (b.projectBase j k u) (b.projectBase i j v) :=
  SquareZeroExtension.basePart_compose (b.bimodule x) i j k u v

lemma idealProjection_multiplication (i j k : Label A x) (u v) :
    b.idealProjection i k ((b.multiplication i j k).e u v) =
      (b.all.left true x i j k).e (b.projectBase j k u) (b.idealProjection i j v) +
      (b.all.right true x i j k).e (b.idealProjection j k u) (b.projectBase i j v) :=
  SquareZeroExtension.modulePart_compose (b.bimodule x) i j k u v

lemma multiplication_baseInclusion (i j k : Label A x) (u v) :
    (b.multiplication i j k).e (b.baseInclusion j k u) (b.baseInclusion i j v) =
      b.baseInclusion i k ((cell_pair A i j k).e u v) := by
  apply b.both
  · rw [base_multiplication, projectBase_baseInclusion, projectBase_baseInclusion,
        projectBase_baseInclusion]
  rw [idealProjection_multiplication, idealProjection_baseInclusion, idealProjection_baseInclusion,
      idealProjection_baseInclusion, map_zero, map_zero, LinearMap.zero_apply, add_zero]

lemma multiplication_left (i j k : Label A x) (u v) :
    (b.multiplication i j k).e (b.baseInclusion j k u) (b.idealInclusion i j v) =
      b.idealInclusion i k ((b.all.left true x i j k).e u v) := by
  apply b.both
  · rw [base_multiplication, projectBase_idealInclusion, projectBase_idealInclusion, map_zero]
  rw [idealProjection_multiplication, idealProjection_idealInclusion,
      idealProjection_idealInclusion, projectBase_idealInclusion, projectBase_baseInclusion,
      map_zero, add_zero]

lemma multiplication_right (i j k : Label A x) (u v) :
    (b.multiplication i j k).e (b.idealInclusion j k u) (b.baseInclusion i j v) =
      b.idealInclusion i k ((b.all.right true x i j k).e u v) := by
  apply b.both
  · rw [base_multiplication, projectBase_idealInclusion, projectBase_idealInclusion, map_zero,
        LinearMap.zero_apply]
  rw [idealProjection_multiplication, idealProjection_idealInclusion,
      idealProjection_idealInclusion, projectBase_baseInclusion, idealProjection_baseInclusion,
      map_zero, zero_add]

def multiplication_one (i : Label A x) := b.baseInclusion i i (cell_one A i)

lemma multiplication_one_left (i j : Label A x) (v) :
    (b.multiplication i j j).e (b.multiplication_one j) v = v := by
  unfold multiplication_one
  apply b.both
  · rw [base_multiplication, projectBase_baseInclusion]; exact (A.obj x).comp_id _
  rw [idealProjection_multiplication, projectBase_baseInclusion, idealProjection_baseInclusion,
      b.all.laws.left_one, map_zero, LinearMap.zero_apply, add_zero]

lemma multiplication_one_right (i j : Label A x) (v) :
    (b.multiplication i i j).e v (b.multiplication_one i) = v := by
  unfold multiplication_one
  apply b.both
  · rw [base_multiplication, projectBase_baseInclusion]; exact (A.obj x).id_comp _
  rw [idealProjection_multiplication, projectBase_baseInclusion, idealProjection_baseInclusion,
      b.all.laws.right_one, map_zero, zero_add]

def extensionCategory (x : J) : DG.DGCat where
  Obj := Label A x
  homComplex := b.directSum
  comp := b.multiplication
  assoc' := SquareZeroExtension.assoc (b.bimodule x) _ _ _ _
  units := {
    u := b.multiplication_one
    deg i := (b.baseInclusion i i).preservesDegree ((A.obj x).unit_deg)
    d i := by
      change (b.directSum i i).d (b.baseInclusion i i ((A.obj x).unit i)) = 0
      erw [← map_differential, (A.obj x).unit_closed, map_zero]
    after := b.multiplication_one_left
    before := b.multiplication_one_right }

def baseFunctor (x : J) : A.obj x ⟶ b.extensionCategory x where
  obj := id
  map := b.baseInclusion
  map_unit _ := rfl
  map_comp _ _ := (b.multiplication_baseInclusion ..).symm

def projection (x : J) : b.extensionCategory x ⟶ A.obj x where
  obj := id
  map := b.projectBase
  map_unit _ := rfl
  map_comp _ _ := b.base_multiplication ..

def weightOperator (i j : Label A x) : b.directSum i j ⟶ b.directSum i j :=
  𝟙 _ + (b.idealProjection i j ≫ b.idealInclusion i j)

lemma weightOperator_eq (z : b.directSum i j) :
    b.weightOperator i j z = z + b.idealInclusion i j (b.idealProjection i j z) := rfl

lemma base_weightOperator (z : b.directSum i j) :
    b.projectBase i j (b.weightOperator i j z) = b.projectBase i j z := by
  rw [weightOperator_eq, map_add, projectBase_idealInclusion, add_zero]

lemma idealProjection_weightOperator (z : b.directSum i j) :
    b.idealProjection i j (b.weightOperator i j z) = eigenvalue idealWeight • b.idealProjection i j
      z := by
  rw [weightOperator_eq, map_add, idealProjection_idealInclusion]
  simp [eigenvalue, two_smul]

lemma weightOperator_baseInclusion (u) :
    b.weightOperator i j (b.baseInclusion i j u) = b.baseInclusion i j u := by
  rw [weightOperator_eq, idealProjection_baseInclusion, map_zero, add_zero]

lemma baseInclusion_weight (i j : Label A x) (u) :
    b.baseInclusion i j u ∈ eigenspace (b.weightOperator i j) 0 := by
  rw [mem_eigenspace, weightOperator_baseInclusion, eigenvalue_zero, one_smul]

lemma idealInclusion_weight (i j : Label A x) (u) :
    b.idealInclusion i j u ∈ eigenspace (b.weightOperator i j) idealWeight := by
  rw [mem_eigenspace, weightOperator_eq, idealProjection_idealInclusion]
  simp [eigenvalue, two_smul]

lemma base_skip {w} (ne : w ≠ 0) {z : b.directSum i j}
    (hz : z ∈ eigenspace (b.weightOperator i j) w) :
    b.projectBase i j z = 0 := by
  by_contra h
  refine ne (eigenvalue_injective (smul_left_injective ℂ h ?_))
  dsimp only
  rw [← map_smul, ← mem_eigenspace.mp hz, base_weightOperator, eigenvalue_zero, one_smul]

lemma idealProjection_skip {w} (ne : w ≠ idealWeight) {z : b.directSum i j}
    (hz : z ∈ eigenspace (b.weightOperator i j) w) :
    b.idealProjection i j z = 0 := by
  by_contra h
  refine ne (eigenvalue_injective (smul_left_injective ℂ h ?_))
  dsimp only
  rw [← map_smul, ← mem_eigenspace.mp hz, idealProjection_weightOperator]

def filteredSubspace (i j : Label A x) (n : ℕ) : Submodule ℂ (b.ideal i j) :=
  (b.filterInclusion n i j).map.range

lemma belongs {n} {z : b.ideal i j} :
    z ∈ b.filteredSubspace i j n ↔ ∃ u, b.filterInclusion n i j u = z :=
  Iff.rfl

lemma monotone_filtration (i j : Label A x) : Monotone (b.filteredSubspace i j) := by
  refine monotone_nat_of_le_succ (fun n z hz => ?_)
  obtain ⟨u, rfl⟩ := b.belongs.mp hz
  exact b.belongs.mpr ⟨_, Chains.app_eq u (b.square n x i j)⟩

lemma left_level {n} (u) {v} (hv : v ∈ b.filteredSubspace i j n) :
    (b.all.left true x i j k).e u v ∈ b.filteredSubspace i k n := by
  obtain ⟨v, rfl⟩ := b.belongs.mp hv
  exact b.belongs.mpr ⟨_, (b.send n).left true x i j k u v⟩

lemma right_level {n} {u} (hu : u ∈ b.filteredSubspace j k n) (v) :
    (b.all.right true x i j k).e u v ∈ b.filteredSubspace i k n := by
  obtain ⟨u, rfl⟩ := b.belongs.mp hu
  exact b.belongs.mpr ⟨_, (b.send n).right true x i j k u v⟩

def grading (i j : Label A x) : WeightFiltration (b.directSum i j) where
  weightOperator := b.weightOperator i j
  span := by
    rw [eq_top_iff]
    intro z _
    rw [b.eq_base_add_ideal z]
    exact Submodule.add_mem _
      (Submodule.mem_iSup_of_mem 0 (b.baseInclusion_weight ..))
      (Submodule.mem_iSup_of_mem idealWeight (b.idealInclusion_weight ..))
  F n := (b.filteredSubspace i j n).comap (b.idealProjection i j).map
  F_mono _ _ h _ hv := b.monotone_filtration i j h hv
  exhaustive z := b.exhaustive _ _ _ (b.idealProjection i j z)
  stable n l z hz := by
    change b.idealProjection i j z ∈ b.filteredSubspace i j n at hz
    obtain ⟨v, e⟩ := b.belongs.mp hz
    change b.idealProjection i j _ ∈ b.filteredSubspace i j n
    rw [level, ← e, ← level]
    exact b.belongs.mpr ⟨_, rfl⟩
  diff_mem := by
    intro n z hz
    change b.idealProjection i j z ∈ b.filteredSubspace i j n at hz
    obtain ⟨v, e⟩ := b.belongs.mp hz
    change b.idealProjection i j _ ∈ b.filteredSubspace i j n
    rw [map_differential, ← e, ← map_differential]
    exact b.belongs.mpr ⟨_, rfl⟩
  weightOperator_mem := by
    intro n z hz
    change b.idealProjection i j _ ∈ b.filteredSubspace i j n
    rw [idealProjection_weightOperator]
    exact Submodule.smul_mem _ _ hz

lemma mem_filtration_iff {z : b.directSum i j} {n} :
    z ∈ (b.grading i j).F n ↔ b.idealProjection i j z ∈ b.filteredSubspace i j n :=
  Iff.rfl

lemma baseInclusion_bounded (i j : Label A x) (n) (v) :
    b.baseInclusion i j v ∈ (b.grading i j).F n := by
  rw [mem_filtration_iff, idealProjection_baseInclusion]
  exact Submodule.zero_mem _

lemma idealInclusion_bounded (i j : Label A x) (n) (v) :
    b.idealInclusion i j (b.filterInclusion n i j v) ∈ (b.grading i j).F n := by
  rw [mem_filtration_iff, idealProjection_idealInclusion, belongs]
  exact ⟨_, rfl⟩

lemma fits (i j : Label A x) : (b.grading i j).Fits twoStepWeight := by
  refine ⟨fun w h => ?_, by intro _ e; cases e⟩
  rw [eq_bot_iff]
  intro z hz
  change z = 0
  have x₀ : w ≠ 0 := by rintro rfl; exact h twoStepWeight.zero_mem
  have x₁ : w ≠ idealWeight := by rintro rfl; exact h ⟨rfl,le_rfl⟩
  rw [b.eq_base_add_ideal z, b.base_skip x₀ hz, b.idealProjection_skip x₁ hz, map_zero, map_zero, zero_add]

lemma dial_multiplication (u : b.directSum j k) (v : b.directSum i j) :
    b.weightOperator i k ((b.multiplication i j k).e u v) =
      (b.multiplication i j k).e (b.weightOperator j k u) (b.weightOperator i j v) := by
  apply b.both
  · rw [base_weightOperator, base_multiplication, base_multiplication, base_weightOperator,
        base_weightOperator]
  rw [idealProjection_weightOperator, idealProjection_multiplication,
      idealProjection_multiplication, base_weightOperator, base_weightOperator,
      idealProjection_weightOperator, idealProjection_weightOperator,
    map_smul, map_smul, LinearMap.smul_apply, smul_add]

lemma multiplication_bounded {m n} {u v}
    (hu : u ∈ (b.grading j k).F m) (hv : v ∈ (b.grading i j).F n) :
    (b.multiplication i j k).e u v ∈ (b.grading i k).F (m+n) := by
  rw [mem_filtration_iff, idealProjection_multiplication]
  exact Submodule.add_mem _
    (b.monotone_filtration _ _ (Nat.le_add_left n m) (b.left_level _ (b.mem_filtration_iff.mp hv)))
    (b.monotone_filtration _ _ (Nat.le_add_right m n) (b.right_level (b.mem_filtration_iff.mp hu) _))

def filteredCategory (x : J) : FilteredCat twoStepWeight where
  underlying := b.extensionCategory x
  filtration := b.grading
  weightOperator_comp _ _ _ := b.dial_multiplication
  weightOperator_unit i := b.weightOperator_baseInclusion (cell_one A i)
  comp_mem _ _ _ _ _ _ _ := b.multiplication_bounded
  unit_mem i := b.baseInclusion_bounded i i 0 (cell_one A i)
  fits := b.fits

lemma blank_directSum (h : IsEmpty (Slot x)) (z : b.directSum i j) :
    b.baseInclusion i j (b.projectBase i j z) = z := by
  have e := b.eq_base_add_ideal z
  rw [b.all.laws.ideal_zero_empty h _ _ (b.idealProjection i j z), map_zero, add_zero] at e
  exact e.symm

lemma baseFunctor_projection (x : J) : b.baseFunctor x ≫ b.projection x = 𝟙 _ :=
  HomTransport.ext fun i j =>
    ⟨i, j, 𝟙 _, ⟨rfl, rfl, DFunLike.ext _ _ (fun _ => rfl)⟩, HomTransport.one _ i j⟩

lemma projection_baseFunctor (h : IsEmpty (Slot x)) : b.projection x ≫ b.baseFunctor x = 𝟙 _ :=
  HomTransport.ext fun i j =>
    ⟨i, j, 𝟙 _, ⟨rfl, rfl, DFunLike.ext _ _ (b.blank_directSum h)⟩, HomTransport.one _ i j⟩

lemma blank_weightOperator (h : IsEmpty (Slot x)) (z : b.directSum i j) :
    (b.grading i j).weightOperator z = z := by
  rw [← b.blank_directSum h z]
  exact b.weightOperator_baseInclusion _

lemma blank_bounded (h : IsEmpty (Slot x)) (n) (z : b.directSum i j) :
    z ∈ (b.grading i j).F n := by
  rw [← b.blank_directSum h z]
  exact b.baseInclusion_bounded ..

variable {C : FilteredCat twoStepWeight}

/-- Construction of maps by the universal property. -/
structure CellRealization (b : ExtensionFiltration A) (x : J) (C : FilteredCat twoStepWeight) where
  baseInclusion : A.obj x ⟶ C.underlying
  idealMap (i j : Label A x) : b.ideal i j ⟶ totalHom C (baseInclusion.obj i) (baseInclusion.obj j)
  weightZero (i j v) : baseInclusion.map i j v ∈ (C.filtration _ _).weightSpace 0
  orderZero (i j v) : baseInclusion.map i j v ∈ (C.filtration _ _).F 0
  weightOne (i j v) : idealMap i j v ∈ (C.filtration _ _).weightSpace idealWeight
  bounded (i j n v) : idealMap i j (b.filterInclusion n i j v) ∈ (C.filtration _ _).F n
  left (i j k u v) :
    idealMap i k ((b.all.left true x i j k).e u v) =
      (C.underlying.comp _ _ _).e (baseInclusion.map j k u) (idealMap i j v)
  right (i j k u v) :
    idealMap i k ((b.all.right true x i j k).e u v) =
      (C.underlying.comp _ _ _).e (idealMap j k u) (baseInclusion.map i j v)

namespace CellRealization
variable {b} (m : CellRealization b x C)

abbrev baseHomMap (i j : Label A x) :
    cell A i j ⟶ totalHom C (m.baseInclusion.obj i) (m.baseInclusion.obj j) :=
  m.baseInclusion.map i j

lemma baseHomMap_comp (i j k : Label A x) (u v) :
    m.baseHomMap i k ((cell_pair A i j k).e u v) =
      (C.underlying.comp _ _ _).e (m.baseHomMap j k u) (m.baseHomMap i j v) :=
  m.baseInclusion.map_comp u v

def directSumMap (i j : Label A x) :
    b.directSum i j ⟶ totalHom C (m.baseInclusion.obj i) (m.baseInclusion.obj j) :=
  (b.projectBase i j ≫ m.baseHomMap i j) + (b.idealProjection i j ≫ m.idealMap i j)

lemma directSumMap_eq (i j : Label A x) (z) :
    m.directSumMap i j z = m.baseHomMap i j (b.projectBase i j z) + m.idealMap i j
      (b.idealProjection i j z) :=
  rfl

lemma directSumMap_baseInclusion (i j : Label A x) (v) :
    m.directSumMap i j (b.baseInclusion i j v) = m.baseHomMap i j v := by
  rw [directSumMap_eq, projectBase_baseInclusion, idealProjection_baseInclusion, map_zero, add_zero]

lemma directSumMap_idealInclusion (i j : Label A x) (v) :
    m.directSumMap i j (b.idealInclusion i j v) = m.idealMap i j v := by
  rw [directSumMap_eq, projectBase_idealInclusion, idealProjection_idealInclusion, map_zero,
      zero_add]

lemma idealMap_idealMap (i j k : Label A x) (u v) :
    (C.underlying.comp _ _ _).e (m.idealMap j k u) (m.idealMap i j v) = 0 := by
  have h := C.comp_eigenspace (m.weightOne j k u) (m.weightOne i j v)
  rw [(C.fits ..).mask _ (fun h => (by decide : ¬ 2 ≤ 1) h.2)] at h
  exact h

lemma directSumMap_multiplication (i j k : Label A x) (u v) :
    m.directSumMap i k ((b.multiplication i j k).e u v) =
      (C.underlying.comp _ _ _).e (m.directSumMap j k u) (m.directSumMap i j v) := by
  rw [directSumMap_eq, base_multiplication, idealProjection_multiplication, map_add, m.left,
      m.right, m.baseHomMap_comp, directSumMap_eq, directSumMap_eq,
    map_add (C.underlying.comp _ _ _).e, LinearMap.add_apply, map_add, map_add, idealMap_idealMap,
    add_zero, add_assoc]

lemma directSumMap_one (i : Label A x) :
    m.directSumMap i i (b.multiplication_one i) = C.underlying.unit _ := by
  rw [multiplication_one, directSumMap_baseInclusion]
  exact m.baseInclusion.map_unit _

lemma pass (i j : Label A x) :
    PreservesFiltration (b.grading i j) (C.filtration _ _) (m.directSumMap i j) := by
  constructor
  · intro z
    have h (u) :
        (C.filtration _ _).weightOperator (m.baseHomMap i j u) =
          eigenvalue 0 • m.baseHomMap i j u :=
      mem_eigenspace.mp (m.weightZero ..)
    change m.directSumMap i j (b.weightOperator i j z) = _
    rw [directSumMap_eq, directSumMap_eq, base_weightOperator, idealProjection_weightOperator,
        map_smul, map_add, h,
      mem_eigenspace.mp (m.weightOne ..), eigenvalue_zero, one_smul]
  · intro n z hz
    obtain ⟨v, e⟩ := b.belongs.mp (b.mem_filtration_iff.mp hz)
    rw [directSumMap_eq, ← e]
    exact Submodule.add_mem _
      ((C.filtration _ _).F_mono (Nat.zero_le _) (m.orderZero ..))
      (m.bounded ..)

def extend : b.filteredCategory x ⟶ C where
  underlying := {
    obj := m.baseInclusion.obj
    map := m.directSumMap
    map_unit := m.directSumMap_one
    map_comp := m.directSumMap_multiplication _ _ _ }
  filteredMap := m.pass

lemma baseFunctor_extend :
    b.baseFunctor x ≫ m.extend.underlying = m.baseInclusion :=
  HomTransport.ext fun i j =>
    ⟨_, _, _, ⟨rfl, rfl, DFunLike.ext _ _ (m.directSumMap_baseInclusion i j)⟩,
        HomTransport.refl _ _ _⟩

lemma idealInclusion_extend (i j : Label A x) :
    b.idealInclusion i j ≫ m.extend.underlying.map i j = m.idealMap i j :=
  DFunLike.ext _ _ (m.directSumMap_idealInclusion i j)

end CellRealization

def emptyIso (e : IsEmpty (Slot x)) : b.extensionCategory x ≅ A.obj x where
  hom := b.projection x
  inv := b.baseFunctor x
  hom_inv_id := b.projection_baseFunctor e
  inv_hom_id := b.baseFunctor_projection x

def empty (e : IsEmpty (Slot x)) : b.filteredCategory x ≅ 𝟙_ (FilteredCat twoStepWeight) where
  hom := {
    underlying := (b.emptyIso e ≪≫ A.unit e).hom
    filteredMap := fun i j => ⟨fun z => congrArg ((b.emptyIso e ≪≫ A.unit e).hom.map i j)
      (b.blank_weightOperator e z), fun _ _ _ => trivial⟩ }
  inv := {
    underlying := (b.emptyIso e ≪≫ A.unit e).inv
    filteredMap := fun _ _ => ⟨fun _ => (b.blank_weightOperator e _).symm, fun n _ _ => b.blank_bounded e n _⟩ }
  hom_inv_id := FilteredCat.hom_ext (b.emptyIso e ≪≫ A.unit e).hom_inv_id
  inv_hom_id := FilteredCat.hom_ext (b.emptyIso e ≪≫ A.unit e).inv_hom_id

lemma baseFunctor_empty (e : IsEmpty (Slot x)) :
    b.baseFunctor x ≫ (b.empty e).hom.underlying = (A.unit e).hom := by
  change b.baseFunctor x ≫ b.projection x ≫ _ = _
  rw [← assoc, baseFunctor_projection, id_comp]

variable {y : J} {f : x ⟶ y} (hf : Active f)

def idealAction {i' j'} (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    b.ideal i j ⟶ b.ideal i' j' :=
  b.all.map true hf I J'

lemma to_label (i : Label A x) :
    Mapped A hf i ((A.map hf).obj i) := rfl

lemma idealAction_filterInclusion (n) {i' j'} (I : Mapped A hf i i') (J' : Mapped A hf j j') (v) :
    b.idealAction hf I J' (b.filterInclusion n i j v) =
      b.filterInclusion n i' j' ((b.part n).map true hf I J' v) :=
  Chains.app_eq v ((b.send n).map true hf I J')

def action : CellRealization b x (b.filteredCategory y) where
  baseInclusion := A.map hf ≫ b.baseFunctor y
  idealMap _ _ := b.idealAction hf rfl rfl ≫ b.idealInclusion _ _
  weightZero _ _ _ := b.baseInclusion_weight ..
  orderZero _ _ _ := b.baseInclusion_bounded ..
  weightOne _ _ _ := b.idealInclusion_weight ..
  bounded i j n v := by
    rw [app_comp, idealAction_filterInclusion]
    exact b.idealInclusion_bounded ..
  left i j k u v := by
    rw [app_comp, app_comp, idealAction, b.all.laws.map_left _ _ _ (to_label hf j)]
    exact (b.multiplication_left _ _ _ (cell_map A hf (to_label hf j) (to_label hf k) u)
      (b.all.map true hf (to_label hf i) (to_label hf j) v)).symm
  right i j k u v := by
    rw [app_comp, app_comp, idealAction, b.all.laws.map_right _ _ _ (to_label hf j)]
    exact (b.multiplication_right _ _ _
      (b.all.map true hf (to_label hf j) (to_label hf k) u)
      (cell_map A hf (to_label hf i) (to_label hf j) v)).symm

end ExtensionFiltration

end

end OAI.CategoryTheory.BigradedDG.SquareZero
