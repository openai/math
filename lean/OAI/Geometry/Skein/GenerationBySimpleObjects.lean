import OAI.CategoryTheory.DG.PureGenerators
import OAI.Geometry.Skein.CompositionEnhancement

/-!
Pure generators and positive simple objects give a rigidity criterion for enriched composition.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open OAI.CategoryTheory.DG.MarkedDG
variable {X Y Z : MarkedDG}
variable {P : MapClass}

structure Geometry.Skein.DiskEnhancement.EnrichedComposition (N : Type*) where
  cell (x y : N) : MarkedDG
  mul (x y z : N) : cell x y ⊗ cell y z ⟶ cell x z
  unit (x : N) : (cell x x).Obj
  left {x y : N} (i : (cell x y).Obj) :
    IsoObj ((mul x x y).obj (unit x, i)) i
  right {x y : N} (i : (cell x y).Obj) :
    IsoObj ((mul x y y).obj (i, unit y)) i

namespace Geometry.Skein.DiskEnhancement.EnrichedComposition

variable {N M : Type*} (S : EnrichedComposition N)

def GeneratedBySimple : Prop :=
  ∀ E : ∀ x y, (S.cell x y).Obj → Prop,
    (∀ x y i, PositiveSimple (S.cell x y) i → E x y i) →
    (∀ x y i j, IsoObj i j → E x y i → E x y j) →
    (∀ x y z i j, E x y i → E y z j → E x z ((S.mul x y z).obj (i, j))) →
    ∀ x y i, E x y i

structure AdmissibilitySystem (P : MapClass) where
  atCell (x y) : Admissibility P (S.cell x y)
  point (x) : (atCell x x).Admissible ((S.cell x x).point (S.unit x))
  mul (x y z) {X Y : MarkedDG} {f : X ⟶ S.cell x y} {g : Y ⟶ S.cell y z} :
    (atCell x y).Admissible f → (atCell y z).Admissible g →
    (atCell x z).Admissible ((f ⊗ₘ g) ≫ S.mul x y z)

structure Strong (P : MapClass) : Prop where
  pureGenerators (x y) : HasPureGenerators (S.cell x y)
  positiveSimple (x) : PositiveSimple _ (S.unit x)
  generatedBySimple : S.GeneratedBySimple
  admissibilitySystem : Nonempty (S.AdmissibilitySystem P)

structure ComparisonMap (T : EnrichedComposition M) (r : N → M) where
  cell (x y) : S.cell x y ⟶ T.cell (r x) (r y)
  dk (x y) : DKEquivalence (cell x y)
  point (x) : IsoObj ((cell x x).obj (S.unit x)) (T.unit (r x))
  mul (x y z) :
    EquivalentArrows (S.mul x y z ≫ cell x z)
      ((cell x y ⊗ₘ cell y z) ≫ T.mul (r x) (r y) (r z))

variable {S} {T : EnrichedComposition M} {r : N → M}

namespace ComparisonMap
variable (c : S.ComparisonMap T r)

lemma mul_obj (x y z : N) (i : (S.cell x y).Obj) (j : (S.cell y z).Obj) :
    IsoObj ((c.cell x z).obj ((S.mul x y z).obj (i, j)))
      ((T.mul (r x) (r y) (r z)).obj ((c.cell x y).obj i, (c.cell y z).obj j)) :=
  let ⟨_, p⟩ := c.mul x y z
  ⟨_, p.representsIso (i, j)⟩

include c in
lemma generatedBySimple_iff (h : Function.Surjective r) :
    S.GeneratedBySimple ↔ T.GeneratedBySimple := by
  constructor
  · intro s E b a m u w i
    obtain ⟨x, rfl⟩ := h u
    obtain ⟨z, rfl⟩ := h w
    obtain ⟨j, q⟩ := (c.dk x z).essentiallySurjective i
    refine a _ _ _ _ q (s (fun x y k => E _ _ ((c.cell x y).obj k)) ?_ ?_ ?_ x z j)
    · exact fun x y i p => b _ _ _ (((c.dk x y).qff.positiveSimple i).mpr p)
    · exact fun _ _ _ _ r => a _ _ _ _ (r.map _)
    · exact fun x y z i j p t => a _ _ _ _ (c.mul_obj x y z i j).symm
        (m _ _ _ _ _ p t)
  intro t E b a m
  let Good (x y : N) (i : (T.cell (r x) (r y)).Obj) :=
    ∀ j, IsoObj ((c.cell x y).obj j) i → E x y j
  let All (u v : M) (i : (T.cell u v).Obj) :=
    ∀ x y (p : u = r x) (q : v = r y), Good x y (q ▸ p ▸ i)

  suffices ∀ u v i, All u v i from
    fun x y j => this _ _ ((c.cell x y).obj j) x y rfl rfl j (.refl _)
  apply t
  · rintro _ _ i e x y rfl rfl j q
    exact b _ _ _ (((c.dk x y).qff.positiveSimple j).mp (q.symm.positiveSimple e))
  · rintro _ _ i j q s x y rfl rfl k w
    exact s x y rfl rfl k (w.trans q.symm)
  · rintro _ v _ i j s t x z rfl rfl k w
    obtain ⟨y, rfl⟩ := h v
    obtain ⟨l, p⟩ := (c.dk x y).essentiallySurjective i
    obtain ⟨d, q⟩ := (c.dk y z).essentiallySurjective j
    refine a _ _ _ _ ?_ (m _ _ _ _ _
      (s x y rfl rfl l p) (t y z rfl rfl d q))
    exact ((c.dk x z).qff.isoObj _ _).mp
      ((c.mul_obj x y z l d).trans (((p.pair q).map _).trans w.symm))

end ComparisonMap

def ComparisonMap.pull (c : S.ComparisonMap T r) (b : T.AdmissibilitySystem P) :
    S.AdmissibilitySystem P where
  atCell x y := (b.atCell _ _).pull (c.dk x y)
  point x := by
    obtain ⟨p, h⟩ := (c.point x).symm
    exact (b.atCell _ _).equivalentArrows ⟨fun _ => p, comparison_ground h⟩ (b.point _)
  mul x y z _ _ f g u v := by
    refine (b.atCell _ _).equivalentArrows ?_ (b.mul _ _ _ u v)
    rw [Category.assoc]
    refine .trans ?_ ((c.mul x y z).symm.pre _)
    rw [← Category.assoc (f ⊗ₘ g), tensorHom_comp_tensorHom]
    exact .refl _

private lemma backward {T : EnrichedComposition N} (c : S.ComparisonMap T id) :
    Nonempty (T.ComparisonMap S id) := by
  change S.ComparisonMap T (fun x => x) at c
  choose p a b using fun x y => (c.dk x y).invert
  refine ⟨⟨p, fun x y => (c.dk x y).of_comp_right ((a x y).symm.dk (dk_of_iso _)), ?_, ?_⟩⟩
  · intro x
    obtain ⟨_, v⟩ := a x x
    exact ((c.point x).symm.map (p x x)).trans ⟨_, v.representsIso _⟩
  intro x y z
  apply (c.dk x z).qff.equivalentArrows_cancel
  rw [Category.assoc, Category.assoc]
  refine ((b x z).pre _).trans (.trans ?_ ((c.mul x y z).symm.pre _))
  rw [comp_id, ← Category.assoc, tensorHom_comp_tensorHom]
  refine EquivalentArrows.symm ((((b x y).tensor (b y z)).post _).trans ?_)
  rw [id_tensorHom_id, id_comp]; exact .refl _

def along (S : EnrichedComposition N) (i : M → N) : EnrichedComposition M where
  cell x y := S.cell (i x) (i y)
  mul _ _ _ := S.mul _ _ _
  unit _ := S.unit _
  left := S.left
  right := S.right

def toSelf (S : EnrichedComposition N) (i : M → N) : (S.along i).ComparisonMap S i where
  cell x y := 𝟙 _
  dk _ _ := dk_of_iso _
  point _ := .refl _
  mul x y z := by rw [id_tensorHom_id,id_comp,comp_id]; exact .refl _

lemma ComparisonMap.push (c : S.ComparisonMap T r) (h : Function.Surjective r)
    (b : S.AdmissibilitySystem P) : Nonempty (T.AdmissibilitySystem P) := by
  choose i ri using h
  have d : (S.along i).ComparisonMap T id := by
    rw [← show r ∘ i = id from funext ri]
    exact ⟨fun _ _ => c.cell _ _, fun _ _ => c.dk _ _, fun _ => c.point _, fun _ _ _ => c.mul _ _ _⟩
  exact ⟨(backward d).some.pull ((S.toSelf i).pull b)⟩

theorem ComparisonMap.strong (c : S.ComparisonMap T r) (h : Function.Surjective r) :
    S.Strong P ↔ T.Strong P := by
  constructor
  · intro s
    refine ⟨?_, ?_, (c.generatedBySimple_iff h).mp s.generatedBySimple,
        c.push h s.admissibilitySystem.some⟩
    · intro x y
      obtain ⟨a, rfl⟩ := h x
      obtain ⟨b, rfl⟩ := h y
      exact (c.dk _ _).hasPureGenerators.mpr (s.pureGenerators a b)
    intro x
    obtain ⟨a, rfl⟩ := h x
    exact (c.point a).positiveSimple (((c.dk _ _).qff.positiveSimple _).mpr (s.positiveSimple a))

  · exact fun t =>
      ⟨fun x y => (c.dk x y).hasPureGenerators.mp (t.pureGenerators _ _),
        fun x => ((c.dk x x).qff.positiveSimple _).mp ((c.point x).symm.positiveSimple (t.positiveSimple _)),
        (c.generatedBySimple_iff h).mpr t.generatedBySimple,
        ⟨c.pull t.admissibilitySystem.some⟩⟩

lemma Strong.special (s : S.Strong P) (x y z) :
    P.Special (S.mul x y z) := by
  obtain ⟨b⟩ := s.admissibilitySystem
  have g := b.mul x y z ((b.atCell x y).dk (dk_of_iso (𝟙 _)))
    ((b.atCell y z).dk (dk_of_iso (𝟙 _)))
  rw [id_tensorHom_id, id_comp] at g
  exact (b.atCell x z).special g

abbrev edge (S : EnrichedComposition N) (e : N × N) : MarkedDG := S.cell e.1 e.2

inductive BinaryGenerator (S : EnrichedComposition N) :
    {i j k : N × N} → (S.edge i ⊗ S.edge j ⟶ S.edge k) → Prop
  | mul (x y z : N) : BinaryGenerator S (i:=(x,y)) (j:=(y,z)) (k:=(x,z)) (S.mul x y z)

def Strong.generationCriterion (s : S.Strong P) : GenerationCriterion S.edge where
  BinaryGenerator := S.BinaryGenerator
  pureGenerators i := s.pureGenerators i.1 i.2
  coherentScalar e := by cases e; exact P.coherentScalar (s.special ..)
  total E b a m i := s.generatedBySimple (fun x y => E (x, y))
    (fun x y => b (x, y)) (fun x y => a (x, y)) (fun x y z => m (x, y) (y, z) (x, z) _ (.mul ..)) i.1 i.2

end Geometry.Skein.DiskEnhancement.EnrichedComposition

lemma Geometry.Skein.DiskEnhancement.DGModel.equivalentObject {X : CohomologyCat}
    (A : Geometry.Skein.DiskEnhancement.DGModel X) (x y : X.Obj) :
    IsoObj (X := A.cat) x y ↔ CohomologyCat.IsoObj (X := X) x y := by
  have e := (CohomologyCat.qff_of_iso A.link.hom).isoObj_iff x y
  rw [A.label] at e
  exact e.symm

namespace Geometry.Skein.DiskEnhancement.CompositionSystem.Lift

variable {N M : Type*} {L : CompositionSystem N} {R : CompositionSystem M}

def composition (A : L.Lift) (U : L.UnitConstraints) : EnrichedComposition N where
  cell := A.cat
  mul := A.mul
  unit := U.unit
  left {x y} i := by
    rw [A.mul_obj]
    exact ((A.cell x y).equivalentObject ..).mpr (U.unit_stack i)
  right {x y} i := by
    rw [A.mul_obj]
    exact ((A.cell x y).equivalentObject ..).mpr (U.stack_unit i)

variable {A : L.Lift} {B : R.Lift} {U : L.UnitConstraints} {V : R.UnitConstraints}
variable {f : N → M} {F : L.Map R f}

def Map.cross (e : A.Map B F) (p : F.Preserves U V)
    (r : F.FullyFaithful) :
    (A.composition U).ComparisonMap (B.composition V) f where
  cell := e.cell
  dk x y := (e.over x y).dk (r x y)
  point x := by
    have t : (e.cell x x).obj ((A.composition U).unit x) = (B.composition V).unit (f x) :=
      (congrFun (e.over x x).obj _).trans (p.unit x)
    rw [t]
    exact .refl _
  mul x y z := .of_eq (e.mul x y z)

lemma rigid_strong (s : (A.composition U).Strong P) : A.Rigid := by
  refine rigid_of (fun v x y =>
    s.generationCriterion.rigid (f := fun i => v.cell i.1 i.2) ?_ ?_ (x, y))
  · rintro ⟨a, b⟩
    exact (v.over a b).mat.trans ((A.identity.over a b).mat.symm.trans (id_cohomology _))
  · rintro _ _ _ _ ⟨_, _, _⟩
    exact v.mul ..

end Geometry.Skein.DiskEnhancement.CompositionSystem.Lift

end

end OAI
