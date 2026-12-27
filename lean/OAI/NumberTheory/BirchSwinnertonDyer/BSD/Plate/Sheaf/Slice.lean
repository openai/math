module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheafBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.ClosedSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Trunc

/-!
# Isolating a degree of a sheaf
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate

namespace Sheaf

open Filter Function Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Sheaf X} {B : Sheaf Y} {f : CMap Y X}
variable {x : X} {i j k : ℤ}

/-- Single-degree piece, with differential set to zero.
Stalk elements are definitionally elements of `DG.slice`. -/
@[instance_reducible]
def slice (A : Sheaf X) (i : ℤ) : Sheaf X where
  stalk x := DG.single ((A.stalk x).slice i) i
  Good x s := A.Good x (fun z => (s z).1)
  good_congr h e := h.congr (e.mono fun _ hz => congrArg Subtype.val hz)
  good_eventually h := h.eventually
  good_zero x := A.good_zero x
  good_add h k := h.add k
  good_neg h := h.neg
  good_part {x} {s} h j := by
    by_cases hj : j = i
    · simp only [hj, DG.single_part, _root_.ite_true]
      exact h
    · simp only [DG.single_part, _root_.ite_eq_right hj]
      exact A.good_zero _
  good_d {_} {_} _ := A.good_zero _
  separated h e := (h.eq_zero (congrArg Subtype.val e)).mono fun _ hz => Subtype.ext hz
  realize {x} a := by
    obtain ⟨s, hs, hd, e⟩ := A.realize_deg (x := x) (DG.mem_slice.mp a.property)
    exact ⟨fun z => ⟨_, hd z⟩, hs, Subtype.ext e⟩
  bdd := ⟨_, fun _ => (DG.single_single _ i).ge⟩

lemma slice_single (A : Sheaf X) (i) : (A.slice i).Single i :=
  fun _ => DG.single_single _ i

lemma slice_good_iff {s} :
    (A.slice i).Good x s ↔ A.Good x (fun z => (s z).1) := .rfl

lemma slice_cycle (a : (A.slice i).stalk x) : ((A.slice i).stalk x).Cycle a := rfl

variable {R S : Type} [CommRing R] [CommRing S]

section

variable [∀ x, Module R (A.stalk x)] [A.Linear R]

instance : Module R ((A.slice i).stalk x) :=
  (inferInstance : Module R ((A.stalk x).slice i))

instance : (A.slice i).Linear R where
  stalk x :=
    (inferInstance : (DG.single ((A.stalk x).slice i) i).Linear R)
  smul h r := slice_good_iff.mpr ((slice_good_iff.mp h).smul r)

lemma slice_smul_val (r : R) (a : (A.slice i).stalk x) :
    (r • a).1 = r • a.1 := rfl

end

namespace Map

def sliceMap (u : A.Map f B k) (i j) (e : i + k = j) :
    (A.slice i).Map f (B.slice j) k where
  at_ y :=
    DG.homOfSingle (DG.single ((B.stalk y).slice j) j) i k
      ((u y).sliceMap i j e)
      (fun _ => (DG.single_deg _).cast e.symm) (fun _ => rfl)
  good' h := slice_good_iff.mpr (u.good (slice_good_iff.mp h))

def slice (u : A.Map f B) (i) : (A.slice i).Map f (B.slice i) :=
  u.sliceMap i i (add_zero _)

lemma sliceMap_val (u : A.Map f B k) (e : i + k = j) (y a) :
    (u.sliceMap i j e y a).1 = u y a.1 := rfl

lemma slice_val (u : A.Map f B) (i y a) :
    (u.slice i y a).1 = u y a.1 := rfl

lemma Injective.sliceMap {u : A.Map f B k} (h : u.Injective) (i j e) :
    (u.sliceMap i j e).Injective :=
  fun y => (u y).injective_sliceMap (h y) i j e

lemma Surjective.sliceMap {u : A.Map f B k} (h : u.Surjective) (i j e) :
    (u.sliceMap i j e).Surjective :=
  fun y => (u y).surjective_sliceMap (h y) i j e

lemma bijective_iff_slice {u : A.Map f B} :
    u.Bijective ↔ ∀ i, (u.slice i).Bijective :=
  (forall_congr' fun y => (u y).bijective_iff_slice).trans forall_comm

variable [∀ x, Module R (A.stalk x)] [A.Linear R]
         [∀ y, Module S (B.stalk y)] [B.Linear S]
         {σ : R →+* S}

lemma Semilinear.sliceMap {u : A.Map f B k} (h : u.Semilinear σ) (i j e) :
    (u.sliceMap i j e).Semilinear σ :=
  fun y r a => Subtype.ext (h y r a.1)

lemma Semilinear.slice {u : A.Map f B} (h : u.Semilinear σ) (i) :
    (u.slice i).Semilinear σ :=
  h.sliceMap i i (add_zero _)

end Map
end Sheaf
end BSD.Plate

/-!
## Slice retract of associated graded
-/

namespace BSD.Plate

namespace Sheaf

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (A : Sheaf X) {B : Sheaf Y} {f : CMap Y X}

def sliceIn (i) : (A.slice i).Hom A.asGraded where
  at_ x := DG.ofSingle _ i ((A.stalk x).slice i).subtype
    (fun t => t.property) (fun _ => rfl)
  good' h := h

def sliceProj (i) : A.asGraded.Hom (A.slice i) where
  at_ x := DG.toSingle (A.asGraded.stalk x) i ((A.stalk x).sliceProj i)
    (fun t => Subtype.ext ((A.stalk x).deg_part i t).eq)
    (fun _ => map_zero _)
  good' h := h.part _

lemma sliceIn_apply (i x t) : A.sliceIn i x t = t.1 := rfl

lemma sliceProj_val (i x t) : (A.sliceProj i x t).1 = (A.stalk x).part i t := rfl

lemma sliceProj_sliceIn (i) :
    (A.sliceProj i).comp (A.sliceIn i) = (A.slice i).id :=
  Map.ext (fun _ => DG.Hom.ext fun t => Subtype.ext t.property)

section

variable (R : Type) [CommRing R] [∀ x, Module R (A.stalk x)] [A.Linear R]

lemma sliceIn_linear (i) : (A.sliceIn i).Linear R := fun _ _ _ => rfl

lemma sliceProj_linear (i) : (A.sliceProj i).Linear R :=
  fun x r t => Subtype.ext ((A.stalk x).part_smul i r t)

end

namespace Map
variable {A}

lemma sliceIn_natural (u : A.Map f B) (i) :
    u.asGraded.comp (A.sliceIn i) = (B.sliceIn i).comp (u.slice i) := rfl

lemma sliceProj_natural (u : A.Map f B) (i) :
    (B.sliceProj i).comp u.asGraded = (u.slice i).comp (A.sliceProj i) := by
  ext y t
  exact Subtype.ext ((u y).part_apply₀ i t)

end Map

namespace ClosedSES

variable {A} {C : Sheaf X} {j k : ℤ}
variable {i : A.Hom C j} {p : C.Map f B k} (s : ClosedSES i p)
include s

lemma asGraded : ClosedSES i.asGraded p.asGraded :=
  ⟨s.closed, s.inj, s.miss, s.exact, s.surj⟩

lemma sliceMap (a c b e d) :
    ClosedSES (i.sliceMap a c e) (p.sliceMap c b d) where
  closed := s.closed
  inj := s.injective.sliceMap a c e
  miss x hx := (i x).surjective_sliceMap (s.miss x hx) a c e
  surj := s.surjective.sliceMap c b d
  exact y t := by
    constructor
    · intro ht
      have pre := (s.exact y t.1).mp (congrArg Subtype.val ht)
      obtain ⟨u, du, hu⟩ := (i (f y)).lift_deg (DG.mem_slice.mp t.property) pre
      exact ⟨⟨u, du.cast (by omega)⟩, Subtype.ext hu⟩
    · rintro ⟨u,rfl⟩
      exact Subtype.ext (s.zero y u.1)

end ClosedSES
end Sheaf
end BSD.Plate

/-!
## Short exact sequence tail, tail, slice
-/

namespace BSD.Plate

namespace Sheaf

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (A : Sheaf X) {B : Sheaf Y} {f : CMap Y X}

abbrev tailStep (i : ℤ) : (A.tail (i+1)).sheaf.Hom (A.tail i).sheaf :=
  Sub.inclusion (A.tail_anti (by omega))

def tailSlice (i) : (A.tail i).sheaf.Hom (A.slice i) where
  at_ x := DG.toSingle _ i
    (((A.stalk x).sliceProj i).comp ((A.tail i).ι x).toAddMonoidHom)
    (fun t => Subtype.ext ((A.stalk x).deg_part i t.1).eq)
    (fun t => Subtype.ext (by
      change (A.stalk x).part i ((A.stalk x).d t.1) = 0
      rw [DG.part_d, t.2 (i-1) (by omega), map_zero]))
  good' h := h.part _

lemma tailSlice_val (i x t) :
    (A.tailSlice i x t).1 = (A.stalk x).part i t.1 := rfl

lemma tail_slice_closedSES (i) : ClosedSES (A.tailStep i) (A.tailSlice i) where
  closed := Topology.IsClosedEmbedding.id
  inj := Sub.injective_inclusion _
  miss x h := (h ⟨x,rfl⟩).elim
  exact x t := by
    constructor
    · intro h
      have ht : (A.stalk x).part i t.1 = 0 := congrArg Subtype.val h
      refine ⟨⟨t.1,fun j hj => ?_⟩,rfl⟩
      by_cases hji : j = i
      · exact hji.symm ▸ ht
      · exact t.2 j (by omega)
    · rintro ⟨u,rfl⟩
      exact Subtype.ext (u.2 i (by omega))
  surj _ t := ⟨⟨t.1,(DG.mem_slice.mp t.2).mem_tail le_rfl⟩,Subtype.ext t.2⟩

section

variable (R : Type) [CommRing R] [∀ x, Module R (A.stalk x)] [A.Linear R]

lemma tailStep_linear (i) : (A.tailStep i).Linear R := Sub.inclusion_linear R _

lemma tailSlice_linear (i) : (A.tailSlice i).Linear R :=
  fun x r t => Subtype.ext ((A.stalk x).part_smul i r t.1)

end

namespace Map
variable {A}

lemma tailStep_natural (u : A.Map f B) (i) :
    (u.tail i).comp (A.tailStep i) = (B.tailStep i).comp (u.tail (i+1)) := rfl

lemma tailSlice_natural (u : A.Map f B) (i) :
    (B.tailSlice i).comp (u.tail i) = (u.slice i).comp (A.tailSlice i) := by
  ext y t
  exact Subtype.ext ((u y).part_apply₀ i t.1)

end Map

namespace ClosedSES

variable {A} {C : Sheaf X} {j k : ℤ}
variable {i : A.Hom C j} {p : C.Map f B k} (s : ClosedSES i p)
include s

lemma tailMap (a c b) (e : a + j = c) (d : c + k = b) :
    ClosedSES (i.tailMap a c e.ge) (p.tailMap c b d.ge) where
  closed := s.closed
  inj := s.injective.tailMap _ _ _
  miss x hx t := by
    obtain ⟨u,hu⟩ := s.miss x hx t.1
    have mu := ((i x).mem_tail_iff e (s.inj x)).mp (hu.symm ▸ t.prop)
    exact ⟨⟨u,mu⟩, Subtype.ext hu⟩
  surj := s.surjective.tailMap d
  exact y t := by
    constructor
    · intro ht
      obtain ⟨u,hu⟩ := (s.exact y t.1).mp (congrArg Subtype.val ht)
      have mu := ((i (f y)).mem_tail_iff e (s.inj _)).mp (hu.symm ▸ t.prop)
      exact ⟨⟨u,mu⟩, Subtype.ext hu⟩
    · rintro ⟨u,rfl⟩
      exact Subtype.ext (s.zero y u.1)

end ClosedSES
end Sheaf
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
