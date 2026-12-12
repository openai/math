import OAI.Geometry.ExoticSphere.Disk.PlanarComposition

/-!
Disk layouts allow closed slots to touch. This convention includes elementary substitution of one
disk into another.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching

structure SlotDiagram {J : Type} (p : J → Ends) (q : Ends)
    (c : J → Inset) (w : BarrelFrame) : Prop extends Disk.Barrel.Tangle q w where
  maps (j) : MapsTo (c j).f barrel barrel
  inside (j) : MapsTo (c j).f bore bore
  disjoint : Pairwise fun i j => Disjoint (c i).area (c j).slot
  hems (j) : (c j).boundaryGerm (p j) w

variable {J : Type} {p : J → Ends} {q : Ends}
variable {c : J → Inset} {w : BarrelFrame} {x : Solid}

lemma slotDiagram (k : Disk.Barrel.Configuration p q c w) : SlotDiagram p q c w where
  toTangle := k.toTangle
  maps j _ m := bore_subset (k.planar j ⟨_, m, rfl⟩)
  inside j _ m := k.planar j ⟨_, bore_subset m, rfl⟩
  disjoint {_ j} n := (k.apart n).mono_right (c j).subset_area
  hems := k.hems

namespace SlotDiagram

variable (h : SlotDiagram p q c w)

include h

lemma area (j) : (c j).area ⊆ barrel :=
  (h.maps j).image_subset

lemma slot (j) : (c j).slot ⊆ bore :=
  (h.inside j).image_subset

lemma jig (j) : Disk.Barrel.Tangle (p j) ((c j).read w) :=
  (c j).tangle (h.hems j) (fun _ m => h.regular _ (h.area j m))

abbrev exteriorSupport (h : SlotDiagram p q c w) : Set Solid := h.toTangle.support ∩ exterior c

lemma compact_exteriorSupport : IsCompact h.exteriorSupport :=
  h.toTangle.compact_support.inter_right (isOpen_iUnion fun j => (c j).open_slot).isClosed_compl

lemma boundary_exterior : rim ⊆ exterior c :=
  fun _ m => exterior_iff.mpr fun j hx => m.2 (h.slot j hx)

lemma seal_exteriorSupport (s i) : q.endpoint s i ∈ h.exteriorSupport :=
  ⟨h.toTangle.endpoint_support s i, h.boundary_exterior (q.endpoint_rim s i)⟩

lemma image_exterior (j) (m : x ∈ barrel) :
    (c j).f x ∈ exterior c ↔ x ∈ rim := by
  rw [exterior_iff]
  refine ⟨fun k => ⟨m, fun t => k j ⟨x, t, rfl⟩⟩, fun t i k => ?_⟩
  by_cases e : j = i
  · subst i
    exact t.2 (((c j).mem_slot m).mp k)
  exact disjoint_left.mp (h.disjoint e) ⟨_, m, rfl⟩ k

lemma image_exteriorSupport (j) (m : x ∈ barrel) :
    (c j).f x ∈ h.toTangle.support ↔ x ∈ (h.jig j).support := by
  simp only [Tangle.support, mem_inter_iff, h.maps j m, m, true_and]
  exact ((c j).regular m).supp_iff.symm

lemma slot_exteriorSupport (j) (m : x ∈ barrel) :
    (c j).f x ∈ h.exteriorSupport ↔ ∃ s i, (p j).endpoint s i = x := by
  rw [exteriorSupport, mem_inter_iff, h.image_exteriorSupport j m, h.image_exterior j m]
  constructor
  · exact fun ⟨n, r⟩ => ((h.jig j).boundaryGerm.on_rim r).mp n.2
  · rintro ⟨s, i, rfl⟩
    exact ⟨(h.jig j).endpoint_support .., (p j).endpoint_rim ..⟩

lemma boundary_in_skin (j s i) : (c j).f ((p j).endpoint s i) ∈ h.exteriorSupport :=
  (h.slot_exteriorSupport j ((p j).endpoint_rim s i).1).mpr ⟨s, i, rfl⟩

end SlotDiagram

def boundaryLabels {I : Type} (b : Disk.Matching.Coloring I) (a : b.color) (s : Bool) : List Bool :=
  if s then b.east a else b.west a

structure Coloring (p : J → Ends) (c : J → Inset) (s : Set Solid)
    {I : J → Type} (b : ∀ j, Disk.Matching.Coloring (I j)) extends LocallyConstantColor s where
  spot : ∀ j, (b j).color
  lip (j t) : boundaryLabels (b j) (spot j) t =
    List.ofFn fun i => color ((c j).f ((p j).endpoint t i))

def slotColors (p : J → Ends) (q : Ends) (c : J → Inset) (s : Set Solid)
    {I : J → Type} (b : ∀ j, Disk.Matching.Coloring (I j)) : Disk.Matching.Coloring (Sigma I) where
  color := DiskSubstitution.Coloring p c s b
  west a := List.ofFn fun i => a.color (q.endpoint false i)
  east a := List.ofFn fun i => a.color (q.endpoint true i)
  mark i a := (b i.1).mark i.2 (a.spot i.1)

variable {I : J → Type}

lemma Coloring.ext {s} {b : ∀ j, Disk.Matching.Coloring (I j)}
    {a d : DiskSubstitution.Coloring p c s b}
    (e : EqOn a.color d.color s) (f : ∀ j, a.spot j = d.spot j) :
    a = d := by
  have A := LocallyConstantColor.ext e
  have B := funext f
  cases a; cases d; cases A; cases B; rfl

namespace SlotDiagram

abbrev palette (h : SlotDiagram p q c w) (b : ∀ j, Disk.Matching.Coloring (I j)) :=
  slotColors p q c h.exteriorSupport b

lemma edge (h : SlotDiagram p q c w) (b : ∀ j, Disk.Matching.Coloring (I j))
    (a : DiskSubstitution.Coloring p c h.exteriorSupport b) (s) :
    boundaryLabels (h.palette b) a s = List.ofFn fun i => a.color (q.endpoint s i) := by
  cases s <;> rfl

lemma palette_case (k : Disk.Barrel.Configuration p q c w) (b : ∀ j, Disk.Matching.Coloring (I j)) :
    ((slotDiagram k).palette b).Similar (k.matching b) := by
  let e : DiskSubstitution.Coloring p c (slotDiagram k).exteriorSupport b ≃ k.Coloring b :=
    ⟨fun a => ⟨a.toLocallyConstantColor, a.spot, fun j => a.lip j false, fun j => a.lip j true⟩,
     fun a => ⟨a.toLocallyConstantColor, a.colors, fun j s => by
       cases s; exact a.west j; exact a.east j⟩,
     fun _ => rfl, fun _ => rfl⟩
  exact ⟨⟨e, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩

variable (h : SlotDiagram p q c w)

def target (h : SlotDiagram p q c w) (j : J) :
    Manifold.Collars.OrientedEmbedding Manifold.Collars.planeCylinder.inside
      Manifold.Collars.planeCylinder.inside where
  f := chamberPoint ∘ (c j).f ∘ chamberCoords
  preservesOrientation := Manifold.Orientation.positive_of fun y =>
    ((positive_chamberCoords.pointwise y).comp ((c j).pos _ (chamberCoords_barrel y))).comp
      (positive_chamberPoint (h.inside j (chamberCoords_mem y)))
  inj := fun {x y} e => injective_chamberCoords ((c j).inj (chamberCoords_barrel _) (chamberCoords_barrel _)
    (chamberCoords_chamberPoint.injOn (h.inside j (chamberCoords_mem x)) (h.inside j (chamberCoords_mem y)) e))

lemma draft_target (j y) : chamberCoords ((h.target j).f y) = (c j).f (chamberCoords y) :=
  chamberCoords_chamberPoint (h.inside j (chamberCoords_mem y))

lemma draft_slot (j y) :
    chamberCoords ((h.target j).f y) ∈ (c j).slot :=
  ⟨_, chamberCoords_mem y, (h.draft_target j y).symm⟩

lemma disjoint_ranges :
    Pairwise fun i j => Disjoint (range (h.target i).f) (range (h.target j).f) := by
  intro i j n
  apply disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, e⟩
  apply disjoint_left.mp (h.disjoint n) ((c i).subset_area (h.draft_slot i x))
  rw [← e]
  exact h.draft_slot j y

lemma target_read (j) (z : BarrelFrame) :
    pullFrame _ (h.target j).f (cut z) = cut ((c j).read z) := by
  have f : chamberCoords ∘ (h.target j).f = (c j).f ∘ chamberCoords := funext (h.draft_target j)
  funext x
  have a :
      LocalDiffeoAt Manifold.Collars.planeCylinder.inside.toOpenManifold
        Manifold.Collars.planeCylinder.inside.toOpenManifold (h.target j).f x :=
    ((h.target j).preservesOrientation.pointwise x).regular
  refine (a.smoothAt.pullFrame_comp (here_chamberCoords _).smoothAt z).trans ?_
  rw [f]
  exact ((here_chamberCoords x).smoothAt.pullFrame_comp ((c j).regular
        (chamberCoords_barrel x)).smoothAt z).symm

abbrev seed (h : SlotDiagram p q c w) : InsertionSample (ports p) q.sig :=
  ⟨h.target, h.disjoint_ranges, fun j => (h.jig j).actual, h.toTangle.actual,
    fun j => h.target_read j w⟩

variable [Finite J]

def op (h : SlotDiagram p q c w) : Insertion (ports p) q.sig := h.seed.insertion

lemma aim (j x) : chamberCoords ((h.op.placements j).f x) = (c j).f (chamberCoords x) :=
  h.draft_target j x

lemma hit :
    h.op.insert (fun j => (h.jig j).actual) = h.toTangle.actual :=
  h.seed.insert_inputs

lemma identify {f : Insertion (ports p) q.sig}
    (a : ∀ j x, chamberCoords ((f.placements j).f x) = (c j).f (chamberCoords x))
    (m : f.insert (fun j => (h.jig j).actual) = h.toTangle.actual) :
    f = h.op :=
  Insertion.insertionSample_ext (funext (fun j => Manifold.Collars.OrientedEmbedding.ext_fun
        (funext fun x =>
    injective_chamberCoords ((a j x).trans (h.aim j x).symm))))
    _ (m.trans h.hit.symm)

lemma op_case (k : Disk.Barrel.Configuration p q c w) : (slotDiagram k).op = k.op :=
  k.operation_unique (slotDiagram k).aim (slotDiagram k).hit

end SlotDiagram

structure PlanarAt (a : Prop) (w : BarrelFrame) (x : Solid) : Prop where
  level : x.2 = 0
  upward : a → 0 < w x vertical 0

namespace SlotDiagram

structure Planar (h : SlotDiagram p q c w) (a : Prop) : Prop where
  clear (j) : (c j).Planar
  planarAt : ∀ x ∈ h.exteriorSupport, DiskSubstitution.PlanarAt a w x

lemma planar_case (k : Disk.Barrel.Configuration p q c w) (g : k.Planar) :
    (slotDiagram k).Planar k.Vertical :=
  ⟨g.slots, fun _ m => ⟨g.level _ m, fun s => s _ m⟩⟩

open OAI.Algebra.BigradedComplex

variable [Finite J]
variable {F : TangleOperad}

abbrev pointedEvaluation (h : SlotDiagram p q c w) (P : F.OperadLaws)
    (x : ∀ j, (F.disk (p j)).Dotted (I j)) :=
  P.insertDots (indices p) q.index h.op x

def EvaluationRule (h : SlotDiagram p q c w) (Q : GradedRealization F) (P : F.OperadLaws) (s : ℤ) :
    Prop :=
  ∀ {I : J → Type} {b : ∀ j, Disk.Matching.Coloring (I j)} {d : J → Degree}
    {x : ∀ j, (F.disk (p j)).Dotted (I j)},
    (∀ j, Q.Realizes (p j) (b j) (x j) (d j)) →
    Q.Realizes q (h.palette b) (h.pointedEvaluation P x) ((0, s) + ∑ᶠ j, d j)

def HasEvaluation (h : SlotDiagram p q c w) (Q : GradedRealization F) (P : F.OperadLaws)
    (a : Prop) :
    Prop :=
  ∃ s, h.EvaluationRule Q P s ∧ (a → s = 0)

variable {Q : GradedRealization F} {P : F.OperadLaws}

lemma EvaluationRule.hasEvaluation {h : SlotDiagram p q c w} (b : h.EvaluationRule Q P 0)
    (a : Prop) :
    h.HasEvaluation Q P a := ⟨0, b, fun _ => rfl⟩

lemma plugs (k : Disk.Barrel.Configuration p q c w)
    (h : (slotDiagram k).HasEvaluation Q P k.Vertical) : Q.Plugs P k := by
  obtain ⟨s, b, t⟩ := h
  refine ⟨s, ?_, t⟩
  intro I f x d g
  have a := (b g).similar (palette_case k f)
  unfold pointedEvaluation at a
  rw [op_case] at a
  exact a

end SlotDiagram
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere
