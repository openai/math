import OAI.Geometry.Skein.CellGrading
import OAI.Geometry.Skein.RelativeRealization

/-!
Specify a compactly supported filling by input balls, a framed sheet and boundary germs. Glue phased
fillings along compatible boundaries.
-/

/-! Additional cuts in the interiors of the height slabs. -/

namespace OAI.Geometry.Skein.Sector

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases
variable {S : Ambient}

structure Region (S : Ambient) where
  carrier : Set S.X
  freeRegion : Set S.X
  closed : IsClosed carrier
  freeRegion_open : IsOpen freeRegion
  freeRegion_subset : freeRegion ⊆ carrier
  -- Mark only used for x in border = carrier \ free.
  boundaryFrame : S.X → S.X → AmbientSpace →L[ℝ] Euclidean 2
  boundaryPhase : S.X → S.X → Circle

namespace Region
variable (A : Region S)

def edge := A.carrier \ A.freeRegion

lemma edge_closed : IsClosed A.edge := A.closed.sdiff A.freeRegion_open

lemma edge_subset : A.edge ⊆ A.carrier := sdiff_subset

def withEmptyBoundary (K U : Set S.X) (h : IsClosed K) (o : IsOpen U) (i : U ⊆ K) : Region S :=
  ⟨K, U, h, o, i, 0, 1⟩

-- Placements require **interior** of parent incl cap angular corners.

structure Filling where
  slots : List (Slot S)
  sheet : FramedSubmanifold AmbientSpace S.X 2
  apart : slots.Pairwise Slot.Apart
  bodies : bodies slots ⊆ A.freeRegion
  matchSlots s : s ∈ slots → s.Matches sheet
  bound : IsCompact (sheet.support ∩ (A.carrier \ holes slots))
  collar : ∀ x ∈ A.edge, sheet.frame =ᶠ[𝓝 x] A.boundaryFrame x
attribute [ext] Region.Filling

structure PhasedFilling where
  underlying : Region.Filling A
  phaseFn : S.X → Circle
  phase : PhaseOn underlying.sheet (A.carrier \ holes underlying.slots) phaseFn
  boundary_eq : ∀ x ∈ A.edge, phaseFn =ᶠ[𝓝 x] A.boundaryPhase x
attribute [ext] Region.PhasedFilling

variable {A}
namespace Filling
variable (D : Region.Filling A)

abbrev slots_in {s : Slot S} (p : s ∈ D.slots) : s.port.body ⊆ A.freeRegion :=
  fun _ i => D.bodies ((mem_bodies _).mpr ⟨s, p, i⟩)

abbrev frame := D.sheet.frame

def puncturedRegion := A.carrier \ holes D.slots

lemma puncturedRegion_closed : IsClosed D.puncturedRegion := A.closed.sdiff (holes_open _)

lemma puncturedRegion_edge : A.edge ⊆ D.puncturedRegion :=
  fun _ h => ⟨h.1, fun m => h.2 (D.bodies (holes_subset _ m))⟩

variable (m : PositiveDiffeomorph S) (h : m.SupportedIn A.freeRegion)

include h in
lemma pushed_puncturedRegion :
    (A.carrier \ holes (D.slots.map (Slot.push m))) = m.f '' D.puncturedRegion := by
  rw [push_holes, puncturedRegion]; ext y; obtain ⟨p, rfl⟩ := (show Surjective m.f from m.f.surjective) y
  simp only [Set.mem_sdiff, (show Injective m.f from m.f.injective).mem_set_image,
      h.mem A.freeRegion_subset]

def push : Region.Filling A where
  slots := D.slots.map (Slot.push m)
  sheet := D.sheet.pushforward m.chart
  apart := List.pairwise_map.mpr (D.apart.imp fun {_ _} p => p.push m _ _)
  bodies := by rw [push_bodies]; exact image_subset_iff.mpr fun _ p => h.mapsTo Subset.rfl (D.bodies p)
  matchSlots := fun x t => by obtain ⟨_,p,rfl⟩ := List.mem_map.mp t; exact (D.matchSlots _ p).push ..
  collar := fun x e => (h.fixed e.2 _).trans (D.collar x e)
  bound := by rw [D.pushed_puncturedRegion m h, FramedSubmanifold.pushforward_diff_support, ← image_inter (show Injective m.f from m.f.injective)]; exact D.bound.image m.f.continuous

@[simp] lemma push_slots : (D.push m h).slots = D.slots.map (Slot.push m) := rfl

lemma push_frame (y) :
    (D.push m h).frame y = (D.frame (m.f.symm y)).comp (m.chart.symm.tangent y) :=
  D.sheet.pushforward_frame _ (by trivial)

lemma puncturedRegion_move : (D.push m h).puncturedRegion = m.f '' D.puncturedRegion :=
  D.pushed_puncturedRegion m h

def perm (l : List (Slot S)) (e : D.slots.Perm l) : Region.Filling A :=
  ⟨l,D.sheet,(e.pairwise_iff Slot.Apart.symm).mp D.apart,by simpa only [SeparatingCut.bodies,← e.mem_iff] using D.bodies,
     fun s t => D.matchSlots s (e.mem_iff.mpr t), by simpa only [holes,← e.mem_iff] using D.bound,D.collar⟩

end Filling
namespace PhasedFilling
variable (F : Region.PhasedFilling A)

abbrev slots := F.underlying.slots

abbrev sheet := F.underlying.sheet

abbrev frame := F.underlying.frame

abbrev puncturedRegion := F.underlying.puncturedRegion

variable (m : PositiveDiffeomorph S) (h : m.SupportedIn A.freeRegion)

def push : Region.PhasedFilling A where
  underlying := F.underlying.push m h
  phaseFn := F.phaseFn ∘ m.f.symm
  boundary_eq := fun x e => ((h.symm x e.2).fun_comp F.phaseFn).trans (F.boundary_eq x e)
  phase := F.phase.pull (fun x _ => {
    smooth := m.f.symm.contMDiff.contMDiffAt
    mem := .of_forall fun y => F.sheet.mem_pushforward m.chart (by trivial)
    frame := F.underlying.push_frame m h x }) fun x e => by
      change x ∈ (F.underlying.push m h).puncturedRegion at e
      rw [F.underlying.puncturedRegion_move m h, m.f.image_eq_preimage_symm] at e; exact e

lemma push_frame (x) :
    (F.push m h).frame x = (F.frame (m.f.symm x)).comp (m.chart.symm.tangent x) :=
  Filling.push_frame F.underlying m h x

end PhasedFilling

end Region

end

end OAI.Geometry.Skein.Sector

namespace OAI.Geometry.Skein.Sector.Region

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases
variable {S : Ambient} {A B : Region S}
namespace Filling

structure Reparametrization (p q : Region.Filling A) : Prop where
  slots : List.Forall₂ Slot.Reparam p.slots q.slots
  frame : EqOn p.frame q.frame p.puncturedRegion

structure LinearCombination (a b : ℂ) (p q r : Region.Filling A) where
  prefixSlots : List (Slot S)
  suffixSlots : List (Slot S)
  port : EmbeddedBall S.orientation
  link : FramedLink
  deg : Bidegree
  x : S.ballData.Label link deg
  y : S.ballData.Label link deg
  combined_slots : p.slots = prefixSlots ++ Slot.mk port link deg (a • x + b • y) :: suffixSlots
  left_slots : q.slots = prefixSlots ++ Slot.mk port link deg x :: suffixSlots
  right_slots : r.slots = prefixSlots ++ Slot.mk port link deg y :: suffixSlots
  left_frame : EqOn p.frame q.frame A.carrier
  right_frame : EqOn p.frame r.frame A.carrier

structure Swap (p q : Region.Filling A) where
  prefixSlots : List (Slot S)
  suffixSlots : List (Slot S)
  firstSlot : Slot S
  secondSlot : Slot S
  slots_eq : p.slots = prefixSlots ++ firstSlot::secondSlot::suffixSlots
  slots_swapped : q.slots = prefixSlots ++ secondSlot::firstSlot::suffixSlots
  frame_eq : EqOn p.frame q.frame A.carrier

def Swap.sign {F G : Region.Filling A} (t : F.Swap G) := koszulSign t.firstSlot.h t.secondSlot.h

structure Substitution (p q : Region.Filling A) where
  substitution : SeparatingCut.Substitution S
  prefixSlots : List (Slot S)
  suffixSlots : List (Slot S)
  parent_slots : p.slots = prefixSlots++substitution.parent::suffixSlots
  child_slots : q.slots = prefixSlots++(substitution.children ++ suffixSlots)
  away : EqOn p.frame q.frame (A.carrier \ substitution.port.inside)
  body : EqOn substitution.insert.frame q.frame substitution.port.inside

lemma Reparametrization.of_agree {F G : Region.Filling A} (e : F.slots = G.slots)
    (h : EqOn F.frame G.frame A.carrier) :
    F.Reparametrization G :=
  ⟨e ▸ List.forall₂_refl _, h.mono sdiff_subset⟩

lemma Reparametrization.refl (F : Region.Filling A) : Filling.Reparametrization F F :=
  .of_agree rfl (fun _ _ => rfl)

end Filling
namespace PhasedFilling
variable {P Q : Region.PhasedFilling A}

def AgreesOnPhase (p q : Region.PhasedFilling A) := EqOn p.phaseFn q.phaseFn p.puncturedRegion

instance : Std.Refl (@AgreesOnPhase S A) := ⟨fun _ _ _ => rfl⟩

structure PhaseChange (p q : Region.PhasedFilling A) where
  same : p.underlying = q.underlying
  θ : S.X → ℝ
  regular : ContinuousOn θ p.puncturedRegion
  zeroNearBoundary : ∀ x ∈ A.edge, θ =ᶠ[𝓝 x] 0
  eq : EqOn ((Circle.exp ∘ θ) * p.phaseFn) q.phaseFn p.puncturedRegion

variable (A) in
abbrev Words := Region.PhasedFilling A →₀ ℂ

def generator (p : Region.PhasedFilling A) : Words A := Finsupp.single p 1

inductive Law (A : Region S) : Words A → Prop where
  | sum {a b F G K} (h : Filling.LinearCombination a b (underlying F) (underlying G) (underlying K)) (e : AgreesOnPhase F G) (u : AgreesOnPhase F K) :
    Law A (generator F - a • generator G - b • generator K)
  | swap {F G} (h : Filling.Swap (underlying F) (underlying G)) (e : AgreesOnPhase F G) : Law A (generator F - h.sign • generator G)
  | reparametrization {F G} (h : Filling.Reparametrization (underlying F) (underlying G)) (e : AgreesOnPhase F G) : Law A (generator F -generator G)
  | plug {F G} (h : Filling.Substitution (underlying F) (underlying G)) (e : AgreesOnPhase F G) : Law A (generator F -generator G)
  | move (F : Region.PhasedFilling A) (m : PositiveDiffeomorph S) (e : m.IsotopicIn A.freeRegion) : Law A (generator F - generator (F.push m e.within))
  | phaseChange {F G} (h : PhaseChange F G) : Law A (generator F -generator G)

variable (A) in
def relations : Submodule ℂ (Words A) := Submodule.span ℂ {x| Law A x}

end PhasedFilling

variable (A) in
/-- Auxiliary ordinary relative module. -/
abbrev PhasedModule := (Region.PhasedFilling.Words A) ⧸ Region.PhasedFilling.relations A

namespace PhasedFilling
variable {p q r : Region.PhasedFilling A} {a b : ℂ}

def cls (p : Region.PhasedFilling A) : Region.PhasedModule A :=
  (Region.PhasedFilling.relations A).mkQ p.generator

variable {W : Type} [AddCommGroup W] [Module ℂ W]

structure Respects (f : Region.PhasedFilling A → W) : Prop where
  linearCombination {a b F G K} (h : Filling.LinearCombination a b (underlying F) (underlying G) (underlying K)) : AgreesOnPhase F G → AgreesOnPhase F K → f F = a • f G + b • f K
  swap {F G} (h : Filling.Swap (underlying F) (underlying G)) : AgreesOnPhase F G → f F = h.sign • f G
  reparametrization {F G} (h : Filling.Reparametrization (underlying F) (underlying G)) : AgreesOnPhase F G → f F = f G
  plug {F G} (h : Filling.Substitution (underlying F) (underlying G)) : AgreesOnPhase F G → f F = f G
  move F (m : PositiveDiffeomorph S) (e : m.IsotopicIn A.freeRegion) : f F = f (F.push m e.within)
  phaseChange {F G} (h : PhaseChange F G) : f F = f G

lemma imposed {w : Words A} (e : Law A w) : (Region.PhasedFilling.relations A).mkQ w = 0 :=
  Submodule.Quotient.mk_eq_zero _|>.mpr (Submodule.subset_span e)

lemma respects (A : Region S) : Respects (@cls S A) where
  linearCombination t e v := sub_eq_zero.mp (by simpa [cls, sub_add_eq_sub_sub] using imposed (.sum t e v))
  swap t e := sub_eq_zero.mp (by simpa [cls] using imposed (.swap t e))
  reparametrization t e := sub_eq_zero.mp (by simpa [cls] using imposed (.reparametrization t e))
  plug t e := sub_eq_zero.mp (by simpa [cls] using imposed (.plug t e))
  move F m v := sub_eq_zero.mp (by simpa [cls] using imposed (.move F m v))
  phaseChange t := sub_eq_zero.mp (by simpa [cls] using imposed (.phaseChange t))

end PhasedFilling
namespace PhasedModule
open OAI.Geometry.Skein.Sector.Region.PhasedFilling hiding relations
variable {W : Type} [AddCommGroup W] [Module ℂ W] (f : Region.PhasedFilling A → W)

def total : Words A →ₗ[ℂ] W := Finsupp.linearCombination ℂ f

@[simp] lemma total_generator (F : Region.PhasedFilling A) : total f F.generator = f F := by
  simp [total, generator]

variable {f}

def lift (e : Respects f) : Region.PhasedModule A →ₗ[ℂ] W :=
  (Region.PhasedFilling.relations A).liftQ (total f) (Submodule.span_le.mpr (by
  intro w h; change total f w = 0
  cases h with
  | sum t i v => simp [e.linearCombination t i v]
  | swap t i => simp [e.swap t i]
  | reparametrization t i => simp [e.reparametrization t i]
  | plug t i => simp [e.plug t i]
  | phaseChange t => simp [e.phaseChange t]
  | move F m h => simp only [map_sub, total_generator]; exact sub_eq_zero.mpr (e.move F m h)))

@[simp] lemma lift_cls (e : Respects f) (F : Region.PhasedFilling A) : lift e F.cls = f F :=
  total_generator ..

lemma linear_ext {u v : Region.PhasedModule A →ₗ[ℂ] W} (e : ∀ i : Region.PhasedFilling A,
      u i.cls = v i.cls) :
    u = v := by
  let T := (Region.PhasedFilling.relations A).mkQ; have r : u.comp T = v.comp T := Finsupp.lhom_ext' fun F => LinearMap.ext_ring (h := e F)
  apply LinearMap.ext
  intro x; obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x; exact DFunLike.congr_fun r z

variable {g : Region.PhasedFilling A → Region.PhasedFilling B → W}

def lift₂ (h : ∀ x, Respects (g x)) (u : ∀ y, Respects (fun x => g x y)) :
    Region.PhasedModule A →ₗ[ℂ] Region.PhasedModule B →ₗ[ℂ] W :=
  lift (f := fun x => lift (h x)) {
    linearCombination a t v := linear_ext (fun r => by simpa using (u r).linearCombination a t v)
    swap a t := linear_ext (fun r => by simpa using (u r).swap a t)
    reparametrization a t := linear_ext (fun r => by simpa using (u r).reparametrization a t)
    plug a t := linear_ext (fun r => by simpa using (u r).plug a t)
    move F m t := linear_ext (fun r => by simpa using (u r).move F m t)
    phaseChange t := linear_ext (fun r => by simpa using (u r).phaseChange t) }

@[simp] lemma lift₂_generator (h : ∀ x, Respects (g x)) (u : ∀ y, Respects (fun x => g x y)) (a b) :
    lift₂ h u (cls a) (cls b)=g a b := by rw [lift₂,lift_cls,lift_cls]

end PhasedModule

end

end OAI.Geometry.Skein.Sector.Region

/-! Carrier charts and ends may have curvature. -/

namespace OAI.Geometry.Skein.Sector.Region

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases
variable {S : Ambient} {A B C D E F : Region S}

structure Gluing (A B C : Region S) : Prop where
  cover : C.carrier = A.carrier ∪ B.carrier
  left_free_subset : A.freeRegion ⊆ C.freeRegion
  right_free_subset : B.freeRegion ⊆ C.freeRegion

  overlap_left : A.carrier ∩ B.carrier ⊆ A.edge
  overlap_right : A.carrier ∩ B.carrier ⊆ B.edge
  overlap_frame x : x ∈ A.carrier ∩ B.carrier → A.boundaryFrame x =ᶠ[𝓝 x] B.boundaryFrame x
  overlap_phase x : x ∈ A.carrier ∩ B.carrier → A.boundaryPhase x =ᶠ[𝓝 x] B.boundaryPhase x
  boundary_frame x : (x ∈ C.edge ∩ A.carrier → C.boundaryFrame x =ᶠ[𝓝 x] A.boundaryFrame x) ∧
    (x ∈ C.edge ∩ B.carrier → C.boundaryFrame x =ᶠ[𝓝 x] B.boundaryFrame x)
  boundary_phase x : (x ∈ C.edge ∩ A.carrier → C.boundaryPhase x =ᶠ[𝓝 x] A.boundaryPhase x) ∧
    (x ∈ C.edge ∩ B.carrier → C.boundaryPhase x =ᶠ[𝓝 x] B.boundaryPhase x)

namespace Gluing
variable (w : Gluing A B C)
include w
lemma rev : Gluing B A C := ⟨w.cover.trans (union_comm ..), w.right_free_subset, w.left_free_subset,
  (inter_comm _ _) ▸ w.overlap_right, (inter_comm _ _) ▸ w.overlap_left,
    fun x u => (w.overlap_frame x ⟨u.2, u.1⟩).symm,
  fun x u => (w.overlap_phase x ⟨u.2, u.1⟩).symm, fun x => And.symm (w.boundary_frame x), fun x => And.symm (w.boundary_phase x)⟩

lemma cover' : A.carrier ⊆ C.carrier ∧ B.carrier ⊆ C.carrier := by
  rw [w.cover]; exact ⟨subset_union_left, subset_union_right⟩

lemma avoids : Disjoint A.carrier B.freeRegion :=
  Set.disjoint_left.mpr fun _ h q => (w.overlap_right ⟨h, B.freeRegion_subset q⟩).2 q

lemma boundary_inter_left : C.edge ∩ A.carrier ⊆ A.edge :=
  fun _ t => ⟨t.2, fun h => t.1.2 (w.left_free_subset h)⟩

-- General patch extension from common germs on frontier, X compact.
variable {V : Type} (f g : S.X → V)
    (e : ∀ x ∈ A.carrier ∩ B.carrier, f=ᶠ[𝓝 x] g)
include e
omit w in
lemma exists_openCover :
    ∃ i j, IsOpen i ∧ IsOpen j ∧ A.carrier ⊆ i ∧ B.carrier ⊆ j ∧ EqOn f g (i∩j) := by
  classical
  let K := interior {x| f x = g x}
  have k : IsOpen K := isOpen_interior
  obtain ⟨i, j, hi, hj, r, s, v⟩ := normal_separation (A.closed.sdiff k) (B.closed.sdiff k)
    (Set.disjoint_left.mpr (fun x h q => h.2 (mem_interior_iff_mem_nhds.mpr (e x ⟨h.1, q.1⟩))))
  use i∪K, j∪K
  refine ⟨hi.union k, hj.union k, fun x h => if t : x ∈ K then Or.inr t else Or.inl (r ⟨h, t⟩),
    fun x h => if t : x ∈ K then Or.inr t else Or.inl (s ⟨h, t⟩), fun x t => ?_⟩
  rcases t with ⟨hi|hi,hj|hj⟩ <;> first | exact interior_subset (s:={x| f x = g x}) hi | exact interior_subset (s:={x| f x=g x}) hj | exact (Set.disjoint_left.mp v hi hj).elim

omit w in
lemma extend_on_openCover (d : S.X → V) : ∃ h : S.X → V, ∃ i j : Set S.X,
    IsOpen i ∧ IsOpen j ∧ A.carrier ⊆ i ∧ B.carrier ⊆ j ∧ EqOn h f i ∧ EqOn h g j ∧
      EqOn h d (i∪j)ᶜ := by
  classical
  obtain ⟨i, j, a, b, c, v, k⟩ := exists_openCover f g e
  let h := i.piecewise f (j.piecewise g d)
  refine ⟨h, i, j, a, b, c, v, Set.piecewise_eqOn .., fun x w => ?_, fun x w => ?_⟩
  · by_cases z : x ∈ i; exact (Set.piecewise_eq_of_mem _ _ _ z).trans (k ⟨z, w⟩)
    simp [h, z, w]
  exact (Set.piecewise_eq_of_notMem _ _ _ fun t => w (Or.inl t)).trans
    (Set.piecewise_eq_of_notMem _ _ _ fun t => w (Or.inr t))

omit w in
lemma extend_of_eventuallyEq :
    ∃ h, (∀ x ∈ A.carrier, h=ᶠ[𝓝 x] f) ∧ ∀ x ∈ B.carrier, h=ᶠ[𝓝 x] g := by
  obtain ⟨p, i, j, a, b, c, v, d, r, -⟩ := extend_on_openCover f g e f
  exact ⟨p, fun _ m => d.eventuallyEq_of_mem (a.mem_nhds (c m)), fun _ m => r.eventuallyEq_of_mem
      (b.mem_nhds (v m))⟩

omit e
variable (a : Region.Filling A) (b : Region.Filling B)

private lemma exists_gluedSheet :
    ∃ p : FramedSubmanifold AmbientSpace S.X 2, (∀ x ∈ A.carrier, p.frame=ᶠ[𝓝 x] a.frame) ∧
    ∀ x ∈ B.carrier, p.frame=ᶠ[𝓝 x] b.frame := by
  have e : ∀ x ∈ A.carrier ∩ B.carrier, a.frame=ᶠ[𝓝 x] b.frame := fun x d =>
    (a.collar _ (w.overlap_left d)).trans ((w.overlap_frame _ d).trans (b.collar _ (w.overlap_right d)).symm)
  obtain ⟨p, i, j, oi, oj, r, t, hu, hv, h⟩ :=
    extend_on_openCover (S := S) _ _ e (0 : S.X → AmbientSpace →L[ℝ] Euclidean 2)
  have f z (u : z ∈ i) := hu.eventuallyEq_of_mem (oi.mem_nhds u)
  have g z (u : z ∈ j) := hv.eventuallyEq_of_mem (oj.mem_nhds u)
  refine ⟨FramedSubmanifold.ofLocalFrames p (fun x hx => ?_), fun x u => f x (r u),
      fun x u => g x (t u)⟩
  classical
  by_cases k : x ∈ i; exact ⟨_, f _ k⟩
  by_cases d : x ∈ j; exact ⟨_, g _ d⟩
  exact (hx (h (show _ from fun (e : _ ∨ _) => d (e.resolve_left k)))).elim

private def glueSheet := (w.exists_gluedSheet a b).choose

lemma holes_disjoint_right : Disjoint (holes a.slots) B.carrier :=
  (w.rev.avoids.symm).mono_left ((holes_subset a.slots).trans a.bodies)

lemma holes_disjoint_left : Disjoint (holes b.slots) A.carrier := holes_disjoint_right w.rev b

lemma puncturedRegion_union :
    C.carrier \ holes (a.slots ++ b.slots) = a.puncturedRegion ∪ b.puncturedRegion := by
  rw [holes_append, w.cover]; ext x; constructor
  · rintro ⟨h|h,t⟩; exact Or.inl ⟨h,fun u => t (Or.inl u)⟩; exact Or.inr ⟨h,fun u => t (Or.inr u)⟩
  rintro (h|h)
  · exact ⟨Or.inl h.1, fun t => Set.disjoint_left.mp (w.holes_disjoint_left b)
        (t.resolve_left h.2) h.1⟩
  exact ⟨Or.inr h.1, fun t => Set.disjoint_left.mp (w.holes_disjoint_right a)
      (t.resolve_right h.2) h.1⟩

def glueFilling : Region.Filling C := by
  classical
  have l := (w.exists_gluedSheet a b).choose_spec.1; have r := (w.exists_gluedSheet a b).choose_spec.2
  let s := w.glueSheet a b
  have L x (h : x ∈ A.carrier) : s.frame x = a.frame x := (l x h).self_of_nhds
  have R x (h : x ∈ B.carrier) : s.frame x = b.frame x := (r x h).self_of_nhds
  refine ⟨a.slots ++ b.slots, s, List.pairwise_append.mpr ⟨a.apart, b.apart, fun _ u _ v => ?_⟩, ?_,
      ?_, ?_, ?_⟩
  · exact w.avoids.mono ((a.slots_in u).trans A.freeRegion_subset) (b.slots_in v)
  · rw [bodies_append]; exact union_subset (a.bodies.trans w.left_free_subset) (b.bodies.trans w.right_free_subset)
  · intro X i; rcases List.mem_append.mp i with p|p
    · exact (a.matchSlots _ p).congr (fun x h => (l x (A.freeRegion_subset (a.slots_in p h))).symm)
    exact (b.matchSlots _ p).congr (fun x h => (r x (B.freeRegion_subset (b.slots_in p h))).symm)
  · rw [w.puncturedRegion_union, inter_union_distrib_left]
    refine IsCompact.union ?_ ?_
    · rw [show s.support ∩ a.puncturedRegion = a.sheet.support ∩ a.puncturedRegion from ?_]; exact a.bound
      ext x; simp only [mem_inter_iff, ← FramedSubmanifold.frame_ne]; exact and_congr_left fun h => by rw [L x h.1]
    · rw [show s.support ∩ b.puncturedRegion = b.sheet.support ∩ b.puncturedRegion from ?_]; exact b.bound
      ext x; simp only [mem_inter_iff, ← FramedSubmanifold.frame_ne]; exact and_congr_left fun h => by rw [R x h.1]
  intro x hx
  rcases w.cover ▸ hx.1 with t|t
  · exact (l x t).trans ((a.collar x (w.boundary_inter_left ⟨hx, t⟩)).trans
        ((w.boundary_frame x).1 ⟨hx, t⟩).symm)
  exact (r x t).trans ((b.collar x (w.rev.boundary_inter_left ⟨hx, t⟩)).trans
      ((w.boundary_frame x).2 ⟨hx, t⟩).symm)

@[simp] lemma glueFilling_slots : (w.glueFilling a b).slots = a.slots ++ b.slots := rfl

lemma glueFilling_puncturedRegion :
    (w.glueFilling a b).puncturedRegion = a.puncturedRegion ∪ b.puncturedRegion :=
  w.puncturedRegion_union a b

lemma glueFilling_left : ∀ x ∈ A.carrier, (w.glueFilling a b).frame =ᶠ[𝓝 x] a.frame :=
  (w.exists_gluedSheet a b).choose_spec.1

lemma glueFilling_right : ∀ x ∈ B.carrier, (w.glueFilling a b).frame =ᶠ[𝓝 x] b.frame :=
  (w.exists_gluedSheet a b).choose_spec.2

variable (p : Region.PhasedFilling A) (q : Region.PhasedFilling B)

private lemma color_compatible :
    ∀ x ∈ A.carrier ∩ B.carrier, p.phaseFn=ᶠ[𝓝 x] q.phaseFn := fun x h =>
  (p.boundary_eq x (w.overlap_left h)).trans ((w.overlap_phase x h).trans
      (q.boundary_eq x (w.overlap_right h)).symm)

private def gluedPhase : S.X → Circle :=
  (extend_of_eventuallyEq p.phaseFn q.phaseFn (w.color_compatible p q)).choose

private lemma gluedPhase_left : ∀ x ∈ A.carrier, w.gluedPhase p q =ᶠ[𝓝 x] p.phaseFn :=
  (extend_of_eventuallyEq p.phaseFn q.phaseFn (w.color_compatible p q)).choose_spec.1

private lemma gluedPhase_right : ∀ x ∈ B.carrier, w.gluedPhase p q =ᶠ[𝓝 x] q.phaseFn :=
  (extend_of_eventuallyEq p.phaseFn q.phaseFn (w.color_compatible p q)).choose_spec.2

omit w in
lemma phase_agree {s t : FramedSubmanifold AmbientSpace S.X 2} {x : S.X → Circle} {V : Set S.X}
    (h : ∀ k ∈ V, s.frame=ᶠ[𝓝 k] t.frame) (e : PhaseOn t V x) :
    PhaseOn s V x :=
  e.pull (f := id) (fun k i => {
    smooth := contMDiffAt_id
    mem := (h k i).mono fun u p => by rw [← FramedSubmanifold.frame_ne,p,← FramedSubmanifold.frame_ne]; rfl
    frame := (h k i).self_of_nhds.trans (by rw [mfderiv_id]; rfl) }) (fun _ i => i)

def gluePhasedFilling : Region.PhasedFilling C where
  underlying := w.glueFilling p.underlying q.underlying
  phaseFn := w.gluedPhase p q
  phase := by
    change PhaseOn _ (w.glueFilling _ _).puncturedRegion _
    rw [w.glueFilling_puncturedRegion]; exact (phase_agree (fun x hx => w.glueFilling_left p.underlying q.underlying x hx.1)
      (p.phase.congr fun x hx => (w.gluedPhase_left p q x hx.1).self_of_nhds.symm)).union
        (phase_agree (fun x hx => w.glueFilling_right p.underlying q.underlying x hx.1)
         (q.phase.congr fun x hx => (w.gluedPhase_right p q x hx.1).self_of_nhds.symm)) p.underlying.puncturedRegion_closed q.underlying.puncturedRegion_closed
  boundary_eq := fun x h => by
    have hx := C.edge_subset h; rw [w.cover] at hx; rcases hx with d|d
    · exact (w.gluedPhase_left p q x d).trans
        ((p.boundary_eq x (w.boundary_inter_left ⟨h, d⟩)).trans ((w.boundary_phase x).1
            ⟨h, d⟩).symm)
    exact (w.gluedPhase_right p q x d).trans
      ((q.boundary_eq x (w.rev.boundary_inter_left ⟨h, d⟩)).trans ((w.boundary_phase x).2
          ⟨h, d⟩).symm)

lemma gluePhasedFilling_left :
    ∀ x ∈ A.carrier, (w.gluePhasedFilling p q).phaseFn=ᶠ[𝓝 x] p.phaseFn :=
  w.gluedPhase_left p q

lemma gluePhasedFilling_right :
    ∀ x ∈ B.carrier, (w.gluePhasedFilling p q).phaseFn=ᶠ[𝓝 x] q.phaseFn :=
  w.gluedPhase_right p q

end Gluing

end

end OAI.Geometry.Skein.Sector.Region

/-! ## Functoriality on the two relative laws -/

namespace OAI.Geometry.Skein.Sector.Region.Gluing

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases
variable {S : Ambient} {A B C D E F : Region S} (w : Gluing A B C)
variable {a a' a₂ : Region.Filling A} {b b' b₂ : Region.Filling B}
    {X Y : Set S.X} {m n : ℂ}

private lemma frame_eqOn_left {R} (x : Region.Filling B) (p : EqOn a.frame a'.frame (A.carrier∩R)) :
    EqOn (w.glueFilling a x).frame (w.glueFilling a' x).frame (C.carrier∩R) := by
  intro t u
  rcases (w.cover ▸ u.1 : t∈ A.carrier ∪ B.carrier) with i|i
  · exact ((w.glueFilling_left _ _ _ i).self_of_nhds).trans ((p ⟨i, u.2⟩).trans
        ((w.glueFilling_left _ _ _ i).self_of_nhds).symm)
  exact ((w.glueFilling_right _ _ _ i).self_of_nhds).trans
    ((w.glueFilling_right _ _ _ i).self_of_nhds).symm

private lemma frame_eqOn_right {R} (x : Region.Filling A)
    (p : EqOn b.frame b'.frame (B.carrier∩R)) :
    EqOn (w.glueFilling x b).frame (w.glueFilling x b').frame (C.carrier∩R) := by
  intro t u
  rcases (w.cover ▸ u.1 : t∈ A.carrier ∪ B.carrier) with i|i
  · exact ((w.glueFilling_left _ _ _ i).self_of_nhds).trans
      ((w.glueFilling_left _ _ _ i).self_of_nhds).symm
  exact ((w.glueFilling_right _ _ _ i).self_of_nhds).trans ((p ⟨i, u.2⟩).trans
      ((w.glueFilling_right _ _ _ i).self_of_nhds).symm)

private lemma frame_congr_left (x : Region.Filling B) (p : EqOn a.frame a'.frame A.carrier) :
    EqOn (w.glueFilling a x).frame (w.glueFilling a' x).frame C.carrier := by simpa only [inter_univ] using w.frame_eqOn_left (R:=univ) x (p.mono inter_subset_left)

private lemma frame_congr_right (x : Region.Filling A) (p : EqOn b.frame b'.frame B.carrier) :
    EqOn (w.glueFilling x b).frame (w.glueFilling x b').frame C.carrier := by simpa only [inter_univ] using w.frame_eqOn_right (R:=univ) x (p.mono inter_subset_left)

lemma reparametrization (p : a.Reparametrization a') (q : b.Reparametrization b') :
    (w.glueFilling a b).Reparametrization (w.glueFilling a' b') := by
  refine ⟨List.rel_append p.slots q.slots, ?_⟩
  rw [w.glueFilling_puncturedRegion]
  rintro x (e|e)
  · rw [(w.glueFilling_left a b x e.1).self_of_nhds, (w.glueFilling_left a' b' x e.1).self_of_nhds]; exact p.frame e
  rw [(w.glueFilling_right a b x e.1).self_of_nhds, (w.glueFilling_right a' b' x e.1).self_of_nhds]; exact q.frame e

variable {p p' : Region.PhasedFilling A} {q q' : Region.PhasedFilling B}

lemma gluePhasedFilling_agreesOnPhase (x : p.AgreesOnPhase p') (y : q.AgreesOnPhase q') :
    (w.gluePhasedFilling p q).AgreesOnPhase (w.gluePhasedFilling p' q') := by
  change EqOn _ _ (w.glueFilling _ _).puncturedRegion; rw [w.glueFilling_puncturedRegion]
  rintro v (d|d)
  · rw [(w.gluePhasedFilling_left p q v d.1).self_of_nhds, (w.gluePhasedFilling_left p' q' v d.1).self_of_nhds]; exact x d
  rw [(w.gluePhasedFilling_right p q v d.1).self_of_nhds, (w.gluePhasedFilling_right p' q' v d.1).self_of_nhds]; exact y d

open Filling

def linearCombinationLeft (x : Region.Filling B) (h : LinearCombination m n a a' a₂) :
    LinearCombination m n (w.glueFilling a x) (w.glueFilling a' x) (w.glueFilling a₂ x) where
  prefixSlots := h.prefixSlots
  suffixSlots := h.suffixSlots ++ x.slots
  port := h.port
  link := h.link
  deg := h.deg
  x := h.x
  y := h.y
  combined_slots := by simp [h.combined_slots]
  left_slots := by simp [h.left_slots]
  right_slots := by simp [h.right_slots]
  left_frame := w.frame_congr_left _ h.left_frame
  right_frame := w.frame_congr_left _ h.right_frame

def swapLeft (x : Region.Filling B) (h : Swap a a') :
    Swap (w.glueFilling a x) (w.glueFilling a' x) where
  prefixSlots := h.prefixSlots
  suffixSlots := h.suffixSlots ++ x.slots
  firstSlot := h.firstSlot
  secondSlot := h.secondSlot
  slots_eq := by simp [h.slots_eq]
  slots_swapped := by simp [h.slots_swapped]
  frame_eq := w.frame_congr_left _ h.frame_eq

def substituteLeft (x : Region.Filling B) (h : Filling.Substitution a a') :
    Filling.Substitution (w.glueFilling a x) (w.glueFilling a' x) where
  prefixSlots := h.prefixSlots
  suffixSlots := h.suffixSlots ++ x.slots
  substitution := h.substitution
  parent_slots := by simp [h.parent_slots]
  child_slots := by simp [h.child_slots]
  away := w.frame_eqOn_left x (p := h.away)
  body _ u := (h.body u).trans ((w.glueFilling_left _ _ _ (show _ from
    A.freeRegion_subset (a.slots_in (s:=h.substitution.parent) (by rw [h.parent_slots]; simp) (h.substitution.port.inside_sub u)))).self_of_nhds).symm

lemma push_gluePhasedFilling_left (m : PositiveDiffeomorph S) (h : m.SupportedIn A.freeRegion)
    (t : m.SupportedIn C.freeRegion) :
    Filling.Reparametrization (((w.gluePhasedFilling p q).push m t).underlying)
      ((w.gluePhasedFilling (p.push m h) q).underlying) ∧
      ((w.gluePhasedFilling p q).push m t).AgreesOnPhase (w.gluePhasedFilling (p.push m h) q) := by
  have sf :
      List.Forall₂ Slot.Reparam (((w.gluePhasedFilling p q).push m t).underlying).slots
        ((w.gluePhasedFilling (p.push m h) q).underlying).slots := by
    change List.Forall₂ _ ((p.underlying.slots++q.underlying.slots).map _) _
    rw [List.map_append]
    let j : List.Forall₂ _ (((q).underlying.slots).map (Slot.push m)) (q).underlying.slots :=
      Retiming.fixed_slotL _ _ fun x hx => h x (fun t => Set.disjoint_left.mp w.rev.avoids (B.freeRegion_subset ((q.underlying).bodies hx)) t)
    exact List.rel_append (List.forall₂_refl _) j
  have e y (hy : y ∈ C.carrier) :
      ((w.gluePhasedFilling p q).push m t).frame y = (w.gluePhasedFilling (p.push m h) q).frame y ∧
        ((w.gluePhasedFilling p q).push m t).phaseFn y =
        (w.gluePhasedFilling (p.push m h) q).phaseFn y := by
    rw [w.cover] at hy; rcases hy with i|i
    · have a : m.f.symm y ∈ A.carrier := h.symm.mapsTo A.freeRegion_subset i
      have qq := (w.glueFilling_left p.underlying q.underlying _ a).self_of_nhds
      rw [PhasedFilling.push_frame]
      refine ⟨?_, ?_⟩
      · change ((w.glueFilling p.underlying q.underlying).frame _).comp _ =
          (w.glueFilling (p.push m h).underlying q.underlying).frame y
        rw [qq, (w.glueFilling_left _ _ _ i).self_of_nhds]; exact (p.underlying.push_frame m h y).symm
      exact (w.gluePhasedFilling_left p q _ a).self_of_nhds.trans
        ((w.gluePhasedFilling_left (p.push m h) q _ i).self_of_nhds).symm
    · have d : y ∉ A.freeRegion := Set.disjoint_left.mp w.rev.avoids i
      have fr := (h.fixed d (w.glueFilling p.underlying q.underlying).sheet).self_of_nhds
      have fu := h.symm.apply d
      exact ⟨fr.trans ((w.glueFilling_right p.underlying q.underlying y i).self_of_nhds.trans
            ((w.glueFilling_right (p.push m h).underlying q.underlying y i).self_of_nhds).symm),
        (congrArg (w.gluePhasedFilling p q).phaseFn fu).trans ((w.gluePhasedFilling_right p q y i).self_of_nhds.trans ((w.gluePhasedFilling_right (p.push m h) q y i).self_of_nhds).symm)⟩
  exact ⟨⟨sf, fun x i => (e x i.1).1⟩, fun x i => (e x i.1).2⟩

def linearCombinationRight (x : Region.Filling A) (h : LinearCombination m n b b' b₂) :
    LinearCombination m n (w.glueFilling x b) (w.glueFilling x b') (w.glueFilling x b₂) where
  prefixSlots := x.slots ++ h.prefixSlots
  suffixSlots := h.suffixSlots
  port := h.port
  link := h.link
  deg := h.deg
  x := h.x
  y := h.y
  combined_slots := by simp [h.combined_slots]
  left_slots := by simp [h.left_slots]
  right_slots := by simp [h.right_slots]
  left_frame := w.frame_congr_right _ h.left_frame
  right_frame := w.frame_congr_right _ h.right_frame

def swapRight (x : Region.Filling A) (h : Swap b b') :
    Swap (w.glueFilling x b) (w.glueFilling x b') where
  prefixSlots := x.slots ++ h.prefixSlots
  suffixSlots := h.suffixSlots
  firstSlot := h.firstSlot
  secondSlot := h.secondSlot
  slots_eq := by simp [h.slots_eq]
  slots_swapped := by simp [h.slots_swapped]
  frame_eq := w.frame_congr_right _ h.frame_eq

def substituteRight (x : Region.Filling A) (h : Filling.Substitution b b') :
    Filling.Substitution (w.glueFilling x b) (w.glueFilling x b') where
  prefixSlots := x.slots ++ h.prefixSlots
  suffixSlots := h.suffixSlots
  substitution := h.substitution
  parent_slots := by simp [h.parent_slots]
  child_slots := by simp [h.child_slots]
  away := w.frame_eqOn_right x (p := h.away)
  body _ u := (h.body u).trans ((w.glueFilling_right _ _ _ (show _ from
    B.freeRegion_subset (b.slots_in (s:=h.substitution.parent) (by rw [h.parent_slots]; simp) (h.substitution.port.inside_sub u)))).self_of_nhds).symm

lemma push_gluePhasedFilling_right (m : PositiveDiffeomorph S) (h : m.SupportedIn B.freeRegion)
    (t : m.SupportedIn C.freeRegion) :
    Filling.Reparametrization (((w.gluePhasedFilling p q).push m t).underlying)
      ((w.gluePhasedFilling p (q.push m h)).underlying) ∧
      ((w.gluePhasedFilling p q).push m t).AgreesOnPhase (w.gluePhasedFilling p (q.push m h)) := by
  have sf :
      List.Forall₂ Slot.Reparam (((w.gluePhasedFilling p q).push m t).underlying).slots
        ((w.gluePhasedFilling p (q.push m h)).underlying).slots := by
    change List.Forall₂ _ ((p.underlying.slots++q.underlying.slots).map _) _
    rw [List.map_append]
    let j : List.Forall₂ _ (((p).underlying.slots).map (Slot.push m)) (p).underlying.slots :=
      Retiming.fixed_slotL _ _ fun x hx => h x (fun t => Set.disjoint_left.mp w.avoids (A.freeRegion_subset ((p.underlying).bodies hx)) t)
    exact List.rel_append j (List.forall₂_refl _)
  have e y (hy : y ∈ C.carrier) :
      ((w.gluePhasedFilling p q).push m t).frame y = (w.gluePhasedFilling p (q.push m h)).frame y ∧
        ((w.gluePhasedFilling p q).push m t).phaseFn y =
        (w.gluePhasedFilling p (q.push m h)).phaseFn y := by
    rw [w.cover] at hy; rcases hy with i|i
    · have d : y ∉ B.freeRegion := Set.disjoint_left.mp w.avoids i
      have fr := (h.fixed d (w.glueFilling p.underlying q.underlying).sheet).self_of_nhds
      have fu := h.symm.apply d
      exact ⟨fr.trans ((w.glueFilling_left p.underlying q.underlying y i).self_of_nhds.trans
            ((w.glueFilling_left p.underlying (q.push m h).underlying y i).self_of_nhds).symm),
        (congrArg (w.gluePhasedFilling p q).phaseFn fu).trans ((w.gluePhasedFilling_left p q y i).self_of_nhds.trans ((w.gluePhasedFilling_left p (q.push m h) y i).self_of_nhds).symm)⟩
    · have a : m.f.symm y ∈ B.carrier := h.symm.mapsTo B.freeRegion_subset i
      have qq := (w.glueFilling_right p.underlying q.underlying _ a).self_of_nhds
      rw [PhasedFilling.push_frame]
      refine ⟨?_, ?_⟩
      · change ((w.glueFilling p.underlying q.underlying).frame _).comp _ =
          (w.glueFilling p.underlying (q.push m h).underlying).frame y
        rw [qq, (w.glueFilling_right _ _ _ i).self_of_nhds]; exact (q.underlying.push_frame m h y).symm
      exact (w.gluePhasedFilling_right p q _ a).self_of_nhds.trans
        ((w.gluePhasedFilling_right p (q.push m h) _ i).self_of_nhds).symm
  exact ⟨⟨sf, fun x i => (e x i.1).1⟩, fun x i => (e x i.1).2⟩

lemma gluePhasedFilling_phaseChange (h : p.PhaseChange p') (g : q.PhaseChange q') :
    Nonempty ((w.gluePhasedFilling p q).PhaseChange (w.gluePhasedFilling p' q')) := by
  obtain ⟨j, v, k⟩ :=
    extend_of_eventuallyEq h.θ g.θ (A := A) (B := B) fun x u => (h.zeroNearBoundary x
        (w.overlap_left u)).trans (g.zeroNearBoundary x (w.overlap_right u)).symm
  refine ⟨⟨?_, j, ?_, ?_, ?_⟩⟩
  · exact congrArg₂ w.glueFilling h.same g.same
  · change ContinuousOn j (w.glueFilling _ _).puncturedRegion; rw [w.glueFilling_puncturedRegion]; refine (h.regular.congr ?_).union_of_isClosed
      (g.regular.congr ?_) p.underlying.puncturedRegion_closed q.underlying.puncturedRegion_closed
    exact fun x t => (v x t.1).self_of_nhds
    exact fun x t => (k x t.1).self_of_nhds
  · intro x t; rcases (w.cover ▸ t.1 : x∈ A.carrier ∪ B.carrier) with u|u
    · exact (v x u).trans (h.zeroNearBoundary x (w.boundary_inter_left ⟨t, u⟩))
    exact (k x u).trans (g.zeroNearBoundary x (w.rev.boundary_inter_left ⟨t, u⟩))
  change EqOn _ _ (w.glueFilling _ _).puncturedRegion; rw [w.glueFilling_puncturedRegion]; simp only [EqOn, Pi.mul_apply, comp_apply]
  rintro x (t|t)
  · rw [(v x t.1).self_of_nhds, (w.gluePhasedFilling_left p q x t.1).self_of_nhds,
        (w.gluePhasedFilling_left p' q' x t.1).self_of_nhds]
    exact h.eq t
  rw [(k x t.1).self_of_nhds, (w.gluePhasedFilling_right p q x t.1).self_of_nhds,
      (w.gluePhasedFilling_right p' q' x t.1).self_of_nhds]
  exact g.eq t

omit w in
private def trivialPhaseChange (F : Region.PhasedFilling A) : F.PhaseChange F :=
  ⟨rfl, 0, continuousOn_const, fun _ _ => EventuallyEq.rfl, by simp [EqOn]⟩

open PhasedFilling

lemma respects_left (F : Region.PhasedFilling B) :
    Respects (fun x : Region.PhasedFilling A => (w.gluePhasedFilling x F).cls) := by
  constructor
  · intro r s x y z h u v; exact (Region.PhasedFilling.respects _).linearCombination (F := w.gluePhasedFilling x F) (G := w.gluePhasedFilling y F) (K := w.gluePhasedFilling z F) (w.linearCombinationLeft F.underlying h) (w.gluePhasedFilling_agreesOnPhase u (_root_.refl F)) (w.gluePhasedFilling_agreesOnPhase v (_root_.refl F))
  · intro x y p t; exact (Region.PhasedFilling.respects _).swap (F := w.gluePhasedFilling x F) (G := w.gluePhasedFilling y F) (w.swapLeft F.underlying p) (w.gluePhasedFilling_agreesOnPhase t (_root_.refl F))
  · intro x y p t; exact (Region.PhasedFilling.respects _).reparametrization (F := w.gluePhasedFilling x F) (G := w.gluePhasedFilling y F) (w.reparametrization p (.refl _)) (w.gluePhasedFilling_agreesOnPhase t (_root_.refl F))
  · intro x y p t; exact (Region.PhasedFilling.respects _).plug (F := w.gluePhasedFilling x F) (G := w.gluePhasedFilling y F) (w.substituteLeft F.underlying p) (w.gluePhasedFilling_agreesOnPhase t (_root_.refl F))
  · intro x m h; let t := h.mono w.left_free_subset
    obtain ⟨p, q⟩ := w.push_gluePhasedFilling_left (p := x) (q := F) m h.within t.within; exact ((Region.PhasedFilling.respects _).move (w.gluePhasedFilling x F) m t).trans ((Region.PhasedFilling.respects _).reparametrization p q)
  intro x y p; exact (Region.PhasedFilling.respects _).phaseChange (w.gluePhasedFilling_phaseChange p (trivialPhaseChange F)).some

lemma respects_right (F : Region.PhasedFilling A) :
    Respects (fun x : Region.PhasedFilling B => (w.gluePhasedFilling F x).cls) := by
  constructor
  · intro r s x y z h u v; exact (Region.PhasedFilling.respects _).linearCombination (F := w.gluePhasedFilling F x) (G := w.gluePhasedFilling F y) (K := w.gluePhasedFilling F z) (w.linearCombinationRight F.underlying h) (w.gluePhasedFilling_agreesOnPhase (_root_.refl F) u) (w.gluePhasedFilling_agreesOnPhase (_root_.refl F) v)
  · intro x y p t; exact (Region.PhasedFilling.respects _).swap (F := w.gluePhasedFilling F x) (G := w.gluePhasedFilling F y) (w.swapRight F.underlying p) (w.gluePhasedFilling_agreesOnPhase (_root_.refl F) t)
  · intro x y p t; exact (Region.PhasedFilling.respects _).reparametrization (F := w.gluePhasedFilling F x) (G := w.gluePhasedFilling F y) (w.reparametrization (.refl _) p) (w.gluePhasedFilling_agreesOnPhase (_root_.refl F) t)
  · intro x y p t; exact (Region.PhasedFilling.respects _).plug (F := w.gluePhasedFilling F x) (G := w.gluePhasedFilling F y) (w.substituteRight F.underlying p) (w.gluePhasedFilling_agreesOnPhase (_root_.refl F) t)
  · intro x m h; let t := h.mono w.right_free_subset
    obtain ⟨p, q⟩ := w.push_gluePhasedFilling_right (p := F) (q := x) m h.within t.within; exact ((Region.PhasedFilling.respects _).move (w.gluePhasedFilling F x) m t).trans ((Region.PhasedFilling.respects _).reparametrization p q)
  intro x y p; exact (Region.PhasedFilling.respects _).phaseChange (w.gluePhasedFilling_phaseChange (trivialPhaseChange F) p).some

def sew : Region.PhasedModule A →ₗ[ℂ] Region.PhasedModule B →ₗ[ℂ] Region.PhasedModule C :=
  Region.PhasedModule.lift₂ (g := fun a b => (w.gluePhasedFilling a b).cls) (w.respects_right ·)
    (w.respects_left ·)

@[simp] lemma sew_cls (p : Region.PhasedFilling A) (q : Region.PhasedFilling B) :
    w.sew p.cls q.cls = (w.gluePhasedFilling p q).cls :=
  PhasedModule.lift₂_generator _ _ p q

end

end OAI.Geometry.Skein.Sector.Region.Gluing
