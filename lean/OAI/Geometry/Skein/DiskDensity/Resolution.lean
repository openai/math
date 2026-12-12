import OAI.CategoryTheory.DG.SimplexTest
import OAI.Geometry.Skein.DiskDensity.Straightening
import OAI.Geometry.Skein.DiskDensity.Subdivision
import OAI.Topology.PrismDescent.Deformations

/-!
Monotone flags of admissible layouts resolve placement families by tightening and rescaling.
-/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder
open _root_.CategoryTheory Functor Opposite
open OAI.Topology.PrismDescent OAI.CategoryTheory.DG

variable {ι : Type} {hue : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
  {P Q : Topology.Prism}
  {D : Type} {s : Slots hue ι} {e : Cylinder.Boundary hue Y} {X : D →
      Manifold.Collars.OrientedManifold 2}

structure Admissibility (s : Slots hue ι) (e : Cylinder.Boundary hue Y)
    (X : D → Manifold.Collars.OrientedManifold 2) where
  has {P : Topology.Prism} : DiskDensity.PlacementFamily s P (fun _ => e) → Prop
  uses {P : Topology.Prism} : Layout P X Y → DiskDensity.PlacementFamily s P (fun _ => e) → Prop
  has_pull {P Q : Topology.Prism} {f} : has f → ∀ u : Q ⟶ P, has (f.pull u)
  uses_pull {P Q : Topology.Prism} {a f} : uses a f → ∀ u : Q ⟶ P, uses (a.pull u) (f.pull u)

variable {S R : Admissibility s e X} {n : ℕ} {C : SlotContractions s}
  {f : DiskDensity.PlacementFamily s P (fun _ => e)} {a : Layout P X Y}

structure LayoutFlag (S : Admissibility s e X) (n : ℕ) (P : Topology.Prism) where
  placementFamily : DiskDensity.PlacementFamily s P (fun _ => e)
  grid : Fin n → Layout P X Y
  mono : Monotone grid
  has : S.has placementFamily
  uses (i : Fin n) : S.uses (grid i) placementFamily

namespace LayoutFlag

lemma ext {x y : LayoutFlag S n P} (h : x.placementFamily = y.placementFamily)
    (g : ∀ i, x.grid i = y.grid i) : x = y := by
  cases x; cases y; congr
  exact funext g

lemma ext_zero {x y : LayoutFlag S 0 P} (h : x.placementFamily = y.placementFamily) : x = y :=
  ext h (fun i => i.elim0)

def zero (h : S.has f) : LayoutFlag S 0 P :=
  ⟨f, Fin.elim0, fun {i} => i.elim0, h, fun i => i.elim0⟩

def one (h : S.has f) (k : S.uses a f) : LayoutFlag S 1 P :=
  ⟨f, fun _ => a, monotone_const, h, fun _ => k⟩

variable (x : LayoutFlag S n P)

def label (i : Fin n) : LayoutFlag S 1 P := one x.has (x.uses i)

def pull (u : Q ⟶ P) : LayoutFlag S n Q where
  placementFamily := x.placementFamily.pull u
  grid i := (x.grid i).pull u
  mono := (Layout.pull_mono u).comp x.mono
  has := S.has_pull x.has u
  uses i := S.uses_pull (x.uses i) u

lemma pull_id : x.pull (𝟙 P) = x :=
  ext rfl (fun _ => Layout.pull_id _)

lemma pull_comp {T : Topology.Prism} (u : Q ⟶ P) (v : T ⟶ Q) :
    (x.pull u).pull v = x.pull (v ≫ u) :=
  ext rfl (fun _ => Layout.pull_comp ..)

def reindex {m : ℕ} (g : Fin m →o Fin n) : LayoutFlag S m P :=
  ⟨x.placementFamily, fun i => x.grid (g i), x.mono.comp g.monotone, x.has, fun _ => x.uses _⟩

end LayoutFlag

namespace Admissibility

variable (S)

def flagsOfLength (n : ℕ) : Plots where
  obj P := LayoutFlag S n P.unop
  map u := ↾fun x => x.pull u.unop
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => x.pull_id
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x => (x.pull_comp _ _).symm

def flags : Shape ⥤ Type where
  obj J := LayoutFlag S (J.1.unop.len+1) J.2.unop
  map u := ↾fun x => (x.pull u.2.unop).reindex u.1.unop.toOrderHom
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => x.pull_id
  map_comp u v := ConcreteCategory.hom_ext _ _ fun x =>
    by
      apply LayoutFlag.ext
      · rfl
      · intro i
        exact ((x.grid (u.1.unop (v.1.unop i))).pull_comp u.2.unop v.2.unop).symm

def aug : S.flags ⟶ base ⋙ S.flagsOfLength 0 where
  app J := ↾fun x => LayoutFlag.zero x.has
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x =>
    by apply LayoutFlag.ext_zero; rfl

def Resolving := DiscreteHocolimEquiv base S.aug

/-! Resolution via the local refinement criterion. -/

def file : LabelSystem (S.flagsOfLength 0) where
  labels := S.flagsOfLength 1
  «over» := {
    app := fun _ => ↾fun x => LayoutFlag.zero x.has
    naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => by apply LayoutFlag.ext_zero; rfl
  }
  rel x y := x.placementFamily = y.placementFamily ∧ x.grid 0 ≤ y.grid 0
  refl x := ⟨rfl, le_rfl⟩
  trans h k := ⟨h.1.trans k.1, h.2.trans k.2⟩

  same h := LayoutFlag.ext_zero h.1
  mono u _ _ h := ⟨congrArg (PlacementFamily.pull · u) h.1, Layout.pull_mono u h.2⟩

def listLabels : S.flags ⟶ S.file.flags where
  app _ := ↾fun x =>
    ⟨fun i => x.label i, fun _ _ h => ⟨rfl, x.mono h⟩⟩
  naturality _ _ _ := rfl

lemma iso_listLabels : IsIso S.listLabels := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun J =>
    (isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · intro x y h
    have agree (i) : x.label i = y.label i :=
      congrFun (congrArg Subtype.val h) i
    exact LayoutFlag.ext (congrArg (LayoutFlag.placementFamily (n := 1)) (agree 0))
      (fun i => congrArg (fun z => z.grid 0) (agree i))
  · intro x
    let L : Fin (J.1.unop.len+1) → LayoutFlag S 1 J.2.unop := x.val
    have same (i) : (L 0).placementFamily = (L i).placementFamily := (x.prop _ _ (Fin.zero_le i)).1
    exact ⟨⟨_, fun i => (L i).grid 0, fun _ _ le => (x.prop _ _ le).2, (L 0).has,
      fun i => by rw [same i]; exact (L i).uses 0⟩,
      Subtype.ext (funext fun i => LayoutFlag.ext (same i)
        (fun j => by rw [Subsingleton.elim j 0]; rfl))⟩

lemma resolving_of_local [Descent] (h : S.file.dual.Local) : S.Resolving := by
  have := S.iso_listLabels
  have e : S.aug = S.listLabels ≫ S.file.aug := rfl
  unfold Resolving
  rw [e, DiscreteHocolimEquiv.pre_iff (Resolves.iso S.listLabels)]
  exact Descent.coflags S.file h

structure Sub (R : Admissibility s e X) : Prop where
  has {P : Topology.Prism} {f : DiskDensity.PlacementFamily s P (fun _ => e)} : S.has f → R.has f
  uses {P : Topology.Prism} {a : Layout P X Y} {f} : S.uses a f → R.uses a f

structure Admissible (f : DiskDensity.PlacementFamily s P (fun _ => e)) (a : Fin n → Layout P X Y) :
    Prop where
  has : S.has f
  uses (i) : S.uses (a i) f

variable {S}

lemma admissible (x : LayoutFlag S n P) : S.Admissible x.placementFamily x.grid := ⟨x.has, x.uses⟩

namespace Sub

variable (d : S.Sub R)

def incl (x : LayoutFlag S n P) : LayoutFlag R n P :=
  ⟨x.placementFamily, x.grid, x.mono, d.has x.has, fun i => d.uses (x.uses i)⟩

lemma injective : Injective (d.incl (n := n) (P := P)) :=
  fun _ _ h => LayoutFlag.ext
    (congrArg (LayoutFlag.placementFamily (S := R)) h)
    (fun i => congrFun (congrArg (LayoutFlag.grid (S := R)) h) i)

lemma image_iff (x : LayoutFlag R n P) :
    x ∈ range d.incl ↔ S.Admissible x.placementFamily x.grid :=
  ⟨by rintro ⟨x,rfl⟩; exact admissible x,
    fun h => ⟨⟨_, _, x.mono, h.has, h.uses⟩, rfl⟩⟩

def flagsOfLength (n : ℕ) : S.flagsOfLength n ⟶ R.flagsOfLength n where
  app _ := ↾d.incl
  naturality _ _ _ := rfl

def flags : S.flags ⟶ R.flags where
  app _ := ↾d.incl
  naturality _ _ _ := rfl

lemma hasLift (x : LayoutFlag R n P) :
    InImage (d.flagsOfLength n) P x ↔ S.Admissible x.placementFamily x.grid :=
  d.image_iff x

lemma transfer (zero : Resolves (d.flagsOfLength 0)) (pos : Resolves d.flags) :
    S.Resolving ↔ R.Resolving := by
  have comm : S.aug ≫ whiskerLeft base (d.flagsOfLength 0) = d.flags ≫ R.aug := rfl
  unfold Resolving
  rw [← DiscreteHocolimEquiv.post_iff zero, comm, DiscreteHocolimEquiv.pre_iff pos]

lemma resolves_zero
    (back : ∀ {P : Topology.Prism} {f : DiskDensity.PlacementFamily s P (fun _ => e)},
        R.has f → S.has f) :
    Resolves (d.flagsOfLength 0) := by
  have : IsIso (d.flagsOfLength 0) := (NatTrans.isIso_iff_isIso_app _).mpr fun _ =>
    (isIso_iff_bijective _).mpr ⟨d.injective, fun x =>
      (d.image_iff _).mpr ⟨back x.has, fun i => i.elim0⟩⟩
  exact Resolves.iso _

def WeakEquiv := ∀ n, Resolves (d.flagsOfLength n)

variable {d}

lemma WeakEquiv.transfer (h : d.WeakEquiv) : S.Resolving ↔ R.Resolving :=
  d.transfer (h 0) (Resolves.rows _ fun J => h (J.unop.len+1))

end Sub

variable [Finite ι]

structure Rescaling (S : Admissibility s e X) (C : SlotContractions s) : Prop where
  has {P : Topology.Prism} {f : DiskDensity.PlacementFamily s P (fun _ => e)} : S.has f → S.has (f.contract C)
  uses {P : Topology.Prism} {a : Layout P X Y} {f} :
    S.uses a f → S.uses a (f.contract C)

namespace Rescaling

variable (c : S.Rescaling C)

def turn (x : LayoutFlag S n P) : LayoutFlag S n P :=
  ⟨x.placementFamily.contract C, x.grid, x.mono, c.has x.has, fun i => c.uses (x.uses i)⟩

lemma turn_placementFamily (x : LayoutFlag S n P) (k : ℕ) :
    (c.turn^[k] x).placementFamily = x.placementFamily.iterate C k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', PlacementFamily.iterate_succ, ← ih]
    rfl

lemma turn_grid (x : LayoutFlag S n P) (k : ℕ) :
    (c.turn^[k] x).grid = x.grid := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih

def flagsOfLength (n : ℕ) : S.flagsOfLength n ⟶ S.flagsOfLength n where
  app _ := ↾c.turn
  naturality _ _ _ := rfl

def flags : S.flags ⟶ S.flags where
  app _ := ↾c.turn
  naturality _ _ _ := rfl

lemma resolves_flags (r : S.Resolving) (z : Resolves (c.flagsOfLength 0)) :
    Resolves c.flags := by
  refine (DiscreteHocolimEquiv.before_iff r (𝟭 _) c.flags).mp ?_
  have comm : c.flags ≫ S.aug = S.aug ≫ whiskerLeft base (c.flagsOfLength 0) := rfl
  change DiscreteHocolimEquiv base (c.flags ≫ S.aug)
  rw [comm]
  exact (DiscreteHocolimEquiv.post_iff z).mpr r

def WeakEquiv := ∀ n, Resolves (c.flagsOfLength n)

variable {c}

lemma WeakEquiv.flags (h : c.WeakEquiv) : Resolves c.flags :=
  Resolves.rows _ fun J => h (J.unop.len+1)

end Rescaling

namespace Sub

variable {d : S.Sub R}

lemma turn_iff (h : Resolves (d.flagsOfLength n)) (b : S.Rescaling C) (c : R.Rescaling C) :
    Resolves (b.flagsOfLength n) ↔ Resolves (c.flagsOfLength n) := by
  have comm : b.flagsOfLength n ≫ d.flagsOfLength n = d.flagsOfLength n ≫ c.flagsOfLength n := rfl
  rw [← h.before_iff (b.flagsOfLength n), comm]
  exact h.then_iff (c.flagsOfLength n)

lemma WeakEquiv.turn_iff (h : d.WeakEquiv) (b : S.Rescaling C) (c : R.Rescaling C) :
    b.WeakEquiv ↔ c.WeakEquiv :=
  forall_congr' fun n => Sub.turn_iff (h n) b c

/-- Eventual comparison by interleaving. -/
lemma interleave (zero : Resolves (d.flagsOfLength 0)) {b : S.Rescaling C} (we : b.WeakEquiv)
    (c : R.Rescaling C) (r : R.Resolving)
    (reach : ∀ {P : Topology.Prism} {n} (x : LayoutFlag R n P),
      ∃ k, S.Admissible (x.placementFamily.iterate C k) x.grid) : S.Resolving := by
  refine (d.transfer zero (Resolves.interleave homotopyFinal_prism_pair _
    we.flags (c.resolves_flags r ((turn_iff zero b c).mp (we 0)))
    rfl (fun _ => d.injective) ?_)).mpr r
  intro J x
  obtain ⟨k, hk⟩ := reach x
  refine ⟨k, (d.image_iff (c.turn^[k] x)).mpr ?_⟩
  rw [Rescaling.turn_placementFamily, Rescaling.turn_grid]
  exact hk

end Sub

end Admissibility

end

end OAI.Geometry.Skein.DiskDensity

/-! Resolution theorem for stationary output and slots. -/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder
open _root_.CategoryTheory Functor Opposite
open OAI.Topology.PrismDescent OAI.CategoryTheory.DG

variable {ι : Type} {hue : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
  {P Q : Topology.Prism}
  {D : Type} {s : Slots hue ι} {e : Cylinder.Boundary hue Y} {X : D →
      Manifold.Collars.OrientedManifold 2}

variable {S R : Admissibility s e X} {n : ℕ} {C : SlotContractions s}
  {f : DiskDensity.PlacementFamily s P (fun _ => e)} {a : Layout P X Y}

lemma Layout.pull_time (a : Layout P X Y) (t : Topology.Prism.interval) :
    (a.pull (fst P)).pull (atTime P t) = a :=
  (a.pull_comp _ _).trans (a.pull_id)

namespace LayoutFlag

variable (x : LayoutFlag R n P)

def HomotopyOK (g : DiskDensity.PlacementFamily s (cyl P) (fun _ => e)) :=
  R.Admissible g (x.pull (fst P)).grid

def homotopy {g} (h : x.HomotopyOK g) : LayoutFlag R n (cyl P) :=
  ⟨g, _, (x.pull (fst P)).mono, h.has, h.uses⟩

lemma homotopy_natural {g} (h : x.HomotopyOK g) (u : Q ⟶ P) (y : LayoutFlag R n Q)
    (e : x.pull u = y) {k} (j : y.HomotopyOK k) (p : g.pull (cylMap u) = k) :
    (x.homotopy h).pull (cylMap u) = y.homotopy j := by
  subst y
  apply ext
  · exact p
  · intro i
    exact ((x.grid i).pull_comp (fst P) (cylMap u)).trans
      ((x.grid i).pull_comp u (fst Q)).symm

lemma homotopy_time {g} (h : x.HomotopyOK g) (t : Topology.Prism.interval) :
    ((x.homotopy h).pull (atTime P t)).grid = x.grid :=
  funext fun i => (x.grid i).pull_time t

end LayoutFlag

namespace Admissibility

structure Tighter (S : Admissibility s e X) (x : LayoutFlag R n P)
    (g : DiskDensity.PlacementFamily s (cyl P) (fun _ => e)) : Prop where
  runs : x.HomotopyOK g
  start : g.pull (atTime P 0) = x.placementFamily
  finish : S.Admissible (g.pull (atTime P 1)) x.grid
  keep : S.Admissible x.placementFamily x.grid → S.Admissible g (x.pull (fst P)).grid

lemma Sub.weakEquiv_tighter [Descent] (d : S.Sub R)
    (move : ∀ {n} {α : Type} [Finite α] (P : α → Topology.Prism) (x : ∀ i, LayoutFlag R n (P i)),
      ∃ g : ∀ i, DiskDensity.PlacementFamily s (cyl (P i)) (fun _ => e),
        (∀ i, Tighter S (x i) (g i)) ∧ ∀ i j (u : P j ⟶ P i),
          (x i).pull u = x j → (g i).pull (cylMap u) = g j) : d.WeakEquiv := by
  intro n
  refine Descent.shrinking _ (fun _ => d.injective) ?_
  intro α hα P x
  obtain ⟨g, h, k⟩ := move P x
  refine ⟨⟨Topology.Prism.interval, 0, 1, fun i => (x i).homotopy (h i).runs,
    fun i j u hj => LayoutFlag.homotopy_natural _ _ u _ hj _ (k j i u hj), ?_, ?_, ?_⟩⟩

  · intro i
    apply LayoutFlag.ext
    · exact (h i).start
    · exact congrFun ((x i).homotopy_time _ 0)
  · intro i
    refine (d.hasLift (((x i).homotopy (h i).runs).pull (atTime _ 1))).mpr ?_
    rw [LayoutFlag.homotopy_time]
    exact (h i).finish
  · intro i hi
    exact (d.hasLift _).mpr ((h i).keep ((d.hasLift _).mp hi))

section
variable (s e X)

def strict : Admissibility s e X where
  has _ := True
  uses := StrictlyCompatible
  has_pull _ _ := trivial
  uses_pull h u := h.pull u

def uniformlyRigid : Admissibility s e X where
  has _ := True
  uses := UniformlyCompatible
  has_pull _ _ := trivial
  uses_pull h u := ⟨h.1.pull u, h.2.pull u⟩

end

variable [Finite ι]

section
variable (e X)

def finiteRigid (C : SlotContractions s) : Admissibility s e X where
  has := SliceFiniteIterates C
  uses := UniformlyCompatible
  has_pull h u := h.pull u
  uses_pull h u := ⟨h.1.pull u, h.2.pull u⟩

def finiteCompatible (C : SlotContractions s) : Admissibility s e X where
  has := SliceFiniteIterates C
  uses := Admits
  has_pull h u := h.pull u
  uses_pull h u := h.pull u

def eventualCompatible (C : SlotContractions s) : Admissibility s e X where
  has := SliceFiniteIterates C
  uses := Eventual C
  has_pull h u := h.pull u
  uses_pull h u := h.pull u

end

lemma rescaling_base : (strict s e X).Rescaling C :=
  ⟨fun _ => trivial, fun h => CompatibleExcept.turn C h⟩

lemma rescaling_uniformlyRigid : (uniformlyRigid s e X).Rescaling C :=
  ⟨fun _ => trivial, fun h => ⟨h.1.turn C, h.1.uniformSeparation_turn C⟩⟩

lemma rescaling_finiteRigid : (finiteRigid e X C).Rescaling C :=
  ⟨fun h => SliceFiniteIterates.iterate h 1, fun h => ⟨h.1.turn C, h.1.uniformSeparation_turn C⟩⟩

lemma rescaling_finiteCompatible : (finiteCompatible e X C).Rescaling C :=
  ⟨fun h => SliceFiniteIterates.iterate h 1, fun h => Admits.iterate C h 1⟩

lemma rescaling_eventualCompatible : (eventualCompatible e X C).Rescaling C :=
  ⟨fun h => SliceFiniteIterates.iterate h 1, fun h => (Eventual.iterate 1).mpr h⟩

omit [Finite ι] in
lemma uniformlyRigid_base : (uniformlyRigid s e X).Sub (strict s e X) :=
  ⟨fun _ => trivial, fun h => h.1⟩

lemma finiteRigid_uniformlyRigid : (finiteRigid e X C).Sub (uniformlyRigid s e X) :=
  ⟨fun _ => trivial, fun h => h⟩

lemma finiteRigid_finiteCompatible : (finiteRigid e X C).Sub (finiteCompatible e X C) :=
  ⟨fun h => h, fun h => ⟨h.1.weaken, h.2⟩⟩

lemma finiteCompatible_eventualCompatible :
    (finiteCompatible e X C).Sub (eventualCompatible e X C) :=
  ⟨fun h => h, fun h => Admits.eventual C h⟩

section

variable (C)

def stretch (f : DiskDensity.PlacementFamily s P (fun _ => e)) :=
  (f.pull (fst P)).rescale C (time P)

lemma pull_stretch (u : Q ⟶ P) : (stretch C f).pull (cylMap u) = stretch C (f.pull u) :=
  rfl

lemma tightened (x : LayoutFlag (strict s e X) n P) :
    Tighter (uniformlyRigid s e X) x (stretch C x.placementFamily) := by
  have ok (i) : StrictlyCompatible ((x.grid i).pull (fst P)) (stretch C x.placementFamily) :=
    ((CompatibleExcept.pull (x.uses i)) (fst P)).roll C (time P)
  exact ⟨⟨trivial, ok⟩, x.placementFamily.rescale_zero C, ⟨trivial, fun i =>
    ⟨CompatibleExcept.turn C (x.uses i), CompatibleExcept.uniformSeparation_turn C (x.uses i)⟩⟩,
    fun h => ⟨trivial, fun i => ⟨ok i,
      (PlacementFamily.closer_rescale _ C (time P)).uniformSeparation ((h.uses i).2.pull (fst P))⟩⟩⟩

include C in
lemma weakEquiv_uniformlyRigid_base [Descent] :
    (uniformlyRigid_base (s := s) (e := e) (X := X)).WeakEquiv :=
  uniformlyRigid_base.weakEquiv_tighter fun _ x =>
    ⟨fun i => stretch C (x i).placementFamily, fun i => tightened C (x i),
      fun _ _ u h => (pull_stretch C u).trans
        (congrArg (fun y => stretch C y.placementFamily) h)⟩

def longer : Topology.Prismᵒᵖ ⥤ Topology.Prismᵒᵖ where
  obj P := op (cyl P.unop)
  map u := (cylMap u.unop).op
  map_id _ := rfl
  map_comp _ _ := rfl

def endpoint (t : Topology.Prism.interval) : longer ⟶ 𝟭 _ where
  app _ := (atTime _ t).op
  naturality _ _ _ := rfl

variable (e X)

def longerHomotopy (n : ℕ) :
    (strict s e X).flagsOfLength n ⟶ longer ⋙ (strict s e X).flagsOfLength n where
  app _ := ↾fun x => x.homotopy (tightened C x).runs
  naturality _ _ u := ConcreteCategory.hom_ext _ _ fun x =>
    (x.homotopy_natural (tightened C _).runs u.unop _ rfl
      (tightened C _).runs (pull_stretch C _)).symm

lemma weakEquiv_rescaling_base : (rescaling_base (C := C) (e := e) (X := X)).WeakEquiv := by
  intro n
  let X₀ := (strict s e X).flagsOfLength n
  let h := longerHomotopy e X C n
  have h0 : h ≫ whiskerRight (endpoint 0) X₀ = 𝟙 X₀ := by
    apply NatTrans.ext
    funext P
    apply ConcreteCategory.hom_ext
    intro x
    apply LayoutFlag.ext
    · exact (tightened C x).start
    · exact congrFun (x.homotopy_time (tightened C _).runs 0)
  have h1 : h ≫ whiskerRight (endpoint 1) X₀ = (rescaling_base (C := C)).flagsOfLength n := by
    apply NatTrans.ext
    funext P
    apply ConcreteCategory.hom_ext
    intro x
    apply LayoutFlag.ext
    · rfl
    · exact congrFun (x.homotopy_time (tightened C _).runs 1)
  rw [← h1]
  refine (DiscreteHocolimEquiv.mate_iff (Y := X₀) _ h).mpr
    ((DiscreteHocolimEquiv.mate_iff (endpoint 0) h).mp ?_)
  rw [h0]
  exact Resolves.iso _

end

omit [Finite ι] in
lemma transportsFrame_natural {r t : VerticalHomotopy Y} {x : LayoutFlag R n P}
    {y : LayoutFlag R n Q}
    {g k} (h : Slides r x.placementFamily g) (j : Slides t y.placementFamily k)
    (u : Q ⟶ P) (hyp : x.pull u = y) (eq : r = t) :
    g.pull (cylMap u) = k := by
  subst y
  subst t
  exact (h.pull_cyl u).unique j

omit [Finite ι] in
lemma uniformlyCompatible_time (t : Topology.Prism.interval)
    {g : DiskDensity.PlacementFamily s (cyl P) (fun _ => e)}
    (h : UniformlyCompatible (a.pull (fst P)) g) :
    UniformlyCompatible a (g.pull (atTime P t)) := by
  rw [← a.pull_time t]
  exact ⟨h.1.pull _, h.2.pull _⟩

variable (e X C)

lemma weakEquiv_finiteRigid_uniformlyRigid [Descent] :
    (finiteRigid_uniformlyRigid (e := e) (X := X) (C := C)).WeakEquiv := by
  apply Sub.weakEquiv_tighter
  intro n α fin P x
  obtain ⟨r, hr, moves⟩ := shake C (fun i => (x i).placementFamily) (fun i => (x i).grid)
    (fun i => (x i).uses)
  choose g h k rigid using moves
  exact ⟨g, fun i => ⟨⟨trivial, rigid i⟩, Slides.zero (h i) hr,
    ⟨(k i).finish, fun j => uniformlyCompatible_time _ (rigid i j)⟩,
    fun hx => ⟨(k i).keep hx.has, rigid i⟩⟩,
    fun i j u hx => transportsFrame_natural (h i) (h j) u hx rfl⟩

lemma weakEquiv_finiteRigid_finiteCompatible [Descent] :
    (finiteRigid_finiteCompatible (e := e) (X := X) (C := C)).WeakEquiv := by
  apply Sub.weakEquiv_tighter
  intro n α fin P x
  obtain ⟨ε, hε, moves⟩ := widths_exists (eventually_all.mpr fun i =>
    soften C (x i).has (x i).grid (x i).uses)
  let τ (J) : Smoothing J ε := Classical.choice (Smoothing.exists J hε)
  choose g h k soft using fun i => moves i (τ _)
  refine ⟨g, fun i => ⟨⟨k i, fun j => (soft i j).admits⟩, Slides.zero (h i)
        (Smoothing.verticalHomotopy_zero _),
    ⟨(k i).pull _, fun j => (soft i j).finish⟩,
    fun hx => ⟨k i, fun j => (soft i j).keep (hx.uses j)⟩⟩,
    fun i j u hx => transportsFrame_natural (h i) (h j) u hx ?_⟩
  rw [← hx]

lemma weakEquiv_rescaling_finiteCompatible [Descent] :
    (rescaling_finiteCompatible (e := e) (X := X) (C := C)).WeakEquiv :=
  ((weakEquiv_finiteRigid_finiteCompatible e X C).turn_iff rescaling_finiteRigid _).mp <|
  ((weakEquiv_finiteRigid_uniformlyRigid e X C).turn_iff _ rescaling_uniformlyRigid).mpr <|
  ((weakEquiv_uniformlyRigid_base C).turn_iff _ rescaling_base).mpr (weakEquiv_rescaling_base e X C)

lemma resolving_eventualCompatible [Descent] (stock : CoversDisks X) :
    (eventualCompatible e X C).Resolving := by
  apply resolving_of_local
  intro P x l above p
  change LayoutFlag (eventualCompatible e X C) 0 P at x
  change List (LayoutFlag (eventualCompatible e X C) 1 P) at l
  have old (i) : (l.get i).placementFamily = x.placementFamily :=
    congrArg (LayoutFlag.placementFamily (n := 0)) (above _ (l.get_mem i))
  obtain ⟨U, hu, refineU⟩ :=
    local_refine stock (show SliceFiniteIterates C x.placementFamily from x.has)
    (fun i => (l.get i).grid 0)
    (fun i => by rw [← old i]; exact (l.get i).uses 0) p
  obtain ⟨V, iV, hV, pV⟩ := mem_nhds_iff.mp hu
  refine ⟨V, hV, pV, fun Q u sub => ?_⟩
  obtain ⟨b, hb, refines⟩ := refineU u fun q => iV (sub ⟨q, rfl⟩)
  refine ⟨LayoutFlag.one (x.pull u).has hb, ?_, fun a ha => ?_⟩
  · apply LayoutFlag.ext_zero
    rfl
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨congrArg (PlacementFamily.pull · u) (old i).symm, refines i⟩

lemma resolving_finiteCompatible [Descent] (stock : CoversDisks X) :
    (finiteCompatible e X C).Resolving := by
  refine Sub.interleave (finiteCompatible_eventualCompatible.resolves_zero (fun h => h))
    (weakEquiv_rescaling_finiteCompatible e X C) rescaling_eventualCompatible (resolving_eventualCompatible e X C stock) ?_

  intro P n x
  have old : ∀ i, Eventual C (x.grid i) x.placementFamily := x.uses
  obtain ⟨k, hk⟩ := (eventually_all.mpr old).exists
  exact ⟨k, SliceFiniteIterates.iterate x.has k, hk⟩

include C in
lemma resolving_base [Descent] (stock : CoversDisks X) :
    (strict s e X).Resolving :=
  (weakEquiv_uniformlyRigid_base C).transfer.mp <|
  (weakEquiv_finiteRigid_uniformlyRigid e X C).transfer.mp <|
  (weakEquiv_finiteRigid_finiteCompatible e X C).transfer.mpr
    (resolving_finiteCompatible e X C stock)

end Admissibility

variable (s e X)

def placementFamilies : Plots where
  obj P := DiskDensity.PlacementFamily s P.unop (fun _ => e)
  map u := ↾fun f => f.pull u.unop
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev flagsOfFamilies := (Admissibility.strict s e X).flags

def augment : flagsOfFamilies s e X ⟶ base ⋙ placementFamilies s e where
  app _ := ↾LayoutFlag.placementFamily
  naturality _ _ _ := rfl

/-- The flag resolution by `StrictlyCompatible` layouts. -/
theorem resolution [Finite ι] [Descent] (C : SlotContractions s) (stock : CoversDisks X) :
    DiscreteHocolimEquiv base (DiskDensity.augment s e X) := by
  let j : (Admissibility.strict s e X).flagsOfLength 0 ⟶ placementFamilies s e := {
    app := fun _ => ↾LayoutFlag.placementFamily
    naturality := fun _ _ _ => rfl
  }
  have : IsIso j := (NatTrans.isIso_iff_isIso_app j).mpr fun _ =>
    (isIso_iff_bijective _).mpr
      ⟨fun _ _ h => LayoutFlag.ext_zero h, fun y => ⟨LayoutFlag.zero (f := y) trivial, rfl⟩⟩
  have eq : DiskDensity.augment s e X = (Admissibility.strict s e X).aug ≫ whiskerLeft base j := rfl
  rw [eq, DiscreteHocolimEquiv.post_iff (Resolves.iso j)]
  exact Admissibility.resolving_base e X C stock

end

end OAI.Geometry.Skein.DiskDensity
