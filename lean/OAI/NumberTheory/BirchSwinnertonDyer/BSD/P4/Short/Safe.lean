module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sliced
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot

/-!
# Panel conditions testing geometry uniformly over frames
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Short
open P2 SharedCat Log

variable {α I : Type} {b : Budget α} [Finite I]

/-- An ordinary-twist or larger-twist slice environment, used to transfer simultaneous
geometric tests to both catalogs and sensors. The latter may have a larger twist type
(refined poles and leg twists). Each twist occurs in a frame slice. -/
structure Arena (b : Budget α) (I : Type) [Finite I] [LinearOrder I] where
  T : Type
  [addT : AddCommGroup T]
  [ordT : PartialOrder T]
  [lawT : IsOrderedAddMonoid T]
  W : Type
  [addW : AddCommGroup W]
  [ordW : PartialOrder W]
  [lawW : IsOrderedAddMonoid W]
  [dirW : IsDirectedOrder W]
  U : Type 1
  [catU : Category.{1} U]
  [abU : Abelian U]
  [colimU : HasColimitsOfShape (Cut W) U]
  [exactU : HasExactColimitsOfShape (Cut W) U]
  rays : RayData I W T
  X : Sh I T U
  sheaf : rays.IsSheaf X
  k : OTb b I →+o T
  sliced : Sliced k FrameRule (RΓ X)

variable [LinearOrder I]

namespace Arena
attribute [instance] addT ordT lawT addW ordW lawW dirW catU abU colimU exactU

variable (A : Arena b I)

abbrev slot (ps : List (Cut (OTb b I))) : Sh I A.T A.U :=
  QSlot A.X (ps.map (cutMap A.k))

end Arena

namespace Panel

variable {P Q U : Panel b I}
variable {p q g : Cut (OTb b I)} {V W : Set I}

/-- Universal slot regularity. -/
def Safe (P : Panel b I) :=
  ∀ (A : Arena b I), QSlot.Regular A.X (P.cuts.map (cutMap A.k))

/-- Universal vanishing of multiplication by a cut on a slot. -/
def Guard (P : Panel b I) (p : Cut (OTb b I)) :=
  ∀ (A : Arena b I), QSlot.Killed (A.slot P.cuts) (cutMap A.k p)

/-- The indicated axes have archimedean guards. -/
def Armed (P : Panel b I) (V : Set I) :=
  ∀ i ∈ V, ∃ s, P.Guard (archMark i s)

lemma safe_of_clean
    (h : ∀ {C : Type 1} [Category.{1} C] [Abelian C] {M : ChDiagram (OTb b I) C}
        {lo hi}, IsFrame lo hi FrameRule M → Clean M P.cuts) :
    P.Safe := by
  intro A
  apply A.sheaf.regular
  apply SliceCover.clean A.sliced
  rintro _ ⟨_,_,hf⟩
  exact h hf

lemma Safe.guard (h : P.Safe)
    (hg : ∀ {C : Type 1} [Category.{1} C] [Abelian C] {M : ChDiagram (OTb b I) C}
        {lo hi}, IsFrame lo hi FrameRule M → IsGuard M P.cuts g) :
    P.Guard g := by
  intro A
  apply A.sheaf.killed_qslot (h A)
  apply SliceCover.guard A.sliced
  rintro _ ⟨_,_,hf⟩
  exact hg hf

lemma Safe.subperm (h : P.Safe) (hp : Q.cuts.Subperm P.cuts) : Q.Safe :=
  fun A => (h A).subperm (by
    obtain ⟨_,hr,hl⟩ := hp
    exact ⟨_,hr.map _,hl.map _⟩)

lemma Safe.tail (h : (P.cons p).Safe) : P.Safe :=
  h.subperm (List.sublist_cons_self ..).subperm

lemma Guard.mono (h : P.Guard p) (hp : p ≤ q) : P.Guard q :=
  fun A => (h A).mono ((cutMap A.k).monotone' hp)

lemma guard_mem (hp : p ∈ P.cuts) : P.Guard p :=
  fun _ => QSlot.killed _ (List.mem_map_of_mem hp)

lemma Guard.weaken (h : P.Guard p) (hh : ∀ q ∈ P.cuts, Q.Guard q) : Q.Guard p := by
  intro A
  apply (h A).res
  intro q hq
  obtain ⟨q,hv,rfl⟩ := List.mem_map.mp hq
  exact hh q hv A

lemma Guard.subset (h : P.Guard p) (hp : P.cuts ⊆ Q.cuts) : Q.Guard p :=
  h.weaken fun _ hq => guard_mem (hp hq)

lemma Guard.cons (h : P.Guard p) (q) : (P.cons q).Guard p :=
  h.subset (List.subset_cons_of_subset _ (List.Subset.refl _))

lemma Armed.mono (h : P.Armed W) (hle : V ⊆ W) : P.Armed V :=
  fun _ hi => h _ (hle hi)

lemma Armed.subset (h : P.Armed W) (hp : P.cuts ⊆ Q.cuts) : Q.Armed W :=
  fun _ hi => (h _ hi).imp fun _ hg => hg.subset hp

lemma Armed.union (h : P.Armed V) (h' : P.Armed W) : P.Armed (V ∪ W) :=
  fun i hi => hi.elim (h i) (h' i)

@[simp] lemma armed_empty (P : Panel b I) : P.Armed ∅ :=
  fun _ hi => hi.elim

lemma Guard.armed {i : I} {s} (h : P.Guard (archMark i s)) : P.Armed {i} := by
  rintro _ rfl
  exact ⟨_,h⟩

@[simp] lemma safe_nil : (nil : Panel b I).Safe :=
  fun A => QSlot.regular_nil A.X

lemma safe_one (p : Cut (OTb b I)) : (ofList [p]).Safe :=
  fun A => A.sheaf.regular (A.sliced.clean_cut p)

lemma safe_contact (h : Contact p q) : (ofList [p,q]).Safe :=
  fun A => A.sheaf.regular (A.sliced.clean_contact h)

lemma safe_rule (h : FrameRule p q g) : (ofList [p,q]).Safe :=
  fun A => A.sheaf.regular (A.sliced.clean_guard h)

lemma guard_rule (h : FrameRule p q g) : (ofList [p,q]).Guard g :=
  fun A => A.sheaf.killed_qslot (safe_rule h A) (A.sliced.guarded h).guard

lemma safe_forest {E : Cut (Ctrl b.u Seam) → Prop}
    (hp : Pays (FrameRule : Rules (OTb b I)) E) (hf : Twist.EdgeForest E P.cuts) :
    P.Safe :=
  safe_of_clean fun h => h.forest_clean hp hf

lemma safe_cons_add :
    (P.cons (p+q)).Safe ↔ (P.cons p).Safe ∧ (P.cons q).Safe := by
  simp only [Safe, cuts_cons, List.map_cons, map_add, QSlot.regular_cons_add, forall_and]

end Panel
end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
