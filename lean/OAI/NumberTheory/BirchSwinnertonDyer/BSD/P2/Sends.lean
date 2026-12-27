module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag

/-!
# Transfer of tests

For use in the various preservation and reflection arguments. `SendsBounds`
transfers amplitude tests (lower and upper bounds at all twists on all slots),
`Sends` adds guardedness transfer (guards on slots with nonnegative cohomology).
In particular the latter transfers the frame axioms.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

section

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

structure SendsBounds (R : ChDiagram T C) (S : ChDiagram T D) : Prop where
  ge {ps d n} : ((KSlot R ps).obj d).IsGE n → ((KSlot S ps).obj d).IsGE n
  le {ps d n} : ((KSlot R ps).obj d).IsLE n → ((KSlot S ps).obj d).IsLE n

structure Sends (R : ChDiagram T C) (S : ChDiagram T D) : Prop
    extends SendsBounds R S where
  guarded {ps g} : Guarded R ps g → Guarded S ps g

variable {R R' : ChDiagram T C} {S : ChDiagram T D}
variable {E : Type*} [Category* E] [Abelian E] {U : ChDiagram T E}

lemma SendsBounds.trans (e : SendsBounds R S) (e' : SendsBounds S U) : SendsBounds R U :=
  ⟨fun h => e'.ge (e.ge h), fun h => e'.le (e.le h)⟩

lemma Sends.trans (e : Sends R S) (e' : Sends S U) : Sends R U :=
  ⟨e.toSendsBounds.trans e'.toSendsBounds, fun h => e'.guarded (e.guarded h)⟩

lemma Sends.rel (e : DQRel R R') : Sends R R' where
  ge := (((KSlot.dqrel e _).app _).isGE _).mp
  le := (((KSlot.dqrel e _).app _).isLE _).mp
  guarded h := h.rel e

lemma Sends.iso (e : R ≅ R') : Sends R R' := .rel (.iso e)

namespace SendsBounds

variable (e : SendsBounds R S)
variable {ps : List (Cut T)} {d : T} {n : ℤ}
include e

lemma slot_inZero (h : InZero ((KSlot R ps).obj d)) : InZero ((KSlot S ps).obj d) :=
  ⟨e.ge h.1,e.le h.2⟩

lemma isGE (h : (R.obj d).IsGE n) : (S.obj d).IsGE n := by
  have := e.ge (CochainComplex.isGE_of_iso ((KSlot.nil R).symm.app d) n)
  exact CochainComplex.isGE_of_iso ((KSlot.nil S).app d) n

lemma isLE (h : (R.obj d).IsLE n) : (S.obj d).IsLE n := by
  have := e.le (CochainComplex.isLE_of_iso ((KSlot.nil R).symm.app d) n)
  exact CochainComplex.isLE_of_iso ((KSlot.nil S).app d) n

lemma inZero (h : InZero (R.obj d)) : InZero (S.obj d) := ⟨e.isGE h.1,e.isLE h.2⟩

lemma acyclic (h : (R.obj d).Acyclic) : (S.obj d).Acyclic :=
  fun i => (CochainComplex.isGE_iff _ (i+1)).mp
    (e.isGE ((CochainComplex.isGE_iff _ _).mpr (fun j _ => h j))) _ (by omega)
lemma slot (qs : List (Cut T)) : SendsBounds (KSlot R qs) (KSlot S qs) where
  ge {ps t i} h := by
    have := e.ge (CochainComplex.isGE_of_iso ((KSlot.append R ps qs).symm.app t) i)
    exact CochainComplex.isGE_of_iso ((KSlot.append S ps qs).app t) i
  le {ps t i} h := by
    have := e.le (CochainComplex.isLE_of_iso ((KSlot.append R ps qs).symm.app t) i)
    exact CochainComplex.isLE_of_iso ((KSlot.append S ps qs).app t) i

lemma slotAcyclic (h : SlotAcyclic R ps) : SlotAcyclic S ps :=
  fun t => (e.slot _).acyclic (h t)

lemma nonneg (h : SlotNonneg R ps) : SlotNonneg S ps := fun t => e.ge (h t)

lemma clean (h : Clean R ps) : Clean S ps := fun _ hp => e.nonneg (h _ hp)

variable {I : Type*}

lemma recovers [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
    {r : RayData I W T} (h : r.Recovers R) : r.Recovers S :=
  fun _ _ _ => e.slotAcyclic (h _ _ _)

variable [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable {r : RayData I W T}

lemma high (h : r.ConcentratedHigh R) : r.ConcentratedHigh S :=
  h.mono (fun _ => e.inZero)

lemma sound (h : r.Sound R) : r.Sound S := ⟨e.recovers h.recovers,e.high h.high⟩

end SendsBounds

lemma SendsBounds.with_guard (e : SendsBounds R S)
    (h : ∀ {ps g}, Guarded R ps g → IsGuard S ps g) : Sends R S :=
  ⟨e,fun h' => ⟨e.nonneg h'.nonneg,h h'⟩⟩

lemma Sends.guard (e : Sends R S) {ps g} (h : Guarded R ps g) : IsGuard S ps g :=
  (e.guarded h).guard

lemma Sends.slot (e : Sends R S) (qs : List (Cut T)) : Sends (KSlot R qs) (KSlot S qs) := by
  refine (e.toSendsBounds.slot qs).with_guard ?_
  intro ps g h
  refine IsGuard.of_slot_rel (e.guard ?_) (.iso (KSlot.append S ps qs))
  refine ⟨fun t => ?_,h.guard.of_slot_rel (.iso (KSlot.append R ps qs).symm)⟩
  have := h.nonneg t
  exact CochainComplex.isGE_of_iso ((KSlot.append R ps qs).symm.app t) _

end


variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]

namespace SendsBounds

lemma inertia [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {R : ChDiagram (Twist I P S) C} {U : ChDiagram (Twist I P S) D}
    {lo hi : I → W} (e : SendsBounds R U) (h : Inertia lo hi R) : Inertia lo hi U where
  lower hw := e.isGE (h.lower hw)
  upper hw := e.isLE (h.upper hw)

lemma expected [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    {R : ChDiagram (Twist I P S) C} {U : ChDiagram (Twist I P S) D}
    (e : SendsBounds R U) {ps} (h : Expected R ps) : Expected U ps where
  ge d := e.ge (h.ge d)
  le d := e.le (h.le d)

lemma chinese [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    {R : ChDiagram (Twist I P S) C} {U : ChDiagram (Twist I P S) D}
    (e : SendsBounds R U) (h : Chinese R) : Chinese U :=
  fun _ _ _ hp => e.slotAcyclic (h _ hp)

end SendsBounds

variable [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {R : ChDiagram (Twist I P S) C} {U : ChDiagram (Twist I P S) D}
variable {lo hi : I → W} {G : Rules (Twist I P S)}

namespace SendsBounds

variable (e : SendsBounds R U)
include e

lemma frame_of_guard (h : IsFrame lo hi G R)
    (hg : ∀ {p q g}, G p q g → IsGuard U [p,q] g) : IsFrame lo hi G U where
  toInertia := e.inertia h.toInertia
  cr := e.chinese h.cr
  single t := e.expected (h.single t)
  contact t := e.expected (h.contact t)
  pair t := e.expected (h.pair t)
  guard := hg

end SendsBounds

lemma Sends.frame (e : Sends R U) (h : IsFrame lo hi G R) : IsFrame lo hi G U :=
  e.frame_of_guard h (fun t => e.guard (h.guarded t))

end BSD.P2

namespace BSD.P2
open SharedCat HomologicalComplex
attribute [local instance] Abelian.hasFiniteBiproducts

variable {α : Type*} {C : α → Type*} [∀ a, Category* (C a)] [∀ a, Abelian (C a)]
variable {D : Type*} [Category* D] [Abelian D]

section

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

/-- Joint detection of vanishing in slot cohomology. -/
@[expose] def SlotDetects (R : ∀ a, ChDiagram T (C a)) (S : ChDiagram T D) : Prop :=
  ∀ ps n ⦃x y⦄ (f : x ⟶ y), (∀ a, (cohom (KSlot (R a) ps) n).map f = 0) →
    (cohom (KSlot S ps) n).map f = 0

namespace SlotDetects

variable {R : ∀ a, ChDiagram T (C a)} {S : ChDiagram T D}
variable (e : SlotDetects R S) {ps : List (Cut T)} {d : T} {n : ℤ}
include e

lemma guard {g} (h : ∀ a, IsGuard (R a) ps g) : IsGuard S ps g :=
  fun _ _ => e _ _ _ (fun a => h a _ _)

lemma exactAt (h : ∀ a, ((KSlot (R a) ps).obj d).ExactAt n) :
    ((KSlot S ps).obj d).ExactAt n := by
  rw [exactAt_iff_isZero_homology,IsZero.iff_id_eq_zero]
  exact ((cohom (KSlot S ps) n).map_id d).symm.trans
    (e ps n (𝟙 d) (fun a => (h a).isZero_homology.eq_of_src _ _))

lemma ge (h : ∀ a, ((KSlot (R a) ps).obj d).IsGE n) : ((KSlot S ps).obj d).IsGE n := by
  simp only [CochainComplex.isGE_iff] at *

  exact fun _ hi => e.exactAt (fun a => h a _ hi)

lemma le (h : ∀ a, ((KSlot (R a) ps).obj d).IsLE n) : ((KSlot S ps).obj d).IsLE n := by
  simp only [CochainComplex.isLE_iff] at *
  exact fun _ hi => e.exactAt (fun a => h a _ hi)

lemma isGE (h : ∀ a, ((R a).obj d).IsGE n) : (S.obj d).IsGE n := by
  have := e.ge (fun a => have := h a; CochainComplex.isGE_of_iso ((KSlot.nil _).symm.app d) n)
  exact CochainComplex.isGE_of_iso ((KSlot.nil _).app d) n

lemma isLE (h : ∀ a, ((R a).obj d).IsLE n) : (S.obj d).IsLE n := by
  have := e.le (fun a => have := h a; CochainComplex.isLE_of_iso ((KSlot.nil _).symm.app d) n)
  exact CochainComplex.isLE_of_iso ((KSlot.nil _).app d) n

lemma slotAcyclic (h : ∀ a, SlotAcyclic (R a) ps) : SlotAcyclic S ps :=
  fun _ _ => e.exactAt (fun a => h a _ _)

lemma nonneg (h : ∀ a, SlotNonneg (R a) ps) : SlotNonneg S ps :=
  fun _ => e.ge (fun a => h a _)

lemma guarded {g} (h : ∀ a, Guarded (R a) ps g) : Guarded S ps g :=
  ⟨e.nonneg (fun a => (h a).nonneg),e.guard (fun a => (h a).guard)⟩

lemma sends {X : Type*} [Category* X] [Abelian X] {U : ChDiagram T X}
    (h : ∀ a, Sends U (R a)) : Sends U S where
  ge k := e.ge (fun a => (h a).ge k)

  le k := e.le (fun a => (h a).le k)
  guarded k := e.guarded (fun a => (h a).guarded k)

end SlotDetects

lemma Sends.of_zero {X : Type*} [Category* X] [Abelian X] {R : ChDiagram T X}
    {S : ChDiagram T D}
    (h : ∀ ps n ⦃x y⦄ (f : x ⟶ y), (cohom (KSlot R ps) n).map f = 0 →
      (cohom (KSlot S ps) n).map f = 0) :
    Sends R S :=
  have e : SlotDetects (fun _ : Unit => R) S :=
    fun _ _ _ _ _ hh => h _ _ _ (hh ())
  e.sends (fun _ => .iso (.refl _))

end

namespace SlotDetects


variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]

lemma expected [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    {R : ∀ a, ChDiagram (Twist I P S) (C a)} {U : ChDiagram (Twist I P S) D}
    (e : SlotDetects R U) {ps} (h : ∀ a, Expected (R a) ps) : Expected U ps where
  ge _ := e.ge (fun a => (h a).ge _)
  le _ := e.le (fun a => (h a).le _)

lemma chinese [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    {R : ∀ a, ChDiagram (Twist I P S) (C a)} {U : ChDiagram (Twist I P S) D}
    (e : SlotDetects R U) (h : ∀ a, Chinese (R a)) : Chinese U :=
  fun _ _ _ hp => e.slotAcyclic (fun a => h a _ hp)

lemma inertia [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {R : ∀ a, ChDiagram (Twist I P S) (C a)} {U : ChDiagram (Twist I P S) D}
    {lo hi : I → W} (e : SlotDetects R U) (h : ∀ a, Inertia lo hi (R a)) : Inertia lo hi U where
  lower hw := e.isGE (fun a => (h a).lower hw)
  upper hw := e.isLE (fun a => (h a).upper hw)

variable [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {R : ∀ a, ChDiagram (Twist I P S) (C a)} {U : ChDiagram (Twist I P S) D}
variable {lo hi : I → W} {G : Rules (Twist I P S)}
variable (e : SlotDetects R U)
include e

lemma frame (h : ∀ a, IsFrame lo hi G (R a)) : IsFrame lo hi G U where
  toInertia := e.inertia (fun a => (h a).toInertia)
  cr := e.chinese (fun a => (h a).cr)
  single t := e.expected (fun a => (h a).single t)
  contact t := e.expected (fun a => (h a).contact t)
  pair t := e.expected (fun a => (h a).pair t)
  guard t := e.guard (fun a => (h a).guard t)

end SlotDetects

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
