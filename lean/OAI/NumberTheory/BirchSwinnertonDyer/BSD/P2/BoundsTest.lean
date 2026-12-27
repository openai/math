module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SplitTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesSplit

/-!
# Testing slot bounds in a family

If we can detect split monics by monicity after realization, we can also
detect lower bounds; dually for upper bounds. This follows at once by using
a common finite model.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
universe h
variable {B : Type*} [Category.{h} B] [Preadditive B]
variable {B' : Type*} [Category* B'] [Preadditive B']
variable {C : Type*} [Category* C] [Abelian C]
variable {α : Type*} {D : α → Type*} [∀ a, Category* (D a)] [∀ a, Abelian (D a)]

section
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

/-- Family analogue of `SendsBounds`. -/
structure TestsBounds (A : ∀ a, ChDiagram T (D a)) (R : ChDiagram T C) : Prop where
  ge {ps d n} (h : ∀ a, ((KSlot (A a) ps).obj d).IsGE n) : ((KSlot R ps).obj d).IsGE n
  le {ps d n} (h : ∀ a, ((KSlot (A a) ps).obj d).IsLE n) : ((KSlot R ps).obj d).IsLE n

variable {R : ChDiagram T C} {A : ∀ a, ChDiagram T (D a)}

lemma SlotDetects.testsBounds (h : SlotDetects A R) : TestsBounds A R := ⟨h.ge,h.le⟩

namespace TestsBounds
variable (e : TestsBounds A R)
include e

lemma sends {E : Type*} [Category* E] [Abelian E] {S : ChDiagram T E}
    (h : ∀ a, SendsBounds S (A a)) : SendsBounds S R :=
  ⟨fun k => e.ge (fun a => (h a).ge k),
   fun k => e.le (fun a => (h a).le k)⟩


omit e in
lemma single {E : Type*} [Category* E] [Abelian E] {S : ChDiagram T E}
    (e : TestsBounds (fun _ : Unit => S) R) : SendsBounds S R :=
  e.sends (fun _ => (Sends.iso (Iso.refl S)).toSendsBounds)

variable {ps : List (Cut T)} {d : T} {n : ℤ}

lemma slot (qs : List (Cut T)) : TestsBounds (fun a => KSlot (A a) qs) (KSlot R qs) where
  ge {ps t i} h := by
    have := e.ge (fun a => have := h a; CochainComplex.isGE_of_iso
      ((KSlot.append _ ps qs).symm.app t) i)
    exact CochainComplex.isGE_of_iso ((KSlot.append _ ps qs).app t) i
  le {ps t i} h := by
    have := e.le (fun a => have := h a; CochainComplex.isLE_of_iso
      ((KSlot.append _ ps qs).symm.app t) i)
    exact CochainComplex.isLE_of_iso ((KSlot.append _ ps qs).app t) i

lemma isGE (h : ∀ a, ((A a).obj d).IsGE n) : (R.obj d).IsGE n := by
  have := e.ge (fun a => have := h a; CochainComplex.isGE_of_iso ((KSlot.nil _).symm.app d) n)
  exact CochainComplex.isGE_of_iso ((KSlot.nil _).app d) n

lemma isLE (h : ∀ a, ((A a).obj d).IsLE n) : (R.obj d).IsLE n := by
  have := e.le (fun a => have := h a; CochainComplex.isLE_of_iso ((KSlot.nil _).symm.app d) n)
  exact CochainComplex.isLE_of_iso ((KSlot.nil _).app d) n


lemma inZero (h : ∀ a, InZero ((A a).obj d)) : InZero (R.obj d) :=
  ⟨e.isGE (fun a => (h a).1),e.isLE (fun a => (h a).2)⟩

lemma acyclic (h : ∀ a, ((A a).obj d).Acyclic) : (R.obj d).Acyclic :=
  fun n => (CochainComplex.isGE_iff _ (n+1)).mp
    (e.isGE fun a => (CochainComplex.isGE_iff _ _).mpr (fun j _ => h a j)) n (by omega)

lemma slotAcyclic (h : ∀ a, SlotAcyclic (A a) ps) : SlotAcyclic R ps :=
  fun _ => (e.slot _).acyclic (fun a => h a _)

lemma nonneg (h : ∀ a, SlotNonneg (A a) ps) : SlotNonneg R ps :=
  fun _ => e.ge (fun a => h a _)

lemma clean (h : ∀ a, Clean (A a) ps) : Clean R ps :=
  fun _ hq => e.nonneg (fun a => h a _ hq)

end TestsBounds
end

variable [HasFiniteBiproducts B]

section
variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {p q : T → Prop} {r : RayData I W T} {R S : ChDiagram T C}
variable {V V' : Subtype p ⥤ C}
variable [IsOrderedAddMonoid W] [IsDirectedOrder W]

namespace Outputs
variable {X : Subtype p ⥤ B} {U : ChDiagram T (Obj B)}
variable {ps : List (Cut T)} {d : T} {n : ℤ}

section
variable (G : B ⥤ C) [G.Additive] (h : Outputs (X ⋙ G) R)
variable (hp : ∀ᶠ d in r.high, p d) (hr : r.Recovers R)
variable {F : ∀ a, B ⥤ D a} [∀ a, (F a).Additive]
variable {A : ∀ a, ChDiagram T (D a)} (o : ∀ a, Outputs (X ⋙ F a) (A a))
variable (ha : ∀ a, r.Recovers (A a))
include h hp hr o ha

lemma test_ge (hf : TestsMono F)
    (hb : ∀ a, ((KSlot (A a) ps).obj d).IsGE n) :
    ((KSlot R ps).obj d).IsGE n := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨s⟩ := RayData.exists_slotPlan hp ps d
  exact ((h.slot_rel G hr s).isGE n).mp
    (hf.isGE G (s.eval_bounded X) fun a =>
      (((o a).slot_rel (F a) (ha a) s).isGE n).mpr (hb a))

lemma test_le (hf : TestsEpi F)
    (hb : ∀ a, ((KSlot (A a) ps).obj d).IsLE n) :
    ((KSlot R ps).obj d).IsLE n := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨s⟩ := RayData.exists_slotPlan hp ps d
  exact ((h.slot_rel G hr s).isLE n).mp
    (hf.isLE G (s.eval_bounded X) fun a =>
      (((o a).slot_rel (F a) (ha a) s).isLE n).mpr (hb a))

lemma testsBounds (hf : TestsSplit F) : TestsBounds A R :=
  ⟨h.test_ge G hp hr o ha hf.mono,h.test_le G hp hr o ha hf.epi⟩

end

variable (h : Outputs (X ⋙ reps B) U) (hp : ∀ᶠ d in r.high, p d) (hu : r.Recovers U)
include h hp hu

lemma bounds_of_map (F : B ⥤ B') [F.Additive] (hf : ReflectsSplit F)
    {A : ChDiagram T (Obj B')} (o : Outputs (X ⋙ F ⋙ reps B') A)
    (ha : r.Recovers A) : SendsBounds A U :=
  (h.testsBounds (reps B) hp hu (fun _ => o) (fun _ => ha) hf.tests).single

lemma summand_homology
    (hl : ((KSlot U ps).obj d).ExactAt (n-1))
    (hr : ((KSlot U ps).obj d).ExactAt (n+1)) :
    Obj.summand B (((KSlot U ps).obj d).homology n) := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨s⟩ := RayData.exists_slotPlan hp ps d
  have e := h.slot_rel (reps B) hu s
  exact (Obj.summand B).prop_of_iso (e.homologyIso n)
    (Obj.summand_homology _ _ ((e.exactAt _).mpr hl) ((e.exactAt _).mpr hr))

/-- Use the amplitude criterion (peel a bounded model from both ends,
  leaving a degree-zero summand). Compare above for the more general
  isolated-cohomology statement via universal exactness. -/
lemma summand_slot (hc : InZero ((KSlot U ps).obj d)) :
    Obj.summand B ((H0 (KSlot U ps)).obj d) := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨s⟩ := RayData.exists_slotPlan hp ps d
  have e := h.slot_rel (reps B) hu s
  have b := s.eval_bounded X
  have test : TestsSplit (fun _ : Unit => reps B) :=
    (ReflectsSplit.fully_faithful (𝟭 B)).tests
  have l : AbsoluteExactAt (s.eval X) (-1) :=
    test.mono.absoluteExactAt b fun _ j hj => (e.exactAt _).mpr
      ((CochainComplex.isGE_iff _ _).mp hc.1 j (by omega))
  have r : AbsoluteExactAt (s.eval X) 1 :=
    test.epi.absoluteExactAt b fun _ j hj => (e.exactAt _).mpr
      ((CochainComplex.isLE_iff _ _).mp hc.2 j (by omega))
  refine (Obj.summand B).prop_of_iso (e.homologyIso 0) ?_
  obtain ⟨z⟩ := (SplitCohomology.nonempty_iff (((reps B).mapHomologicalComplex _).obj (s.eval X)) 0).mpr
    ⟨(l.map (reps B)).hasGInv_right, (r.map (reps B)).hasGInv_left⟩
  exact ⟨(s.eval X).X 0, ⟨(Retract.ofIso z.homologyIso.symm).trans ⟨z.i,z.p,z.i_p⟩⟩⟩

lemma repr_slot [IsIdempotentComplete B] (hc : InZero ((KSlot U ps).obj d)) :
    (reps B).essImage ((H0 (KSlot U ps)).obj d) :=
  Obj.repr_summand (h.summand_slot hp hu hc)

end Outputs
end


variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]

lemma TestsBounds.inertia [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W] {lo hi : I → W}
    {R : ChDiagram (Twist I P S) C} {A : ∀ a, ChDiagram (Twist I P S) (D a)}
    (e : TestsBounds A R)
    (h : ∀ a, Inertia lo hi (A a)) : Inertia lo hi R where
  lower hw := e.isGE (fun a => (h a).lower hw)
  upper hw := e.isLE (fun a => (h a).upper hw)

lemma TestsBounds.expected [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    {R : ChDiagram (Twist I P S) C} {A : ∀ a, ChDiagram (Twist I P S) (D a)}
    (e : TestsBounds A R)
    {ps} (h : ∀ a, Expected (A a) ps) : Expected R ps where
  ge _ := e.ge (fun a => (h a).ge _)
  le _ := e.le (fun a => (h a).le _)

lemma TestsBounds.chinese [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    {R : ChDiagram (Twist I P S) C} {A : ∀ a, ChDiagram (Twist I P S) (D a)}
    (e : TestsBounds A R)
    (h : ∀ a, Chinese (A a)) : Chinese R :=
  fun _ _ _ hp => e.slotAcyclic (fun a => (h a) _ hp)

variable [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {lo hi : I → W} {G : Rules (Twist I P S)} {R R' : ChDiagram (Twist I P S) C}
variable {V V' : WideTwist P S hi ⥤ C}
variable {A : ∀ a, ChDiagram (Twist I P S) (D a)}

namespace TestsBounds
variable (e : TestsBounds A R)
include e

lemma frame_of_guard (h : ∀ a, IsFrame lo hi G (A a))
    (hg : ∀ {p q g}, G p q g → IsGuard R [p,q] g) : IsFrame lo hi G R where
  toInertia := e.inertia (fun a => (h a).toInertia)
  cr := e.chinese (fun a => (h a).cr)
  single t := e.expected (fun a => (h a).single t)
  contact t := e.expected (fun a => (h a).contact t)
  pair t := e.expected (fun a => (h a).pair t)
  guard := hg

end TestsBounds

variable [Finite I] [SeamSite S] [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable [Nonempty (Atlas P)]
variable {X : WideTwist P S hi ⥤ B} {U : ChDiagram (Twist I P S) (Obj B)}


namespace Calculates

variable (h : Calculates (X ⋙ reps B) U)
include h

lemma testsBounds {F : ∀ a, B ⥤ D a} [∀ a, (F a).Additive]
    (o : ∀ a, Calculates (X ⋙ F a) (A a)) (hf : TestsSplit F) :
    TestsBounds A U :=
  let t := Classical.arbitrary (Atlas P)
  h.toOutputs.testsBounds (reps B) (t.wideWith_high hi) (h.cr.recovers t)
    (fun a => (o a).toOutputs) (fun a => (o a).cr.recovers t) hf

lemma bounds_of_map (F : B ⥤ B') [F.Additive] (hf : ReflectsSplit F)
    {Y : ChDiagram (Twist I P S) (Obj B')} (o : Calculates (X ⋙ F ⋙ reps B') Y) :
    SendsBounds Y U :=
  (h.testsBounds (fun _ => o) hf.tests).single

lemma repr_slot [IsIdempotentComplete B] {ps d} (hc : InZero ((KSlot U ps).obj d)) :
    (reps B).essImage ((H0 (KSlot U ps)).obj d) :=
  let t := Classical.arbitrary (Atlas P)
  h.toOutputs.repr_slot (t.wideWith_high hi) (h.cr.recovers t) hc

lemma repr [IsIdempotentComplete B] {d} (hc : InZero (U.obj d)) :
    (reps B).essImage ((H0 U).obj d) :=
  (h.repr_slot (hc.rel (.iso ((KSlot.nil U).symm.app d)))).ofIso
    ((cohomIso (KSlot.nil U) 0).app d)

end Calculates
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
