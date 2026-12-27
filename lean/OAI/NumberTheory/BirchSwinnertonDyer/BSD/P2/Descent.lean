module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.BoundsTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.HighTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Build
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Absolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut.CutDirected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThroughTest

/-!
# Reflecting guards; descent of projective frames

Guard vanishing can be tested high, where it is a vanishing of maps of
(summands of) representatives. These vanishing statements are therefore
reflected by jointly faithful families: no split reflection required.

To descend the entire frame property we also ask for split detection.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped Cut
universe h
variable {B : Type*} [Category.{h} B] [Preadditive B]
variable {B' : Type*} [Category* B'] [Preadditive B']
variable {C : Type*} [Category* C] [Abelian C]
variable {α : Type*} {D : α → Type*} [∀ a, Category* (D a)] [∀ a, Abelian (D a)]

section
variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {p q : T → Prop} {r : RayData I W T} {R S : ChDiagram T C}
variable {V V' : Subtype p ⥤ C}
variable [IsOrderedAddMonoid W] [IsDirectedOrder W]

namespace Outputs
variable {X : Subtype p ⥤ B} {U : ChDiagram T (Obj B)}
variable {ps : List (Cut T)} {d : T} {n : ℤ}
variable (h : Outputs (X ⋙ reps B) U) (hp : ∀ᶠ d in r.high, p d) (hu : r.Recovers U)
include h hp hu

variable {x y : T} (f : x ⟶ y)

/-- Realized vanishing implies vanishing after sandwiching between representatives. -/
lemma sandwich (F : B ⥤ C) [F.Additive]
    (o : Outputs (X ⋙ F) R) (hr : r.Recovers R)
    (hz : (cohom (KSlot R ps) n).map f = 0)
    {s t : B}
    (i : (reps B).obj s ⟶ (cohom (KSlot U ps) n).obj x)
    (j : (cohom (KSlot U ps) n).obj y ⟶ (reps B).obj t) :
    F.map ((reps B).preimage (i ≫ (cohom (KSlot U ps) n).map f ≫ j)) = 0 := by
  obtain ⟨H,G,_,_,_,_,_,_,_,⟨e⟩⟩ := throughTest F

  obtain ⟨v⟩ := ((o.sound hp hr).post H).slot_compare ((h.sound hp hu).post G) hp
    ((o.post H).iso.some ≪≫ Functor.isoWhiskerLeft X e.symm ≪≫ (h.post G).iso.some.symm) ps n
  have z : G.map ((cohom (KSlot U ps) n).map f) = 0 := by
    rw [← slot_zero_post, ← zero_of_iso v f, slot_zero_post,hz,H.map_zero]
  apply H.map_eq_zero_iff.mp
  refine (zero_of_iso e ((reps B).preimage (i ≫ _ ≫ j))).mp ?_
  rw [Functor.comp_map, Functor.map_preimage,Functor.map_comp,Functor.map_comp,z,zero_comp,comp_zero]

lemma test_slot_zero
    (hx : Obj.summand B ((cohom (KSlot U ps) n).obj x))
    (hy : Obj.summand B ((cohom (KSlot U ps) n).obj y))
    (F : ∀ a, B ⥤ D a) [∀ a, (F a).Additive] (hf : TestsZero F)
    (hz : ∀ a, ∃ R, Outputs (X ⋙ F a) R ∧ r.Recovers R ∧ (cohom (KSlot R ps) n).map f = 0) :
    (cohom (KSlot U ps) n).map f = 0 := by
  obtain ⟨_,⟨i⟩⟩ := hx
  obtain ⟨_,⟨j⟩⟩ := hy
  have z : (reps B).preimage (i.r ≫ (cohom (KSlot U ps) n).map f ≫ j.i) = 0 :=
    hf _ fun a =>
      let ⟨_,o,hr,hz⟩ := hz a
      h.sandwich hp hu f (F a) o hr hz i.r j.i
  rw [← (reps B).map_eq_zero_iff,Functor.map_preimage] at z
  rw [← cancel_mono j.i,zero_comp, ← cancel_epi i.r,comp_zero]
  exact z

variable [HasFiniteBiproducts B]

lemma test_guard {g : Cut T} (hn : SlotNonneg U ps)
    (F : ∀ a, B ⥤ D a) [∀ a, (F a).Additive] (hf : TestsZero F)
    (hz : ∀ a, ∃ R, Outputs (X ⋙ F a) R ∧ r.Recovers R ∧ IsGuard R ps g) :
    IsGuard U ps g := by
  apply (h.sound hp hu).guard hn
  have high := (h.high hp).slot hn
  filter_upwards [high,(r.high_shift g.val).eventually high] with t ht ht'
  exact h.test_slot_zero hp hu _ (n := 0)
    (h.summand_slot hp hu ht) (h.summand_slot hp hu ht') F hf (fun a =>
      let ⟨R,o,hr,hz⟩ := hz a
      ⟨R,o,hr,hz t 0⟩)

lemma sends_of_map (F : B ⥤ B') [F.Additive] [F.Faithful] (hf : ReflectsSplit F)
    {A : ChDiagram T (Obj B')} (o : Outputs (X ⋙ F ⋙ reps B') A) (ha : r.Recovers A) :
    Sends A U :=
  let b := h.bounds_of_map hp hu F hf o ha
  b.with_guard fun hg => h.test_guard hp hu (b.nonneg hg.nonneg)
    (fun _ => F ⋙ reps B') (.single _) (fun _ => ⟨A,o,ha,hg.guard⟩)

end Outputs
end

variable [HasFiniteBiproducts B]

section
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {F : ∀ a, B ⥤ D a} [∀ a, (F a).Additive]
variable {s t u v : B} {f : s ⟶ t} {g : s ⟶ u} {i : t ⟶ v} {j : u ⟶ v}

private lemma zero (w : f ≫ i = g ≫ j) :
    biprod.lift f (-g) ≫ biprod.desc i j = 0 := by simp [w]

lemma TestsMono.isPullback (h : TestsMono F) (w : f ≫ i = g ≫ j)
    (e : ∀ a, IsPullback ((F a).map f) ((F a).map g) ((F a).map i) ((F a).map j)) :
    IsPullback ((reps B).map f) ((reps B).map g) ((reps B).map i) ((reps B).map j) :=
  absPullback_iff.mpr (h.absKernel (zero w) (fun a => (pullback_map_exact _).mp (e a)))

lemma TestsEpi.isPushout (h : TestsEpi F) (w : f ≫ i = g ≫ j)
    (e : ∀ a, IsPushout ((F a).map f) ((F a).map g) ((F a).map i) ((F a).map j)) :
    IsPushout ((reps B).map f) ((reps B).map g) ((reps B).map i) ((reps B).map j) :=
  absPushout_iff.mpr (h.absCokernel (zero w) (fun a => (pushout_map_exact _).mp (e a)))


lemma BiSquares.of_test
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {p : T → Prop} {X : Subtype p ⥤ B} {x y : Cut T}
    (hf : TestsSplit F) (h : ∀ a, BiSquares (X ⋙ F a) x y) :
    BiSquares (X ⋙ reps B) x y := by
  intro _ _ _ _ l r s f g i j
  have w : X.map f ≫ X.map i = X.map g ≫ X.map j := by rw [← X.map_comp, ← X.map_comp]; rfl

  exact ⟨hf.mono.isPullback w (fun a => (h a l r s f g i j).1),
    hf.epi.isPushout w (fun a => (h a l r s f g i j).2)⟩

lemma RayData.Squares.of_test
    {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {p : T → Prop} {r : RayData I W T} {X : Subtype p ⥤ B}
    (hf : TestsSplit F) (h : ∀ a, r.Squares (X ⋙ F a)) :
    r.Squares (X ⋙ reps B) :=
  fun i x y => .of_test hf (fun a => h a i x y)

end


variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {lo hi : I → W} {G : Rules (Twist I P S)} {R R' : ChDiagram (Twist I P S) C}
variable {V V' : WideTwist P S hi ⥤ C}
variable {X : WideTwist P S hi ⥤ B} {U : ChDiagram (Twist I P S) (Obj B)}

lemma CRSquares.of_test {F : ∀ a, B ⥤ D a} [∀ a, (F a).Additive]
    (hf : TestsSplit F) (h : ∀ a, CRSquares (X ⋙ F a)) :
    CRSquares (X ⋙ reps B) :=
  fun i _ _ ha => .of_test hf (fun a => h a i ha)

lemma CRSquares.of_map (F : B ⥤ B') [F.Additive] (hf : ReflectsSplit F)
    (h : CRSquares (X ⋙ F ⋙ reps B')) : CRSquares (X ⋙ reps B) :=
  .of_test hf.tests (fun _ => h)

lemma CRSquares.of_tests
    (h : ∀ (F : B ⥤ AddCommGrpCat.{h}) [F.Additive], CRSquares (X ⋙ F)) :
    CRSquares (X ⋙ reps B) :=
  .of_test (.all B) (fun a => h a.obj)

variable [Finite I] [SeamSite S] [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable [Nonempty (Atlas P)]

namespace Calculates
variable (h : Calculates (X ⋙ reps B) U)
include h

lemma test_guard {ps g} (hn : SlotNonneg U ps)
    (F : ∀ a, B ⥤ D a) [∀ a, (F a).Additive] (hf : TestsZero F)
    (hz : ∀ a, ∃ R, Calculates (X ⋙ F a) R ∧ IsGuard R ps g) :
    IsGuard U ps g :=
  let A := Classical.arbitrary (Atlas P)
  h.toOutputs.test_guard (A.wideWith_high hi) (h.cr.recovers A) hn F hf (fun a =>
    let ⟨R,o,z⟩ := hz a
    ⟨R,o.toOutputs,o.cr.recovers A,z⟩)

lemma sends_of_map (F : B ⥤ B') [F.Additive] [F.Faithful] (hf : ReflectsSplit F)
    {Y : ChDiagram (Twist I P S) (Obj B')} (o : Calculates (X ⋙ F ⋙ reps B') Y) :
    Sends Y U :=
  let A := Classical.arbitrary (Atlas P)
  h.toOutputs.sends_of_map (A.wideWith_high hi) (h.cr.recovers A)
    F hf o.toOutputs (o.cr.recovers A)

lemma test_frame (F : ∀ a, B ⥤ D a) [∀ a, (F a).Additive] (hf : TestsSplit F) (hz : TestsZero F)
    (k : ∀ a, ∃ R, IsFrame lo hi G R ∧ Calculates (X ⋙ F a) R) :
    IsFrame lo hi G U := by
  choose R hr o using k
  have b := h.testsBounds o hf
  refine b.frame_of_guard hr ?_
  intro p q g hg
  exact h.test_guard (b.expected (fun a => (hr a).pair hg)).ge F hz
    (fun a => ⟨_,o a,(hr a).guard hg⟩)

end Calculates

namespace IsProjectiveFrame

lemma of_test (F : ∀ a, B ⥤ D a) [∀ a, (F a).Additive] (hf : TestsSplit F) (hz : TestsZero F)
    (k : ∀ a, ∃ R, IsFrame lo hi G R ∧ Calculates (X ⋙ F a) R) :
    IsProjectiveFrame lo hi G X := by
  have cr := CRSquares.of_test hf (X := X) (fun a => let ⟨_,_,o⟩ := k a; o.crSquares)
  obtain ⟨U,h⟩ := cr.exists_calculates
  exact h.isProjectiveFrame (h.test_frame F hf hz k)

lemma of_tests
    (h : ∀ (F : B ⥤ AddCommGrpCat.{h}) [F.Additive],
      ∃ R, IsFrame lo hi G R ∧ Calculates (X ⋙ F) R) :
    IsProjectiveFrame lo hi G X :=
  .of_test _ (.all B) (.all B) (fun a => h a.obj)

lemma of_map (F : B ⥤ B') [F.Additive] [F.Faithful] (hf : ReflectsSplit F)
    (h : IsProjectiveFrame lo hi G (X ⋙ F)) : IsProjectiveFrame lo hi G X :=
  .of_test _ hf.tests (.single _) (fun _ => h.exists_calculates)

lemma of_fully_faithful (F : B ⥤ B') [F.Additive] [F.Faithful] [F.Full]
    (h : IsProjectiveFrame lo hi G (X ⋙ F)) : IsProjectiveFrame lo hi G X :=
  h.of_map F (.fully_faithful F)

end IsProjectiveFrame
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
