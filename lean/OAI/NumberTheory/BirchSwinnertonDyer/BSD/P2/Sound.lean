module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag

/-!
# Recoverable fields; invariance under quasi-isomorphism
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped List

section

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Abelian C]
variable {ps qs : List (Cut T)} {d : T} {b : ℤ} {R S : ChDiagram T C}
variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable {r : RayData I W T}

structure RayData.Sound (r : RayData I W T) (R : ChDiagram T C) : Prop where
  recovers : r.Recovers R
  high : r.ConcentratedHigh R

/-- Guarding the indicated list, also recording slot nonnegativity. -/
structure Guarded (R : ChDiagram T C) (ps : List (Cut T)) (g : Cut T) : Prop where
  nonneg : SlotNonneg R ps
  guard : IsGuard R ps g

variable {g g' : Cut T}

lemma IsGuard.of_slot_rel (h : IsGuard R ps g) (e : DQRel (KSlot R ps) (KSlot S qs)) :
    IsGuard S qs g :=
  fun d n => (e.map_zero n _).mp (h d n)

lemma IsGuard.perm (h : IsGuard R ps g) (e : ps ~ qs) : IsGuard R qs g :=
  h.of_slot_rel (.iso (KSlot.perm _ e))

lemma Guarded.perm (h : Guarded R ps g) (e : ps ~ qs) : Guarded R qs g :=
  ⟨h.nonneg.perm e, h.guard.perm e⟩


lemma IsGuard.map_eq_zero (h : IsGuard R ps g) {x y : T}
    (hl : x + g.val ≤ y) (f : x ⟶ y) (n : ℤ) :
    (cohom (KSlot R ps) n).map f = 0 := by
  rw [show f = homOfLE (le_add_of_nonneg_right g.2) ≫ homOfLE hl from Subsingleton.elim ..,
    Functor.map_comp, h x n, zero_comp]

lemma IsGuard.mono (h : IsGuard R ps g) (hle : g ≤ g') : IsGuard R ps g' :=
  fun d _ => h.map_eq_zero (add_le_add_right (show g.val ≤ g'.val from hle) d) _ _

lemma Guarded.mono (h : Guarded R ps g) (hle : g ≤ g') : Guarded R ps g' :=
  ⟨h.nonneg, h.guard.mono hle⟩

lemma SlotAcyclic.guard (h : SlotAcyclic R ps) (g : Cut T) : IsGuard R ps g :=
  fun d n => (((h d n).isZero_homology)).eq_of_src _ _

lemma SlotAcyclic.guarded (h : SlotAcyclic R ps) (g : Cut T) : Guarded R ps g :=
  ⟨h.nonneg,h.guard g⟩

lemma IsGuard.acyclic (h : IsGuard R ps g) (ha : SlotAcyclic R (g::ps)) :
    SlotAcyclic R ps := by
  intro d n
  let f : d ⟶ d + g.val := homOfLE (le_add_of_nonneg_right g.2)
  have := KSlot.cons_quasiIso ha rfl f
  exact (HomologicalComplex.exactAt_iff_isZero_homology ..).mpr
    (IsZero.of_mono_eq_zero (HomologicalComplex.homologyMap ((KSlot R ps).map f) n) (h d n))

lemma guard_zero_iff : IsGuard R ps 0 ↔ SlotAcyclic R ps := by
  refine ⟨fun h d n => (HomologicalComplex.exactAt_iff_isZero_homology ..).mpr
    ((IsZero.iff_id_eq_zero _).mpr ?_),fun h => h.guard 0⟩
  change 𝟙 ((cohom (KSlot R ps) n).obj d) = 0
  simpa using h.map_eq_zero (by simp) (𝟙 d) n

lemma InZero.rel {A B : CochainComplex C ℤ} (h : InZero A) (e : QRel A B) : InZero B :=
  ⟨(e.isGE 0).mp h.1, (e.isLE 0).mp h.2⟩

lemma IsGuard.rel (h : IsGuard R ps g) (e : DQRel R S) : IsGuard S ps g :=
  h.of_slot_rel (KSlot.dqrel e ps)

lemma SlotAcyclic.rel (h : SlotAcyclic R ps) (e : DQRel R S) : SlotAcyclic S ps :=
  fun d => ((KSlot.dqrel e ps).app d).acyclic.mp (h d)

lemma SlotNonneg.rel (h : SlotNonneg R ps) (e : DQRel R S) : SlotNonneg S ps :=
  fun d => (((KSlot.dqrel e ps).app d).isGE 0).mp (h d)

lemma Guarded.rel (h : Guarded R ps g) (e : DQRel R S) : Guarded S ps g :=
  ⟨h.nonneg.rel e,h.guard.rel e⟩

lemma Clean.rel (h : Clean R ps) (e : DQRel R S) : Clean S ps :=
  fun _ hp => (h _ hp).rel e

lemma RayData.Recovers.rel
    {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
    {r : RayData I W T}
    (h : r.Recovers R) (e : DQRel R S) : r.Recovers S :=
  fun _ _ _ => SlotAcyclic.rel (h _ _ _) e

lemma RayData.ConcentratedHigh.rel (h : r.ConcentratedHigh R) (e : DQRel R S) :
    r.ConcentratedHigh S :=
  h.mono (fun d hd => hd.rel (e.app d))

lemma RayData.Sound.rel (h : r.Sound R) (e : DQRel R S) : r.Sound S :=
  ⟨h.recovers.rel e,h.high.rel e⟩

end
variable {C : Type*} [Category* C] [Abelian C]

variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]

variable {lo hi : I → W} {R R' : ChDiagram (Twist I P S) C}
variable {ps qs : List (Cut (Twist I P S))} {G : Rules (Twist I P S)}
variable {p q g : Cut (Twist I P S)}


lemma Chinese.rel
    {I P S : Type*}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    {R R' : ChDiagram (Twist I P S) C}
    (h : Chinese R) (e : DQRel R R') : Chinese R' :=
  fun _ _ _ hp => SlotAcyclic.rel (h _ hp) e

lemma Inertia.rel
    {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W] {lo hi : I → W}
    {R R' : ChDiagram (Twist I P S) C}
    (h : Inertia lo hi R) (e : DQRel R R') : Inertia lo hi R' where
  lower hw := ((e.app _).isGE _).mp (h.lower hw)
  upper hw := ((e.app _).isLE _).mp (h.upper hw)

lemma Expected.rel
    {I P S : Type*}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    {R R' : ChDiagram (Twist I P S) C} {ps : List (Cut (Twist I P S))}
    (h : Expected R ps) (e : DQRel R R') : Expected R' ps where
  ge d := (((KSlot.dqrel e _).app d).isGE _).mp (h.ge d)
  le d := (((KSlot.dqrel e _).app d).isLE _).mp (h.le d)

lemma Expected.nonneg
    {I P S : Type*}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    {R : ChDiagram (Twist I P S) C} {ps : List (Cut (Twist I P S))}
    (h : Expected R ps) : SlotNonneg R ps := h.ge

lemma Expected.perm (h : Expected R ps) (e : ps ~ qs) : Expected R qs where
  ge := h.nonneg.perm e
  le d := by
    rw [← e.length_eq]
    have := h.le d
    exact CochainComplex.isLE_of_iso ((KSlot.perm R e).app d) _

lemma SlotAcyclic.expected
    {I P S : Type*}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    {R : ChDiagram (Twist I P S) C} {ps : List (Cut (Twist I P S))}
    (h : SlotAcyclic R ps) : Expected R ps :=
  ⟨h.nonneg,fun d => (CochainComplex.isLE_iff _ _).mpr (fun i _ => h d i)⟩

namespace IsFrame

variable (h : IsFrame lo hi G R)
include h

lemma rel (e : DQRel R R') : IsFrame lo hi G R' where
  toInertia := h.toInertia.rel e
  cr := h.cr.rel e
  single t := (h.single t).rel e
  contact t := (h.contact t).rel e
  pair t := (h.pair t).rel e
  guard t := (h.guard t).rel e

lemma guarded (t : G p q g) : Guarded R [p,q] g := ⟨(h.pair t).ge,h.guard t⟩

variable [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W] [SeamSite S]

lemma sound (A : Atlas P) : (A.rays I S).Sound R :=
  ⟨h.recovers A,h.toInertia.concentratedHigh A⟩

end IsFrame
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
