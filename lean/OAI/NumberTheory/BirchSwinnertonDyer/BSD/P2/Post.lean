module
public import OAI.NumberTheory.BirchSwinnertonDyer.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag

/-!
# Postcomposition with an exact functor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable (F : C ⥤ D)

section

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

def KSlot.post [F.Additive] (R : ChDiagram T C) (ps : List (Cut T)) :
    cpost F (KSlot R ps) ≅ KSlot (cpost F R) ps :=
  Functor.isoWhiskerLeft ((slotFormal ps).corners.obj R)
    ((slotFormal ps).cell.totalNatIso F)

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

def slotPost (R : ChDiagram T C) (ps : List (Cut T)) (n : ℤ) :
    cohom (KSlot (cpost F R) ps) n ≅ cohom (KSlot R ps) n ⋙ F :=
  letI := Functor.additive_of_preserves_binary_products F
  cohomIso (KSlot.post F R ps).symm n ≪≫ cohomPost F _ n

lemma zero_of_iso {J : Type*} [Category* J] {X Y : J ⥤ C}
    (e : X ≅ Y) {x y : J} (f : x ⟶ y) : X.map f = 0 ↔ Y.map f = 0 := by
  rw [← cancel_mono (e.hom.app y), e.hom.naturality,zero_comp,
    ← cancel_epi (e.hom.app x) (g := Y.map f), comp_zero]
variable {R : ChDiagram T C} {ps : List (Cut T)} {g : Cut T}

lemma slot_zero_post {n} {x y : T} (f : x ⟶ y) :
    (cohom (KSlot (cpost F R) ps) n).map f = 0 ↔
      F.map ((cohom (KSlot R ps) n).map f) = 0 :=
  zero_of_iso (slotPost F R ps n) f

lemma Sends.post (R : ChDiagram T C) : Sends R (cpost F R) :=
  Sends.of_zero (by
    intro ps n x y f h
    rw [slot_zero_post,h, F.map_zero])

lemma Sends.of_post [F.Faithful] (R : ChDiagram T C) : Sends (cpost F R) R :=
  Sends.of_zero (fun _ _ _ _ _ h => F.map_eq_zero_iff.mp ((slot_zero_post F _).mp h))

lemma SlotDetects.of_post {α : Type*} {E : α → Type*}
    [∀ a, Category* (E a)] [∀ a, Abelian (E a)] (G : ∀ a, C ⥤ E a)
    [∀ a, PreservesFiniteLimits (G a)] [∀ a, PreservesFiniteColimits (G a)]
    (h : ∀ {X Y} (f : X ⟶ Y), (∀ a, (G a).map f = 0) → f = 0)
    (R : ChDiagram T C) :
    SlotDetects (fun a => cpost (G a) R) R :=
  fun _ _ _ _ _ hi => h _ (fun a => (slot_zero_post (G a) _).mp (hi a))

lemma IsGuard.post (h : IsGuard R ps g) : IsGuard (cpost F R) ps g :=
  fun d n => by rw [slot_zero_post,h d n,F.map_zero]
lemma IsGuard.of_post [F.Faithful] (h : IsGuard (cpost F R) ps g) : IsGuard R ps g :=
  fun d n => F.map_eq_zero_iff.mp ((slot_zero_post F _).mp (h d n))

lemma Guarded.post (h : Guarded R ps g) :
    Guarded (cpost F R) ps g :=
  (Sends.post F _).guarded h

lemma Clean.post (h : Clean R ps) :
    Clean (cpost F R) ps :=
  (Sends.post F _).clean h

lemma SlotAcyclic.post (h : SlotAcyclic R ps) :
    SlotAcyclic (cpost F R) ps :=
  (Sends.post F _).slotAcyclic h

lemma SlotNonneg.post (h : SlotNonneg R ps) :
    SlotNonneg (cpost F R) ps :=
  (Sends.post F _).nonneg h


variable {I : Type*} [Finite I]

section

variable [LinearOrder I] {X : Sh I T C}

lemma Sends.push (X : Sh I T C) :
    Sends (RΓ X) (RΓ ((Sh.push F).obj X)) :=
  (Sends.post F _).trans (.iso (Sh.RΓpush F X))

lemma Sends.of_push [F.Faithful] (X : Sh I T C) :
    Sends (RΓ ((Sh.push F).obj X)) (RΓ X) :=
  (Sends.iso (Sh.RΓpush F X).symm).trans (.of_post F _)

lemma IsGuard.push (h : IsGuard (RΓ X) ps g) :
    IsGuard (RΓ ((Sh.push F).obj X)) ps g :=
  (h.post F).rel (.iso (Sh.RΓpush F X))

lemma Guarded.push (h : Guarded (RΓ X) ps g) :
    Guarded (RΓ ((Sh.push F).obj X)) ps g :=
  (Sends.push F _).guarded h

lemma Clean.push (h : Clean (RΓ X) ps) :
    Clean (RΓ ((Sh.push F).obj X)) ps :=
  (Sends.push F _).clean h

lemma SlotAcyclic.push (h : SlotAcyclic (RΓ X) ps) :
    SlotAcyclic (RΓ ((Sh.push F).obj X)) ps :=
  (Sends.push F _).slotAcyclic h

lemma SlotNonneg.push (h : SlotNonneg (RΓ X) ps) :
    SlotNonneg (RΓ ((Sh.push F).obj X)) ps :=
  (Sends.push F _).nonneg h

end

variable {W : Type} [AddCommGroup W] [PartialOrder W] {r : RayData I W T}

lemma RayData.Recovers.post (h : RayData.Recovers r R) :
    RayData.Recovers r (cpost F R) :=
  (Sends.post F _).recovers h

lemma RayData.ConcentratedHigh.post (h : RayData.ConcentratedHigh r R) :
    RayData.ConcentratedHigh r (cpost F R) :=
  (Sends.post F _).high h

lemma RayData.Sound.post (h : RayData.Sound r R) :
    RayData.Sound r (cpost F R) :=
  (Sends.post F _).sound h


variable [LinearOrder I] {X : Sh I T C}

lemma RayData.Recovers.push (h : RayData.Recovers r (RΓ X)) :
    RayData.Recovers r (RΓ ((Sh.push F).obj X)) :=
  (Sends.push F _).recovers h

lemma RayData.ConcentratedHigh.push (h : RayData.ConcentratedHigh r (RΓ X)) :
    RayData.ConcentratedHigh r (RΓ ((Sh.push F).obj X)) :=
  (Sends.push F _).high h

lemma RayData.Sound.push (h : RayData.Sound r (RΓ X)) :
    RayData.Sound r (RΓ ((Sh.push F).obj X)) :=
  (Sends.push F _).sound h

end

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]


variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {R : ChDiagram (Twist I P S) C}
variable {lo hi : I → W} {G : Rules (Twist I P S)}
variable {ps : List (Cut (Twist I P S))}

lemma IsFrame.post (h : IsFrame lo hi G R) :
    IsFrame lo hi G (cpost F R) :=
  (Sends.post F _).frame h

lemma Inertia.post (h : Inertia lo hi R) :
    Inertia lo hi (cpost F R) :=
  (Sends.post F _).inertia h

lemma Expected.post (h : Expected R ps) :
    Expected (cpost F R) ps :=
  (Sends.post F _).expected h

lemma Chinese.post (h : Chinese R) :
    Chinese (cpost F R) :=
  (Sends.post F _).chinese h


lemma IsFrame.of_post [F.Faithful] (h : IsFrame lo hi G (cpost F R)) :
    IsFrame lo hi G R :=
  (Sends.of_post F _).frame h

lemma IsFrame.of_components {α : Type*} {E : α → Type*}
    [∀ a, Category* (E a)] [∀ a, Abelian (E a)] (F : ∀ a, C ⥤ E a)
    [∀ a, PreservesFiniteLimits (F a)] [∀ a, PreservesFiniteColimits (F a)]
    (h : ∀ {X Y} (f : X ⟶ Y), (∀ a, (F a).map f = 0) → f = 0)
    (hk : ∀ a, IsFrame lo hi G (cpost (F a) R)) :
    IsFrame lo hi G R :=
  (SlotDetects.of_post F h R).frame hk

def H0widePost (hi : I → W) (R : ChDiagram (Twist I P S) C) :
    H0wide hi (cpost F R) ≅ H0wide hi R ⋙ F :=
  Functor.isoWhiskerLeft _ (cohomPost F R 0)

variable [Finite I] [LinearOrder I] {X : Sh I (Twist I P S) C}

lemma IsFrame.push (h : IsFrame lo hi G (RΓ X)) :
    IsFrame lo hi G (RΓ ((Sh.push F).obj X)) :=
  (Sends.push F _).frame h

lemma Inertia.push (h : Inertia lo hi (RΓ X)) :
    Inertia lo hi (RΓ ((Sh.push F).obj X)) :=
  (Sends.push F _).inertia h

lemma Expected.push (h : Expected (RΓ X) ps) :
    Expected (RΓ ((Sh.push F).obj X)) ps :=
  (Sends.push F _).expected h

lemma Chinese.push (h : Chinese (RΓ X)) :
    Chinese (RΓ ((Sh.push F).obj X)) :=
  (Sends.push F _).chinese h


end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
