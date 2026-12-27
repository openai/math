module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FormalReindex

/-!
# Slot and affine reindexing
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

variable {T U : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C : Type*} [Category* C] [Abelian C]
variable {ps : List (Cut T)} {R : ChDiagram U C} {g : Cut T}

namespace KSlot

noncomputable def precomp (f : TMap T U) (R : ChDiagram U C) (ps : List (Cut T)) :
    KSlot (f.functor ⋙ R) ps ≅ f.functor ⋙ KSlot R (ps.map f.cut) := by
  exact Slot.pull f ps R

variable (f : TMap T U) (R : ChDiagram U C) (ps : List (Cut T))

lemma ge_precomp (d : T) (n : ℤ) :
    ((KSlot (f.functor ⋙ R) ps).obj d).IsGE n ↔
    ((KSlot R (ps.map f.cut)).obj (f d)).IsGE n :=
  (QRel.iso ((precomp f R ps).app d)).isGE n

lemma le_precomp (d : T) (n : ℤ) :
    ((KSlot (f.functor ⋙ R) ps).obj d).IsLE n ↔
    ((KSlot R (ps.map f.cut)).obj (f d)).IsLE n :=
  (QRel.iso ((precomp f R ps).app d)).isLE n

lemma acyclic_precomp (d : T) :
    ((KSlot (f.functor ⋙ R) ps).obj d).Acyclic ↔
    ((KSlot R (ps.map f.cut)).obj (f d)).Acyclic :=
  (QRel.iso ((precomp f R ps).app d)).acyclic


private lemma zero_eq {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {C : Type*} [Category* C] [Abelian C]
    {F : U ⥤ C} {x y z : U} (e : y = z) (a : x ⟶ y) (b : x ⟶ z) :
    F.map a = 0 ↔ F.map b = 0 := by
  subst z; cases Subsingleton.elim a b; rfl

lemma zero_precomp (d : T) (g : Cut T) (n : ℤ) :
    (cohom (KSlot (f.functor ⋙ R) ps) n).map
      (homOfLE (show d ≤ d + g.val from le_add_of_nonneg_right g.2)) = 0 ↔
    (cohom (KSlot R (ps.map f.cut)) n).map
      (homOfLE (show f d ≤ f d + (f.cut g).val from le_add_of_nonneg_right (f.cut g).2)) = 0 :=
  ((DQRel.iso (precomp f R ps)).map_zero n _).trans
    (zero_eq (F := cohom (KSlot R (ps.map f.cut)) n)
      (f.add d g.val) (f.functor.map _) _)

end KSlot

variable {f : TMap T U}

lemma SlotAcyclic.precomp (h : SlotAcyclic R (ps.map f.cut)) :
    SlotAcyclic (f.functor ⋙ R) ps :=
  fun d => (KSlot.acyclic_precomp ..).mpr (h (f d))

lemma SlotNonneg.precomp (h : SlotNonneg R (ps.map f.cut)) :
    SlotNonneg (f.functor ⋙ R) ps :=
  fun d => (KSlot.ge_precomp ..).mpr (h (f d))

lemma Clean.precomp (h : Clean R (ps.map f.cut)) :
    Clean (f.functor ⋙ R) ps :=
  Clean.of_sublist (fun _ hp => .precomp (h _ (hp.map _).subperm))

lemma IsGuard.precomp (h : IsGuard R (ps.map f.cut) (f.cut g)) :
    IsGuard (f.functor ⋙ R) ps g :=
  fun d n => (KSlot.zero_precomp ..).mpr (h (f d) n)

lemma Guarded.precomp (h : Guarded R (ps.map f.cut) (f.cut g)) :
    Guarded (f.functor ⋙ R) ps g :=
  ⟨h.nonneg.precomp, h.guard.precomp⟩

namespace RayData

variable {I J : Type*} {W V : Type}
variable [AddCommGroup W] [PartialOrder W] [AddCommGroup V] [PartialOrder V]
variable {r : RayData I W T} {s : RayData J V U}

lemma Recovers.precomp (h : s.Recovers R) (hf : f.Rays r s) :
    r.Recovers (f.functor ⋙ R) := by
  intro i x y
  apply SlotAcyclic.precomp
  obtain ⟨j,p,q,e,e'⟩ := hf i x y
  simp only [List.map_cons,List.map_nil,e,e']
  exact h _ _ _

lemma ConcentratedHigh.precomp [Finite I] [Finite J] (h : s.ConcentratedHigh R)
    (ht : Tendsto f r.high s.high) :
    r.ConcentratedHigh (f.functor ⋙ R) :=
  ht.eventually h

lemma Sound.precomp [Finite I] [Finite J] (h : s.Sound R)
    (hf : f.Rays r s) (ht : Tendsto f r.high s.high) :
    r.Sound (f.functor ⋙ R) :=
  ⟨h.recovers.precomp hf,h.high.precomp ht⟩

end RayData

@[expose]
def cutMap (k : T →+o U) : Cut T →+o Cut U := (TMap.ofHom k).cut

@[simp] lemma coe_cutMap (k : T →+o U) (p : Cut T) : (cutMap k p).val = k p.val := rfl

lemma cutMap_lin (f : TMap T U) : cutMap f.lin = f.cut := rfl

@[simp] lemma cutMap_id (p : Cut T) :
    cutMap (OrderAddMonoidHom.id T) p = p := rfl

/-- Through each twist there is a slice with the given predicate. -/
@[expose]
def SliceCover (k : T →+o U) (p : TMap T U → Prop) : Prop :=
  ∀ d : U, ∃ (f : TMap T U) (x : T), f.lin = k ∧ f x = d ∧ p f

variable {I : Type*} {W : Type} [AddCommGroup W] [PartialOrder W]

namespace RayData

@[expose]
def image (r : RayData I W T) (k : T →+o U) : RayData I W U where
  ray i b := k.comp (r.ray i b)

variable (r : RayData I W T) (k : T →+o U)

@[simp] lemma image_ray {T U : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {I : Type*} {W : Type} [AddCommGroup W] [PartialOrder W]
    (r : RayData I W T) (k : T →+o U) (i b w) : (r.image k).ray i b w = k (r.ray i b w) := rfl
@[simp] lemma image_rayCut (i b w) :
    (r.image k).rayCut i b w = cutMap k (r.rayCut i b w) := rfl


lemma rays_image (f : TMap T U) : f.Rays r (r.image f.lin) :=
  fun i x y => ⟨i,x,y,rfl,rfl⟩

variable [Finite I]

@[simp] lemma image_bump (c w) : (r.image k).bump c w = k (r.bump c w) := by
  let := Fintype.ofFinite I
  simp [bump_eq]

lemma tendsto_image (f : TMap T U) : Tendsto f r.high (r.image f.lin).high := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [r.eventually_high]
  intro x c
  simpa only [image_bump,f.add] using
    ((r.image f.lin).eventually_high (p := (· ∈ s))).mp hs (f x) c

end RayData

namespace SliceCover

variable {k : T →+o U} {p : TMap T U → Prop} (h : SliceCover k p)
include h

lemma slotAcyclic (h' : ∀ f : TMap T U, p f → SlotAcyclic (f.functor ⋙ R) ps) :
    SlotAcyclic R (ps.map (cutMap k)) := by
  intro d
  obtain ⟨f,x,rfl,rfl,hp⟩ := h d
  rw [cutMap_lin]
  exact (KSlot.acyclic_precomp f R ps x).mp (h' f hp x)

lemma slotNonneg (h' : ∀ f : TMap T U, p f → SlotNonneg (f.functor ⋙ R) ps) :
    SlotNonneg R (ps.map (cutMap k)) := by
  intro d
  obtain ⟨f,x,rfl,rfl,hp⟩ := h d
  rw [cutMap_lin]
  exact (KSlot.ge_precomp f R ps x _).mp (h' f hp x)

lemma clean (h' : ∀ f : TMap T U, p f → Clean (f.functor ⋙ R) ps) :
    Clean R (ps.map (cutMap k)) := by
  apply Clean.of_sublist
  intro qs hq
  obtain ⟨_,s,rfl⟩ := List.sublist_map_iff.mp hq
  exact h.slotNonneg (fun f hp => h' f hp _ s.subperm)

lemma guard (h' : ∀ f : TMap T U, p f → IsGuard (f.functor ⋙ R) ps g) :
    IsGuard R (ps.map (cutMap k)) (cutMap k g) := by
  intro d n
  obtain ⟨f,x,rfl,rfl,hp⟩ := h d
  simp only [cutMap_lin]
  exact (KSlot.zero_precomp f R ps x g n).mp (h' f hp x n)

lemma guarded (h' : ∀ f : TMap T U, p f → Guarded (f.functor ⋙ R) ps g) :
    Guarded R (ps.map (cutMap k)) (cutMap k g) :=
  ⟨h.slotNonneg (fun f hp => (h' f hp).nonneg), h.guard (fun f hp => (h' f hp).guard)⟩

variable {r : RayData I W T}

lemma recovers (h' : ∀ f : TMap T U, p f → r.Recovers (f.functor ⋙ R)) :
    (r.image k).Recovers R := by
  intro i x y
  simpa only [SlotAcyclic,List.map_cons,List.map_nil,RayData.image_rayCut] using
    h.slotAcyclic (fun f hp => h' f hp i x y)

variable [Finite I]

lemma high {Q : U → Prop} (h' : ∀ f : TMap T U, p f → ∀ᶠ x in r.high, Q (f x)) :
    ∀ᶠ d in (r.image k).high, Q d := by
  rw [RayData.eventually_high]
  intro d c
  obtain ⟨f,x,rfl,rfl,hp⟩ := h d
  simpa only [RayData.image_bump,f.add] using r.eventually_high.mp (h' f hp) x c

lemma sound (h' : ∀ f : TMap T U, p f → r.Sound (f.functor ⋙ R)) :
    (r.image k).Sound R :=
  ⟨h.recovers (fun f hp => (h' f hp).recovers), h.high (Q := fun d => InZero (R.obj d))
    (fun f hp => (h' f hp).high)⟩

end SliceCover
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
