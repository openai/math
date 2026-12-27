module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push

/-!
# Cartesian squares of increases
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

variable {T C D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Category* D]

def stepR (d : T) (p : Cut T) : d ⟶ d + p.val :=
  homOfLE (le_add_of_nonneg_right p.2)

def stepL (d : T) (p q : Cut T) : d + q.val ⟶ d + p.val + q.val :=
  homOfLE (add_le_add_left (le_add_of_nonneg_right p.2) _)


def CartSq (F : T ⥤ C) (p q : Cut T) : Prop :=
  ∀ d, IsPullback
    (F.map (stepR d p)) (F.map (stepR d q))
    (F.map (stepR _ q)) (F.map (stepL d p q))

def CoCartSq (F : T ⥤ C) (p q : Cut T) : Prop :=
  ∀ d, IsPushout
    (F.map (stepR d p)) (F.map (stepR d q))
    (F.map (stepR _ q)) (F.map (stepL d p q))


variable {F : T ⥤ C} {p p' q q' : Cut T}
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]

namespace CartSq

theorem at' (h : CartSq F p q) {a b c d : T}
    (hb : a + p.val = b) (hc : a + q.val = c) (hd : b + q.val = d)
    (u : a ⟶ b) (v : a ⟶ c) (x : b ⟶ d) (y : c ⟶ d) :
    IsPullback (F.map u) (F.map v) (F.map x) (F.map y) := by
  subst d c b
  exact h a

theorem map (h : CartSq F p q) (G : C ⥤ D) [PreservesFiniteLimits G] :
    CartSq (F ⋙ G) p q := fun d => (h d).map G

theorem of_iso (h : CartSq F p q) {G : T ⥤ C} (e : F ≅ G) :
    CartSq G p q := fun d => (h d).of_iso (e.app _) (e.app _) (e.app _) (e.app _)
      (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _)

theorem symm (h : CartSq F p q) : CartSq F q p :=
  fun _ => (h.at' rfl rfl (add_right_comm ..) _ _ _ _).flip

theorem precomp (τ : TMap U T) {p q : Cut U} (h : CartSq F (τ.cut p) (τ.cut q)) :
    CartSq (τ.functor ⋙ F) p q :=
  fun _ => h.at' (τ.add _ _).symm (τ.add _ _).symm (τ.add _ _).symm _ _ _ _

theorem zero_right (F : T ⥤ C) (p : Cut T) : CartSq F p 0 := by
  have i (d) : IsIso (stepR d (0 : Cut T)) :=
    (eqToIso (show d = _ from (add_zero _).symm)).isIso_hom
  exact fun _ => .of_vert_isIso ⟨by rw [← F.map_comp, ← F.map_comp]; rfl⟩

theorem zero_left (F : T ⥤ C) (q : Cut T) : CartSq F 0 q := (zero_right F q).symm

theorem add_left (h : CartSq F p q) (k : CartSq F p' q) : CartSq F (p + p') q := by
  intro d
  let e := d + (p + p').val
  have he : d + p.val + p'.val = e := add_assoc ..
  let u : d + p.val ⟶ e :=
    homOfLE (by rw [← he]; exact le_add_of_nonneg_right p'.2)
  let v : d + p.val + q.val ⟶ e + q.val := homOfLE (add_le_add_left u.le _)
  have z := (h d).paste_horiz (k.at' he rfl rfl u _ (stepR e q) v)
  rw [← F.map_comp, ← F.map_comp] at z
  exact z

theorem add_right (h : CartSq F p q) (k : CartSq F p q') : CartSq F p (q + q') :=
  (h.symm.add_left k.symm).symm

theorem sum_left {ι : Type*} (s : Finset ι) (p : ι → Cut T)
    (h : ∀ i ∈ s, CartSq F (p i) q) : CartSq F (∑ i ∈ s, p i) q :=
  Finset.sum_induction p (fun z => CartSq F z q) (fun _ _ => add_left) (zero_left F q) h

end CartSq


namespace CoCartSq

theorem at' (h : CoCartSq F p q) {a b c d : T}
    (hb : a + p.val = b) (hc : a + q.val = c) (hd : b + q.val = d)
    (u : a ⟶ b) (v : a ⟶ c) (x : b ⟶ d) (y : c ⟶ d) :
    IsPushout (F.map u) (F.map v) (F.map x) (F.map y) := by
  subst d c b
  exact h a

theorem map (h : CoCartSq F p q) (G : C ⥤ D) [PreservesFiniteColimits G] :
    CoCartSq (F ⋙ G) p q := fun d => (h d).map G

theorem of_iso (h : CoCartSq F p q) {G : T ⥤ C} (e : F ≅ G) :
    CoCartSq G p q := fun d => (h d).of_iso (e.app _) (e.app _) (e.app _) (e.app _)
      (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _)

theorem symm (h : CoCartSq F p q) : CoCartSq F q p :=
  fun _ => (h.at' rfl rfl (add_right_comm ..) _ _ _ _).flip

theorem precomp (τ : TMap U T) {p q : Cut U} (h : CoCartSq F (τ.cut p) (τ.cut q)) :
    CoCartSq (τ.functor ⋙ F) p q :=
  fun _ => h.at' (τ.add _ _).symm (τ.add _ _).symm (τ.add _ _).symm _ _ _ _

theorem zero_right (F : T ⥤ C) (p : Cut T) : CoCartSq F p 0 := by
  have i (d) : IsIso (stepR d (0 : Cut T)) :=
    (eqToIso (show d = _ from (add_zero _).symm)).isIso_hom
  exact fun _ => .of_vert_isIso ⟨by rw [← F.map_comp, ← F.map_comp]; rfl⟩

theorem zero_left (F : T ⥤ C) (q : Cut T) : CoCartSq F 0 q := (zero_right F q).symm

theorem add_left (h : CoCartSq F p q) (k : CoCartSq F p' q) : CoCartSq F (p + p') q := by
  intro d
  let e := d + (p + p').val
  have he : d + p.val + p'.val = e := add_assoc ..
  let u : d + p.val ⟶ e :=
    homOfLE (by rw [← he]; exact le_add_of_nonneg_right p'.2)
  let v : d + p.val + q.val ⟶ e + q.val := homOfLE (add_le_add_left u.le _)
  have z := (h d).paste_horiz (k.at' he rfl rfl u _ (stepR e q) v)
  rw [← F.map_comp, ← F.map_comp] at z
  exact z

theorem add_right (h : CoCartSq F p q) (k : CoCartSq F p q') : CoCartSq F p (q + q') :=
  (h.symm.add_left k.symm).symm

theorem sum_left {ι : Type*} (s : Finset ι) (p : ι → Cut T)
    (h : ∀ i ∈ s, CoCartSq F (p i) q) : CoCartSq F (∑ i ∈ s, p i) q :=
  Finset.sum_induction p (fun z => CoCartSq F z q) (fun _ _ => add_left) (zero_left F q) h

end CoCartSq

namespace RayData

variable {I : Type*} {W : Type} [AddCommGroup W] [PartialOrder W]
variable {r : RayData I W T}

namespace Pullbacks

lemma cartSq (h : r.Pullbacks F) (i x y) :
    CartSq F (r.rayCut i false x) (r.rayCut i true y) := h i x y

lemma map (h : r.Pullbacks F) (G : C ⥤ D) [PreservesFiniteLimits G] :
    r.Pullbacks (F ⋙ G) := fun i x y => (h.cartSq i x y).map G

lemma of_iso (h : r.Pullbacks F) {G} (e : F ≅ G) :
    r.Pullbacks G := fun i x y => (h.cartSq i x y).of_iso e

lemma precomp (h : r.Pullbacks F) {J : Type*} {V : Type} [AddCommGroup V] [PartialOrder V]
    {τ : TMap U T} {s : RayData J V U} (hτ : τ.Rays s r) : s.Pullbacks (τ.functor ⋙ F) := by
  intro i x y
  obtain ⟨j,x',y',hx,hy⟩ := hτ i x y
  apply CartSq.precomp τ
  rw [hx,hy]
  exact h.cartSq j x' y'

end Pullbacks
namespace IsWeak

variable {X : Sh I T C} (h : r.IsWeak X)
include h

private lemma pair_right (i) (b : Bool) (x) (p : Cut T)
    (c : Chart I) (hb : b ∈ (c i).val) :
    CartSq (X ⋙ (evaluation _ _).obj c) p (r.rayCut i b x) ∧
      CoCartSq (X ⋙ (evaluation _ _).obj c) p (r.rayCut i b x) := by
  let G := X ⋙ (evaluation _ _).obj c
  have w (d) : IsIso (G.map (stepR d (r.rayCut i b x))) := h.invert d c i b hb x
  constructor
  · exact fun d => .of_vert_isIso ⟨by rw [← G.map_comp, ← G.map_comp]; rfl⟩
  · exact fun d => .of_vert_isIso ⟨by rw [← G.map_comp, ← G.map_comp]; rfl⟩

private lemma pair_both (i x y) (c : Chart I) :
    CartSq (X ⋙ (evaluation _ _).obj c) (r.rayCut i false x) (r.rayCut i true y) ∧
      CoCartSq (X ⋙ (evaluation _ _).obj c) (r.rayCut i false x) (r.rayCut i true y) := by
  obtain ⟨(_|_),b⟩ := (c i).2
  · have k := h.pair_right i false x (r.rayCut i true y) c b
    exact ⟨k.1.symm,k.2.symm⟩
  · exact h.pair_right _ _ _ _ c b


theorem ray_cartSq (i x y) : CartSq X (r.rayCut i false x) (r.rayCut i true y) :=
  fun d => .of_forall_isPullback_app (fun c => (h.pair_both i x y c).1 d)

theorem ray_cocartSq (i x y) : CoCartSq X (r.rayCut i false x) (r.rayCut i true y) :=
  fun d => .of_forall_isPushout_app (fun c => (h.pair_both i x y c).2 d)

theorem pullbacks [Abelian C] [Finite I] : r.Pullbacks (Γ X) :=
  fun i x y => (h.ray_cartSq i x y).map (sections I C)

end IsWeak
end RayData

theorem CartSq.sections {I : Type*} [Finite I] [Abelian C]
    {X : Sh I T C} (h : CartSq X p q) : CartSq (Γ X) p q :=
  h.map (BSD.P2.sections I C)

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
