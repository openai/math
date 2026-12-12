module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Wire.Morphism

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard

section
variable [M : World] {A B C D : Wire}

@[implicit_reducible] def Wire.pair (x : A.E) (y : B.E) : (A.prod B).E := ☆((x,y))

namespace Hom

@[implicit_reducible] def inl (A B : Wire) : Hom A (A.prod B) := ☆(AddMonoidHom.inl A.W B.W)
@[implicit_reducible] def inr (A B : Wire) : Hom B (A.prod B) := ☆(AddMonoidHom.inr A.W B.W)
@[implicit_reducible] def fst (A B : Wire) : Hom (A.prod B) A := ☆(AddMonoidHom.fst A.W B.W)
@[implicit_reducible] def snd (A B : Wire) : Hom (A.prod B) B := ☆(AddMonoidHom.snd A.W B.W)
@[implicit_reducible] def prod (f : Hom A B) (g : Hom A C) : Hom A (B.prod C) := ☆(f.prod g)
@[implicit_reducible] def coprod (f : Hom A C) (g : Hom B C) : Hom (A.prod B) C := ☆(f.coprod g)
@[implicit_reducible] def prodMap (f : Hom A C) (g : Hom B D) : Hom (A.prod B) (C.prod D) :=
  ☆(f.prodMap g)

end Hom
end

open Wire Hom
class PortKit (M : World) : Prop extends WireKit M where
  fst_pair {A B : Wire} (x y) : fst A B (pair x y) = x
  snd_pair {A B : Wire} (x y) : snd A B (pair x y) = y
  pair_fst_snd {A B : Wire} (p) : pair (fst A B p) (snd A B p) = p
  inl_apply {A B : Wire} (x) : inl A B x = pair x 0
  inr_apply {A B : Wire} (y) : inr A B y = pair 0 y
  prod_apply {A B C : Wire} (f : Hom A B) (g : Hom A C) (x) : (f.prod g) x = pair (f x) (g x)
  coprod_pair {A B C : Wire} (f : Hom A C) (g : Hom B C) (x y) :
    (f.coprod g) (pair x y) = f x + g y
  prodMap_pair {A B C D : Wire} (f : Hom A C) (g : Hom B D) (x y) :
    (f.prodMap g) (pair x y) = pair (f x) (g y)

theorem PortKit.event : ∀ᵂ M, PortKit M := by
  eventually M =>
  refine' { toWireKit := ‡WireKit.event, .. }
  all_goals transfer; intros; rfl

namespace Hom
export PortKit (fst_pair snd_pair pair_fst_snd inl_apply inr_apply prod_apply coprod_pair prodMap_pair)
attribute [simp] fst_pair snd_pair pair_fst_snd inl_apply inr_apply prod_apply coprod_pair prodMap_pair

end Hom

variable [M : World] [PortKit M] {A B C D E F : Wire}

namespace Wire

lemma ext_pair {p q : (A.prod B).E} (h : fst A B p = fst A B q) (k : snd A B p = snd A B q) :
    p = q := by
  simpa using congrArg₂ pair h k

@[simp] lemma pair_inj {x x' : A.E} {y y' : B.E} :
    pair x y = pair x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨by simpa using congrArg (fst A B) h,by simpa using congrArg (snd A B) h⟩,
   fun h => congrArg₂ pair h.1 h.2⟩

lemma surjective_pair (p : (A.prod B).E) : ∃ x y, pair x y = p :=
  ⟨_,_,pair_fst_snd p⟩

@[simp] lemma pair_zero : pair (0:A.E) (0:B.E) = 0 := ext_pair (by simp) (by simp)
@[simp] lemma pair_eq_zero {x : A.E} {y : B.E} : pair x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← pair_zero,pair_inj]
@[simp] lemma pair_add (x x' : A.E) (y y' : B.E) :
    pair x y + pair x' y' = pair (x+x') (y+y') := ext_pair (by simp) (by simp)
@[simp] lemma pair_neg (x : A.E) (y : B.E) : -pair x y = pair (-x) (-y) := ext_pair (by simp) (by simp)
@[simp] lemma pair_sub (x x' : A.E) (y y' : B.E) :
    pair x y - pair x' y' = pair (x-x') (y-y') := by simp [sub_eq_add_neg]

end Wire

namespace Hom

lemma ext_prod {f g : Hom (A.prod B) C} (h : ∀ x y, f (pair x y) = g (pair x y)) : f = g := by
  ext p
  obtain ⟨x,y,rfl⟩ := surjective_pair p
  exact h x y

@[simp] lemma fst_inl : (fst A B).comp (inl A B) = id A := by ext; simp
@[simp] lemma fst_inr : (fst A B).comp (inr A B) = 0 := by ext; simp
lemma fst_surj : Surj (fst A B) := surj_of_rightInverse fst_inl
lemma inl_inj : Inj (inl A B) := inj_of_leftInverse fst_inl
@[simp] lemma fst_prod (f : Hom C A) (g : Hom C B) : (fst A B).comp (f.prod g) = f := by
  ext; simp
@[simp] lemma coprod_inl (f : Hom A C) (g : Hom B C) : (f.coprod g).comp (inl A B) = f := by
  ext; simp
lemma fst_prodMap (f : Hom A C) (g : Hom B D) :
    (fst C D).comp (f.prodMap g) = f.comp (fst A B) := by
  apply ext_prod; simp
lemma prodMap_inl (f : Hom A C) (g : Hom B D) :
    (f.prodMap g).comp (inl A B) = (inl C D).comp f := by
  ext; simp

@[simp] lemma snd_inr : (snd A B).comp (inr A B) = id B := by ext; simp
@[simp] lemma snd_inl : (snd A B).comp (inl A B) = 0 := by ext; simp
lemma snd_surj : Surj (snd A B) := surj_of_rightInverse snd_inr
lemma inr_inj : Inj (inr A B) := inj_of_leftInverse snd_inr
@[simp] lemma snd_prod (f : Hom C A) (g : Hom C B) : (snd A B).comp (f.prod g) = g := by
  ext; simp
@[simp] lemma coprod_inr (f : Hom A C) (g : Hom B C) : (f.coprod g).comp (inr A B) = g := by
  ext; simp
lemma snd_prodMap (f : Hom A C) (g : Hom B D) :
    (snd C D).comp (f.prodMap g) = g.comp (snd A B) := by
  apply ext_prod; simp
lemma prodMap_inr (f : Hom A C) (g : Hom B D) :
    (f.prodMap g).comp (inr A B) = (inr C D).comp g := by
  ext; simp

lemma split_id (A B : Wire) :
    (inl A B).comp (fst A B) + (inr A B).comp (snd A B) = id (A.prod B) := by
  apply ext_prod; simp

lemma prodMap_comp (h : Hom C E) (k : Hom D F) (f : Hom A C) (g : Hom B D) :
    (h.prodMap k).comp (f.prodMap g) = (h.comp f).prodMap (k.comp g) := by
  apply ext_prod; simp

@[simp] lemma prodMap_id : (id A).prodMap (id B) = id (A.prod B) := by apply ext_prod; simp

lemma Inj.prodMap {f : Hom A C} {g : Hom B D} (h : Inj f) (k : Inj g) : Inj (f.prodMap g) := by
  intro p q e
  obtain ⟨x,y,rfl⟩ := surjective_pair p
  obtain ⟨u,v,rfl⟩ := surjective_pair q
  simp only [prodMap_pair,pair_inj] at e
  rw [h e.1,k e.2]

lemma Surj.prodMap {f : Hom A C} {g : Hom B D} (h : Surj f) (k : Surj g) : Surj (f.prodMap g) := by
  intro p
  obtain ⟨x,y,rfl⟩ := surjective_pair p
  obtain ⟨u,rfl⟩ := h x
  obtain ⟨v,rfl⟩ := k y
  exact ⟨_,prodMap_pair ..⟩

lemma Bij.prodMap {f : Hom A C} {g : Hom B D} (h : Bij f) (k : Bij g) : Bij (f.prodMap g) :=
  ⟨h.inj.prodMap k.inj, h.surj.prodMap k.surj⟩

lemma ses_inl_snd (A B : Wire) : SES (inl A B) (snd A B) := by
  refine ⟨inl_inj,fun p => ?_,snd_surj⟩
  obtain ⟨x,y,rfl⟩ := surjective_pair p
  simp [eq_comm]

lemma ses_inr_fst (A B : Wire) : SES (inr A B) (fst A B) := by
  refine ⟨inr_inj,fun p => ?_,fst_surj⟩
  obtain ⟨x,y,rfl⟩ := surjective_pair p
  simp [eq_comm]

end Hom

end OAI.AlgebraicGeometry.ZilberPink.Grid
