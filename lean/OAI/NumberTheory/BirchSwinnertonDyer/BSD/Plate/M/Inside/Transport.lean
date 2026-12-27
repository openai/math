module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Cross

/-!
# Transporting edges through Tate twists

`Tr x y f g`: square between extension classes x,y, with
y retwisted; vertical arrows f (quotient), g (kernel).
These squares compose by adding twists.

This is used in stabilization, where pad lines are Tate
in realization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

open Cord Function

variable {X X' Y Y' Z Z' : CR} {n m k : ℤ}

namespace CM

/-! ## Plain (no twist) squares -/

def Sq (x : X.Ext X') (y : Y.Ext Y') (f : X ⇒ᶜ Y) (g : X' ⇒ᶜ Y') :=
  g.push x = f.pull y

variable {x : X.Ext X'} {y : Y.Ext Y'} {z : Z.Ext Z'}

lemma Sq.trans {f : X ⇒ᶜ Y} {g : X' ⇒ᶜ Y'} {p : Y ⇒ᶜ Z} {q : Y' ⇒ᶜ Z'}
    (a : Sq x y f g) (b : Sq y z p q) : Sq x z (p ⊚ f) (q ⊚ g) := by
  rw [Sq,← push_push,a,push_pull,b,pull_pull]

lemma Sq.final {p : Y ⇒ᶜ Z} {q : Y' ⇒ᶜ Z'}
    (b : Sq y z p q) (h : Bijective q) (x : X.Ext X') (f : X ⇒ᶜ Y) (g : X' ⇒ᶜ Y') :
    Sq x y f g ↔ Sq x z (p ⊚ f) (q ⊚ g) := by
  rw [Sq,Sq,← (push_inj h).eq_iff,push_pull,b,push_push,pull_pull]

/-! ## Twisting -/

def twist (f : X ⇒ᶜ Y) (n) : X.twist n ⇒ᶜ Y.twist n :=
  ⟨f.lin,f.hom.twist n⟩

def rise (f : X ⇒ᶜ Y.twist n) (a b) (h : n+a=b) :
    X.twist a ⇒ᶜ Y.twist b :=
  ⟨f.lin,f.hom.raise a b h⟩

@[simp] lemma twist_apply (f : X ⇒ᶜ Y) (n x) : f.twist n x = f x := rfl

@[simp] lemma rise_apply (f : X ⇒ᶜ Y.twist n) (a b h x) : f.rise a b h x = f x := rfl

def warm (X : CR) : X ⇒ᶜ X.twist 0 :=
  ⟨LinearMap.id,(over_twist_zero X).symm⟩

def cool (X : CR) : X.twist 0 ⇒ᶜ X :=
  ⟨LinearMap.id,over_twist_zero X⟩

def combine (X : CR) (a b c) (h : a+b=c) :
    (X.twist a).twist b ⇒ᶜ X.twist c :=
  ⟨LinearMap.id,over_twist_twist X a b c h⟩

def double (X : CR) (a b c) (h : a+b=c) :
    X.twist c ⇒ᶜ (X.twist a).twist b :=
  ⟨LinearMap.id,(over_twist_twist X a b c h).symm⟩

@[simp] lemma warm_apply (x) : warm X x = x := rfl
@[simp] lemma cool_apply (x) : cool X x = x := rfl
@[simp] lemma combine_apply (a b c h x) : combine X a b c h x = x := rfl
@[simp] lemma double_apply (a b c h x) : double X a b c h x = x := rfl

lemma Sq.twist {f : X ⇒ᶜ Y} {g : X' ⇒ᶜ Y'} (p : Sq x y f g) (n) :
    Sq (Ext.twist n x) (Ext.twist n y) (f.twist n) (g.twist n) := by
  have a : Ext.twist n (g.push x) = (g.twist n).push (Ext.twist n x) :=
    g.hom.twist_push ..
  have b : Ext.twist n (f.pull y) = (f.twist n).pull (Ext.twist n y) :=
    f.hom.twist_pull ..
  rw [Sq,← a,← b,p]

-- Like Cord.Ext.slide_mk.
lemma warm_sq (x : X.Ext X') :
    Sq x (Ext.twist 0 x) (warm X) (warm X') := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [Sq,Ext.twist_mk,push,pull,Hom.push_mk,Hom.pull_mk]
  exact congrArg _ (Edge.ext fun _ _ => by
    simp only [Edge.pre_apply,Edge.post_apply,warm, LinearMap.baseChange_id]
    rfl)

lemma combine_sq (x : X.Ext X') (a b c) (h : a+b=c) :
    Sq (Ext.twist b (Ext.twist a x)) (Ext.twist c x)
      (combine X a b c h) (combine X' a b c h) := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [Sq,Ext.twist_mk,Ext.twist_mk,Ext.twist_mk,push,pull,Hom.push_mk,Hom.pull_mk]
  exact congrArg _ (Edge.ext fun _ _ => by
    simp only [Edge.pre_apply,Edge.post_apply,combine, LinearMap.baseChange_id]
    rfl)

end CM

namespace Stable

def Tr (x : X.Ext X') (y : Y.Ext Y') (f : X ⇒ᶜ Y.twist n) (g : X' ⇒ᶜ Y'.twist n) :=
  CM.Sq x (Ext.twist n y) f g

namespace Tr

open CM

variable {x : X.Ext X'} {y : Y.Ext Y'} {z : Z.Ext Z'}
  {f : X ⇒ᶜ Y.twist n} {g : X' ⇒ᶜ Y'.twist n}
  {a : Y ⇒ᶜ Z.twist m} {b : Y' ⇒ᶜ Z'.twist m}
  {c : X ⇒ᶜ Z.twist k} {d : X' ⇒ᶜ Z'.twist k}

lemma congr (p : Tr x z c d) {c' : X ⇒ᶜ Z.twist n} {d' : X' ⇒ᶜ Z'.twist n}
    (h : k = n) (e : ∀ x, c x = c' x) (e' : ∀ x, d x = d' x) :
    Tr x z c' d' := by subst n; rwa [← CM.ext e, ← CM.ext e']

lemma plain (f : X ⇒ᶜ Y) (g : X' ⇒ᶜ Y') :
    Tr x y (warm _ ⊚ f) (warm _ ⊚ g) ↔ g.push x = f.pull y :=
  ((warm_sq y).final bijective_id ..).symm

lemma slide {y : Y.Ext (Y'.twist m)} (f : X ⇒ᶜ Y.twist n) (h : m+n=k)
    (x : X.Ext (Y'.twist k)) :
    Tr x y f (double Y' m n k h) ↔ x = f.pull (Ext.slide n k h y) := by
  rw [Tr,Sq, ← (push_inj (f := combine Y' m n k h) bijective_id).eq_iff,
    push_pull, push_push]
  change (CM.id _).push x = _ ↔ _
  rw [id_push]; rfl

lemma rise (q : Tr y z a b) (n k) (h : m+n=k) :
    Sq (Ext.twist n y) (Ext.twist k z) (a.rise n k h) (b.rise n k h) :=
  (Sq.twist q n).trans (combine_sq z m n k h)

lemma trans (p : Tr x y f g) (q : Tr y z a b) (h : m+n=k)
    (e : ∀ x, a (f x) = c x) (e' : ∀ x, b (g x) = d x) :
    Tr x z c d :=
  congr (Sq.trans p (q.rise n k h)) rfl e e'

lemma via (p : Tr x z c d) (q : Tr y z a b) (u : Bijective b)
    (h : m+n=k) (e : ∀ x, a (f x) = c x) (e' : ∀ x, b (g x) = d x) :
    Tr x y f g :=
  ((q.rise n k h).final u ..).mpr (p.congr rfl (fun x => (e x).symm) (fun x => (e' x).symm))

/-- Fill in the top horizontal arrow of a square. -/
lemma square {W W' : CR} {w : W.Ext W'} {s} {i : X ⇒ᶜ W.twist s} {j : X' ⇒ᶜ W'.twist s}
    {a' : W ⇒ᶜ Z.twist k} {b' : W' ⇒ᶜ Z'.twist k}
    (left : Tr x w i j) (right : Tr y z a b) (u : Bijective b)
    (bottom : Tr w z a' b')
    (h : m+n=k+s) (e : ∀ x, a (f x) = a' (i x)) (e' : ∀ x, b (g x) = b' (j x)) :
    Tr x y f g :=
  via (Sq.trans left (bottom.rise _ _ rfl)) right u h e e'

lemma add {x' y'} (p : Tr x y f g) (p' : Tr x' y' f g) :
    Tr (x+x') (y+y') f g := by rw [Tr,Sq,map_add,map_add,map_add,p,p']

lemma sign (p : Tr x y f g) (i : ℤ) : Tr (tw i x) (tw i y) f g := by
  rw [Tr,Sq,map_tw,map_tw,map_tw,p]

lemma zero (f : X ⇒ᶜ Y.twist n) (g : X' ⇒ᶜ Y'.twist n) : Tr 0 0 f g := by
  rw [Tr,Sq,map_zero,map_zero,map_zero]

lemma exists_left (f : X ⇒ᶜ Y.twist n) (u : Bijective g) (y : Y.Ext Y') :
    ∃ x, Tr x y f g := by
  obtain ⟨i,e,-⟩ := inv_exists u
  exact ⟨i.push (f.pull (Ext.twist _ y)),by rw [Tr,Sq,push_push,e,id_push]⟩

lemma left_eq {x'} (p : Tr x y f g) (p' : Tr x' y f g) (u : Bijective g) :
    x = x' := push_inj u (by rw [p,p'])

lemma right_eq {y'} (p : Tr x y f g) (p' : Tr x y' f g) (u : Bijective f) :
    y = y' := (Ext.twist n).injective (pull_inj u (by rw [← p, ← p']))

end Tr
end Stable

open Mesh
open scoped TensorProduct

/-- The Tate cord ℚ(-n). -/
abbrev Coat (n : ℤ) := tate meshQ (-n)

namespace CM

def tailOut (X : CR) (n) : X.tensor (Coat n) ⇒ᶜ X.twist (-n) :=
  ⟨TensorProduct.rid ℚ X.space,over_tate_right X (-n)⟩

def tail (X : CR) (n) : X ⇒ᶜ (X.tensor (Coat n)).twist n :=
  ⟨(TensorProduct.rid ℚ X.space).symm,
    ((over_tate_right X (-n)).symm.twist n).comp
      (Over.twist_cancel X _ _ (neg_add_cancel n)).symm⟩

lemma tail_bij (X n) : Bijective (tail X n) :=
  (TensorProduct.rid ℚ X.space).symm.bijective

lemma tailOut_bij (X n) : Bijective (tailOut X n) :=
  (TensorProduct.rid ℚ X.space).bijective

lemma tail_apply (X : CR) (n x) : tail X n x = x ⊗ₜ[ℚ] (1 : ℚ) := rfl

def tensorLeft (f : X ⇒ᶜ Y) (Z : CR) : Z.tensor X ⇒ᶜ Z.tensor Y :=
  ⟨f.lin.lTensor Z.space,f.hom.lTensor Z⟩

lemma tensorLeft_apply (f : X ⇒ᶜ Y) (Z z x) :
    f.tensorLeft Z (z ⊗ₜ[ℚ] x) = z ⊗ₜ[ℚ] f x :=
  LinearMap.lTensor_tmul ..

lemma tensorLeft_bij {f : X ⇒ᶜ Y} (h : Bijective f) (Z : CR) :
    Bijective (f.tensorLeft Z) :=
  ((LinearEquiv.ofBijective f.lin h).lTensor Z.space).bijective

def insertR (f : Coat n ⇒ᶜ X) (Y : CR) : Y ⇒ᶜ (Y.tensor X).twist n :=
  (f.tensorLeft Y).twist n ⊚ tail Y n

lemma insertR_apply (f : Coat n ⇒ᶜ X) (Y y) : f.insertR Y y = y ⊗ₜ[ℚ] f (1 : ℚ) :=
  tensorLeft_apply ..

lemma insertR_bij {f : Coat n ⇒ᶜ X} (h : Bijective f) (Y : CR) : Bijective (f.insertR Y) :=
  (tensorLeft_bij h Y).comp (tail_bij Y n)

def flip (X Y : CR) : X.tensor Y ⇒ᶜ Y.tensor X :=
  ⟨TensorProduct.comm ℚ X.space Y.space,over_comm X Y⟩

def insertL (f : Coat n ⇒ᶜ X) (Y : CR) : Y ⇒ᶜ (X.tensor Y).twist n :=
  (flip Y X).twist n ⊚ f.insertR Y

lemma insertL_apply (f : Coat n ⇒ᶜ X) (Y y) : f.insertL Y y = f (1 : ℚ) ⊗ₜ[ℚ] y := by
  rw [insertL,comp_apply,insertR_apply]
  exact TensorProduct.comm_tmul ..

lemma insertL_bij {f : Coat n ⇒ᶜ X} (h : Bijective f) (Y : CR) : Bijective (f.insertL Y) :=
  (TensorProduct.comm ℚ Y.space X.space).bijective.comp (insertR_bij h Y)

end CM

namespace Stable.Tr

open CM

lemma refl (x : X.Ext Y) : Tr x x (warm _) (warm _) := warm_sq x


lemma tail (x : X.Ext Y) (n) :
    Tr x (Ext.tensorRight (Coat n) x) (CM.tail X n) (CM.tail Y n) := by
  have op : Tr (Ext.tensorRight (Coat n) x) x (tailOut X n) (tailOut Y n) :=
    Ext.tensorRight_tate ..
  exact (refl x).via op (tailOut_bij ..) (neg_add_cancel n)
    (TensorProduct.rid ℚ X.space).apply_symm_apply
    (TensorProduct.rid ℚ Y.space).apply_symm_apply

lemma insertR (x : X.Ext Y) (f : Coat n ⇒ᶜ Z) :
    Tr x (Ext.tensorRight Z x) (f.insertR X) (f.insertR Y) :=
  (tail x n).trans ((plain (f.tensorLeft X) (f.tensorLeft Y)).mpr (f.hom.tensorRight_nat x))
    (zero_add _) (fun _ => rfl) (fun _ => rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Tr
