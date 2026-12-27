module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geo
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Maps of cords

Bundled notation specialized to the rational mesh. Some linear algebra,
split sequences and extension operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

open Function Cord Mesh

abbrev CR := Cord meshQ

structure CM (X Y : CR) where
  lin : X.space →ₗ[ℚ] Y.space
  hom : X.HomQ Y lin

scoped infixr:25 " ⇒ᶜ " => CM

variable {X Y Z W : CR}

namespace CM

lemma lin_inj : Injective (@lin X Y) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

instance : FunLike (CM X Y) X.space Y.space :=
  ⟨fun f => f.lin, fun _ _ h => lin_inj (DFunLike.coe_injective h)⟩
instance : LinearMapClass (CM X Y) ℚ X.space Y.space where
  map_add f := map_add f.lin
  map_smulₛₗ f := map_smul f.lin

-- Direct instances help when space instances are found via the underlying DG.
instance : AddMonoidHomClass (CM X Y) X.space Y.space := inferInstance
instance : MulActionHomClass (CM X Y) ℚ X.space Y.space := inferInstance

@[ext] lemma ext {f g : X ⇒ᶜ Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

@[simp] lemma lin_apply (f : X ⇒ᶜ Y) (x) : f.lin x = f x := rfl

@[simp] lemma mk_apply (f) (h : X.HomQ Y f) (x) : mk f h x = f x := rfl

instance : Zero (X ⇒ᶜ Y) where
  zero := ⟨0,hom_zero ..⟩
instance : Add (X ⇒ᶜ Y) where
  add f g := ⟨f.lin + g.lin, f.hom.add g.hom⟩
instance : Neg (X ⇒ᶜ Y) where
  neg f := ⟨- f.lin, f.hom.neg⟩
instance : AddCommGroup (X ⇒ᶜ Y) where
  sub f g := ⟨f.lin - g.lin, f.hom.sub g.hom⟩
  add_assoc f g h := lin_inj (add_assoc f.lin g.lin h.lin)
  zero_add f := lin_inj (zero_add f.lin)
  add_zero f := lin_inj (add_zero f.lin)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := lin_inj (neg_add_cancel f.lin)
  sub_eq_add_neg f g := lin_inj (sub_eq_add_neg f.lin g.lin)
  add_comm f g := lin_inj (add_comm f.lin g.lin)

instance : SMul ℚ (X ⇒ᶜ Y) := ⟨fun a f => ⟨a • f.lin, f.hom.smul a⟩⟩
instance : Module ℚ (X ⇒ᶜ Y) :=
  Injective.module ℚ (AddMonoidHom.mk' lin fun _ _ => rfl) lin_inj fun _ _ => rfl

def eval (x : X.space) : (X ⇒ᶜ Y) →+ Y.space :=
  AddMonoidHom.mk' (· x) (fun _ _ => rfl)

@[simp] lemma zero_apply (x) : (0 : X ⇒ᶜ Y) x = 0 := rfl
@[simp] lemma add_apply (f g : X ⇒ᶜ Y) (x) : (f+g) x = f x + g x := rfl
@[simp] lemma neg_apply (f : X ⇒ᶜ Y) (x) : (-f) x = -f x := rfl
@[simp] lemma sub_apply (f g : X ⇒ᶜ Y) (x) : (f-g) x = f x - g x := rfl
@[simp] lemma smul_apply (r : ℚ) (f : X ⇒ᶜ Y) (x) : (r • f) x = r • f x := rfl
@[simp] lemma zsmul_apply (r : ℤ) (f : X ⇒ᶜ Y) (x) : (r • f) x = r • f x :=
  map_zsmul (eval x) r f

lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → X ⇒ᶜ Y) (x) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (eval x) f s

def id (X : CR) : X ⇒ᶜ X :=
  ⟨LinearMap.id, hom_id _⟩

def comp (g : Y ⇒ᶜ Z) (f : X ⇒ᶜ Y) : X ⇒ᶜ Z :=
  ⟨g.lin ∘ₗ f.lin, g.hom.comp f.hom⟩

end CM

scoped infixr:90 " ⊚ " => CM.comp

namespace CM

@[simp] lemma id_apply (x) : id X x = x := rfl
@[simp] lemma comp_apply (g : Y ⇒ᶜ Z) (f : X ⇒ᶜ Y) (x) : (g ⊚ f) x = g (f x) := rfl

@[simp] lemma id_comp (f : X ⇒ᶜ Y) : id _ ⊚ f = f := rfl
@[simp] lemma comp_id (f : X ⇒ᶜ Y) : f ⊚ id _ = f := rfl

lemma assoc (f : Y ⇒ᶜ Z) (g : X ⇒ᶜ Y) (h : W ⇒ᶜ X) :
    (f ⊚ g) ⊚ h = f ⊚ g ⊚ h := rfl

variable (f f' : CM Y Z) (g g' : CM X Y)

@[simp] lemma zero_comp : (0 : Y ⇒ᶜ Z) ⊚ g = 0 := rfl
@[simp] lemma add_comp : (f+f') ⊚ g = f ⊚ g + f' ⊚ g := rfl
@[simp] lemma neg_comp : (-f) ⊚ g = -(f ⊚ g) := rfl
@[simp] lemma sub_comp : (f-f') ⊚ g = f ⊚ g - f' ⊚ g := rfl

@[simp] lemma comp_zero : f ⊚ (0 : X ⇒ᶜ Y) = 0 := by ext; simp
@[simp] lemma comp_add : f ⊚ (g+g') = f ⊚ g + f ⊚ g' := by ext; simp
@[simp] lemma comp_neg : f ⊚ (-g) = -(f ⊚ g) := by ext; simp
@[simp] lemma comp_sub : f ⊚ (g-g') = f ⊚ g - f ⊚ g' := by ext; simp

def pull (p : X ⇒ᶜ Y) : Y.Ext Z →ₗ[ℚ] X.Ext Z := p.hom.pull
def push (p : X ⇒ᶜ Y) : Z.Ext X →ₗ[ℚ] Z.Ext Y := p.hom.push

lemma push_pull (h : W ⇒ᶜ X) (x : X.Ext Y) :
    f.push (h.pull x) = h.pull (f.push x) :=
  f.hom.push_pull h.hom x

lemma push_push (x : W.Ext X) : f.push (g.push x) = (f ⊚ g).push x :=
  f.hom.push_push g.hom x

lemma pull_pull (x : Z.Ext W) : g.pull (f.pull x) = (f ⊚ g).pull x :=
  g.hom.pull_pull f.hom x

@[simp] lemma id_push (x : W.Ext X) : (id _).push x = x := Hom.push_id x
@[simp] lemma id_pull (x : X.Ext W) : (id _).pull x = x := Hom.pull_id x
@[simp] lemma zero_push (x : W.Ext Y) : (0 : Y ⇒ᶜ Z).push x = 0 := Hom.push_zero _ x
@[simp] lemma zero_pull (x : Z.Ext W) : (0 : Y ⇒ᶜ Z).pull x = 0 := Hom.pull_zero _ x

@[simp] lemma add_push (x : W.Ext Y) : (f+f').push x = f.push x + f'.push x :=
  f.hom.push_add f'.hom x
@[simp] lemma sub_push (x : W.Ext Y) : (f-f').push x = f.push x - f'.push x :=
  f.hom.push_sub f'.hom x
@[simp] lemma neg_push (x : W.Ext Y) : (-f).push x = -f.push x :=
  f.hom.push_neg x
@[simp] lemma add_pull (x : Z.Ext W) : (f+f').pull x = f.pull x + f'.pull x :=
  f.hom.pull_add f'.hom x
@[simp] lemma sub_pull (x : Z.Ext W) : (f-f').pull x = f.pull x - f'.pull x :=
  f.hom.pull_sub f'.hom x

@[simp] lemma neg_pull (x : Z.Ext W) : (-f).pull x = -f.pull x :=
  f.hom.pull_neg x

variable {f f' g g'}

/-- A section (split mono). -/
def Sect (f : X ⇒ᶜ Y) := ∃ r, r ⊚ f = id X

lemma sect_id (X) : (id X).Sect := ⟨id X,rfl⟩

lemma Sect.comp (hf : f.Sect) (hg : g.Sect) : (f ⊚ g).Sect := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,k⟩ := hg
  exact ⟨b ⊚ a, by rw [assoc, ← assoc a, h, id_comp, k]⟩

lemma Sect.of_comp (h : (f ⊚ g).Sect) : g.Sect := by
  obtain ⟨a,k⟩ := h
  exact ⟨a ⊚ f, k⟩

lemma Sect.cancel (hf : f.Sect) (h : f ⊚ g = f ⊚ g') : g = g' := by
  obtain ⟨a,k⟩ := hf
  rw [← id_comp g, ← id_comp g', ← k, assoc, assoc, h]

lemma Sect.inj (hf : f.Sect) : Injective f := by
  obtain ⟨a,k⟩ := hf
  exact LeftInverse.injective (g := a) (fun x => DFunLike.congr_fun k x)

lemma Sect.push (hf : f.Sect) : Injective (f.push (Z := X)) := by
  obtain ⟨a,k⟩ := hf
  exact LeftInverse.injective (g := a.push) fun x => by rw [push_push,k,id_push]


lemma inv_exists (h : Bijective f) : ∃ i, f ⊚ i = id Z ∧ i ⊚ f = id Y := by
  let u := LinearEquiv.ofBijective f.lin h
  have hu : Y.OverQ Z u := f.hom
  exact ⟨⟨u.symm, hu.symm⟩, ext (u.apply_symm_apply ·), ext (u.symm_apply_apply ·)⟩

lemma sect_bij (h : Bijective f) : f.Sect :=
  let ⟨i,_,k⟩ := inv_exists h
  ⟨i,k⟩

lemma factor (h : Injective f) (p : W ⇒ᶜ Z) (hp : ∀ x, ∃ y, f y = p x) :
    ∃ r, f ⊚ r = p := by
  choose t ht using hp
  let l := AddMonoidHom.mk' t (fun _ _ => h (by simp [ht]))
  refine ⟨⟨l.toRatLinearMap, f.hom.of_injective (fun _ => h) ?_⟩,ext ht⟩
  exact p.hom.congr_apply (fun _ x => (ht x).symm)

/-- Split short exact. -/
structure Back (g : X ⇒ᶜ Y) (f : Y ⇒ᶜ Z) : Prop where
  sect : g.Sect
  ex : Exact g f
  surj : Surjective f

namespace Back

variable (h : Back g f)
include h

lemma zero : f ⊚ g = 0 :=
  ext fun x => (h.ex _).mpr ⟨x,rfl⟩

lemma lift (p : W ⇒ᶜ Y) (hp : f ⊚ p = 0) : ∃ r, g ⊚ r = p :=
  factor h.sect.inj p (fun x => (h.ex _).mp (DFunLike.congr_fun hp x))

lemma desc (p : Y ⇒ᶜ W) (hp : p ⊚ g = 0) : ∃ r, r ⊚ f = p := by
  have seq : X.SeqQ Y Z g.lin f.lin :=
    ⟨g.hom,f.hom, fun _ => h.sect.inj, fun _ => h.ex, fun _ => h.surj⟩
  obtain ⟨r,m,k⟩ := seq.desc p.hom (fun _ x => DFunLike.congr_fun hp x)
  exact ⟨⟨r (),m⟩,ext (k ())⟩

lemma contracting : ∃ a b, a ⊚ g = id X ∧ g ⊚ a + b ⊚ f = id Y ∧ f ⊚ b = id Z := by
  obtain ⟨a,k⟩ := h.sect
  obtain ⟨b,t⟩ := h.desc (id Y - g ⊚ a) (by rw [sub_comp,id_comp,assoc,k,comp_id,sub_self])
  have e : (f ⊚ b) ⊚ f = id Z ⊚ f := by
    rw [assoc,t,comp_sub,← assoc,h.zero]
    simp
  refine ⟨a,b,k,by rw [t,add_sub_cancel], ext fun z => ?_⟩
  obtain ⟨y,rfl⟩ := h.surj z
  exact DFunLike.congr_fun e y

lemma edge (x : W.Ext Y) (hx : f.push x = 0) : ∃ y, g.push y = x := by
  obtain ⟨a,b,_,k,_⟩ := h.contracting
  refine ⟨a.push x, ?_⟩
  rw [push_push, show g ⊚ a = id Y - b ⊚ f from eq_sub_of_add_eq k,
    sub_push,id_push,← push_push,hx,map_zero,sub_zero]

omit h in
lemma of_contracting {a : Y ⇒ᶜ X} {b : Z ⇒ᶜ Y}
    (z : f ⊚ g = 0) (p : a ⊚ g = id X) (q : g ⊚ a + b ⊚ f = id Y) (r : f ⊚ b = id Z) :
    Back g f := by
  refine ⟨⟨_,p⟩, fun y => ⟨fun e => ⟨a y,?_⟩,?_⟩, fun x => ⟨b x,DFunLike.congr_fun r x⟩⟩
  · simpa [e] using DFunLike.congr_fun q y
  rintro ⟨x,rfl⟩
  exact DFunLike.congr_fun z x

end Back

/-! Extension sequences -/

abbrev Sequence (g : X ⇒ᶜ Y) (f : Y ⇒ᶜ Z) : Prop :=
  X.SeqQ Y Z g.lin f.lin

namespace Sequence

variable (s : Sequence g f)
include s

lemma square {A B C : CR} {p : A ⇒ᶜ B} {q : B ⇒ᶜ C} (t : Sequence p q)
    (a : X ⇒ᶜ A) (b : Y ⇒ᶜ B) (c : Z ⇒ᶜ C)
    (l : b ⊚ g = p ⊚ a) (r : c ⊚ f = q ⊚ b) :
    a.push s.cls = c.pull t.cls := by
  exact s.naturality t a.hom b.hom c.hom
    (fun _ x => DFunLike.congr_fun l x) (fun _ x => DFunLike.congr_fun r.symm x)

lemma cls_zero (e : s.cls = 0) : g.Sect := by
  obtain ⟨r,h,k⟩ := s.cls_zero_iff_left.mp e
  exact ⟨⟨r (),h⟩,ext (k ())⟩

lemma pull_cls_zero : f.pull s.cls = 0 := s.right_pull_cls

end Sequence

def pair (p : X ⇒ᶜ Y) (q : X ⇒ᶜ Z) : X ⇒ᶜ Y.prod Z :=
  ⟨p.lin.prod q.lin,p.hom.prod q.hom⟩

@[simp] lemma pair_apply (p : X ⇒ᶜ Y) (q : X ⇒ᶜ Z) (x) :
    pair p q x = (p x,q x) := rfl

/--
Given the exact triangle `A → T → L → A`, a map `p` killed by `L → A`
lifts through `T` if we have `w : T → K` invertible on the image of `A`.
-/
lemma lift_triad {A T L K : CR} {j : A ⇒ᶜ T} {i : T ⇒ᶜ L} {h : L ⇒ᶜ A}
    (ex : Exact j i) (ey : Exact i h)
    (w : T ⇒ᶜ K) (surj : Surjective (w ⊚ j))
    (ker : ∀ a, w (j a) = 0 → j a = 0) (p : X ⇒ᶜ L) (hp : h ⊚ p = 0) :
    ∃ r, i ⊚ r = p := by
  have inj : Injective (pair i w) := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨a,rfl⟩ := (ex t).mp (congrArg Prod.fst ht)
    exact ker a (congrArg Prod.snd ht)
  have rng (x) : ∃ t, pair i w t = pair p 0 x := by
    obtain ⟨t,ht⟩ := (ey (p x)).mp (DFunLike.congr_fun hp x)
    obtain ⟨a,ha⟩ := surj (w t)
    change w (j a) = _ at ha
    exact ⟨t-j a, by simp [ht,ha,(ex _).mpr ⟨a,rfl⟩]⟩
  obtain ⟨r,e⟩ := factor inj _ rng
  exact ⟨r,ext (fun x => congrArg Prod.fst (DFunLike.congr_fun e x))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.CM
