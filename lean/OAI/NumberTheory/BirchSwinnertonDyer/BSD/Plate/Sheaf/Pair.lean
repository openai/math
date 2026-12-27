module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Global

/-!
# Pairings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R S : Type} [CommRing R] [CommRing S] {i j : ℤ}
  {A : Sheaf X} {x : X}

/-- Pairing of sheaves. -/
structure Pair (A B C : Sheaf X) where
  at_ (x : X) : DG.Pair (A.stalk x) (B.stalk x) (C.stalk x)
  good' {x : X} {s t} : A.Good x s → B.Good x t →
    C.Good x (fun z => at_ z (s z) (t z))

variable {B C : Sheaf X}

namespace Pair

instance : DFunLike (A.Pair B C) X (fun x => DG.Pair (A.stalk x) (B.stalk x) (C.stalk x)) where
  coe := at_
  coe_injective := by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

@[ext] theorem ext {p q : A.Pair B C} (h : ∀ x, p x = q x) : p = q := DFunLike.ext _ _ h

@[simp] theorem mk_apply (φ : ∀ x, DG.Pair (A.stalk x) (B.stalk x) (C.stalk x)) (h z) :
    Pair.mk φ h z = φ z := rfl

@[simp] theorem at_eq (p : A.Pair B C) : p.at_ = ⇑p := rfl

theorem good (p : A.Pair B C) {s t} (hs : A.Good x s) (ht : B.Good x t) :
    C.Good x (fun z => p z (s z) (t z)) :=
  p.good' hs ht

instance : Zero (A.Pair B C) := ⟨⟨fun _ => 0,fun _ _ => C.good_zero _⟩⟩
instance : Add (A.Pair B C) :=
  ⟨fun u v => ⟨fun x => u x + v x,fun h k => (u.good h k).add (v.good h k)⟩⟩
instance : Neg (A.Pair B C) :=
  ⟨fun u => ⟨fun x => -u x,fun h k => (u.good h k).neg⟩⟩
instance : _root_.Sub (A.Pair B C) :=
  ⟨fun u v => ⟨fun x => u x - v x,fun h k => (u.good h k).sub (v.good h k)⟩⟩
instance : SMul ℕ (A.Pair B C) :=
  ⟨fun n u => ⟨fun x => n • u x,fun h k => (u.good h k).nsmul n⟩⟩
instance [∀ x, Module R (C.stalk x)] [C.Linear R] : SMul R (A.Pair B C) :=
  ⟨fun r u => ⟨fun x => r • u x,fun h k => (u.good h k).smul r⟩⟩

instance : AddCommGroup (A.Pair B C) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [∀ x, Module R (C.stalk x)] [C.Linear R] : Module R (A.Pair B C) :=
  Function.Injective.module R
    (⟨⟨DFunLike.coe,rfl⟩, fun _ _ => rfl⟩ : A.Pair B C →+ (∀ x : X, DG.Pair (A.stalk x) (B.stalk x) (C.stalk x)))
    DFunLike.coe_injective (fun _ _ => rfl)

def eval (x : X) : A.Pair B C →+ DG.Pair (A.stalk x) (B.stalk x) (C.stalk x) where
  toFun u := u x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem zero_apply (x₀ : X) : (0 : A.Pair B C) x₀ = 0 := rfl
@[simp] theorem add_apply (u v : A.Pair B C) (x : X) : (u+v) x = u x + v x := rfl
@[simp] theorem neg_apply (u : A.Pair B C) (x : X) : (-u) x = -u x := rfl
@[simp] theorem sub_apply (u v : A.Pair B C) (x : X) : (u-v) x = u x - v x := rfl
@[simp] theorem nsmul_apply (n : ℕ) (u : A.Pair B C) (x : X) : (n • u) x = n • u x := rfl
@[simp] theorem smul_apply [∀ x, Module R (C.stalk x)] [C.Linear R] (r : R) (u : A.Pair B C) (x : X) :
    (r • u) x = r • u x := rfl
@[simp] theorem tw_apply (k) (u : A.Pair B C) (x : X) : tw k u x = tw k (u x) :=
  map_tw (eval x) _ _
@[simp] theorem sum_apply {I : Type*} (s : Finset I) (u : I → A.Pair B C) (x : X) :
    (∑ j ∈ s, u j) x = ∑ j ∈ s, u j x :=
  map_sum (eval x) _ _

variable (p : A.Pair B C)

theorem move {x' : X} (e : x = x') (a b) :
    C.move e (p x a b) = p x' (A.move e a) (B.move e b) := by subst x'; rfl

def Γ : DG.Pair A.Γ B.Γ C.Γ :=
  Sheaf.Γ.liftPair (fun x => (p x).comp (A.eval x) (B.eval x))
    (fun s t _ => p.good (s.good _) (t.good _))

@[simp] theorem Γ_apply (s t z) : p.Γ s t z = p z (s z) (t z) := rfl

def left (s) (hs : A.Γ.Deg i s) (cs : A.Γ.Cycle s) : B.Hom C i where
  at_ x := (p x).left (s x) ((A.eval x).deg₀ hs) ((A.eval x).cycle cs)
  good' h := p.good (s.good _) h

@[simp] theorem left_apply (s) (hs : A.Γ.Deg i s) (cs z b) :
    p.left s hs cs z b = p z (s z) b := rfl

theorem left_Γ (s) (hs : A.Γ.Deg i s) (cs) :
    (p.left s hs cs).Γ = p.Γ.left s hs cs := rfl

def flip : B.Pair A C where
  at_ x := (p x).flip
  good' {x s t} hs ht := by
    apply hs.of_deg (fun s => C.Good x (fun z => (p z).flip (s z) (t z)))
    · exact fun _ _ _ e h => h.congr (e.mono fun z hz => by rw [hz])
    · intro s s' _ _ h h'
      simp only [Pi.add_apply,map_add,AddMonoidHom.add_apply]
      exact h.add h'
    · intro i s hs ds
      simp only [(p _).flip_left (ds _)]
      exact p.good (ht.par i) hs

@[simp] theorem flip_apply (z) : p.flip z = (p z).flip := rfl

@[simp] theorem flip_flip : p.flip.flip = p := ext fun _ => DG.Pair.flip_flip _

theorem flip_Γ : p.flip.Γ = p.Γ.flip := by
  ext s t z
  induction s using DG.induction with
  | deg i s hs =>
    rw [p.Γ.flip_left hs]
    simp [(p z).flip_left ((Sheaf.Γ.deg_iff _).mp hs z)]
  | add s s' h h' =>
    simp only [map_add,AddMonoidHom.add_apply,Sheaf.Γ.add_apply]
    rw [h,h']

def right (t) (ht : B.Γ.Deg i t) (ct : B.Γ.Cycle t) : A.Hom C i :=
  p.flip.left t ht ct

@[simp] theorem right_apply (t) (ht : B.Γ.Deg i t) (ct z a) :
    p.right t ht ct z a = p z ((A.stalk z).par i a) (t z) :=
  (p z).flip_left ((B.eval z).deg₀ ht) a

theorem right_Γ (t) (ht : B.Γ.Deg i t) (ct) :
    (p.right t ht ct).Γ = p.Γ.right t ht ct := by rw [right,left_Γ,flip_Γ]; rfl

section Composition

variable {A' B' C' : Sheaf X} {k : ℤ}

def compose (u : A'.Hom A i) (v : B'.Hom B j) (w : C.Hom C' k) (e : i+j+k = 0) :
    A'.Pair B' C' where
  at_ x := (p x).compose (u x) (v x) (w x) e
  good' hs ht := w.good (p.good (u.good (hs.par j)) (v.good ht))

def comp (u : A'.Hom A) (v : B'.Hom B) : A'.Pair B' C :=
  p.compose u v C.id rfl

def post (w : C.Hom C') : A.Pair B C' :=
  p.compose A.id B.id w rfl

@[simp] theorem compose_apply (u : A'.Hom A i) (v : B'.Hom B j) (w : C.Hom C' k) (e z) :
    p.compose u v w e z = (p z).compose (u z) (v z) (w z) e := rfl

@[simp] theorem comp_apply (u : A'.Hom A) (v : B'.Hom B) (z) :
    p.comp u v z = (p z).comp (u z) (v z) := rfl

@[simp] theorem post_apply (w : C.Hom C') (z) :
    p.post w z = (p z).post (w z) := rfl

theorem compose_Γ (u : A'.Hom A i) (v : B'.Hom B j) (w : C.Hom C' k) (e) :
    (p.compose u v w e).Γ = p.Γ.compose u.Γ v.Γ w.Γ e := by ext; simp

theorem comp_Γ (u : A'.Hom A) (v : B'.Hom B) :
    (p.comp u v).Γ = p.Γ.comp u.Γ v.Γ := rfl

theorem post_Γ (w : C.Hom C') : (p.post w).Γ = p.Γ.post w.Γ := rfl

end Composition

def Bilinear (R : Type) [CommRing R]
    [∀ x, Module R (A.stalk x)] [∀ x, Module R (B.stalk x)] [∀ x, Module R (C.stalk x)] : Prop :=
  ∀ x, (p x).Bilinear R

theorem bilinear_int : p.Bilinear ℤ := fun x => (p x).bilinear_int

variable {p}

namespace Bilinear

variable [∀ x, Module R (A.stalk x)] [∀ x, Module R (B.stalk x)] [∀ x, Module R (C.stalk x)]

theorem smul_left (hp : p.Bilinear R) (z) (r : R) (a b) : p z (r • a) b = r • p z a b :=
  (hp z).smul_left ..

theorem smul_right (hp : p.Bilinear R) (z) (r : R) (a b) : p z a (r • b) = r • p z a b :=
  (hp z).smul_right ..

theorem Γ [A.Linear R] [B.Linear R] [C.Linear R] (hp : p.Bilinear R) :
    p.Γ.Bilinear R where
  smul_left r s t := Sheaf.Γ.ext fun x => (hp x).smul_left r (s x) (t x)
  smul_right r s t := Sheaf.Γ.ext fun x => (hp x).smul_right r (s x) (t x)

theorem left (hp : p.Bilinear R) (s) (hs : A.Γ.Deg i s) (cs) : (p.left s hs cs).Linear R :=
  fun x => (hp x).left _ ((A.eval x).deg₀ hs) ((A.eval x).cycle cs)

theorem right [A.Linear R] (hp : p.Bilinear R) (t) (ht : B.Γ.Deg i t) (ct) :
    (p.right t ht ct).Linear R :=
  fun x => (hp x).right _ ((B.eval x).deg₀ ht) ((B.eval x).cycle ct)

theorem flip [A.Linear R] [B.Linear R] (hp : p.Bilinear R) :
    p.flip.Bilinear R :=
  fun x => (hp x).flip

variable {A' B' C' : Sheaf X}
  [∀ x, Module R (A'.stalk x)] [∀ x, Module R (B'.stalk x)] [∀ x, Module R (C'.stalk x)]

theorem comp (hp : p.Bilinear R) {u : A'.Hom A} {v : B'.Hom B}
    (hu : u.Linear R) (hv : v.Linear R) : (p.comp u v).Bilinear R :=
  fun x => (hp x).comp (hu x) (hv x)

theorem post (hp : p.Bilinear R) {w : C.Hom C'} (hw : w.Linear R) :
    (p.post w).Bilinear R :=
  fun x => (hp x).post (hw x)

theorem compose [A'.Linear R] (hp : p.Bilinear R)
    {k} {u : A'.Hom A i} {v : B'.Hom B j} {w : C.Hom C' k}
    (hu : u.Linear R) (hv : v.Linear R) (hw : w.Linear R) (e) :
    (p.compose u v w e).Bilinear R :=
  fun x => (hp x).compose (hu x) (hv x) (hw x) e

end Bilinear

section Lift

variable {D : Sheaf X} (p : A.Pair B C) (u : D.Hom C) (hu : u.Injective)
    (h : ∀ x a b, ∃ d, u x d = p x a b)

def lift : A.Pair B D where
  at_ x := (p x).lift (u x) (hu x) (h x)
  good' hs ht := (u.good_iff hu).mp (by simpa using p.good hs ht)

@[simp] theorem apply_lift (z a b) : u z (p.lift u hu h z a b) = p z a b :=
  (p z).apply_lift (u z) (hu z) (h z) a b

end Lift

section Desc

variable {A' B' : Sheaf X} (p : A.Pair B C)
    (u : A.Hom A') (v : B.Hom B') (hu : u.Surjective) (hv : v.Surjective)
    (l : ∀ x a b, u x a = 0 → p x a b = 0)
    (r : ∀ x a b, v x b = 0 → p x a b = 0)

def desc : A'.Pair B' C where
  at_ x := (p x).desc (u x) (v x) (hu x) (hv x) (l x) (r x)
  good' {x s t} hs ht := by
    obtain ⟨a,ha⟩ := hu x (s x)
    obtain ⟨b,hb⟩ := hv x (t x)
    obtain ⟨s',hs',_,es⟩ := u.realize_lift hs ha
    obtain ⟨t',ht',_,et⟩ := v.realize_lift ht hb
    refine (p.good hs' ht').congr ((es.and et).mono fun z h => ?_)
    rw [← h.1, ← h.2,DG.Pair.desc_apply]

@[simp] theorem desc_apply (z a b) :
    p.desc u v hu hv l r z (u z a) (v z b) = p z a b :=
  (p z).desc_apply (u z) (v z) (hu z) (hv z) (l z) (r z) a b

end Desc
end Pair

/-! The unary versions allow maps across spaces. -/

namespace Map

variable {f : CMap Y X} {D E : Sheaf Y}

section Lift
variable (w : D.Hom E) (u : A.Map f E i) (hw : w.Injective)
    (h : ∀ y a, ∃ d, w y d = u y a)

def lift : A.Map f D i where
  at_ y := (w y).lift (u y) (hw y) (h y)
  good' hs := (w.good_iff hw).mp (by simpa using u.good hs)

@[simp] theorem apply_lift (y a) : w y (w.lift u hw h y a) = u y a :=
  (w y).apply_lift (u y) (hw y) (h y) a

end Lift

section Desc
variable (u : A.Hom B) (v : A.Map f D i) (hu : u.Surjective)
    (h : ∀ y a, u (f y) a = 0 → v y a = 0)

def desc : B.Map f D i where
  at_ y := (u (f y)).desc (v y) (hu (f y)) (h y)
  good' {y t} ht := by
    obtain ⟨a,ha⟩ := hu (f y) (t (f y))
    obtain ⟨s,hs,_,e⟩ := u.realize_lift ht ha
    refine (v.good hs).congr (((f.tendsto y).eventually e).mono fun z hz => ?_)
    rw [← hz, DG.Hom.desc_apply]

@[simp] theorem desc_apply (y a) : u.desc v hu h y (u (f y) a) = v y a :=
  (u (f y)).desc_apply (v y) (hu (f y)) (h y) a

end Desc
end Map

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
