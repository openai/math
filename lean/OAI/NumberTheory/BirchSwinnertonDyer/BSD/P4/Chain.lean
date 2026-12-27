module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Channel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixRebase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps

/-!
# Chaining transactions and realization channels

We need to compose a strict channel with a gauge reduction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD
open P2 SharedCat _root_.CategoryTheory CategoryTheory Limits

namespace P4

universe h

section Reps

variable {C D E H : Type*} [Category.{h} C] [Preadditive C] [Category.{h} D] [Preadditive D]
  [Category.{h} E] [Preadditive E] [Category.{h} H] [Preadditive H]
  {F : C ⥤ E} {G : D ⥤ H} {P : C ⥤ D} {L : E ⥤ H}
  [F.Additive] [G.Additive] [P.Additive] [L.Additive]

def Link.rep {X : E} {Y : H} (u : Link L X Y) :
    Link (Obj.change L) ((reps E).obj X) ((reps H).obj Y) :=
  ⟨(reps _).mapIso u.iso⟩

theorem Link.rep_reads {X X' : E} {Y Y' : H} {u : Link L X Y} {v : Link L X' Y'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} :
    u.rep.Reads v.rep ((reps _).map f) ((reps _).map g) ↔ u.Reads v f g := by
  constructor
  · rintro ⟨e⟩
    constructor
    apply (reps _).map_injective
    rw [Functor.map_comp,Functor.map_comp]
    exact e
  · rintro ⟨e⟩
    constructor
    apply Eq.trans ((reps _).map_comp (L.map f) v.iso.hom).symm
    exact (congrArg (reps _).map e).trans ((reps _).map_comp _ _)

variable (e : F ⋙ L ≅ P ⋙ G)

def Channel.change :
    Channel (Obj.change F) (Obj.change G) (Obj.change P) (Obj.change L) :=
  ofIso (Obj.changeIso e)

theorem Channel.change_gate_reps (X : C) :
    (Channel.change e).gate ((reps _).obj X) = (reps _).mapIso (e.app X) := rfl

/-- Compare the transaction link with a link on representing objects. -/
theorem Channel.rep_read {X : Obj C} {Y : Obj D} (i : (Obj.change P).obj X ≅ Y)
    {Z : C} {f : X ⟶ (reps _).obj Z} {g : Y ⟶ (reps _).obj (P.obj Z)}
    (h : (Obj.change P).map f = i.hom ≫ g) :
    ((Channel.change e).cast i).Reads (Link.rep ⟨e.app Z⟩)
      ((Obj.change F).map f) ((Obj.change G).map g) := by
  constructor
  change (Obj.change L).map _ ≫ ((Channel.change e).gate _).hom =
    (((Channel.change e).gate X).hom ≫ (Obj.change G).map i.hom) ≫ _
  erw [Channel.natural,h,Functor.map_comp,Category.assoc]

end Reps
end P4

universe h

def P4.Channel.strict
    {C D E : Type*} [Category.{h} C] [Category.{h} D] [Category.{h} E]
    [Preadditive C] [Preadditive D] [Preadditive E]
    (F : C ⥤ E) (G : D ⥤ E) (P : C ⥤ D)
    [F.Additive] [G.Additive] [P.Additive]
    (e : F = P ⋙ G) :
    Channel (Obj.change F) (Obj.change G) (Obj.change P) (𝟭 _) := by
  subst F
  exact ofIso (Iso.refl _)

namespace P4.Channel
open Across

variable {C D E H : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  [Category* E] [Category* H]
  {F : C ⥤ E} {G : D ⥤ H} {P : C ⥤ D} {L : E ⥤ H}
  {I J T U : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  {τ : TMap T U} {X : Sh I T C} {Y : Sh J U D}
  {r : T → T → Prop} {s : U → U → Prop}
  [PreservesLimitsOfShape (Chart J) G]

theorem move_along (Q : Channel F G P L) (S : Txn P τ X Y)
    (f : Across.One F (Γ X) (Γ X) r)
    (sub : ∀ ⦃x y⦄, τ x ≤ τ y → x ≤ y)
    (im : ∀ x y, s x y → ∃ a b, r a b ∧ τ a = x ∧ τ b = y)
    (high : Function.Surjective (fun g : Across.One (charts J G) Y Y s => g.Γ)) :
    ∃ g : Across.One (charts J G) Y Y s, Q.Tracks S S f g.Γ := by
  obtain ⟨z,hz⟩ := lift_image _ _ (Q.push S S f) s (@sub) (@sub) im
  obtain ⟨g,rfl⟩ := high z
  refine ⟨g,fun x y h k => ?_⟩
  erw [hz x y h]
  exact Link.reads ..

end P4.Channel

end BSD

namespace BSD.P4
open P2 SharedCat _root_.CategoryTheory CategoryTheory

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {X X' : C} {Y Y' : D} {Z Z' : E}
  {F : C ⥤ D} {G : D ⥤ E}

lemma Link.chain
    {u : Link F X Y} {u' : Link F X' Y'} {v : Link G Y Z} {v' : Link G Y' Z'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
    (a : u.Reads u' f g) (b : v.Reads v' g h)
    {w : Link (F ⋙ G) X Z} {w' : Link (F ⋙ G) X' Z'}
    (e : w.iso.hom = G.map u.iso.hom ≫ v.iso.hom)
    (e' : w'.iso.hom = G.map u'.iso.hom ≫ v'.iso.hom) :
    w.Reads w' f h :=
  ⟨by erw [Functor.comp_map,e,e', ← G.map_comp_assoc,a.comm,G.map_comp_assoc,b.comm,Category.assoc]⟩

end

namespace Channel

universe h

variable {A B C D E : Type*}
  [Category.{h} A] [Category.{h} B] [Category.{h} C] [Category.{h} D] [Category.{h} E]
  [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive D] [Preadditive E]
  {P : A ⥤ B} {Q : B ⥤ C} (R : A ⥤ C)
  [P.Additive] [Q.Additive] [R.Additive]
  {F : A ⥤ D} {H : C ⥤ E} {L : D ⥤ E}
  [F.Additive] [H.Additive] [L.Additive]
  {I J O : Type*} [Finite J] [LinearOrder J] [Finite O] [LinearOrder O] [Finite I] [LinearOrder I]
  {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
  {τ : TMap T U} {σ : TMap U V}
  {X : Sh I T (Obj A)} {Y : Sh J U (Obj B)} {Z : Sh O V (Obj C)}
  {t : Txn (Obj.change P) τ X Y} {s : Txn (Obj.change Q) σ Y Z}
  {x y : T}

abbrev See
    {C D E H : Type*} [Category* C] [Category* D] [Category* E] [Category* H]
    [Abelian C] [Abelian D] {F : C ⥤ E} {G : D ⥤ H} {P : C ⥤ D} {L : E ⥤ H}
    {X : Sh I T C} {Y : Sh J U D}
    (q : Channel F G P L) (t : Txn P τ X Y) (x y : T) :=
  (q.atSec t x).Reads (q.atSec t y)

private lemma join
    {A B C D E H : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] [Category* H] [Abelian A] [Abelian B] [Abelian C]
    {F : A ⥤ D} {G : B ⥤ E} {K : C ⥤ H}
    {P : A ⥤ B} {Q : B ⥤ C} {L : D ⥤ E} {M : E ⥤ H}
    {X : Sh I T A} {Y : Sh J U B} {Z : Sh O V C}
    {t : Txn P τ X Y} {s : Txn Q σ Y Z}
    {u : Channel F G P L} {v : Channel G K Q M} (w : Channel F K (P ⋙ Q) (L ⋙ M))
    (gate : ∀ W, (w.gate W).hom = M.map (u.gate W).hom ≫ (v.gate (P.obj W)).hom) (z) :
    (w.atSec (t.trans s) z).iso.hom =
      M.map (u.atSec t z).iso.hom ≫ (v.atSec s (τ z)).iso.hom := by
  simp only [atSec, cast, Iso.trans_hom, Functor.mapIso_hom, Txn.trans_app, Functor.map_comp]
  erw [gate, Category.assoc, Category.assoc, v.natural_assoc]

lemma chain_post {G : B ⥤ E} [G.Additive]
    {d : G = Q ⋙ H}
    {u : F ⋙ L ≅ P ⋙ G}
    {f g h}
    (a : (change u).See t x y f g)
    (b : (strict G H Q d).See s (τ x) (τ y) g h)
    (e : P ⋙ Q = R) (v : F ⋙ L ≅ R ⋙ H) (w : HEq u v) :
    (change v).See (t.chainChange s R e _ rfl) x y f h := by
  subst G R
  obtain rfl := eq_of_heq w
  have j := join (t := t) (s := s) (u := change u) (v := strict _ H Q rfl)
    (change (P := P ⋙ Q) (G := H) u)
    (fun W => (Category.comp_id ((change u).gate W).hom).symm)
  exact Link.chain a b (j x) (j y)

lemma chain_pre_hom {G : B ⥤ D} [G.Additive]
    {u : G ⋙ L ≅ Q ⋙ H}
    (t : Txn (Obj.change P) τ X Y) (s : Txn (Obj.change Q) σ Y Z)
    (d : F = P ⋙ G) (z)
    (e : P ⋙ Q = R) (v : F ⋙ L ≅ R ⋙ H) (w : HEq (Functor.isoWhiskerLeft P u) v) :
    ((change v).atSec (t.chainChange s R e _ rfl) z).iso.hom =
      (Obj.change L).map ((strict F G P d).atSec t z).iso.hom ≫
        ((change u).atSec s (τ z)).iso.hom := by
  subst F R
  obtain rfl := eq_of_heq w
  refine join (u := strict _ G P rfl) (v := change u)
    (change (F := P ⋙ G) (P := P ⋙ Q) (L := L) (G := H) (Functor.isoWhiskerLeft P u)) ?_ z
  intro W
  let k := ((change u).gate ((Obj.change P).obj W)).hom
  have c : k = (Obj.change L).map (𝟙 _) ≫ k := by rw [CategoryTheory.Functor.map_id,Category.id_comp]
  exact c


lemma chain_pre {G : B ⥤ D} [G.Additive]
    {d : F = P ⋙ G}
    {u : G ⋙ L ≅ Q ⋙ H}
    {f g h}
    (a : (strict F G P d).See t x y f g)
    (b : (change u).See s (τ x) (τ y) g h)
    (e : P ⋙ Q = R) (v : F ⋙ L ≅ R ⋙ H) (w : HEq (Functor.isoWhiskerLeft P u) v) :
    (change v).See (t.chainChange s R e _ rfl) x y f h := by
  exact Link.chain a b (chain_pre_hom R t s d x e v w) (chain_pre_hom R t s d y e v w)

end Channel
end BSD.P4

namespace BSD.P4.Channel
open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {I T U V : Type*} [Finite I] [LinearOrder I]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
  {τ : TMap T U} {σ : TMap U V}
  {A B C D : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [Category* C] [Category* D]
  {P : A ⥤ B} {L : C ⥤ D} {F : A ⥤ C} {G : B ⥤ D} {q : Channel F G P L}
  {X : Sh I T A} {Z : Sh I V B} {x y : T}

lemma appendIso {Y : Sh I U B} {t : Txn P τ X Y} {f g}
    (a : q.See t x y f g) (s : Txn (𝟭 B) σ Y Z)
    {h : G.obj ((Γ Z).obj (σ (τ x))) ⟶ G.obj ((Γ Z).obj (σ (τ y)))}
    (e : G.map (s.app (τ x)).hom ≫ h = g ≫ G.map (s.app (τ y)).hom) :
    q.See (t.trans s) x y f h := by
  have k (d) :
      (q.atSec (t.trans s) d).iso.hom =
        (q.atSec t d).iso.hom ≫ G.map (s.app (τ d)).hom := by
    simp only [atSec,cast,Iso.trans_hom,Functor.mapIso_hom,Txn.trans_app,Category.assoc]
    erw [G.map_comp]
    rfl
  constructor
  erw [k,k,a.comm_assoc,Category.assoc _ _ h,e]

lemma cancelPre {Y : Sh I U A} (t : Txn (𝟭 A) τ X Y) (s : Txn P σ Y Z)
    {f h} (a : q.See (t.trans s) x y f h)
    {g : F.obj ((Γ Y).obj (τ x)) ⟶ F.obj ((Γ Y).obj (τ y))}
    (e : F.map (t.app x).hom ≫ g = f ≫ F.map (t.app y).hom) :
    q.See s (τ x) (τ y) g h := by
  have k (d) :
      L.map (F.map (t.app d).hom) ≫ (q.atSec s (τ d)).iso.hom =
        (q.atSec (t.trans s) d).iso.hom := by
    simp only [atSec,cast,Iso.trans_hom,Functor.mapIso_hom,Txn.trans_app]
    erw [q.natural_assoc,G.map_comp]
    rfl
  constructor
  erw [← cancel_epi (L.map (F.map (t.app x).hom)), ← L.map_comp_assoc,e,L.map_comp_assoc,k,
    a.comm, ← Category.assoc _ _ h,k]

end BSD.P4.Channel

namespace BSD.P4.Channel
open P2 SharedCat _root_.CategoryTheory CategoryTheory
universe h
variable {A B C : Type*} [Category.{h} A] [Category.{h} B] [Category.{h} C]
  [Preadditive A] [Preadditive B] [Preadditive C] [HasVectors A] [HasVectors B]
  {P : A ⥤ B} [P.Additive] [Vec.Push P]
  {F : A ⥤ C} {G : B ⥤ C} [F.Additive] [G.Additive]

lemma strict_vec (d : F = P ⋙ G) {X : Obj A} {Y : Obj B} (i : (Obj.change P).obj X ≅ Y)
    (x : Vec X) (y : Vec Y) (e : (Vec.push (Obj.change P) x).ap i.hom = y)
    {Z : C} (f : Z ⟶ F.obj (vunit A)) (g : Z ⟶ G.obj (vunit B))
    (w : HEq f (g ≫ G.map (Vec.pushIso P).hom)) :
    ((reps _).map f ≫ (Obj.change F).map x.hom) ≫
      ((strict F G P d).cast i).iso.hom =
      (reps _).map g ≫ (Obj.change G).map y.hom := by
  subst F y
  obtain rfl := eq_of_heq w
  rw [Vec.hom_ap, Vec.hom_push]
  erw [Functor.map_comp (reps _) g]
  simp only [cast,Iso.trans_hom,Functor.mapIso_hom,Functor.map_comp,Category.assoc]
  change (reps _).map g ≫ (reps _).map (G.map (Vec.pushIso P).hom) ≫
    (Obj.change (P ⋙ G)).map x.hom ≫ 𝟙 _ ≫ (Obj.change G).map i.hom = _
  erw [Category.id_comp]
  rfl

end BSD.P4.Channel


namespace BSD.P4.Channel
open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {I J T U : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  {τ : TMap T U}
  {A B C : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [Category* C]
  {P : A ⥤ B} {F : A ⥤ C} {G : B ⥤ C} (q : Channel F G P (𝟭 C))
  {X : Sh I T A} {Y : Sh J U B} (t : Txn P τ X Y)
  {r : T → T → Prop} {s : U → U → Prop}
  (m : ∀ {x y}, r x y → s (τ x) (τ y))
  (f : Across.One G (Γ Y) (Γ Y) s)

/-- If the change of coefficients is the identity, moves also pull *back*. -/
def back : Across.One F (Γ X) (Γ X) r where
  app x y h :=
    (q.atSec t x).iso.hom ≫ f.app _ _ (m h) ≫ (q.atSec t y).iso.inv
  naturality hx hy h k := by
    have a := (q.atSec_inc t hx).comm
    have b := (q.atSec_inc t hy).inv_comm
    simp only [Functor.id_map] at a b
    erw [← Category.assoc, a, Category.assoc, f.naturality_assoc (τ.monotone hx) (τ.monotone hy)
      (m h), b]
    simp only [Category.assoc]

lemma tracks_back : q.Tracks t t (q.back t m f) f := by
  intro x y h k
  constructor
  erw [Functor.id_map,back]
  dsimp
  erw [Category.assoc,Category.assoc _ (q.atSec t y).iso.inv,
    Iso.inv_hom_id,Category.comp_id]

end BSD.P4.Channel

namespace BSD.P4.Channel
open P2 SharedCat _root_.CategoryTheory CategoryTheory
universe h
variable {I J T U : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  {τ : TMap T U}
  {A B C : Type*} [Category.{h} A] [Category.{h} B] [Category.{h} C]
  [Preadditive A] [Preadditive B] [Preadditive C] [HasVectors A] [HasVectors B]
  {P : A ⥤ B} [P.Additive] [Vec.Push P]
  {F : A ⥤ C} {G : B ⥤ C} [F.Additive] [G.Additive]
  {X : Sh I T (Obj A)} {Y : Sh J U (Obj B)}
  (t : Txn (Obj.change P) τ X Y)
  {r : T → T → Prop} {s : U → U → Prop}
  (m : ∀ {x y}, r x y → s (τ x) (τ y))
  (f : Across.One (Obj.change G) (Γ Y) (Γ Y) s)
  {Z : C} (a : Z ⟶ F.obj (vunit A)) (b : Z ⟶ G.obj (vunit B))
  (g : Z ⟶ Z) (x : Pt X)

abbrev root :
    (reps _).obj Z ⟶ (Obj.change F).obj ((Γ X).obj x.deg) :=
  (reps _).map a ≫ (Obj.change F).map x.val.hom

abbrev Normal (v : Across.One (Obj.change F) (Γ X) (Γ X) r) : Prop :=
  ∀ h : r x.deg x.deg,
    root a x ≫ v.app _ _ h = (reps _).map g ≫ root a x

lemma normal_back (d : F = P ⋙ G)
    (y : Pt Y) (e : t.pt x = y)
    (w : HEq a (b ≫ G.map (Vec.pushIso P).hom))
    (n : Normal b g y f) :
    Normal a g x ((strict F G P d).back t m f) := by
  subst y
  intro h
  let l := (strict F G P d).atSec t x.deg
  have v : root a x ≫ l.iso.hom = root b (t.pt x) :=
    strict_vec d (t.app x.deg) x.val (t.pt x).val rfl a b w
  change root a x ≫ l.iso.hom ≫ f.app _ _ (m h) ≫ l.iso.inv = _
  erw [← Category.assoc,v,←Category.assoc,n,←v,Category.assoc,Category.assoc,
    Iso.hom_inv_id,Category.comp_id]

end BSD.P4.Channel

end OAI.NumberTheory.BirchSwinnertonDyer
