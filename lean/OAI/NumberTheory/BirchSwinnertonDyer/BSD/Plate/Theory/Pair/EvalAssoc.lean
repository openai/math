module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Assoc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Pair.EvalPair

/-!
# Associativity and flipping evaluation pairings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

namespace Theory.Pair

open Dia

section Assoc

variable {S T U V W H : Theory C}
  (p : S.Pair T V) (q : V.Pair U H) (r : T.Pair U W) (s : S.Pair W H)

def Assoc : Prop :=
  ∀ X x y z, q.app X (p.app X x y) z = s.app X x (r.app X y z)

namespace Assoc

variable {p q r s}

lemma pre (h : p.Assoc q r s) (F : C' ⥤ C) :
    (p.pre F).Assoc (q.pre F) (r.pre F) (s.pre F) :=
  fun X => h (F.obj X)

variable [ProdCat C]

lemma outer (h : p.Assoc q r s) (X Y Z : C) (x y z) :
    q.outer _ _ (p.outer X Y x y) z =
      H.pull (ProdCat.associator X Y Z).hom (s.outer X (Y ×ᶜ Z) x (r.outer Y Z y z)) := by
  rw [q.outer_apply, p.pull_outer, s.pull_outer, r.pull_outer,
    Category.assoc, Category.assoc,
    ProdCat.associator_hom_fst, ProdCat.associator_hom_snd_fst, ProdCat.associator_hom_snd_snd]
  exact h _ _ _ _

lemma eval (h : p.Assoc q r s) (D E K : Dia C) (x y z) :
    q.eval (D.tensor E) K (p.eval D E x y) z =
      (associator D E K).hom.eval H (s.eval D (E.tensor K) x (r.eval E K y z)) := by
  refine eval_ext fun i => ?_
  rw [q.get_eval, p.get_eval]
  erw [DG.Pair.par_apply, ← DG.par_add, add_comm, h.outer]
  rfl

lemma ev (h : p.Assoc q r s) (D E K : Dia C) (x y z) :
    q.ev (D.tensor E) K (p.ev D E x y) z =
      (associator D E K).hom.ev H (s.ev D (E.tensor K) x (r.ev E K y z)) := by
  induction x using DG.H_induction
  induction y using DG.H_induction
  induction z using DG.H_induction
  simp [h.eval]

end Assoc
end Assoc

section Flip

variable {T T' U U' V V' W : Theory C}
  {R : Type} [CommRing R]
  (p : T.Pair U V)
variable {D D' D'' E E' E'' K K' L : Dia C} {k l n k' l' : ℤ}

lemma flip_rule {A B C A' B' C' : DG} (p : A.Pair B C) (q : A'.Pair B' C')
    (f : A.Hom A') (g : B.Hom B') (h : C.Hom C')
    (sq : ∀ x y, h (p x y) = q (f x) (g y)) (y x) :
    h (p.flip y x) = q.flip (g y) (f x) := by
  induction y using DG.induction with
  | deg j y hy =>
    rw [p.flip_left hy, q.flip_left (g.deg₀ hy), sq]
    simp
  | add y y' h h' => simp [h,h']

/-- Graded flip at each vertex. -/
def flip : U.Pair T V where
  app X := (p.app X).flip
  natural f y x := flip_rule _ _ _ _ _ (p.natural f) y x

@[simp] lemma flip_app (X) : p.flip.app X = (p.app X).flip := rfl

@[simp] lemma flip_flip : p.flip.flip = p := by
  ext
  simp

lemma pre_flip (F : C' ⥤ C) : p.flip.pre F = (p.pre F).flip := rfl

lemma Bilinear.flip {p : T.Pair U V} [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)]
    [∀ X, Module R (V.obj X)] [T.Linear R] [U.Linear R]
    (h : p.Bilinear R) : p.flip.Bilinear R :=
  fun X => (h X).flip

lemma CommSq.flip {p : T.Pair U V} {q : T'.Pair U' V'} {α : T.Hom T'} {β : U.Hom U'} {γ : V.Hom V'}
    (h : p.CommSq q α β γ) :
    p.flip.CommSq q.flip β α γ :=
  fun X => flip_rule _ _ _ _ _ (h X)

variable [ProdCat C]

lemma outer_flip (X Y : C) (y x) :
    V.pull (ProdCat.swap X Y) (p.flip.outer Y X y x) = (p.outer X Y).flip y x := by
  rw [pull_outer, ProdCat.swap_fst, ProdCat.swap_snd, flip_app]
  exact (flip_rule (p.outer X Y) (p.app _)
    (T.pull (ProdCat.fst X Y)) (U.pull (ProdCat.snd X Y))
    (V.obj _).id (fun _ _ => rfl) y x).symm

private lemma flipSign {A B C : DG} (p : A.Pair B C) (a b : ℤ)
    {x : A} (hx : A.Deg (k-a) x) (y : B) :
    tw (a*b) (p.flip (B.par a y) x) =
      p (A.par b x) (tw (k*b) (B.par k y)) := by
  rw [p.flip_right hx, ← DG.par_add, sub_add_cancel, hx.par, map_tw,
    map_tw p, tw_hom_apply, ← tw_sub_apply, mul_comm b, sub_mul, sub_sub_cancel]

lemma eval_flip (D E : Dia C) (y x) :
    (braiding D E).hom.eval V (p.flip.eval E D y x) = (p.eval D E).flip y x := by
  induction x using DG.induction with
  | add x x' h h' => simp [h, h']
  | deg k x hx =>
    refine eval_ext fun i => ?_
    rw [(p.eval D E).flip_right hx, Dia.Hom.get_eval, braiding_hom]
    simp +instances [get_eval, -map_tw]
    rw [sg_smul_eq_tw]
    erw [outer_flip]
    exact flipSign _ _ _ ((D.eval_deg_iff T).mp hx i.1) _

lemma ev_flip (D E : Dia C) (y x) :
    (braiding D E).hom.ev V (p.flip.ev E D y x) = (p.ev D E).flip y x := by
  rw [ev, ev, ← DG.Pair.H_flip]
  exact (DG.Pair.H_post_eq _ _ ((braiding D E).hom.eval V)
    (fun y x => (p.eval_flip D E y x).symm) y x).symm

lemma eval_braiding (D E : Dia C) (y x) :
    (braiding E D).hom.eval V (p.eval D E x y) = (p.flip.eval E D).flip x y := by
  simpa only [flip_flip] using p.flip.eval_flip E D x y

lemma ev_braiding (D E : Dia C) (y x) :
    (braiding E D).hom.ev V (p.ev D E x y) = (p.flip.ev E D).flip x y := by
  simpa only [flip_flip] using p.flip.ev_flip E D x y

end Flip
end Theory.Pair
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
