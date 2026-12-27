module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TensorOf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ev

/-!
# Two-variable pairings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

structure Bipair (T : Theory C) (U : Theory C') (V : Theory (C × C')) where
  app : ∀ X Y, DG.Pair (T.obj X) (U.obj Y) (V.obj (X,Y))
  natural {X X' Y Y'} (f : X ⟶ X') (g : Y ⟶ Y') (x) (y) :
    V.pull (Prod.mkHom f g) (app X' Y' x y) =
      app X Y (T.pull f x) (U.pull g y)

open Dia

namespace DG

namespace Pair

variable {A B C : DG}

abbrev quickAdd {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M → N)
    (h : ∀ x x', f (x+x') = f x + f x') : M →+ N :=
  ⟨⟨f, proofField _ (AddMonoidHom.mk' f h).map_zero'⟩, proofField _ h⟩

/-- Like `mk'`, using the quick defeq hint. -/
abbrev quick (f : A → B → C)
    (l : ∀ x x' y, f (x+x') y = f x y + f x' y)
    (r : ∀ x y y', f x (y+y') = f x y + f x y')
    (g : ∀ ⦃i j x y⦄, A.Deg i x → B.Deg j y → C.Deg (i+j) (f x y))
    (d : ∀ x y, C.d (f x y) = f (A.d x) y + f (A.odd x) (B.d y)) : A.Pair B C :=
  ⟨quickAdd (fun x => quickAdd (f x) (r x)) (fun _ _ => DFunLike.ext _ _ (l _ _)),
    proofField _ g, proofField _ d⟩

lemma run_left (p : A.Pair B C) {I : Type*} (w : Word I) (f : I → A) (y) :
    p (w.run f) y = w.run fun i => p (f i) y :=
  w.map_run (p.toAddMonoidHom.flip y) _

/-- Vertical rule for degrees shifted by k and l. -/
lemma vertical (p : A.Pair B C) (k l : ℤ) (x y) :
    tw (k+l) (C.d (p (A.par l x) y)) =
      p (A.par l (tw k (A.d x))) y + p (A.par l (tw k (A.odd x))) (tw l (B.d y)) := by
  simp [odd_par, tw_add_apply, tw_comm]

end Pair
end DG

namespace Dia

variable (D : Dia C) (T : Theory C)

def vert (x : D.eval T) : D.eval T :=
  D.pack T (Columns.vertical _ D.deg (D.get T x))

@[simp] lemma get_vert (x) (i) :
    D.get T (D.vert T x) i = tw (D.deg i) ((T.obj (D.X i)).d (D.get T x i)) := by
  simp [vert]

lemma d_eq (x) : (D.eval T).d x = D.vert T x + D.pull D T D.δ x :=
  eval_ext fun _ => by simp [get_d, get_pull]

end Dia

namespace Bipair

variable {T T' : Theory C} {U U' : Theory C'} {V V' : Theory (C × C')}
  {R : Type} [CommRing R]
variable (p : Bipair T U V)
variable {D D' D'' : Dia C} {E E' E'' : Dia C'} {k l n k' l' : ℤ}

@[ext] lemma ext {p q : Bipair T U V}
    (h : ∀ X Y x y, p.app X Y x y = q.app X Y x y) : p = q := by
  have e : p.app = q.app := funext fun _ => funext fun _ => DG.Pair.ext (h _ _)
  cases p; cases q
  congr

def Bilinear (p : Bipair T U V) (R : Type) [CommRing R]
    [∀ X, Module R (T.obj X)] [∀ Y, Module R (U.obj Y)] [∀ Z, Module R (V.obj Z)] : Prop :=
  ∀ X Y, (p.app X Y).Bilinear R

def CommSq (p : Bipair T U V) (q : Bipair T' U' V')
    (α : T.Hom T') (β : U.Hom U') (γ : V.Hom V') : Prop :=
  ∀ X Y x y, γ.app _ (p.app X Y x y) = q.app X Y (α.app X x) (β.app Y y)

section

variable (D D' E E')

@[instance_reducible] def evalFn (x : D.eval T) (y : E.eval U) : (D.box E).eval V :=
  (D.box E).pack V fun i =>
    p.app _ _ ((T.obj _).par (E.deg i.2) (D.get T x i.1)) (E.get U y i.2)

lemma get_evalFn (x y) (i) :
    (D.box E).get V (p.evalFn D E x y) i =
      p.app (D.X i.1) (E.X i.2)
        ((T.obj _).par (E.deg i.2) (D.get T x i.1)) (E.get U y i.2) := rfl

lemma evalFn_add_left (x x' y) :
    p.evalFn D E (x+x') y = p.evalFn D E x y + p.evalFn D E x' y :=
  eval_ext fun i => by simp [get_evalFn]

lemma evalFn_add_right (x y y') :
    p.evalFn D E x (y+y') = p.evalFn D E x y + p.evalFn D E x y' :=
  eval_ext fun i => by simp [get_evalFn]

lemma pull_evalFn (a : DMat D.X D'.X) {b : DMat E.X E'.X}
    (hb : b.Deg E.deg E'.deg l) (x y) :
    (D.box E).pull (D'.box E') V (DMat.box D'.deg l a b) (p.evalFn D' E' x y) =
      p.evalFn D E (D.pull D' T a ((D'.eval T).par l x)) (E.pull E' U b y) := by
  refine eval_ext fun ⟨i,j⟩ => ?_
  rw [get_pull, DMat.box_apply, Word.run_bind, get_evalFn,
    get_pull, Word.map_run, DG.Pair.run_left, get_pull]
  refine congrArg _ (funext fun s => ?_)
  rw [Word.run_zsmul, Word.run_map, sg_smul_eq_tw, Word.tw_run, Word.map_run]
  refine (hb j).congr fun t ht => ?_
  dsimp only
  rw [get_evalFn]
  erw [p.natural s.2 t.2]
  rw [DG.Hom.par_apply, get_par, ht, DG.par_add]
  simp

lemma vert_evalFn (x y) :
    (D.box E).vert V (p.evalFn D E x y) =
      p.evalFn D E (D.vert T x) y + p.evalFn D E ((D.eval T).odd x) (E.vert U y) := by
  refine eval_ext fun i => ?_
  simp only [get_vert, get_evalFn, map_add, Pi.add_apply, get_odd, deg_box]
  exact DG.Pair.vertical ..

lemma d_evalFn (x y) :
    ((D.box E).eval V).d (p.evalFn D E x y) =
      p.evalFn D E ((D.eval T).d x) y + p.evalFn D E ((D.eval T).odd x) ((E.eval U).d y) := by
  rw [d_eq, vert_evalFn, δ_box, boxδ, pull_add,
    p.pull_evalFn _ _ _ _ _ DMat.Deg.id, p.pull_evalFn _ _ _ _ _ E.δ_deg',
    DG.par_zero, pull_id, DG.par_one, pull_id, d_eq, d_eq,
    evalFn_add_left, evalFn_add_right]
  exact add_add_add_comm ..

/-- Evaluate a pairing over two diagrams. -/
@[instance_reducible] def eval : DG.Pair (D.eval T) (E.eval U) ((D.box E).eval V) :=
  .quick (p.evalFn D E) (p.evalFn_add_left D E) (p.evalFn_add_right D E)
    (by
      intro k l x y hx hy
      rw [eval_deg_iff] at hx hy ⊢
      intro i
      rw [get_evalFn, deg_box]
      exact ((p.app _ _).deg (DG.deg_par.mpr (hx _)) (hy _)).cast (by omega))
    (p.d_evalFn D E)

lemma get_eval (x y) (i) :
    (D.box E).get V (p.eval D E x y) i =
      p.app (D.X i.1) (E.X i.2)
        ((T.obj _).par (E.deg i.2) (D.get T x i.1)) (E.get U y i.2) := rfl

lemma pull_eval (a : DMat D.X D'.X) {b : DMat E.X E'.X}
    (hb : b.Deg E.deg E'.deg l) (x y) :
    (D.box E).pull (D'.box E') V (DMat.box D'.deg l a b) (p.eval D' E' x y) =
      p.eval D E (D.pull D' T a ((D'.eval T).par l x)) (E.pull E' U b y) :=
  p.pull_evalFn D D' E E' a hb x y

@[instance_reducible] def ev : DG.Pair (D.ev T) (E.ev U) ((D.box E).ev V) :=
  (p.eval D E).H

@[simp] lemma ev_cl (x hx y hy) :
    p.ev D E ((D.eval T).cl x hx) ((E.eval U).cl y hy) =
      ((D.box E).eval V).cl (p.eval D E x y) ((p.eval D E).cycle hx hy) :=
  DG.Pair.H_cl ..

end

lemma eval_boxDeg (f : D.Hom D' k) (g : E.Hom E' l) (x y) :
    (f.boxDeg g).eval V (p.eval D' E' x y) =
      p.eval D E (f.eval T ((D'.eval T).par l x)) (g.eval U y) :=
  p.pull_eval D D' E E' f.mat g.deg x y

lemma eval_box (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') (x y) :
    (f.box g).eval V (p.eval D' E' x y) =
      p.eval D E (f.eval T x) (g.eval U y) :=
  p.eval_boxDeg f g x y

lemma eval_boxLeft (D : Dia C) (g : E.Hom E' l) (x y) :
    (g.boxLeft D).eval V (p.eval D E' x y) =
      p.eval D E ((D.eval T).par l x) (g.eval U y) := by
  simp [Dia.Hom.boxLeft, eval_boxDeg]

lemma eval_boxRight (f : D.Hom D' k) (E : Dia C') (x y) :
    (f.boxRight E).eval V (p.eval D' E x y) =
      p.eval D E (f.eval T x) y := by
  simp [Dia.Hom.boxRight, eval_boxDeg]

lemma ev_boxDeg (f : D.Hom D' k) (g : E.Hom E' l) (x y) :
    (f.boxDeg g).ev V (p.ev D' E' x y) =
      p.ev D E (f.ev T ((D'.ev T).par l x)) (g.ev U y) := by
  induction x using DG.H_induction
  induction y using DG.H_induction
  simp [eval_boxDeg]

lemma ev_box (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') (x y) :
    (f.box g).ev V (p.ev D' E' x y) =
      p.ev D E (f.ev T x) (g.ev U y) :=
  p.ev_boxDeg f g x y

lemma ev_boxLeft (D : Dia C) (g : E.Hom E' l) (x y) :
    (g.boxLeft D).ev V (p.ev D E' x y) =
      p.ev D E ((D.ev T).par l x) (g.ev U y) := by
  simp [Dia.Hom.boxLeft, ev_boxDeg]

lemma ev_boxRight (f : D.Hom D' k) (E : Dia C') (x y) :
    (f.boxRight E).ev V (p.ev D' E x y) =
      p.ev D E (f.ev T x) y := by
  simp [Dia.Hom.boxRight, ev_boxDeg]

lemma eval_congr (q : Bipair T U V) (D : Dia C) (E : Dia C')
    (h : ∀ i j x y, p.app (D.X i) (E.X j) x y = q.app (D.X i) (E.X j) x y) :
    p.eval D E = q.eval D E :=
  DG.Pair.ext fun _ _ => eval_ext fun _ => h _ _ _ _

section Linear

variable [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)] [∀ X, Module R (V.obj X)]
  [T.Linear R]

lemma eval_bilinear (D : Dia C) (E : Dia C')
    (h : ∀ i j, (p.app (D.X i) (E.X j)).Bilinear R) :
    (p.eval D E).Bilinear R where
  smul_left _ _ _ := eval_ext fun i => by simp [get_eval, (h i.1 i.2).smul_left]
  smul_right _ _ _ := eval_ext fun i => by simp [get_eval, (h i.1 i.2).smul_right]

lemma Bilinear.eval {p : Bipair T U V} (h : p.Bilinear R) (D : Dia C) (E : Dia C') :
    (p.eval D E).Bilinear R :=
  p.eval_bilinear _ _ fun _ _ => h _ _

lemma Bilinear.ev [U.Linear R] [V.Linear R]
    {p : Bipair T U V} (h : p.Bilinear R) (D : Dia C) (E : Dia C') :
    (p.ev D E).Bilinear R :=
  (h.eval D E).H

end Linear

section Naturality

variable (q : Bipair T' U' V')

lemma eval_deg_sq (α : T.Hom T' k) (β : U.Hom U' l) (γ : V.Hom V' n)
    (hdeg : n = k+l) (D : Dia C) (E : Dia C')
    (h : ∀ i j x y, γ.app _ (p.app (D.X i) (E.X j) x y) =
      q.app _ _ (α.app _ ((T.obj _).par l x)) (β.app _ y)) (x y) :
    γ.eval _ (p.eval D E x y) =
      q.eval D E (α.eval D ((D.eval T).par l x)) (β.eval E y) := by
  subst n
  refine eval_ext fun i => ?_
  simp [deg_box, get_eval]
  erw [h i.1 i.2, DG.par_comm _ l]
  rw [add_mul, mul_add, mul_add, tw_add_apply, tw_add_apply, tw_add_apply,
    mul_comm k (E.deg i.2)]
  rw [tw_comm (l * D.deg i.1) (l * E.deg i.2),
    tw_comm (E.deg i.2 * k) (l * E.deg i.2), tw_comm _ (l * E.deg i.2),
    tw_comm (E.deg i.2 * k) (l * D.deg i.1)]

variable {p q} {α : T.Hom T'} {β : U.Hom U'} {γ : V.Hom V'}

lemma CommSq.eval (h : p.CommSq q α β γ) (D : Dia C) (E : Dia C') (x y) :
    γ.eval (D.box E) (p.eval D E x y) =
      q.eval D E (α.eval D x) (β.eval E y) :=
  p.eval_deg_sq q α β γ rfl D E (fun _ _ x y => h _ _ x y) x y

lemma CommSq.ev (h : p.CommSq q α β γ) (D : Dia C) (E : Dia C') (x y) :
    γ.ev (D.box E) (p.ev D E x y) =
      q.ev D E (α.ev D x) (β.ev E y) := by
  induction x using DG.H_induction
  induction y using DG.H_induction
  simp [h.eval]

end Naturality

section Restrict

universe u₁ v₁ u₂ v₂

variable {C₁ : Type u₁} {C₂ : Type u₂} [Category.{v₁} C₁] [Category.{v₂} C₂]

variable (F : C₁ ⥤ C) (G : C₂ ⥤ C')

@[instance_reducible] def pre :
    Bipair (T.pre F) (U.pre G) (V.pre (F.prod G)) where
  app X Y := p.app (F.obj X) (G.obj Y)
  natural f g x y := p.natural (F.map f) (G.map g) x y

lemma pre_app (X : C₁) (Y : C₂) :
    (p.pre F G).app X Y = p.app (F.obj X) (G.obj Y) := rfl

lemma Bilinear.pre [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)] [∀ X, Module R (V.obj X)]
    {p : Bipair T U V} (h : p.Bilinear R) :
    (p.pre F G).Bilinear R :=
  fun _ _ => h _ _

lemma eval_pre (D : Dia C₁) (E : Dia C₂) (x y) :
    (p.pre F G).eval D E x y =
      (D.mapBoxIso E F G).hom.eval V (p.eval (D.map F) (E.map G) x y) := by
  apply eval_ext (D := (D.box E).map (F.prod G)) (T := V)
  intro i
  exact (V.pull_id _ (((D.map F).box (E.map G)).get V
    (p.eval (D.map F) (E.map G) x y) i)).symm

lemma ev_pre (D : Dia C₁) (E : Dia C₂) (x y) :
    (p.pre F G).ev D E x y =
      (D.mapBoxIso E F G).hom.ev V (p.ev (D.map F) (E.map G) x y) := by
  have h : (p.pre F G).eval D E =
      (p.eval (D.map F) (E.map G)).post ((D.mapBoxIso E F G).hom.eval V) :=
    DG.Pair.ext (p.eval_pre F G D E)
  rw [ev, h]
  erw [DG.Pair.H_post]
  rfl

end Restrict
end Bipair
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
