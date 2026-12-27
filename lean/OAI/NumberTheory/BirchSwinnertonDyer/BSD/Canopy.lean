module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Et
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Vista.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Net.NetTrace

/-!
# Finite covers and refinement

A `Canopy B X` is a surjective finite étale cover, surjectivity tested at
the viewpoint B. A refinement is a continuous, turn-equivariant lift on points
(a purely algebraic map also suffices). The preorder is directed; going up means
finer cover. We will use the `atTop` filter for sufficiently fine covers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Plate

open CategoryTheory Common
open scoped Analytic

variable {k l : Type} [Field k] [Field l] {B : Vista k} {C : Vista l}
variable {X X' X'' : QP k}

abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Vista.map (B : Vista k) (f : X ⟶ X') : B.pt X → B.pt X' :=
  f.hom.app B.emb

structure Canopy (B : Vista k) (X : QP k) where
  Y : QP k
  p : Y ⟶ X
  cov : p.IsEtCover
  surj : Function.Surjective (B.map p)

namespace Canopy

abbrev map (P : Canopy B X) := B.map P.p

abbrev net (P : Canopy B X) (A : Type) [CommRing A] := Net P.map A

lemma top (P : Canopy B X) : IsFiniteCover P.map := P.cov.top B.emb

lemma continuous (P : Canopy B X) : Continuous P.map := P.top.continuous

/-- The identity cover. -/
def bare (B : Vista k) (X : QP k) : Canopy B X where
  Y := X
  p := 𝟙 _
  cov := .of_isIso _
  surj x := ⟨x,rfl⟩

instance : Inhabited (Canopy B X) := ⟨bare B X⟩

/-- Lift of a morphism at the complex points of covers. -/
@[ext]
structure Lift (P : Canopy B X) (Q : Canopy B X') (f : X ⟶ X') where
  g : B.pt P.Y → B.pt Q.Y
  w (y) : Q.map (g y) = B.map f (P.map y)
  continuous : Continuous g
  turn (t : B.Turn) (y) : t.on _ (g y) = g (t.on _ y)

/-- Refining map. -/
abbrev To (P Q : Canopy B X) := P.Lift Q (𝟙 X)

variable {P : Canopy B X} {Q : Canopy B X'} {R : Canopy B X''}
variable {f : X ⟶ X'} {f' : X' ⟶ X''}
variable {A : Type} [CommRing A]

namespace Lift

def box (u : P.Lift Q f) : Boxed P.map Q.map :=
  ⟨B.map f,u.g,u.w,f.hom.continuous_app _,u.continuous⟩

abbrev pull (u : P.Lift Q f) (A : Type) [CommRing A] :
    (Q.net A).Hom (P.net A) :=
  Net.pull u.box A

def alg (g : P.Y ⟶ Q.Y) (w : g ≫ Q.p = P.p ≫ f) : P.Lift Q f where
  g := B.map g
  w y := congrArg (fun i => B.map i y) w
  continuous := g.hom.continuous_app _
  turn t y := t.on_map _ y

def refl (P : Canopy B X) : P.To P := .alg (𝟙 _) rfl

def trans (u : P.Lift Q f) (v : Q.Lift R f') : P.Lift R (f ≫ f') where
  g := v.g ∘ u.g
  w y := (v.w _).trans (congrArg _ (u.w y))
  continuous := v.continuous.comp u.continuous
  turn t y := (v.turn _ _).trans (congrArg _ (u.turn t y))

lemma pull_refl (a : P.net A) : (refl P).pull A a = a := Net.pull_id a

lemma pull_trans (u : P.Lift Q f) (v : Q.Lift R f') (a : R.net A) :
    (u.trans v).pull A a = u.pull A (v.pull A a) :=
  Net.pull_comp v.box u.box a

end Lift

def toBare (P : Canopy B X) : P.To (bare B X) :=
  .alg P.p rfl

instance : Preorder (Canopy B X) where
  le P Q := Nonempty (Q.To P)
  le_refl _ := ⟨.refl _⟩
  le_trans _ _ _ := by
    rintro ⟨u⟩ ⟨v⟩
    exact ⟨v.trans u⟩

lemma le_iff (P Q : Canopy B X) : P ≤ Q ↔ Nonempty (Q.To P) := .rfl

lemma To.le {P Q : Canopy B X} (u : P.To Q) : Q ≤ P := ⟨u⟩

section
variable (Q : Canopy B X') (f : X ⟶ X')

/-- Base-changed canopy (tuple order: Q-point first, X-point second). -/
def base : Canopy B X where
  Y := QP.fiberProd Q.p f (Q.cov.fiberSmooth f)
  p := QP.fiberSnd _
  cov := Q.cov.fiberSnd _
  surj := ((QP.fiberSquare _).top _).flip.surjective_fst Q.surj

def baseFst : (Q.base f).Y ⟶ Q.Y :=
  QP.fiberFst _

lemma square : QP.PB (Q.baseFst f) (Q.base f).p Q.p f := QP.fiberSquare _

def up : (Q.base f).Lift Q f := .alg _ (Q.square f).comm

lemma pb : TopPB (Q.up f).g (Q.base f).map Q.map (B.map f) :=
  (Q.square f).top B.emb

abbrev «trace» {f : X ⟶ X'} (hf : f.IsEtCover) (A : Type) [CommRing A] :
    ((Q.base f).net A).Hom (Q.net A) :=
  Net.trace (Q.pb f) (hf.top B.emb) A

end

section
variable (P : Canopy B X) (R : Canopy B P.Y)

def enrich : Canopy B X where
  Y := R.Y
  p := R.p ≫ P.p
  cov := R.cov.comp P.cov
  surj := P.surj.comp R.surj

def rich : (P.enrich R).To P :=
  .alg R.p rfl

end

/-- Refinement with algebraic map, stronger than our preorder. -/
def Dom (P Q : Canopy B X) : Prop :=
  ∃ g : P.Y ⟶ Q.Y, g ≫ Q.p = P.p

lemma Dom.refl (P : Canopy B X) : P.Dom P := ⟨𝟙 _,rfl⟩

lemma Dom.trans {P Q R : Canopy B X} (h : P.Dom Q) (k : Q.Dom R) : P.Dom R := by
  obtain ⟨f,h⟩ := h
  obtain ⟨g,k⟩ := k
  exact ⟨f ≫ g,by rw [Category.assoc,k,h]⟩

lemma Dom.le {P Q : Canopy B X} (h : P.Dom Q) : Q ≤ P := by
  obtain ⟨g,h⟩ := h
  exact ⟨.alg g h⟩

lemma exists_dom (P Q : Canopy B X) : ∃ R : Canopy B X, R.Dom P ∧ R.Dom Q :=
  ⟨Q.enrich (P.base Q.p), ⟨_,(P.square Q.p).comm⟩,⟨(P.base Q.p).p,rfl⟩⟩

instance : IsDirectedOrder (Canopy B X) where
  directed P Q := by
    obtain ⟨R,h,k⟩ := exists_dom P Q
    exact ⟨R,h.le,k.le⟩

open Filter

lemma eventually_to (P : Canopy B X) : ∀ᶠ R : Canopy B X in atTop, Nonempty (R.To P) :=
  eventually_ge_atTop P

lemma eventually_lift (Q : Canopy B X') (f : X ⟶ X') :
    ∀ᶠ P : Canopy B X in atTop, Nonempty (P.Lift Q f) := by
  filter_upwards [eventually_to (Q.base f)]
  rintro P ⟨u⟩
  exact ⟨u.trans (Q.up f)⟩

lemma exists_dom_finite {I : Type*} [Finite I] (U : I → Canopy B X)
    {S : Canopy B X → Prop} (h : ∀ᶠ P in atTop, S P) :
    ∃ P, S P ∧ ∀ i, Dom P (U i) := by
  classical
  obtain ⟨R,h⟩ := eventually_atTop.1 h
  have k (s : Finset I) : ∃ P : Canopy B X, P.Dom R ∧ ∀ i ∈ s, P.Dom (U i) := by
    induction s using Finset.induction with
    | empty => exact ⟨R,.refl R,by simp⟩
    | insert i s _ ih =>
      obtain ⟨P,hp,k⟩ := ih
      obtain ⟨Q,hq,hi⟩ := exists_dom P (U i)
      refine ⟨Q,hq.trans hp,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hi
      · exact hq.trans (k j hj)
  cases nonempty_fintype I
  obtain ⟨P,hp,hU⟩ := k Finset.univ
  exact ⟨P,h P hp.le,fun i => hU i (Finset.mem_univ i)⟩

namespace Lift

abbrev Cartesian (u : P.Lift Q f) :=
  TopPB u.g P.map Q.map (B.map f)

/-- Factor through a Cartesian square. -/
lemma Cartesian.factor {u : P.Lift Q f} (h : u.Cartesian)
    {f' : X'' ⟶ X'} (v : R.Lift Q f')
    (i : X'' ⟶ X) (e : i ≫ f = f') :
    ∃ l : R.Lift P i, ∀ z, u.g (l.g z) = v.g z := by
  subst f'
  let b z := h.lift _ (B.map i (R.map z)) (v.w z)
  have wb z : P.map (b z) = B.map i (R.map z) := h.lift_snd ..
  have eq z : u.g (b z) = v.g z := h.lift_fst ..
  refine ⟨⟨b,wb,h.continuous_lift v.continuous
    ((i.hom.continuous_app _).comp R.continuous) _,?_⟩,eq⟩
  intro t z
  apply h.ext
  · rw [← u.turn,eq,eq,v.turn]
  · change P.p.hom.app _ _ = P.map _
    rw [← t.on_map]
    change t.on _ (P.map _) = _
    rw [wb,wb]
    change t.on _ (i.hom.app _ (R.p.hom.app _ _)) = _
    rw [t.on_map,t.on_map]

end Lift

lemma cartesian_up (Q : Canopy B X') (f : X ⟶ X') : (Q.up f).Cartesian :=
  Q.pb f

lemma base_factor {u : P.Lift Q f} (h : u.Cartesian)
    {Q' : Canopy B X'} (k : Q'.To Q) :
    ∃ l : (Q'.base f).To P, ∀ z, u.g (l.g z) = k.g ((Q'.up f).g z) :=
  h.factor ((Q'.up f).trans k) (𝟙 X) rfl

lemma base_mono (f : X ⟶ X') : Monotone (fun Q : Canopy B X' => Q.base f) := by
  rintro Q Q' ⟨k⟩
  obtain ⟨l,-⟩ := base_factor (Q.cartesian_up f) k
  exact ⟨l⟩

lemma Lift.Cartesian.base_trace {u : P.Lift Q f} (h : u.Cartesian)
    (hf : f.IsEtCover) {Q' : Canopy B X'} (k : Q'.To Q) :
    ∃ l : (Q'.base f).To P, ∀ a : P.net A,
      k.pull A (Net.trace h (hf.top _) A a) = Q'.trace hf A (l.pull A a) := by
  obtain ⟨l,hl⟩ := base_factor h k
  exact ⟨l,fun a =>
    (Net.trace_pull (Q'.pb f) (hf.top _) h (hf.top _) l.box k.box
      (TopPB.refl (f.hom.continuous_app _)) hl a).symm⟩


section

/-- Base change along a step: same net by definition. -/
def bc (s : C.Step k) (P : Canopy s.src X) : Canopy C (X.bc s.map) where
  Y := P.Y.bc s.map
  p := P.p.bc s.map
  cov := P.cov.bc s.map
  surj := P.surj

def Lift.bc (s : C.Step k) {P : Canopy s.src X} {Q : Canopy s.src X'} (u : P.Lift Q f) :
    (P.bc s).Lift (Q.bc s) (f.bc s.map) where
  g := u.g
  w := u.w
  continuous := u.continuous
  turn t := u.turn (s.unturn t)

def To.bc (s : C.Step k) {P Q : Canopy s.src X} (u : P.To Q) :
    (P.bc s).To (Q.bc s) :=
  Lift.bc s u

end

section

variable (P : Canopy B X) {I J : Type}

/-- Turn tuples pointwise. -/
def turn (t : B.Turn) (u : Arrayed P.map I) : Arrayed P.map I where
  x := t.on X u.x
  v i := t.on _ (u.v i)
  w i := (t.on_map _ _).symm.trans (congrArg _ (u.w i))

variable (t : B.Turn) (u : Arrayed P.map I)

@[simp] lemma turn_x : (P.turn t u).x = t.on X u.x := rfl
@[simp] lemma turn_v (i) : (P.turn t u).v i = t.on _ (u.v i) := rfl
@[simp] lemma turn_one : P.turn 1 u = u := by ext <;> simp
@[simp] lemma turn_mul (t' : B.Turn) : P.turn (t*t') u = P.turn t (P.turn t' u) := by
  ext <;> simp
@[simp] lemma turn_inv_turn : P.turn t⁻¹ (P.turn t u) = u := by ext <;> simp
@[simp] lemma turn_turn_inv : P.turn t (P.turn t⁻¹ u) = u := by ext <;> simp

lemma turn_sub (j : J → I) : P.turn t (u.sub j) = (P.turn t u).sub j := rfl

end

lemma Lift.turn_map {I : Type} (u : P.Lift Q f) (t : B.Turn) (v : Arrayed P.map I) :
    Q.turn t (u.box.map v) = u.box.map (P.turn t v) :=
  Arrayed.ext (t.on_map _ _) (funext fun _ => u.turn _ _)

end Canopy
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
