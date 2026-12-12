import OAI.CategoryTheory.BigradedDG.BarInterchange

/-!
Bar composition is functorial on bimodule maps. Its associator is natural and satisfies the pentagon
identity on homogeneous words.
-/

namespace OAI.CategoryTheory.BigradedDG

noncomputable section
open OAI.Algebra.BigradedComplex

namespace Bimodule
variable {A B C : Semicategory}
namespace Map
attribute [local implicit_reducible] Bimodule.barCompose
variable {P Q S : Bimodule A B} {H K L : Bimodule B C} (p : P.Map Q) (s : Q.Map S) (q : H.Map K)
  (t : K.Map L)

def barMap (i k) : BarMap (P.barData H i k) (Q.barData K i k) where
 obj x := x
 homComplex x y := (B.homComplex x y).id
 rhs x := q.f x k
 lhs x := p.f i x
 comp := fun _ _ => rfl
 right_natural := fun z f => q.right_natural _ _ k z f
 left_natural := fun x y => p.left_natural i _ _ x y

lemma mapWord_eq {n x y} (d : BarWord B n x y) i k : BarWord.map (p.barMap q i k) d = d := by
 induction d with
 | nil => rfl
 | cons x s h => rw [BarWord.map,h]; rfl

lemma then_word {n a b} (i k) (d : BarWord B n a b) (x y) :
 (p.barMap q i k).onBar ((P.barData H i k).inc n ((P.barData H i k).word d x y)) =
     (Q.barData K i k).inc n ((Q.barData K i k).word d (q.f b k x) (p.f i a y)) := by
 rw [BarMap.onBar_inc, BarMap.onBar_word]
 exact congrArg (fun g => (Q.barData K i k).inc n ((Q.barData K i k).word g _ _))
   (p.mapWord_eq q d i k)

def horizontalComp : (P.barCompose H).Map (Q.barCompose K) where
 f i k := (p.barMap q i k).onBar
 right_natural i j k z y := by
   change (p.barMap q i k).onBar (((P.terminalAct i j).total (H.right k)).e z y) =
     ((Q.terminalAct i j).total (K.right k)).e ((p.barMap q j k).onBar z) y
   induction z using (P.barData H j k).bar_induction with
   | _zero => simp
   | _add => simp [*]
   | _word n a b s z h =>
     rw [LeftModule.TerminalAction.total_word, p.then_word, p.then_word,
         LeftModule.TerminalAction.total_word]
     exact congrArg (fun h => (Q.barData K i k).inc n ((Q.barData K i k).word s _ h))
       (p.right_natural i j a h y)
 left_natural i j k z y := by
   change (p.barMap q i k).onBar (((H.initialAct j k).total (P.left i)).e z y) =
     ((K.initialAct j k).total (Q.left i)).e z ((p.barMap q i j).onBar y)
   induction z using (C.homComplex j k).cx.toGrading.induction with
   | A z w hz hw => rw [map_add,LinearMap.add_apply,CochainMap.map_add,map_add,LinearMap.add_apply,hz,hw]
   | H r z kZ =>
     induction y using (P.barData H i j).bar_induction with
     | _zero => simp
     | _add => simp [*]
     | _word n a b s x y =>
       rw [RightModule.InitialAction.total_word _ _ s kZ, CochainMap.map_smul, p.then_word,
           p.then_word, RightModule.InitialAction.total_word _ _ s kZ]
       change _ • ((Q.barData K i k).inc n ((Q.barData K i k).word s
             (q.f b k ((H.leftAct b j k).e z x)) _)) = _
       rw [q.left_natural]

def compose : P.Map S where
 f a b := (s.f a b).comp (p.f a b)
 right_natural i j c x y := by simp [p.right_natural,s.right_natural]
 left_natural i j c x y := by simp [p.left_natural,s.left_natural]

@[ext] lemma ext_apply {p t : P.Map Q} (h : ∀ i j x, p.f i j x = t.f i j x) : p = t := by
 cases p; cases t; congr
 exact funext fun _ => funext fun _ => CochainMap.eq_of_apply_eq (h _ _)

def id (P : Bimodule A B) : Map P P :=
 ⟨fun i j => (P.C i j).id, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

@[simp] lemma horizontalComp_id (P : Bimodule A B) (H : Bimodule B C) :
    horizontalComp (id P) (id H) = id (P.barCompose H) :=
 ext_apply fun i k x => by
   change (BarMap.id (P.barData H i k)).onBar x = x
   rw [BarMap.id_onBar]; rfl

lemma horizontalComp_compose :
    (p.compose s).horizontalComp (q.compose t) = ((p.horizontalComp q).compose
        (s.horizontalComp t)) :=
 ext_apply fun i k x => by
   change ((p.compose s).barMap (q.compose t) i k).onBar x = (s.barMap t i k).onBar
     ((p.barMap q i k).onBar x)

   have e : ((p.compose s).barMap (q.compose t) i k).onBar= ((s.barMap t i k).onBar).comp ((p.barMap q i k).onBar) := by rw [← BarMap.compose_onBar]; rfl
   rw [e]; rfl

/-- Objectwise quasi. -/
def ObjectwiseQuasi (p : P.Map Q) : Prop := ∀ i j, (p.f i j).QuasiIso

lemma horizontalComp_quasi (x : p.ObjectwiseQuasi) (y : q.ObjectwiseQuasi) :
    (p.horizontalComp q).ObjectwiseQuasi := by
 intro i k
 exact (p.barMap q i k).quasi ⟨Function.bijective_id, fun _ _ => CochainMap.quasiIso_id _,
     fun _ => y _ _, fun _ => x _ _⟩

end Map
end Bimodule

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

namespace Bimodule
variable {A B C : Semicategory}
variable (P : Bimodule A B) (Q : Bimodule B C)

def word (a c) {n : ℕ} {b b' : B.Obj} (s : BarWord B n b b') :
    Q.C b' c →ₗ[ℂ] P.C a b →ₗ[ℂ] (P.barCompose Q).C a c :=
  ((P.barData Q a c).word s).compr₂ ((P.barData Q a c).inc n)

@[simp] lemma rightAct_word {i j : A.Obj} {a a' : B.Obj} {b : C.Obj} {m : ℕ} (s : BarWord B m a a')
    (x : A.homComplex i j) (z : Q.C a' b) (w : P.C j a) :
    ((P.barCompose Q).rightAct i j b).e (word P Q j b s z w) x =
      word P Q i b s z ((P.rightAct i j a).e w x) := by
  change ((P.terminalAct i j).total (Q.right b)).e _ _ = _
  convert! LeftModule.TerminalAction.total_word (Q.right b) (P.terminalAct i j) s z w x

@[simp] lemma leftAct_word {a : A.Obj} {b b' : B.Obj} {i j : C.Obj} {q x}
    (h : x ∈ (C.homComplex i j).G q) {m : ℕ} (s : BarWord B m b b') (z : Q.C b' i) (t : P.C a b) :
   ((P.barCompose Q).leftAct a i j).e x (word P Q a i s z t) =
     DoubleComplex.braid q m • word P Q a j s ((Q.leftAct b' i j).e x z) t := by
  change ((Q.initialAct i j).total (P.left a)).e _ _ = _
  convert! (Q.initialAct i j).total_word (P.left a) s h z t

lemma word_eq (a c) {b b' : B.Obj} {n} (s : BarWord B n b b') (x y) :
    word P Q a c s x y = (P.barData Q a c).inc n ((P.barData Q a c).word s x y) := rfl

-- Useful orientation/g terms.
lemma word_mem (a c) {b b' : B.Obj} {n : ℕ} {s : BarWord B n b b'} {x y q r t} (p : s.Homogeneous r)
    (h : x ∈ (Q.C b' c).G q) (k : y ∈ (P.C a b).G t) :
    word P Q a c s x y ∈ ((P.barCompose Q).C a c).G ((q+(r+t))+DoubleComplex.degreeShift n) :=
      (P.barData Q a c).inc_G ((P.barData Q a c).word_G s p h k)

@[elab_as_elim] lemma wordInduction_entry (a c) {u : (P.barCompose Q).C a c → Prop}
    (x : (P.barCompose Q).C a c)
    (zero : u 0) (add : ∀ x y, u x → u y → u (x+y))
    (word : ∀ {n b b' i} (s : BarWord B n b b'), s.Homogeneous i →
       ∀ ⦃y k⦄, y ∈ (Q.C b' c).G k →
       ∀ ⦃x j⦄, x ∈ (P.C a b).G j → u (word P Q a c s y x)) : u x :=
  (P.barData Q a c).homogeneous_bar_induction zero add (@fun _n _ _ s _ g _ _ h _ _ l => word s g h
      l) x

@[elab_as_elim] lemma wordInduction_first (a c) {u : (P.barCompose Q).C a c → Prop}
    (x : (P.barCompose Q).C a c)
    (zero : u 0) (add : ∀ x y, u x → u y → u (x+y))
    (word : ∀ {n b b' i} (s : BarWord B n b b'), s.Homogeneous i →
       ∀ ⦃y k⦄, y ∈ (Q.C b' c).G k →
       ∀ x, u (word P Q a c s y x)) : u x :=
 wordInduction_entry P Q a c (u := u) x zero add (@fun _ _ _ _ s g _ _ h x _ _ => word s g h x)

/-- No grade restricted on any factor. -/
@[elab_as_elim] lemma word_induction (a c) {u : (P.barCompose Q).C a c → Prop}
    (x : (P.barCompose Q).C a c)
    (zero : u 0) (add : ∀ x y, u x → u y → u (x+y))
    (word : ∀ {n b b'} (s : BarWord B n b b'), ∀ y x, u (word P Q a c s y x)) : u x :=
 wordInduction_entry P Q a c (u := u) x zero add (@fun _ _ _ _ s _ y _ _ x _ _ => word s y x)

variable {D : Semicategory} (R : Bimodule C D)
open BarInterchange
open DoubleBar

lemma left_word_eq {a d} {c c' : C.Obj} {n} (s : BarWord C n c c') (x : R.C c' d)
    (y : (P.barCompose Q).C a c) :
    word (P.barCompose Q) R a d s x y = (outerL Q (R.right d) (P.left a)).inc n ((outerL Q (R.right d) (P.left a)).word s x y) := by rfl

lemma right_word_eq {a d} {b b' : B.Obj} {m} (t : BarWord B m b b') (x : (Q.barCompose R).C b' d)
    (y : P.C a b) :
    word P (Q.barCompose R) a d t x y = (outerR Q (R.right d) (P.left a)).inc m ((outerR Q (R.right d) (P.left a)).word t x y) := by rfl

end Bimodule

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

namespace Bimodule
variable {A B C D : Semicategory} (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D)
open BarInterchange
open DoubleBar

def assocObj (a d) :
    Iso (((P.barCompose Q).barCompose R).C a d).cx ((P.barCompose (Q.barCompose R)).C a d).cx :=
   BarInterchange.barIso Q (R.right d) (P.left a)

set_option maxHeartbeats 1200000 in
lemma assoc_word {a : A.Obj} {n m : ℕ} {b b' : B.Obj} {c c' : C.Obj} {d : D.Obj}
    {s : BarWord C n c c'} (t : BarWord B m b b') {i j} (p : s.Homogeneous i) {z}
      (h : z ∈ (R.C c' d).G j) (y k) :
    (assocObj P Q R a d).hom (word (P.barCompose Q) R a d s z (word P Q a c t y k)) =
      (DoubleComplex.braid (j+i) m * Double.twist m n) • word P (Q.barCompose R) a d t
        (word Q R b' d s z y) k := by
 let W := BarInterchange.outerL Q (R.right d) (P.left a)
 let W' := BarInterchange.outerR Q (R.right d) (P.left a)
 refine (congrArg ((assocObj P Q R a d).hom) (left_word_eq P Q R s z (word P Q a c t y k))).trans ?_
 have v : (P.barData Q a c).inc m ((P.barData Q a c).word t y k) = word P Q a c t y k :=
   (word_eq ..).symm

 calc
  _ = (DoubleComplex.braid (j+i) m * Double.twist m n) • W'.inc m
      (W'.word t ((Q.barData R b' d).inc n ((Q.barData R b' d).word s z y)) k) := by
       exact ((congrArg ((assocObj P Q R a d).hom) (congrArg (fun x => W.inc n (W.word s z x))
               (word_eq ..))).trans
         ( BarInterchange.barIso_word Q (R.right d) (P.left a) p t h y k))
  _ = (DoubleComplex.braid (j+i) m * Double.twist m n) • W'.inc m
      (W'.word t (word Q R b' d s z y) k) := by
       exact congrArg ((DoubleComplex.braid (j+i) m * Double.twist m n) • ·)
         (congrArg (W'.inc m) (congrArg (fun x => W'.word t x k) (word_eq ..).symm))
  _ = _ := congrArg ((DoubleComplex.braid (j+i) m * Double.twist m n) • ·) (right_word_eq P Q R t (word Q R b' d s z y) k).symm

lemma assocWord_right {a a' : A.Obj} {n m : ℕ} {b b' : B.Obj} {c c' : C.Obj} {d : D.Obj}
    {s : BarWord C n c c'} (t : BarWord B m b b') {i j} (p : s.Homogeneous i) {z}
    (h : z ∈ (R.C c' d).G j) (y k) (x : A.homComplex a a') :
   (assocObj P Q R a d).hom (((P.barCompose Q).barCompose R|>.rightAct a a' d).e
     (word (P.barCompose Q) R a' d s z (word P Q a' c t y k)) x) =
   ((P.barCompose (Q.barCompose R)).rightAct a a' d).e ((assocObj P Q R a' d).hom
     (word (P.barCompose Q) R a' d s z (word P Q a' c t y k))) x := by
 rw [rightAct_word, rightAct_word, assoc_word P Q R t p h, assoc_word P Q R t p h, map_smul,
     LinearMap.smul_apply, rightAct_word]

lemma assoc_right {a a' d} x
    (t : ((P.barCompose Q).barCompose R).C a' d) :
   (assocObj P Q R a d).hom (((P.barCompose Q).barCompose R|>.rightAct a a' d).e t x) =
   ((P.barCompose (Q.barCompose R)).rightAct a a' d).e ((assocObj P Q R a' d).hom t) x := by
 induction t using wordInduction_first (P.barCompose Q) R a' d with
 | zero=> simp only [map_zero,LinearMap.zero_apply, CochainMap.map_zero]
 | add=> simp only [map_add,CochainMap.map_add,LinearMap.add_apply, *]
 | @word n c c' i s p z j h t=>
    induction t using word_induction P Q a' c with
    | zero=> simp only [map_zero,LinearMap.zero_apply, CochainMap.map_zero]
    | add=>simp only [map_add,CochainMap.map_add,LinearMap.add_apply, *]
    | word=> apply assocWord_right _ _ _ _ p h

end Bimodule

end

end OAI.CategoryTheory.BigradedDG

/-! Associator as DG natural transformation. -/

namespace OAI.CategoryTheory.BigradedDG.Bimodule

noncomputable section
open OAI.Algebra.BigradedComplex

open DoubleBar
variable {A B C D : Semicategory} (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D)
section
variable {a : A.Obj} {n m : ℕ} {b b' : B.Obj} {c c' : C.Obj} {d d' : D.Obj}
    {s : BarWord C n c c'} (t : BarWord B m b b')

lemma assocWord_left {i j} (p : s.Homogeneous i) {z}
    (h : z ∈ (R.C c' d).G j) (y k)
    {x q} (hx : x ∈ (D.homComplex d d').G q) :
    (assocObj P Q R a d').hom (((P.barCompose Q).barCompose R|>.leftAct a d d').e x
      (word (P.barCompose Q) R a d s z (word P Q a c t y k))) =
    ((P.barCompose (Q.barCompose R)).leftAct a d d').e x ((assocObj P Q R a d).hom
     (word (P.barCompose Q) R a d s z (word P Q a c t y k))) := by
  rw [leftAct_word _ _ hx, assoc_word P Q R t p h, CochainMap.map_smul, map_smul,
      leftAct_word _ _ hx,
   assoc_word P Q R t p ((R.leftAct c' d d').deg hx h), leftAct_word _ _ hx, map_smul, LinearMap.smul_apply]
  simp only [smul_smul]
  rw [show (q+j)+i = q+(j+i) from by abel, DoubleComplex.braid_add]
  congr 1
  ac_rfl

lemma assoc_left x (t : ((P.barCompose Q).barCompose R).C a d) :
   (assocObj P Q R a d').hom (((P.barCompose Q).barCompose R|>.leftAct a d d').e x t) =
   ((P.barCompose (Q.barCompose R)).leftAct a d d').e x ((assocObj P Q R a d).hom t) := by
 induction x using (D.homComplex d d').cx.toGrading.induction with
 | A=> simp only [map_add,CochainMap.map_add,LinearMap.add_apply, *]
 | H i x hx=>
     induction t using wordInduction_first (P.barCompose Q) R a d with
     | zero=> simp only [map_zero,CochainMap.map_zero]
     | add=> simp only [map_add,CochainMap.map_add, *]
     | @word n c c' j s hs y q h yQ=>
        induction yQ using word_induction P Q a c with
        | zero=> simp only [map_zero,CochainMap.map_zero]
        | add=> simp only [map_add,CochainMap.map_add, *]
        | word=> exact assocWord_left _ _ _ _ hs h _ _ hx

end

/-- Associator, strict nat. -/
def assoc : Map ((P.barCompose Q).barCompose R) (P.barCompose (Q.barCompose R)) where
 f i j := (assocObj P Q R i j).hom
 right_natural _i _j _d t x := assoc_right P Q R x t
 left_natural _i _j _k x := assoc_left P Q R x

end

end OAI.CategoryTheory.BigradedDG.Bimodule

namespace OAI.CategoryTheory.BigradedDG.Bimodule

open OAI.Algebra.BigradedComplex
noncomputable section

open DoubleBar
namespace Map
variable {A B C D E : Semicategory}
variable {P P' P'' : Bimodule A B} {Q Q' : Bimodule B C} {R R' : Bimodule C D} {S : Bimodule D E}

lemma assoc_quasi : (assoc P Q R).ObjectwiseQuasi := fun i j => (assocObj P Q R i j).quasiIso

variable (F : P.Map P') (G : Q.Map Q') (H : R.Map R')

@[simp]
lemma compose_app (T : P'.Map P'') (a b x) : (F.compose T).f a b x = T.f a b (F.f a b x) := rfl

@[simp] lemma apply_id (a b x) : (id P).f a b x = x := rfl

@[simp] lemma horizontalComp_apply {n : ℕ} {i : A.Obj} {j j' : B.Obj} {k : C.Obj}
    (w : BarWord B n j j') (y : Q.C j' k) (z : P.C i j) :
    (F.horizontalComp G).f i k (word P Q i k w y z) = word P' Q' i k w (G.f j' k y)
      (F.f i j z) := by
  convert! then_word F G i k w y z

def assocSign (u n : ℕ) (e : Degree) := DoubleComplex.braid e u * Double.twist u n

lemma assoc_app {i : A.Obj} {b b' : B.Obj} {c c' : C.Obj} {d : D.Obj} {u m : ℕ}
    {s : BarWord C m c c'} {k j}
    (v : s.Homogeneous k) (p : BarWord B u b b') {z} (h : z ∈ (R.C c' d).G j) y t :
    (assoc P Q R).f i d (word _ R i d s z (word P Q i c p y t)) = assocSign u m (j + k) •
        word P _ i d p (word Q R b' d s z y) t := by
  change (assocObj _ _ _ i d).hom _ = _
  convert! assoc_word P Q R p v h y t

lemma assoc_natural : ((F.horizontalComp G).horizontalComp H).compose (assoc P' Q' R') =
    (assoc P Q R).compose (F.horizontalComp (G.horizontalComp H)) := by
  apply ext_apply; intro i d x
  simp only [compose_app]
  induction x using wordInduction_first (P.barCompose Q) R i d with
  | zero=> simp
  | add=> simp only [CochainMap.map_add, *]
  | @word m c c' e s p z k v t=>
    induction t using word_induction P Q i c with
    | zero=> simp only [map_zero,CochainMap.map_zero]
    | add=>simp only [map_add,CochainMap.map_add, *]
    | @word n a b u y x=>
       have w : H.f c' d z ∈ (R'.C c' d).G k := (H.f c' d).preservesDegree v
       rw [horizontalComp_apply, horizontalComp_apply, assoc_app p _ v, assoc_app p _ w,
           CochainMap.map_smul, horizontalComp_apply, horizontalComp_apply]

local notation:58 a " ** " b => Bimodule.barCompose a b
local notation:58 a " **ₕ " b => Map.horizontalComp a b
variable (P Q R S)
local notation "X" => (((P ** Q) ** R) ** S)
local notation "Y" => (P ** (Q ** (R ** S)))
def pentagonShort : Map X Y :=
 (assoc (P**Q) R S).compose (assoc P Q (R**S))

def pentagonLong : Map X Y :=
 (((assoc P Q R) **ₕ (id S)).compose (assoc P (Q**R) S)).compose ((id P) **ₕ assoc Q R S)

private lemma braid_degreeShift (q m : ℕ) :
    DoubleComplex.braid (DoubleComplex.degreeShift q) m = Double.twist m q := by
 rw [DoubleComplex.braid, DoubleComplex.sign_degreeShift]; rw [← pow_mul, Double.twist, Nat.mul_comm]

private theorem assocSign_pentagon (w v u : ℕ) (k s h i : Degree) :
    assocSign w v ((k+(s+h)+DoubleComplex.degreeShift u)+i) = assocSign w v (h+i) *
      assocSign w u (k+s) := by
  rw [show k+(s+h)+DoubleComplex.degreeShift u+i = (h+i)+(k+s)+DoubleComplex.degreeShift
      u from by abel]
  unfold assocSign; rw [DoubleComplex.braid_add, DoubleComplex.braid_add, braid_degreeShift u w]
  ring

lemma pentagon_word {a : A.Obj} {b b' : B.Obj} {c c' : C.Obj} {d d' : D.Obj} {e : E.Obj} {w v u : ℕ}

    (r : BarWord B w b b') {s : BarWord C v c c'} {t : BarWord D u d d'} {z k g f}{zs gs}
    (y : Q.C b' c) (x : P.C a b) (kz : z ∈ (R.C c' d).G k) (kg : g ∈ (S.C d' e).G f)
    (p : s.Homogeneous zs) (l : t.Homogeneous gs) :
    let h := word ((P**Q)**R) S a e t g (word (P**Q) R a d s z (word P Q a c r y x))
    (pentagonLong P Q R S).f a e h = (pentagonShort P Q R S).f a e h := by
 dsimp only
 unfold pentagonLong pentagonShort
 rw [compose_app, compose_app, compose_app]
 rw [horizontalComp_apply, apply_id, assoc_app p r kz, assoc_app l s kg,
   map_smul, CochainMap.map_smul]
 have Lw := word_mem R S c' e l kg kz
 rw [assoc_app l r kg]
 rw [CochainMap.map_smul, CochainMap.map_smul, CochainMap.map_smul,
     assoc_app p r Lw, horizontalComp_apply, apply_id, assoc_app l _ kg]
 rw [assocSign_pentagon]
 rw [map_smul, LinearMap.smul_apply]
 simp only [smul_smul]
 congr 1
 ac_rfl

theorem pentagon : pentagonLong P Q R S = pentagonShort P Q R S := by
 apply ext_apply; intro a e x
 induction x using wordInduction_first (((P**Q)**R)) S a e with
 | zero => simp
 | add => simp [*]
 | @word k i j q t p z d h t0 =>

    induction t0 using wordInduction_first (P**Q) R a i with
    | zero=> simp only [map_zero,CochainMap.map_zero]
    | add=> simp only [map_add, CochainMap.map_add, *]
    | @word c u v d' s p' y r g x =>
       induction x using word_induction P Q a u with
       | zero=> simp only [map_zero, CochainMap.map_zero]
       | add=> simp only [map_add, CochainMap.map_add, *]
       | word=> exact pentagon_word P Q R S _ _ _ g h p' p

end Map

end

end OAI.CategoryTheory.BigradedDG.Bimodule
