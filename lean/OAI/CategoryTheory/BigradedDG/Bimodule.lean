import OAI.CategoryTheory.BigradedDG.Bar

/-!
Parameterized actions at either end of a bar define the composite of two DG bimodules.
-/

/-! ## Full selections and maps over them -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

section
variable (D : Semicategory) {J : Type} (f : J → D.Obj)

abbrev Semicategory.sub : Semicategory where
  Obj := J
  homComplex a b := D.homComplex (f a) (f b)
  comp a b c := D.comp (f a) (f b) (f c)
  assoc' := @fun a b c d x y z => D.assoc' (a := f a) (b := f b) (c := f c) (d := f d) x y z

variable {D}

def Semicategory.Units.sub (u : D.Units) : (D.sub f).Units where
  u a := u.u (f a)
  deg a := u.deg (f a)
  d a := u.d (f a)
  after a b := u.after (f a) (f b)
  before a b := u.before (f a) (f b)

abbrev RightModule.sub (R : RightModule D) : RightModule (D.sub f) where
  C a := R.C (f a)
  act a b := R.act (f a) (f b)
  assoc' := @fun a b c x y z => R.assoc' (a := f a) (b := f b) (c := f c) x y z

abbrev LeftModule.sub (L : LeftModule D) : LeftModule (D.sub f) where
  C a := L.C (f a)
  act a b := L.act (f a) (f b)
  assoc' := @fun a b c x y z => L.assoc' (a := f a) (b := f b) (c := f c) x y z

end

namespace RightModule
variable {D : Semicategory} (P Q : RightModule D)

/-- Strict dg map (no extra homogeneity offset). -/
structure Morphism where
  hom : ∀ x, Hom (P.C x) (Q.C x)
  naturality : ∀ a b z f, hom a ((P.act a b).e z f) = (Q.act a b).e (hom b z) f

variable {P Q} {S : RightModule D} (F : Morphism P Q)

protected def Morphism.comp (f : Morphism Q S) (g : Morphism P Q) : Morphism P S where
  hom x := (f.hom x).comp (g.hom x)
  naturality := by simp [f.naturality,g.naturality]

/-- Objectwise quasi. -/
def Morphism.ObjectwiseQuasi (f : Morphism P Q) := ∀ a, (f.hom a).QuasiIso

end RightModule

namespace LeftModule
variable {D : Semicategory} (P Q : LeftModule D)

/-- Strict dg map (no extra homogeneity offset). -/
structure Morphism where
  hom : ∀ x, Hom (P.C x) (Q.C x)
  naturality : ∀ a b f z, hom b ((P.act a b).e f z) = (Q.act a b).e f (hom a z)

variable {P Q} (F : Morphism P Q) {ι : Type} (v : ι → D.Obj)

/-- Objectwise quasi. -/
def Morphism.ObjectwiseQuasi (f : Morphism P Q) := ∀ a, (f.hom a).QuasiIso

def resolveAugmentation (P : LeftModule D) : Morphism P.resolve P where
  hom := P.augmentation
  naturality := P.augmentation_mod

lemma resolveAugmentation_quasi (P : LeftModule D) {u} (h : P.Unital u) :
    P.resolveAugmentation.ObjectwiseQuasi :=
  P.quasi_augmentation h

end LeftModule

variable (M : BarData) {ι κ : Type}

abbrev RightModule.barData {D : Semicategory} (R : RightModule D) (L : LeftModule D) :
    BarData := ⟨D, R, L⟩

variable {D : Semicategory}

def RightModule.Morphism.barMap {R S : RightModule D} (F : R.Morphism S) (L : LeftModule D) :
    BarMap (R.barData L) (S.barData L) where
  obj := id
  homComplex a b := (D.homComplex a b).id
  rhs := F.hom
  lhs a := (L.C a).id
  right_natural := @fun a b z f => F.naturality a b z f
  left_natural _ _ := rfl
  comp _ _ := rfl

lemma RightModule.Morphism.quasi {R S : RightModule D} (F : R.Morphism S) (v : F.ObjectwiseQuasi)
    (L : LeftModule D) :
    (F.barMap L).onBar.QuasiIso :=
  (F.barMap L).quasi
    ⟨Function.bijective_id, fun _ _ => CochainMap.quasiIso_id _, v,
        fun _ => CochainMap.quasiIso_id _⟩

def LeftModule.Morphism.barMap {L K : LeftModule D} (F : L.Morphism K) (R : RightModule D) :
    BarMap (R.barData L) (R.barData K) where
  obj := id
  homComplex a b := (D.homComplex a b).id
  lhs := F.hom
  rhs a := (R.C a).id
  left_natural := @fun a b z f => F.naturality a b z f
  right_natural _ _ := rfl
  comp _ _ := rfl

lemma LeftModule.Morphism.quasi {L K : LeftModule D} (F : L.Morphism K) (v : F.ObjectwiseQuasi)
    (R : RightModule D) :
    (F.barMap R).onBar.QuasiIso :=
  (F.barMap R).quasi
    ⟨Function.bijective_id, fun _ _ => CochainMap.quasiIso_id _, fun _ => CochainMap.quasiIso_id _,
        v⟩

end

end OAI.CategoryTheory.BigradedDG

/-!
## Insert in the terminal left module

This realizes a tensor-enriched naturality square at arbitrary terminal degree on the full
(length-shifted) bar.
-/

namespace OAI.CategoryTheory.BigradedDG

noncomputable section

open OAI.Algebra.BigradedComplex

namespace LeftModule
variable {D : Semicategory}

structure TerminalAction (L P : LeftModule D) (A : Cochain) where
  pairAt : ∀ i, Pairing (L.C i) A (P.C i)
  natural : ∀ {a b} f x y,
    (pairAt b).e ((L.act a b).e f x) y = (P.act a b).e f ((pairAt a).e x y)

namespace TerminalAction
variable {L P Q : LeftModule D} {A B C : Cochain} (R : RightModule D) (F : L.TerminalAction P A)

def extendT : ∀ n b, Pairing (L.T n b) A (P.T n b)
  | 0 => F.pairAt
  | n+1 => fun b => TensorSum.bindLast (extendT n) (fun a => P.cons n a b)

@[simp] lemma extendT_cons (n) {a b} (x t y) :
    (F.extendT (n+1) b).e ((L.cons n a b).e x t) y =
      (P.cons n a b).e x ((F.extendT n a).e t y) := by rw [extendT]; exact TensorSum.bindLast_wrap ..

lemma extendT_applyTo {n a b} (s : BarWord D n a b) (x y) :
    (F.extendT n b).e (s.applyTo L x) y = s.applyTo P ((F.pairAt a).e x y) := by
  induction s with
  | nil => rfl
  | cons f s h => rw [BarWord.applyTo_cons,BarWord.applyTo_cons,F.extendT_cons,h]

lemma extendT_natural (n) {a b} (x t y) :
    (F.extendT n b).e ((L.TailAction n a b).e x t) y =
      (P.TailAction n a b).e x ((F.extendT n a).e t y) := by
  cases n with
  | zero => exact F.natural ..
  | succ =>
    induction t using L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons => rw [act_cons, extendT_cons, extendT_cons, act_cons]

lemma extendT_horiz (n b t y) :
    (F.extendT n b).e (L.τ n b t) y =
      P.τ n b ((F.extendT (n+1) b).e t y) := by
  induction n generalizing b with
  | zero =>
    induction t using L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons => rw [τ_zero,extendT_cons,τ_zero,extendT_natural]
  | succ n h =>
    induction t using L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons => rw [τ_cons,extendT_cons,τ_cons,map_sub,LinearMap.sub_apply,extendT_natural,
        extendT_cons, h]

def carrier (n) : Pairing ((R.barData L).layer n) A ((R.barData P).layer n) :=
  TensorSum.bindLast (F.extendT n) ((R.barData P).pairLayer n)

lemma carrier_box (n b z t y) : (F.carrier R n).e (((R.barData L).pairLayer n b).e z t) y =
    ((R.barData P).pairLayer n b).e z ((F.extendT n b).e t y) := TensorSum.bindLast_wrap ..

lemma carrier_first (n b z t y) : (F.carrier R n).e (((R.barData L).first n b).e z t) y =
    ((R.barData P).first n b).e z ((F.extendT (n+1) b).e t y) := by

  induction t using L.cons_induction with
  | _zero => simp
  | _add => simp [*]
  | _cons => rw [(R.barData L).first_cons,F.carrier_box R, F.extendT_cons,(R.barData P).first_cons]

def staged : DoubleComplex.EndAct (R.barData L).lengthComplex (R.barData P).lengthComplex A where
  layer := F.carrier R
  horiz n x y := by
    change (F.carrier R n).e ((R.barData L).faceSum n x) y = (R.barData P).faceSum n
      ((F.carrier R (n+1)).e x y)
    induction x using (R.barData L).layer_induction with
    | _zero => simp
    | _add => simp [*]
    | _box => rw [(R.barData L).face_pairLayer, F.carrier_box R, (R.barData P).face_pairLayer,map_sub,LinearMap.sub_apply,
        F.carrier_first R, F.carrier_box R, F.extendT_horiz]

def total : Pairing (R.barData L).bar A (R.barData P).bar := (F.staged R).onTot

lemma total_inc (n x y) :
    (F.total R).e ((R.barData L).inc n x) y = (R.barData P).inc n ((F.carrier R n).e x y) :=
  (F.staged R).onTot_inc n x y

lemma carrier_word {n a b} (s : BarWord D n a b) (z k y) :
    (F.carrier R n).e ((R.barData L).word s z k) y = (R.barData P).word s z
      ((F.pairAt a).e k y) := by
  rw [(R.barData L).word_pairLayer, (R.barData P).word_pairLayer, F.carrier_box]
  exact congrArg _ (F.extendT_applyTo s k y)

lemma total_word {n a b} (s : BarWord D n a b) (z k y) :
    (F.total R).e ((R.barData L).inc n ((R.barData L).word s z k)) y = (R.barData P).inc n
      ((R.barData P).word s z ((F.pairAt a).e k y)) := by
  rw [total_inc, F.carrier_word]

lemma total_lengthZero (b z t y) :
    (F.total R).e (((R.barData L).at0 b).e z t) y = ((R.barData P).at0 b).e z
      ((F.pairAt b).e t y) :=
  F.total_word R (BarWord.nil b) z t y

lemma compose (U : P.TerminalAction Q B) (V : L.TerminalAction Q C) (p : Pairing A B C)
    (h : ∀ a x y z, (U.pairAt a).e ((F.pairAt a).e x y) z = (V.pairAt a).e x (p.e y z))
    (t y z) : (U.total R).e ((F.total R).e t y) z = (V.total R).e t (p.e y z) := by
  induction t using ((R.barData L).bar_induction) with
  | _zero => simp
  | _add => simp [*]
  | _word => rw [F.total_word,U.total_word,V.total_word,h]

end TerminalAction
end LeftModule

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

noncomputable section
open OAI.Algebra.BigradedComplex

namespace RightModule
variable {D : Semicategory}

structure InitialAction (R S : RightModule D) (X : Cochain) where
 useA : ∀ i, Pairing X (R.C i) (S.C i)
 natural : ∀ {a b} x z f, (useA a).e x ((R.act a b).e z f) =
   (S.act a b).e ((useA b).e x z) f

namespace InitialAction
variable {R S U : RightModule D} {X Y Z : Cochain} (P : R.InitialAction S X) (L : LeftModule D)

def carrier (n) : Pairing X ((R.barData L).layer n) ((S.barData L).layer n) :=
  TensorSum.bind P.useA ((S.barData L).pairLayer n)

@[simp] lemma carrier_box (n a x z w) : (P.carrier L n).e x (((R.barData L).pairLayer n a).e z w) =
  ((S.barData L).pairLayer n a).e ((P.useA a).e x z) w := TensorSum.bind_wrap ..

lemma carrier_first (n a x z w) : (P.carrier L n).e x (((R.barData L).first n a).e z w) =
  ((S.barData L).first n a).e ((P.useA a).e x z) w := by
 induction w using L.cons_induction with
 | _zero => simp
 | _add => simp [*]
 | _cons => rw [(R.barData L).first_cons,(S.barData L).first_cons,P.carrier_box L,P.natural]

def staged : DoubleComplex.Act X (R.barData L).lengthComplex (S.barData L).lengthComplex where
 p := P.carrier L
 horz n x t := by
   change (S.barData L).faceSum _ ((P.carrier L _).e x t) = (P.carrier L _).e x
     ((R.barData L).faceSum n t)
   induction t using (R.barData L).layer_induction with
   | _zero => simp
   | _add => simp [*]
   | _box =>
      rw [P.carrier_box L, (S.barData L).face_pairLayer]
      rw [(R.barData L).face_pairLayer, map_sub, P.carrier_first L, P.carrier_box L]

def total : Pairing X (R.barData L).bar (S.barData L).bar := (P.staged L).total

@[simp] lemma total_inc (n) {i x} (h : x ∈ X.G i) (z) :
   (P.total L).e x ((R.barData L).inc n z) = DoubleComplex.braid i n • (S.barData L).inc n
     ((P.carrier L n).e x z) :=
 (P.staged L).use_total h n z

@[simp] lemma carrier_word {n a b} (s : BarWord D n a b) (x z k) :
 (P.carrier L n).e x ((R.barData L).word s z k) = (S.barData L).word s ((P.useA b).e x z) k :=
   P.carrier_box L ..

@[simp] lemma total_word {n a b i} (s : BarWord D n a b) {x} (h : x ∈ X.G i) (z k) :
 (P.total L).e x ((R.barData L).inc n ((R.barData L).word s z k)) = DoubleComplex.braid i n •
   (S.barData L).inc n ((S.barData L).word s ((P.useA b).e x z) k) := by rw [P.total_inc L n h,P.carrier_word]

lemma compose (Q : S.InitialAction U Y) (F : R.InitialAction U Z)
    (p : Pairing Y X Z) (h : ∀ a x y z, (Q.useA a).e x ((P.useA a).e y z) =
      (F.useA a).e (p.e x y) z) (x y z) : (Q.total L).e x ((P.total L).e y z) =
      (F.total L).e (p.e x y) z := by
 refine (P.staged L).compose (Q.staged L) (F.staged L) p (fun n x y z => ?_) x y z
 change (Q.carrier L n).e x ((P.carrier L n).e y z) = (F.carrier L n).e (p.e x y) z
 induction z using (R.barData L).layer_induction with
 | _zero => simp
 | _add => simp [*]
 | _box => rw [P.carrier_box L,Q.carrier_box L,F.carrier_box L,h]

end InitialAction
end RightModule

structure Bimodule (A B : Semicategory) where
 C : A.Obj → B.Obj → Cochain
 rightAct : ∀ i j b, Pairing (C j b) (A.homComplex i j) (C i b)
 leftAct : ∀ a i j, Pairing (B.homComplex i j) (C a i) (C a j)
 assocLeft : ∀ a {i j k} q p x, (leftAct a j k).e q ((leftAct a i j).e p x) =
    (leftAct a i k).e ((B.comp i j k).e q p) x
 assocRight : ∀ {i j k} b x q p, (rightAct i k b).e x ((A.comp i j k).e q p) =
    (rightAct i j b).e ((rightAct j k b).e x q) p
 assoc' : ∀ {a b i j} q x p,
    (rightAct i j b).e ((leftAct j a b).e q x) p = (leftAct i a b).e q ((rightAct i j a).e x p)

namespace Bimodule
variable {A B C : Semicategory}
variable (P : Bimodule A B) (Q : Bimodule B C)

abbrev right (b : B.Obj) : RightModule A :=
  ⟨fun a => P.C a b, fun i j => P.rightAct i j b, fun z y x => P.assocRight b z y x⟩

abbrev left (a : A.Obj) : LeftModule B := ⟨P.C a, P.leftAct a, fun y x k => P.assocLeft a y x k⟩

structure Unital (u : A.Units) (v : B.Units) : Prop where
  a : ∀ b, (P.right b).Unital u
  b : ∀ a, (P.left a).Unital v

abbrev initialAct (i j) : (P.right i).InitialAction (P.right j) (B.homComplex i j) :=
  ⟨fun a => P.leftAct a i j, fun x z f => (P.assoc' x z f).symm⟩

abbrev terminalAct (i j) : (P.left j).TerminalAction (P.left i) (A.homComplex i j) :=
  ⟨fun a => P.rightAct i j a, fun x y z => P.assoc' x y z⟩

abbrev barData (a c) := (Q.right c).barData (P.left a)

def barCompose : Bimodule A C where
 C a c := (P.barData Q a c).bar
 rightAct i j c := (P.terminalAct i j).total (Q.right c)
 leftAct i j k := (Q.initialAct j k).total (P.left i)
 assocLeft := @fun a _ _ _ x y z => (Q.initialAct _ _).compose (P.left a)
    (Q.initialAct _ _) (Q.initialAct _ _) _ (fun i x y z => Q.assocLeft i x y z) x y z
 assocRight := @fun _ _ _ c x y z => ((P.terminalAct _ _).compose (Q.right c)
    (P.terminalAct _ _) (P.terminalAct _ _) _ (fun i x y z => (P.assocRight i x y z).symm) x y z).symm
 assoc' := @fun a c i j x z y => by
    change ((P.terminalAct i j).total (Q.right c)).e (((Q.initialAct a c).total (P.left j)).e x z)
      y =
      ((Q.initialAct a c).total (P.left i)).e x (((P.terminalAct i j).total (Q.right a)).e z y)
    induction x using (C.homComplex a c).cx.toGrading.induction with
    | A => simp only [map_add,LinearMap.add_apply, *]
    | H q x hx =>
       induction z using (P.barData Q j a).bar_induction with
       | _zero => simp
       | _add => simp only [map_add,LinearMap.add_apply, *]
       | _word n k b s z w =>
          rw [RightModule.InitialAction.total_word _ _ s hx, LeftModule.TerminalAction.total_word _
              (P.terminalAct i j) s z w]
          simp only [map_smul, LinearMap.smul_apply]
          rw [LeftModule.TerminalAction.total_word, RightModule.InitialAction.total_word _ _ s hx]

theorem unital {u : A.Units} {v : B.Units} {w : C.Units} (x : P.Unital u v) (y : Q.Unital v w) :
    (barCompose P Q).Unital u w := by
  constructor
  · intro c a t
    change ((P.terminalAct a a).total (Q.right c)).e t (u.u a) = t
    induction t using (P.barData Q a c).bar_induction with
    | _zero => simp
    | _add => simp [*]
    | _word n i j s z k =>
      rw [LeftModule.TerminalAction.total_word]; exact congrArg _ (congrArg _ (show ((P.terminalAct a a).pairAt i).e k (u.u a) = k from x.a _ _ k))
  intro a c t
  change ((Q.initialAct c c).total (P.left a)).e (w.u c) t = t
  induction t using (P.barData Q a c).bar_induction with
  | _zero => simp
  | _add => simp [*]
  | _word n i j s z k =>
    rw [RightModule.InitialAction.total_word _ _ s (w.deg c), DoubleComplex.zero_braid, one_smul]
    rw [show ((Q.initialAct c c).useA j).e (w.u c) z = z from y.b _ _ z]

structure Map (P P' : Bimodule A B) where
 f : ∀ i j, Hom (P.C i j) (P'.C i j)
 right_natural : ∀ i j b z t, f i b ((P.rightAct i j b).e z t) = (P'.rightAct i j b).e (f j b z) t
 left_natural : ∀ a i j z t, f a j ((P.leftAct a i j).e z t) = (P'.leftAct a i j).e z (f a i t)

def Map.asLeft {P P' : Bimodule A B} (F : Map P P') (a) : (P.left a).Morphism (P'.left a) :=
  ⟨F.f a, F.left_natural a⟩

def Map.asRight {P P' : Bimodule A B} (F : Map P P') (b) : (P.right b).Morphism (P'.right b) :=
  ⟨fun i => F.f i b, fun i j => F.right_natural i j b⟩

end Bimodule

end

end OAI.CategoryTheory.BigradedDG
