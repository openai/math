import OAI.CategoryTheory.BigradedDG.BarLeftTotalization

/-!
Interchanging the two bar lengths gives an isomorphism of iterated bars. The formula on homogeneous
words accounts for both length shifts.
-/

namespace OAI.CategoryTheory.BigradedDG

noncomputable section
open OAI.Algebra.BigradedComplex

variable {D : Semicategory}
namespace UngradedMaps
namespace FromLeft

structure HomL (L L' : LeftModule D) where
 f : ∀ i, L.C i →ₗ[ℂ] L'.C i
 ax : ∀ {i j} x t, f j ((L.act i j).e x t) = (L'.act i j).e x (f i t)

namespace HomL
variable {M N : LeftModule D} (F : HomL M N) (R : RightModule D)

def tail : ∀ n b, M.T n b →ₗ[ℂ] N.T n b
 | 0=> F.f
 | n+1=> fun b=> TensorSum.extendL (fun a=> (((N.cons n a b).e.flip).comp (tail n a)).flip)

@[simp] lemma tail_cons (n a b x y) : F.tail (n+1) b ((M.cons n a b).e x y) =
    (N.cons n a b).e x (F.tail n a y) := by rw [tail]; exact TensorSum.extendL_apply ..

@[simp] lemma tail_word {m a b} (p : BarWord D m a b) (k) :
    F.tail m b (p.applyTo M k) = p.applyTo N (F.f a k) := by
 induction p with
 | nil => rfl
 | cons _ _ h => rw [BarWord.applyTo_cons,F.tail_cons,BarWord.applyTo_cons,h]

lemma tail_act (n a b f k) : F.tail n b ((M.TailAction n a b).e f k) =
    (N.TailAction n a b).e f (F.tail n a k) := by
 cases n with
 | zero=> exact F.ax ..
 | succ n=>
   induction k using M.cons_induction with
   | _zero=> simp
   | _add=> simp [*]
   | _cons=> rw [LeftModule.act_cons,F.tail_cons,F.tail_cons, LeftModule.act_cons]

lemma tail_τ (n b k) : F.tail n b (M.τ n b k) = N.τ n b (F.tail (n+1) b k) := by
 induction n generalizing b with
 | zero=>
    induction k using M.cons_induction with
    | _zero=> simp
    | _add=> simp only [map_add,CochainMap.map_add, *]
    | _cons=> rw [LeftModule.τ_zero,F.tail_act,F.tail_cons, LeftModule.τ_zero]
 | succ n h=>
    induction k using M.cons_induction with
    | _zero=> simp
    | _add=> simp only [map_add,CochainMap.map_add, *]
    | _cons=> rw [LeftModule.τ_cons,map_sub,F.tail_act,F.tail_cons,F.tail_cons,LeftModule.τ_cons,h]

def layers (n) : (R.barData M).layer n→ₗ[ℂ] (R.barData N).layer n :=
 TensorSum.extendL fun i => ((((R.barData N).pairLayer n i).e.flip).comp (tail F n i)).flip

@[simp] lemma layers_box (n i x k) : F.layers R n (((R.barData M).pairLayer n i).e x k) =
    ((R.barData N).pairLayer n i).e x (F.tail n i k) := TensorSum.extendL_apply ..

lemma layers_first (n i x k) : F.layers R n (((R.barData M).first n i).e x k) =
    ((R.barData N).first n i).e x (F.tail (n+1) i k) := by
 induction k using M.cons_induction with
 | _zero=> simp
 | _add=> simp [*]
 | _cons=> rw [BarData.first_cons,F.tail_cons,BarData.first_cons,F.layers_box]

@[simp] lemma layers_word {m a b} (s : BarWord D m a b) (x y) :
    F.layers R m ((R.barData M).word s x y) =
    (R.barData N).word s x (F.f a y) := by rw [BarData.word_pairLayer,BarData.word_pairLayer,F.layers_box,F.tail_word]

lemma face (n x) :
    F.layers R n ((R.barData M).faceSum n x) = (R.barData N).faceSum n (F.layers R (n+1) x) := by
 induction x using (R.barData M).layer_induction with
 | _zero=> simp
 | _add=> simp [*]
 | _box=> rw [BarData.face_pairLayer,F.layers_box,BarData.face_pairLayer,map_sub,F.layers_first,F.layers_box,F.tail_τ]

end HomL
end FromLeft
namespace FromRight

structure HomR (R R' : RightModule D) where
 f : ∀ i, R.C i →ₗ[ℂ] R'.C i
 ax : ∀ {i j} x t, f i ((R.act i j).e x t) = (R'.act i j).e (f j x) t

namespace HomR
variable {R S : RightModule D} (L : LeftModule D) (F : HomR R S)

def layers (n) : (R.barData L).layer n→ₗ[ℂ] (S.barData L).layer n :=
 TensorSum.extendL fun i => ((S.barData L).pairLayer n i).e.comp (F.f i)

@[simp] lemma layers_box (n i x k) : F.layers L n (((R.barData L).pairLayer n i).e x k) =
    ((S.barData L).pairLayer n i).e (F.f i x) k := TensorSum.extendL_apply ..

lemma layers_first (n i x k) : F.layers L n (((R.barData L).first n i).e x k) =
    ((S.barData L).first n i).e (F.f i x) k := by
 induction k using L.cons_induction with
 | _zero=> simp
 | _add=> simp [*]
 | _cons=> rw [BarData.first_cons,BarData.first_cons,F.layers_box,F.ax]

@[simp] lemma layers_word {m a b} (s : BarWord D m a b) (x y) :
    F.layers L m ((R.barData L).word s x y) =
    (S.barData L).word s (F.f b x) y := by rw [BarData.word_pairLayer,BarData.word_pairLayer,F.layers_box]

lemma face (n x) :
    F.layers L n ((R.barData L).faceSum n x) = (S.barData L).faceSum n (F.layers L (n+1) x) := by
 induction x using (R.barData L).layer_induction with
 | _zero=> simp
 | _add=> simp [*]
 | _box=> rw [BarData.face_pairLayer,F.layers_box,BarData.face_pairLayer,map_sub,F.layers_first,F.layers_box]

end HomR
end FromRight
end UngradedMaps

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

noncomputable section
open OAI.Algebra.BigradedComplex

namespace DoubleComplex.EndAct
variable {E F G : DoubleComplex} {X Y Z : Cochain}

lemma compose {u : EndAct E F X} {v : EndAct F G Y} {w : EndAct E G Z} (p : Pairing X Y Z)
    (h : ∀ n x y z, (w.layer n).e x (p.e y z) = (v.layer n).e ((u.layer n).e x y) z) (x y z) :
    w.onTot.e x (p.e y z) = v.onTot.e (u.onTot.e x y) z := by
 induction x using DoubleComplex.induction with
 | _zero => simp
 | _add=> simp only [map_add,LinearMap.add_apply, *]
 | _inc=> simp only [onTot_inc,h]

end DoubleComplex.EndAct
namespace RightDistribution
open Distributivity Distributivity.Totalization.Fst

structure Grid (D : Semicategory) where
 R : ℕ → RightModule D
 bd : ∀ n, (R (n+1)).Morphism (R n)
 zero : ∀ n a x, (bd n).hom a ((bd (n+1)).hom a x) = 0

namespace Grid
variable {D : Semicategory} (S : Grid D) (L : LeftModule D)

abbrev atObject (a : D.Obj) : DoubleComplex where
 lv n := (S.R n).C a
 bd n := (S.bd n).hom a
 bd_bd n := S.zero n a

abbrev action (a b : D.Obj) :
    DoubleComplex.EndAct (S.atObject b) (S.atObject a) (D.homComplex a b) where
 layer m := (S.R m).act a b
 horiz m t x := ((S.bd m).naturality a b t x).symm

abbrev tot : RightModule D where
 C a := (S.atObject a).tot
 act a b := (S.action a b).onTot
 assoc' := @fun _a _b _c z y x => DoubleComplex.EndAct.compose _ (fun m z y x => (S.R m).assoc' z y x) z y x

abbrev boundaryMap n := (S.bd n).barMap L

lemma mapWord_eq (n : ℕ) {m a b} (s : BarWord D m a b) : s.map (S.boundaryMap L n) = s := by
 induction s with
 | nil => rfl
 | cons f s h => rw [BarWord.map]; exact congrArg _ h

abbrev layerBar (n : ℕ) := (S.R n).barData L

abbrev doubleBar : DoubleBar.Double where
 xy i j := (S.layerBar L j).layer i
 x i j := (S.layerBar L j).faceSum i
 y i j := (S.boundaryMap L j).layer i
 x_x i j := (S.layerBar L j).lengthComplex.bd_bd i
 y_y i j t := by
   induction t using (S.layerBar L _).word_induction with
   | _zero=> simp
   | _add=> simp [*]
   | _word a b s z k=>
      rw [(S.boundaryMap L (j+1)).onBar_word, (S.boundaryMap L j).onBar_word]
      erw [mapWord_eq S L (j+1) s, mapWord_eq S L j s]; change (S.layerBar L j).word s ((S.bd j).hom b ((S.bd (j+1)).hom b z)) k = 0
      rw [S.zero, map_zero]; rfl
 comm i j t := ((S.boundaryMap L j).layer_face i _).symm

lemma tail_fixed (n m a k) : (S.boundaryMap L n).T m a k = k := by
 induction k using L.tail_induction with
 | _zero=> simp; rfl
 | _add=> simp [*]; rfl
 | _word a s z=>
    erw [s.map_useT (S.boundaryMap L n), mapWord_eq]; rfl

abbrev row n := (S.doubleBar L).row n

abbrev tensorRow n := Totalization.Fst.levelwiseTensorSum S.atObject (L.T n)

def tensorRowIso (n) : DoubleComplex.Iso (S.tensorRow L n) (S.row L n) where
 f := {
   f j := (S.row L n).lv j |>.id
   down j t := by
     change ((S.doubleBar L).y n j t) = Totalization.Fst.next S.atObject (L.T n) j t
     induction t using (S.layerBar L _).layer_induction with
     | _zero=> exact ((S.row L n).bd j).map_zero.trans ((S.tensorRow L n).bd j).map_zero.symm
     | _add x y hx hy=> exact (((S.row L n).bd j).map_add x y).trans ((congrArg₂ HAdd.hAdd hx hy).trans (((S.tensorRow L n).bd j).map_add x y).symm)
     | _box b z t=>
       have e := (S.boundaryMap L j).layer_box n b z t
       rw [tail_fixed S L j n b t] at e
       exact e.trans (next_wrap (S.atObject) (L.T n) b j z t).symm }
 inv _ := LinearMap.id
 left _ _ := rfl
 right _ _ := rfl

abbrev layerIso n : Iso (S.tot.barData L |>.layer n).cx (S.row L n).tot.cx :=
 (iso S.atObject (L.T n)).trans (S.tensorRowIso L n).iso

abbrev includeLayer n m : (S.layerBar L m).layer n →ₗ[ℂ] (S.tot.barData L).layer n :=
 (S.layerIso L n).inv.map.comp ((S.row L n).inc m)

lemma includeLayer_box (m n a x y) : S.includeLayer L n m (((S.layerBar L m).pairLayer n a).e x y) =
    ((S.tot.barData L).pairLayer n a).e ((S.atObject a).inc m x) y := by
 change (iso _ _).inv ((S.tensorRowIso L n).iso.inv (((S.row L n).inc m)
       (((S.layerBar L m).pairLayer n a).e x y))) = _
 rw [(S.tensorRowIso L n).reverse]
 exact outL_inc ..

lemma includeLayer_first (m n a x y) : S.includeLayer L n m (((S.layerBar L m).first n a).e x y) =
    ((S.tot.barData L).first n a).e ((S.atObject a).inc m x) y := by
 induction y using L.cons_induction with
 | _zero=> simp
 | _add=> simp only [map_add, *]
 | _cons b z t=>
    rw [(S.layerBar L m).first_cons, (S.tot.barData L).first_cons, includeLayer_box]; exact congrArg (fun p => (S.tot.barData L |>.pairLayer _ _).e p _) ((S.action b a).onTot_inc m x z).symm

private lemma faceLayerIso_includeLayer (m n a x y) :
    (S.tot.barData L).faceSum n (S.includeLayer L (n+1) m
        (((S.layerBar L m).pairLayer (n+1) a).e x y)) =
    S.includeLayer L n m ((S.layerBar L m).faceSum n (((S.layerBar L m).pairLayer (n+1) a).e x
          y)) := by
 rw [S.includeLayer_box L m _ a, (S.tot.barData L).face_pairLayer, (S.layerBar L m).face_pairLayer,
     map_sub, S.includeLayer_box L, S.includeLayer_first L]

lemma boundary_inc (n m x) :
    (S.doubleBar L).totalRows.bd n ((S.row L (n+1)).inc m x) = (S.row L n).inc m
      ((S.layerBar L m).faceSum n x) :=
 ((S.doubleBar L).rowBoundary n).onTot_inc m x

lemma on_row (n m x) : S.includeLayer L n m x = (S.layerIso L n).inv ((S.row L n).inc m x) := rfl

lemma face_layerIso_pair (b : D.Obj) (m n) (y : (S.R m).C b) (z : L.T (n+1) b) :
    let k := ((S.layerBar L m).pairLayer (n+1) b).e y z
    (S.tot.barData L).faceSum n ((S.layerIso L (n+1)).inv ((S.row L (n+1)).inc m k)) =
    (S.layerIso L n).inv ((S.doubleBar L).totalRows.bd n ((S.row L (n+1)).inc m k)) := by
 dsimp only
 exact (S.faceLayerIso_includeLayer L m n b y z).trans ((S.on_row L n m _).trans
    (congrArg ((S.layerIso L n).inv) (S.boundary_inc L n m _).symm))

private lemma face_layerIso (n t) :
    (S.tot.barData L).faceSum n ((S.layerIso L (n+1)).inv t) = (S.layerIso L n).inv
      ((S.doubleBar L).totalRows.bd n t) := by
 induction t using DoubleComplex.induction with
 | _zero=> simp
 | _add=> simp [*]
 | _inc m y=>
    induction y using (S.layerBar L m).layer_induction with
    | _zero=> simp
    | _add => simp only [map_add, CochainMap.map_add, *]
    | _box a x y=> exact S.face_layerIso_pair L a m n x y

def lengthIso : DoubleComplex.Iso (S.doubleBar L).totalRows (S.tot.barData L).lengthComplex where
 f := {
   f n := (S.layerIso L n).inv
   down := S.face_layerIso L }
 inv n := (S.layerIso L n).hom.map
 left n t := (S.layerIso L n).hom_inv_apply t
 right n t := (S.layerIso L n).inv_hom_apply t

abbrev totalBar : BarData := S.tot.barData L

def totalIso : Iso (S.doubleBar L).total.cx (S.totalBar L).bar.cx := (S.lengthIso L).iso

@[simp] lemma iso_inc (n m x) :
    (S.totalIso L).hom ((S.doubleBar L).includeCell n m x) = (S.totalBar L).inc n
      (S.includeLayer L n m x) :=
 (S.lengthIso L).forward n ((S.row L n).inc m x)

end Grid
end RightDistribution

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section
namespace TensorReassociation

open Distributivity

variable {ι κ : Type} (X : ι → Cochain) (Y : ι→κ→ Cochain) (Z : κ→ Cochain)

abbrev left := tensorSum X (fun i => tensorSum (Y i) Z)

abbrev right := tensorSum (fun j => tensorSum X (fun i => Y i j)) Z

def into : Hom (left X Y Z) (right X Y Z) := TensorSum.cases fun i =>
  TensorSum.bind (fun j => TensorSum.wrap X (fun i => Y i j) i)
   (fun j => TensorSum.wrap (fun j => tensorSum X (fun i => Y i j)) Z j)

def outgo : Hom (right X Y Z) (left X Y Z) := TensorSum.cases fun j =>
  TensorSum.bindLast (fun i => TensorSum.wrap (Y i) Z j)
    (fun i => TensorSum.wrap X (fun i => tensorSum (Y i) Z) i)

@[simp] lemma into_on (i j x y z) :
    into X Y Z ((TensorSum.wrap X (fun i => tensorSum (Y i) Z) i).e x
        ((TensorSum.wrap (Y i) Z j).e y z)) =
    (TensorSum.wrap (fun j => tensorSum X (fun i => Y i j)) Z j).e
      ((TensorSum.wrap X (fun i => Y i j) i).e x y) z := by
 rw [into, TensorSum.cases_wrap, TensorSum.bind_wrap]

@[simp] lemma out_on (i j x y z) :
    outgo X Y Z ((TensorSum.wrap (fun j => tensorSum X (fun i => Y i j)) Z j).e
        ((TensorSum.wrap X (fun i => Y i j) i).e x y) z) =
    ((TensorSum.wrap X (fun i => tensorSum (Y i) Z) i).e x ((TensorSum.wrap (Y i) Z j).e y z)) := by
 rw [outgo, TensorSum.cases_wrap, TensorSum.bindLast_wrap]

def iso : Iso (left X Y Z).cx (right X Y Z).cx where
 hom := into X Y Z
 inv := outgo X Y Z
 inv_hom_apply t := by
   induction t using TensorSum.induction with
   | zero=> simp
   | add=> simp [*]
   | step i x u =>
      induction u using TensorSum.induction with
      | zero=> simp
      | add=> simp only [map_add,CochainMap.map_add, *]
      | step j y z=> rw [into_on,out_on]
 hom_inv_apply t := by
   induction t using TensorSum.induction with
   | zero=> simp
   | add=> simp [*]
   | step i u z =>
      induction u using TensorSum.induction with
      | zero=> simp
      | add=> simp only [map_add,LinearMap.add_apply,CochainMap.map_add, *]
      | step j x y=> rw [out_on,into_on]

end TensorReassociation

namespace BarInterchange
variable {A B : Semicategory} (P : Bimodule A B) (R : RightModule B) (L : LeftModule A)

abbrev inL a := (P.right a).barData L

abbrev inR a := R.barData (P.left a)

/-- Carrier ('unshifted') bimodule on each bar layer. -/
abbrev LeftLayer (m : ℕ) : LeftModule B where
 C b := (inL P L b).layer m
 act jj kk := (P.initialAct jj kk).carrier L m
 assoc' := @fun a b c x y z => by
   induction z using (inL P L a).word_induction with
   | _zero=> simp
   | _add=> simp only [map_add, *]
   | _word p q s z k=>
      rw [RightModule.InitialAction.carrier_word, RightModule.InitialAction.carrier_word,
          RightModule.InitialAction.carrier_word]
      rw [show ((P.initialAct b c).useA q).e x (((P.initialAct a b).useA q).e y z) =
          ((P.initialAct a c).useA q).e ((B.comp a b c).e x y) z from P.assocLeft q x y z]

abbrev RightLayer (n : ℕ) : RightModule A where
 C a := (inR P R a).layer n
 act i j := (P.terminalAct i j).carrier R n
 assoc' := @fun a b c x y z => by
   induction x using (inR P R c).word_induction with
   | _zero=> simp
   | _add=> simp only [map_add,LinearMap.add_apply, *]
   | _word p q s x k=>
      rw [LeftModule.TerminalAction.carrier_word, LeftModule.TerminalAction.carrier_word,
          LeftModule.TerminalAction.carrier_word]
      rw [show ((P.terminalAct a c).pairAt p).e k ((A.comp a b c).e y z) =
          ((P.terminalAct a b).pairAt p).e (((P.terminalAct b c).pairAt p).e k y)
          z from P.assocRight p k y z]

abbrev leftBar (m : ℕ) : BarData := R.barData (LeftLayer P L m)

abbrev rightBar (n : ℕ) : BarData := (RightLayer P R n).barData L

abbrev tails m := L.T m

private def reflex (C : Cochain) : Iso C.cx C.cx := ⟨C.id, C.id, fun _ => rfl, fun _ => rfl⟩

open Distributivity

def braidIso : (n : ℕ) → ∀ m a, Iso ((LeftLayer P L m).T n a).cx
    (tensorSum (fun i => (P.left i).T n a) (tails L m)).cx
 | 0,_m,_a => reflex _
 | n+1,m,b => (TensorSumMap.iso (fun a=> reflex (B.homComplex a b)) (fun a=> braidIso n m a)).trans
    (TensorReassociation.iso _ _ _)

abbrev regroupTails n m b : Hom ((LeftLayer P L m).T n b)
     (tensorSum (fun i => (P.left i).T n b) (tails L m)) := (braidIso P L n m b).hom

lemma braid_cons (n m a b f x i y k)
    (h : regroupTails P L n m a x = (TensorSum.wrap (fun i => (P.left i).T n a) (L.T m) i).e y k) :
    regroupTails P L (n+1) m b (((LeftLayer P L m).cons n a b).e f x) =
    (TensorSum.wrap (fun i => (P.left i).T (n+1) b) (L.T m) i).e (((P.left i).cons n a b).e f y)
      k := by
    let H := fun a => braidIso P L n m a
    let Bk := fun a => reflex (B.homComplex a b)
    have he : (Distributivity.TensorSumMap.map (fun i => (Bk i).hom) (fun i => (H i).hom)) _ = _ :=
      TensorSumMap.map_pair (fun i => (Bk i).hom) (fun i => (H i).hom) a f x

    refine (congrArg ((TensorReassociation.into (fun a => B.homComplex a b)
            (fun a i => (P.left i).T n a) (tails L m))) he).trans ?_
    change TensorReassociation.into (fun a => B.homComplex a b) (fun a i => (P.left i).T n a)
      (tails L m) ((TensorSum.wrap (fun a => B.homComplex a b) (fun a => tensorSum
            (fun i => (P.left i).T n a) (L.T m)) a).e f (regroupTails P L n m a x)) = _
    rw [h]; exact TensorReassociation.into_on ..

lemma regroupTails_word {n a b i} (m : ℕ) (s : BarWord B n a b) (y : P.C i a) (k) :
    regroupTails P L n m b (s.applyTo (LeftLayer P L m) (((inL P L a).pairLayer m i).e y k)) =
    (TensorSum.wrap (fun i => (P.left i).T n b) (L.T m) i).e (s.applyTo (P.left i) y) k := by
    induction s with
    | nil => rfl
    | cons f s h=> rw [BarWord.applyTo_cons,BarWord.applyTo_cons]; exact braid_cons _ _ _ _ _ _ _ _ _ _ _ (h _ _)

def layer (n m) : Iso ((leftBar P R L m).layer n).cx ((rightBar P R L n).layer m).cx :=
 (TensorSumMap.iso (fun b => reflex (R.C b)) (braidIso P L n m)).trans
   (TensorReassociation.iso _ _ _)

@[simp] lemma layer_exchange {n a b p i j} (s : BarWord B n a b) (t : BarWord A p i j) z y k :
    (layer P R L n p).hom ((leftBar P R L p).word s z ((inL P L a).word t y k)) =
      (rightBar P R L n).word t ((inR P R j).word s z y) k := by
    have v :=
      TensorSumMap.map_pair (fun b => (reflex (R.C b)).hom) (fun b => (braidIso P L n p b).hom) b z
        (s.applyTo (LeftLayer P L p) (((inL P L a).word t y) k))
    refine (congrArg (TensorReassociation.into R.C (fun b j => (P.left j).T n b) (tails L p))
        v).trans ?_
    change TensorReassociation.into R.C _ _
      ((TensorSum.wrap R.C (fun b => tensorSum (fun i => (P.left i).T n b) (L.T p)) b).e z
      (regroupTails P L n p b (s.applyTo (LeftLayer P L p) (((inL P L a).pairLayer p j).e y (t.applyTo L k))))) = _
    rw [regroupTails_word]; exact TensorReassociation.into_on ..

end BarInterchange

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

noncomputable section
open OAI.Algebra.BigradedComplex

namespace BarInterchange
variable {A B : Semicategory}
variable (P : Bimodule A B) (R : RightModule B) (L : LeftModule A)

abbrev leftGrid : LeftDistribution.Grid B where
 L := LeftLayer P L
 bd n := {
    hom i := (inL P L i).faceSum n
    naturality a b f z := ((P.initialAct a b).staged L).horz n f z }
 zero n i := (inL P L i).lengthComplex.bd_bd n

abbrev rightGrid : RightDistribution.Grid A where
 R := RightLayer P R
 bd m := {
    hom i := (inR P R i).faceSum m
    naturality i j z f := ((P.terminalAct i j).staged R).horiz m z f |>.symm }
 zero m i := (inR P R i).lengthComplex.bd_bd m

abbrev leftGridComplex := (leftGrid P L).doubleBar R

abbrev rightGridComplex := (rightGrid P R).doubleBar L

open UngradedMaps UngradedMaps.FromLeft UngradedMaps.FromRight
variable {n m : ℕ} {i j : A.Obj} {p q : B.Obj} (s : BarWord B n p q) (t : BarWord A m i j)

def insertLeft (k : L.C i) : HomL (P.left j) (LeftLayer P L m) where
 f a := (((inL P L a).word t).flip) k
 ax := @fun a b _x _y => (RightModule.InitialAction.carrier_word (P.initialAct a b) L t _ _ _).symm

@[simp] lemma insertLeft_apply (k) (a) (x : (P.left j).C a) :
    (insertLeft P L t k).f a x = (inL P L a).word t x k := rfl

def insertRight (z : R.C q) : HomR (P.right p) (RightLayer P R n) where
 f a := (inR P R a).word s z
 ax := @fun a b y x => (LeftModule.TerminalAction.carrier_word R (P.terminalAct a b) s z y x).symm

@[simp] lemma insertRight_apply (z) (a) (x : (P.right p).C a) :
    (insertRight P R s z).f a x = (inR P R a).word s z x := rfl

lemma leftBarLayer (k : L.C i) (f : (inR P R j).layer n) :
  (layer P R L n m).hom ((insertLeft P L t k).layers R n f) = (rightBar P R L n).word t f k := by
 induction f using (inR P R _).word_induction with
 | _zero=> simp
 | _add x y u v=> simp only [map_add,LinearMap.add_apply,CochainMap.map_add, *]
 | _word b a t' x y=> rw [FromLeft.HomL.layers_word, insertLeft_apply]; exact layer_exchange ..

/-- Inverse graft. -/
lemma rightBarLayer (z : R.C q) (f : (inL P L p).layer m) :
  (layer P R L n m).hom ((leftBar P R L m).word s z f) = (insertRight P R s z).layers L m f := by
 induction f using (inL P L _).word_induction with
 | _zero=> simp
 | _add => simp only [map_add,CochainMap.map_add, *]
 | _word=> rw [FromRight.HomR.layers_word, insertRight_apply]; exact layer_exchange ..

-- At x-axis lowers n.
lemma interchange_y (k : L.C i) (x : (inR P R j).layer (n+1)) :
    (rightGridComplex P R L).y m n ((layer P R L (n+1) m).hom ((insertLeft P L t k).layers R
          (n+1) x)) =
    (layer P R L n m).hom ((leftGridComplex P R L).x n m ((insertLeft P L t k).layers R
          (n+1) x)) := by
  have w (z : (inR P R j).layer (n+1)) :
      (rightGridComplex P R L).y m n ((rightBar P R L (n+1)).word t z k) =
      (rightBar P R L n).word t ((inR P R j).faceSum n z) k := by
    have v := ((rightGrid P R).boundaryMap L n).onBar_word t z k
    rw [RightDistribution.Grid.mapWord_eq] at v; exact v
  rw [leftBarLayer]
  change _ = (layer P R L n m).hom ((R.barData (LeftLayer P L m)).faceSum n _)
  rw [← FromLeft.HomL.face, leftBarLayer, w]

lemma interchange_x (z : R.C q) (x : (inL P L p).layer (m+1)) :
   (rightGridComplex P R L).x m n ((layer P R L n (m+1)).hom ((leftBar P R L (m+1)).word s z x)) =
   (layer P R L n m).hom ((leftGridComplex P R L).y n m ((leftBar P R L (m+1)).word s z x)) := by
  have w : (leftGridComplex P R L).y n m ((leftBar P R L (m+1)).word s z x) =
      (leftBar P R L m).word s z ((inL P L p).faceSum m x) := by
    have v := ((leftGrid P L).boundaryMap R m).onBar_word s z x
    rw [LeftDistribution.Grid.mapWord_eq] at v; exact v
  rw [w, rightBarLayer, rightBarLayer]
  exact ((insertRight P R s z).face L m x).symm

def swapMap : DoubleBar.Double.Map (leftGridComplex P R L) (rightGridComplex P R L).op where
 f i j := (layer P R L i j).hom
 comm_x n m x := by
   induction x using (leftBar P R L m).word_induction with
   | _zero=> simp
   | _add=> simp only [CochainMap.map_add, *]
   | _word p q s z y=>
      induction y using (inL P L p).word_induction with
      | _zero=> simp
      | _add=> simp only [map_add,CochainMap.map_add, *]
      | _word a b t y k=>
         have h : (insertLeft P L t k).layers R (n+1) ((inR P R b).word s z y) =
            (leftBar P R L m).word s z ((inL P L p).word t y k) := FromLeft.HomL.layers_word ..
         exact h ▸ (interchange_y P R L t k ((inR P R b).word s z y)).symm
 comm_y n m x := by
   induction x using (leftBar P R L (m+1)).word_induction with
   | _zero=> simp
   | _add=> simp only [CochainMap.map_add, *]
   | _word=> exact (interchange_x ..).symm

open DoubleBar

namespace Inverse
variable {X Y : Double} (k : Double.Map X Y)
 (h : ∀ i j, Hom (Y.xy i j) (X.xy i j))
 (u : ∀ i j x, h i j (k.f i j x) = x)
 (v : ∀ i j x, k.f i j (h i j x) = x)
include k h u v
def returnMap : Double.Map Y X where
 f := h
 comm_x i j x := by
    refine (Function.LeftInverse.injective (u i j)) ?_
    rw [v, k.comm_x, v]
 comm_y i j x := by
    refine (Function.LeftInverse.injective (u i j)) ?_
    rw [v, k.comm_y, v]

def iso : Iso X.total.cx Y.total.cx where
 hom := k.onTot
 inv := (returnMap k h u v).onTot
 inv_hom_apply x := by
   induction x using Double.induction X with
   | zero=> simp
   | add=> simp [*]
   | atom i j x=> simp only [Double.Map.onTot_includeCell]; exact congrArg ((X.includeCell i j) ·) (u i j x)
 hom_inv_apply x := by
   induction x using Double.induction Y with
   | zero=> simp
   | add=> simp [*]
   | atom i j x=> simp only [Double.Map.onTot_includeCell]; exact congrArg ((Y.includeCell i j) ·) (v i j x)

end Inverse

abbrev outerL : BarData := (leftGrid P L).totalBar R

abbrev outerR : BarData := (rightGrid P R).totalBar L

def isoMap :
    Iso (leftGridComplex P R L).total.cx (rightGridComplex P R L).op.total.cx := Inverse.iso
 (swapMap P R L) (fun i j => (layer P R L i j).inv) (fun i j => (layer P R L i j).inv_hom_apply)
   (fun i j => (layer P R L i j).hom_inv_apply)

def interchange : Iso (leftGridComplex P R L).total.cx (rightGridComplex P R L).total.cx :=
  (isoMap P R L).trans (rightGridComplex P R L |>.swapTot).symm

lemma interchange_entire (x) :
    (interchange P R L).hom ((leftGridComplex P R L).includeCell n m x) =
      Double.twist m n • (rightGridComplex P R L).includeCell m n ((layer P R L n m).hom x) := by
  rw [Double.twist_comm]
  have h :
      (isoMap P R L).hom ((leftGridComplex P R L).includeCell n m x) =
        (rightGridComplex P R L).op.includeCell n m ((layer P R L n m).hom x) :=
    (swapMap P R L).onTot_includeCell ..
  exact (congrArg (rightGridComplex P R L |>.op.swapMap) h).trans
    ((rightGridComplex P R L |>.op.swapMap_includeCell _ _ _))

def barIso : Iso (outerL P R L).bar.cx (outerR P R L).bar.cx :=
 (((leftGrid P L).totalIso R).symm.trans (interchange P R L)).trans ((rightGrid P R).totalIso L)

/-- β chain comparison in actual pure `BarData` generators. -/
lemma barIso_inc (x : (leftBar P R L m).layer n) :
    (barIso P R L).hom
      ((outerL P R L).inc n ((leftGrid P L).includeLayer R n m x)) =
    Double.twist m n • (outerR P R L).inc m
     ((rightGrid P R).includeLayer L m n ((layer P R L n m).hom x)) := by
  let H := (leftGrid P L).totalIso R; let Q := (rightGrid P R).totalIso L
  let y := (leftGridComplex P R L).includeCell n m x
  have p : H.inv ((outerL P R L).inc n ((leftGrid P L).includeLayer R n m x)) = y := by
    rw [← (leftGrid P L).iso_inc R]; exact H.inv_hom_apply y
  refine (congrArg Q.hom (congrArg (interchange P R L).hom p)).trans ?_
  rw [show y = _ from rfl, interchange_entire P R L, CochainMap.map_smul]; exact congrArg (Double.twist m n • ·) ((rightGrid P R).iso_inc ..)

end BarInterchange

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

noncomputable section
open OAI.Algebra.BigradedComplex

namespace BarWord

inductive Homogeneous {A : Semicategory} : ∀ {n a b}, BarWord A n a b → Degree → Prop
  | nil a : Homogeneous (.nil a) 0
  | cons {a b c n} {s : BarWord A n a b} {x : A.homComplex b c} {i j} (h : x ∈ (A.homComplex b c).G i) (l : Homogeneous s j) : Homogeneous (.cons x s) (i+j)

variable {D : Semicategory}

theorem Homogeneous.applyTo_mem {n a b} {s : BarWord D n a b} {i} (p : Homogeneous s i)
    (L : LeftModule D) {j x}
    (u : x ∈ (L.C a).G j) : s.applyTo L x ∈ (L.T n b).G (i+j) := by
 induction p with
 | nil => rw [zero_add]; exact u
 | cons h l g => rw [add_assoc,BarWord.applyTo_cons]; exact (L.cons ..).deg h (g u)

variable {n a b} {s : BarWord D n a b} {i} (p : Homogeneous s i)

theorem Homogeneous.tail_induction (L : LeftModule D) {n b} {q : L.T n b → Prop} (z : q 0)
    (c : ∀ x y, q x → q y → q (x+y)) (e : ∀ {a i} (t : BarWord D n a b), t.Homogeneous i →
       ∀ {x} {j}, x∈ (L.C a).G j → q (t.applyTo L x)) (x) : q x := by
  induction n generalizing b with
  | zero =>
    induction x using (L.C b).cx.toGrading.induction with
    | A => apply c <;> assumption
    | H i x h => exact e (.nil b) (.nil b) h
  | succ n h=>
    refine L.cons_induction q z (fun a f t => ?_) c x
    induction f using (D.homComplex a b).cx.toGrading.induction with
    | A x y i k=> rw [map_add,LinearMap.add_apply]; exact c _ _ i k
    | H j x l=>
      refine h (b := a) (q := fun u => q ((L.cons _ a b).e x u)) (by rw [map_zero]; exact z)
        (fun u v i j => by rw [map_add]; exact c _ _ i j) (@fun d i t y w m d' => ?_) t
      rw [←BarWord.applyTo_cons]; exact e _ (.cons l y) d'

end BarWord
namespace BarData
variable (M : BarData) {n a b} (s : BarWord M.D n a b)

lemma word_G {i j q z t} (p : s.Homogeneous i) (x : z ∈ (M.R.C b).G j) (y : t ∈ (M.L.C a).G q) :
    M.word s z t ∈ (M.layer n).G (j + (i+q)) :=
 (M.pairLayer n b).deg x (p.applyTo_mem _ y)

lemma inc_G {n} {k : Degree} {x} (h : x ∈ (M.layer n).G k) :
    M.inc n x ∈ M.bar.G (k+DoubleComplex.degreeShift n) :=
  M.lengthComplex.inc_G h

theorem homogeneous_layer_induction {n} (q : M.layer n→Prop) (_zero : q 0)
    (_add : ∀ x y, q x → q y → q (x+y)) (_strip : ∀ {a b} (s : BarWord M.D n a b) {i},
        s.Homogeneous i →
      ∀ {x} {j}, x∈ (M.R.C b).G j → ∀ {y} {k}, y∈(M.L.C a).G k → q (M.word s x y)) (t) : q t := by
  induction t using BarData.layer_induction with
  | _zero=> exact _zero
  | _add=> apply _add <;> assumption
  | _box b x y=>
    induction x using (M.R.C b).cx.toGrading.induction with
    | A _ _ v j=> rw [map_add,LinearMap.add_apply]; exact _add _ _ v j
    | H i t h=>
      exact BarWord.Homogeneous.tail_induction M.L (q := fun y => q ((M.pairLayer _ b).e t y))
         (by rw [map_zero]; exact _zero) (fun _ _ u v => by rw [map_add]; exact _add _ _ u v)
         (@fun _ _ s g _ _ i => _strip s g h i) y

theorem homogeneous_bar_induction {p : M.bar → Prop} (_zero : p 0)
    (_add : ∀ x y, p x → p y → p (x+y))
    (_strip : ∀ n {a b} (s : BarWord M.D n a b) {i}, s.Homogeneous i →
      ∀ {x} {j}, x∈ (M.R.C b).G j → ∀ {y} {k}, y∈(M.L.C a).G k → p (M.inc n (M.word s x y))) (t) : p t := by
 refine M.lengthComplex.induction p _zero (fun n t => M.homogeneous_layer_induction
     (fun x => p (M.inc n x)) ?_
      (fun _ _ u v=> by rw [map_add]; exact _add _ _ u v) (@_strip n) t) _add t
 rw [map_zero]; exact _zero

end BarData

open LeftDistribution
namespace BarWord
variable {D : Semicategory} {n m : ℕ} {a b : D.Obj} {s : BarWord D n a b}
namespace Homogeneous
variable (P : Grid D) (R : RightModule D) {i} (p : s.Homogeneous i)
include p
lemma distribute_tail (y) :
   P.includeTail R n b m (s.applyTo (P.L m) y) = DoubleComplex.braid i m • s.applyTo P.tot
     ((P.atObject a).inc m y) := by
 induction p with
 | nil=> rw [DoubleComplex.zero_braid,one_smul]; exact Grid.includeTail_zero P R _ m y
 | cons i _ h=> rw [BarWord.applyTo_cons,BarWord.applyTo_cons,Grid.includeTail_cons P R _ _ _ _ i,h,map_smul,smul_smul,DoubleComplex.braid_add]

lemma distribute_word {z j} (x : z ∈ (R.C b).G j) (y) :
   P.includeLayer R n m ((P.layerBar R m).word s z y) = DoubleComplex.braid (j+i) m •
     (P.totalBar R).word s z ((P.atObject a).inc m y) := by
 rw [BarData.word_pairLayer, Grid.includeLayer_box P R _ _ _ x, distribute_tail P R p, map_smul,
     smul_smul, DoubleComplex.braid_add]
 rfl

end Homogeneous
end BarWord

namespace BarInterchange
open DoubleBar
variable {A B : Semicategory} (P : Bimodule A B) (R : RightModule B) (L : LeftModule A)
variable {n m} {a b : B.Obj} {c d : A.Obj} {s : BarWord B n a b}

lemma include_right_word (t : BarWord A m c d) (x k) :
    (rightGrid P R).includeLayer L m n ((rightBar P R L n).word t x k) =
    (outerR P R L).word t ((inR P R d).inc n x) k := by
 exact RightDistribution.Grid.includeLayer_box ..

lemma include_left_word {i j} (p : s.Homogeneous i) {z m} (w : z ∈ (R.C b).G j) (t) :
    (leftGrid P L).includeLayer R n m ((leftBar P R L m).word s z t) =
      DoubleComplex.braid (j+i) m • (outerL P R L).word s z ((inL P L a).inc m t) :=
 BarWord.Homogeneous.distribute_word _ _ p w _

private lemma cancel_sign {M : Cochain} (r d : ℂ) (x y : M) (k : r*r = 1) (v : r • x = d • y) :
    x = (r*d) • y := by
 rw [mul_smul, ←v, smul_smul, k, one_smul]

lemma barIso_word {i j} (p : s.Homogeneous i) (t : BarWord A m c d) {z} (w : z ∈ (R.C b).G j)
    (y k) :
    (barIso P R L).hom ((outerL P R L).inc n ((outerL P R L).word s z
          ((inL P L a).inc m ((inL P L a).word t y k)))) =
    (DoubleComplex.braid (j+i) m * Double.twist m n) • (outerR P R L).inc m
        ((outerR P R L).word t ((inR P R d).inc n ((inR P R d).word s z y)) k) := by
    apply cancel_sign (DoubleComplex.braid (j+i) m) (Double.twist m n) _ _
      (DoubleComplex.braid_sq ..)
    have v := barIso_inc P R L ((leftBar P R L m).word s z ((inL P L a).word t y k))
    rw [include_left_word P R L p w, map_smul, CochainMap.map_smul, layer_exchange,
        include_right_word] at v
    exact v

end BarInterchange

end

end OAI.CategoryTheory.BigradedDG
