import OAI.CategoryTheory.BigradedDG.Bimodule
import OAI.CategoryTheory.BigradedDG.TensorTotalization

/-!
Distribute the bar over a totalized left coefficient module, including the Koszul sign from moving
the length shift through the bar word.
-/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

namespace LeftDistribution
open Distributivity

structure Grid (D : Semicategory) where
 L : ℕ → LeftModule D
 bd : ∀ n, (L (n+1)).Morphism (L n)
 zero : ∀ n a x, (bd n).hom a ((bd (n+1)).hom a x) = 0

namespace Grid

open Distributivity.Totalization.Snd
variable {D : Semicategory} (S : Grid D)
variable (R : RightModule D)

abbrev atObject (a : D.Obj) : DoubleComplex where
 lv n := (S.L n).C a
 bd n := (S.bd n).hom a
 bd_bd n := S.zero n a

abbrev action (a b : D.Obj) :
    DoubleComplex.Act (D.homComplex a b) (S.atObject a) (S.atObject b) where
 p n := (S.L n).act a b
 horz m x y := (S.bd m).naturality a b x y

abbrev tot : LeftModule D where
 C a := (S.atObject a).tot
 act a b := (S.action a b).total
 assoc' := @fun a b c x y z => DoubleComplex.Act.compose (S.action a b) (S.action b c) (S.action a c) (D.comp a b c) (fun n x y z => (S.L n).assoc' x y z) x y z

abbrev boundaryMap n := (S.bd n).barMap R

lemma mapWord_eq (n : ℕ) {m a b} (s : BarWord D m a b) : s.map (S.boundaryMap R n) = s := by
 induction s with
 | nil => rfl
 | cons f s h =>
   rw [BarWord.map]; exact congrArg _ h

abbrev doubleBar : DoubleBar.Double where
 xy i j := (R.barData (S.L j)).layer i
 x i j := (R.barData (S.L j)).faceSum i
 y i j := (S.boundaryMap R j).layer i
 x_x i j := (R.barData (S.L j)).lengthComplex.bd_bd i
 y_y i j t := by
   induction t using (R.barData (S.L (j+2))).word_induction with
   | _zero=> simp
   | _add=> simp [*]
   | _word a b s z k=>
      rw [(S.boundaryMap R (j+1)).onBar_word, (S.boundaryMap R j).onBar_word]
      erw [mapWord_eq S R (j+1), mapWord_eq S R j]
      change (R.barData (S.L j)).word s z ((S.bd j).hom a ((S.bd (j+1)).hom a k)) = 0
      rw [S.zero, map_zero]
 comm i j t := ((S.boundaryMap R j).layer_face i _).symm

abbrev layerBar (n : ℕ) := (R.barData (S.L n))

def tailBoundary (m n b) : Hom ((S.L (m+1)).T n b) ((S.L m).T n b) :=
 (S.boundaryMap R m).T n b

lemma tailBoundary_barWord {a b m n} (s : BarWord D m a b) (y) :
    S.tailBoundary R n m b (s.applyTo (S.L (n+1)) y) = s.applyTo (S.L n) ((S.bd n).hom a y) := by
 have h := s.map_useT (S.boundaryMap R n) y
 rw [S.mapWord_eq R n s] at h
 exact h

abbrev tailComplex (n : ℕ) (b : D.Obj) : DoubleComplex where
 lv m := (S.L m).T n b
 bd m := S.tailBoundary R m n b
 bd_bd j t := by
   induction t using (S.L (j+2)).tail_induction with
   | _zero=> simp
   | _add=> simp [*]
   | _word a s x=> rw [tailBoundary_barWord,tailBoundary_barWord,S.zero,map_zero]

private def reflex (X : Cochain) : Iso X.cx X.cx := ⟨X.id, X.id, fun _ => rfl, fun _ => rfl⟩

abbrev representable (b : D.Obj) : D.Obj → Cochain := fun a => D.homComplex a b

abbrev products n b := levelwiseTensorSum (S.tailComplex R n) (representable (D := D) b)

def succTailIso (n b) : DoubleComplex.Iso (S.products R n b) (S.tailComplex R (n+1) b) where
 f := {
   f := fun j => ((S.tailComplex R (n+1) b).lv j).id
   down j t := by
     change ((S.tailComplex R (n+1) b).bd j) t = (S.products R n b).bd j t
     induction t using (S.L (j+1)).cons_induction with
     | _zero=> exact ((S.tailComplex R _ _).bd j).map_zero.trans ((S.products R n b).bd j).map_zero.symm
     | _add x y hx hy=> exact (((S.tailComplex R (n+1) b).bd j).map_add x y).trans ((congrArg₂ HAdd.hAdd hx hy).trans (((S.products R n b).bd j).map_add x y).symm)
     | _cons a x t=>
       change (S.boundaryMap R j).T _ b (((S.L _).cons _ a b).e x t) = next (S.tailComplex R n)
         (representable b) j _
       exact ((S.boundaryMap R j).T_cons n a b x t).trans (next_wrap (S.tailComplex R n) (representable b) a j x t).symm }
 inv _ := LinearMap.id
 right _ _ := rfl
 left _ _ := rfl

private def startArrow (b) : DoubleComplex.Iso (S.atObject b) (S.tailComplex R 0 b) where
 f := {
   f j := ((S.L j).C b).id
   down _j _x := rfl }
 inv _ := LinearMap.id
 left _ _ := rfl
 right _ _ := rfl

def tailIso : ∀ n b, Iso (S.tot.T n b).cx (S.tailComplex R n b).tot.cx
 | 0,b => (S.startArrow R b).iso
 | n+1,b => ((TensorSumMap.iso (fun a=> reflex (D.homComplex a b)) (fun a => tailIso n a)).trans (iso (S.tailComplex R n) (representable b))).trans (S.succTailIso R n b).iso

abbrev includeTail n b m : (S.L m).T n b →ₗ[ℂ] S.tot.T n b :=
 (S.tailIso R n b).inv.map.comp ((S.tailComplex R n b).inc m)

lemma includeTail_zero (a m x) : S.includeTail R 0 a m x = (S.atObject a).inc m x := by
 exact (S.startArrow R a).reverse m x

lemma includeTail_cons (n a b m) {q f} (h : f ∈ (D.homComplex a b).G q) t :
    S.includeTail R (n+1) b m (((S.L m).cons n a b).e f t) =
    DoubleComplex.braid q m • (S.tot.cons n a b).e f (S.includeTail R n a m t) := by
  change (TensorSumMap.iso (fun a => reflex (D.homComplex a b)) (fun a => tailIso S R n a)).inv
      ((iso (S.tailComplex R n) (representable b)).inv ((S.succTailIso R n b).iso.inv (((S.tailComplex R (n+1) b).inc m) (((S.L m).cons n a b).e f t)))) = _
  rw [(S.succTailIso R n b).reverse]
  have k := outL_inc (S.tailComplex R n) (representable b) h m t
  refine (congrArg ((TensorSumMap.iso (fun a => reflex (D.homComplex a b))
          (fun a => tailIso S R n a)).inv) k).trans ?_
  exact ((TensorSumMap.iso (fun a => reflex (D.homComplex a b))
        (fun a => tailIso S R n a)).inv.map_smul ..).trans
    (congrArg (DoubleComplex.braid q m • ·) (TensorSumMap.map_pair (fun a => (reflex (D.homComplex a b)).inv) (fun a => (tailIso S R n a).inv) ..))

lemma includeTail_act (n a b m) {q f} (h : f ∈ (D.homComplex a b).G q) x :
    S.includeTail R n b m (((S.L m).TailAction n a b).e f x) =
      DoubleComplex.braid q m • (S.tot.TailAction n a b).e f (S.includeTail R n a m x) := by
 cases n with
 | zero =>
    rw [includeTail_zero, includeTail_zero]
    change _ = DoubleComplex.braid q m • (S.action a b).total.e f _
    rw (transparency := .default) [(S.action a b).use_total h, smul_smul, DoubleComplex.braid_sq, one_smul]; rfl
 | succ n=>
    induction x using (S.L m).cons_induction with
    | _zero=> simp
    | _add=> simp only [map_add, smul_add, *]
    | _cons c t x=>
       rw [LeftModule.act_cons]
       induction t using (D.homComplex c a).cx.toGrading.induction with
       | A t z a b=> simp only [map_add,LinearMap.add_apply,smul_add, *]
       | H k t hk=>
          rw [S.includeTail_cons R _ _ _ _ ((D.comp c a b).deg h hk),
              S.includeTail_cons R _ _ _ _ hk, map_smul, LeftModule.act_cons, smul_smul,
              DoubleComplex.braid_add]

lemma includeTail_τ (n b m) (x) :
    S.includeTail R n b m ((S.L m).τ n b x) = S.tot.τ n b (S.includeTail R (n+1) b m x) := by
 induction n generalizing b with
 | zero=>
    induction x using (S.L m).cons_induction with
    | _zero=> simp
    | _add=> simp only [map_add, CochainMap.map_add, *]
    | _cons a f x=>
       induction f using (D.homComplex a b).cx.toGrading.induction with
       | A=> simp only [map_add,LinearMap.add_apply,CochainMap.map_add, *]
       | H q f h=> rw [LeftModule.τ_zero,S.includeTail_act R 0 _ _ _ h,S.includeTail_cons R 0 _ _ _ h,CochainMap.map_smul, LeftModule.τ_zero]
 | succ n i=>
    induction x using (S.L m).cons_induction with
    | _zero=> simp
    | _add=> simp only [map_add, CochainMap.map_add, *]
    | _cons a f x=>
       induction f using (D.homComplex a b).cx.toGrading.induction with
       | A=> simp only [map_add,LinearMap.add_apply,CochainMap.map_add, *]
       | H q f h=>
         rw [LeftModule.τ_cons, map_sub, S.includeTail_act R _ _ _ _ h,
             S.includeTail_cons R _ _ _ _ h, S.includeTail_cons R _ _ _ _ h, i, CochainMap.map_smul,
             LeftModule.τ_cons, smul_sub]

abbrev row n := (S.doubleBar R).row n

abbrev tensorRow n := levelwiseTensorSum (S.tailComplex R n) R.C

def tensorRowIso (n) : DoubleComplex.Iso (S.tensorRow R n) (S.row R n) where
 f := {
  f := fun j => ((S.row R n).lv j).id
  down j t := by
    change (S.row R n).bd j t = (S.tensorRow R n).bd j t
    induction t using (S.layerBar R _).layer_induction with
    | _zero=> exact ((S.row R n).bd j).map_zero.trans ((S.tensorRow R n).bd j).map_zero.symm
    | _add x y hx hy=> exact (((S.row R n).bd j).map_add x y).trans ((congrArg₂ HAdd.hAdd hx hy).trans (((S.tensorRow R n).bd j).map_add x y).symm)
    | _box b z t=> exact ((S.boundaryMap R j).layer_box n b z t).trans (next_wrap (S.tailComplex R n) R.C b j z t).symm }
 inv _ := LinearMap.id
 left _ _ := rfl
 right _ _ := rfl

abbrev rawLayerIso (n) :=
  ((TensorSumMap.iso (fun i => reflex (R.C i)) (S.tailIso R n)).trans
      (iso (S.tailComplex R n) R.C)).trans (S.tensorRowIso R n).iso

abbrev layerIso n : Iso (R.barData S.tot |>.layer n).cx (S.row R n).tot.cx := S.rawLayerIso R n

abbrev includeLayer n m : (S.layerBar R m).layer n→ₗ[ℂ] (R.barData S.tot).layer n :=
   (S.layerIso R n).inv.map.comp ((S.row R n).inc m)

lemma includeLayer_box (m n a) {q x} (h : x ∈ (R.C a).G q) y :
    S.includeLayer R n m (((S.layerBar R m).pairLayer n a).e x y) = DoubleComplex.braid q m •
      ((R.barData S.tot).pairLayer n a).e x (S.includeTail R n a m y) := by
  change (TensorSumMap.iso (fun i => reflex (R.C i)) (S.tailIso R n)).inv
      ((iso (S.tailComplex R n) R.C).inv ((S.tensorRowIso R n).iso.inv (((S.row R n).inc m) (((S.layerBar R m).pairLayer n a).e x y)))) = _
  rw [(S.tensorRowIso R n).reverse]
  refine (congrArg ((TensorSumMap.iso (fun i => reflex (R.C i)) (S.tailIso R n)).inv)
      (outL_inc (S.tailComplex R n) R.C h m y)).trans ?_
  exact ((TensorSumMap.iso (fun i => reflex (R.C i)) (S.tailIso R n)).inv.map_smul ..).trans
    (congrArg (DoubleComplex.braid q m • ·) (TensorSumMap.map_pair (fun a => (reflex (R.C a)).inv) (fun a => (S.tailIso R n a).inv) ..))

lemma includeLayer_first (m n a) {q x} (h : x ∈ (R.C a).G q) y :
    S.includeLayer R n m (((S.layerBar R m).first n a).e x y) = DoubleComplex.braid q m •
      ((R.barData S.tot).first n a).e x (S.includeTail R (n+1) a m y) := by
 induction y using (S.L m).cons_induction with
 | _zero=> simp
 | _add=> simp only [map_add, smul_add, *]
 | _cons b f w=>
    induction f using (D.homComplex b a).cx.toGrading.induction with
    | A=>simp only [map_add,LinearMap.add_apply,smul_add, *]
    | H j f l=>
      rw [BarData.first_cons]
      have v : _ := (R.act b a).deg h l
      rw [S.includeLayer_box R m n b v, S.includeTail_cons R n b a m l, map_smul,
          BarData.first_cons, smul_smul, DoubleComplex.braid_add]

private lemma faceLayerIso_includeLayer (m n a) {q x} (h : x ∈ (R.C a).G q) y :
    (R.barData S.tot).faceSum n (S.includeLayer R (n+1) m
        (((S.layerBar R m).pairLayer (n+1) a).e x y)) =
    S.includeLayer R n m ((S.layerBar R m).faceSum n (((S.layerBar R m).pairLayer (n+1) a).e x
          y)) := by
 rw [S.includeLayer_box R m _ a h, CochainMap.map_smul, BarData.face_pairLayer,
     BarData.face_pairLayer, map_sub, S.includeLayer_box R _ _ _ h, S.includeLayer_first R _ _ _ h,
     smul_sub, S.includeTail_τ]

lemma boundary_inc (n m x) :
    (S.doubleBar R).totalRows.bd n ((S.row R (n+1)).inc m x) = (S.row R n).inc m
      ((S.layerBar R m).faceSum n x) :=
 ((S.doubleBar R).rowBoundary n).onTot_inc m x

lemma on_row (n m x) : S.includeLayer R n m x = (S.layerIso R n).inv ((S.row R n).inc m x) := rfl

lemma face_layerIso_pair (b m n) {i y} (h : y ∈ (R.C b).G i) (z) :
    let k := ((S.layerBar R m).pairLayer (n+1) b).e y z
    (R.barData S.tot).faceSum n ((S.layerIso R (n+1)).inv ((S.row R (n+1)).inc m k)) =
    (S.layerIso R n).inv ((S.doubleBar R).totalRows.bd n ((S.row R (n+1)).inc m k)) := by
 dsimp only
 exact (S.faceLayerIso_includeLayer R m n b h z).trans ((S.on_row R n m _).trans
    (congrArg ((S.layerIso R n).inv) (S.boundary_inc R n m _).symm))

private lemma face_layerIso (n t) :
    (R.barData S.tot).faceSum n ((S.layerIso R (n+1)).inv t) = (S.layerIso R n).inv
      ((S.doubleBar R).totalRows.bd n t) := by
 induction t using DoubleComplex.induction with
 | _zero=> simp
 | _add=> simp [*]
 | _inc m y=>
    induction y using (S.layerBar R m).layer_induction with
    | _zero=> simp
    | _add => simp only [map_add, CochainMap.map_add, *]
    | _box a x y=>
       induction x using (R.C a).cx.toGrading.induction with
       | A=> simp only [map_add,LinearMap.add_apply,CochainMap.map_add, *]
       | H q x h=> exact S.face_layerIso_pair R a m n h y

def lengthIso : DoubleComplex.Iso (S.doubleBar R).totalRows (R.barData S.tot).lengthComplex where
 f := {
   f n := (S.layerIso R n).inv
   down := S.face_layerIso R }
 inv n := (S.layerIso R n).hom.map
 left n t := (S.layerIso R n).hom_inv_apply t
 right n t := (S.layerIso R n).inv_hom_apply t

abbrev totalBar : BarData := R.barData S.tot
/-- Totalization interchange (varying left), no truncation. -/
def totalIso : Iso (S.doubleBar R).total.cx (S.totalBar R).bar.cx :=
 (S.lengthIso R).iso

@[simp] lemma iso_inc (n m x) :
    (S.totalIso R).hom ((S.doubleBar R).includeCell n m x) = (S.totalBar R).inc n
      (S.includeLayer R n m x) :=
 (S.lengthIso R).forward n ((S.row R n).inc m x)

end Grid
end LeftDistribution

end

end OAI.CategoryTheory.BigradedDG
