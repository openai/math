import OAI.CategoryTheory.BigradedDG.FlatResolution
import OAI.CategoryTheory.DGCat.CoendFubini

/-!
External tensor products commute with composition of bimodules by coends.
-/

namespace OAI.CategoryTheory.DGCat.ExternalTensor

open scoped Classical BigOperators DirectSum TensorProduct
noncomputable section

open Function Set Finset OAI.Algebra.BigradedComplex LinearMap BigradedDG BigradedDG.StrictCoend
  BigradedDG.StrictCoend.Construction BigradedDG.StrictCoend.BimoduleComposition
variable {A A' B B' C C' D D' : DGCategory} (P : Bimodule A.toSemicategory B.toSemicategory)
  (P' : Bimodule A'.toSemicategory B'.toSemicategory)
  (Q : Bimodule B.toSemicategory C.toSemicategory)
  (Q' : Bimodule B'.toSemicategory C'.toSemicategory)

namespace Interchange

abbrev bimodule : Bimodule (A.tensor A').toSemicategory (B.tensor B').toSemicategory where
 C a b := tensor (P.C a.1 b.1) (P'.C a.2 b.2)
 rightAct x y z := Tensor.pair (P.rightAct x.1 y.1 z.1) (P'.rightAct x.2 y.2 z.2)
 leftAct x y z := Tensor.pair (P.leftAct x.1 y.1 z.1) (P'.leftAct x.2 y.2 z.2)
 assocLeft := fun _a => @fun _i _j _k x y z => (Tensor.pair_square (fun x y z => (Bimodule.assocLeft _ _ x y z).symm) (fun x y z => (Bimodule.assocLeft _ _ x y z).symm) x y z).symm
 assocRight := @fun _i _j _k _b x y z => (Tensor.pair_square (fun x y z => (Bimodule.assocRight _ _ x y z).symm) (fun x y z => (Bimodule.assocRight _ _ x y z).symm) x y z).symm
 assoc' := @fun _a _b _i _j q x p => Tensor.pair_square (Bimodule.assoc' _) (Bimodule.assoc' _) q x p

lemma unital_left (a : ∀x, (P.left x).Unital B.units) (b : ∀x, (P'.left x).Unital B'.units) :
    ∀x, ((bimodule P P').left x).Unital (B.tensor B').units := by
 intro c d y
 induction y using Tensor.ind with
 | hp y x i j h e =>
    erw [Tensor.pair_eq (P.leftAct ..) (P'.leftAct ..) B'.unit_deg h, zero_koszulSign, one_smul]
    erw [a c.1 d.1 y, b c.2 d.2 x]

 | ha x y h e => simp only [map_add,h,e]

lemma unital_right (a : ∀x, (P.right x).Unital A.units) (b : ∀x, (P'.right x).Unital A'.units) :
    ∀x, ((bimodule P P').right x).Unital (A.tensor A').units := by
 intro x
 rw [show ((bimodule P P').right x) = Fubini.rightTensor (P.right x.1) (P'.right x.2) from rfl]
 exact Fubini.rightTensor_unital (P.right x.1) (P'.right x.2) (a _) (b _)

theorem flat_bimodule (a : ∀x, (P.right x).Unital A.units) (b : ∀x, (P'.right x).Unital A'.units)
    (u : ∀x, RightFlat (P.right x) A.units) (v : ∀x, RightFlat (P'.right x) A'.units) :
    ∀x, RightFlat ((bimodule P P').right x) (A.tensor A').units := by
 intro x
 rw [show ((bimodule P P').right x) = Fubini.rightTensor (P.right x.1) (P'.right x.2) from rfl]
 exact Fubini.flat_rightTensor (P.right x.1) (P'.right x.2) (a _) (b _) (u _) (v _)

abbrev compositeOfTensors (a : (A.tensor A').Obj) (c : (C.tensor C').Obj) : Cochain :=
  BimoduleComposition.coend (bimodule P P') (bimodule Q Q') a c

abbrev tensorOfComposites := bimodule (compose P Q) (compose P' Q')

private def coendPair (a : (A.tensor A').Obj) (c : (C.tensor C').Obj) :
    CoendPair ((bimodule P P').barData (bimodule Q Q') a c)
      ((tensorOfComposites P P' Q Q').C a c) where
 p b := Tensor.pair (pair P Q a.1 c.1 b.1) (pair P' Q' a.2 c.2 b.2)
 is_balanced := @fun _i _j x y z => Tensor.pair_square (fun x y z => (onto (P.barData Q a.1 c.1)).is_balanced x y z) (fun x y z => (onto (P'.barData Q' a.2 c.2)).is_balanced x y z) x y z

def separate (a : (A.tensor A').Obj) (c : (C.tensor C').Obj) :
    Hom (compositeOfTensors P P' Q Q' a c) ((tensorOfComposites P P' Q Q').C a c) :=
  (universal _).desc (coendPair P P' Q Q' a c)

@[simp] lemma separate_apply {a : (A.tensor A').Obj} {b : (B.tensor B').Obj} {c : (C.tensor C').Obj}
    (z x) :
    separate P P' Q Q' a c ((pair (bimodule P P') (bimodule Q Q') a c b).e z x) =
      (Tensor.pair (pair P Q a.1 c.1 b.1) (pair P' Q' a.2 c.2 b.2)).e z x := by
   refine Eq.trans ((universal ((bimodule P P').barData (bimodule Q Q') a c)).desc_pair
       (coendPair P P' Q Q' a c) b z x) rfl

-- Each leg independently balanced after Koszul twist.
section
variable {M N : BarData} {X : Cochain}
variable (K : ∀ i j, Pairing (tensor (M.R.C i) (M.L.C i)) (tensor (N.R.C j) (N.L.C j)) X)
namespace DoubleDescent

private def coproductPair {I : Type} {A : I→Cochain} {Y : Cochain} (f : ∀ i, Pairing (A i) Y X) :
    Pairing (coprod A) Y X where
 e := Coprod.casesL (fun i => (f i).e)
 deg r s x y hx hy := Coprod.on_degree (fun x => Coprod.casesL (fun i => (f i).e) x y ∈ X.G (r+s)) (by simp)
      (fun i x h => by rw [Coprod.casesL_put]; exact (f i).deg h hy) (fun _ _ h k => by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h k) hx
 diff r x h y := Coprod.on_degree (d := r) (fun x => X.d (Coprod.casesL (fun i => (f i).e) x y) = Coprod.casesL (fun i => (f i).e) ((coprod A).d x) y+sign ℂ r • Coprod.casesL (fun i => (f i).e) x (Y.d y))
       (by simp) (fun i x h => by rw [Coprod.casesL_put, Coprod.d_put, Coprod.casesL_put]; exact (f i).diff h y) (fun _ _ h k => by simp [*, smul_add]; abel) h

private lemma coproductPair_apply {I : Type} {A : I→Cochain} {Y : Cochain}
    (f : ∀ i, Pairing (A i) Y X) (i x y) :
    (coproductPair f).e (Coprod.put A i x) y = (f i).e x y := by unfold coproductPair; rw [Coprod.casesL_put]

private def rawPair : Pairing (M.layer 0) (N.layer 0) X :=
  coproductPair (fun i => Coprod.right (K i))

private lemma rawPair_apply (i j) (x y z w) :
    (rawPair K).e ((M.pair0 i).e x y) ((N.pair0 j).e z w) = (K i j).e ((product _ _).e x y)
      ((product _ _).e z w) := by
 erw [rawPair, show (M.pair0 i).e x y = Coprod.put (fun i => tensor (M.R.C i) (M.L.C i)) i
     ((product _ _).e x y) from rfl, coproductPair_apply (fun i => Coprod.right (K i)),
     show (N.pair0 j).e z w = Coprod.put (fun i => tensor (N.R.C i) (N.L.C i)) j
     ((product _ _).e z w) from rfl, Coprod.right_put]

variable (H : ∀ {i j} (a : N.Obj) (z f x) (p q),
    (K i a).e ((product _ _).e ((M.R.act i j).e z f) x) ((product _ _).e p q) = (K j a).e ((product _ _).e z ((M.L.act i j).e f x)) ((product _ _).e p q))
variable (I : ∀ {a b} (i : M.Obj) (z f x) (p q),
    (K i a).e ((product _ _).e p q) ((product _ _).e ((N.R.act a b).e z f) x) = (K i b).e ((product _ _).e p q) ((product _ _).e z ((N.L.act a b).e f x)))

include H in
private lemma balanced_left (u : N.layer 0) :
    Balanced M (fun i => (M.pair0 i).e.compr₂ ((rawPair K).e.flip u)) := by
 intro i j x y z
 change ((rawPair K).e ((M.pair0 i).e ((M.R.act i j).e x y) z)) u =
   ((rawPair K).e ((M.pair0 j).e x ((M.L.act i j).e y z))) u
 induction u using N.layer_induction with
 | _zero => simp
 | _add x y h l => simp only [map_add,h,l]
 | _box a x y=> erw [rawPair_apply K i a _ z x y, rawPair_apply K j a _ _ x y]; exact H _ _ _ _ _ _

private def descendLeft : Pairing (Construction.coend M) (N.layer 0) X :=
  descLeft (rawPair K) (balanced_left K H)

private lemma descendLeft_apply (i j x y z w) :
    (descendLeft K H).e (((onto M).p i).e x y) ((N.pair0 j).e z w) = (K i j).e ((product _ _).e x y)
      ((product _ _).e z w) :=
  Eq.trans (descLeft_pair ..) (rawPair_apply K i j x y z w)

include I in
private lemma balanced_right (u : Construction.coend M) :
    Balanced N (fun i => (N.pair0 i).e.compr₂ ((descendLeft K H).e u)) := by
 intro i j x y z
 change (descendLeft K H).e u _ = (descendLeft K H).e u _
 induction u using Construction.induction' with
 | _zero => simp
 | _add x y h l => simp only [map_add,LinearMap.add_apply,h,l]
 | _pill a x y=> rw [descendLeft_apply,descendLeft_apply]; apply I

def descend : Pairing (Construction.coend M) (Construction.coend N) X :=
  descRight (descendLeft K H) (balanced_right K H I)

@[simp] lemma descend_apply (i j x y z w) :
    (descend K H I).e (((onto M).p i).e x y) (((onto N).p j).e z w) =
      (K i j).e ((product _ _).e x y) ((product _ _).e z w) :=
  (descRight_pair ..).trans (descendLeft_apply K H i j ..)

end DoubleDescent
end

private abbrev inversePair (a : (A.tensor A').Obj) (c : (C.tensor C').Obj) (b : B.Obj)
    (j : B'.Obj) :
    Pairing (tensor (Q.C b c.1) (P.C a.1 b)) (tensor (Q'.C j c.2) (P'.C a.2 j))
      (compositeOfTensors P P' Q Q' a c) :=

  (((product _ _).post (Tensor.middle _ _ _ _)).post (Tensor.lift (pair (bimodule P P') (bimodule Q Q') a c (b, j))))

lemma inversePair_apply {a c b j} {y x : Degree} {p : P.C a.1 b} {z : Q'.C j c.2}
    (w : p ∈ (P.C a.1 b).G y) (k : z ∈ (Q'.C j c.2).G x) (q r) :
    (inversePair P P' Q Q' a c b j).e ((product _ _).e q p) ((product _ _).e z r) =
      koszulSign y x • (pair (bimodule P P') (bimodule Q Q') a c (b, j)).e ((product _ _).e q z)
      ((product _ _).e p r) := by
  rw [inversePair, Pairing.e_post, Pairing.e_post, Tensor.middle_eq w k, CochainMap.map_smul,
      Tensor.lift_prod]

abbrev tensorClass (a : (A.tensor A').Obj) (c : (C.tensor C').Obj) (b : B.Obj) (d : B'.Obj)
    (z x y w) :=
  (pair (bimodule P P') (bimodule Q Q') a c (b, d)).e ((product _ _).e z x) ((product _ _).e y w)

variable (uP : ∀a, (P.left a).Unital B.units) (uQ : ∀c, (Q.right c).Unital B.units)
variable (uP' : ∀a, (P'.left a).Unital B'.units) (uQ' : ∀c, (Q'.right c).Unital B'.units)

include uP' uQ' in
private lemma balanced_first {a c i j s} (z) {p : Q'.C s c.2} {f} {x : P.C a.1 i} {d e w}
    (hz : p ∈ (Q'.C s c.2).G d) (hf : f ∈ (B.homComplex i j).G e) (hw : x ∈ (P.C a.1 i).G w) r :
      koszulSign d e • tensorClass P P' Q Q' a c i s ((Q.rightAct i j c.1).e z f) p x r =
      tensorClass P P' Q Q' a c j s z p ((P.leftAct a.1 i j).e f x) r := by
    have m :=
      (onto ((bimodule P P').barData (bimodule Q Q') a c)).is_balanced (a := (i, s)) (c := (j, s))
        ((product _ _).e z p) ((product (B.homComplex i j) (B'.homComplex s s)).e f (B'.unit s))
        ((product _ _).e x r)
    change (pair (bimodule P P') (bimodule Q Q') a c (i, s)).e
      ((Tensor.pair (Q.rightAct i j c.1) (Q'.rightAct s s c.2)).e
      ((product _ _).e z p) ((product _ _).e f (B'.unit s))) ((product _ _).e x r) = (pair (bimodule P P') (bimodule Q Q') a c (j, s)).e ((product _ _).e z p)
      ((Tensor.pair (P.leftAct a.1 i j) (P'.leftAct a.2 s s)).e ((product _ _).e f (B'.unit s)) ((product _ _).e x r)) at m
    rw [Tensor.pair_eq (Q.rightAct ..) (Q'.rightAct ..) hz hf, Tensor.pair_eq (P.leftAct ..) (P'.leftAct ..) B'.unit_deg hw, show (Q'.rightAct s s c.2).e p (B'.unit s) = _ from (show _ = p from uQ' c.2 s p), show (P'.leftAct a.2 s s).e (B'.unit s) r = _ from (show _ = r from uP' a.2 s r), map_smul, LinearMap.smul_apply, zero_koszulSign, one_smul] at m; exact m

include uP uQ in
private lemma balanced_second {a c i j s} (z) {p : Q'.C j c.2} {f} {x : P.C a.1 s} {d e w}
    (hz : p ∈ (Q'.C j c.2).G d) (hf : f ∈ (B'.homComplex i j).G e) (hw : x ∈ (P.C a.1 s).G w) r :
       tensorClass P P' Q Q' a c s i z ((Q'.rightAct i j c.2).e p f) x r =
         koszulSign e w • tensorClass P P' Q Q' a c s j z p x ((P'.leftAct a.2 i j).e f r) := by
    have m :=
      (onto ((bimodule P P').barData (bimodule Q Q') a c)).is_balanced (a := (s, i)) (c := (s, j))
        ((product _ _).e z p) ((product (B.homComplex s s) (B'.homComplex i j)).e (B.unit s) f)
        ((product _ _).e x r)
    change (pair (bimodule P P') (bimodule Q Q') a c (s, i)).e
      ((Tensor.pair (Q.rightAct s s c.1) (Q'.rightAct i j c.2)).e
      ((product _ _).e z p) ((product _ _).e (B.unit s) f)) ((product _ _).e x r) = (pair (bimodule P P') (bimodule Q Q') a c (s, j)).e ((product _ _).e z p)
      ((Tensor.pair (P.leftAct a.1 s s) (P'.leftAct a.2 i j)).e ((product _ _).e (B.unit s) f) ((product _ _).e x r)) at m
    rw [Tensor.pair_eq (Q.rightAct ..) (Q'.rightAct ..) hz B.unit_deg, Tensor.pair_eq (P.leftAct ..) (P'.leftAct ..) hf hw, show (Q.rightAct s s c.1).e z (B.unit s) = _ from (show _ = z from uQ c.1 s z), show (P.leftAct a.1 s s).e (B.unit s) x = _ from (show _ = x from uP a.1 s x), koszulSign_zero, one_smul, map_smul] at m; exact m

include uP' uQ' in
private lemma inversePair_balanced_left a c i j b z f x p q :
    (inversePair P P' Q Q' a c i b).e ((product _ _).e ((Q.rightAct i j c.1).e z f) x)
      ((product _ _).e p q) = (inversePair P P' Q Q' a c j b).e
      ((product _ _).e z ((P.leftAct a.1 i j).e f x)) ((product _ _).e p q) := by
   induction p using (Q'.C b c.2).cx.toGrading.induction with
   | A => simp only [map_add,LinearMap.add_apply, *]
   | H d p hz =>
    induction f using (B.homComplex i j).cx.toGrading.induction with
    | A => simp only [map_add,LinearMap.add_apply, *]
    | H e f hf =>
     induction x using (P.C a.1 i).cx.toGrading.induction with
     | A => simp only [map_add,LinearMap.add_apply, *]
     | H w x hw =>
       rw [inversePair_apply _ _ _ _ hw hz, inversePair_apply _ _ _ _ ((P.leftAct ..).deg hf hw) hz]
       change koszulSign w d • tensorClass P P' Q Q' a c i b _ _ _ _ =
         koszulSign (e+w) d • tensorClass P P' Q Q' a c j b _ _ _ _
       have h := balanced_first P P' Q Q' uP' uQ' z hz hf hw q
       rw [← h, add_koszulSign, smul_smul, koszulSign_comm d, mul_right_comm, koszulSign_sq,
           one_mul]

include uP uQ in
private lemma inversePair_balanced_right a c i j b z f x p q :
    (inversePair P P' Q Q' a c b i).e ((product _ _).e p q) ((product _ _).e
        ((Q'.rightAct i j c.2).e z f) x) = (inversePair P P' Q Q' a c b j).e ((product _ _).e p q)
      ((product _ _).e z ((P'.leftAct a.2 i j).e f x)) := by
   induction z using (Q'.C j c.2).cx.toGrading.induction with
   | A => simp only [map_add,LinearMap.add_apply, *]
   | H d z hz =>
    induction f using (B'.homComplex i j).cx.toGrading.induction with
    | A => simp only [map_add,LinearMap.add_apply, *]
    | H e f hf =>
     induction q using (P.C a.1 b).cx.toGrading.induction with
     | A => simp only [map_add,LinearMap.add_apply, *]
     | H w q hw =>
       rw [inversePair_apply _ _ _ _ hw ((Q'.rightAct ..).deg hz hf),
           inversePair_apply _ _ _ _ hw hz]
       change koszulSign w (d+e) • tensorClass P P' Q Q' a c b i _ _ _ _ =
         koszulSign w d • tensorClass P P' Q Q' a c b j _ _ _ _
       have h := balanced_second P P' Q Q' uP uQ p hz hf hw x
       rw [h, koszulSign_add, smul_smul, koszulSign_comm e, mul_assoc, koszulSign_sq, mul_one]

def descendPair (a : (A.tensor A').Obj) (c : (C.tensor C').Obj) :
    Pairing (BimoduleComposition.coend P Q a.1 c.1) (BimoduleComposition.coend P' Q' a.2 c.2)
      (compositeOfTensors P P' Q Q' a c) :=
  DoubleDescent.descend
 (M := P.barData Q a.1 c.1) (N := P'.barData Q' a.2 c.2) (inversePair P P' Q Q' a c)
 (@fun i j b z f x p q => inversePair_balanced_left P P' Q Q' uP' uQ' a c i j b z f x p q)
 (@fun i j b z f x p q => inversePair_balanced_right P P' Q Q' uP uQ a c i j b z f x p q)

lemma descendPair_apply a c b j z x p q :
    (descendPair P P' Q Q' uP uQ uP' uQ' a c).e ((pair P Q a.1 c.1 b).e z x)
      ((pair P' Q' a.2 c.2 j).e p q) = (inversePair P P' Q Q' a c b j).e ((product _ _).e z x)
      ((product _ _).e p q) := by
  apply DoubleDescent.descend_apply

def combine (a : (A.tensor A').Obj) (c : (C.tensor C').Obj) :
    Hom ((tensorOfComposites P P' Q Q').C a c) (compositeOfTensors P P' Q Q' a c) :=
  Tensor.lift (descendPair P P' Q Q' uP uQ uP' uQ' a c)

lemma combine_apply {a c b j} {z q r w} {x : P.C a.1 b} {p : Q'.C j c.2} (u : x ∈ (P.C a.1 b).G r)
    (v : p ∈ (Q'.C j c.2).G w) :
    combine P P' Q Q' uP uQ uP' uQ' a c ((product _ _).e ((pair P Q a.1 c.1 b).e z x)
        ((pair P' Q' a.2 c.2 j).e p q)) = koszulSign r w • tensorClass P P' Q Q' a c b j z p x
      q := by
  rw [combine, Tensor.lift_prod, descendPair_apply]; exact inversePair_apply P P' Q Q' u v ..

lemma separate_combine_pure {a c b j} {z q r w} {x : P.C a.1 b} {p : Q'.C j c.2}
    (u : x ∈ (P.C a.1 b).G r) (v : p ∈ (Q'.C j c.2).G w) :
    separate P P' Q Q' a c (tensorClass P P' Q Q' a c b j z p x q) = koszulSign w r •
      (product _ _).e ((pair P Q a.1 c.1 b).e z x) ((pair P' Q' a.2 c.2 j).e p q) := by
  unfold tensorClass; rw [separate_apply]; exact Tensor.pair_eq _ _ v u z q

lemma combine_separate (a c x) :
    combine P P' Q Q' uP uQ uP' uQ' a c (separate P P' Q Q' a c x) = x := by
   induction x using induction with
   | _zero => simp
   | _add => simp only [CochainMap.map_add, *]
   | _pill b z x=>
     induction z using Tensor.ind with
     | ha => simp only [map_add,LinearMap.add_apply,CochainMap.map_add, *]
     | hp z p i j u v =>
       induction x using Tensor.ind with
       | ha => simp only [map_add,CochainMap.map_add, *]
       | hp x q k l r w=> rw [separate_apply P P' Q Q', Tensor.pair_eq _ _ v r, CochainMap.map_smul,combine_apply P P' Q Q' uP uQ uP' uQ' r v, smul_smul,koszulSign_comm k,koszulSign_sq,one_smul]

lemma separate_combine (a c x) :
    separate P P' Q Q' a c (combine P P' Q Q' uP uQ uP' uQ' a c x) = x := by
   induction x using Tensor.induction with
   | _zero => simp
   | _add => simp only [CochainMap.map_add, *]
   | _prod x y=>
     induction x using induction with
     | _zero => simp
     | _add u v i j=> simp [*]
     | _pill b z p =>
       induction y using induction with
       | _zero => simp
       | _add => simp only [map_add,CochainMap.map_add, *]
       | _pill j s w=>
         induction s using (Q'.C j c.2).cx.toGrading.induction with
         | A => simp only [map_add,LinearMap.add_apply,CochainMap.map_add, *]
         | H i s v=>
           induction p using (P.C a.1 b).cx.toGrading.induction with
           | A => simp only [map_add,LinearMap.add_apply,CochainMap.map_add, *]
           | H r p u=> rw [combine_apply P P' Q Q' uP uQ uP' uQ' u v, CochainMap.map_smul, separate_combine_pure P P' Q Q' u v,smul_smul,koszulSign_comm i,koszulSign_sq,one_smul]

end Interchange

end

end OAI.CategoryTheory.DGCat.ExternalTensor

namespace OAI.CategoryTheory.DGCat.ExternalTensor.Interchange

open scoped Classical BigOperators DirectSum TensorProduct
noncomputable section

open Function Set Finset OAI.Algebra.BigradedComplex LinearMap BigradedDG BigradedDG.StrictCoend
  BigradedDG.StrictCoend.Construction BigradedDG.StrictCoend.BimoduleComposition
variable {A A' B B' C C' D D' : DGCategory} {P U : Bimodule A.toSemicategory B.toSemicategory}
  {P' U' : Bimodule A'.toSemicategory B'.toSemicategory}
  {Q V : Bimodule B.toSemicategory C.toSemicategory}
  {Q' V' : Bimodule B'.toSemicategory C'.toSemicategory}
  {R W : Bimodule C.toSemicategory D.toSemicategory}
  {R' W' : Bimodule C'.toSemicategory D'.toSemicategory}

section pair
variable {X Y Z W X' Y' U' V' : Cochain}

private lemma tensorPair_natural {D₁ D₂ : Cochain} (M : Pairing X Y Z) (N : Pairing X' Y' W)
    {x x' : Cochain} (p : Pairing U' x D₁) (q : Pairing V' x' D₂) (f : Hom X U') (g : Hom X' V')
    (k : Hom Y x) (l : Hom Y' x') (r : Hom Z D₁) (s : Hom W D₂)
 (h : ∀ z y, r (M.e z y) = (p : Pairing U' x D₁).e (f z) (k y))
 (i : ∀ z y, s (N.e z y) = (q : Pairing V' x' D₂).e (g z) (l y))
 (z w) : Tensor.map r s ((Tensor.pair M N).e z w) = (Tensor.pair p q).e (Tensor.map f g z)
   (Tensor.map k l w) := by
 induction z using Tensor.ind with
 | ha z w x y => simp only [CochainMap.map_add,map_add,LinearMap.add_apply,x,y]
 | hp z y a b hz hy =>
   induction w using Tensor.ind with
   | ha z w x y => simp only [CochainMap.map_add,map_add,x,y]
   | hp z' y' c d ht hu =>
     rw [Tensor.pair_eq _ _ hy ht, CochainMap.map_smul, Tensor.map_prod, Tensor.map_prod, Tensor.map_prod]; erw [Tensor.pair_eq p q (g.preservesDegree hy) (k.preservesDegree ht), h, i]; rfl

lemma tensor_id_apply (x : tensor X Y) : Tensor.map X.id Y.id x = x := by rw [Tensor.id]; rfl

end pair

variable (f : P.Map U) (g : Q.Map V) (k : R.Map W)
variable (f' : P'.Map U') (g' : Q'.Map V') (k' : R'.Map W')

def map : Bimodule.Map (bimodule P P') (bimodule U U') where
 f a b := Tensor.map (f.f a.1 b.1) (f'.f a.2 b.2)
 right_natural i j b z y := by
    change Tensor.map (f.f i.1 b.1) (f'.f i.2 b.2) ((Tensor.pair ..).e z y) =
      (Tensor.pair (U.rightAct ..) (U'.rightAct ..)).e ((Tensor.map (f.f j.1 b.1) (f'.f j.2 b.2)) z)
      y
    conv_rhs => rw [← tensor_id_apply y];
    refine tensorPair_natural (P.rightAct i.1 j.1 b.1) (P'.rightAct i.2 j.2 b.2)
      (U.rightAct i.1 j.1 b.1) (U'.rightAct i.2 j.2 b.2) _ _ _ _ _ _ (f.right_natural _ _ _)
      (f'.right_natural _ _ _) z y
 left_natural a b c z y := by
    change Tensor.map _ _ ((Tensor.pair ..).e z y) = (Tensor.pair (U.leftAct a.1 b.1 c.1)
        (U'.leftAct a.2 b.2 c.2)).e z (Tensor.map _ _ y)
    conv_rhs => rw [← tensor_id_apply z]
    exact tensorPair_natural (P.leftAct ..) (P'.leftAct ..) _ _ _ _ _ _ _ _ (f.left_natural _ _ _)
      (f'.left_natural _ _ _) z y

end

end OAI.CategoryTheory.DGCat.ExternalTensor.Interchange

namespace OAI.CategoryTheory.DGCat.ExternalTensor.CoendPairing

open OAI.Algebra.BigradedComplex BigradedDG
open BigradedDG.StrictCoend BigradedDG.StrictCoend.Construction
  BigradedDG.StrictCoend.BimoduleComposition BigradedDG.StrictCoend.Functoriality
  BigradedDG.StrictCoend.FlatResolution
open LinearMap
noncomputable section

open DGCat
open Interchange

private abbrev scalarCategory := TensorUnit.oneObj

private def zeroPair (A Z W : Cochain) : Pairing A Z W where
 e := 0
 deg := by intros; simp
 diff := by intros; simp

variable {A B : DGCategory}
variable (L : LeftModule A.toSemicategory) (R : RightModule A.toSemicategory)
variable (P : LeftModule B.toSemicategory) (Q : RightModule B.toSemicategory)

abbrev leftBimodule : Bimodule scalarCategory.toSemicategory A.toSemicategory where
 C _ := L.C
 leftAct _ := L.act
 assocLeft _ := fun x y z => L.assoc' x y z
 rightAct _ _ i := zeroPair _ _ _
 assocRight := by intros; simp [zeroPair]
 assoc' := by intros; simp [zeroPair]

abbrev rightBimodule : Bimodule A.toSemicategory scalarCategory.toSemicategory where
 C i _ := R.C i
 rightAct i j _ := R.act i j
 leftAct _ _ _ := zeroPair _ _ _
 assocRight := @fun i j k b x y z => R.assoc' x y z
 assocLeft := by intros; simp [zeroPair]
 assoc' := by intros; simp [zeroPair]

abbrev leftTensor := (bimodule (leftBimodule L) (leftBimodule P)).left ((), ())

abbrev rightTensor := (bimodule (rightBimodule R) (rightBimodule Q)).right ((), ())

abbrev tensorBar := (rightTensor R Q).barData (leftTensor L P)

abbrev tensorClass (b : (A.tensor B).Obj) := ((onto (tensorBar L R P Q)).p b)

variable {X Y : Cochain}

def tensorPair (x : CoendPair (R.barData L) X) (y : CoendPair (Q.barData P) Y) :
    CoendPair (tensorBar L R P Q) (tensor X Y) where
 p b := Tensor.pair (x.p b.1) (y.p b.2)
 is_balanced := @fun _a _b z f k => Tensor.pair_square x.is_balanced y.is_balanced z f k

variable (x : CoendPair (R.barData L) X) (y : CoendPair (Q.barData P) Y)

abbrev comparison :
    Hom (Construction.coend (tensorBar L R P Q)) (tensor (Construction.coend (R.barData L))
        (Construction.coend (Q.barData P))) :=
  separate (leftBimodule L) (leftBimodule P) (rightBimodule R) (rightBimodule Q) ((), ()) ((), ())

lemma comparison_apply b z k :
    comparison L R P Q ((CoendPairing.tensorClass L R P Q b).e z k) =
      (Tensor.pair ((onto (R.barData L)).p b.1) ((onto (Q.barData P)).p b.2)).e z k :=
  separate_apply ..

private lemma tensorMap_pair {X X' Y Y' Z Z' C D : Cochain} (p : Pairing X Y Z)
    (q : Pairing X' Y' Z')
    (u : Hom Z C) (v : Hom Z' D) z k : Tensor.map u v ((Tensor.pair p q).e z k) =
    (Tensor.pair (p.post u) (q.post v)).e z k := by
  induction z using Tensor.ind with
  | ha => simp only [map_add,LinearMap.add_apply,CochainMap.map_add, *]
  | hp z w i j hz hw =>
    induction k using Tensor.ind with
    | ha => simp only [map_add,CochainMap.map_add, *]
    | hp k l a b hk hl => rw [Tensor.pair_eq _ _ hw hk,CochainMap.map_smul,Tensor.map_prod,Tensor.pair_eq _ _ hw hk]; rfl

private lemma pair_ext {X Y Z : Cochain} (p q : Pairing X Y Z) (h : ∀ x y, p.e x y = q.e x y) :
    p = q := by
  cases p; cases q; congr; exact LinearMap.ext₂ h

lemma desc_tensorPair : (universal _).desc (tensorPair L R P Q x y) =
    (Tensor.map ((universal (R.barData L)).desc x) ((universal (Q.barData P)).desc y)).comp
      (comparison L R P Q) := by
 apply (universal _).ext_hom
 intro b r p
 rw [(universal _).desc_pair, CochainMap.comp_apply]; change _ = Tensor.map _ _ (comparison L R P Q ((CoendPairing.tensorClass ..).e r p))
 rw [comparison_apply, tensorMap_pair]
 have h (M : BarData) {X : Cochain} (C : CoendPair M X) (a) :
     ((onto M).p a).post ((universal M).desc C) = C.p a :=
   pair_ext _ _ (fun u v => (universal M).desc_pair C a u v)
 rw [h, h]; rfl

private lemma quasi_interchange {D E F G H I : DGCategory}
    (L : Bimodule D.toSemicategory E.toSemicategory)
    (P : Bimodule G.toSemicategory H.toSemicategory)
 (R : Bimodule E.toSemicategory F.toSemicategory) (Q : Bimodule H.toSemicategory I.toSemicategory)
 (a : ∀ i, (L.left i).Unital E.units) (b : ∀ i, (P.left i).Unital H.units) (c : ∀ i,
     (R.right i).Unital E.units) (d : ∀ i, (Q.right i).Unital H.units) (i j) :
 (separate L P R Q i j).QuasiIso :=
 (⟨separate L P R Q i j, combine L P R Q a c b d i j,
     combine_separate L P R Q a c b d i j, separate_combine L P R Q a c b d i j⟩ : Iso _ _).quasiIso

lemma quasi_comparison (a : L.Unital A.units) (b : R.Unital A.units) (c : P.Unital B.units)
    (d : Q.Unital B.units) :
    (comparison L R P Q).QuasiIso :=
 quasi_interchange (leftBimodule L) (leftBimodule P) (rightBimodule R) (rightBimodule Q)
   (fun _ => a) (fun _ => c) (fun _ => b) (fun _ => d) ((), ()) ((), ())

set_option backward.isDefEq.respectTransparency false in
lemma augment_eq_desc {W : BarData} {X : Cochain} (x : CoendPair W X) :
    x.augment = ((universal W).desc x).comp (onto W).augment := by
 symm
 apply CochainMap.eq_of_apply_eq; intro y
 induction y using W.lengthComplex.induction with
 | _zero => simp
 | _add => simp only [CochainMap.map_add, *]
 | _inc n y =>
   induction y using W.layer_induction with
   | _zero=> simp
   | _add=> simp only [map_add,CochainMap.map_add, *]
   | _box b u v=>
     change _ = x.augment (W.inc n _)
     rw [CochainMap.comp_apply]; cases n with
     | succ=> erw [CoendPair.augment_plus,CoendPair.augment_plus]; rw [CochainMap.map_zero]
     | zero=> erw [CoendPair.augment_zero,CoendPair.augment_zero]
              rw [CoendPair.lengthZero_box, CoendPair.lengthZero_box]
              exact (universal W).desc_pair ..

lemma quasi_augment_iff {W : Semicategory} {u : W.Units} {R : RightModule W} {L : LeftModule W}
    {E : Cochain} (C : CoendPair (R.barData L) E) (a : L.Unital u)
   (b : R.Unital u) (f : RightFlat R u) : C.augment.QuasiIso ↔
     ((universal (R.barData L)).desc C).QuasiIso := by
 rw [augment_eq_desc]
 exact ⟨fun v => cancel_l v (augment_flat b a f), fun v => CochainMap.quasiIso_comp _ _
     (augment_flat b a f) v⟩

lemma quasi_tensorPair_of_flat (a : L.Unital A.units) (b : R.Unital A.units) (c : P.Unital B.units)
    (d : Q.Unital B.units)
    (f : RightFlat R A.units) (g : RightFlat Q B.units) (u : x.augment.QuasiIso)
      (v : y.augment.QuasiIso) : (tensorPair L R P Q x y).augment.QuasiIso := by
 have a' := unital_left (leftBimodule L) (leftBimodule P) (fun _ => a) (fun _ => c) ((), ())
 have b' := unital_right (rightBimodule R) (rightBimodule Q) (fun _ => b) (fun _ => d) ((), ())
 have e :=
   flat_bimodule (rightBimodule R) (rightBimodule Q) (fun _ => b) (fun _ => d) (fun _ => f)
     (fun _ => g) ((), ())
 apply (quasi_augment_iff (tensorPair L R P Q x y) a' b' e).mpr
 rw [desc_tensorPair]
 exact CochainMap.quasiIso_comp _ _ (quasi_comparison L R P Q a b c d)
   (Tensor.quasi _ _ ((quasi_augment_iff x a b f).mp u) ((quasi_augment_iff y c d g).mp v))

end

end OAI.CategoryTheory.DGCat.ExternalTensor.CoendPairing
