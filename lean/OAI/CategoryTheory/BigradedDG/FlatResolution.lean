import OAI.CategoryTheory.BigradedDG.StrictCoend

/-!
Passage to the opposite semicategory turns a left bar resolution into a flat resolution of a unital
right module.
-/

namespace OAI.CategoryTheory.BigradedDG.StrictCoend.FlatResolution

open OAI.Algebra.BigradedComplex
noncomputable section
section
variable {A B C D : Cochain}

variable {I : Semicategory} {R R' : RightModule I} {U U' : LeftModule I} (L : LeftModule I.op)

private lemma koszulSign_zero (i : Degree) : koszulSign i 0 = 1 := by
  rw [koszulSign_comm]; simp [koszulSign]

def opLeft (R : RightModule I) : LeftModule I.op where
 C := R.C
 act a b := (R.act b a).braided
 assoc' := @fun a b c y x z => by
   change ((R.act c b).braided).e y (((R.act b a).braided).e x z) =
     (R.act c a).braided.e ((I.comp c b a).braided.e y x) z
   exact (Pairing.braided_assoc (R.act b a) (I.comp c b a) (R.act c b) (R.act c a)
       (fun z y x => (R.assoc' z y x).symm) z x y)

def opUnits (U : I.Units) : I.op.Units where
  u a := U.u a
  d := U.d
  deg := U.deg
  after a b x := by
    change (I.comp b b a).braided.e (U.u b) x = x
    induction x using (I.homComplex b a).cx.toGrading.induction with
    | A => simp [*]
    | H i x h => erw [Pairing.braided_apply _ h (U.deg _), koszulSign_zero,U.before,one_smul]
  before a b x := by
    change (I.comp b a a).braided.e x (U.u a) = x
    induction x using (I.homComplex b a).cx.toGrading.induction with
    | A x y h k => rw [map_add,LinearMap.add_apply,h,k]
    | H i x h => erw [Pairing.braided_apply _ (U.deg _) h,koszulSign_comm,koszulSign_zero,U.after,one_smul]

theorem opLeft_unital {u : I.Units} (R : RightModule I) (h : R.Unital u) :
    (opLeft R).Unital (opUnits u) := by
  intro a x
  change (R.act a a).braided.e (u.u a) x = x
  induction x using (R.C a).cx.toGrading.induction with
  | H i x k => erw [Pairing.braided_apply _ k (u.deg _),koszulSign_zero,h,one_smul]
  | A => simp [*]

theorem left_at {u : I.Units} (q : L.Unital (opUnits u)) : L.asRight.Unital u := by
  intro a x
  change (L.act ..).braided.e x (u.u a) = x
  induction x using (L.C a).cx.toGrading.induction with
  | H i x h => erw [Pairing.braided_apply _ (u.deg _) h,koszulSign_comm,koszulSign_zero]; exact (by rw [one_smul]; exact q a x)
  | A x y h k => erw [map_add, LinearMap.add_apply,h,k]

end

open OAI.Algebra.BigradedComplex
noncomputable section
section
variable {I : Semicategory}
/-- More convenient involution of L over I. -/
def opRight (L : LeftModule I) : RightModule I.op where
 C := L.C
 act a b := (L.act b a).braided
 assoc' := @fun a b c z y x =>

   (Pairing.braided_assoc (I.comp c b a) (L.act c b) (L.act c a) (L.act b a) (fun _ _ _ => (L.assoc' ..).symm) x y z)

lemma opRight_unit {L : LeftModule I} {u : I.Units} (v : L.Unital u) :
    (opRight L).Unital (opUnits u) := by
  intro x y
  change (L.act ..).braided.e y (u.u x) = y
  induction y using (L.C x).cx.toGrading.induction with
  | H i y h => erw [Pairing.braided_apply _ (u.deg _) h,koszulSign_comm,koszulSign_zero, v,one_smul]
  | A y z h k => rw [map_add,LinearMap.add_apply,h,k]

open Construction Functoriality
variable {L : LeftModule I.op} {P : LeftModule I}
set_option quotPrecheck false
local notation "🔵" => L.asRight.barData P
local notation "🔴" => (opRight P).barData L
variable (L P)

def swapPair {X : Cochain} (p : CoendPair 🔵 X) : CoendPair 🔴 X where
  p a := (p.p a).braided
  is_balanced := by
    intro a c z x w

    change (p.p a).braided.e ((P.act _ _).braided.e z x) w =
      (p.p c).braided.e z ((L.act ..).e x w)
    have h := Pairing.braided_assoc (L.asRight.act c a) (P.act c a) (p.p c) (p.p a)
      (fun z y x => p.is_balanced z y x) w x z
    change (((p.p c).braided).e z ((L.act a c).braided.braided.e x w)) = _ at h
    rw [Pairing.braided_braided] at h
    exact h.symm

end

section
open OAI.Algebra.BigradedComplex Construction Functoriality
variable {I : Semicategory} (L : LeftModule I.op) (P : LeftModule I)
set_option quotPrecheck false
noncomputable section
local notation "🔵" => L.asRight.barData P
local notation "🔴" => (opRight P).barData L

def swapPairInv {X : Cochain} (p : CoendPair 🔴 X) : CoendPair 🔵 X where
 p a := (p.p a).braided
 is_balanced := by
    intro a c z x w
    change (p.p a).braided.e ((L.act c a).braided.e z x) w = (p.p c).braided.e z ((P.act a c).e x w)
    have h := Pairing.braided_assoc ((opRight P).act c a) (L.act c a) (p.p c) (p.p a)
      (fun z y x => p.is_balanced z y x) w x z
    change ((p.p c).braided.e z ((P.act a c).braided.braided.e x w)) = _ at h; rw [Pairing.braided_braided] at h
    exact h.symm

lemma swapPair_apply (a : Cochain) (p : CoendPair 🔵 a) (b x y) {i j}
    (hx : x ∈ (L.C b).G i) (hy : y ∈ (P.C b).G j) :
    ((swapPair L P p).p b).e y x = koszulSign i j • (p.p b).e x y :=
  Pairing.braided_apply _ hx hy

lemma swapPairInv_apply (a : Cochain) (p : CoendPair 🔴 a) (b x y) {i j}
    (hx : x ∈ (L.C b).G i) (hy : y ∈ (P.C b).G j) :
    ((swapPairInv L P p).p b).e x y = koszulSign j i • (p.p b).e y x :=
  Pairing.braided_apply _ hy hx

def swapInv : Hom (coend 🔵) (coend 🔴) := (universal _).desc (swapPairInv L P (onto _))

def swap : Hom (coend 🔴) (coend 🔵) := (universal _).desc (swapPair L P (onto _))

lemma swapInv_p {b} {i j} {x y} (hx : x ∈ (L.C b).G i) (hy : y ∈ (P.C b).G j) :
    swapInv L P (((onto 🔵).p b).e x y) = koszulSign j i • ((onto 🔴).p b).e y x :=
  ((universal _).desc_pair _ _ _ _).trans (swapPairInv_apply L P _ _ b x y hx hy)

lemma swap_p {b} {i j} {x y} (hx : x ∈ (L.C b).G i) (hy : y ∈ (P.C b).G j) :
    swap L P (((onto 🔴).p b).e y x) = koszulSign i j • ((onto 🔵).p b).e x y :=
  ((universal _).desc_pair _ _ _ _).trans (swapPair_apply L P _ _ b x y hx hy)

lemma swapInv_comp : (swapInv L P).comp (swap L P) = CochainMap.id (coend 🔴).cx := by
    apply (universal 🔴).ext_hom (Y := (coend 🔴))
    intro a x y

    induction x using (P.C a).cx.toGrading.induction with
    | A x z i j =>
      erw [map_add, LinearMap.add_apply, CochainMap.map_add]; exact congrArg₂ (·+·) i j
    | H i x h =>
      induction y using (L.C a).cx.toGrading.induction with
      | A => simp[*]
      | H j y k => rw [CochainMap.comp_apply,swap_p L P k h,CochainMap.map_smul,swapInv_p L P k h,smul_smul,koszulSign_comm i j,koszulSign_sq,one_smul]; rfl

lemma swap_comp : (swap L P).comp (swapInv L P) = CochainMap.id (coend 🔵).cx := by
    apply (universal 🔵).ext_hom (Y := (coend 🔵))
    intro a x y
    induction x using (L.C a).cx.toGrading.induction with
    | A x z i j =>
      erw [map_add, LinearMap.add_apply, CochainMap.map_add]; exact congrArg₂ (·+·) i j
    | H i x h =>
      induction y using (P.C a).cx.toGrading.induction with
      | A => simp[*]
      | H j y k => rw [CochainMap.comp_apply,swapInv_p L P h k,CochainMap.map_smul,swap_p L P h k,smul_smul,koszulSign_comm i j,koszulSign_sq,one_smul]; rfl

def swapIso : Iso (coend 🔵).cx (coend 🔴).cx :=
 ⟨swapInv L P, swap L P, DFunLike.congr_fun (swap_comp L P), DFunLike.congr_fun (swapInv_comp L P)⟩

end
end

section
open OAI.Algebra.BigradedComplex Construction Functoriality
variable {I : Semicategory}
noncomputable section

variable {L L' : LeftModule I.op}
  {R S : RightModule I} {P Q : LeftModule I}

def leftToRight (f : L.Morphism L') : RightModule.Morphism L.asRight L'.asRight where
  hom i := f.hom i
  naturality a b x y := by
    change f.hom a ((L.act ..).braided.e x y) = (L'.act ..).braided.e (f.hom b x) y
    induction y using (I.homComplex a b).cx.toGrading.induction with
    | H j y h =>
      induction x using (L.C b).cx.toGrading.induction with
      | H i x e =>
        erw [Pairing.braided_apply _ h e, Pairing.braided_apply _ h ((f.hom b).preservesDegree e),
            CochainMap.map_smul]
        exact congrArg _ (f.naturality ..)
      | A x z h k => erw [map_add,LinearMap.add_apply,CochainMap.map_add,CochainMap.map_add,h,k]; erw [map_add,LinearMap.add_apply]
    | A y z h k => erw [map_add,CochainMap.map_add,h,k,map_add]

def mapOpRight (f : P.Morphism Q) : RightModule.Morphism (opRight P) (opRight Q) where
  hom i := f.hom i
  naturality a b x y := by
    change f.hom a ((P.act ..).braided.e x y) = (Q.act ..).braided.e (f.hom b x) y
    induction y using (I.op.homComplex a b).cx.toGrading.induction with
    | H j y h =>
      induction x using (P.C b).cx.toGrading.induction with
      | H i x e =>
        erw [Pairing.braided_apply _ h e, Pairing.braided_apply _ h ((f.hom b).preservesDegree e), CochainMap.map_smul]; exact congrArg _ (f.naturality ..)
      | A x z h k => erw [map_add,LinearMap.add_apply,CochainMap.map_add,CochainMap.map_add,h,k]; erw [map_add,LinearMap.add_apply]
    | A y z h k => erw [map_add,CochainMap.map_add,h,k,map_add]

lemma quasi_opRight (f : P.Morphism Q) (h : f.ObjectwiseQuasi) :
    (mapOpRight f).ObjectwiseQuasi := fun _ => h _

/- Proof of opposite naturality square. -/
set_option maxHeartbeats 800000 in

theorem naturality (f : P.Morphism Q) :
    (swapInv L Q).comp (mapSnd L.asRight f) = (mapFst L (mapOpRight f)).comp (swapInv L P) := by
    apply (universal (L.asRight.barData P)).ext_hom (Y := coend ((opRight Q).barData L))
    intro a x y
    induction x using (L.C a).cx.toGrading.induction with
    | A x z h k => erw [map_add,LinearMap.add_apply,CochainMap.map_add,CochainMap.map_add,h,k]
    | H i x hx =>
      induction y using (P.C a).cx.toGrading.induction with
      | A y z h k => erw [map_add,CochainMap.map_add,CochainMap.map_add,h,k]
      | H j y hy =>
        erw [CochainMap.comp_apply, CochainMap.comp_apply, mapSnd_pair L.asRight f a x y]
        have hz : (f.hom a) y ∈ (Q.C a).G j := (f.hom a).preservesDegree hy
        erw [swapInv_p L Q hx hz, CochainMap.comp_apply, swapInv_p L P hx hy, CochainMap.map_smul, mapFst_pair]; rfl

variable {V : Semicategory} {f : LeftModule V}
namespace LeftBar
variable {I : Semicategory} {R R' : RightModule I} (L : LeftModule I) (u : I.Units)
    (r : R.Unital u) (r' : R'.Unital u)

def toBar : Hom (coend (R.barData L.resolve)) (R.barData L).bar :=
  (universal ((R.barData L).resolveLeft)).desc (R.barData L).intoBar

@[simp] lemma toBar_pair (a z w) :
    toBar L (((onto (R.barData L.resolve)).p a).e z w) = ((R.barData L).intoBar.p a).e z w :=
  (universal (R.barData L.resolve)).desc_pair ..

include u r in
lemma inside_quasi : (toBar L (R := R)).QuasiIso :=
  (universal ((R.barData L).resolveLeft)).desc_quasi ((R.barData L).universal u r)

private lemma toBar_insert {a i x} (h : x ∈ (R.C a).G i) (n t) :
    toBar L (((onto (R.barData L.resolve)).p a).e x (L.insert n a t)) =
      DoubleComplex.braid i n • (R.barData L).inc n (((R.barData L).first n a).e x t) :=
  (toBar_pair ..).trans ((R.barData L).beta_insert h n t)

lemma toBar_natural (w : RightModule.Morphism R R') :
    (toBar L).comp (mapFst L.resolve w) = (w.barMap L).onBar.comp (toBar L) := by
  apply (universal (R.barData L.resolve)).ext_hom (Y := (R'.barData L).bar)
  intro a x v
  induction v using L.resolve_induction with
  | _zero => simp
  | _add => simp [*]
  | _inc n t =>
    induction x using (R.C a).cx.toGrading.induction with
    | A => simp [*]
    | H i x h =>
      have τ : ∀ n a t, (w.barMap L).T n a t = t := by
        intro m
        induction m with
        | zero => intros; rfl
        | succ m ih =>
          intro a y
          induction y using L.cons_induction with
          | _zero => simp; rfl
          | _add => simp [*]; rfl
          | _cons a f k => rw [BarMap.T_cons, ih]; rfl
      erw [CochainMap.comp_apply, mapFst_pair, toBar_insert L (show (w.hom a) x ∈
            _ from (w.hom a).preservesDegree h), CochainMap.comp_apply,
        toBar_insert L h, CochainMap.map_smul, BarMap.onBar_inc, BarMap.layer_first, τ]; rfl

end LeftBar
end
end

open OAI.Algebra.BigradedComplex Construction Functoriality
variable {I : Semicategory}
noncomputable section

lemma replace_quasi_resL (u : I.Units) {R R' : RightModule I} (r : R.Unital u) (r' : R'.Unital u)
    {P : LeftModule I} (_z : P.Unital u) (v : R.Morphism R') (h : v.ObjectwiseQuasi) :
    (mapFst P.resolve v).QuasiIso := by
  let f := mapFst P.resolve v
  exact cancel_r (g := LeftBar.toBar P) (f := f)
    ((LeftBar.toBar_natural P v).symm ▸ CochainMap.quasiIso_comp _ _ (LeftBar.inside_quasi _ _ r) (v.quasi h P))
    (LeftBar.inside_quasi _ _ r')

lemma resolution_flat (R : RightModule I) {u : I.Units} (v : R.Unital u) :
    RightFlat (opLeft R).resolve.asRight u := by
  intro P Q l r f h
  exact cancel_r (g := swapInv (opLeft R).resolve Q) (f := mapSnd _ f)
    ((naturality f).symm ▸ CochainMap.quasiIso_comp _ _ ((swapIso (opLeft R).resolve P).quasiIso)
      (replace_quasi_resL (opUnits u) (opRight_unit l) (opRight_unit r) (opLeft_unital R v)
        (mapOpRight f) (quasi_opRight f h))) (swapIso (opLeft R).resolve Q).quasiIso

def augment (R : RightModule I) : RightModule.Morphism (opLeft R).resolve.asRight R :=
  let s := leftToRight (LeftModule.resolveAugmentation (opLeft R))
  {
   hom a := s.hom a
   naturality i j x y := by
      have e := s.naturality i j x y
      change _ = (R.act i j).braided.braided.e _ _ at e
      rw [Pairing.braided_braided] at e
      exact e }

theorem augmentQ (R : RightModule I) {u : I.Units} (v : R.Unital u) : (augment R).ObjectwiseQuasi :=
  fun a => LeftModule.resolveAugmentation_quasi (opLeft R) (opLeft_unital R v) a

structure Resolution (R : RightModule I) (u : I.Units) where
  resolved : RightModule I
  ε : RightModule.Morphism resolved R
  quasi : ε.ObjectwiseQuasi
  flat : RightFlat resolved u
  unital : resolved.Unital u

def resolve (R : RightModule I) (u : I.Units) (h : R.Unital u) : Resolution R u where
  resolved := (opLeft R).resolve.asRight
  ε := augment R
  quasi := augmentQ R h
  flat := resolution_flat R h
  unital := left_at _ ((opLeft R).unital (opUnits u))

end

end

end

end OAI.CategoryTheory.BigradedDG.StrictCoend.FlatResolution
