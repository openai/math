import OAI.CategoryTheory.Bigraded.Coend
import OAI.CategoryTheory.Bigraded.GradingOperator
import OAI.CategoryTheory.DGCat.Basic

/-!
Cone data induce exact sequences of graded morphisms in cohomology.
-/

namespace OAI.CategoryTheory.DGCat.GradedTriangles

open OAI.Algebra.BigradedComplex Bigraded BigradedDG

noncomputable section
variable (R : DGCategory)

abbrev cohomologyGrading (A B : R.Obj) := ofDecomposition (R.homComplex A B).coh.cx.toGrading

variable {R} {A B C' D E F : R.Obj}

abbrev chainComp (x : R.homComplex B C') (y : R.homComplex A B) := (R.comp A B C').e x y

abbrev comp (x : cohomologyGrading R B C') (y : cohomologyGrading R A B) :
    cohomologyGrading R A C' :=
  (R.comp A B C').H.e x y

variable (R) in
lemma compBilinear (x y z : R.Obj) : GradedSpace.IsGradedBilinear (@comp R x y z) := {
 add₁ := fun _f _g h => map_add ((R.comp x y z).H.e.flip h) ..
 smul₁ := fun _t _f h => map_smul ((R.comp x y z).H.e.flip h) ..
 add₂ := fun f _g _h => map_add ((R.comp x y z).H.e f) ..
 smul₂ := fun f _t _h => map_smul ((R.comp x y z).H.e f) ..
 hasDegree _i _j _a _b h k := (hasDegree_iff_mem ..).mpr ((R.comp x y z).H.deg
    ((hasDegree_iff_mem ..).mp h) ((hasDegree_iff_mem ..).mp k)) }

variable (R) in
def unit (x : R.Obj) : cohomologyGrading R x x := (R.homComplex x x).cl _ (R.unit_closed _)

lemma unit_degree (x : R.Obj) : (cohomologyGrading R x x).HasDegree 0 (unit R x) :=
  (hasDegree_iff_mem ..).mpr
  ((R.homComplex x x).cl_G _ R.unit_deg)

lemma chainComp_assoc (x : R.homComplex C' D) (y : R.homComplex B C') (z : R.homComplex A B) :
    chainComp (chainComp x y) z = chainComp x (chainComp y z) := (R.assoc' ..).symm

lemma comp_assoc (x : cohomologyGrading R C' D) (y : cohomologyGrading R B C')
    (z : cohomologyGrading R A B) :
    comp (comp x y) z = comp x (comp y z) := by
  obtain ⟨x, hx, rfl⟩ := (R.homComplex C' D).surj x
  obtain ⟨y, hy, rfl⟩ := (R.homComplex B C').surj y
  obtain ⟨z, hz, rfl⟩ := (R.homComplex A B).surj z
  exact Cochain.cl_congr _ (chainComp_assoc x y z)

lemma unit_comp (x : cohomologyGrading R A B) : comp (unit R B) x = x := by
  obtain ⟨x, hx, rfl⟩ := (R.homComplex A B).surj x
  exact Cochain.cl_congr _ (R.comp_id x)

lemma comp_unit (x : cohomologyGrading R A B) : comp x (unit R A) = x := by
  obtain ⟨x, hx, rfl⟩ := (R.homComplex A B).surj x
  exact Cochain.cl_congr _ (R.id_comp x)

structure ConeData {X Y Z : R.Obj} (f : R.homComplex X Y) (g : R.homComplex Y Z)
    (h : R.homComplex Z X) where
 first_degree : f ∈ (R.homComplex X Y).G 0
 second_degree : g ∈ (R.homComplex Y Z).G 0
 third_degree : h ∈ (R.homComplex Z X).G step
 first_closed : (R.homComplex X Y).d f = 0
 second_closed : (R.homComplex Y Z).d g = 0
 third_closed : (R.homComplex Z X).d h = 0
 inl : R.homComplex X Z
 snd : R.homComplex Z Y
 inl_degree : inl ∈ (R.homComplex X Z).G (-step)
 snd_degree : snd ∈ (R.homComplex Z Y).G 0
 d_snd : (R.homComplex Z Y).d snd = -chainComp f h
 d_inl : (R.homComplex X Z).d inl = chainComp g f
 inr_fst : chainComp h g = 0
 inl_fst : chainComp h inl = R.unit X
 inr_snd : chainComp snd g = R.unit Y
 inl_snd : chainComp snd inl = 0
 total : chainComp g snd + chainComp inl h = R.unit Z

structure GradedIso (d : Bidegree) (X Y : R.Obj) where
 hom : cohomologyGrading R X Y
 inv : cohomologyGrading R Y X
 hom_degree : (cohomologyGrading R X Y).HasDegree d hom
 inv_degree : (cohomologyGrading R Y X).HasDegree (-d) inv
 inv_hom : comp hom inv = unit R Y
 hom_inv : comp inv hom = unit R X

inductive Distinguished :
    Bidegree → Bidegree → Bidegree → {X Y Z : R.Obj} → cohomologyGrading R X Y →
      cohomologyGrading R Y Z → cohomologyGrading R Z X → Prop
  | cone {X Y Z : R.Obj} (f : R.homComplex X Y) (g : R.homComplex Y Z) (h : R.homComplex Z X) (B : ConeData f g h) :
      Distinguished 0 0 cohomologicalShift ((R.homComplex X Y).cl f B.first_closed) ((R.homComplex Y Z).cl g B.second_closed) ((R.homComplex Z X).cl h B.third_closed)
  | rotate {X Y Z : R.Obj} {a b j : Bidegree} {f : cohomologyGrading R X Y} {g : cohomologyGrading R Y Z} {h : cohomologyGrading R Z X} :
      Distinguished a b j f g h → Distinguished b j a g h f
  | transport {X Y Z x y z : R.Obj} {a b j u v w : Bidegree} (d : GradedIso u X x)
      (e : GradedIso v Y y) (t : GradedIso w Z z)
      {f : cohomologyGrading R X Y} {g : cohomologyGrading R Y Z} {h : cohomologyGrading R Z X} : Distinguished a b j f g h →
      Distinguished (v+a-u) (w+b-v) (u+j-w) (comp e.hom (comp f d.inv)) (comp t.hom (comp g e.inv)) (comp d.hom (comp h t.inv))
  | biproduct {X Y Z : R.Obj} (f : cohomologyGrading R X Z) (h : cohomologyGrading R Y Z) (p : cohomologyGrading R Z X) (q : cohomologyGrading R Z Y) :
      (cohomologyGrading R X Z).HasDegree 0 f → (cohomologyGrading R Y Z).HasDegree 0 h → (cohomologyGrading R Z X).HasDegree 0 p → (cohomologyGrading R Z Y).HasDegree 0 q →
      comp p f = unit R X → comp q f = 0 → comp p h = 0 → comp q h = unit R Y →
      comp f p + comp h q = unit R Z → Distinguished 0 0 cohomologicalShift f q 0

structure HasTriangles (R : DGCategory) : Prop where
 cone {X Y : R.Obj} (f : R.homComplex X Y) : f ∈ (R.homComplex X Y).G 0 → (R.homComplex X Y).d f = 0 →
    ∃ (Z : R.Obj) (g : R.homComplex Y Z) (h : R.homComplex Z X), Nonempty (ConeData f g h)
 zero : ∃ X, unit R X = 0
 biproduct (X Y : R.Obj) : ∃ (Z : R.Obj) (f : cohomologyGrading R X Z) (p : cohomologyGrading R Z X) (h : cohomologyGrading R Y Z)
    (q : cohomologyGrading R Z Y),
    (cohomologyGrading R X Z).HasDegree 0 f ∧ (cohomologyGrading R Z X).HasDegree 0 p ∧ (cohomologyGrading R Y Z).HasDegree 0 h ∧
      (cohomologyGrading R Z Y).HasDegree 0 q ∧ comp p f = unit R X ∧ comp q f = 0 ∧ comp p h = 0 ∧
      comp q h = unit R Y ∧ comp f p + comp h q = unit R Z
 shift (X : R.Obj) (d : Bidegree) : ∃ Y, Nonempty (GradedIso d X Y)

end

end OAI.CategoryTheory.DGCat.GradedTriangles

namespace OAI.CategoryTheory.DGCat.GradedTriangles

open OAI.Algebra.BigradedComplex Bigraded BigradedDG
noncomputable section

local infixl:70 " ⋆ " => chainComp
variable {R : DGCategory} {X Y Z W : R.Obj} {e : R.homComplex Y Z} {j : R.homComplex X Y}

abbrev parity (x : R.homComplex X Y) := (R.homComplex X Y).parity x

variable (W) in
abbrev pre (f : cohomologyGrading R X Y) :
    (cohomologyGrading R Y W).LinearHom (cohomologyGrading R X W) :=
  (compBilinear R ..).toIsBilinear.fixRight f

variable (W) in
abbrev post (f : cohomologyGrading R X Y) :
    (cohomologyGrading R W X).LinearHom (cohomologyGrading R W Y) :=
  (compBilinear R ..).toIsBilinear.fixLeft f

lemma post_apply (f : cohomologyGrading R X Y) (q : cohomologyGrading R W X) :
    post W f q = comp f q := rfl

lemma pre_apply (f : cohomologyGrading R X Y) (q : cohomologyGrading R Y W) :
    pre W f q = comp q f := rfl

lemma comp_closed (a : (R.homComplex Y Z).d e = 0) (u : (R.homComplex X Y).d j = 0) :
    (R.homComplex X Z).d (e ⋆ j) = 0 := (R.comp ..).deriv_closed a u

lemma class_eq_zero_iff {x : R.homComplex X Y} (p : (R.homComplex X Y).d x = 0) :
    (R.homComplex X Y).cl x p = 0 ↔ ∃ y, (R.homComplex X Y).d y = x := (R.homComplex X Y).cl_eq0 p

lemma parity_apply {x : R.homComplex X Y} {d} (h : x ∈ (R.homComplex X Y).G d) :
    parity x = sign ℂ d • x :=
  (R.homComplex X Y).parity_G h

lemma d_comp (x : R.homComplex X Y) (y : R.homComplex Y Z) :
    (R.homComplex X Z).d (y ⋆ x) = (R.homComplex Y Z).d y ⋆ x + parity y ⋆ (R.homComplex X Y).d x :=
      (R.comp ..).deriv ..

lemma parity_comp (x : R.homComplex X Y) (y : R.homComplex Y Z) :
    parity (y ⋆ x) = parity y ⋆ parity x :=
  (R.comp ..).parity_e ..

lemma d_parity (x : R.homComplex X Y) :
    (R.homComplex X Y).d (parity x) = - parity ((R.homComplex X Y).d x) := by
  rw [show parity ((R.homComplex X Y).d x) = _ from (R.homComplex X Y).parity_d x, neg_neg]

lemma comp_zero (f : cohomologyGrading R X Y) : comp f (0 : cohomologyGrading R W X) = 0 :=
  (compBilinear ..).zero₂ _

lemma zero_comp (f : cohomologyGrading R X Y) : comp (0 : cohomologyGrading R Y Z) f = 0 :=
  (compBilinear ..).zero₁ _

lemma unit_chainComp (k : R.homComplex X Y) : R.unit Y ⋆ k = k := R.comp_id _

lemma chainComp_unit (k : R.homComplex X Y) : k ⋆ R.unit X = k := R.id_comp _

lemma neg_chainComp (x : R.homComplex Y Z) (y : R.homComplex X Y) : -x ⋆ y = -(x ⋆ y) :=
  map_neg ((R.comp ..).e.flip y) _

lemma chainComp_neg (y : R.homComplex X Y) (x : R.homComplex W X) : y ⋆ -x = -(y ⋆ x) :=
  map_neg ((R.comp ..).e y) _

lemma add_chainComp (x x' : R.homComplex Y Z) (y : R.homComplex X Y) :
    (x + x') ⋆ y = x ⋆ y + x' ⋆ y :=
  map_add ((R.comp ..).e.flip y) _ _

lemma chainComp_add (y : R.homComplex X Y) (x x' : R.homComplex W X) :
    y ⋆ (x + x') = y ⋆ x + y ⋆ x' :=
  map_add ((R.comp ..).e y) _ _

lemma zero_chainComp (k : R.homComplex X Y) : (0 : R.homComplex Y Z) ⋆ k = 0 :=
  map_zero ((R.comp ..).e.flip k)

lemma chainComp_zero (k : R.homComplex X Y) : k ⋆ (0 : R.homComplex W X) = 0 :=
  map_zero ((R.comp ..).e k)

lemma sub_chainComp (x x' : R.homComplex Y Z) (y : R.homComplex X Y) :
    (x - x') ⋆ y = x ⋆ y - x' ⋆ y :=
  map_sub ((R.comp ..).e.flip y) _ _

lemma chainComp_sub (y : R.homComplex X Y) (x x' : R.homComplex W X) :
    y ⋆ (x - x') = y ⋆ x - y ⋆ x' :=
  map_sub ((R.comp ..).e y) _ _

namespace ConeData
variable {f : R.homComplex X Y} {g : R.homComplex Y Z} {h : R.homComplex Z X} (B : ConeData f g h)
set_option quotPrecheck false
local notation "F" => (R.homComplex X Y).cl f B.first_closed
local notation "G" => (R.homComplex Y Z).cl g B.second_closed
local notation "J" => (R.homComplex Z X).cl h B.third_closed
include B
lemma first_comp_second : comp G F = 0 :=
  (class_eq_zero_iff (comp_closed B.second_closed B.first_closed)).mpr ⟨B.inl, B.d_inl⟩

lemma second_comp_third : comp J G = 0 :=
  (class_eq_zero_iff (comp_closed B.third_closed B.second_closed)).mpr
    ⟨0, by rw [map_zero, B.inr_fst]⟩

lemma third_comp_first : comp F J = 0 :=
  (class_eq_zero_iff (comp_closed B.first_closed B.third_closed)).mpr
    ⟨-B.snd, by rw [map_neg, B.d_snd, neg_neg]⟩

lemma parity_inl : parity B.inl = - B.inl := by
  rw [parity_apply B.inl_degree, sign_neg, sign_step, neg_one_smul]

lemma parity_third : parity h = - h := by
  rw [parity_apply B.third_degree, sign_step, neg_one_smul]

lemma parity_snd : parity B.snd = B.snd := by
  rw [parity_apply B.snd_degree, sign_zero, one_smul]

lemma parity_second : parity g = g := by
  rw [parity_apply B.second_degree, sign_zero, one_smul]

lemma parity_first : parity f = f := by
  rw [parity_apply B.first_degree, sign_zero, one_smul]

lemma post_fg : GradedSpace.Exact (post W F) (post W G) := by
  refine .mk (fun x => ?_) (fun u => ?_)
  · erw [post_apply, post_apply, ← comp_assoc .., B.first_comp_second, zero_comp]
  obtain ⟨x, z, rfl⟩ := (R.homComplex W Y).surj u
  intro q
  obtain ⟨w, hw⟩ := (class_eq_zero_iff (comp_closed B.second_closed z)).mp q
  let y := h ⋆ w
  have hy : (R.homComplex W X).d y = 0 := by
    dsimp only [y]; rw [d_comp, B.third_closed, B.parity_third, hw,
      zero_chainComp, zero_add, neg_chainComp, ←chainComp_assoc, B.inr_fst, zero_chainComp, neg_zero]
  refine ⟨(R.homComplex W X).cl y hy, (R.homComplex W Y).cl_eq ..|>.mpr (show f ⋆ y-x ∈
        (R.homComplex W Y).cx.totalBoundaries from ?_)⟩
  use -(B.snd ⋆ w)
  change (R.homComplex W Y).d (-(B.snd ⋆ w)) = f ⋆ y-x
  rw [map_neg, d_comp, B.d_snd, B.parity_snd, hw, neg_chainComp, chainComp_assoc,
      ←chainComp_assoc B.snd,
    B.inr_snd, unit_chainComp]
  dsimp only [y]
  abel

lemma post_gh : GradedSpace.Exact (post W G) (post W J) := by
  refine .mk (fun x => ?_) (fun y => ?_)
  · erw [post_apply, post_apply, ← comp_assoc .., B.second_comp_third, zero_comp]
  obtain ⟨z, hz, rfl⟩ := (R.homComplex W Z).surj y
  intro q
  obtain ⟨w, e⟩ := (class_eq_zero_iff (comp_closed B.third_closed hz)).mp q
  let x := B.snd ⋆ z + f ⋆ w
  have hx : (R.homComplex W Y).d x = 0 := by
    rw [show x = _ from rfl, map_add, d_comp, d_comp, e, B.first_closed, hz,
      B.d_snd, B.parity_first, neg_chainComp, chainComp_assoc, chainComp_zero, add_zero,
      zero_chainComp, zero_add, neg_add_cancel]
  refine ⟨(R.homComplex W Y).cl x hx, (R.homComplex W Z).cl_eq ..|>.mpr (show g ⋆ x-z ∈
        (R.homComplex W Z).cx.totalBoundaries from ?_)⟩
  have v := congrArg (fun u : R.homComplex Z Z => u ⋆ z) B.total
  change (g ⋆ B.snd+B.inl ⋆ h) ⋆ z = R.unit _ ⋆ z at v
  rw [add_chainComp, unit_chainComp] at v
  use B.inl ⋆ w
  change (R.homComplex W Z).d (B.inl ⋆ w) = g ⋆ x-z
  rw [d_comp, B.d_inl, B.parity_inl, e, neg_chainComp, ←chainComp_assoc B.inl]
  dsimp only [x]
  rw [chainComp_add, ←chainComp_assoc g, ←chainComp_assoc g]

  nth_rw 3 [←v]
  abel

lemma post_hf : GradedSpace.Exact (post W J) (post W F) := by
  refine .mk (fun x => ?_) (fun y => ?_)
  · erw [post_apply, post_apply, ← comp_assoc .., B.third_comp_first, zero_comp]
  obtain ⟨x, z, rfl⟩ := (R.homComplex W X).surj y
  intro q
  obtain ⟨y, e⟩ := (class_eq_zero_iff (comp_closed B.first_closed z)).mp q
  let w := B.inl ⋆ x-g ⋆ y
  have hw : (R.homComplex W Z).d w = 0 := by
    rw [show w = _ from rfl, map_sub, d_comp, d_comp, B.d_inl, e, z, B.second_closed,
      chainComp_zero, add_zero, zero_chainComp, zero_add, B.parity_second, chainComp_assoc, sub_self]
  refine ⟨(R.homComplex W Z).cl w hw, Cochain.cl_congr (R.homComplex W X) (show h ⋆ w = x from ?_)⟩
  dsimp only [w]
  rw [chainComp_sub, ←chainComp_assoc, B.inl_fst, ←chainComp_assoc, B.inr_fst, zero_chainComp,
      sub_zero, unit_chainComp]

lemma pre_fh : GradedSpace.Exact (pre W F) (pre W J) := by
  refine .mk (fun x => ?_) (fun y => ?_)
  · erw [pre_apply, pre_apply, comp_assoc .., B.third_comp_first, comp_zero]
  obtain ⟨x, z, rfl⟩ := (R.homComplex X W).surj y
  intro q
  obtain ⟨w, e⟩ := (class_eq_zero_iff (comp_closed z B.third_closed)).mp q
  let y := -(parity w ⋆ g)
  have hy : (R.homComplex Y W).d y = 0 := by
    dsimp only [y]; rw [map_neg, d_comp, d_parity, e, B.second_closed, chainComp_zero, add_zero,
      show parity (x ⋆ h) = parity x ⋆ parity h from parity_comp .., show parity h =
        _ from B.parity_third, chainComp_neg, neg_neg,
      chainComp_assoc, B.inr_fst, chainComp_zero, neg_zero]
  refine ⟨(R.homComplex Y W).cl y hy, (R.homComplex X W).cl_eq ..|>.mpr (show y ⋆ f-x ∈
        (R.homComplex X W).cx.totalBoundaries from ?_)⟩
  use -(w ⋆ B.inl)
  change (R.homComplex X W).d (-(w ⋆ B.inl)) = y ⋆ f - x
  rw [map_neg, d_comp, e, B.d_inl, chainComp_assoc x, B.inl_fst, chainComp_unit,
    ←chainComp_assoc _ g]
  dsimp only [y]; rw [neg_chainComp]
  abel

lemma pre_hg : GradedSpace.Exact (pre W J) (pre W G) := by
  refine .mk (fun x => ?_) (fun y => ?_)
  · erw [pre_apply, pre_apply, comp_assoc .., B.second_comp_third, comp_zero]
  obtain ⟨z, hz, rfl⟩ := (R.homComplex Z W).surj y
  intro q
  obtain ⟨w, e⟩ := (class_eq_zero_iff (comp_closed hz B.second_closed)).mp q
  let x := z ⋆ B.inl + parity w ⋆ f
  have hx : (R.homComplex X W).d x = 0 := by
    dsimp only [x]
    rw [map_add, d_comp, d_comp, hz, B.first_closed, B.d_inl, d_parity, e,
      show parity (z ⋆ g) = parity z ⋆ parity g from parity_comp .., show parity g =
        _ from B.parity_second,
      neg_chainComp, chainComp_zero, zero_chainComp, add_zero, zero_add,
      chainComp_assoc (parity z), add_neg_cancel]
  refine ⟨(R.homComplex X W).cl x hx, (R.homComplex Z W).cl_eq ..|>.mpr (show x ⋆ h-z ∈
        (R.homComplex Z W).cx.totalBoundaries from ?_)⟩
  use -(w ⋆ B.snd)
  have v := congrArg (fun u : R.homComplex Z Z => z ⋆ u) B.total
  change z ⋆ (g ⋆ B.snd+B.inl ⋆ h) = z ⋆ R.unit _ at v
  rw [chainComp_add, chainComp_unit, ←chainComp_assoc z g, ←chainComp_assoc z] at v
  change (R.homComplex Z W).d (-(w ⋆ B.snd)) = x ⋆ h-z
  rw [map_neg, d_comp, e, B.d_snd, chainComp_neg]
  dsimp only [x]
  rw [add_chainComp, ←chainComp_assoc (parity w) f]
  nth_rw 3 [← v]
  abel

lemma pre_gf : GradedSpace.Exact (pre W G) (pre W F) := by
  refine .mk (fun x => ?_) (fun z => ?_)
  · erw [pre_apply, pre_apply, comp_assoc .., B.first_comp_second, comp_zero]
  obtain ⟨y, hy, rfl⟩ := (R.homComplex Y W).surj z
  intro q
  obtain ⟨w, e⟩ := (class_eq_zero_iff (comp_closed hy B.first_closed)).mp q
  let z := y ⋆ B.snd - parity w ⋆ h
  have hz : (R.homComplex Z W).d z = 0 := by
    dsimp only [z]
    rw [map_sub, d_comp, d_comp, hy, B.third_closed, B.d_snd,
      d_parity, e, show parity (y ⋆ f) = parity y ⋆ parity f from parity_comp .., show parity f = _ from B.parity_first,
      zero_chainComp, chainComp_zero, zero_add, add_zero, chainComp_neg, neg_chainComp,
      chainComp_assoc, sub_self]
  refine ⟨(R.homComplex Z W).cl z hz, Cochain.cl_congr (R.homComplex Y W) (show z ⋆ g = y from ?_)⟩
  dsimp only [z]
  rw [sub_chainComp, chainComp_assoc, B.inr_snd, chainComp_assoc, B.inr_fst, chainComp_zero,
      sub_zero, chainComp_unit]

end ConeData

end

end OAI.CategoryTheory.DGCat.GradedTriangles

namespace OAI.CategoryTheory.DGCat.GradedTriangles

open OAI.Algebra.BigradedComplex Bigraded BigradedDG
noncomputable section
section
variable {R : DGCategory} {X Y Z W x y z : R.Obj}
variable {i : Bidegree} {f : R.homComplex X Y}

lemma class_degree (b : (R.homComplex X Y).d f = 0) (z : f ∈ (R.homComplex X Y).G i) :
    (cohomologyGrading R X Y).HasDegree i ((R.homComplex X Y).cl f b) :=
  (hasDegree_iff_mem ..).mpr ((R.homComplex X Y).cl_G b z)

lemma Distinguished.degrees {a b α} {f : cohomologyGrading R X Y} {g : cohomologyGrading R Y Z}
    {h : cohomologyGrading R Z X}
    (d : Distinguished a b α f g h) : a+b+α = cohomologicalShift ∧
      (cohomologyGrading R X Y).HasDegree a f ∧ (cohomologyGrading R Y Z).HasDegree b g ∧
      (cohomologyGrading R Z X).HasDegree α h := by
  induction d with
  | cone f g h B =>
    exact ⟨by simp, class_degree _ B.first_degree, class_degree _ B.second_degree, class_degree _ B.third_degree⟩
  | rotate _ ih => exact ⟨by rw [←ih.1]; abel, ih.2.2.1, ih.2.2.2, ih.2.1⟩
  | biproduct f h p q d e l r => exact ⟨by simp,d, r, GradedSpace.hasDegree_zero ..⟩
  | transport u v w d ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [←ih.1]; abel
    · convert! (compBilinear ..).hasDegree v.hom_degree ((compBilinear ..).hasDegree ih.2.1 u.inv_degree) using 1; abel
    · convert! (compBilinear ..).hasDegree w.hom_degree ((compBilinear ..).hasDegree ih.2.2.1 v.inv_degree) using 1; abel
    · convert! (compBilinear ..).hasDegree u.hom_degree ((compBilinear ..).hasDegree ih.2.2.2 w.inv_degree) using 1; abel

section
variable {a b α i j k : Bidegree}
variable {f : cohomologyGrading R X Y} {u : GradedIso i X x} {v : GradedIso j Y y}
  {w : GradedIso k Z z}

lemma conj_pre_eq (u : GradedIso i X x) (v : GradedIso j Y y) (f : cohomologyGrading R X Y)
    (g : cohomologyGrading R Y W) :
    comp (comp g v.inv) (comp v.hom (comp f u.inv)) = comp (comp g f) u.inv := by
  simp only [comp_assoc]
  rw [← comp_assoc v.inv v.hom, v.hom_inv, unit_comp]

lemma conj_post_eq (u : GradedIso i X x) (v : GradedIso j Y y) (f : cohomologyGrading R X Y)
    (g : cohomologyGrading R W X) :
    comp (comp v.hom (comp f u.inv)) (comp u.hom g) = comp v.hom (comp f g) := by
  rw [comp_assoc .., comp_assoc .., ← comp_assoc _ u.hom g, u.hom_inv, unit_comp]

lemma pre_conj {g : cohomologyGrading R Z X} (l : GradedSpace.Exact (pre W f) (pre W g)) :
    GradedSpace.Exact (pre W (comp v.hom (comp f u.inv))) (pre W (comp u.hom (comp g w.inv))) := by

  apply GradedSpace.Exact.transfer l (pre W v.inv) (pre W u.inv) (pre W w.inv)
  · intro x; exact (conj_pre_eq u v ..).symm
  · intro x; exact (conj_pre_eq w u ..).symm
  · intro x; exact ⟨comp x v.hom, by rw [pre_apply, comp_assoc, v.inv_hom, comp_unit]⟩
  · intro x; exact ⟨comp x u.hom, by rw [pre_apply, comp_assoc, u.inv_hom, comp_unit]⟩
  · intro x y e
    have q := congrArg (fun t => pre W w.hom t) e
    rwa [pre_apply, pre_apply, pre_apply, pre_apply, comp_assoc, comp_assoc, w.hom_inv, comp_unit,
        comp_unit] at q

lemma post_conj {g : cohomologyGrading R Y Z} (l : GradedSpace.Exact (post W f) (post W g)) :
    GradedSpace.Exact (post W (comp v.hom (comp f u.inv)))
      (post W (comp w.hom (comp g v.inv))) := by
  apply GradedSpace.Exact.transfer l (post W u.hom) (post W v.hom) (post W w.hom)
  · intro x; exact (conj_post_eq u v ..).symm
  · intro x; exact (conj_post_eq v w ..).symm
  · intro x; exact ⟨comp u.inv x, by rw [post_apply, ← comp_assoc, u.inv_hom, unit_comp]⟩
  · intro x; exact ⟨comp v.inv x, by rw [post_apply, ← comp_assoc, v.inv_hom, unit_comp]⟩
  · intro x y e
    have q := congrArg (fun t => post W w.inv t) e
    rwa [post_apply, post_apply, post_apply, post_apply, ← comp_assoc, ← comp_assoc, w.hom_inv,
        unit_comp, unit_comp] at q

end

section BP
variable (W)
variable (f : cohomologyGrading R X Z) (h : cohomologyGrading R Y Z) (p : cohomologyGrading R Z X)
  (q : cohomologyGrading R Z Y)
  (pp : comp p f = (unit R X)) (qh : comp q h = (unit R Y)) (qf : comp q f = 0)
  (sum : comp f p + comp h q = (unit R Z))
include qf pp qh sum
lemma exact_pre_biproduct :
    GradedSpace.ExactCycle (pre W f) (pre W (0 : cohomologyGrading R Y X)) (pre W q) := by

  refine ⟨?_, ?_, ?_⟩
  · intro x; simp only [pre_apply, comp_zero, true_iff]
    exact ⟨comp x p, by rw [comp_assoc, pp, comp_unit]⟩
  · intro y
    constructor
    · intro e
      have hy : y = 0 := by
        rw [pre_apply] at e
        calc y = comp y (comp q h) := by rw [qh,comp_unit]
             _ = _ := by rw [← comp_assoc,e,zero_comp]
      refine ⟨0, by rw [pre_apply, hy, zero_comp]⟩
    · rintro ⟨x, rfl⟩; rw [pre_apply, pre_apply, comp_zero, zero_comp]
  refine .mk (fun y => ?_) (fun y e => ?_)
  · rw [pre_apply, pre_apply, comp_assoc, qf, comp_zero]
  rw [pre_apply] at e
  suffices l : y = comp y (unit R Z) by
    conv_lhs at l => skip
    rw [←sum, (compBilinear ..).add₂, ←comp_assoc, ←comp_assoc, e, zero_comp, zero_add] at l
    exact ⟨comp y h, l.symm⟩
  rw [comp_unit]

lemma exact_post_biproduct :
    GradedSpace.ExactCycle (post W f) (post W q) (post W (0 : cohomologyGrading R Y X)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine .mk (fun y => ?_) (fun y e => ?_)
    · rw [post_apply, post_apply, ←comp_assoc, qf, zero_comp]
    have l : y = comp (unit R Z) y := (unit_comp y).symm
    rw [post_apply] at e
    rw [←sum, (compBilinear ..).add₁, comp_assoc, comp_assoc, e, comp_zero, add_zero] at l
    exact ⟨comp p y, l.symm⟩
  · intro x; simp only [post_apply, zero_comp, true_iff]
    exact ⟨comp h x, by rw [←comp_assoc, qh, unit_comp]⟩
  intro y
  constructor
  · intro e
    have v : y = 0 := by
      rw [post_apply] at e
      calc y = comp (comp p f) y := by rw [pp,unit_comp]
           _ = _ := by rw [comp_assoc,e,comp_zero]
    exact ⟨0, by rw [post_apply, v, zero_comp]⟩
  rintro ⟨x, rfl⟩; rw [post_apply, post_apply, zero_comp, comp_zero]

end BP

variable {a b α : Bidegree} {f : cohomologyGrading R X Y} {g : cohomologyGrading R Y Z}
  {h : cohomologyGrading R Z X}

lemma Distinguished.exact_post (d : Distinguished a b α f g h) :
    GradedSpace.ExactCycle (GradedTriangles.post W f) (GradedTriangles.post W g)
      (GradedTriangles.post W h) := by
  induction d with
  | cone f g h B => exact ⟨B.post_fg, B.post_gh, B.post_hf⟩
  | biproduct f h p q _ _ _ _ pf qf _ qh e => exact exact_post_biproduct W f h p q pf qh qf e
  | rotate _ ih => exact ih.rotate
  | transport u v w _ ih => exact ⟨post_conj ih.exact₁₂, post_conj ih.exact₂₃, post_conj ih.exact₃₁⟩

lemma Distinguished.exact_pre (d : Distinguished a b α f g h) :
    GradedSpace.ExactCycle (GradedTriangles.pre W f) (GradedTriangles.pre W h)
      (GradedTriangles.pre W g) := by
  induction d with
  | cone f g h B => exact ⟨B.pre_fh, B.pre_hg, B.pre_gf⟩
  | biproduct f h p q _ _ _ _ pf qf _ qh e => exact exact_pre_biproduct W f h p q pf qh qf e
  | rotate _ ih => exact ih.rotate.rotate
  | transport u v w _ ih => exact ⟨pre_conj ih.exact₁₂, pre_conj ih.exact₂₃, pre_conj ih.exact₃₁⟩

end

variable {R : DGCategory} {X Y Z : R.Obj} (d : HasTriangles R)

include d in
lemma complete_triangle_zero (f : cohomologyGrading R X Y)
    (h : (cohomologyGrading R X Y).HasDegree 0 f) :
    ∃ (Z : R.Obj) (g : cohomologyGrading R Y Z) (k : cohomologyGrading R Z X),
      Distinguished 0 0 cohomologicalShift f g k := by
  obtain ⟨x, a, b, rfl⟩ := Cochain.surj_G (R.homComplex X Y) ((hasDegree_iff_mem ..).mp h)
  obtain ⟨Z, g, t, ⟨B⟩⟩ := d.cone x a b
  exact ⟨_, _, _, Distinguished.cone _ _ _ B⟩

def GradedIso.symm {i} (a : GradedIso i X Y) : GradedIso (-i) Y X where
 hom := a.inv
 inv := a.hom
 hom_degree := a.inv_degree
 inv_degree := by simpa using a.hom_degree
 inv_hom := a.hom_inv
 hom_inv := a.inv_hom

def reflIso (X : R.Obj) : GradedIso 0 X X where
 hom := unit R X
 inv := unit R X
 inv_hom := unit_comp _
 hom_inv := unit_comp _
 hom_degree := unit_degree X
 inv_degree := by simpa using unit_degree X

include d in
lemma complete_triangle {a b u : Bidegree} (e : a+b+u = cohomologicalShift)
    (f : cohomologyGrading R X Y) (hf : (cohomologyGrading R X Y).HasDegree a f) :
    ∃ Z : R.Obj, ∃ g : cohomologyGrading R Y Z, ∃ k : cohomologyGrading R Z X,
      Distinguished a b u f g k := by
  obtain ⟨X', ⟨S⟩⟩ := d.shift X a
  let v := comp f S.inv
  have hd : (cohomologyGrading R X' Y).HasDegree 0 v := by simpa using (compBilinear ..).hasDegree hf S.inv_degree
  obtain ⟨Z, g, k, h⟩ := complete_triangle_zero d v hd
  obtain ⟨Z', ⟨T⟩⟩ := d.shift Z b
  have hh := h.transport S.symm (reflIso Y) T
  rw [show (reflIso Y).hom = unit R Y from rfl, unit_comp] at hh
  change Distinguished (0+0-(-a)) (b+0-0) (-a+cohomologicalShift-b)
      (comp v S.hom) (comp T.hom (comp g _)) (comp _ (comp k T.inv)) at hh
  have eq : comp v S.hom = f := by rw [show v = comp f S.inv from rfl, comp_assoc,S.hom_inv,comp_unit]
  rw [eq,show 0+0-(-a)=a by simp,show b+0-0=b by simp,
    show -a+cohomologicalShift-b=u by rw [←e]; abel] at hh
  exact ⟨_, _, _, hh⟩

def cohomologyCategory (R : DGCategory) (d : HasTriangles R) : TriangleCategory where
  Obj := R.Obj
  hom := cohomologyGrading R
  ident := unit R
  comp := comp
  IsDistinguished := Distinguished
  comp_graded := compBilinear R
  hasDegree_ident _ := unit_degree _
  ident_comp := unit_comp
  comp_ident := comp_unit
  comp_assoc := comp_assoc
  triangle_degrees _ _ _ _ _ _ _ _ _ := Distinguished.degrees
  rotate _ _ _ _ _ _ _ _ _ := Distinguished.rotate
  exact_precomp _ _ _ _ _ _ _ _ _ _ z := z.exact_pre
  exact_postcomp _ _ _ _ _ _ _ _ _ _ z := z.exact_post
  exists_zero := d.zero
  exists_triangle _ _ _ e _ _ f hf := complete_triangle d e f hf
  exists_biproduct x y := by
    obtain ⟨z, f, p, h, q, a, b, j, k, pf, qf, ph, qh, sum⟩ := d.biproduct x y
    exact ⟨z, f, h, p, q, Distinguished.biproduct f h p q a j b k pf qf ph qh sum, b, j, pf, ph, qf,
        qh, sum⟩
  exists_shift x a := by
    obtain ⟨y, ⟨v⟩⟩ := d.shift x a
    exact ⟨y, v.hom, v.inv, v.hom_degree, v.inv_degree, v.hom_inv, v.inv_hom⟩

end

end OAI.CategoryTheory.DGCat.GradedTriangles

namespace OAI.CategoryTheory.DGCat.GradedTriangles

open OAI.Algebra.BigradedComplex Bigraded Bigraded.TriangleCategory BigradedDG
noncomputable section

universe u
variable {R S T : DGCategory} (F : DGFunctor R S)
    {X Y Z W : R.Obj} {f : R.homComplex X Y} {g : R.homComplex Y Z} {h : R.homComplex Z X}

def mapCohomology : (cohomologyGrading R X Y).LinearHom (cohomologyGrading S (F.obj X) (F.obj Y)) :=
  (mapH (F.map X Y)).map

lemma mapCohomology_degree : GradedSpace.IsHomogeneous 0 (mapCohomology F (X := X) (Y := Y)) := by
  intro i x e
  rw [zero_add]
  exact (hasDegree_iff_mem ..).mpr ((mapH _).preservesDegree ((hasDegree_iff_mem ..).mp e))

lemma mapCohomology_comp (x : cohomologyGrading R X Y) (y : cohomologyGrading R Y Z) :
    mapCohomology F (comp y x) = comp (mapCohomology F y) (mapCohomology F x) := by
  obtain ⟨x, h, rfl⟩ := Cochain.surj _ x
  obtain ⟨y, e, rfl⟩ := Cochain.surj _ y
  exact Cochain.cl_congr _ (F.map_comp y x)

lemma mapCohomology_unit (X : R.Obj) : mapCohomology F (unit R X) = unit S (F.obj X) :=
  Cochain.cl_congr _ (F.map_unit X)

def mapConeData (B : ConeData f g h) : ConeData (F.map _ _ f) (F.map _ _ g) (F.map _ _ h) where
 first_degree := (F.map _ _).preservesDegree B.first_degree
 second_degree := (F.map _ _).preservesDegree B.second_degree
 third_degree := (F.map _ _).preservesDegree B.third_degree
 first_closed := map_closed _ B.first_closed
 second_closed := map_closed _ B.second_closed
 third_closed := map_closed _ B.third_closed
 inl := F.map _ _ B.inl
 snd := F.map _ _ B.snd
 inl_degree := (F.map _ _).preservesDegree B.inl_degree
 snd_degree := (F.map _ _).preservesDegree B.snd_degree
 inr_fst := by change (S.comp ..).e _ _ = _; rw [← F.map_comp]; change F.map _ _ (chainComp h g)= _; rw [B.inr_fst]; exact CochainMap.map_zero _
 inl_fst := by change (S.comp ..).e _ _ = _; rw [← F.map_comp]; change F.map _ _ (chainComp h B.inl) = _; rw [B.inl_fst, F.map_unit X]
 inr_snd := by change (S.comp ..).e _ _ = _; rw [← F.map_comp]; change F.map _ _ (chainComp B.snd g) = _; rw [B.inr_snd, F.map_unit Y]
 inl_snd := by change (S.comp ..).e _ _ = _; rw [← F.map_comp]; change F.map _ _ (chainComp B.snd B.inl)= _; rw [B.inl_snd]; exact CochainMap.map_zero _
 total := by
   change (S.comp ..).e _ _ + (S.comp ..).e _ _ = _
   rw [← F.map_comp, ← F.map_comp]
   change F.map _ _ (chainComp g B.snd)+F.map _ _ (chainComp B.inl h) = _; rw [← CochainMap.map_add, B.total, F.map_unit]
 d_snd := by
   change (S.homComplex _ _).cx.d _ = - ((S.comp ..).e _ _)
   rw [← F.map_comp, ← CochainMap.commute_d]; rw [← Cochain.d, B.d_snd, CochainMap.map_neg]
 d_inl := by
   change (S.homComplex _ _).cx.d _ = (S.comp ..).e _ _
   rw [← F.map_comp, ← CochainMap.commute_d]; rw [← Cochain.d, B.d_inl]

def mapGradedIso {i} (d : GradedIso i X Y) : GradedIso i (F.obj X) (F.obj Y) where
 hom := mapCohomology F d.hom
 inv := mapCohomology F d.inv
 hom_degree := (mapCohomology_degree F).hasDegree_apply_of_zero d.hom_degree
 inv_degree := (mapCohomology_degree F).hasDegree_apply_of_zero d.inv_degree
 inv_hom := by rw [←mapCohomology_comp,d.inv_hom,mapCohomology_unit]
 hom_inv := by rw [←mapCohomology_comp,d.hom_inv,mapCohomology_unit]

theorem map_distinguished {i j k} {f : cohomologyGrading R X Y} {g : cohomologyGrading R Y Z}
    {h : cohomologyGrading R Z X} (d : Distinguished i j k f g h) :
    Distinguished i j k (mapCohomology F f) (mapCohomology F g) (mapCohomology F h) := by
  induction d with
  | rotate _ ih => exact ih.rotate
  | cone f g h b => exact .cone _ _ _ (mapConeData F b)
  | transport a b u _ ih => rw [mapCohomology_comp, mapCohomology_comp, mapCohomology_comp, mapCohomology_comp, mapCohomology_comp, mapCohomology_comp]; exact Distinguished.transport (mapGradedIso F a) (mapGradedIso F b) (mapGradedIso F u) ih
  | biproduct f h p q df dh dp dq pf qf ph qh sum =>
    rw [map_zero]
    refine Distinguished.biproduct _ _ _ _ ((mapCohomology_degree F).hasDegree_apply_of_zero df)
      ((mapCohomology_degree F).hasDegree_apply_of_zero dh)
      ((mapCohomology_degree F).hasDegree_apply_of_zero dp)
      ((mapCohomology_degree F).hasDegree_apply_of_zero dq) ?_ ?_ ?_ ?_ ?_
    · rw [←mapCohomology_comp, pf, mapCohomology_unit]
    · rw [←mapCohomology_comp, qf, map_zero]
    · rw [←mapCohomology_comp, ph, map_zero]
    · rw [←mapCohomology_comp, qh, mapCohomology_unit]
    rw [←mapCohomology_comp, ←mapCohomology_comp, ←map_add, sum, mapCohomology_unit]

def inducedFunctor (p : HasTriangles R) (q : HasTriangles S) :
    TriangleCategory.ExactFunctor (cohomologyCategory R p) (cohomologyCategory S q) where
 obj := F.obj
 map _ _ := mapCohomology F
 map_degree_zero _ _ := mapCohomology_degree F
 map_ident := mapCohomology_unit F
 map_comp g f := mapCohomology_comp F f g
 map_triangle _ _ _ _ _ _ _ _ _ := map_distinguished F

end

end OAI.CategoryTheory.DGCat.GradedTriangles
