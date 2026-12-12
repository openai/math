import OAI.CategoryTheory.BigradedDG.BarAugmentation
import OAI.CategoryTheory.BigradedDG.Bimodule

/-!
The strict coend is the cokernel of the first bar boundary. For a flat right module its augmentation
from the bar is a quasi-isomorphism.
-/

namespace OAI.CategoryTheory.BigradedDG.StrictCoend

open OAI.Algebra.BigradedComplex
noncomputable section

variable {X Y Z : Cochain} (f : Hom X Y)

namespace Cokernel

abbrev W := LinearMap.range f.map

abbrev U := Y ⧸ W f

lemma range_graded (u) : W f ≤ (W f).comap (Y.cx.proj u) := by
    rintro y ⟨x, rfl⟩
    induction x using X.cx.toGrading.induction with
    | A x y hx hy => exact map_add f.map x y ▸ ((W f).comap (Y.cx.proj u)).add_mem hx hy
    | H i x hx =>
       change Y.cx.proj u (f.map x) ∈ W f
       by_cases t : u = i
       · subst i; rw [Y.cx.mem_component.mp (f.preservesDegree hx)]; exact ⟨x, rfl⟩
       rw [Y.cx.proj_eq_zero_of_ne t (f.preservesDegree hx)]; exact (W f).zero_mem

lemma differential : W f ≤ (W f).comap Y.d := by
    rintro y ⟨x, rfl⟩
    exact ⟨X.d x, f.comm x⟩

def levels : Grading ℂ (U f) where
 proj i := (W f).mapQ _ _ (range_graded f i)
 proj_idempotent i x := by
    obtain ⟨y, rfl⟩ := (W f).mkQ_surjective x
    exact congrArg ((W f).mkQ) (Y.cx.proj_idempotent i y)
 proj_orthogonal i j x h := by
    obtain ⟨y, rfl⟩ := (W f).mkQ_surjective x
    exact (congrArg ((W f).mkQ) (Y.cx.proj_orthogonal i j y h)).trans (map_zero _)
 spans p g h x := by
    obtain ⟨y, rfl⟩ := (W f).mkQ_surjective x
    induction y using Y.cx.toGrading.induction with
    | A => rw [map_add]; exact g ‹_› ‹_›
    | H i y hy => exact h i _ (congrArg ((W f).mkQ) (Y.cx.mem_component.mp hy))

def cx : Complex ℂ (U f) where
 toGrading := levels f
 d := (W f).mapQ _ _ (differential f)
 d_sq x := by
    obtain ⟨y, rfl⟩ := (W f).mkQ_surjective x
    exact (congrArg ((W f).mkQ) (Y.cx.d_sq y)).trans (map_zero _)
 d_mem := by
    rintro i x h
    obtain ⟨y, rfl⟩ := (W f).mkQ_surjective x
    have e : (W f).mkQ (Y.cx.proj i y) = _ := (levels f).mem_component.mp h
    rw [← e]
    change (W f).mkQ (Y.cx.d (Y.cx.proj i y)) ∈ _
    apply (levels f).mem_component.mpr
    exact congrArg ((W f).mkQ) (Y.cx.mem_component.mp
        (Y.cx.d_mem (Y.cx.mem_component.mpr (Y.cx.proj_idempotent i y))))

def cokernel := Cochain.bundle (cx f)

def projection : Hom Y (cokernel f) where
 map := (W f).mkQ
 comm _ := rfl
 preservesDegree _i _x h := (levels f).mem_component.mpr (congrArg ((W f).mkQ) (Y.cx.mem_component.mp h))

lemma projection_apply_map (x) : projection f (f x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩

lemma surj : Function.Surjective (projection f) := (W f).mkQ_surjective

end Cokernel

namespace Construction
open Cokernel
variable (M : BarData)

abbrev coend : Cochain := cokernel (M.faceSum 0)

abbrev put : Hom (M.layer 0) (coend M) := projection (M.faceSum 0)

def onto : CoendPair M (coend M) where
 p a := (M.pair0 a).post (put M)
 is_balanced := by
    intro a c z x y
    simp only [Pairing.e_post]
    apply sub_eq_zero.mp
    rw [← CochainMap.map_sub, ← M.balance_face]; exact Cokernel.projection_apply_map _ _

variable {E : Type} [AddCommGroup E] [Module ℂ E]
  (b : ∀ a, M.R.C a →ₗ[ℂ] M.L.C a →ₗ[ℂ] E)
  (p : Balanced M b)

def raw : M.layer 0 →ₗ[ℂ] E :=
  Coprod.casesL (A := fun a => tensor (M.R.C a) (M.L.C a)) fun a => Tensor.linear (b a)

lemma raw_pair (a x y) : raw M b ((M.pair0 a).e x y) = b a x y := by
    unfold raw; apply Coprod.casesL_put

include p in
lemma annihilate_relations : W (M.faceSum 0) ≤ LinearMap.ker (raw M b) := by
    rintro _ ⟨k, rfl⟩
    change raw M b (M.faceSum 0 k) = 0
    induction k using M.layer_induction with
    | _zero => simp
    | _add => simp [*]
    | _box c x y =>
       induction y using M.L.cons_induction with
       | _zero => simp
       | _add => simp [*]
       | _cons f g t =>
         change raw M b (M.faceSum 0 (M.triple x g t)) = 0
         erw [M.balance_face, map_sub, raw_pair, raw_pair, p x _ _, sub_self]

def lift : coend M →ₗ[ℂ] E := (W (M.faceSum 0)).liftQ (raw M b) (annihilate_relations M b p)

lemma equation (a x y) : lift M b p (((onto M).p a).e x y) = b a x y := raw_pair M b a x y

theorem universal : (onto M).Universal := by
    intro E _ _ b h
    use lift M b h
    refine ⟨equation M b h, ?_⟩
    intro l u
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := Cokernel.surj (M.faceSum 0) x
    induction y using M.layer_induction with
    | _zero => simp
    | _add => simp [*]
    | _box c x y => exact (u _ _ _).trans (equation M b h c x y).symm

lemma induction' (q : coend M → Prop) (_zero : q 0) (_add : ∀ x y, q x → q y → q (x+y))
    (_pill : ∀ a x y, q (((onto M).p a).e x y)) (x : coend M) : q x := by
    obtain ⟨y, rfl⟩ := Cokernel.surj (M.faceSum 0) x
    induction y using M.layer_induction with
    | _zero => simpa using (show q 0 from _zero)
    | _add _ _ ih ih' => rw [CochainMap.map_add]; exact _add _ _ ih ih'
    | _box => apply _pill

end Construction
open Construction
namespace Functoriality
variable {D : Semicategory} {R R' : RightModule D} {L L' : LeftModule D}

def right' (R : RightModule D) (f : L.Morphism L') :
    CoendPair (R.barData L) (coend (R.barData L')) where
 p a := ((onto (R.barData L')).p a).arg₂ (f.hom a)
 is_balanced := by
    intro a c z x w
    simp only [Pairing.e_arg₂]
    rw [(onto (R.barData L')).is_balanced z x (f.hom a w), f.naturality]

/-- Keep R. Map L. -/
def mapSnd (R : RightModule D) (f : L.Morphism L') :
    Hom (coend (R.barData L)) (coend (R.barData L')) :=
    (universal (R.barData L)).desc (right' R f)

lemma mapSnd_pair (R : RightModule D) (f : L.Morphism L') (a z k) :
    mapSnd R f (((onto (R.barData L)).p a).e z k) = ((onto (R.barData L')).p a).e z (f.hom a k) :=
    (universal (R.barData L)).desc_pair _ ..

def left' (L : LeftModule D) (f : R.Morphism R') :
    CoendPair (R.barData L) (coend (R'.barData L)) where
 p a := ((onto (R'.barData L)).p a).arg₁ (f.hom a)
 is_balanced := by
    intro a c z x w
    simp only [Pairing.e_arg₁]
    rw [f.naturality]; exact (onto _).is_balanced ..

def mapFst (L : LeftModule D) (f : R.Morphism R') :
    Hom (coend (R.barData L)) (coend (R'.barData L)) :=
    (universal (R.barData L)).desc (left' L f)

lemma mapFst_pair (L : LeftModule D) (f : R.Morphism R') (a z k) :
    mapFst L f (((onto (R.barData L)).p a).e z k) = ((onto (R'.barData L)).p a).e (f.hom a z) k :=
    (universal (R.barData L)).desc_pair _ ..

end Functoriality

variable {D : Semicategory}

def RightFlat (R : RightModule D) (u : D.Units) := ∀ L L' : LeftModule D, L.Unital u → L'.Unital u →
    ∀ f : L.Morphism L', f.ObjectwiseQuasi → (Functoriality.mapSnd R f).QuasiIso

end

end OAI.CategoryTheory.BigradedDG.StrictCoend

namespace OAI.CategoryTheory.BigradedDG.StrictCoend

noncomputable section
open OAI.Algebra.BigradedComplex
namespace Cokernel
variable {X Y U V : Cochain} {f : Hom X Y}

lemma exists_homogeneous_lift {i : Degree} {x} (h : x ∈ (cokernel f).G i) :
    ∃ y ∈ Y.G i, projection f y = x := by
    obtain ⟨w, rfl⟩ := surj f x
    refine ⟨Y.cx.proj i w, ⟨w, rfl⟩, ?_⟩
    exact (cokernel f).cx.mem_component.mp h

end Cokernel
namespace Construction
open Cokernel
variable {M : BarData} {X Y : Cochain}

variable (F : Pairing X (M.layer 0) Y)
variable (h : ∀ x : X, Balanced M (fun a => ((M.pair0 a).e.compr₂ (F.e x))))

private def descRightL : X →ₗ[ℂ] coend M →ₗ[ℂ] Y where
 toFun x := lift M _ (h x)
 map_add' x x' := (universal M).ext fun i u v => by
    rw [LinearMap.add_apply, equation, equation, equation]
    simp [LinearMap.compr₂]
 map_smul' c x := by
    change lift M _ _ = c • _
    exact (universal M).ext fun i u v => by rw [LinearMap.smul_apply,equation,equation]; simp [LinearMap.compr₂]

private lemma descRightTop (x t) : descRightL F h x (put M t) = F.e x t := by
    induction t using M.layer_induction with
    | _zero => simp
    | _add => simp only [map_add,CochainMap.map_add, *]
    | _box a y z => exact equation M _ (h x) ..

def descRight : Pairing X (coend M) Y where
 e := descRightL F h
 deg i j x t hx ht := by
    obtain ⟨y, hy, rfl⟩ := exists_homogeneous_lift ht
    erw [descRightTop]; exact F.deg hx hy
 diff := by
    intro i x hx k
    obtain ⟨t, rfl⟩ := Cokernel.surj (M.faceSum 0) k
    -- Top commutes d.
    change Y.d ((descRightL F h x) (put M t)) = descRightL F h (X.d x) (put M t) +
      _ • descRightL F h x ((coend M).d (put M t))
    rw [descRightTop, descRightTop, ← (put M).commute_d, descRightTop]; exact F.diff hx t
@[simp] lemma descRight_ (x t) : (descRight F h).e x (put M t) = F.e x t := descRightTop _ _ _ _

variable (K : Pairing (M.layer 0) X Y)
variable (d : ∀ x : X, Balanced M (fun a => (M.pair0 a).e.compr₂ (K.e.flip x)))

private def descLeftR : coend M →ₗ[ℂ] X →ₗ[ℂ] Y := LinearMap.flip
  ({ toFun x := lift M _ (d x)
     map_add' x x' := (universal M).ext fun i u v => by rw [LinearMap.add_apply,equation,equation,equation]; simp [LinearMap.compr₂]
     map_smul' c x := by
         change lift M _ _ = c • _
         exact (universal M).ext fun i u v => by rw [LinearMap.smul_apply,equation,equation]; simp [LinearMap.compr₂] } : X →ₗ[ℂ] coend M →ₗ[ℂ] Y)

private lemma descLeftTop (x t) : descLeftR K d (put M t) x = K.e t x := by
    induction t using M.layer_induction with
    | _zero => simp
    | _add => simp only [CochainMap.map_add,map_add,LinearMap.add_apply, *]
    | _box => exact equation M _ (d x) ..

def descLeft : Pairing (coend M) X Y where
 e := descLeftR K d
 deg i j x t hx ht := by
    obtain ⟨y, hy, rfl⟩ := exists_homogeneous_lift hx
    erw [descLeftTop]; exact K.deg hy ht
 diff i x hx k := by
    obtain ⟨y, hy, rfl⟩ := exists_homogeneous_lift hx
    change Y.d ((descLeftR K d (put M y)) k) = descLeftR K d ((coend M).d (put M y)) k +
      _ • descLeftR K d (put M y) (X.d k)
    rw [descLeftTop, ← (put M).commute_d, descLeftTop, descLeftTop]; exact K.diff hy k

@[simp] lemma descLeft_ (x t) : (descLeft K d).e (put M t) x = K.e t x := descLeftTop ..

@[simp] lemma descRight_pair (a x z k) :
    (descRight F h).e x (((onto M).p a).e z k) = F.e x ((M.pair0 a).e z k) :=
  descRight_ ..

@[simp] lemma descLeft_pair (a x z k) :
    (descLeft K d).e (((onto M).p a).e z k) x = K.e ((M.pair0 a).e z k) x := descLeft_ ..

end Construction

end

end OAI.CategoryTheory.BigradedDG.StrictCoend

namespace OAI.CategoryTheory.BigradedDG.StrictCoend

open OAI.Algebra.BigradedComplex
noncomputable section

open Construction Functoriality
variable {D : Semicategory} {R R' : RightModule D} {L : LeftModule D} {u : D.Units} (h : R.Unital u)
  (l : L.Unital u)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
lemma approx : (onto (R.barData L)).augment =
    (mapSnd R (LeftModule.resolveAugmentation L)).comp (((R.barData L).universal u h).desc
        (onto (R.barData L.resolve))) := by
  refine ((R.barData L).universal u h).ext_hom ?_
  intro a z k
  rw [CochainMap.comp_apply, CoendPair.Universal.desc_pair]
  exact ((R.barData L).aug_beta (onto (R.barData L)) a z k).trans
    ((mapSnd_pair R L.resolveAugmentation a z k).symm)

include h l in
lemma augment_flat (f : RightFlat R u) : (onto (R.barData L)).augment.QuasiIso := by
  rw [approx h]
  apply CochainMap.quasiIso_comp
  · exact ((R.barData L).universal u h).desc_quasi (universal (R.barData L.resolve))
  exact f _ _ (L.unital u) l _ (L.resolveAugmentation_quasi l)

lemma cancel_l {A B C : Cochain} {f : Hom A B} {g : Hom B C} (a : (g.comp f).QuasiIso)
    (b : f.QuasiIso) :
    g.QuasiIso := by
  intro i; have q := a i; rw [CochainMap.cohomologyMap_comp] at q; exact (Function.Bijective.of_comp_iff _ (b i)).mp q

lemma cancel_r {A B C : Cochain} {f : Hom A B} {g : Hom B C} (a : (g.comp f).QuasiIso)
    (b : g.QuasiIso) :
    f.QuasiIso := by
  intro i; have q := a i; rw [CochainMap.cohomologyMap_comp] at q; exact (Function.Bijective.of_comp_iff' (b i) _).mp q

lemma change_l (L : LeftModule D) (f : R.Morphism R') :
    (mapFst L f).comp (onto (R.barData L)).augment = (onto (R'.barData L)).augment.comp
      (f.barMap L).onBar := by
    refine CochainMap.eq_of_apply_eq ?_
    intro x
    induction x using (R.barData L).bar_induction with
    | _zero => simp
    | _add => simp only [CochainMap.map_add, *]
    | _word n a b s z w =>
      cases n with
      | succ n => simp [BarMap.onBar_inc]
      | zero =>
        cases s
        erw [CochainMap.comp_apply, CochainMap.comp_apply]
        change mapFst L f ((onto (R.barData L)).augment (((R.barData L).at0 a).e z w)) = _
        rw [CoendPair.augment_at0, mapFst_pair]; symm
        change (onto (R'.barData L)).augment ((f.barMap L).onBar (((R.barData L).at0 a).e z w)) = _
        rw [BarMap.onBar_at0, CoendPair.augment_at0]; rfl

end

end OAI.CategoryTheory.BigradedDG.StrictCoend

/-! Used as Morita category. -/

namespace OAI.CategoryTheory.BigradedDG.StrictCoend

noncomputable section
open OAI.Algebra.BigradedComplex

open Cokernel Construction
variable {A B C D E : Semicategory}

namespace ModuleActions
variable {R S T : RightModule D} {L W U : LeftModule D} {X Y Z : Cochain}

variable (L) (F : R.InitialAction S X)

def leftAction : Pairing X (coend (R.barData L)) (coend (S.barData L)) :=
  let P : Pairing X ((R.barData L).layer 0) (coend (S.barData L)) :=
    TensorSum.bind F.useA (onto (S.barData L)).p
  descRight P fun i a b z f w => by
    change P.e i ((TensorSum.wrap R.C L.C a).e _ w) = P.e i ((TensorSum.wrap R.C L.C b).e z _)
    unfold P; erw [TensorSum.bind_wrap F.useA, TensorSum.bind_wrap F.useA, F.natural]
    exact (onto (S.barData L)).is_balanced ..

@[simp] lemma leftAction_pair (x a z k) :
  (leftAction L F).e x (((onto (R.barData L)).p a).e z k) =
    ((onto (S.barData L)).p a).e ((F.useA a).e x z) k :=
    (descRight_pair ..).trans (TensorSum.bind_wrap ..)

variable {L} (R) (P : L.TerminalAction W X)

def rightAction : Pairing (coend (R.barData L)) X (coend (R.barData W)) :=
  let H : Pairing ((R.barData L).layer 0) X (coend (R.barData W)) :=
    TensorSum.bindLast P.pairAt (onto (R.barData W)).p
  descLeft H fun i a b z f w => by
    change H.e ((TensorSum.wrap R.C L.C a).e _ w) i = H.e ((TensorSum.wrap R.C L.C b).e z _) i
    unfold H; erw [TensorSum.bindLast_wrap P.pairAt, TensorSum.bindLast_wrap P.pairAt, P.natural]
    exact (onto (R.barData W)).is_balanced ..

@[simp] lemma rightAction_pair (a z k x) :
  (rightAction R P).e (((onto (R.barData L)).p a).e z k) x =
    ((onto (R.barData W)).p a).e z ((P.pairAt a).e k x) :=
    (descLeft_pair ..).trans (TensorSum.bindLast_wrap ..)

end ModuleActions
namespace BimoduleComposition
variable (P : Bimodule A B) (Q : Bimodule B C)

abbrev coend (a c) := Construction.coend (P.barData Q a c)

abbrev pair (a : A.Obj) (c : C.Obj) (i : B.Obj) :
    Pairing (Q.C i c) (P.C a i) (BimoduleComposition.coend P Q a c) :=
  (onto (P.barData Q a c)).p i

abbrev leftAction (a i j) :
    Pairing (C.homComplex i j) (BimoduleComposition.coend P Q a i)
      (BimoduleComposition.coend P Q a j) :=
  ModuleActions.leftAction (P.left a) (Q.initialAct i j)

abbrev rightAction (i j c) :
    Pairing (BimoduleComposition.coend P Q j c) (A.homComplex i j)
      (BimoduleComposition.coend P Q i c) :=
  ModuleActions.rightAction (Q.right c) (P.terminalAct i j)

@[simp] lemma edge_l {a : A.Obj} {i j : C.Obj} {b : B.Obj} (x z k) :
    (leftAction P Q a i j).e x ((pair P Q a i b).e z k) =
        (pair P Q a j b).e ((Q.leftAct b i j).e x z) k := ModuleActions.leftAction_pair ..

@[simp] lemma edge_r {i j : A.Obj} {c : C.Obj} {b : B.Obj} (z k x) :
    (rightAction P Q i j c).e ((pair P Q j c b).e z k) x =
        (pair P Q i c b).e z ((P.rightAct i j b).e k x) := ModuleActions.rightAction_pair ..

lemma induction {a c} (q : BimoduleComposition.coend P Q a c → Prop) (_zero : q 0)
    (_add : ∀ x y, q x → q y → q (x+y))
    (_pill : ∀ b x y, q ((pair P Q a c b).e x y)) (x) : q x := Construction.induction'
      (P.barData Q a c) q _zero _add _pill x

lemma assoc_left {a : A.Obj} {i j k : C.Obj} (x y z) :
    (leftAction P Q a j k).e x ((leftAction P Q a i j).e y z) =
    (leftAction P Q a i k).e ((C.comp i j k).e x y) z := by
    induction z using induction with
    | _zero => simp
    | _add => simp [*]
    | _pill => rw [edge_l,edge_l,edge_l,Q.assocLeft]

lemma assoc_right {i j k : A.Obj} {c : C.Obj} (x y z) :
    (rightAction P Q i k c).e x ((A.comp i j k).e y z) =
    (rightAction P Q i j c).e ((rightAction P Q j k c).e x y) z := by
    induction x using induction with
    | _zero => simp
    | _add => simp [*]
    | _pill => rw [edge_r,edge_r,edge_r,P.assocRight]

lemma actions_commute {i j : A.Obj} {c d : C.Obj} (q x p) :
    (rightAction P Q i j d).e ((leftAction P Q j c d).e q x) p =
    (leftAction P Q i c d).e q ((rightAction P Q i j c).e x p) := by
    induction x using induction with
    | _zero => simp
    | _add => simp [*]
    | _pill => rw [edge_l,edge_r,edge_r,edge_l]

abbrev compose : Bimodule A C where
 C := BimoduleComposition.coend P Q
 rightAct := rightAction P Q
 leftAct := leftAction P Q
 assocLeft := @fun _a _i _j _k q p x => assoc_left P Q q p x
 assocRight := @fun _i _j _k _b x q p => assoc_right P Q x q p
 assoc' := @fun _a _b _i _j q x p => actions_commute P Q q x p

end BimoduleComposition

end

end OAI.CategoryTheory.BigradedDG.StrictCoend
