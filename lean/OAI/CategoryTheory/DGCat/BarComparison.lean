import OAI.CategoryTheory.BigradedDG.TensorCategory
import OAI.CategoryTheory.DGCat.GradedTriangles

/-!
Graded triangles control the comparison between a bar pairing and the induced pairing on cohomology.
-/

namespace OAI.CategoryTheory.DGCat.GradedTriangles.BarComparison

open OAI.Algebra.BigradedComplex Bigraded BigradedDG
open scoped BigOperators Classical

noncomputable section
open TensorUnit
variable {R : DGCategory}
attribute [local implicit_reducible] Cochain.zeroDifferential

abbrev zeroComplex : Cochain := Cochain.zeroDifferential (TensorUnit.trivialGrading PUnit)

instance : Subsingleton zeroComplex.V := inferInstanceAs (Subsingleton PUnit)

private def zeroPair {X Y Z : Cochain} : Pairing X Y Z := ⟨0, by simp, by simp⟩

private lemma zeroPair_apply {X Y Z : Cochain} (x : X) (y : Y) : (@zeroPair X Y Z).e x y = 0 := rfl

private abbrev rightScalar (P : Cochain) : Pairing P scalarComplex P :=
  (TensorUnit.scalarAction P).braided

private lemma rightScalar_apply {P : Cochain} (x : P) (q : scalarComplex) :
    (rightScalar P).e x q = (q : ℂ) • x := by
 induction x using P.cx.toGrading.induction with
 | A => simp [*,smul_add]
 | H i x h => rw [rightScalar,Pairing.braided_apply _ (mem_degree_zero q) h,zero_koszulSign,one_smul]; rfl

namespace RightCollage
variable (M : RightModule R.toSemicategory) (u : M.Unital R.units)

@[implicit_reducible]
def homComplex : Option R.Obj → Option R.Obj → Cochain
| none, none => scalarComplex
| none, some _ => zeroComplex
| some x, none => M.C x
| some x, some y => R.homComplex x y

private def comp : ∀ a b c, Pairing (homComplex M b c) (homComplex M a b) (homComplex M a c)
 | none, none, none => TensorUnit.mul
 | some _x, none, none => (TensorUnit.scalarAction _)
 | some x, some y, none => M.act x y
 | some x, some y, some z => R.comp x y z
 | some _, none, some _ => zeroPair
 | none, none, some _ => zeroPair
 | none, some _, none => zeroPair
 | none, some _, some _ => zeroPair

attribute [local simp] rightScalar_apply
include u

omit u in
private lemma assoc (_u : M.Unital R.units) {a b c d} (x : homComplex M c d) (y : homComplex M b c)
    (z : homComplex M a b) :
 (RightCollage.comp M a c d).e x ((RightCollage.comp M a b c).e y z) = (RightCollage.comp M a b d).e
   ((RightCollage.comp M b c d).e x y) z := by
   cases a <;> cases b <;> cases c <;> cases d <;> simp only [RightCollage.comp, zeroPair_apply] <;>
   first | exact R.assoc' x y z | exact M.assoc' x y z | (try simp)
   · exact Eq.symm (@mul_assoc ℂ _ x y z)
   · rename_i a; exact @mul_smul ℂ (homComplex M (some a) none).V _ _ x y z |>.symm
   case some.some.none.none l k=>
      change (show ℂ from x) • _ = ((M.act l k).e ((show ℂ from x) • y)) z
      exact (map_smul ((M.act l k).e.flip z) (show ℂ from x) y).symm

def category : DGCategory where
 Obj := Option R.Obj
 homComplex := homComplex M
 comp := RightCollage.comp M
 assoc' := assoc M u
 units := {
   u a := match a with | none => (1:ℂ) | some x=> R.unit x
   deg a := by cases a <;> first | exact mem_degree_zero _ | exact R.unit_deg
   d a := by cases a <;> first | rfl | exact R.unit_closed _
   after a b := by
     cases a <;> cases b <;> intro x
     · exact one_mul (show ℂ from x)
     · exact @Subsingleton.elim PUnit _ _ _
     · exact one_smul ℂ x
     · exact R.units.after _ _ _
   before a b := by
     cases a <;> cases b <;> intro x
     · exact mul_one (show ℂ from x)
     · exact @Subsingleton.elim PUnit _ _ _
     · exact u _ x
     · exact R.units.before _ _ _ }
local notation "L" => category M u
local notation "CM" => (Cochain.bundle)
lemma distinguished_of_base {X Y Z : R.Obj} {a b k} {f : cohomologyGrading R X Y}
    {g : cohomologyGrading R Y Z} {h : cohomologyGrading R Z X}
  (d : Distinguished a b k f g h) : @Distinguished L a b k (some X) (some Y) (some Z) f g h := by
 induction d with
 | @cone X Y Z f g h B =>
   have T : @ConeData L (some X) (some Y) (some Z) f g h :=
     { first_degree := B.first_degree
       second_degree := B.second_degree
       third_degree := B.third_degree
       first_closed := B.first_closed
       second_closed := B.second_closed
       third_closed := B.third_closed
       snd := B.snd
       inl := B.inl
       inl_degree := B.inl_degree
       snd_degree := B.snd_degree
       d_snd := B.d_snd
       d_inl := B.d_inl
       inr_fst := B.inr_fst
       inl_fst := B.inl_fst
       inr_snd := B.inr_snd
       inl_snd := B.inl_snd
       total := B.total }
   exact Distinguished.cone (R := L) (X := some X) (Y := some Y) (Z := some Z) f g h T
 | @biproduct X Y Z f g p q F G P Q fg hg lo k e => exact @Distinguished.biproduct L (some X) (some Y) (some Z) f g p q F G P Q fg hg lo k e
 | rotate d ih => exact Distinguished.rotate ih
 | @transport X Y Z x y z a b c d e w f g k F G H u0 ih =>
   exact @Distinguished.transport L (some X) (some Y) (some Z) (some x) (some y)
     (some z) a b c d e w ⟨f.hom, f.inv, f.hom_degree, f.inv_degree, f.inv_hom, f.hom_inv⟩
     ⟨g.hom, g.inv, g.hom_degree, g.inv_degree, g.inv_hom, g.hom_inv⟩ ⟨k.hom, k.inv, k.hom_degree,
       k.inv_degree, k.inv_hom, k.hom_inv⟩ F G H ih

end RightCollage
namespace LeftCollage
variable (M : LeftModule R.toSemicategory) (u : M.Unital R.units)

@[implicit_reducible]
def homComplex : Option R.Obj → Option R.Obj → Cochain
| none, none => scalarComplex
| none, some x => M.C x
| some _, none => zeroComplex
| some x, some y => R.homComplex x y

private def comp : ∀ a b c, Pairing (homComplex M b c) (homComplex M a b) (homComplex M a c)
 | none, none, none => TensorUnit.mul
 | none, none, some _x => rightScalar _
 | none, some x, some y => M.act x y
 | some x, some y, some z => R.comp x y z
 | some _, none, some _ => zeroPair
 | some _, none, none => zeroPair
 | none, some _, none => zeroPair
 | some _, some _, none => zeroPair

attribute [local simp] rightScalar_apply
include u

omit u in
private lemma assoc (_u : M.Unital R.units) {a b c d} (x : homComplex M c d) (y : homComplex M b c)
    (z : homComplex M a b) :
 (LeftCollage.comp M a c d).e x ((LeftCollage.comp M a b c).e y z) = (LeftCollage.comp M a b d).e
   ((LeftCollage.comp M b c d).e x y) z := by
   cases a <;> cases b <;> cases c <;> cases d <;> simp only [LeftCollage.comp, zeroPair_apply] <;>
   first | exact R.assoc' x y z | exact M.assoc' x y z | (try simp)
   · exact Eq.symm (@mul_assoc ℂ _ x y z)
   · erw [rightScalar_apply, rightScalar_apply, rightScalar_apply]
     rw [smul_smul]
     exact congrArg (fun a : ℂ => a • x) (@mul_comm ℂ _ y z)
   · erw [rightScalar_apply, rightScalar_apply, map_smul]

def category : DGCategory where
 Obj := Option R.Obj
 homComplex := homComplex M
 comp := LeftCollage.comp M
 assoc' := assoc M u
 units := {
   u a := match a with | none => (1:ℂ) | some x=> R.unit x
   deg a := by cases a <;> first | exact mem_degree_zero _ | exact R.unit_deg
   d a := by cases a <;> first | rfl | exact R.unit_closed _
   after a b := by
     cases a <;> cases b <;> intro x
     · exact one_mul (show ℂ from x)
     · exact u _ x
     · exact @Subsingleton.elim PUnit _ _ _
     · exact R.units.after _ _ _
   before a b := by
     cases a <;> cases b <;> intro x
     · exact mul_one (show ℂ from x)
     · change (rightScalar _).e x (1 : ℂ) = x
       rw [rightScalar_apply]; exact one_smul ℂ x
     · exact @Subsingleton.elim PUnit _ _ _
     · exact R.units.before _ _ _ }
local notation "L" => category M u

lemma distinguished_of_base {X Y Z : R.Obj} {a b k} {f : cohomologyGrading R X Y}
    {g : cohomologyGrading R Y Z} {h : cohomologyGrading R Z X}
  (d : Distinguished a b k f g h) : @Distinguished L a b k (some X) (some Y) (some Z) f g h := by
 induction d with
 | @cone X Y Z f g h B =>
   have T : @ConeData L (some X) (some Y) (some Z) f g h :=
     { first_degree := B.first_degree
       second_degree := B.second_degree
       third_degree := B.third_degree
       first_closed := B.first_closed
       second_closed := B.second_closed
       third_closed := B.third_closed
       snd := B.snd
       inl := B.inl
       inl_degree := B.inl_degree
       snd_degree := B.snd_degree
       d_snd := B.d_snd
       d_inl := B.d_inl
       inr_fst := B.inr_fst
       inl_fst := B.inl_fst
       inr_snd := B.inr_snd
       inl_snd := B.inl_snd
       total := B.total }
   exact Distinguished.cone (R := L) (X := some X) (Y := some Y) (Z := some Z) f g h T
 | @biproduct X Y Z f g p q F G P Q fg hg lo k e => exact @Distinguished.biproduct L (some X) (some Y) (some Z) f g p q F G P Q fg hg lo k e
 | rotate d ih => exact Distinguished.rotate ih
 | @transport X Y Z x y z a b c d e w f g k F G H u0 ih =>
   exact @Distinguished.transport L (some X) (some Y) (some Z) (some x) (some y)
     (some z) a b c d e w ⟨f.hom, f.inv, f.hom_degree, f.inv_degree, f.inv_hom, f.hom_inv⟩
     ⟨g.hom, g.inv, g.hom_degree, g.inv_degree, g.inv_hom, g.hom_inv⟩ ⟨k.hom, k.inv, k.hom_degree,
       k.inv_degree, k.inv_hom, k.hom_inv⟩ F G H ih

end LeftCollage

end

end OAI.CategoryTheory.DGCat.GradedTriangles.BarComparison

namespace OAI.CategoryTheory.DGCat.GradedTriangles.BarComparison

open OAI.Algebra.BigradedComplex Bigraded BigradedDG
open scoped Function Classical
noncomputable section

variable {R : DGCategory}

attribute [local implicit_reducible] RightCollage.category LeftCollage.category cohomologyCategory
@[implicit_reducible]
def grading (P : Cochain) := ofDecomposition P.cx.toGrading

@[implicit_reducible]
def cohomologyGrading (P : Cochain) := grading P.coh

variable (G : HasTriangles R) (A : RightModule R.toSemicategory) (B : LeftModule R.toSemicategory)
  (a : A.Unital R.units) (b : B.Unital R.units)
local notation "Γ" => cohomologyCategory R G
set_option maxHeartbeats 800000 in
@[implicit_reducible]
def rightCohomology : TriangleCategory.RightModule Γ where
 obj x := BarComparison.cohomologyGrading (A.C x)
 act := fun {_ _} x f => (A.act _ _).H.e x f
 act_graded x y := compBilinear (RightCollage.category A a) (some x) (some y) none
 act_ident := @fun i y => comp_unit (R := RightCollage.category A a) (A := some i) (B := none) y
 act_act := @fun x y z u g f => comp_assoc (R := RightCollage.category A a) (A := some x) (B := some y) (C' := some z) (D := none) u g f
 exact := @fun i j k x y z f g h u => by
   let v := @RightCollage.distinguished_of_base R A a x y z i j k f g h u
   exact @Distinguished.exact_pre (RightCollage.category A a) (some x) (some y)
     (some z) none i j k f g h v

@[implicit_reducible]
def leftCohomology : TriangleCategory.LeftModule Γ where
 obj x := BarComparison.cohomologyGrading (B.C x)
 act := @fun x y z f => (B.act y x).H.e f z
 act_graded x y := (compBilinear (LeftCollage.category B b) none (some y) (some x)).flip
 act_ident := @fun i y => unit_comp (R := LeftCollage.category B b) (A := none) (B := some i) y
 act_act := @fun x y z u g f => (comp_assoc (R := LeftCollage.category B b) (A := none) (B := some z) (C' := some y) (D := some x) f g u).symm
 exact := @fun i j k x y z f g h u => by

    let v := @LeftCollage.distinguished_of_base R B b y x z i k j f h g u
    exact @Distinguished.exact_post (LeftCollage.category B b) (some y) (some x)
      (some z) none i k j f h g v

local notation "Δ" => A.barData B
local notation "Z" => rightCohomology G A a
local notation "Lmod" => leftCohomology G B b
local notation "P" => TriangleCategory.Coend Z Lmod

def pairing (x : Γ) (m : (Z).obj x) (k : (Lmod).obj x) : (Δ).target := ((Δ).paired x).e m k

lemma balanced_pairing : TriangleCategory.Coend.Balanced (pairing G A B a b) := {
 isBilinear x := {
   add₁ _ _ k := map_add (((Δ).paired x).e.flip k) ..
   add₂ m _ _ := map_add (((Δ).paired x).e m) ..
   smul₁ _c _m k := map_smul (((Δ).paired x).e.flip k) ..
   smul₂ m _c _k := map_smul (((Δ).paired x).e m) ..
  }
 balance {x y} m f k := (Δ).balance (a := x) (b := y) m f k
 }

def comparison : (P) →ₗ[ℂ] (Δ).target := (balanced_pairing G A B a b).lift

lemma comparison_pair (x m k) :
    comparison G A B a b (TriangleCategory.pair Z Lmod x m k) = ((Δ).paired x).e m k :=
 TriangleCategory.Coend.Balanced.lift_pair (balanced_pairing G A B a b) _ _ _

end

end OAI.CategoryTheory.DGCat.GradedTriangles.BarComparison

namespace OAI.CategoryTheory.DGCat.GradedTriangles.BarComparison.BarHomology

open OAI.Algebra.BigradedComplex Bigraded BigradedDG
open scoped Function Classical
noncomputable section

attribute [local implicit_reducible] cohomologyCategory
section arbitrary
variable {D : Semicategory}
variable (M : BarData)

abbrev level (n : ℕ) := (M.layer n).coh

def tensorClass (n : ℕ) (x) := (M.pairLayer n x).H.e

def d (n) : level M (n+1) →ₗ[ℂ] level M n := (mapH (M.faceSum n)).map

lemma class_sub (X : Cochain) {u v : X} (e : X.d u = 0) (f : X.d v = 0) :
    X.cl (u-v) (by rw [map_sub, e, f, sub_self]) = X.cl u e - X.cl v f :=
  map_sub X.onto (⟨u, e⟩ : X.cycles) (⟨v, f⟩ : X.cycles)

lemma d_tensorClass {n x} (y) (s) : d M n (tensorClass M (n+1) x y s) = (M.first n x).H.e y s - tensorClass M n x y (mapH (M.L.τ n x) s) := by
 obtain ⟨y, p, rfl⟩ := (M.R.C x).surj y; obtain ⟨s, q, rfl⟩ := (M.L.T _ x).surj s
 unfold tensorClass
 exact ((M.layer _).cl_congr (M.face_pairLayer n x y s)).trans (class_sub (M.layer n) ((M.first n x).deriv_closed p q) ((M.pairLayer n x).deriv_closed p (map_closed (M.L.τ n x) q)))

lemma first_cons {n x y} (u) (f) (s) : (M.first n y).H.e u ((M.L.cons n x y).H.e f s) = tensorClass M n x ((M.R.act x y).H.e u f) s := by
 obtain ⟨u, p, rfl⟩ := (M.R.C y).surj u; obtain ⟨f, q, rfl⟩ := (M.D.homComplex x y).surj f; obtain ⟨s, t, rfl⟩ := (M.L.T _ x).surj s
 exact (M.layer _).cl_congr (M.first_cons ..)

lemma induction (n)
 (p : level M n → Prop) (_zero : p 0) (_add : ∀ x y, p x → p y → p (x+y))
 (_make : ∀ x a b, p (tensorClass M n x a b)) (z) : p z :=
 TensorSum.H_induction M.R.C (M.L.T n) p _zero _add _make z

lemma cons_induction {x} (n) (p : (M.L.T (n+1) x).coh → Prop)
  (_zero : p 0) (_add : ∀ s t, p s → p t → p (s+t))
  (_cons : ∀ y a b, p ((M.L.cons n y x).H.e a b)) (z) : p z :=
 TensorSum.H_induction (fun y => M.D.homComplex y x) (M.L.T n) p _zero _add _cons z

section

variable {Z : Type}[AddCommGroup Z] [Module ℂ Z] (n : ℕ)
  (l : ∀ x, (M.R.C x).coh →ₗ[ℂ] (M.L.T n x).coh →ₗ[ℂ] Z)

def kunnethEquiv : TensorSum.tensorSumCohomology M.R.C (M.L.T n) ≃ₗ[ℂ] level M n :=
 LinearEquiv.ofBijective _ (show Function.Bijective
     ((TensorSum.mergeH M.R.C (M.L.T n)).map) from TensorSum.merge_bijective ..)

def desc : level M n →ₗ[ℂ] Z :=
  (Coprod.casesL (fun x => Tensor.linear (l x))).comp (kunnethEquiv M n).symm.toLinearMap

lemma desc_tensorClass (x y s) : desc M n l (tensorClass M n x y s) = l x y s := by
 let w := TensorSum.wrap (fun x => (M.R.C x).coh) (fun x => (M.L.T n x).coh) x
 change Coprod.casesL _ ((kunnethEquiv M n).symm (tensorClass M n x y s)) = _
 rw [show tensorClass M n x y s = kunnethEquiv M n (w.e y s) from (TensorSum.mergeH_wrap ..).symm,
     LinearEquiv.symm_apply_apply]
 apply (Coprod.casesL_put (A := fun x => tensor ((M.R.C x).coh) ((M.L.T n x).coh))
     (fun x => Tensor.linear (l x)) x ((product ..).e y s)).trans
 exact Tensor.linear_prod _ _ _

end
variable {A B C : RightModule D} (N : LeftModule D)

abbrev CohomologyMaps (A B : RightModule D) := ∀ x, (A.C x).coh →ₗ[ℂ] (B.C x).coh

def mapLevel (n) (f : CohomologyMaps A B) : level (A.barData N) n →ₗ[ℂ] level (B.barData N) n :=
 desc (A.barData N) n (fun x => (tensorClass (B.barData N) n x).comp (f x))

lemma mapLevel_apply (n x a s) (f : CohomologyMaps A B) :
    mapLevel N n f (tensorClass (A.barData N) n x a s) = tensorClass (B.barData N) n x (f x a) s :=
  desc_tensorClass ..

lemma d_mapLevel (f : CohomologyMaps A B) (e : ∀ x y u s, f x ((A.act x y).H.e u s) =
      (B.act x y).H.e (f y u) s)
    (n w) : d (B.barData N) n (mapLevel N (n+1) f w) = mapLevel N n f (d (A.barData N) n w) := by
 induction w using induction with
 | _zero => simp
 | _add => simp [*]
 | _make x y s =>
   rw [mapLevel_apply, d_tensorClass, d_tensorClass, map_sub, mapLevel_apply]
   congr 1

   refine cons_induction (A.barData N) n (x:=x) (fun s => ((B.barData N).first n x).H.e (f x y) s = mapLevel N n f (((A.barData N).first n x).H.e y s)) ?_ ?_ ?_ s
   · simp
   · intros; simp [*]
   · intro u v w
     refine Eq.trans (first_cons (B.barData N) _ v w) ?_
     exact Eq.symm ((congrArg (mapLevel N n f) (first_cons (A.barData N) _ v w)).trans
         ((mapLevel_apply ..).trans (congrArg (fun z : (B.C u).coh => tensorClass
             (B.barData N) n u z w) (e ..))))

end arbitrary

variable {D : Semicategory} (x : D.Obj) (N : LeftModule D)

abbrev representable : RightModule D where
 C a := D.homComplex a x
 act a b := D.comp a b x
 assoc' := @fun _ _ _ z y w => D.assoc' z y w

set_option backward.isDefEq.respectTransparency false in
lemma representable_boundary n (y : ((representable x).barData N).layer (n+1)) :
 ((representable x).barData N).faceSum n y = (show (N.T (n+1) x) from N.τ (n+1) x y) := by
 induction y using ((representable x).barData N).layer_induction with
 | _zero => simp
 | _add => simp [*]
 | _box a u y =>
   rw [BarData.face_pairLayer]
   change _ = N.τ _ _ ((N.cons _ a x).e u y)
   rw [N.τ_cons]

   refine congrArg (fun (z : N.T (n+1) x) => z - (N.cons n a x).e u (N.τ n a y)) ?_
   induction y using N.cons_induction with
   | _zero => simp
   | _add => simp [*]
   | _cons => erw [BarData.first_cons]

lemma representable_contraction (n) (U : D.Units) (y) :
 mapH (N.τ (n+1) x) (mapH (N.insertUnit U (n+1) x) y) + mapH (N.insertUnit U n x)
   (mapH (N.τ n x) y) = y := by
 obtain ⟨y, h, rfl⟩ := (N.T (n+1) x).surj y
 simp only [mapH_cl, ← Cochain.cl_add]
 exact (N.T (n+1) x).cl_congr (N.insertUnit_homotopy ..)

set_option maxHeartbeats 1200000 in
lemma exact_representable (n) (U : D.Units) :
    LinearMap.ker (d ((representable x).barData N) n) ≤ LinearMap.range
      (d ((representable x).barData N) (n+1)) := by
 intro y f
 let θ (n : ℕ) := N.τ (n+1) x
 have a (n : ℕ) : ((representable x).barData N).faceSum n = θ n :=
   CochainMap.eq_of_apply_eq (representable_boundary x N n)
 change mapH (((representable x).barData N).faceSum n) y = 0 at f; rw [a] at f
 refine ⟨mapH (N.insertUnit U (n+2) x) y, ?_⟩
 change mapH (((representable x).barData N).faceSum _) _ = _
 rw [a]
 let h := representable_contraction x N (n+1) U y
 have B : mapH (N.insertUnit U (n+1) x) (mapH (N.τ _ x) y) = 0 :=
   (congrArg (mapH (N.insertUnit U (n+1) x)) (show mapH (N.τ (n+1) x) y = 0 from f)).trans
     (CochainMap.map_zero _)
 exact Eq.trans (Eq.symm ((congrArg ((mapH (N.τ _ x) (mapH (N.insertUnit U (n+2) x) y)) +
         ·) B).trans (add_zero _))) h

end

end OAI.CategoryTheory.DGCat.GradedTriangles.BarComparison.BarHomology

namespace OAI.CategoryTheory.DGCat.GradedTriangles.BarComparison.BarHomology

open OAI.Algebra.BigradedComplex Bigraded BigradedDG
open scoped Function Classical
noncomputable section

attribute [local implicit_reducible] cohomologyCategory

variable {R : DGCategory} (G : HasTriangles R) (A : RightModule R.toSemicategory)
  (B : LeftModule R.toSemicategory) (α : A.Unital R.units)
local notation "Z" => rightCohomology G A α
local notation "T" => cohomologyCategory R G
local notation "P" => TriangleCategory.RightModule.DegreeZeroElement (rightCohomology G A α)
local notation "Δ" => A.barData B

open Bigraded.TriangleCategory.RightModule.DegreeZeroElement

def post {x y : T} (u : (T).hom x y) :
    CohomologyMaps (representable (D := R.toSemicategory) x) (representable y) :=
  fun a => (R.comp a x y).H.e u

def frameMap (p : TriangleCategory.RightModule.DegreeZeroElement <| rightCohomology G A α) : CohomologyMaps (representable p.obj) A := fun x => (A.act x p.obj).H.e p.val
local notation "π" => frameMap G A α
lemma d_post {x y : T} (u : (T).hom x y) (n w) :
    d ((representable (D := R.toSemicategory) y).barData B) n (mapLevel B (n+1)
        (BarHomology.post G u) w) = mapLevel B n (BarHomology.post G u)
      (d ((representable (D := R.toSemicategory) x).barData B) n w) :=
 d_mapLevel B (BarHomology.post G u) (fun _ _ m f => (comp_assoc u m f).symm) n w

lemma d_frameMap (p : P) (n w) :
    d (Δ) n (mapLevel B (n+1) (π p) w) = mapLevel B n (π p)
      (d ((representable (D := R.toSemicategory) p.obj).barData B) n w) :=
 d_mapLevel B (π p) (fun _ _ u s => ((Z).act_act p.val u s).symm) n w

variable {G A α}

lemma frameMap_transition {p q : P} (J : Transition p q) n (s) :
    mapLevel B n (π q) (mapLevel B n (BarHomology.post G J.hom) s) = mapLevel B n (π p) s := by
 induction s using induction with
 | _zero => simp
 | _add => simp [*]
 | _make x y s => exact by rw [mapLevel_apply,mapLevel_apply, mapLevel_apply]; exact congrArg (fun v : (A.C x).coh => tensorClass (Δ) n x v s) (J.act_comp y)

lemma transition_comp {p q r : P} (i : Transition p q) (j : Transition q r) n w :
    mapLevel B n (BarHomology.post G j.hom) (mapLevel B n (BarHomology.post G i.hom) w) =
      mapLevel B n (BarHomology.post G (i.trans j).hom) w := by
 induction w using induction with
 | _zero => simp
 | _add => simp [*]
 | _make x y s =>
   rw [mapLevel_apply, mapLevel_apply, mapLevel_apply]; exact congrArg (fun v : (R.homComplex x r.obj).coh => tensorClass ((representable (D := R.toSemicategory) r.obj).barData B) n x v s) (comp_assoc j.hom i.hom y).symm

variable (G A α)

lemma exists_frame_representative (n) (w : level Δ n) :
    ∃ (p : P) (x : level ((representable (D := R.toSemicategory) p.obj).barData B) n),
      mapLevel B n (π p) x = w := by
 induction w using induction with
 | _zero => exact ⟨Classical.ofNonempty,0,map_zero _⟩
 | _add x y h k =>
   obtain ⟨p, u, rfl⟩ := h; obtain ⟨q, v, rfl⟩ := k
   obtain ⟨r, i, j⟩ := exists_common_target p q
   exact ⟨r, mapLevel B n (BarHomology.post G i.hom) u + mapLevel B n (BarHomology.post G j.hom)
       v, by rw [map_add, frameMap_transition, frameMap_transition]⟩
 | _make x y s =>
   obtain ⟨p, u, e⟩ := exists_factorization (M := Z) (x := x) y
   exact ⟨p, tensorClass ((representable (D := R.toSemicategory) p.obj).barData B) n x u s,
       (mapLevel_apply ..).trans (congrArg (fun v : (A.C x).coh => tensorClass Δ n x v s) e)⟩

open LinearMap (range)

private lemma exists_generalized_inverse {X Y : Cochain} (f : X →ₗ[ℂ] Y) :
    ∃ g : Y →ₗ[ℂ] X, ∀ x, f (g (f x)) = f x := by
 obtain ⟨q, h⟩ := Submodule.exists_isCompl (range f)
 obtain ⟨g, k⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
 refine ⟨g.comp ((range f).projectionOnto q h), fun x => ?_⟩
 rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left h (show f x ∈
       range f from ⟨x, rfl⟩)]
 exact congrArg Subtype.val (DFunLike.congr_fun k ⟨f x, x, rfl⟩)

set_option maxHeartbeats 800000 in

lemma eventually_eq_zero (p : P) (n)
    (w : level ((representable (D := R.toSemicategory) p.obj).barData B) n)
    (e : mapLevel B n (π p) w = 0) :
    ∃ (q : P) (i : Transition p q), mapLevel B n (BarHomology.post G i.hom) w = 0 := by
 choose g h using fun x => exists_generalized_inverse (X := (R.homComplex x p.obj).coh) (Y := (A.C x).coh) (π p x)
 let z :
     CohomologyMaps (representable (D := R.toSemicategory) p.obj)
       (representable (D := R.toSemicategory) p.obj) :=
   fun x => LinearMap.id - (g x).comp (π p x)
 have project (x : level ((representable (D := R.toSemicategory) p.obj).barData B) n) :
     mapLevel B n z x = x - mapLevel B n (A := A) g (mapLevel B n (π p) x) := by
   induction x using induction with
   | _zero => simp
   | _add => simp only [map_add, *]; abel
   | _make x y t =>
     rw [mapLevel_apply, mapLevel_apply, mapLevel_apply]
     exact map_sub ((tensorClass ((representable (D := R.toSemicategory) p.obj).barData B) n x).flip
         t) y (g x (π p x y))
 suffices f :
     ∀ (x : level ((representable (D := R.toSemicategory) p.obj).barData B) n),
       ∃ (q : P) (i : Transition p q), mapLevel B n (BarHomology.post G i.hom) (mapLevel B n z x) =
       0 by
   obtain ⟨q, i, j⟩ := f w; rw [project, e, map_zero, sub_zero] at j; exact ⟨q, i, j⟩
 intro x
 induction x using induction with
 | _zero => exact ⟨p,id p,by simp⟩
 | _add x y f h =>
   obtain ⟨q, i, e⟩ := f; obtain ⟨r, j, v⟩ := h
   obtain ⟨s, k, l, H⟩ := exists_comm_square i j
   refine ⟨s, i.trans k, ?_⟩; rw [map_add, map_add, ← transition_comp B i k n, e, map_zero]
   have d1 : (i.trans k).hom = (j.trans l).hom := H
   rw [d1, ← transition_comp B j l n, v, map_zero, add_zero]
 | _make x u s =>
   have i : (Z).act p.val (z x u) = 0 := by
      change π p x (u - g x (π p x u)) = 0
      rw [map_sub, h, sub_self]
   obtain ⟨q, j, f⟩ := efface i
   refine ⟨q, j, ?_⟩; rw [mapLevel_apply, mapLevel_apply]; change tensorClass ((representable (D := R.toSemicategory) q.obj).barData B) n x ((T).comp j.hom (z x u)) s = 0
   rw [f]; exact map_zero ((tensorClass ((representable (D := R.toSemicategory) q.obj).barData B) n x).flip s)

include G α
lemma exact_in_positive_length : DoubleComplex.EdgeMap.IsExact (Δ).lengthComplex := fun n y hy => by
 obtain ⟨p, z, rfl⟩ := exists_frame_representative G A B α (n+1) y
 change d Δ n (mapLevel B (n+1) _ z) = 0 at hy
 rw [d_frameMap] at hy
 obtain ⟨q, i, h⟩ := eventually_eq_zero G A B α p n _ hy
 rw [← d_post] at h
 obtain ⟨t, e⟩ := exact_representable q.obj B n R.units h
 exact ⟨mapLevel B (n+2) (π q) t, (d_frameMap G A B α q (n+1) t).trans
     ((congrArg (mapLevel B (n+1) (π q)) e).trans (frameMap_transition B i _ z))⟩

end

end OAI.CategoryTheory.DGCat.GradedTriangles.BarComparison.BarHomology

namespace OAI.CategoryTheory.DGCat.GradedTriangles.BarComparison.BarHomology

open OAI.Algebra.BigradedComplex Bigraded BigradedDG
open scoped Function Classical
noncomputable section

variable {R : DGCategory} (G : HasTriangles R) (A : RightModule R.toSemicategory)
  (B : LeftModule R.toSemicategory) (α : A.Unital R.units) (β : B.Unital R.units)
attribute [local implicit_reducible] cohomologyCategory
local notation "Z" => rightCohomology G A α
local notation "Θ" => leftCohomology G B β
local notation "T" => TriangleCategory.Coend (rightCohomology G A α) (leftCohomology G B β)
local notation "Δ" => A.barData B
local notation "cmpMap" => comparison G A B α β

def toBalancedTensor : level Δ 0 →ₗ[ℂ] (T) :=
  desc Δ 0 (fun x => (TriangleCategory.Coend.isBilinear Z Θ x).curry)

lemma toBalancedTensor_apply (x u k) :
    toBalancedTensor G A B α β (tensorClass Δ 0 x u k) = TriangleCategory.pair Z Θ x u k :=
  desc_tensorClass ..

local notation "μ" => toBalancedTensor G A B α β
lemma comparison_toBalancedTensor (n) : cmpMap (μ n) = mapH (Δ).lengthComplex.base n := by
 induction n using induction with
 | _zero => simp; exact (CochainMap.map_zero _).symm
 | _add => simp [*]; exact (CochainMap.map_add (mapH (Δ).lengthComplex.base) _ _).symm
 | _make x a k =>
   erw [toBalancedTensor_apply, comparison_pair]
   obtain ⟨a, h, rfl⟩ := ((Δ).R.C x).surj a; obtain ⟨k, f, rfl⟩ := ((Δ).L.T 0 x).surj k
   rfl

lemma surjective_comparison : Function.Surjective cmpMap := fun y => by
 obtain ⟨x, rfl⟩ :=
   DoubleComplex.EdgeMap.surjective (Δ).lengthComplex (exact_in_positive_length G A B α) y
 exact ⟨_, comparison_toBalancedTensor G A B α β x⟩

end

end OAI.CategoryTheory.DGCat.GradedTriangles.BarComparison.BarHomology
