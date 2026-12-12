import OAI.CategoryTheory.DGCat.HProjectiveResolution

/-!
Cone comparison gives homotopy inverses for quasi-isomorphisms between homotopy-projective right
modules, and a free cover proves homotopy projectivity for bar induction.
-/

/-! Working with complexes with **both** gradings. -/

namespace OAI.CategoryTheory.DGCat.RightModuleHom

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex DGCat RightModuleHom

variable {A : DGCategory}
variable {C D E : BigradedDG.RightModule A.toSemicategory}

def evalAt (C D : BigradedDG.RightModule A.toSemicategory) (a : A.Obj) : Pairing (RightModuleHom.space C D) (C.C a) (D.C a) :=
  (HomComplex.ev (C.C a) (D.C a)).arg₁ (componentMap a)

lemma evalAt_apply (a : A.Obj) (z : space C D) (x : C.C a) :
    (evalAt _ _ a).e z x = (HomComplex.ev _ _).e (componentMap a z) x := rfl

@[simp] lemma evalAt_inclusion {p} (f : GradedMap C D p) (a : A.Obj) (x : C.C a) :
    (evalAt _ _ a).e (inclusion p f) x = (f.val a).val x := by
  rw [evalAt_apply, componentMap_inclusion, HomComplex.ev_inclusion]

lemma evalAt_ext {x y : space C D}
    (e : ∀ a z, (evalAt _ _ a).e x z = (evalAt _ _ a).e y z) : x = y :=
  componentMap_ext (fun a => HomComplex.ev_ext' (e a))

lemma evalAt_comp (a : A.Obj) (u : space D E) (v : space C D) (x : C.C a) :
    (evalAt C E a).e ((RightModuleHom.comp C D E).e u v) x = (evalAt D E a).e u ((evalAt C D a).e v x) := by
  rw [evalAt_apply, componentMap_comp, HomComplex.comp_ev]; rfl

def natTransCycle (f : C.Morphism D) : space C D := inclusion _ (ofNatTrans f)

theorem natTransCycle_degree (f : C.Morphism D) : natTransCycle f ∈ (space C D).G 0 := inclusion_degree _
theorem natTransCycle_closed (f : C.Morphism D) : (space C D).d (natTransCycle f) = 0 := ofNatTrans_closed _
@[simp] theorem evalAt_natTransCycle (f : C.Morphism D) (a : A.Obj) (x : C.C a) :
    (evalAt C D a).e (natTransCycle f) x = f.hom a x := by
  rw [natTransCycle, evalAt_inclusion]; rfl

/-- Chain maps to/from Hom induced by arrows at degree `(0,0)`. -/
def precomp (f : C.Morphism D) (E : BigradedDG.RightModule A.toSemicategory) : Hom (space D E) (space C E) :=
  HomComplex.fixRightCycle (RightModuleHom.comp _ _ _) (natTransCycle_degree f) (natTransCycle_closed f)
def postcomp (C : BigradedDG.RightModule A.toSemicategory) (f : D.Morphism E) : Hom (space C D) (space C E) :=
  HomComplex.fixLeftCycle (RightModuleHom.comp _ _ _) (natTransCycle_degree f) (natTransCycle_closed f)

@[simp] theorem evalAt_postcomp (f : D.Morphism E) (v : space C D) a x :
    (evalAt C E a).e (postcomp C f v) x = f.hom a ((evalAt _ _ a).e v x) := by
  change (evalAt _ _ _).e ((RightModuleHom.comp C D E).e _ v) _ = _
  erw [evalAt_comp _ (natTransCycle f),evalAt_natTransCycle]

set_option maxHeartbeats 800000 in
@[simp] theorem evalAt_precomp (f : C.Morphism D) (v : space D E) a x :
    (evalAt C E a).e (precomp f E v) x = (evalAt D E a).e v (f.hom a x) := by
  apply Eq.trans (b:= (evalAt _ _ a).e ((RightModuleHom.comp C D E).e v (natTransCycle f)) x) rfl
  erw [evalAt_comp _ v (natTransCycle f),evalAt_natTransCycle]

namespace MappingCone

variable (C) (f : D.Morphism E) {i j : Degree}

private def firstFn (a : GradedMap C f.cone i) : GradedMap C D (i+step) := by
  refine ⟨fun b => ⟨LinearMap.fst ℂ _ _ ∘ₗ (a.val b).val, ?_⟩, ?_⟩
  · intro j x h
    rw [add_right_comm]
    exact ((f.hom b).mem_cone_component.mp (HomComplex.map_degree (a.val b) h)).1
  intro x y z p
  exact congrArg Prod.fst (a.naturality x y z p)

private def secondFn (a : GradedMap C f.cone i) : GradedMap C E i :=
  ⟨fun b => ⟨LinearMap.snd ℂ _ _ ∘ₗ (a.val b).val,
    fun _ _ h => ((f.hom b).mem_cone_component.mp (HomComplex.map_degree (a.val b) h)).2⟩,
   fun x y z p => congrArg (@Prod.snd (D.C x) (E.C x)) (a.naturality x y z p)⟩

def first (i : Degree) : GradedMap C f.cone i →ₗ[ℂ] GradedMap C D (i+step) where
  toFun := firstFn C f
  map_add' _ _ := GradedMap.ext (fun _ _ => rfl)
  map_smul' _ _ := GradedMap.ext (fun _ _ => rfl)
def second (i : Degree) : GradedMap C f.cone i →ₗ[ℂ] GradedMap C E i where
  toFun := secondFn C f
  map_add' _ _ := GradedMap.ext (fun _ _ => rfl)
  map_smul' _ _ := GradedMap.ext (fun _ _ => rfl)

@[simp] lemma first_apply {b} (t : GradedMap C f.cone i) (p : C.C b) :
    ((first C f i t).val b).val p = Prod.fst ((t.val b).val p) := rfl
@[simp] lemma second_apply {b} (t : GradedMap C f.cone i) (p : C.C b) :
    ((second C f i t).val b).val p = Prod.snd ((t.val b).val p) := rfl

def ofPair (x : GradedMap C D (i+step)) (y : GradedMap C E i) : GradedMap C f.cone i :=
  ⟨fun b => ⟨(x.val b).val.prod (y.val b).val,
    fun j z h => (f.hom b).mem_cone_component.mpr
      ⟨(show i+step+j=i+j+step by abel) ▸ (HomComplex.map_degree (x.val b) h), HomComplex.map_degree (y.val b) h⟩⟩,
    fun b c z p => Prod.ext (x.naturality b c z p) (y.naturality b c z p)⟩
@[simp] lemma first_ofPair (x : GradedMap C D (i+step)) (y : GradedMap C E i) : first C f i (ofPair C f x y) = x := GradedMap.ext (fun _ _ => rfl)
@[simp] lemma second_ofPair (x : GradedMap C D (i+step)) (y : GradedMap C E i) : second C f i (ofPair C f x y) = y := GradedMap.ext (fun _ _ => rfl)
@[simp] lemma ofPair_first_second (x : GradedMap C f.cone i) : ofPair C f (first C f i x) (second C f i x) = x := GradedMap.ext (fun _ _ => rfl)

def comparisonLinear : space C f.cone →ₗ[ℂ] Cochain.bundle (postcomp C f).cone :=
  GradedSum.desc fun i => ((inclusion (i+step)).comp (first C f i)).prod ((inclusion i).comp (second C f i))

lemma comparisonLinear_inclusion (x : GradedMap C f.cone i) : comparisonLinear C f (inclusion _ x) =
    (inclusion _ (first _ f i x),inclusion _ (second _ f i x)) := GradedSum.desc_inclusion ..

lemma first_boundary (x : GradedMap C f.cone i) :
    inclusion _ (first C f (i+step) (boundary C f.cone i x)) = -((space C D).d (inclusion _ (first C f i x))) := by
  apply evalAt_ext
  intro a y
  rw [d_inclusion, evalAt_inclusion, first_apply]
  erw [map_neg,LinearMap.neg_apply, evalAt_inclusion]
  change ((HomComplex.boundary _ (f.cone.C a) i (x.val a)).val y).1 = - _
  rw [HomComplex.boundary_apply]
  change -(D.C a).d _ - sign ℂ i • _ = -(HomComplex.boundary _ _ _ _).val y
  rw [HomComplex.boundary_apply,first_apply,first_apply]
  simp only [sign_add,sign_step,mul_neg_one,neg_smul,sub_neg_eq_add]
  set_option backward.isDefEq.respectTransparency false in simp only [LinearMap.fst_apply]
  abel

set_option backward.isDefEq.respectTransparency false in
lemma second_boundary (x : GradedMap C f.cone i) :
    inclusion _ (second C f (i+step) (boundary C f.cone i x)) = postcomp C f (inclusion _ (first C f i x)) + (space C E).d (inclusion _ (second C f i x)) := by
  apply evalAt_ext
  intro a z
  rw [d_inclusion, evalAt_inclusion, second_apply]
  erw [map_add, LinearMap.add_apply, evalAt_postcomp, evalAt_inclusion, first_apply, evalAt_inclusion]
  change ((HomComplex.boundary _ (f.cone.C a) i (x.val a)).val z).2 = _
  rw [HomComplex.boundary_apply]
  change f.hom a _ + (E.C a).d _ - sign ℂ i • _ = _ + (HomComplex.boundary _ _ _ _).val z
  rw [HomComplex.boundary_apply,second_apply,second_apply]
  simp only [LinearMap.fst_apply, LinearMap.snd_apply]
  abel

def comparison : Hom (space C f.cone) (Cochain.bundle (postcomp C f).cone) where
  map := comparisonLinear C f
  preservesDegree _ _ h := by
    obtain ⟨v,rfl⟩ := homogeneous_expansion h
    rw [comparisonLinear_inclusion]
    exact (postcomp C f).mem_cone_component.mpr ⟨inclusion_degree _,inclusion_degree _⟩
  comm x := by
    induction x using induction with
    | zero => simp
    | add u v h k => simp only [map_add,h,k]
    | letter i m =>
        change comparisonLinear C f ((space C f.cone).d _) = (postcomp C f).cone.d _
        rw [d_inclusion,comparisonLinear_inclusion,comparisonLinear_inclusion]
        exact Prod.ext (first_boundary C f m) (second_boundary C f m)

private theorem comparison_surjectiveOn (x : ↑(Cochain.bundle (postcomp C f).cone)) (h : x ∈ (postcomp C f).cone.component i) :
    ∃ y ∈ (space C f.cone).G i, comparison C f y = x := by
  have a := (postcomp C f).mem_cone_component.mp h
  obtain ⟨y,b⟩ := homogeneous_expansion a.1
  obtain ⟨z,c⟩ := homogeneous_expansion a.2
  refine ⟨_,inclusion_degree (ofPair C f y z), ?_⟩
  change comparisonLinear C f (inclusion _ _) = _
  rw [comparisonLinear_inclusion, first_ofPair, second_ofPair, b, c]
  rfl

private theorem comparison_injectiveOn (x y : ↑(space C f.cone)) (h : x∈ (space C f.cone).G i) (g : y∈ (space C f.cone).G i)
    (e : comparison C f x=comparison C f y) : x=y := by
  obtain ⟨x,rfl⟩ := homogeneous_expansion h
  obtain ⟨y,rfl⟩ := homogeneous_expansion g
  change comparisonLinear C f _ = comparisonLinear C f _ at e
  rw [comparisonLinear_inclusion,comparisonLinear_inclusion] at e
  have h := Prod.mk_inj.mp e
  have j := injective_inclusion h.1
  have k := injective_inclusion h.2
  exact congrArg (inclusion _) ((ofPair_first_second C f x).symm.trans (by rw [j,k,ofPair_first_second]))

theorem quasi_comparison : (comparison C f).QuasiIso := by
  intro i; constructor
  · apply ((comparison C f).injective_iff _).mpr
    intro x q h
    obtain ⟨y,t,e⟩:= h
    obtain ⟨v,r,rfl⟩:= comparison_surjectiveOn C f y t
    refine ⟨v,r,?_⟩
    apply comparison_injectiveOn C f _ _ ((space C f.cone).cx.d_mem_component (by simp) r) q.1
    rw [CochainMap.commute_d]; exact e
  apply ((comparison C f).surjective_iff _).mpr
  intro x q
  obtain ⟨y,h,rfl⟩ := comparison_surjectiveOn C f x q.1
  refine ⟨y,⟨h,?_⟩,?_⟩
  · change (space C f.cone).d y=0
    apply comparison_injectiveOn C f _ _ ((space C f.cone).cx.d_mem h) ((space C f.cone).cx.component _).zero_mem
    rw [CochainMap.map_zero,CochainMap.commute_d]; exact q.2
  simp

end MappingCone

variable (f : D.Morphism E)

lemma quasi_postcomp_of_hProjective (hC : HProjective C)
    (hD : D.Unital A.units) (hE : E.Unital A.units)
    (h : f.ObjectwiseQuasi) : (postcomp C f).QuasiIso := by
  have v := hC.2 f.cone (f.cone_unital hD hE) (fun i => (f.hom i).quasiIso_iff_acyclic_cone.mp (h i))
  apply (postcomp C f).quasiIso_iff_acyclic_cone.mpr
  intro i
  exact (Vanishing.vanishesAt_iff_of_quasi (MappingCone.quasi_comparison C f) i).mp (v i)

end

end OAI.CategoryTheory.DGCat.RightModuleHom

namespace OAI.CategoryTheory.DGCat.RightModuleHom

noncomputable section

open DGCat OAI.Algebra.BigradedComplex BigradedDG RightModuleHom

variable {A : DGCategory} {R S T Q : BigradedDG.RightModule A.toSemicategory}

structure DegreeZeroCycle (X : Cochain) where
  val : X
  degree_zero : val ∈ X.G 0
  closed : X.d val = 0

lemma DegreeZeroCycle.mem_cycles {X : Cochain} (x : DegreeZeroCycle X) : x.val ∈ X.cx.cycles 0 := X.cx.mem_cycles.mpr ⟨x.degree_zero,x.closed⟩

lemma exists_natTransCycle (v : DegreeZeroCycle (space R S)) : ∃ f : R.Morphism S, natTransCycle f=v.val := by
  obtain ⟨g,e⟩ := homogeneous_expansion v.degree_zero
  have h : (space R S).d (inclusion _ g)=0 := e.symm ▸ v.closed
  have b : boundary R S 0 g = 0 := by
    rw [d_inclusion] at h
    apply RightModuleHom.injective_inclusion (h.trans _); exact (map_zero _).symm
  let m : ∀ a, Hom (R.C a) (S.C a) := fun a => {
    map := (g.val a).val
    preservesDegree i x u := (zero_add i) ▸ HomComplex.map_degree (g.val a) u
    comm z := by
      have p : ((boundary R S 0 g).val a).val z = 0 := b.symm ▸ (by rfl)
      change (HomComplex.boundary _ _ _ _).val z = 0 at p
      rw [HomComplex.boundary_apply, sign_zero, one_smul] at p
      exact (sub_eq_zero.mp p).symm }
  exact ⟨⟨m,g.property⟩,e⟩

lemma natTransCycle_mem (f : R.Morphism S) : natTransCycle f ∈ (space R S).cx.cycles 0 :=
  DegreeZeroCycle.mem_cycles (X:=space R S) ⟨natTransCycle f,natTransCycle_degree f,natTransCycle_closed f⟩

def idNatTrans (R : BigradedDG.RightModule A.toSemicategory) : R.Morphism R := ⟨fun a => (R.C a).id,fun _ _ _ _ => rfl⟩

lemma precomp_id (X : BigradedDG.RightModule A.toSemicategory) : precomp (idNatTrans R) X = (space R X).id := by
  apply CochainMap.eq_of_apply_eq; intro v; exact RightModuleHom.comp_unit
lemma precomp_comp (f : T.Morphism R) (g : R.Morphism S) : (precomp f Q).comp (precomp g Q) = precomp (g.comp f) Q := by
  apply CochainMap.eq_of_apply_eq; intro v; change (RightModuleHom.comp _ _ _).e _ _ = _
  apply evalAt_ext; intro a z
  change (evalAt T Q a).e (precomp f Q (precomp g Q v)) z = (evalAt T Q a).e (precomp (g.comp f) Q v) z
  rw [evalAt_precomp, evalAt_precomp, evalAt_precomp]; rfl

lemma postcomp_natTransCycle (f : R.Morphism S) (g : S.Morphism T) : postcomp R g (natTransCycle f) = natTransCycle (g.comp f) := by
  apply evalAt_ext; intro a z; rw [evalAt_postcomp,evalAt_natTransCycle,evalAt_natTransCycle]; rfl
lemma precomp_natTransCycle (f : R.Morphism S) (g : S.Morphism T) : precomp f T (natTransCycle g) = natTransCycle (g.comp f) := postcomp_natTransCycle f g

-- Identity on strict chain maps.
@[simp] lemma idNatTrans_comp (x : R.Morphism S) : (idNatTrans S).comp x = x := rfl
@[simp] lemma comp_idNatTrans (x : R.Morphism S) : x.comp (idNatTrans R) = x := rfl
@[simp] lemma natTrans_comp_assoc (f : R.Morphism S) (g : S.Morphism T) (h : T.Morphism Q) : (h.comp g).comp f = h.comp (g.comp f) := rfl

lemma homotopic_precomp (f g : R.Morphism S) (e : natTransCycle g-natTransCycle f ∈ (space R S).cx.boundaries 0) :
    Homotopy (precomp f Q) (precomp g Q) := @HomComplex.homotopy_right (space S Q) (space R S) (space R Q)
      (RightModuleHom.comp ..) (natTransCycle f) (natTransCycle g) _ _ _ _ e

/-- Homogeneous boundary calculus. -/
lemma comp_sub_mem_boundaries (f : R.Morphism S) (g : S.Morphism Q) (g' : S.Morphism Q)
    (e : natTransCycle g-natTransCycle g' ∈ (space S Q).cx.boundaries 0) :
    natTransCycle (g.comp f) - natTransCycle (g'.comp f) ∈ (space R Q).cx.boundaries 0 := by
  rw [← precomp_natTransCycle,← precomp_natTransCycle, ← CochainMap.map_sub]
  exact (precomp f Q).maps_boundaries e

lemma exists_homotopyInverse (v : HProjective R) (w : HProjective S) (f : R.Morphism S) (q : f.ObjectwiseQuasi) :
    ∃ g : S.Morphism R, natTransCycle (idNatTrans S) - natTransCycle (f.comp g) ∈ (space S S).cx.boundaries 0 ∧
      natTransCycle (idNatTrans R) - natTransCycle (g.comp f) ∈ (space R R).cx.boundaries 0 := by
  let eS := natTransCycle (idNatTrans S)
  have p : ∃ x ∈ (space S R).cx.cycles 0, postcomp S f x - eS ∈ (space S S).cx.boundaries 0 :=
    ((postcomp S f).surjective_iff 0).mp ((quasi_postcomp_of_hProjective f w v.1 w.1 q 0).2) eS (natTransCycle_mem _)
  obtain ⟨x,hx,h⟩:=p
  obtain ⟨g,i⟩:=exists_natTransCycle (R:=S) (S:=R) ⟨x,hx.1,hx.2⟩
  change natTransCycle g=x at i
  rw [← i,postcomp_natTransCycle] at h
  refine ⟨g,neg_sub (natTransCycle (f.comp g)) eS ▸ ((space S S).cx.boundaries 0).neg_mem h,?_⟩
  apply ((postcomp R f).injective_iff 0).mp ((quasi_postcomp_of_hProjective f v v.1 w.1 q _).1) _
    (((space R R).cx.cycles 0).sub_mem (natTransCycle_mem _) (natTransCycle_mem _))
  rw [CochainMap.map_sub,postcomp_natTransCycle,postcomp_natTransCycle, comp_idNatTrans]
  have s := comp_sub_mem_boundaries f _ _ (show natTransCycle (idNatTrans S)-natTransCycle (f.comp g) ∈ (space S S).cx.boundaries 0 from
    neg_sub (natTransCycle (f.comp g)) eS ▸ ((space S S).cx.boundaries 0).neg_mem h)
  rwa [natTrans_comp_assoc,idNatTrans_comp] at s

lemma quasi_precomp_of_hProjective (v : HProjective R) (w : HProjective S) (f : R.Morphism S) (q : f.ObjectwiseQuasi) :
    (precomp f Q).QuasiIso := by
  obtain ⟨g,a,b⟩ := exists_homotopyInverse v w f q
  apply quasi_of_homotopy_inverse (precomp f Q) (precomp g Q)
  · rw [precomp_comp,← precomp_id]; exact homotopic_precomp _ _ a
  rw [precomp_comp,← precomp_id]; exact homotopic_precomp _ _ b

end

end OAI.CategoryTheory.DGCat.RightModuleHom

namespace OAI.CategoryTheory.DGCat.RightModuleHom

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG DGCat Modules Modules.LaxDiagram BimoduleHom
open TensorUnit BimoduleHom.HomComplex

namespace BarInduction
section coin
variable {A : DGCategory} (P : Bimodules.UnitalBimodule A oneObj) (Q : UnitalRightModule A) {i : Degree}
private lemma leftAction_eq_smul (n : ((oneObj).homComplex () ())) a (p : P.C a ()) : (P.leftAct a () ()).e n p=(n:ℂ) • p := by
 let S : (oneObj).homComplex () () := (oneObj).unit ()
 have h:n=(n:ℂ) • S:= by change (n:ℂ)=(n:ℂ)*1; rw [mul_one]
 calc
  _= (P.leftAct a () ()).e ((n:ℂ) • S) p := congrArg (fun m=>(P.leftAct a () ()).e m p) h
  _=(n:ℂ) • p:= by rw [map_smul,LinearMap.smul_apply,show (P.leftAct a () ()).e S p=p from P.unital.b a () p]

def gradedMapEquiv (i) : HomComplex.GradedMap P.toBimodule Q.asBimodule.toBimodule i ≃ₗ[ℂ] RightModuleHom.GradedMap (P.right ()) Q.toRightModule i where
 toFun f:= ⟨fun a=> f.val a (), fun _ _ _ _=> f.right_natural _ _ _ _ _⟩
 invFun t:= ⟨fun a b=> by cases b; exact t.val a, by
    constructor
    · rintro a b ⟨⟩ z v; exact t.naturality a b z v
    rintro a ⟨⟩ ⟨⟩ x y j h
    by_cases p : j=0
    · subst j
      change (t.val a).val ((P.leftAct ..).e x y)=_ • (_:Q.C a)
      erw [koszulSign_zero,one_smul,leftAction_eq_smul,map_smul]; rfl
    rw [show x=0 from TensorUnit.eq_zero_of_degree_ne_zero p h]
    change (t.val a).val ((P.leftAct ..).e 0 y)=_ • ((Q.asBimodule.leftAct ..).e 0 _); erw [map_zero,LinearMap.zero_apply,map_zero,map_zero,LinearMap.zero_apply,smul_zero];rfl ⟩
 left_inv f:= by apply HomComplex.GradedMap.ext; rintro i ⟨⟩ p; rfl
 right_inv t:= rfl
 map_add' f g := rfl
 map_smul' c f := rfl

private def restrictLinear : BimoduleHom.HomComplex.space P.toBimodule Q.asBimodule.toBimodule →ₗ[ℂ] RightModuleHom.space (P.right ()) Q.toRightModule := GradedSum.desc fun i=> RightModuleHom.inclusion i ∘ₗ (gradedMapEquiv P Q i).toLinearMap
private def extendLinear : RightModuleHom.space (P.right ()) Q.toRightModule →ₗ[ℂ] BimoduleHom.HomComplex.space P.toBimodule Q.asBimodule.toBimodule := GradedSum.desc fun i=> BimoduleHom.HomComplex.inclusion i ∘ₗ (gradedMapEquiv P Q i).symm.toLinearMap
lemma restrictLinear_inclusion (f : HomComplex.GradedMap P.toBimodule Q.asBimodule.toBimodule i) : restrictLinear P Q (BimoduleHom.HomComplex.inclusion i f)=RightModuleHom.inclusion i ((gradedMapEquiv P Q i) f):= GradedSum.desc_inclusion ..
lemma extendLinear_inclusion (f : RightModuleHom.GradedMap (P.right ()) Q.toRightModule i) : extendLinear P Q (RightModuleHom.inclusion i f)=BimoduleHom.HomComplex.inclusion i ((gradedMapEquiv P Q i).symm f):= GradedSum.desc_inclusion ..

def restrictHom : Hom (BimoduleHom.HomComplex.space P.toBimodule Q.asBimodule.toBimodule) (RightModuleHom.space (P.right ()) Q.toRightModule) where
 map:= restrictLinear P Q
 preservesDegree := @fun i x v => by
     obtain ⟨f,rfl⟩:= HomComplex.exists_graded_map v
     rw [restrictLinear_inclusion]; apply RightModuleHom.inclusion_degree
 comm x:= by
     induction x using BimoduleHom.HomComplex.induction with
     | zero=>simp
     | add=>simp only [map_add, *]
     | letter i f=> rw [show (BimoduleHom.HomComplex.space P.toBimodule Q.asBimodule.toBimodule).d _=_ from BimoduleHom.HomComplex.d_inclusion f,restrictLinear_inclusion,restrictLinear_inclusion]; exact (RightModuleHom.d_inclusion (gradedMapEquiv P Q i f)).symm

def restrictIso : Iso (BimoduleHom.HomComplex.space P.toBimodule Q.asBimodule.toBimodule).cx (RightModuleHom.space (P.right ()) Q.toRightModule).cx :=
 CochainMap.isoOfInverse (restrictHom P Q) (extendLinear P Q)
   (fun t=> show extendLinear P Q (restrictLinear P Q t)=t from by induction t using BimoduleHom.HomComplex.induction with
                                                        | zero=>simp
                                                        | add=>simp only [map_add, *]
                                                        | letter=>rw [restrictLinear_inclusion,extendLinear_inclusion,LinearEquiv.symm_apply_apply])
   (fun t=> show restrictLinear P Q (extendLinear P Q t)=t from by induction t using RightModuleHom.induction with
                                                       | zero=>simp
                                                       | add=>simp only [map_add, *]
                                                       | letter=>rw [extendLinear_inclusion,restrictLinear_inclusion,LinearEquiv.apply_symm_apply])

lemma hProjective_right (h : HomotopyProjective.HProjective P.toBimodule) : RightModuleHom.HProjective (P.right ()) := by
 refine ⟨P.unital.a (),?_⟩
 intro S v k
 let Q : UnitalRightModule A := ⟨S,v⟩
 exact (restrictIso P Q).acyclic (h.acyclic_hom Q.asBimodule.toBimodule Q.asBimodule.unital (fun i b=> k i))
end coin

open BimoduleHom.BarWords
open Modules.LaxDiagram.UnitalRightModule
variable {A B : DGCategory} (F : DGFunctor A B) (P : UnitalRightModule A)

abbrev barResolution := BarComposition.system (UnitalRightModule.graph F) (UnitalRightModule.asBimodule P).toBimodule
abbrev inducedModule : UnitalRightModule B := ofBimodule (⟨(UnitalRightModule.graph F).barCompose (UnitalRightModule.asBimodule P).toBimodule, Bimodule.unital _ _ (LaxDiagram.graphBimodule F).unital P.asBimodule.unital⟩ : Bimodules.UnitalBimodule _ oneObj) ()
local notation "C-" => barResolution F P

private lemma left_unital (n : ℕ) (a : B.Obj) : ((C-.level n).left a).Unital oneObj.units := by

 rintro ⟨⟩ z
 induction z using ((UnitalRightModule.graph F).barData (UnitalRightModule.asBimodule P).toBimodule a ()).layer_induction with
 | _zero=>exact map_zero ((C-.level n).leftAct a () ()|>.e (oneObj.unit ()))
 | _add u v j k=> exact ((C-.level n).leftAct a () ()|>.e (oneObj.unit ())|>.map_add _ _).trans (congrArg₂ (·+·) j k)
 | _box c u v=>
   change ((RightModule.InitialAction.carrier _ _ _).e _ _) = _
   rw [RightModule.InitialAction.carrier_box]; exact congrArg (fun q=>((((UnitalRightModule.graph F).barData (UnitalRightModule.asBimodule P).toBimodule a ()).pairLayer n c).e q v)) ((UnitalRightModule.asBimodule P).unital.b c () u)

section stencils
open BimoduleHom.BarWords.Path
variable {n : ℕ} {c : A.Obj} {a b : B.Obj}

abbrev generators (s : Path A n c) := BigradedDG.tensor (P.C c) s.tensor
abbrev pureTensor (s : Path A n c) (k:P.C c) (p:s.tensor) (b) (y : B.homComplex b (F.obj s.origin)) : ((C-).level n).C b () := (((UnitalRightModule.graph F).barData (UnitalRightModule.asBimodule P).toBimodule b ()).pairLayer n c).e k ((s.insertion _).e p y)

private def generatorPair (s : Path A n c) (b : B.Obj) : Pairing (generators P s) (B.homComplex b (F.obj s.origin)) (((C-).level n).C b ()) :=
    let L := ((UnitalRightModule.graph F).barData (UnitalRightModule.asBimodule P).toBimodule b ())
    (product _ _).post ((Tensor.lift (L.pairLayer n c)).comp ((Tensor.map (P.C c).id (Tensor.lift (s.insertion ((UnitalRightModule.graph F).left b)))).comp (Tensor.assocIso ..).hom))

private def includeGenerator (s : Path A n c) : Hom (generators P s) (((C-).level n).C (F.obj s.origin) ()) :=
    HomComplex.fixRightCycle (generatorPair F P s (F.obj s.origin)) B.unit_deg (B.unit_closed _)
private lemma includeGenerator_apply (s : Path A n c) k p : includeGenerator F P s ((product (P.C c) s.tensor).e k p)=pureTensor F P s k p _ (B.unit _) := rfl
private def cover (n) : Generators ((C-).level n) where
 Index := Σ c, Path A n c
 src x := F.obj x.2.origin
 tgt _ := ()
 complex x := generators P x.2
 inclusion x := includeGenerator F P x.2

set_option backward.isDefEq.respectTransparency false in
private lemma terminalAction_eq_comp {n : ℕ} {c} (s : Path A n c) (x:B.homComplex b (F.obj s.origin)) (w:s.tensor) (y:B.homComplex a b) :
 (LeftModule.TerminalAction.extendT ((UnitalRightModule.graph F).terminalAct a b) n c).e ((s.insertion _).e w x) y= (s.insertion ((UnitalRightModule.graph F).left a)).e w ((B.comp ..).e x y) := by
 induction s generalizing a b with
 | base i=> change ((B.comp ..).e ((show ℂ from w) • x) y) = (show ℂ from w) • (B.comp ..).e x y; erw [map_smul]; rfl
 | @cons n p q s h=>
    induction w using Path.tensor_ind s q with
    | zero=>simp
    | add=>simp only [map_add,LinearMap.add_apply , *]
    | prod=>erw [insertion_cons, LeftModule.TerminalAction.extendT_cons,insertion_cons, h];rfl

private lemma pureTensor_rightAction (s : Path A n c) (x:B.homComplex b (F.obj s.origin)) (w:s.tensor) (y:B.homComplex a b) k :
    ((C-.level n).rightAct a b ()).e (pureTensor F P s k w b x) y=pureTensor F P s k w a ((B.comp ..).e x y) := by
    unfold pureTensor
    change (LeftModule.TerminalAction.carrier ..).e _ _=_
    erw [LeftModule.TerminalAction.carrier_box]; rw [terminalAction_eq_comp]

@[elab_as_elim] private lemma pureTensor_induction (x:(C-.level n).C a ()) {Z : (C-.level n).C a ()→Prop}
   (zero:Z 0) (add:∀ u v,Z u→Z v→Z (u+v)) (atom:∀ c (s:Path A n c) k w y,Z (pureTensor F P s k w a y)) : Z x:= by
  induction x using ((UnitalRightModule.graph F).barData (UnitalRightModule.asBimodule P).toBimodule a ()).layer_induction with
  | _zero=>exact zero
  | _add p q u v=>exact add p q u v
  | _box c x y=>
     induction y using Path.induction with
     | zero=>rw [map_zero]; exact zero
     | add=>rw [map_add]; apply add <;> assumption
     | letter=>apply atom

private lemma gradedMap_ext (D : Bimodule B.toSemicategory oneObj.toSemicategory) (j : Degree) (f g:HomComplex.GradedMap (C-.level n) D j)
    (e:∀ (c) (s:Path A n c) k,
     (f.val (F.obj s.origin) ()).val (includeGenerator F P s k)=(g.val (F.obj s.origin) ()).val (includeGenerator F P s k)) : f=g := by
 apply HomComplex.GradedMap.ext; rintro a ⟨⟩ z
 induction z using pureTensor_induction F P with
 | zero=>simp
 | add=>simp only [map_add, *]
 | atom c s k w y=>
   have h : pureTensor F P s k w a y=((C-.level n).rightAct a (F.obj s.origin) ()).e (includeGenerator F P s ((product (P.C c) s.tensor).e k w)) y:= by rw [includeGenerator_apply,pureTensor_rightAction,B.comp_id]
   rw [h, f.right_natural,g.right_natural,e]

namespace FreeCover
open LinearMap
variable (D : Bimodule B.toSemicategory oneObj.toSemicategory)
private def onGenerators (a : B.Obj) (i : Degree) (f : ∀ c (s:Path A n c), HomComplex.HomogeneousMap (generators P s) (D.C (F.obj s.origin) ()) i) (c : A.Obj) :
 P.C c →ₗ[ℂ] Pairings ((UnitalRightModule.graph F).left a) n c (D.C a ()) where
 toFun x s:= ((D.rightAct ..).e).comp ((f c s).val.comp ((product _ _).e x))
 map_add' x y := by funext s; ext z; simp [map_add]; rfl
 map_smul' r x := by funext s; ext z; simp [map_smul]; rfl

private def liftLinear (a : B.Obj) (i : Degree) (f : ∀ c (s:Path A n c), HomComplex.HomogeneousMap (generators P s) (D.C (F.obj s.origin) ()) i) :
 (C-.level n).C a ()→ₗ[ℂ] D.C a () := Coprod.casesL fun c=> Tensor.linear ((Path.desc ((UnitalRightModule.graph F).left a) n c).comp (onGenerators F P D a i f c))
private lemma liftLinear_pureTensor {i : Degree} (f : ∀ c (s:Path A n c), HomComplex.HomogeneousMap (generators P s) (D.C (F.obj s.origin) ()) i)
   (s : Path A n c) a k w y : liftLinear F P D a i f (pureTensor F P s k w a y)=
    (D.rightAct a _ ()).e ((f c s).val ((product _ _).e k w)) y := by
 unfold pureTensor liftLinear
 change Coprod.casesL _ (Coprod.put (fun i=>BigradedDG.tensor (P.C i) (((UnitalRightModule.graph F).left a).T n i)) c ((product _ _).e _ _))=_
 erw [Coprod.casesL_put,Tensor.linear_prod,LinearMap.comp_apply,Path.desc_insertion];rfl

private lemma liftLinear_degree (a : B.Obj) (i : Degree) (f : ∀ c (s:Path A n c), HomComplex.HomogeneousMap (generators P s) (D.C (F.obj s.origin) ()) i) : liftLinear F P D a i f∈HomComplex.homogeneousSubmodule _ _ i:=by
 intro j x h
 refine TensorSum.part (A:=P.C) (B:=((UnitalRightModule.graph F).left a).T n) (fun z=> liftLinear F P D a i f z∈(D.C a ()).G (i+j)) (by erw [_root_.map_zero]; simp) ?_ (fun u v l k=>by erw [map_add]; exact Submodule.add_mem _ l k) h
 intro c r t h₀ y hy z hz
 refine Path.graded_induction (L:=(UnitalRightModule.graph F).left a) z (P:=fun z=> liftLinear F P D a i f ((((UnitalRightModule.graph F).barData (UnitalRightModule.asBimodule P).toBimodule a ()).pairLayer n c).e y z)∈(D.C a ()).G (i+j)) hz (by erw [_root_.map_zero,_root_.map_zero]; simp) (fun u v l k=>by erw [map_add,map_add]; exact Submodule.add_mem _ l k) ?_
 intro s d v w p z q e
 change liftLinear F P D a i f (pureTensor F P s y w a z)∈_; erw [liftLinear_pureTensor]
 exact (show i+(r+d)+v=i+j from by rw [h₀,← e]; abel) ▸ ((D.rightAct ..).deg (HomComplex.map_degree _ ((product _ _).deg hy p)) q)
private lemma level_leftAction (n : ℕ) (a:B.Obj) (x:ℂ) (y:(C-.level n).C a ()): ((C-.level n).leftAct a () ()).e x y = x • y := by
 calc
 _=((C-.level n).leftAct a () ()).e (x • (oneObj.unit ())) y := congrArg (fun m:scalarComplex=>((C-.level n).leftAct a () ()).e m y) (by change (x:ℂ)=x*1;rw [mul_one])
 _= x • y := by rw [map_smul,LinearMap.smul_apply]; exact congrArg (x • ·) (left_unital F P n a _ _)

variable (U:D.Unital B.units oneObj.units)
include U

private lemma target_leftAction (a) x y : (D.leftAct a () ()).e x y = (x:ℂ) • y := leftAction_eq_smul (⟨D,U⟩ : Bimodules.UnitalBimodule B oneObj) x a y
private def lift (i : Degree) (f : ∀ c (s:Path A n c), HomComplex.HomogeneousMap (generators P s) (D.C (F.obj s.origin) ()) i) : HomComplex.GradedMap (C-.level n) D i:=
 ⟨fun a b=> by cases b; exact ⟨liftLinear F P D a i f, liftLinear_degree F P D a i f⟩, by
    constructor
    · rintro a b ⟨⟩ x y; change liftLinear F P D a i f _=_
      induction x using pureTensor_induction F P with
      | zero=>simp
      | add x z h k=>
       change liftLinear F P D a i f _ = (D.rightAct ..).e (liftLinear F P D b i f _) y
       rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply]; exact congrArg₂ (·+·) h k
      | atom c s k w z=>
        change liftLinear F P D a i f _=(D.rightAct ..).e (liftLinear F P D b i f _) _
        rw [pureTensor_rightAction,liftLinear_pureTensor, liftLinear_pureTensor,D.assocRight]
    rintro a ⟨⟩ ⟨⟩ x y k h
    change liftLinear F P D a i f _= koszulSign i k • (D.leftAct ..).e x (liftLinear F P D a i f y)
    by_cases p:k=0
    · rcases p with rfl
      rw [koszulSign_zero,one_smul,level_leftAction F P,target_leftAction D U,map_smul]
    rw [show x=0 from TensorUnit.eq_zero_of_degree_ne_zero p h]
    simp ⟩
lemma free (n:ℕ) : Generators.Free (cover F P n) D where
 unique i f g e:= gradedMap_ext F P D i f g (fun c s x=> congrArg (fun p:HomComplex.HomogeneousMap (generators P s) (D.C (F.obj s.origin) ()) i=> p.val x) (congrFun e ⟨c,s⟩))
 extendsEvery i f:= ⟨lift F P D (n:=n) U i (fun c s=>f ⟨c,s⟩), by
      funext c; apply Subtype.ext; apply LinearMap.ext; intro v
      rcases c with ⟨c,s⟩
      change liftLinear F P D _ i (fun c s=>f ⟨c,s⟩) (includeGenerator F P s v)=(f ⟨c,s⟩).val v
      induction v using Tensor.induction with
      | _zero=>erw [CochainMap.map_zero, map_zero,map_zero];rfl
      | _add x y p q=> erw [CochainMap.map_add,map_add,map_add,p,q];rfl
      | _prod=> erw [includeGenerator_apply,liftLinear_pureTensor]; apply U.a ⟩
end FreeCover
end stencils
lemma hProjective_inducedModule : RightModuleHom.HProjective (inducedModule F P).toRightModule :=
 hProjective_right (P:=(⟨(UnitalRightModule.graph F).barCompose P.asBimodule.toBimodule, Bimodule.unital _ _ (LaxDiagram.graphBimodule F).unital P.asBimodule.unital⟩ : Bimodules.UnitalBimodule B oneObj)) (HomotopyProjective.hProjective_total (C-) (fun n=> ⟨fun Q U w=>HomotopyProjective.acyclic_of_free _ (cover F P n) _ (FreeCover.free F P Q U n) w⟩))

end BarInduction

end

end OAI.CategoryTheory.DGCat.RightModuleHom
