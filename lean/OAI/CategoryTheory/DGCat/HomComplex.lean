import OAI.CategoryTheory.DGCat.ProductTotalization

/-!
The internal Hom consists of homogeneous linear maps with the commutator differential.
-/

/-! ## Internal hom -/

namespace OAI.CategoryTheory.DGCat

open OAI.Algebra.BigradedComplex BigradedDG
open LinearMap

noncomputable section

namespace HomComplex
variable (X Y Z W : Cochain)

def homogeneousSubmodule (i : Degree) : Submodule ℂ (X →ₗ[ℂ] Y) where
  carrier := { θ | ∀ j x, x ∈ X.G j → θ x ∈ Y.G (i+j)}
  add_mem' := fun {_a _b} x y _j _z h => (Y.G _).add_mem (x _ _ h) (y _ _ h)
  smul_mem' := fun a {_b} x _j _z h => (Y.G _).smul_mem a (x _ _ h)
  zero_mem' := fun _j _x _ => (Y.G _).zero_mem

variable {X Y} {i j : Degree}

abbrev HomogeneousMap (X Y : Cochain) (i : Degree) : Type := ↑(homogeneousSubmodule X Y i)

lemma map_degree {x} (f : HomogeneousMap X Y i) (h : x ∈ X.G j) : ((f : X →ₗ[ℂ] Y) x) ∈ Y.G (i+j) :=
  f.property j x h

def boundary (X Y : Cochain) (i : Degree) :
    HomogeneousMap X Y i →ₗ[ℂ] HomogeneousMap X Y (i+step) where
  toFun f := ⟨Y.d.comp f.val - sign ℂ i • f.val.comp X.d, fun j x h => by
    simp only [sub_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    apply (Y.G _).sub_mem
    · rw [add_right_comm]; exact Y.cx.d_mem (map_degree f h)
    refine (Y.G _).smul_mem _ ?_
    rw [show i+step+j = i+(j+step) by abel]
    exact map_degree f (X.cx.d_mem h) ⟩
  map_add' f g := by
    apply Subtype.ext
    change Y.d.comp (_+_) - sign ℂ i • (f.val+g.val).comp X.d = (Y.d.comp f.val - _) +
      (Y.d.comp g.val - _)
    rw [comp_add, add_comp, smul_add]; abel
  map_smul' r f := by
    apply Subtype.ext
    change Y.d.comp (r • _) - sign ℂ i • (r • f.val).comp X.d = r • (Y.d.comp f.val - _)
    rw [comp_smul, smul_comp, smul_sub, smul_comm]

@[simp] lemma boundary_apply (θ : HomogeneousMap X Y i) (x : X) :
    ((boundary X Y i θ : X →ₗ[ℂ] Y) x) = Y.d ((θ : X →ₗ[ℂ] Y) x) - sign ℂ i • θ.val (X.d x) := rfl

lemma boundary_sq (θ : HomogeneousMap X Y i) : boundary X Y _ (boundary X Y i θ) = 0 := by
  apply Subtype.ext; ext x
  change (↑(boundary X Y _ (boundary X Y _ θ)) : X →ₗ[ℂ] Y) x = 0
  rw [boundary_apply, boundary_apply, boundary_apply, sign_add, sign_step]
  simp

def space (X Y : Cochain) : Cochain :=
  GradedSum.chain (HomogeneousMap X Y) (boundary X Y) (@fun _ x => boundary_sq x)

@[simp] lemma space_d (θ : HomogeneousMap X Y i) :
    (space X Y).d (GradedSum.inclusion i θ) = GradedSum.inclusion _ (boundary X Y i θ) :=
      GradedSum.delta_inclusion ..

abbrev inclusion (i : Degree) : HomogeneousMap X Y i →ₗ[ℂ] space X Y := GradedSum.inclusion i

@[simp] lemma d_inclusion (θ : HomogeneousMap X Y i) :
    (space X Y).d (inclusion i θ) = inclusion _ (boundary X Y i θ) := space_d θ

lemma inclusion_degree (θ : HomogeneousMap X Y i) : inclusion i θ ∈ (space X Y).G i :=
  GradedSum.inclusion_degree ..

theorem homogeneous_expansion {z} (h : z ∈ (space X Y).G i) :
    ∃ (f : HomogeneousMap X Y i), inclusion i f = z :=
  by
    change z ∈ (GradedSum.grading (HomogeneousMap X Y)).grading.component i at h
    rw [GradedSum.degree_eq_range] at h
    exact h

@[elab_as_elim]
lemma induction (x : space X Y) {p : space X Y → Prop} (letter : ∀ i f, p (inclusion i f))
    (zero : p 0) (add : ∀ a b, p a → p b → p (a+b)) : p x :=
  GradedSum.induction (A := HomogeneousMap X Y) x (p := p) zero letter add

def eval (X Y : Cochain) : space X Y →ₗ[ℂ] X →ₗ[ℂ] Y :=
  GradedSum.desc (fun i => (homogeneousSubmodule X Y i).subtype)

@[simp] lemma eval_inclusion (θ : HomogeneousMap X Y i) : eval X Y (inclusion _ θ) = θ :=
  GradedSum.desc_inclusion ..

def ev (X Y : Cochain) : Pairing (space X Y) X Y where
  e := eval X Y
  deg := by
    intro i j x y h u
    obtain ⟨x, rfl⟩ := homogeneous_expansion h
    rw [eval_inclusion]; exact map_degree x u
  diff := by
    intro i θ h y
    obtain ⟨x, rfl⟩ := homogeneous_expansion h
    rw [d_inclusion, eval_inclusion, eval_inclusion, boundary_apply, sub_add_cancel]

@[simp] lemma ev_inclusion (θ : HomogeneousMap X Y i) : (ev X Y).e (inclusion i θ) = θ :=
  eval_inclusion θ

lemma ev_ext {f g : space X Y} {i} (hf : f ∈ (space X Y).G i) (hg : g ∈ (space X Y).G i)
    (h : ∀ x : X, (ev X Y).e f x = (ev X Y).e g x) : f = g := by
  obtain ⟨f, rfl⟩ := homogeneous_expansion hf
  obtain ⟨g, rfl⟩ := homogeneous_expansion hg
  apply congrArg
  apply Subtype.ext
  exact LinearMap.ext fun x => by rw [ev_inclusion,ev_inclusion] at h; exact h x

lemma ev_proj {x} (h : x ∈ X.G j) (z : space X Y) :
    (ev X Y).e ((space X Y).cx.proj i z) x = Y.cx.proj (i+j) ((ev X Y).e z x) := by
  induction z using HomComplex.induction with
  | letter d θ =>
    by_cases c : i = d
    · subst d
      rw [(space X Y).cx.mem_component.mp (inclusion_degree θ), ev_inclusion,
          Y.cx.mem_component.mp (map_degree θ h)]
    rw [(space X Y).cx.proj_eq_zero_of_ne c (inclusion_degree θ), map_zero]
    change 0 = _
    exact (Y.cx.proj_eq_zero_of_ne (show i+j ≠ d+j from fun z => c (add_right_cancel z))
      ((ev X Y).deg (inclusion_degree θ) h)).symm
  | zero => simp
  | add => simp [*]

lemma ev_ext' {f g : space X Y} (h : ∀ x : X, (ev X Y).e f x = (ev X Y).e g x) : f = g := by
  suffices t : ∀ i, (space X Y).cx.proj i f = (space X Y).cx.proj i g from
    sub_eq_zero.mp ((space X Y).cx.induction_proj (·=0) rfl
      (fun _ _ a b=> by rw [a,b,add_zero]) _ (fun i=> by rw [map_sub,t,sub_self]))
  intro i
  refine ev_ext ((space X Y).cx.mem_component.mpr ((space X Y).cx.proj_idempotent ..))
    ((space X Y).cx.mem_component.mpr ((space X Y).cx.proj_idempotent ..)) (fun x => ?_)
  induction x using X.cx.toGrading.induction with
  | H i x v => rw [ev_proj v,ev_proj v,h]
  | A => simp [*]

variable {Z W}
variable (p : Pairing Z X Y)

private def curryComponent (i : Degree) : Z →ₗ[ℂ] HomogeneousMap X Y i where
  toFun z := ⟨p.e (Z.cx.proj i z), fun j x h => p.deg (Z.cx.mem_component.mpr (Z.cx.proj_idempotent i z)) h⟩
  map_add' u v := by apply Subtype.ext; change p.e _ = _ + _; rw [map_add,map_add]
  map_smul' c u := by apply Subtype.ext; change p.e _ = c • _; rw [map_smul,map_smul]

def curryLinear : Z →ₗ[ℂ] space X Y := Z.cx.sumMaps fun i => (inclusion i).comp (curryComponent p i)

lemma curryLinear_homogeneous {z i} (h : z ∈ Z.G i) :
    curryLinear p z = inclusion i (curryComponent p i z) :=
  Z.cx.sumMaps_apply h (fun i => (inclusion i).comp (curryComponent p i))

@[simp] lemma ev_curryLinear (z : Z) : (ev X Y).e (curryLinear p z) = p.e z := by
  induction z using Z.cx.toGrading.induction with
  | H i z h => rw [curryLinear_homogeneous p h,ev_inclusion]; change p.e _ = _; rw [Z.cx.mem_component.mp h]
  | A => simp [*]

def curry : Hom Z (space X Y) where
  map := curryLinear p
  preservesDegree i z h := by rw [curryLinear_homogeneous p h]; exact inclusion_degree _
  comm z := ev_ext' (fun x => by
    change (ev X Y).e (curryLinear p (Z.d z)) x = (ev X Y).e ((space X Y).d (curryLinear p z)) x
    rw [ev_curryLinear]
    induction z using Z.cx.toGrading.induction with
    | A => simp only [map_add,LinearMap.add_apply, *]
    | H i z h =>
      have u : curryLinear p z∈ (space X Y).G i := by rw [curryLinear_homogeneous p h]; exact inclusion_degree _
      suffices s : p.e (Z.d z) x + sign ℂ i • p.e z (X.d x) =
          (ev X Y).e ((space X Y).d (curryLinear p z)) x + sign ℂ i • p.e z (X.d x) from add_right_cancel s
      rw [← p.diff h, ← ev_curryLinear, Pairing.diff _ u, ev_curryLinear])

@[simp] lemma ev_curry (z : Z) : (ev X Y).e (curry p z) = p.e z := ev_curryLinear p z

variable (X Y Z W)

def gradedComp (i j : Degree) :
    HomogeneousMap Y Z i →ₗ[ℂ] HomogeneousMap X Y j →ₗ[ℂ] HomogeneousMap X Z (i+j) :=
 LinearMap.mk₂ ℂ (fun z y => ⟨z.val.comp y.val, fun d x h => by
      rw [add_assoc]; exact map_degree _ (map_degree _ h)⟩)
    (fun _ _ _ => Subtype.ext (add_comp ..))
    (fun _ _ _ => Subtype.ext (smul_comp ..))
    (fun _ _ _ => Subtype.ext (comp_add ..))
    (fun _ _ _ => Subtype.ext (comp_smul ..))

def compGradedRight (j) : space Y Z →ₗ[ℂ] HomogeneousMap X Y j →ₗ[ℂ] space X Z :=
 GradedSum.desc (fun i => ((gradedComp X Y Z i j).flip.compr₂ (inclusion _)).flip)

def compLinear : space Y Z →ₗ[ℂ] space X Y →ₗ[ℂ] space X Z :=
 LinearMap.flip (GradedSum.desc fun j => (compGradedRight X Y Z j).flip)

variable {X Y Z W}

@[simp] lemma compLinear_inclusion (f : HomogeneousMap Y Z i) (g : HomogeneousMap X Y j) :
    compLinear _ _ _ (inclusion _ f) (inclusion _ g) = inclusion _ (gradedComp _ _ _ i j f g) := by
 unfold compLinear compGradedRight

 erw [flip_apply, GradedSum.desc_inclusion, LinearMap.flip_apply, GradedSum.desc_inclusion]
 rfl

lemma compLinear_degree {x y} (h : x ∈ (space Y Z).G i) (u : y ∈ (space X Y).G j) :
    compLinear X Y Z x y ∈ (space X Z).G (i+j) := by
 obtain ⟨x, rfl⟩ := homogeneous_expansion h
 obtain ⟨y, rfl⟩ := homogeneous_expansion u
 rw [compLinear_inclusion]; apply inclusion_degree

@[simp] lemma eval_compLinear (x : space Y Z) (y : space X Y) (z) :
    (ev X Z).e (compLinear X Y Z x y) z = (ev Y Z).e x ((ev X Y).e y z) := by
 induction x using HomComplex.induction with
 | zero => simp
 | add => simp [*]
 | letter i f =>
   induction y using HomComplex.induction with
   | zero => simp
   | add => simp [*]
   | letter j g => simp; rfl

variable (X Y Z W)

def comp : Pairing (space Y Z) (space X Y) (space X Z) where
  e := compLinear X Y Z
  deg := fun _ _ _ _ => compLinear_degree
  diff i x h y := by
    apply ev_ext'
    intro z

    induction y using (space X Y).cx.toGrading.induction with
    | A => simp only [map_add,smul_add,LinearMap.add_apply, *]; abel
    | H j y k =>
      have m := (ev Y Z).diff h ((ev X Y).e y z)
      have n := (ev X Y).diff k z
      rw [← eval_compLinear, (ev X Z).diff (compLinear_degree h k)] at m
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, eval_compLinear]

      rw [n, map_add, map_smul] at m
      simp [sign_add, eval_compLinear] at m
      rw [smul_smul, ←add_assoc] at m
      exact add_right_cancel m

variable {X Y Z W}
attribute [-simp] eval_compLinear
@[simp] lemma comp_ev (x y z) :
    (ev X Z).e ((comp X Y Z).e x y) z = (ev Y Z).e x ((ev X Y).e y z) := eval_compLinear ..

lemma comp_assoc (x y z) :
    (comp X Y W).e ((comp Y Z W).e x y) z = (comp X Z W).e x ((comp X Y Z).e y z) :=
  ev_ext' (by simp)

variable (X)

def unit : space X X := inclusion 0 ⟨LinearMap.id, fun i y hy => by rwa [zero_add]⟩

lemma unit_degree : unit X ∈ (space X X).G 0 := inclusion_degree _

@[simp] lemma unit_ev (x) : (ev X X).e (unit X) x = x := by rw [unit, ev_inclusion]; rfl

lemma unit_closed : (space X X).d (unit X) = 0 := by
  apply ev_ext'; intro x
  have t := (ev X X).diff (unit_degree X) x
  rw [unit_ev, unit_ev, sign_zero, one_smul, eq_comm] at t
  simp only [map_zero]
  change _ = 0
  exact add_eq_right.mp t

@[simp] lemma comp_unit {Y} (z : space Y X) :
    (comp Y X X).e (unit X) z = z := ev_ext' (by simp)

@[simp] lemma unit_comp {Y} (z : space X Y) :
    (comp X X Y).e z (unit X) = z := ev_ext' (by simp)

/-- A small family of complexes with morphisms given by their internal Hom complexes. -/
def complexes (ι : Type) (L : ι → Cochain) : DGCategory where
  toSemicategory := {
    Obj := ι
    homComplex := fun i j => space (L i) (L j)
    comp := fun i j k => comp (L i) (L j) (L k)
    assoc' := fun z y x => (comp_assoc z y x).symm }
  units := {
     u := fun i => unit (L i)
     deg := fun i => unit_degree (L i)
     d := fun i => unit_closed (L i)
     after := fun _ _ x => comp_unit _ x
     before := fun _ _ x => unit_comp _ x
   }

end HomComplex

end

end OAI.CategoryTheory.DGCat

/-! ## Invariance under quasi-isomorphisms over ℂ -/

namespace OAI.CategoryTheory.DGCat

open OAI.Algebra.BigradedComplex BigradedDG
open Function
open scoped Classical
noncomputable section

variable (X : Cochain)
namespace CohomologySection

-- Section σ of projection onto cohomology.
private lemma exists_section (i : Degree) :
    ∃ t : X.cx.Cohomology i →ₗ[ℂ] X.cx.cycles i, (X.cx.quotientMap i).comp t = .id := by
 apply LinearMap.exists_rightInverse_of_surjective
 apply LinearMap.range_eq_top.mpr
 exact (X.cx.boundariesInCycles i).mkQ_surjective

def gradedSection (i : Degree) := (exists_section X i).choose

lemma project_gradedSection (i a) : X.cx.quotientMap i (gradedSection X i a) = a :=
  DFunLike.congr_fun (exists_section X i).choose_spec a

def totalSection : X.coh →ₗ[ℂ] X :=
  X.coh.cx.sumMaps fun i => (X.cx.cycles i).subtype.comp ((gradedSection X i).comp (X.extract i))

lemma totalSection_apply {x : X.coh} {i} (h : x ∈ X.coh.G i) :
    totalSection X x = gradedSection X i (X.extract i x) :=
  X.coh.cx.sumMaps_apply h _

lemma totalSection_cycle {x : X.coh} {i} (h : x ∈ X.coh.G i) : totalSection X x ∈ X.cx.cycles i :=
  totalSection_apply X h ▸ Subtype.property _

def sectionMap : Hom X.coh X where
 map := totalSection X
 preservesDegree _ _ h := (totalSection_cycle X h).1
 comm x := by
   induction x using X.coh.cx.toGrading.induction with
   | A u v h k => rw [map_add,map_add,map_add,map_add,h,k]
   | H i x h => rw [show X.coh.cx.d x=0 from rfl,map_zero]; exact (show X.cx.d _=0 from (totalSection_cycle X h).2).symm

lemma project_extract {i} {x : X.coh} (_h : x ∈ X.coh.cx.cycles i) :
 X.cx.quotientMap i (gradedSection X i (X.extract i x)) = X.extract i x := project_gradedSection ..

lemma cohom_sectionMap {i} {x : X.coh} (h : x ∈ X.coh.cx.cycles i) :
 (sectionMap X).cohomologyMap i (X.coh.cx.cycleClass x h) = X.extract i x := by
 rw [CochainMap.cohomologyMap_class]
 refine (?_ : X.cx.quotientMap _ _ = _)
 refine (congrArg _ ?_).trans (project_extract X h)
 exact Subtype.ext (totalSection_apply X h.1)

lemma surjective_cohom (i) : Surjective ((sectionMap X).cohomologyMap i) := by
 intro y
 refine ⟨X.coh.cx.cycleClass (X.includeDegree i y) ?h, ?_⟩
 case h => exact ⟨X.includeDegree_mem i y,rfl⟩
 erw [cohom_sectionMap, X.extract_includeDegree]

lemma injective_cohom (i) : Injective ((sectionMap X).cohomologyMap i) := by
 intro u v e
 obtain ⟨x, hx, rfl⟩ := X.coh.cx.exists_representative i u
 obtain ⟨y, hy, rfl⟩ := X.coh.cx.exists_representative i v
 rw [cohom_sectionMap, cohom_sectionMap] at e
 exact congrArg (X.coh.cx.quotientMap i) (Subtype.ext
   ((X.includeDegree_extract hx.1).symm.trans ((congrArg (X.includeDegree i) e).trans (X.includeDegree_extract hy.1))))

lemma quasi_sectionMap : (sectionMap X).QuasiIso :=
  fun i => ⟨injective_cohom X i, surjective_cohom X i⟩

end CohomologySection
namespace HomComplex
variable {X Y Z W C : Cochain}

def ofChainMap (f : Hom X Y) : space X Y :=
  inclusion 0 ⟨f.map, fun j x h => by rw [zero_add]; exact f.preservesDegree h⟩

lemma eval_ofChainMap (f : Hom X Y) (x : X) : (ev X Y).e (ofChainMap f) x = f x := by
  rw [ofChainMap, ev_inclusion]; rfl

lemma ofChainMap_degree (f : Hom X Y) : ofChainMap f ∈ (space X Y).G 0 := inclusion_degree _

lemma ofChainMap_closed (f : Hom X Y) : (space X Y).d (ofChainMap f) = 0 := by
  apply ev_ext'; intro x
  have w := (ev X Y).diff (ofChainMap_degree f) x
  rw [eval_ofChainMap, sign_zero, eval_ofChainMap, one_smul, ← f.commute_d] at w
  simp only [map_zero]
  change _ = 0
  exact add_eq_right.mp w.symm

/-- Evaluating a pairing in the second argument at a degree-zero cycle gives a chain map. -/
def fixRightCycle {x : Y} (j : Pairing X Y Z) (h : x ∈ Y.G 0) (t : Y.d x = 0) : Hom X Z where
  map := j.e.flip x
  preservesDegree _ _ a := by simpa using j.deg a h
  comm a := by
    change _ = Z.d (j.e a x); rw [j.deriv, t, map_zero, add_zero]
    rfl

def fixLeftCycle {x : X} (j : Pairing X Y Z) (h : x ∈ X.G 0) (t : X.d x = 0) : Hom Y Z where
  map := j.e x
  preservesDegree _ _ a := by simpa using j.deg h a
  comm a := by rw [show Z.cx.d _ = _ from j.diff h a,t,map_zero,sign_zero,one_smul]; simp

lemma homotopy_right (p : Pairing X Y Z) {x y : Y} {u t v w}
    (e : y - x ∈ Y.cx.boundaries 0) : Homotopy (fixRightCycle p (x := x) u t)
      (fixRightCycle p (x := y) v w) := by
 obtain ⟨z, g, k⟩ := e
 refine ⟨(p.e.flip z).comp X.parity, fun i m h => ?_, fun m => ?_⟩
 · change p.e (X.parity m) z ∈ _
   rw [X.parity_G h, map_smul, LinearMap.smul_apply]
   exact (Z.G _).smul_mem _ ((show i + ((0 : Degree)-step) = i-step by abel) ▸ p.deg h g)
 change Z.d (p.e (X.parity m) z) + p.e (X.parity (X.d m)) z = p.e m y - p.e m x
 rw [Pairing.deriv, X.parity_twice, show Y.d z = _ from k, X.parity_d, map_neg, LinearMap.neg_apply,
     map_sub]
 abel

lemma homotopy_left (p : Pairing X Y Z) {x y : X} {u t v w}
    (e : y - x ∈ X.cx.boundaries 0) : Homotopy (fixLeftCycle p (x := x) u t)
      (fixLeftCycle p (x := y) v w) := by
 obtain ⟨z, g, k⟩ := e
 refine ⟨p.e z, fun i m h => ?_ , fun m => ?_⟩
 · exact (show (0 : Degree)-step+i = i-step by abel) ▸ p.deg g h
 change Z.d (p.e z m) + p.e z (Y.d m) = p.e y m - p.e x m
 rw [Pairing.diff _ g, show X.d z = _ from k, map_sub, LinearMap.sub_apply, sign_sub]
 simp

lemma sub_mem_boundary_of_homotopy {f g : Hom X Y} (h : Homotopy f g) :
    ofChainMap g - ofChainMap f ∈ (space X Y).cx.boundaries 0 := by
 obtain ⟨S, d, k⟩ := h
 let θ : HomogeneousMap X Y (0-step) :=
   ⟨S, fun i x hx => (show i-step = ((0 : Degree)-step+i) by abel) ▸ d hx⟩
 refine ⟨inclusion (0-step) θ, inclusion_degree θ, ev_ext' ?_⟩
 intro x
 have u := (ev X Y).diff (inclusion_degree θ) x
 rw [ev_inclusion, sign_sub] at u
 change (ev X Y).e ((space X Y).d (inclusion _ θ)) x = _
 rw [map_sub, LinearMap.sub_apply, eval_ofChainMap, eval_ofChainMap]
 simp only [sign_step, sign_zero, one_mul, neg_smul, one_smul] at u
 exact
   calc
     _ = Y.d (S x) + S (X.d x) := by
       change Y.d (S x) = (ev X Y).e _ x + -(S (X.d x)) at u
       rw [← sub_eq_add_neg] at u
       exact (eq_add_of_sub_eq u.symm)
     _ = _ := k x

def pre (Z : Cochain) {W : Cochain} (f : Hom W X) : Hom (space X Z) (space W Z) :=
  fixRightCycle (comp W X Z) (ofChainMap_degree f) (ofChainMap_closed f)

def post (Z : Cochain) (f : Hom X Y) : Hom (space Z X) (space Z Y) :=
  fixLeftCycle (comp Z X Y) (ofChainMap_degree f) (ofChainMap_closed f)

lemma ev_pre (Z : Cochain) {W : Cochain} (f : Hom W X) (t x) :
    (ev W Z).e (pre Z f t) x = (ev X Z).e t (f x) := by
 change (ev W Z).e ((comp W X Z).e t (ofChainMap f)) x = _
 rw [comp_ev, eval_ofChainMap]

lemma ev_post (Z : Cochain) (f : Hom X Y) (t x) :
    (ev Z Y).e (post Z f t) x = f ((ev Z X).e t x) := by
 change (ev Z Y).e ((comp Z X Y).e (ofChainMap f) t) x = _
 rw [comp_ev, eval_ofChainMap]

@[simp] lemma pre_comp (f : Hom X Y) (g : Hom Y Z) : (pre W f).comp (pre W g) = pre W (g.comp f) :=
  CochainMap.eq_of_apply_eq fun t => ev_ext' (by simp [ev_pre])

@[simp] lemma post_comp (f : Hom X Y) (g : Hom Y Z) :
    (post W g).comp (post W f) = post W (g.comp f) :=
  CochainMap.eq_of_apply_eq fun t => ev_ext' (by simp [ev_post])

lemma pre_id : pre W X.id = (space X W).id :=
  CochainMap.eq_of_apply_eq fun t => ev_ext' (by simp [ev_pre, Cochain.id])

lemma post_id : post W X.id = (space W X).id :=
  CochainMap.eq_of_apply_eq fun t => ev_ext' (by simp [ev_post, Cochain.id])

lemma homotopy_post {f g : Hom X Y} (h : Homotopy f g) : Homotopy (post W f) (post W g) :=
  homotopy_left _ (sub_mem_boundary_of_homotopy h)

lemma homotopy_pre {f g : Hom X Y} (h : Homotopy f g) : Homotopy (pre W f) (pre W g) :=
  homotopy_right _ (sub_mem_boundary_of_homotopy h)

lemma post_quasi {f : Hom X Y} (q : f.QuasiIso) : (post W f).QuasiIso := by
 obtain ⟨g, a, b⟩ := exists_homotopy_inverse _ q
 apply quasi_of_homotopy_inverse _ (post W g)
 · rw [post_comp, ←post_id]; exact homotopy_post a
 · rw [post_comp, ←post_id]; exact homotopy_post b

lemma pre_quasi {f : Hom X Y} (q : f.QuasiIso) : (pre W f).QuasiIso := by
 obtain ⟨g, a, b⟩ := exists_homotopy_inverse _ q
 apply quasi_of_homotopy_inverse _ (pre W g)
 · rw [pre_comp, ←pre_id]; exact homotopy_pre b
 · rw [pre_comp, ←pre_id]; exact homotopy_pre a

end HomComplex

namespace Vanishing
variable {X Y : Cochain}

def VanishesAt (X : Cochain) (i : Degree) := X.cx.cycles i ≤ X.cx.boundaries i

lemma vanishesAt_iff_subsingleton {i} : VanishesAt X i ↔ Subsingleton (X.cx.Cohomology i) :=
  X.cx.subsingleton_cohomology_iff.symm

lemma vanishesAt_iff_of_quasi {f : Hom X Y} (q : f.QuasiIso) (i : Degree) :
    VanishesAt X i ↔ VanishesAt Y i := by
  rw [vanishesAt_iff_subsingleton, vanishesAt_iff_subsingleton]
  constructor
  · intro h; exact Function.Surjective.subsingleton ((q i).2)
  intro h; exact Function.Injective.subsingleton ((q i).1)

end Vanishing

end

end OAI.CategoryTheory.DGCat
