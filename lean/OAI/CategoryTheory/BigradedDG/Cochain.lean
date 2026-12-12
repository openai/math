import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import OAI.Algebra.BigradedComplex.Grading

/-!
Complexes over ℂ carry a homological and a quantum grading. The differential raises the first degree
by one. Cohomology, truncation and graded products respect this convention.
-/

/-! ## Small cochain complexes in bigraded vector spaces over ℂ -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

/-- Bundled small complex. -/
structure Cochain where
  V : Type
  [group : AddCommGroup V]
  [mod : Module ℂ V]
  cx : Complex ℂ V

attribute [instance] Cochain.group Cochain.mod
instance : CoeSort Cochain Type := ⟨Cochain.V⟩

abbrev Hom (X Y : Cochain) := CochainMap X.cx Y.cx

namespace Cochain
variable (X : Cochain)

abbrev d : X →ₗ[ℂ] X := X.cx.d

abbrev G (i : Degree) := X.cx.component i

@[simp] lemma dd (x : X) : X.d (X.d x) = 0 := X.cx.d_sq x

def parity : X →ₗ[ℂ] X := X.cx.sumMaps fun i => sign ℂ i • (LinearMap.id : X →ₗ[ℂ] X)

variable {x : X} {i : Degree}

lemma parity_G (h : x ∈ X.G i) : X.parity x = sign ℂ i • x := by
  rw [parity, X.cx.sumMaps_apply h]; rfl

@[simp] lemma parity_twice (x : X) : X.parity (X.parity x) = x := by
  induction x using X.cx.toGrading.induction with
  | H i x hx => rw [X.parity_G hx,map_smul,X.parity_G hx, smul_smul, sign_sq,one_smul]
  | A x y hx hy => rw [map_add,map_add,hx,hy]

lemma parity_d (x : X) : X.parity (X.d x) = -X.d (X.parity x) := by
  induction x using X.cx.toGrading.induction with
  | H i x hx => rw [X.parity_G hx,X.parity_G (X.cx.d_mem hx),map_smul,sign_add,sign_step]; simp
  | A x y h j => rw [map_add,map_add,map_add,map_add,h,j,neg_add]

variable {Y : Cochain} {z : X}

lemma hom_parity (f : Hom X Y) (x : X) : f (X.parity x) = Y.parity (f x) := by
  induction x using X.cx.toGrading.induction with
  | H i x hx => rw [X.parity_G hx,f.map_smul]; exact (Y.parity_G (f.preservesDegree hx)).symm
  | A x y h j => rw [map_add,f.map_add,f.map_add,map_add,h,j]

def zeroDifferential {M : Type} [AddCommGroup M] [Module ℂ M] (P : Grading ℂ M) : Cochain where
  V := M
  cx := { P with
    d := 0
    d_sq := by simp
    d_mem := fun {_ _} _ => (P.component _).zero_mem }

def bundle {M : Type} [AddCommGroup M] [Module ℂ M] (Q : Complex ℂ M) : Cochain where V := M; cx := Q

protected abbrev id : Hom X X := CochainMap.id X.cx

end Cochain

/-- A degree-preserving chain pairing. -/
structure Pairing (X Y W : Cochain) where
  e : X →ₗ[ℂ] Y →ₗ[ℂ] W
  deg : ∀ ⦃i j x y⦄, x ∈ X.G i → y ∈ Y.G j → e x y ∈ W.G (i+j)
  diff : ∀ ⦃i x⦄, x ∈ X.G i → ∀ y, W.d (e x y) = e (X.d x) y + sign ℂ i • e x (Y.d y)

namespace Pairing
variable {A B C X Y W : Cochain} (r s : Pairing X Y W)

lemma deriv (x y) : W.d (r.e x y) = r.e (X.d x) y + r.e (X.parity x) (Y.d y) := by
  induction x using X.cx.toGrading.induction with
  | H i x hx => rw [r.diff hx,X.parity_G hx,map_smul]; rfl
  | A x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]; abel

lemma deriv_closed {x y} (hx : X.d x = 0) (hy : Y.d y = 0) : W.d (r.e x y) = 0 := by
  rw [r.deriv, hx, hy]; simp

lemma parity_e (x : X) (y : Y) : W.parity (r.e x y) = r.e (X.parity x) (Y.parity y) := by
  induction x using X.cx.toGrading.induction with
  | A => simp [*]
  | H i x hx =>
    induction y using Y.cx.toGrading.induction with
    | A => simp [*]
    | H j y hy =>
      rw [W.parity_G (r.deg hx hy), X.parity_G hx, Y.parity_G hy, sign_add,
        map_smul r.e, LinearMap.smul_apply, map_smul, smul_smul]

protected def arg₁ (f : Hom A X) : Pairing A Y W where
  e := r.e.comp f.map
  deg _ _ _ _ hx hy := r.deg (f.preservesDegree hx) hy
  diff _ _ hx y := (r.diff (f.preservesDegree hx) y).trans (by rw [← f.comm]; rfl)

protected def arg₂ (f : Hom B Y) : Pairing X B W where
  e := (r.e.flip.comp f.map).flip
  deg _ _ _ _ hx hy := r.deg hx (f.preservesDegree hy)
  diff _ _ hx b := (r.diff hx (f b)).trans (by rw [← f.commute_d]; rfl)

protected def post (f : Hom W C) : Pairing X Y C where
  e := (LinearMap.llcomp ℂ _ _ _ f.map).comp r.e
  deg _ _ _ _ hx hy := f.preservesDegree (r.deg hx hy)
  diff _ x hx y := by
    change C.cx.d (f (r.e x y)) = f _ + _ • f _
    rw [← f.commute_d, r.diff hx, f.map_add, f.map_smul]

@[simp] lemma e_arg₁ (f : Hom A X) (a y) : (r.arg₁ f).e a y = r.e (f a) y := rfl

@[simp] lemma e_arg₂ (f : Hom B Y) (x b) : (r.arg₂ f).e x b = r.e x (f b) := rfl

@[simp] lemma e_post (f : Hom W C) (x y) : (r.post f).e x y = f (r.e x y) := rfl

protected def sub : Pairing X Y W where
  e := r.e - s.e
  deg _ _ _ _ hx hy := (W.G _).sub_mem (r.deg hx hy) (s.deg hx hy)
  diff _ _ hx y := by simp only [LinearMap.sub_apply,map_sub,smul_sub,r.diff hx,s.diff hx]; abel

@[simp] lemma e_sub (x y) : (r.sub s).e x y = r.e x y - s.e x y := rfl

end Pairing

end

end OAI.CategoryTheory.BigradedDG

/-! ## Total cohomology -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

namespace Cochain
variable (X : Cochain)

lemma proj_d (i x) : X.d (X.cx.proj i x) = X.cx.proj (i+step) (X.d x) :=
  X.cx.map_proj_of_shift _ _ _ (fun _ _ h => X.cx.d_mem h) ..

lemma d_proj (i x) : X.cx.proj i (X.d x) = X.d (X.cx.proj (i-step) x) := by
  rw [X.proj_d, sub_add_cancel]

abbrev cycles : Submodule ℂ X := LinearMap.ker X.d

def boundaries : Submodule ℂ X.cycles := (LinearMap.range X.d).comap X.cycles.subtype

lemma stable_cycles : X.cx.IsGraded X.cycles :=
  fun i x hx => by rw [LinearMap.mem_ker,X.proj_d,LinearMap.mem_ker.mp hx,map_zero]

def cycleComplex := X.cx.restrict X.stable_cycles

lemma stable_boundaries : X.cycleComplex.IsGraded X.boundaries := by
  rintro i ⟨x, w⟩ ⟨y, hy⟩
  have hh : X.d y = x := hy
  use X.cx.proj (i-step) y; change X.d _ = X.cx.proj i x
  rw [← hh, X.d_proj]

/-- Total cohomology (equipped with the zero differential). -/
def coh := zeroDifferential (X.cycleComplex.quotient X.stable_boundaries)

@[simp] lemma zeroDifferential_d (x : X.coh) : X.coh.d x = 0 := rfl

def onto : X.cycles →ₗ[ℂ] X.coh := X.boundaries.mkQ

def cl (x) (h : X.d x = 0) := X.onto ⟨x, h⟩

lemma surj (a : X.coh) : ∃ x h, X.cl x h = a := by
  obtain ⟨⟨x, h⟩, e⟩ := X.boundaries.mkQ_surjective a; exact ⟨x, h, e⟩

variable {x y : X}

lemma cl_congr {h k} (e : x = y) : X.cl x h = X.cl y k := by subst y; rfl

lemma cl_eq0 (h) : X.cl x h = 0 ↔ x ∈ LinearMap.range X.d :=
  Submodule.Quotient.mk_eq_zero _

lemma cl_eq (h : X.d x = 0) (k : X.d y = 0) : X.cl x h = X.cl y k ↔ x-y ∈ LinearMap.range X.d := by
  rw [cl, cl, ←sub_eq_zero, ←map_sub]; exact Submodule.Quotient.mk_eq_zero _

@[simp] lemma cl_zero (h) : X.cl 0 h = 0 := map_zero _

lemma cl_add (h : X.d x = 0) (k : X.d y = 0) :
    X.cl (x+y) (by rw [map_add, h, k, add_zero]) = X.cl x h + X.cl y k :=
  X.onto.map_add ⟨x, h⟩ ⟨y, k⟩

lemma cl_smul (h : X.d x = 0) (c : ℂ) :
    X.cl (c • x) (by rw [map_smul, h, smul_zero]) = c • X.cl x h :=
  X.onto.map_smul c ⟨x, h⟩

lemma cl_G (h : X.d x = 0) {i} (w : x ∈ X.G i) : X.cl x h ∈ X.coh.G i :=
  X.cycleComplex.mk_mem_quotient _ ((X.cx.mem_restrict X.stable_cycles).mpr w)

lemma surj_G {i} {a : X.coh} (h : a ∈ X.coh.G i) : ∃ x ∈ X.G i, ∃ e, X.cl x e = a := by
  obtain ⟨⟨x, w⟩, hh, k⟩ := X.cycleComplex.exists_homogeneous_lift _ h
  exact ⟨x, (X.cx.mem_restrict X.stable_cycles).mp hh, w, k⟩

def includeDegree (i) : X.cx.Cohomology i →ₗ[ℂ] X.coh :=
  (X.cx.boundariesInCycles i).mapQ X.boundaries ((LinearMap.id : X →ₗ[ℂ] X).restrict
      (fun _ w => w.2))
    (fun _ w => by obtain ⟨x, _, e⟩ := w; exact ⟨_, e⟩)

lemma includeDegree_elem {i} (h : x ∈ X.cx.cycles i) : X.includeDegree i (X.cx.cycleClass x h) =
    X.cl x (X.cx.mem_cycles.mp h).2 := rfl

private lemma zproj (i : Degree) (z : X.cycles) : X.cx.proj i z ∈ X.cx.cycles i :=
  ⟨X.cx.mem_component.mpr (X.cx.proj_idempotent i z), X.stable_cycles i _ z.property⟩

private def projectCycle (i : Degree) : X.cycles →ₗ[ℂ] X.cx.cycles i :=
  (X.cx.proj i).restrict (fun z h => X.zproj i ⟨z, h⟩)

def extract (i : Degree) : X.coh →ₗ[ℂ] X.cx.Cohomology i :=
  X.boundaries.mapQ (X.cx.boundariesInCycles i) (X.projectCycle i) (fun z w => by
    obtain ⟨y, e⟩ := w; use X.cx.proj (i-step) y, X.cx.mem_component.mpr (X.cx.proj_idempotent ..)
    change X.d _ = X.cx.proj i _; rw [← e, X.d_proj])

lemma extract_cl {i} (h : x ∈ X.cx.cycles i) :
    X.extract i (X.cl x (X.cx.mem_cycles.mp h).2) = X.cx.cycleClass x h := by
  refine congrArg (X.cx.quotientMap i) (a₂ := ⟨x, h⟩) (a₁ := X.projectCycle i ⟨_, h.2⟩)
    (Subtype.ext ?_)
  exact X.cx.mem_component.mp h.1

@[simp] lemma extract_includeDegree (i a) : X.extract i (X.includeDegree i a) = a := by
  obtain ⟨x, hx, rfl⟩ := X.cx.exists_representative i a
  exact X.extract_cl hx

lemma includeDegree_mem (i a) : X.includeDegree i a ∈ X.coh.G i := by
  obtain ⟨x, hx, rfl⟩ := X.cx.exists_representative i a
  exact X.cl_G _ hx.1

lemma includeDegree_extract {i a} (h : a ∈ X.coh.G i) : X.includeDegree i (X.extract i a) = a := by
  obtain ⟨x, hx, d, rfl⟩ := X.surj_G h
  rw [X.extract_cl (i := i) (x := x) ⟨hx, d⟩]
  rfl

/-- Identifies each grading piece with cohomology in this degree. Also use as a computation rule
on both the inclusion (`includeDegree`) and inverse (`extract`). -/
def asGrade (i) : X.cx.Cohomology i ≃ₗ[ℂ] (X.coh.G i) :=
  { (X.includeDegree i).codRestrict _ (fun x => X.includeDegree_mem i x) with
    invFun := fun a => X.extract i a.val
    left_inv := X.extract_includeDegree i
    right_inv := fun a => Subtype.ext (X.includeDegree_extract a.property) }

variable {R : Type} [AddCommGroup R] [Module ℂ R]

def onClasses (f : X.cycles →ₗ[ℂ] R)
    (k : ∀ x, f ⟨X.d x, X.dd x⟩ = 0) : X.coh →ₗ[ℂ] R :=
  X.boundaries.liftQ f (by rintro ⟨y, hy⟩ w; obtain ⟨x, h⟩ := w; change X.d x = y at h; subst y; exact k _)

end Cochain

end

end OAI.CategoryTheory.BigradedDG

/-! ## Act on cohomology -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

variable {X Y Z W : Cochain} {i j : Degree}

namespace Pairing
variable (p : Pairing X Y Z) {x : X} {y : Y}

lemma desc_left (x : X) (hy : Y.d y = 0) :
    Z.cl (p.e (X.d x) y) (p.deriv_closed (X.dd x) hy) = 0 := by
  apply (Z.cl_eq0 _).mpr
  exact ⟨p.e x y, by rw [p.deriv, hy, map_zero, add_zero]⟩

lemma desc_right (y : Y) (hx : X.d x = 0) :
    Z.cl (p.e x (Y.d y)) (p.deriv_closed hx (Y.dd y)) = 0 := by
  apply (Z.cl_eq0 _).mpr
  refine ⟨p.e (X.parity x) y, ?_⟩
  rw [p.deriv, X.parity_twice, neg_eq_iff_eq_neg.mp (X.parity_d _).symm, hx]
  simp

private def cyclePair : X.cycles →ₗ[ℂ] Y.cycles →ₗ[ℂ] Z.cycles :=
  LinearMap.mk₂ ℂ (fun x y => ⟨p.e x.val y.val, p.deriv_closed x.property y.property⟩)
    (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp)

private def rightQuotient : X.cycles →ₗ[ℂ] Y.coh →ₗ[ℂ] Z.coh :=
  (Y.onClasses (p.cyclePair.flip.compr₂ Z.onto)
    (fun y => LinearMap.ext fun x => p.desc_right y x.property)).flip

private def cohomologyPair : X.coh →ₗ[ℂ] Y.coh →ₗ[ℂ] Z.coh :=
  X.onClasses p.rightQuotient fun x => LinearMap.ext fun y => by
    obtain ⟨y, hy, rfl⟩ := Y.surj y
    exact p.desc_left x hy

/-- Pairing on cohomology. -/
def H : Pairing X.coh Y.coh Z.coh where
  e := p.cohomologyPair
  deg _ _ _ _ hx hy := by
    obtain ⟨x, h'x, kx, rfl⟩ := X.surj_G hx
    obtain ⟨y, h'y, ky, rfl⟩ := Y.surj_G hy
    exact Z.cl_G (p.deriv_closed kx ky) (p.deg h'x h'y)
  diff := by simp

@[simp] lemma H_cl (h : X.d x = 0) (k : Y.d y = 0) :
    p.H.e (X.cl x h) (Y.cl y k) = Z.cl (p.e x y) (p.deriv_closed h k) := rfl

end Pairing

lemma map_closed (f : Hom X Y) {x} (hx : X.d x = 0) : Y.d (f x) = 0 := by rw [← f.commute_d, hx]; simp

/-- Induced homogeneous linear map on cohomology. -/
def mapH (f : Hom X Y) : Hom X.coh Y.coh := by
  let g := f.map.restrict (p := X.cycles) (q := Y.cycles) (fun _ hx => map_closed f hx)
  exact {
    map := X.onClasses (Y.onto.comp g) (fun x =>
      (Y.cl_eq0 (map_closed f (X.dd x))).mpr ⟨f x, (f.comm _).symm⟩)
    preservesDegree := @fun i x hx => by
      obtain ⟨a, ha, e, rfl⟩ := X.surj_G hx
      exact Y.cl_G (map_closed f e) (f.preservesDegree ha)
    comm x := by change _ = 0; rw [show X.coh.cx.d x = 0 from rfl,map_zero] }

@[simp] lemma mapH_cl (f : Hom X Y) {x} (hx : X.d x = 0) :
    mapH f (X.cl x hx) = Y.cl (f x) (map_closed f hx) := rfl

lemma mapH_degree (f : Hom X Y) (i : Degree) (a) :
    mapH f (X.includeDegree i a) = Y.includeDegree i (f.cohomologyMap i a) := by
  obtain ⟨x, hx, rfl⟩ := X.cx.exists_representative i a
  rfl

lemma mapH_extract (f : Hom X Y) {a : X.coh} {i} (h : a ∈ X.coh.G i) :
    Y.extract i (mapH f a) = f.cohomologyMap i (X.extract i a) := by
  generalize e : X.extract i a = b
  have hh := X.includeDegree_extract h; rw [e] at hh
  rw [← hh, mapH_degree, Y.extract_includeDegree]

lemma mapH_comp (g : Hom Y Z) (f : Hom X Y) :
    mapH (g.comp f) = (mapH g).comp (mapH f) := by
  apply CochainMap.eq_of_apply_eq; intro x; obtain ⟨x, hx, rfl⟩ := X.surj x; rfl

@[simp] lemma mapH_id : mapH X.id = X.coh.id := by
  apply CochainMap.eq_of_apply_eq; intro x; obtain ⟨x, hx, rfl⟩ := X.surj x; rfl

lemma hom_proj (f : Hom X Y) (i x) : f (X.cx.proj i x) = Y.cx.proj i (f x) :=
  X.cx.map_proj _ f.map (fun _ _ h => f.preservesDegree h) ..

end

end OAI.CategoryTheory.BigradedDG

/-! ## Cohomological inversion -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

variable {A B : Cochain} (f : Hom A B)

lemma mapH_bijective (h : f.QuasiIso) : Function.Bijective (mapH f) := by
  constructor
  · intro x y e
    have z : ∀ i, A.coh.cx.proj i (x-y) = 0 := by
      intro i
      have dx : mapH f (A.coh.cx.proj i (x-y)) = 0 := by
        rw [hom_proj, CochainMap.map_sub, e, sub_self, map_zero]
      have d := A.coh.cx.mem_component.mpr (A.coh.cx.proj_idempotent i (x-y))
      have u := mapH_extract f d
      rw [dx, map_zero] at u
      have v : A.extract i _ = 0 := (h i).1 (u.symm.trans (map_zero _).symm)
      exact (A.includeDegree_extract d).symm.trans (by rw [v, map_zero])
    apply sub_eq_zero.mp
    exact A.coh.cx.induction_proj (· = 0) rfl (fun _ _ a b => by rw [a, b, add_zero]) _ z
  · intro y
    induction y using B.coh.cx.toGrading.induction with
    | A _ _ hu hv =>
      obtain ⟨x, rfl⟩ := hu
      obtain ⟨z, rfl⟩ := hv
      exact ⟨x+z, (mapH f).map_add _ _⟩
    | H i y hy =>
      obtain ⟨a, ha⟩ := (h i).2 (B.extract i y)
      exact ⟨A.includeDegree i a, by rw [mapH_degree, ha, B.includeDegree_extract hy]⟩

lemma quasi_iff_total : f.QuasiIso ↔ Function.Bijective (mapH f) := by
  refine ⟨mapH_bijective f, ?_⟩
  intro h i
  constructor
  · intro x y e
    have eq : A.includeDegree i x = A.includeDegree i y :=
      h.1 (by rw [mapH_degree, mapH_degree, e])
    rw [← A.extract_includeDegree i x, ← A.extract_includeDegree i y, eq]
  · intro y
    obtain ⟨x, hx⟩ := h.2 (B.includeDegree i y)
    let c := A.coh.cx.proj i x
    refine ⟨A.extract i c, ?_⟩
    rw [← mapH_extract f (A.coh.cx.mem_component.mpr (A.coh.cx.proj_idempotent i x)),
      hom_proj, hx, B.coh.cx.mem_component.mp (B.includeDegree_mem i y), B.extract_includeDegree]

def mapEquiv (h : f.QuasiIso) : A.coh ≃ₗ[ℂ] B.coh :=
  LinearEquiv.ofBijective (mapH f).map (mapH_bijective f h)

def reverse (h : f.QuasiIso) : Hom B.coh A.coh where
  map := (mapEquiv f h).symm.toLinearMap
  preservesDegree i x hx := by
    obtain ⟨a, ha⟩ := (h i).2 (B.extract i x)
    have e : mapEquiv f h (A.includeDegree i a) = x :=
      (mapH_degree f i a).trans (ha ▸ B.includeDegree_extract hx)
    rw [← e, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact A.includeDegree_mem i a
  comm x := by change ((mapEquiv f h).symm.toLinearMap : B.coh →ₗ[ℂ] A.coh) 0 = 0; simp

@[simp] lemma mapH_reverse (h : f.QuasiIso) (x) : mapH f (reverse f h x) = x :=
  (mapEquiv f h).apply_symm_apply ..

end

end OAI.CategoryTheory.BigradedDG

/-! ## Contracting an acyclic complex over a field -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

variable (X : Cochain)

namespace Cochain

lemma ungraded : X.cx.Acyclic ↔ X.cycles ≤ LinearMap.range X.d := by
  constructor
  · intro s x h
    refine X.cx.induction_proj (fun x => x ∈ LinearMap.range X.d) (by simp)
      (fun x y => Submodule.add_mem _) x ?_
    intro i
    obtain ⟨y, _, e⟩ := s i (show X.cx.proj i x ∈ X.cx.cycles i from
      ⟨X.cx.mem_component.mpr (X.cx.proj_idempotent ..), X.stable_cycles i x h⟩)
    exact ⟨y, e⟩
  · intro s i x h
    obtain ⟨y, hy⟩ := s h.2
    use X.cx.proj (i-step) y, X.cx.mem_component.mpr (X.cx.proj_idempotent ..)
    rw [X.proj_d, hy, sub_add_cancel, X.cx.mem_component.mp h.1]

lemma contraction₀ (s : X.cx.Acyclic) :
    ∃ S : X →ₗ[ℂ] X, ∀ x, X.d (S x) + S (X.d x) = x := by
  let f := X.d.codRestrict X.cycles (fun x => X.dd x)
  have ho : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := X.ungraded.mp s hx
    exact ⟨y, Subtype.ext hy⟩
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ho)

  have e (x) : X.d (g x) = (x : X.cycles).val := congrArg Subtype.val (DFunLike.congr_fun hg x)
  let q := (LinearMap.id (R := ℂ) (M := X) - g ∘ₗ f).codRestrict X.cycles fun x => by
    change X.d (x - g (f x)) = 0; rw [map_sub, e]; exact sub_self _
  use g.comp q
  intro x
  have w : q (X.d x) = f x := by
    apply Subtype.ext; change X.d x - g (f (X.d x)) = X.d x
    rw [show f (X.d x) = 0 from Subtype.ext (X.dd _), map_zero, sub_zero]
  rw [LinearMap.comp_apply, e, LinearMap.comp_apply, w]
  exact sub_add_cancel ..

/-- A graded linear contracting homotopy. -/
lemma contraction (s : X.cx.Acyclic) :
    ∃ S : X →ₗ[ℂ] X, (∀ ⦃i x⦄, x ∈ X.G i → S x ∈ X.G (i-step))
      ∧ (∀ x, X.d (S x) + S (X.d x) = x) := by
  obtain ⟨S, h⟩ := X.contraction₀ s
  let a := X.cx.sumMaps (fun i => (X.cx.proj (i-step)).comp S)
  have u {i x} (hx : x ∈ X.G i) : a x = X.cx.proj (i-step) (S x) :=
    X.cx.sumMaps_apply hx (fun i => (X.cx.proj (i-step)).comp S)
  use a
  refine ⟨fun i x hx => by rw [u hx]; exact X.cx.mem_component.mpr (X.cx.proj_idempotent ..), fun x => ?_⟩
  induction x using X.cx.toGrading.induction with
  | H i x hx =>
    rw [u hx, u (X.cx.d_mem hx), X.proj_d, sub_add_cancel, add_sub_cancel_right,
      ← map_add, h, X.cx.mem_component.mp hx]
  | A x y hx hy =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, hx, hy]

end Cochain

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
open Function
open scoped Classical
noncomputable section

namespace Cochain.Truncation

variable (C : Cochain)
open OAI.Algebra.BigradedComplex.Grading

private def nonpositive : Submodule ℂ C :=
  (⨅ j : {j : Degree// 0 < j.1}, LinearMap.ker (C.cx.proj j.val))

lemma mem_nonpositive_iff (x : C) :
    x ∈ nonpositive C ↔ ∀ j : Degree, 0 < j.1 → C.cx.proj j x = 0 := by
  simp [nonpositive]

lemma homogeneous_mem_iff (x j) (h : x ∈ C.G j) : x ∈ nonpositive C ↔ j.1 ≤ 0  ∨ x = 0 := by
  rw [mem_nonpositive_iff]; constructor
  · intro u; by_cases p : j.1 ≤ 0 ; exact Or.inl p
    exact Or.inr ((C.cx.mem_component.mp h).symm.trans (u j (not_le.mp p)))
  rintro (h'|rfl) k y; exact C.cx.proj_eq_zero_of_ne (by intro e; rw [e] at y; omega) h; exact map_zero _

def truncatedSpace : Submodule ℂ C := nonpositive C ⊓ (nonpositive C).comap C.d

lemma mem_of_neg {x : C} {j : Degree} (e : j.1 < 0) (u : x ∈ C.G j) : x ∈ truncatedSpace C :=
   ⟨(homogeneous_mem_iff C x j u).2 (.inl (le_of_lt e)),
     (homogeneous_mem_iff C _ (j+step) (C.cx.d_mem u)).2 (.inl (by change j.1+1 ≤ 0;omega))⟩

lemma mem_of_cycle_nonpos {x : C} {j : Degree} (e : j.1 ≤ 0) (u : x ∈ C.cx.cycles j) :
    x ∈ truncatedSpace C :=
  ⟨(homogeneous_mem_iff C x j u.1).2
      (.inl
        e), by change C.d x ∈ nonpositive C; rw [show C.d x = 0 from u.2]; exact (nonpositive C).zero_mem⟩

lemma eq_zero_of_pos {x : C} {j : Degree} (h : x ∈ truncatedSpace C) (e : 0 < j.1) (u : x ∈ C.G j) :
    x = 0 :=
  ((homogeneous_mem_iff C x j u).1 h.1).resolve_left (not_le.mpr e)

lemma lift_mem {x : C} (h : x ∈ truncatedSpace C) : C.d x ∈ truncatedSpace C :=
  ⟨h.2, show C.d (C.d x) ∈ nonpositive C from (C.dd x).symm ▸ (nonpositive C).zero_mem⟩

lemma stable : C.cx.IsGraded (truncatedSpace C) := by
 intro j x h; refine ⟨(mem_nonpositive_iff C _).2 ?_, show C.d (C.cx.proj j x) ∈ nonpositive C from (mem_nonpositive_iff ..).2 ?_⟩
 · intro k v; by_cases e : j = k; rw [e, C.cx.proj_idempotent]; exact (mem_nonpositive_iff ..).1 h.1 k v
   exact C.cx.proj_orthogonal k j x (Ne.symm e)
 intro k v; rw [C.proj_d]; by_cases w : k = j+step; rw [← w, C.cx.proj_idempotent]; exact (mem_nonpositive_iff ..).1 (show _ from h.2) k v
 exact C.cx.proj_orthogonal _ _ _ w

def truncate : Cochain where
 V := truncatedSpace C
 cx := {
   C.cx.restrict (stable C) with
   d := C.d.restrict (q := truncatedSpace C) (fun _x => lift_mem C)
   d_sq x := Subtype.ext (C.dd x)
   d_mem := @fun _j _x u => (Grading.mem_restrict _ ..).2 (C.cx.d_mem ((Grading.mem_restrict _ ..).1 u)) }

def inclusion : Hom (truncate C) C where
 map := (truncatedSpace C).subtype
 preservesDegree := @fun _i _x h => (C.cx.mem_restrict (stable C)).1 h
 comm _x := rfl

lemma mem_grade {x : truncatedSpace C} {i} (h : x.val ∈ C.G i) : x ∈ (truncate C).G i :=
  (C.cx.mem_restrict (stable C)).2 h

lemma truncated_eq_zero_of_pos {x : truncate C} {i} (h : x ∈ (truncate C).G i) (e : 0 < i.1) :
    x = 0 :=
  Subtype.ext (eq_zero_of_pos C x.2 e ((inclusion C).preservesDegree h))

lemma inclusion_injective (i) : Injective ((inclusion C).cohomologyMap i) := by
 apply ((inclusion C).injective_iff i).2
 rintro ⟨x, hx⟩ h ⟨y, k, w⟩
 by_cases e : i.1 ≤ 0
 · have m : y ∈ truncatedSpace C := mem_of_neg C (j := i-step) (by change i.1-1 < 0; omega) k
   exact ⟨⟨y, m⟩, mem_grade C k, Subtype.ext w⟩
 let r : (⟨x, hx⟩ : truncatedSpace C) = 0 :=
   truncated_eq_zero_of_pos C (x := ⟨x, hx⟩) h.1 (not_le.mp e)
 exact r ▸ ( ((truncate C).cx.boundaries i).zero_mem)

lemma inclusion_surjective {i : Degree} (h : i.1 ≤ 0) :
    Surjective ((inclusion C).cohomologyMap i) := by
 intro y; obtain ⟨x, k, rfl⟩ := C.cx.exists_representative i y
 let z : truncatedSpace C := ⟨x, mem_of_cycle_nonpos C h k⟩
 exact ⟨(truncate C).cx.cycleClass (i := i) z ⟨mem_grade C k.1, Subtype.ext k.2⟩, rfl⟩

lemma inclusion_quasi (e : ∀ i : Degree, 0 < i.1→ Subsingleton (C.cx.Cohomology i)) :
    (inclusion C).QuasiIso :=
 fun i => ⟨inclusion_injective C i, Or.elim (le_or_gt i.1 0) (inclusion_surjective C)
     (fun h _x => ⟨0, (e i h).allEq _ _⟩)⟩

end Cochain.Truncation

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG.Cochain.GradedProduct

noncomputable section
open OAI.Algebra.BigradedComplex Submodule

variable {ι : Type} (X : ι → Cochain)

private def pointwiseDifferential : ((i : ι) → (X i).V) →ₗ[ℂ] ((i : ι) → (X i).V) :=
 LinearMap.pi (fun i => (X i).d.comp (LinearMap.proj i))

private def homogeneous (d : Degree) : Submodule ℂ ((i : ι) → (X i).V) :=
 Submodule.pi Set.univ (fun i => (X i).G d)

private lemma homogeneous_mem (x : (i : ι) → (X i).V) (j : Degree) :
    x ∈ homogeneous X j ↔ ∀ i, x i ∈ (X i).G j := by
  simp [homogeneous]

/-- Total (finite-degree-support) underlying submodule. -/
def gradedSpan := ⨆ d, homogeneous X d

private def project (d : Degree) : ((i : ι) → (X i).V) →ₗ[ℂ] gradedSpan X :=
  (LinearMap.pi (fun i => ((X i).cx.proj d).comp (LinearMap.proj i))).codRestrict _ (fun x => by
    refine le_iSup (homogeneous X) d ?_
    rw [homogeneous_mem]; exact fun i => LinearMap.mem_range_self _ _)

def levels : Grading ℂ (gradedSpan X) where
  proj d := (project X d).comp (gradedSpan X).subtype
  proj_idempotent d x := by
    apply Subtype.ext (funext fun i => (X i).cx.proj_idempotent d (x.val i))
  proj_orthogonal i j x ne := by
    apply Subtype.ext (funext fun d => (X d).cx.proj_orthogonal i j (x.val d) ne)
  spans P add mem x := by
    rcases x with ⟨x, hx⟩
    change x ∈ ⨆ d, homogeneous X d at hx
    induction hx using Submodule.iSup_induction' with
    | mem j x hx =>
      refine mem j ⟨x, _⟩ (Subtype.ext (funext fun i => ?_))
      exact (X i).cx.mem_component.mp ((homogeneous_mem X x j).mp hx i)
    | zero => exact mem (0:Degree) 0 (map_zero _)
    | add x y _ _ hi hj => exact add hi hj

lemma degree (j : Degree) (x : (gradedSpan X)) :
    x ∈ (levels X).component j ↔ ∀ i, x.val i ∈ (X i).G j := by
 rw [(levels X).mem_component]
 constructor
 · intro h i
   exact (X i).cx.mem_component.mpr (congrArg (fun p : (gradedSpan X) => p.val i) h)
 exact fun h => Subtype.ext (funext fun i => (X i).cx.mem_component.mp (h i))

lemma mem_span (x : (i : ι) → (X i).V) (j) (h : ∀ i, x i ∈ (X i).G j) :
    x ∈ gradedSpan X := le_iSup (homogeneous X) j ((homogeneous_mem X x j).mpr h)

private lemma d_mem_span (x : gradedSpan X) : pointwiseDifferential X x ∈ gradedSpan X := by
 rcases x with ⟨x, hx⟩
 change pointwiseDifferential X x ∈ gradedSpan X
 change x ∈ ⨆ d, homogeneous X d at hx
 induction hx using Submodule.iSup_induction' with
 | mem j x h => exact mem_span X _ (j+step) (fun i => (X i).cx.d_mem ((homogeneous_mem X x j).mp h i))
 | zero => simp
 | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

def product : Cochain := bundle ({ levels X with
 d := ((pointwiseDifferential X).comp (gradedSpan X).subtype).codRestrict (gradedSpan X)
   (d_mem_span X)
 d_sq x := by apply Subtype.ext (funext fun i => (X i).cx.d_sq _)
 d_mem j x h := (degree X _ _).mpr (fun i => (X i).cx.d_mem ((degree X _ _).mp h i))
} : Complex ℂ (gradedSpan X))

def ev (x : product X) (i : ι) : X i := (x : gradedSpan X).val i

@[simp] lemma ev_d (x : product X) (i : ι) : ev X ((product X).d x) i = (X i).d (ev X x i) := rfl

lemma mem_deg {j x} : x ∈ (product X).G j ↔ ∀ i, ev X x i ∈ (X i).G j := degree X j x

lemma ext {x y : product X} (h : ∀ i, ev X x i = ev X y i) : x = y := Subtype.ext (funext h)

def coord (i : ι) : Hom (product X) (X i) where
  map := (LinearMap.proj i).comp (gradedSpan X).subtype
  preservesDegree _ _ h := (mem_deg X).mp h i
  comm _ := rfl

variable {X} {P : Cochain} (f : ∀ i, Hom P (X i))

def collect : Hom P (product X) where
  map := (LinearMap.pi (fun i => (f i).map)).codRestrict _ (fun x => by
    change LinearMap.pi _ x ∈ gradedSpan X
    induction x using P.cx.toGrading.induction with
    | H j x hx => exact mem_span X _ j (fun i => (f i).preservesDegree hx)
    | A x y hx hy => rw [map_add]; exact add_mem hx hy)
  preservesDegree j x hx := (degree X j _).mpr (fun i => (f i).preservesDegree hx)
  comm x := by apply ext X (fun i => ?_); exact (f i).comm x

@[simp] lemma collect_ev (x) (i) : ev X (collect f x) i = f i x := rfl

variable (X)
/-- A tuple at one weight. -/
def tuple (j : Degree) (x : (i : ι) → X i) (hx : ∀ i, x i ∈ (X i).G j) : product X :=
 ⟨x, mem_span X x j hx⟩

lemma tuple_in (j : Degree) (x : (i : ι) → X i) (hx : ∀ i, x i ∈ (X i).G j) :
    tuple X j x hx ∈ (product X).G j := (mem_deg X).mpr hx

@[simp] lemma tuple_ev (j : Degree) (x : (i : ι) → X i) (hx : ∀ i, x i ∈ (X i).G j) (i : ι) :
    ev X (tuple X j x hx) i = x i := rfl

theorem boundaries (j : Degree) {x : product X} :
    x ∈ (product X).cx.boundaries j ↔ ∀ i, ev X x i ∈ (X i).cx.boundaries j := by
 constructor
 · exact fun h i => (coord X i).maps_boundaries h
 intro h
 classical
 choose w hw e using fun i => ((X i).cx.mem_boundaries).mp (h i)
 refine ⟨tuple X (j-step) w hw, tuple_in X _ w hw, ?_⟩
 exact ext X (fun i => e i)

def cohomologyMap (j : Degree) :
    (product X).cx.Cohomology j →ₗ[ℂ] ((i : ι) → (X i).cx.Cohomology j) :=
  LinearMap.pi fun i => (coord X i).cohomologyMap j

def cohomologyEquiv (j : Degree) :
    (product X).cx.Cohomology j ≃ₗ[ℂ] ((i : ι) → (X i).cx.Cohomology j) :=
 LinearEquiv.ofBijective (cohomologyMap X j) ⟨LinearMap.ker_eq_bot.mp
     (le_antisymm (fun w (hw : cohomologyMap X j w = 0) => by
   obtain ⟨z, h, rfl⟩ := (product X).cx.exists_representative j w
   apply (Submodule.mem_bot ℂ).mpr
   refine ((product X).cx.cycleClass_eq_zero_iff h).mpr ((boundaries X j).mpr fun i => ?_)
   apply ((X i).cx.cycleClass_eq_zero_iff ((coord X i).maps_cycles h)).mp
   exact congrFun hw i) bot_le),
   fun y => by
     classical
     choose z g k using fun i => (X i).cx.exists_representative j (y i)
     have h (i : ι) : z i ∈ (X i).G j := (g i).1
     let x := tuple X j z h
     have hx : x ∈ (product X).cx.cycles j := ⟨tuple_in X j z h, show (product X).d x = 0 from
       ext X fun i => ((X i).cx.mem_cycles.mp (g i)).2⟩
     exact ⟨(product X).cx.cycleClass x hx, funext fun i => k i⟩⟩

/-- Map families degree preserving. -/
def map {Y : ι → Cochain} (f : ∀ i, Hom (X i) (Y i)) : Hom (product X) (product Y) :=
 collect (fun i => (f i).comp (coord X i))

lemma map_nat {Y : ι → Cochain} (f : ∀ i, Hom (X i) (Y i)) (j : Degree) (x) (i : ι) :
 cohomologyEquiv Y j ((map X f).cohomologyMap j x) i = (f i).cohomologyMap j
   (cohomologyEquiv X j x i) := by
 obtain ⟨z, w, rfl⟩ := (product X).cx.exists_representative j x
 rfl

theorem quasi_map {Y : ι → Cochain} (f : ∀ i, Hom (X i) (Y i)) (a : ∀ i, (f i).QuasiIso) :
    (map X f).QuasiIso := by
 intro j
 constructor
 · intro x y s
   apply (cohomologyEquiv X j).injective
   funext i
   apply (a i j).1
   rw [← map_nat, ← map_nat, s]
 · intro x
   classical
   choose z hz using fun i => (a i j).2 (cohomologyEquiv Y j x i)
   obtain ⟨p, hp⟩ := (cohomologyEquiv X j).surjective z
   exact ⟨p, (cohomologyEquiv Y j).injective (funext fun i => by rw [map_nat X f j p i, hp]; exact hz i)⟩

end

end OAI.CategoryTheory.BigradedDG.Cochain.GradedProduct
