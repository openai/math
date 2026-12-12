import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
The differential has bidegree (1,0). The first coordinate governs signs, and the sum of the
coordinates governs lower bounds on cohomology.
-/

/-! ## Bigraded complexes -/

namespace OAI.Algebra.BigradedComplex

noncomputable section

abbrev Degree := ℤ × ℤ

abbrev step : Degree := (1, 0)

def totalDegree (i : Degree) : ℤ := i.1 + i.2

@[simp] lemma totalDegree_step : totalDegree step = 1 := rfl

lemma totalDegree_add (i j : Degree) : totalDegree (i+j) = totalDegree i + totalDegree j := by
  simp [totalDegree]; omega

lemma totalDegree_sub (i j : Degree) : totalDegree (i-j) = totalDegree i - totalDegree j := by
  simp [totalDegree]; omega

variable {k M N P : Type*} [Field k] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module k M] [Module k N] [Module k P]

variable (k) in
def sign (i : Degree) := (-1 : k)^i.1

@[simp] lemma sign_zero : sign k 0 = 1 := by simp [sign]

@[simp] lemma sign_step : sign k step = -1 := zpow_one _

lemma sign_add (i j) : sign k (i+j) = sign k i * sign k j := by simp [sign, zpow_add₀]

lemma sign_sq (i) : sign k i * sign k i = 1 := by
  unfold sign; rw [neg_one_zpow_eq_ite]; split <;> simp

@[simp] lemma sign_neg (i) : sign k (-i) = sign k i := by
  unfold sign; rw [Prod.fst_neg, zpow_neg]; rw [neg_one_zpow_eq_ite]; split <;> simp

lemma sign_sub (i j) : sign k (i-j) = sign k i * sign k j := by
  rw [sub_eq_add_neg, sign_add, sign_neg]

variable {i j : Degree} {x y : M}

variable (k M) in
structure Grading where
  proj : Degree → M →ₗ[k] M
  proj_idempotent : ∀ i x, proj i (proj i x) = proj i x
  proj_orthogonal : ∀ i j x, i ≠ j → proj i (proj j x) = 0
  /-- Induction via finite sums of homogeneous terms. -/
  spans : ∀ p : M → Prop, (∀ ⦃x y⦄, p x → p y → p (x+y)) →
    (∀ i x, proj i x = x → p x) → ∀ x, p x

namespace Grading
variable (C : Grading k M)

/-- Homogeneous elements at `i`. -/
def component (i : Degree) := LinearMap.range (C.proj i)

lemma mem_component : x ∈ C.component i ↔ C.proj i x = x :=
  ⟨by rintro ⟨x, rfl⟩; apply C.proj_idempotent, fun h => ⟨_, h⟩⟩

lemma proj_eq_zero_of_ne (h : i ≠ j) (e : x ∈ C.component j) : C.proj i x = 0 := by
  rw [← C.mem_component.mp e]; exact C.proj_orthogonal i j x h

@[elab_as_elim]
lemma induction (x : M) {p : M → Prop} (H : ∀ i x, x ∈ C.component i → p x)
    (A : ∀ x y, p x → p y → p (x+y)) : p x := C.spans p (@fun x y => A x y)
      (fun i x h => H i x (C.mem_component.mpr h)) x

lemma hom_ext {f g : M →ₗ[k] N} (h : ∀ i x, x ∈ C.component i → f x = g x) : f = g := by
  ext x; induction x using C.induction with
  | H i x hx => exact h i x hx
  | A x y u v => rw [map_add,map_add,u,v]

end Grading

variable (k M) in
structure Complex extends Grading k M where
  d : M →ₗ[k] M
  d_sq : ∀ x, d (d x) = 0
  d_mem : ∀ ⦃i x⦄, x ∈ toGrading.component i → d x ∈ toGrading.component (i+step)

namespace Complex
variable (C : Complex k M)

abbrev cycles (i : Degree) := C.component i ⊓ LinearMap.ker C.d

def boundaries (i : Degree) := (C.component (i-step)).map C.d

lemma d_mem_component {i j : Degree} (e : j = i+step) (h : x ∈ C.component i) :
    C.d x ∈ C.component j :=
  e.symm ▸ C.d_mem h

lemma boundaries_le_cycles (i) : C.boundaries i ≤ C.cycles i := by
  rintro _ ⟨x, h, rfl⟩; exact ⟨C.d_mem_component (by simp) h, C.d_sq _⟩

lemma mem_boundaries : x ∈ C.boundaries i ↔ ∃ y ∈ C.component (i-step), C.d y = x := Iff.rfl

lemma d_mem_boundaries {j : Degree} (e : i = j+step) (h : x ∈ C.component j) :
    C.d x ∈ C.boundaries i := by
  rw [C.mem_boundaries]; exact ⟨x, by rwa [e, add_sub_cancel_right], rfl⟩

lemma d_mem_cycles {j : Degree} (e : i = j+step) (h : x ∈ C.component j) : C.d x ∈ C.cycles i :=
  C.boundaries_le_cycles _ (C.d_mem_boundaries e h)

lemma mem_cycles : x ∈ C.cycles i ↔ x ∈ C.component i ∧ C.d x = 0 := Iff.rfl

def boundariesInCycles (i : Degree) := (C.boundaries i).comap (C.cycles i).subtype

abbrev Cohomology (i : Degree) := C.cycles i ⧸ (C.boundariesInCycles i)

def quotientMap (i : Degree) : C.cycles i →ₗ[k] C.Cohomology i := (C.boundariesInCycles i).mkQ

def cycleClass (x : M) (h : x ∈ C.cycles i) := C.quotientMap i ⟨x, h⟩

lemma exists_representative (i) (z : C.Cohomology i) : ∃ x h, C.cycleClass x h = z := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective (C.boundariesInCycles i) z
  exact ⟨x, hx, rfl⟩

lemma cycleClass_eq_iff (hx : x ∈ C.cycles i) (hy : y ∈ C.cycles i) :
    C.cycleClass x hx = C.cycleClass y hy ↔ x-y ∈ C.boundaries i := by
  rw [cycleClass, cycleClass, ← sub_eq_zero, ← map_sub]; exact Submodule.Quotient.mk_eq_zero _

lemma cycleClass_eq_zero_iff (hx : x ∈ C.cycles i) : C.cycleClass x hx = 0 ↔ x ∈ C.boundaries i :=
  Submodule.Quotient.mk_eq_zero _

@[simp] lemma cycleClass_zero (i : Degree) (h) : C.cycleClass (i := i) 0 h = 0 := map_zero _

lemma cycleClass_sub {x y} (hx : x ∈ C.cycles i) (hy : y ∈ C.cycles i) :
    C.cycleClass (x - y) ((C.cycles i).sub_mem hx hy) = C.cycleClass x hx - C.cycleClass y hy :=
  map_sub (C.quotientMap i) ⟨x, hx⟩ ⟨y, hy⟩

lemma subsingleton_cohomology_iff :
    Subsingleton (C.Cohomology i) ↔ C.cycles i ≤ C.boundaries i := by
  constructor
  · intro e x hx; exact (C.cycleClass_eq_zero_iff hx).1 (Subsingleton.elim ..)
  · intro e; constructor; intro x y
    obtain ⟨x, hx, rfl⟩ := C.exists_representative i x; obtain ⟨y, hy, rfl⟩ := C.exists_representative i y
    exact (C.cycleClass_eq_iff hx hy).2 ((C.boundaries i).sub_mem (e hx) (e hy))

def VanishesBelow (j : ℤ) : Prop := ∀ ⦃i⦄, totalDegree i < j → C.cycles i ≤ C.boundaries i

def Acyclic : Prop := ∀ i, C.cycles i ≤ C.boundaries i

lemma vanishesBelow_iff (j) :
    C.VanishesBelow j ↔ ∀ i, totalDegree i < j → Subsingleton (C.Cohomology i) := by
  simp only [VanishesBelow, subsingleton_cohomology_iff]

lemma acyclic_iff : C.Acyclic ↔ ∀ i, Subsingleton (C.Cohomology i) := by
  simp only [Acyclic, subsingleton_cohomology_iff]

end Complex
variable (C : Complex k M) (D : Complex k N) (E : Complex k P)

structure CochainMap where
  map : M →ₗ[k] N
  preservesDegree : ∀ ⦃i x⦄, x ∈ C.component i → map x ∈ D.component i
  comm : ∀ x, map (C.d x) = D.d (map x)

namespace CochainMap
variable {C D E}

instance : FunLike (CochainMap C D) M N where
  coe f := f.map
  coe_injective := by intro f g h; cases f; cases g; congr; exact DFunLike.coe_injective h

@[simp] lemma map_coe (f : CochainMap C D) : ⇑f.map = f := rfl

variable (f g : CochainMap C D)

lemma maps_cycles (h : x ∈ C.cycles i) : f x ∈ D.cycles i :=
  ⟨f.preservesDegree h.1, by
    change D.d (f.map x) = 0
    rw [← f.comm, (C.mem_cycles.mp h).2, map_zero]⟩

lemma maps_boundaries (h : x ∈ C.boundaries i) : f x ∈ D.boundaries i := by
  obtain ⟨y, hy, rfl⟩ := (C.mem_boundaries).mp h
  exact ⟨_, f.preservesDegree hy, (f.comm _).symm⟩

def cohomologyMap (i : Degree) : C.Cohomology i →ₗ[k] D.Cohomology i :=
  (C.boundariesInCycles i).mapQ (D.boundariesInCycles i) (f.map.restrict (p := C.cycles i)
      (q := D.cycles i) (fun _ h => f.maps_cycles h))
    (fun _ h => f.maps_boundaries h)

@[simp] lemma cohomologyMap_class (hx : x ∈ C.cycles i) :
    f.cohomologyMap i (C.cycleClass x hx) = D.cycleClass (f x) (f.maps_cycles hx) := rfl

protected def comp (e : CochainMap D E) (f : CochainMap C D) : CochainMap C E where
  map := e.map.comp f.map
  preservesDegree _ _ h := e.preservesDegree (f.preservesDegree h)
  comm x := (congrArg e.map (f.comm x)).trans (e.comm (f x))

@[simp] lemma comp_apply (l : CochainMap D E) (x) : l.comp f x = l (f x) := rfl

lemma cohomologyMap_comp (e : CochainMap D E) (i) :
    (e.comp f).cohomologyMap i = (e.cohomologyMap i).comp (f.cohomologyMap i) := by
  apply LinearMap.ext; intro x; obtain ⟨x, h, rfl⟩ := C.exists_representative i x; rw [LinearMap.comp_apply, f.cohomologyMap_class]; rfl

def id (C : Complex k M) : CochainMap C C where
  map := LinearMap.id; preservesDegree _ _ h := h; comm _ := rfl

@[simp] lemma id_apply (x : M) : CochainMap.id C x = x := rfl

@[simp] lemma cohomologyMap_id (i) (C : Complex k M) : (id C).cohomologyMap i = LinearMap.id := by
  apply LinearMap.ext; intro x; obtain ⟨x, h, rfl⟩ := C.exists_representative i x; rfl

instance : Zero (CochainMap C D) := ⟨0, by simp, by simp⟩

@[simp] lemma zero_apply (x) : (0 : CochainMap C D) x = 0 := rfl

protected def sub : CochainMap C D where
  map := f.map - g.map
  preservesDegree _ _ h := (D.component _).sub_mem (f.preservesDegree h) (g.preservesDegree h)
  comm x := by rw [LinearMap.sub_apply,LinearMap.sub_apply,f.comm,g.comm,map_sub]

@[simp] lemma sub_apply (x) : f.sub g x = f x - g x := rfl

def QuasiIso := ∀ i, Function.Bijective (f.cohomologyMap i)

lemma injective_iff (i) :
    Function.Injective (f.cohomologyMap i) ↔ ∀ x ∈ C.cycles i, f x ∈ D.boundaries i → x ∈
      C.boundaries i := by
  constructor
  · intro hh x hx hy
    apply (C.cycleClass_eq_zero_iff hx).mp; apply hh
    rwa [map_zero, cohomologyMap_class, D.cycleClass_eq_zero_iff]
  · intro w; apply LinearMap.ker_eq_bot.mp; apply le_antisymm _ bot_le
    intro x hx; obtain ⟨x, hh, rfl⟩ := C.exists_representative i x
    rw [LinearMap.mem_ker, cohomologyMap_class, D.cycleClass_eq_zero_iff] at hx; rw [Submodule.mem_bot, C.cycleClass_eq_zero_iff]; exact w _ hh hx

lemma surjective_iff (i) : Function.Surjective (f.cohomologyMap i) ↔
    ∀ y ∈ D.cycles i, ∃ x ∈ C.cycles i, f x - y ∈ D.boundaries i := by
  constructor
  · intro h y hy; obtain ⟨x, hx⟩ := h (D.cycleClass y hy); obtain ⟨x, e, rfl⟩ := C.exists_representative i x
    rw [cohomologyMap_class, D.cycleClass_eq_iff] at hx; exact ⟨x, e, hx⟩
  · intro h y; obtain ⟨y, hy, rfl⟩ := D.exists_representative i y; obtain ⟨x, e, w⟩ := h _ hy
    exact ⟨C.cycleClass x e, (f.cohomologyMap_class e).trans
        ((D.cycleClass_eq_iff (f.maps_cycles e) hy).mpr w)⟩

lemma vanishesBelow_of_quasiIso {j} (h : f.QuasiIso) (e : D.VanishesBelow j) :
    C.VanishesBelow j := by
  intro i hi x hx; exact (f.injective_iff i).mp (h i).1 x hx (e hi (f.maps_cycles hx))

lemma quasiIso_id (C : Complex k M) : (CochainMap.id C).QuasiIso := by
  intro i; rw [cohomologyMap_id]; exact Function.bijective_id

lemma quasiIso_comp (u : CochainMap D E) (v : f.QuasiIso) (w : u.QuasiIso) :
    (u.comp f).QuasiIso := by
  intro i; rw [cohomologyMap_comp]; exact (w i).comp (v i)

end CochainMap
end

end OAI.Algebra.BigradedComplex

/-! ## Degree bounds using the cone -/

namespace OAI.Algebra.BigradedComplex

noncomputable section
open Function
variable {k M N P Q : Type*} [Field k] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module k M] [Module k N] [Module k P]
  [AddCommGroup Q] [Module k Q]
variable {C : Complex k M} {D : Complex k N} {E : Complex k P} {F : Complex k Q}

namespace Grading
variable (A : Grading k M) (B : Grading k N)

def prod : Grading k (M × N) where
  proj i := (A.proj i).prodMap (B.proj i)
  proj_idempotent := by simp [LinearMap.prodMap_apply,A.proj_idempotent,B.proj_idempotent]
  proj_orthogonal := by
    rintro i j ⟨x, y⟩ e; simp [LinearMap.prodMap_apply, A.proj_orthogonal i j x e, B.proj_orthogonal i j y e]
  spans := by
    intro p a c z
    have hx (x : M) : p (x, 0) := A.induction x
      (fun i x e => c i _ (by simp [LinearMap.prodMap_apply, A.mem_component.mp e]))
      (fun x y e f => by simpa using a e f)
    have hy (y : N) : p (0, y) := B.induction y
      (fun i y e => c i _ (by simp [LinearMap.prodMap_apply, B.mem_component.mp e]))
      (fun x y e f => by simpa using a e f)
    simpa using a (hx z.1) (hy z.2)

lemma mem_prod {z : M × N} {i} :
    z ∈ (A.prod B).component i ↔ z.1 ∈ A.component i ∧ z.2 ∈ B.component i := by
  rw [(A.prod B).mem_component, A.mem_component, B.mem_component, Prod.ext_iff]; rfl

/-- Shift *down* in homological grading. -/
def suspension : Grading k M where
  proj i := A.proj (i+step)
  proj_idempotent _ := A.proj_idempotent _
  proj_orthogonal i j x e := A.proj_orthogonal _ _ x (by simpa using e)
  spans p a c x := A.spans p (@a) (fun i x e => c (i-step) x (by rwa [sub_add_cancel])) x

end Grading

namespace CochainMap

lemma eq_of_apply_eq {f g : CochainMap C D} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

variable (f : CochainMap C D)

@[simp] lemma map_zero : f 0 = 0 := f.map.map_zero

@[simp] lemma map_neg (x) : f (-x) = -f x := _root_.map_neg f.map x

@[simp] lemma map_add (x y) : f (x+y) = f x + f y := _root_.map_add f.map x y

@[simp] lemma map_sub (x y) : f (x-y) = f x - f y := _root_.map_sub f.map x y

@[simp] lemma map_smul (x) (a : k) : f (a • x) = a • f x := _root_.map_smul f.map a x

lemma commute_d (x) : f (C.d x) = D.d (f x) := f.comm x

end CochainMap

structure Iso (C : Complex k M) (D : Complex k N) where
  hom : CochainMap C D
  inv : CochainMap D C
  inv_hom_apply x : inv (hom x) = x
  hom_inv_apply x : hom (inv x) = x

namespace Iso

variable (f : Iso C D)

protected def symm : Iso D C := ⟨f.inv, f.hom, f.hom_inv_apply, f.inv_hom_apply⟩

lemma inv_comp_hom : f.inv.comp f.hom = .id C := CochainMap.eq_of_apply_eq f.inv_hom_apply

lemma hom_comp_inv : f.hom.comp f.inv = .id D := CochainMap.eq_of_apply_eq f.hom_inv_apply

protected def trans (g : Iso D E) : Iso C E where
  hom := g.hom.comp f.hom
  inv := f.inv.comp g.inv
  inv_hom_apply x := by simp [f.inv_hom_apply,g.inv_hom_apply]
  hom_inv_apply x := by simp [f.hom_inv_apply,g.hom_inv_apply]

lemma quasiIso : f.hom.QuasiIso := by
  intro i
  have h : Function.LeftInverse (f.inv.cohomologyMap i) (f.hom.cohomologyMap i) := fun x => by
    have e := f.hom.cohomologyMap_comp f.inv i; rw [f.inv_comp_hom, CochainMap.cohomologyMap_id] at e
    exact DFunLike.congr_fun e.symm x
  have l : Function.RightInverse (f.inv.cohomologyMap i) (f.hom.cohomologyMap i) := fun x => by
    have e := f.inv.cohomologyMap_comp f.hom i; rw [f.hom_comp_inv, CochainMap.cohomologyMap_id] at e
    exact DFunLike.congr_fun e.symm x
  exact ⟨h.injective, l.surjective⟩

include f
lemma vanishesBelow {j} (h : C.VanishesBelow j) : D.VanishesBelow j :=
  f.inv.vanishesBelow_of_quasiIso f.symm.quasiIso h

lemma acyclic (h : C.Acyclic) : D.Acyclic := by
  intro i
  exact f.vanishesBelow (h := @fun j' _ => h j') (j := totalDegree i + 1) (lt_add_one _)

end Iso
namespace CochainMap
variable (f : CochainMap C D)

def cone : Complex k (M × N) where
  toGrading := C.suspension.prod D.toGrading
  d := (-C.d ∘ₗ LinearMap.fst k M N).prod (f.map.coprod D.d)
  d_sq x := by simp [Complex.d_sq,f.commute_d]
  d_mem {i} x h :=
    (Grading.mem_prod ..).mpr ⟨(C.component _).neg_mem (C.d_mem ((C.suspension.mem_prod _).mp h).1),
      (D.component _).add_mem (f.preservesDegree ((C.suspension.mem_prod _).mp h).1) (D.d_mem ((C.suspension.mem_prod _).mp h).2)⟩

variable {i : Degree} {r s : M × N}

lemma mem_cone_component :
    r ∈ f.cone.component i ↔ r.1 ∈ C.component (i+step) ∧ r.2 ∈ D.component i :=
  Grading.mem_prod _ _

@[simp] lemma cone_d_apply (x : M × N) : f.cone.d x = (- C.d x.1, f x.1 + D.d x.2) := rfl

lemma mem_cone_cycles :
    r ∈ f.cone.cycles i ↔ r.1 ∈ C.cycles (i+step) ∧ r.2 ∈ D.component i ∧ f r.1 + D.d r.2 = 0 := by
  rw [Complex.mem_cycles, mem_cone_component, cone_d_apply, Complex.mem_cycles]; simp only [Prod.mk_eq_zero, neg_eq_zero]; tauto

lemma mem_cone_boundaries :
    r ∈ f.cone.boundaries i ↔ ∃ x ∈ C.component i, ∃ y ∈ D.component (i-step),
    r.1 = - C.d x ∧ r.2 = f x + D.d y := by
  rw [Complex.mem_boundaries]; constructor
  · rintro ⟨⟨x, y⟩, hx, rfl⟩
    have hh := f.mem_cone_component.mp hx
    refine ⟨x, ?_, y, hh.2, rfl, rfl⟩; rw [sub_add_cancel] at hh; exact hh.1
  · rintro ⟨x, hx, y, hy, he, hf⟩
    refine ⟨(x, y), f.mem_cone_component.mpr ⟨?_, hy⟩, Prod.ext he.symm hf.symm⟩
    simpa using hx

/-- Inclusion from target into cone. -/
def coneInclusion : CochainMap D f.cone where
  map := LinearMap.inr ..
  preservesDegree i x h := f.mem_cone_component.mpr ⟨Submodule.zero_mem _, h⟩
  comm x := by simp

@[simp] lemma coneInclusion_apply (x) : f.coneInclusion x = (0, x) := rfl

/-- The kernel of the map into the cone is the image of the cohomology map. -/
lemma coneInclusion_mem_boundaries {x : N} (_ : x ∈ D.cycles i) :
    f.coneInclusion x ∈ f.cone.boundaries i ↔
    ∃ w ∈ C.cycles i, f w - x ∈ D.boundaries i := by
  rw [mem_cone_boundaries]; constructor
  · rintro ⟨w, hw, y, hy, h₁, h₂⟩
    change x = f w + D.d y at h₂
    exact ⟨w, ⟨hw, neg_eq_zero.mp (show - C.d w = 0 from h₁.symm)⟩,
      ⟨-y,(D.component _).neg_mem hy,by rw [h₂,_root_.map_neg]; abel⟩⟩
  · rintro ⟨w, hw, y, hy, he⟩
    have hh := C.mem_cycles.mp hw
    refine ⟨w, hh.1, -y, (D.component _).neg_mem hy, ?_, ?_⟩
    · rw [hh.2, neg_zero]; rfl
    · rw [_root_.map_neg, he, coneInclusion_apply]; simp only; abel

lemma coneInclusion_ker_eq_range (z : D.Cohomology i) :
    f.coneInclusion.cohomologyMap i z = 0 ↔ z ∈ LinearMap.range (f.cohomologyMap i) := by
  obtain ⟨x, h, rfl⟩ := D.exists_representative i z
  rw [cohomologyMap_class, Complex.cycleClass_eq_zero_iff, f.coneInclusion_mem_boundaries h]; constructor
  · rintro ⟨y, hy, hh⟩; exact ⟨C.cycleClass y hy, (D.cycleClass_eq_iff (f.maps_cycles hy) h).mpr hh⟩
  rintro ⟨y, e⟩; obtain ⟨y, h, rfl⟩ := C.exists_representative _ y; rw [cohomologyMap_class] at e
  exact ⟨_, h, (D.cycleClass_eq_iff _ _).mp e⟩

lemma fst_mem_boundaries (hr : r ∈ f.cone.boundaries i) : r.1 ∈ C.boundaries (i+step) := by
  obtain ⟨x, hx, y, hy, e, _⟩ := f.mem_cone_boundaries.mp hr
  rw [e]; exact (C.boundaries _).neg_mem (C.d_mem_boundaries rfl hx)

lemma lift_to_cone_cycles (w : M) (hw : w ∈ C.cycles (i+step)) (h : f w ∈ D.boundaries (i+step)) :
    ∃ y, (w, y) ∈ f.cone.cycles i := by
  obtain ⟨y, hy, h⟩ := h; rw [add_sub_cancel_right] at hy
  refine ⟨-y, f.mem_cone_cycles.mpr ⟨hw, (D.component _).neg_mem hy, show f w + D.d (-y) =
        0 by rw [_root_.map_neg, h, add_neg_cancel]⟩⟩

lemma homologous_to_inclusion (hr : r ∈ f.cone.cycles i) (h : r.1 ∈ C.boundaries (i+step)) :
    ∃ x ∈ D.cycles i, r - f.coneInclusion x ∈ f.cone.boundaries i := by
  obtain ⟨z, hz, h⟩ := h; rw [add_sub_cancel_right] at hz
  have hh := f.mem_cone_cycles.mp hr
  refine ⟨r.2 + f z, ⟨(D.component _).add_mem hh.2.1 (f.preservesDegree hz), ?_⟩,
    f.mem_cone_boundaries.mpr ⟨-z, (C.component _).neg_mem hz, 0, (D.component _).zero_mem, ?_, ?_⟩⟩
  · change D.d _ = 0
    rw [_root_.map_add, ← f.commute_d, h, add_comm, hh.2.2]
  · simp [h]
  simp

lemma image_fst_mem_boundaries (hr : r ∈ f.cone.cycles i) : f r.1 ∈ D.boundaries (i+step) := by
  have hh := f.mem_cone_cycles.mp hr
  have h : f r.1 = - D.d r.2 := eq_neg_of_add_eq_zero_left hh.2.2
  rw [h]; exact (D.boundaries _).neg_mem (D.d_mem_boundaries rfl hh.2.1)

lemma cone_exact_iff (i) : f.cone.cycles i ≤ f.cone.boundaries i ↔
    Surjective (f.cohomologyMap i) ∧ Injective (f.cohomologyMap (i+step)) := by
  constructor
  · intro h
    exact ⟨(f.surjective_iff _).mpr fun x hx => (f.coneInclusion_mem_boundaries hx).mp
        (h (f.coneInclusion.maps_cycles hx)),
      (f.injective_iff _).mpr fun w hw hh => by
        obtain ⟨y, hy⟩ := f.lift_to_cone_cycles w hw hh
        exact f.fst_mem_boundaries (h hy)⟩
  · rintro ⟨sur, inj⟩ r hr
    have hi :=
      (f.injective_iff _).mp inj r.1 (f.mem_cone_cycles.mp hr).1 (f.image_fst_mem_boundaries hr)
    obtain ⟨x, hx, e⟩ := f.homologous_to_inclusion hr hi
    have hx' := (f.coneInclusion_mem_boundaries hx).mpr ((f.surjective_iff i).mp sur x hx)
    exact (sub_add_cancel r (f.coneInclusion x)) ▸ (f.cone.boundaries _).add_mem e hx'

lemma surjective_inclusion_of_injective (h : Injective (f.cohomologyMap (i+step))) :
    Surjective (f.coneInclusion.cohomologyMap i) := by
  intro z; obtain ⟨x, hx, rfl⟩ := f.cone.exists_representative _ z
  obtain ⟨y, hy, he⟩ :=
    f.homologous_to_inclusion hx ((f.injective_iff _).mp h x.1 (f.mem_cone_cycles.mp hx).1
        (f.image_fst_mem_boundaries hx))
  exact ⟨D.cycleClass y hy, ((f.cone.cycleClass_eq_iff hx _).mpr he).symm⟩

lemma quasiIso_iff_acyclic_cone : f.QuasiIso ↔ f.cone.Acyclic := by
  constructor
  · intro q i; exact (f.cone_exact_iff i).mpr ⟨(q i).2, (q _).1⟩
  intro h i; refine ⟨?_, ((f.cone_exact_iff i).mp (h i)).1⟩
  have ht := ((f.cone_exact_iff _).mp (h (i-step))).2
  rwa [sub_add_cancel] at ht

end CochainMap
end

end OAI.Algebra.BigradedComplex

/-! ## Finite homogeneous decompositions -/

namespace OAI.Algebra.BigradedComplex

noncomputable section
open Finsupp TensorProduct
open scoped TensorProduct

namespace Grading

variable {k M N : Type*} [Field k] [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  (C : Grading k M) (D : Grading k N)

lemma finite_components (P : Grading k M) (x : M) :
    (Function.support (fun i => P.proj i x)).Finite := by
  induction x using P.induction with
  | H i x h =>
    apply (Set.finite_singleton i).subset
    intro j hn; by_contra w
    exact hn (P.proj_eq_zero_of_ne w h)
  | A x y ih jh =>
    apply (ih.union jh).subset
    intro i hx
    rw [Function.mem_support, map_add] at hx
    by_contra w; simp only [Set.mem_union, Function.mem_support, not_or, not_not] at w
    rw [w.1, w.2, add_zero] at hx; contradiction

def components (P : Grading k M) : M →ₗ[k] (Degree →₀ M) where
  toFun x := ofSupportFinite _ (P.finite_components x)
  map_add' _ _ := Finsupp.ext fun i => map_add (P.proj i) _ _
  map_smul' r x := Finsupp.ext fun i => (P.proj i).map_smul r x

@[simp] lemma components_apply (P : Grading k M) (x : M) (i : Degree) :
    (P.components x) i = P.proj i x := rfl

lemma components_single (P : Grading k M) {i x} (h : x ∈ P.component i) :
    P.components x = single i x := by
  ext j; by_cases w : j = i
  · subst j; rw [single_eq_same, components_apply, P.mem_component.mp h]
  rw [components_apply, P.proj_eq_zero_of_ne w h, single_eq_of_ne w]

/-- `sumMaps P f` agrees with `f i` on degree `i`. -/
def sumMaps (P : Grading k M) (f : Degree → M →ₗ[k] N) : M →ₗ[k] N :=
  (lsum k f).comp P.components

lemma sumMaps_apply (P : Grading k M) {i x} (h : x ∈ P.component i) (f : Degree → M →ₗ[k] N) :
    P.sumMaps f x = f i x := by rw [sumMaps,LinearMap.comp_apply,P.components_single h,lsum_single]

def koszul : M →ₗ[k] M := C.sumMaps fun i => sign k i • LinearMap.id

lemma koszul_apply {i x} (h : x ∈ C.component i) : C.koszul x = sign k i • x := by
  unfold koszul; rw [C.sumMaps_apply h _]; rfl

end Grading

end

end OAI.Algebra.BigradedComplex

/-! ## Total cohomology -/

namespace OAI.Algebra.BigradedComplex

open Function
noncomputable section
variable {k M N P : Type*} [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]
  {C : Complex k M} {D : Complex k N} {E : Complex k P} {x y : M}

namespace Complex

variable (C)
/-- Graded projection of a differential. -/
theorem proj_d (i : Degree) (x : M) : C.proj i (C.d x) = C.d (C.proj (i-step) x) := by
  induction x using C.toGrading.induction with
  | H j x hx =>
    by_cases h : i = j+step
    · rw [h, C.mem_component.mp (C.d_mem hx), add_sub_cancel_right, C.mem_component.mp hx]
    rw [C.proj_eq_zero_of_ne h (C.d_mem hx), C.proj_eq_zero_of_ne (by intro he; apply h; rw [← he, sub_add_cancel]) hx, map_zero]
  | A a b ha hb => simp only [map_add, ha, hb]

/-! ## The Koszul sign on inhomogeneous elements -/

theorem d_koszul (x : M) : C.d (C.koszul x) = - C.koszul (C.d x) := by
  induction x using C.toGrading.induction with
  | H i x hx => rw [C.toGrading.koszul_apply hx,C.toGrading.koszul_apply (C.d_mem hx)]; simp [sign_add]
  | A a b ha hb => simp only [map_add,neg_add,ha,hb]

theorem koszul_koszul (x : M) : C.koszul (C.koszul x) = x := by
  induction x using C.toGrading.induction with
  | H i x h => rw [C.toGrading.koszul_apply h,map_smul,C.toGrading.koszul_apply h,smul_smul,sign_sq,one_smul]
  | A x y p q => rw [map_add,map_add,p,q]

def totalCycles : Submodule k M := LinearMap.ker C.d

def totalBoundaries : Submodule k M := LinearMap.range C.d

theorem mem_totalCycles {x} : x ∈ C.totalCycles ↔ C.d x = 0 := Iff.rfl

lemma mem_totalBoundaries_of_mem {x i} (h : x ∈ C.boundaries i) : x ∈ C.totalBoundaries := by
  obtain ⟨y, -, rfl⟩ := h; exact ⟨_, rfl⟩

lemma mem_totalCycles_of_mem {x i} (h : x ∈ C.cycles i) : x ∈ C.totalCycles := h.2

lemma proj_mem_boundaries {x} (h : x ∈ C.totalBoundaries) (i : Degree) :
    C.proj i x ∈ C.boundaries i := by
  obtain ⟨y, e⟩ := h; exact ⟨C.proj (i-step) y, ⟨_, rfl⟩, by rw [← e, C.proj_d]⟩

lemma proj_mem_cycles {x} (h : x ∈ C.totalCycles) (i : Degree) : C.proj i x ∈ C.cycles i := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  have he := C.proj_d (i+step) x; rw [C.mem_totalCycles.mp h, map_zero, add_sub_cancel_right] at he; exact he.symm

@[elab_as_elim]
theorem induction_cycles (x : M) (hx : x ∈ C.totalCycles) {p : M → Prop}
    (H : ∀ i z, z ∈ C.cycles i → p z)
    (add : ∀ x y, x ∈ C.totalCycles → y ∈ C.totalCycles → p x → p y → p (x+y)) : p x := by
  classical
  have lemma_sum (x : M) : (C.components x).sum (fun _ a => a) = x := by
    let f : (Degree →₀ M) →ₗ[k] M := Finsupp.lsum k fun _ => LinearMap.id
    change f (C.components x) = _
    induction x using C.toGrading.induction with
    | H i x h => rw [C.toGrading.components_single h]; simp [f]
    | A x y h g => rw [map_add,map_add,h,g]
  have h :
      ∀ s : Finset Degree, (∑ i ∈ s, C.proj i x) ∈ C.totalCycles ∧ p (∑ i ∈ s, C.proj i x) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using (H 0 0 (Submodule.zero_mem _))
    | insert i s hi h =>
      rw [Finset.sum_insert hi]; exact ⟨Submodule.add_mem _ (C.mem_totalCycles_of_mem (C.proj_mem_cycles hx _)) h.1,
        add _ _ (C.mem_totalCycles_of_mem (C.proj_mem_cycles hx _)) h.1 (H _ _ (C.proj_mem_cycles hx i)) h.2⟩
  have tt := lemma_sum x
  convert (h (C.components x).support).2 using 1
  exact tt.symm

def totalBoundariesInCycles := C.totalBoundaries.comap C.totalCycles.subtype

abbrev TotalCohomology := C.totalCycles ⧸ C.totalBoundariesInCycles

def totalQuotientMap : C.totalCycles →ₗ[k] C.TotalCohomology := C.totalBoundariesInCycles.mkQ

abbrev totalClass (x : M) (h : x ∈ C.totalCycles) := C.totalQuotientMap ⟨x, h⟩

lemma exists_total_representative (x : C.TotalCohomology) : ∃ y h, C.totalClass y h = x := by
  obtain ⟨⟨y, h⟩, rfl⟩ := Submodule.mkQ_surjective C.totalBoundariesInCycles x; exact ⟨y, h, rfl⟩

lemma totalClass_eq_zero_iff (hx : x ∈ C.totalCycles) :
    C.totalClass x hx = 0 ↔ x ∈ C.totalBoundaries :=
  Submodule.Quotient.mk_eq_zero _

theorem totalClass_add (hx : x ∈ C.totalCycles) (hy : y ∈ C.totalCycles) :
    C.totalClass (x+y) (Submodule.add_mem _ hx hy) = C.totalClass x hx + C.totalClass y hy :=
      map_add C.totalQuotientMap ⟨x, hx⟩ ⟨y, hy⟩

theorem totalClass_smul (hx : x ∈ C.totalCycles) (a : k) :
    C.totalClass (a • x) (Submodule.smul_mem _ a hx) = a • C.totalClass x hx :=
  map_smul C.totalQuotientMap a ⟨x, hx⟩

variable {C} in
lemma totalClass_congr {hx hy} (e : x = y) : C.totalClass x hx = C.totalClass y hy := by subst y; rfl

/-- Include bidegrees and project. -/
def includeDegree (i : Degree) : C.Cohomology i →ₗ[k] C.TotalCohomology :=
  (C.boundariesInCycles i).mapQ C.totalBoundariesInCycles (Submodule.inclusion (show C.cycles i ≤
        C.totalCycles from
    fun _ hx => C.mem_totalCycles_of_mem hx)) (fun _ hx => C.mem_totalBoundaries_of_mem (i := i) hx)

@[simp] theorem includeDegree_cycleClass {i x} (h : x ∈ C.cycles i) :
    C.includeDegree i (C.cycleClass x h) = C.totalClass x (C.mem_totalCycles_of_mem h) := rfl

def extractDegree (i : Degree) : C.TotalCohomology →ₗ[k] C.Cohomology i :=
  C.totalBoundariesInCycles.mapQ (C.boundariesInCycles i)
  ((C.proj i).restrict (p := C.totalCycles) (q := C.cycles i) fun _ hx => C.proj_mem_cycles hx i)
    (fun _ hx => C.proj_mem_boundaries hx i)

@[simp] theorem extractDegree_totalClass (i : Degree) (h : x ∈ C.totalCycles) :
    C.extractDegree i (C.totalClass x h) = C.cycleClass (C.proj i x) (C.proj_mem_cycles h i) := rfl

variable {C} in
theorem cycleClass_congr {i hx hy} (e : x = y) :
    C.cycleClass (i := i) x hx = C.cycleClass y hy := by
  subst y; rfl

@[simp] theorem extract_include_same (i : Degree) (x : C.Cohomology i) :
    C.extractDegree i (C.includeDegree i x) = x := by
  obtain ⟨x, h, rfl⟩ := C.exists_representative i x
  rw [includeDegree_cycleClass, extractDegree_totalClass]; exact cycleClass_congr (C.mem_component.mp (C.mem_cycles.mp h).1)

theorem extract_include_ne {i j : Degree} (h : i ≠ j) (x : C.Cohomology j) :
    C.extractDegree i (C.includeDegree j x) = 0 := by
  obtain ⟨x, e, rfl⟩ := C.exists_representative j x
  exact (cycleClass_congr (C.proj_eq_zero_of_ne h (C.mem_cycles.mp e).1)).trans
    (C.cycleClass_zero i (by simp))

@[elab_as_elim]
theorem induction_totalCohomology (x : C.TotalCohomology) {p : C.TotalCohomology → Prop}
    (H : ∀ i x, p (C.includeDegree i x))
    (add : ∀ x y, p x → p y → p (x+y)) : p x := by
  obtain ⟨x, hx, rfl⟩ := C.exists_total_representative x
  suffices w : ∀ h : x ∈ C.totalCycles, p (C.totalClass x h) from w hx
  refine C.induction_cycles (p := fun x => ∀ h, p (C.totalClass x h)) x hx (fun i x hz h => ?_)
    fun x y hx hy px py hh => ?_
  · exact H i (C.cycleClass x hz)
  rw [C.totalClass_add hx hy]; exact add _ _ (px hx) (py hy)

def cohomologyGrading : Grading k C.TotalCohomology where
  proj i := (C.includeDegree i).comp (C.extractDegree i)
  spans p add H x := C.induction_totalCohomology x (fun i x => H i _ (by simp)) (fun _ _ h => fun h₂ => add h h₂)
  proj_idempotent i x := by simp
  proj_orthogonal i j x e := by simp [C.extract_include_ne e]

end Complex

namespace CochainMap
variable (f : CochainMap C D)

theorem maps_totalCycles {x} (h : x ∈ C.totalCycles) : f x ∈ D.totalCycles := by
  apply D.mem_totalCycles.mpr; rw [← f.commute_d, C.mem_totalCycles.mp h, map_zero]

theorem maps_totalBoundaries {x} (h : x ∈ C.totalBoundaries) : f x ∈ D.totalBoundaries := by
  obtain ⟨x, rfl⟩ := h; exact ⟨_, (f.commute_d _).symm⟩

def totalCohomologyMap : C.TotalCohomology →ₗ[k] D.TotalCohomology :=
  C.totalBoundariesInCycles.mapQ D.totalBoundariesInCycles
  (f.map.restrict (p := C.totalCycles) (q := D.totalCycles) (fun _ h => f.maps_totalCycles h))
    (fun _ hx => f.maps_totalBoundaries hx)

end CochainMap
end

end OAI.Algebra.BigradedComplex
