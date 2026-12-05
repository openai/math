module

public import Mathlib.LinearAlgebra.Quotient.Basic

/-! Chain complexes in nonnegative degrees, their homology, and the induced maps. -/

namespace OAI

@[expose] public section

/-!
# Chain complexes computing integral or rational homology

Use simple types with linear maps; manifest homology as *cycles modulo boundaries*.
Index convention for the singular homology application: these are ℕ-graded chain complexes, but
we'll use one that's reindexed `(n : ℕ) = degree+1` in order to work also with (reduced) degree
`-1`.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology
open Function LinearMap
universe u v w w' w''
variable (k : Type u) [CommRing k]

structure AugmentedComplex where
  M : ℕ → Type v
  [modA : ∀ n, AddCommGroup (M n)]
  [modB : ∀ n, Module k (M n)]
  d : ∀ {n}, M (n+1) →ₗ[k] M n
  sq : ∀ {n} (x : M (n+2)), d (d x) = 0

attribute [instance] AugmentedComplex.modA AugmentedComplex.modB
namespace AugmentedComplex
variable {k}
variable {A : AugmentedComplex.{u, v} k} {B : AugmentedComplex.{u, w} k} {C : AugmentedComplex.{u, w'} k}
variable {i j n : ℕ}

def Z (A : AugmentedComplex k) (n) : Submodule k (A.M n) := match n with
  | 0 => ⊤
  | _+1 => ker A.d
abbrev Cycle (A : AugmentedComplex k) {n} (x : A.M n) := x ∈ A.Z n
abbrev IsBoundary (A : AugmentedComplex k) {n} (x : A.M n) : Prop := x ∈ LinearMap.range A.d
-- dot-resolution via (proof) for Cycle... as long as definitional type includes Cycle, lemma in .Cycle ...
variable {x y : A.M n}
namespace Cycle
lemma degree_zero (x : A.M 0) : A.Cycle x := Submodule.mem_top
lemma iff_d_eq_zero (x : A.M (n+1)) : A.Cycle x ↔ A.d x = 0 := mem_ker
lemma d (x : A.M (n+1)) : A.Cycle (A.d x) := by cases n with
  | zero => exact degree_zero _
  | succ n => exact A.sq x
lemma sub (h : A.Cycle x) (w : A.Cycle y) : A.Cycle (x-y) := (A.Z n).sub_mem h w
lemma add (h : A.Cycle x) (w : A.Cycle y) : A.Cycle (x+y) := (A.Z n).add_mem h w
lemma smul (h : A.Cycle x) (r : k) : A.Cycle (r • x) := (A.Z n).smul_mem r h
lemma zero : A.Cycle (0 : A.M n) := (A.Z n).zero_mem
end Cycle
namespace IsBoundary
lemma d (x : A.M (n+1)) : A.IsBoundary (A.d x) := ⟨x, rfl⟩
lemma sub (h : A.IsBoundary x) (w : A.IsBoundary y) : A.IsBoundary (x-y) :=
    (LinearMap.range A.d).sub_mem h w
lemma add (h : A.IsBoundary x) (w : A.IsBoundary y) : A.IsBoundary (x+y) :=
    (LinearMap.range A.d).add_mem h w
lemma smul (h : A.IsBoundary x) (r : k) : A.IsBoundary (r • x) := (LinearMap.range A.d).smul_mem r h
lemma zero : A.IsBoundary (0 : A.M n) := (LinearMap.range A.d).zero_mem
lemma iff_exists (x : A.M n) : A.IsBoundary x ↔ ∃ w, A.d w = x := mem_range
lemma cycle (e : A.IsBoundary x) : A.Cycle x := by obtain ⟨_, rfl⟩ := e; exact Cycle.d _
end IsBoundary

def boundary (A : AugmentedComplex k) (n) := (LinearMap.range A.d).comap (A.Z n).subtype
abbrev H (A : AugmentedComplex k) (n : ℕ) := A.Z n ⧸ A.boundary n
abbrev homologyClass (x : A.M n) (hx : A.Cycle x) : A.H n := (A.boundary n).mkQ ⟨x, hx⟩

theorem eq_class (x : A.H n) : ∃ (z : _) (h : A.Cycle z), x = homologyClass z h :=
  Submodule.Quotient.induction_on _ x fun y => ⟨y, y.2, rfl⟩
theorem class_eq (hx : A.Cycle x) (hy : A.Cycle y) :
    homologyClass x hx = homologyClass y hy ↔ A.IsBoundary (x-y) :=
  Submodule.Quotient.eq _
theorem class_zero (hx : A.Cycle x) : homologyClass x hx = 0 ↔ A.IsBoundary x :=
    Submodule.Quotient.mk_eq_zero _
lemma class_sub (hx : A.Cycle x) (hy : A.Cycle y) : homologyClass (x-y)
    (hx.sub hy) = homologyClass x hx-homologyClass y hy :=
  map_sub (A.boundary n).mkQ (⟨x, hx⟩ : A.Z n) ⟨y, hy⟩
lemma class_add (hx : A.Cycle x) (hy : A.Cycle y) : homologyClass (x+y)
    (hx.add hy) = homologyClass x hx+homologyClass y hy :=
  map_add (A.boundary n).mkQ (⟨x, hx⟩ : A.Z n) ⟨y, hy⟩
lemma class_smul (r : k) (hx : A.Cycle x) : homologyClass (r • x)
    (hx.smul r) = r • homologyClass x hx :=
  map_smul (A.boundary n).mkQ r (⟨x, hx⟩ : A.Z n)

def Vanishes (A : AugmentedComplex k) (n : ℕ) : Prop := ∀ x : A.M n, A.Cycle x → A.IsBoundary x
lemma vanishes_iff_zero : Vanishes A n ↔ ∀ x : A.H n, x = 0 := by
  constructor
  · intro h x; obtain ⟨x, hx, rfl⟩ := eq_class x; exact (class_zero _).mpr (h x hx)
  exact fun h x hx => (class_zero hx).mp (h (homologyClass x hx))
lemma vanishes_iff : Vanishes A n ↔ Subsingleton (A.H n) :=
  vanishes_iff_zero.trans ⟨fun h => ⟨fun x y => (h x).trans (h y).symm⟩, fun h _ => h.elim ..⟩

structure Hom (A : AugmentedComplex.{u, v} k) (B : AugmentedComplex.{u, w} k) where
  f : ∀ {n}, A.M n →ₗ[k] B.M n
  comm : ∀ {n} (x : A.M (n+1)), B.d (f x) = f (A.d x)

namespace Hom
variable (L L' : A.Hom B) (T : B.Hom C)
-- d h etc.
-- avoid CoeFun instance to have f control ∀ binders
@[ext] lemma ext (h : ∀ n (x : A.M n), L.f x=L'.f x) : L=L' := by
  cases L; cases L'; congr; funext n; exact LinearMap.ext (h n)

def compose : Hom A C := ⟨T.f ∘ₗ L.f,fun x => (T.comm _).trans (congrArg (fun y => T.f y) (L.comm x))⟩
def id (A : AugmentedComplex.{u, v} k) : Hom A A := ⟨LinearMap.id, fun _ => rfl⟩
def zero : Hom A B := ⟨0, fun _ => B.d.map_zero⟩
def add : Hom A B := ⟨L.f+L'.f, fun x => by simp only [add_apply, map_add, L.comm, L'.comm]⟩
def sub : Hom A B := ⟨L.f-L'.f, fun x => by simp only [sub_apply, map_sub, L.comm, L'.comm]⟩
theorem cycle (hx : A.Cycle x) : B.Cycle (L.f x) := by
  cases n with
  | zero => exact Cycle.degree_zero _
  | succ n => exact (Cycle.iff_d_eq_zero _).mpr (by rw [L.comm, (Cycle.iff_d_eq_zero _).mp hx, map_zero])
theorem boundary (hx : A.IsBoundary x) : B.IsBoundary (L.f x) := by
  obtain ⟨x, rfl⟩ := hx; rw [←L.comm]; exact IsBoundary.d _

def homologyMap (n) : A.H n →ₗ[k] B.H n :=
  (A.boundary n).mapQ (B.boundary n) ((L.f.comp (A.Z n).subtype).codRestrict _ fun x => L.cycle x.2)
    fun x h => L.boundary (show A.IsBoundary x.val from h)

theorem homologyMap_class (hx : A.Cycle x) : L.homologyMap n
    (homologyClass x hx) = homologyClass (L.f x) (L.cycle hx) := rfl
lemma homologyMap_comp : (L.compose T).homologyMap n = (T.homologyMap n).comp
    (L.homologyMap n) := by apply LinearMap.ext; intro x; obtain ⟨x, hx, rfl⟩ := eq_class x; rfl
lemma homologyMap_id : (id A).homologyMap n=LinearMap.id := by apply LinearMap.ext; intro x; obtain ⟨x,hx,rfl⟩ := eq_class x; rfl
lemma homologyMap_zero : (zero : A.Hom B).homologyMap n = 0 := by
  apply LinearMap.ext; intro x; obtain ⟨x, hx, rfl⟩ := eq_class x; exact (class_zero _).mpr IsBoundary.zero
lemma homologyMap_add : (L.add L').homologyMap n=L.homologyMap n+L'.homologyMap n := by
  apply LinearMap.ext; intro x; obtain ⟨x, hx, rfl⟩ := eq_class x; exact class_add (L.cycle hx) (L'.cycle hx)
lemma homologyMap_sub : (L.sub L').homologyMap n=L.homologyMap n-L'.homologyMap n := by
  apply LinearMap.ext; intro x; obtain ⟨x, hx, rfl⟩ := eq_class x; exact class_sub (L.cycle hx) (L'.cycle hx)

theorem injective_iff : Injective (L.homologyMap n) ↔ ∀ x : A.M n, A.Cycle x → B.IsBoundary
    (L.f x) → A.IsBoundary x := by
  constructor
  · intro h x e w
    exact (class_zero e).mp (h ((show L.homologyMap n (homologyClass x e) = 0 from (class_zero (L.cycle e)).mpr w).trans
      (L.homologyMap n).map_zero.symm))
  intro h x y e
  obtain ⟨x, hx, rfl⟩ := eq_class x; obtain ⟨y, hy, rfl⟩ := eq_class y
  apply (class_eq ..).mpr (h _ (hx.sub hy) ?_)
  rw [map_sub]; exact (class_eq ..).mp (show homologyClass _ (L.cycle hx) = homologyClass _ (L.cycle hy) from e)

theorem surjective_iff : Surjective (L.homologyMap n) ↔ ∀ x :
    B.M n, B.Cycle x → ∃ y, A.Cycle y ∧ B.IsBoundary (L.f y-x) := by
  constructor
  · intro h x e; obtain ⟨y, hy⟩ := h (homologyClass x e); obtain ⟨z, hz, rfl⟩ := eq_class y; exact ⟨z, hz, (class_eq ..).mp (show homologyClass _ (L.cycle hz) = homologyClass _ e from hy)⟩
  intro h x; obtain ⟨z, hz, rfl⟩ := eq_class x; obtain ⟨y, hy, e⟩ := h z hz
  exact ⟨homologyClass y hy, (class_eq (L.cycle hy) hz).mpr e⟩

abbrev QuasiIso (L : A.Hom B) := ∀ n, Bijective (L.homologyMap n)
def equiv (h : Bijective (L.homologyMap n)) : A.H n ≃ₗ[k] B.H n := LinearEquiv.ofBijective _ h
lemma QuasiIso.comp {L : A.Hom B} {T : B.Hom C} (h : L.QuasiIso) (w : T.QuasiIso) :
    (L.compose T).QuasiIso := by
  intro n; rw [homologyMap_comp]; exact (w n).comp (h n)

theorem quasiIso_of_bijective (h : ∀ n, Bijective (@L.f n)) : L.QuasiIso := by
  intro n; refine ⟨(L.injective_iff).2 fun x _ H => ?_, L.surjective_iff.mpr fun x hx => ?_⟩
  · obtain ⟨y, r⟩ := H; obtain ⟨z, rfl⟩ := (h _).surjective y
    exact ⟨z, (h _).1 (by rw [← L.comm, r])⟩
  obtain ⟨y, rfl⟩ := (h _).2 x
  refine ⟨y,?_, by rw [sub_self]; exact IsBoundary.zero⟩
  cases n with
  | zero => exact Cycle.degree_zero _
  | succ n => exact (Cycle.iff_d_eq_zero y).mpr ((h _).1 (by rw [map_zero,← L.comm, (Cycle.iff_d_eq_zero _).mp hx]))

lemma vanishes_iff (h : Bijective (L.homologyMap n)) : Vanishes A n ↔ Vanishes B n := by
  rw [AugmentedComplex.vanishes_iff, AugmentedComplex.vanishes_iff]; constructor
  · intro; exact h.2.subsingleton
  intro; exact h.1.subsingleton
end Hom

-- products later

end AugmentedComplex
end AlgebraicTopology

end

end

end OAI
