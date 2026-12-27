module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Index
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Algebra.Module.LocalizedModule.Exact

public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Concrete models of localized modules and their maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length

open Function

variable {R : Type*} [CommRing R] {T : Submonoid R}
    {A : Type*} [AddCommGroup A] [Module R A]
    {B : Type*} [AddCommGroup B] [Module R B]
    {C : Type*} [AddCommGroup C] [Module R C]
    {X : Type*} [AddCommGroup X] [Module R X]
    [Module (Localization T) X] [IsScalarTower R (Localization T) X]
    {Y : Type*} [AddCommGroup Y] [Module R Y]
    [Module (Localization T) Y] [IsScalarTower R (Localization T) Y]
    {Z : Type*} [AddCommGroup Z] [Module R Z]
    [Module (Localization T) Z] [IsScalarTower R (Localization T) Z]

/-- A choice of realization of a module after localization.
Only the original scalar action is needed to specify it. -/
structure Port (T : Submonoid R) (A X : Type*) [AddCommGroup A] [Module R A]
    [AddCommGroup X] [Module R X] where
  inb : A →ₗ[R] X
  [ok : IsLocalizedModule T inb]

attribute [instance] Port.ok

namespace Port

def std (T : Submonoid R) (A : Type*) [AddCommGroup A] [Module R A] :
    Port T A (LocalizedModule T A) where
  inb := LocalizedModule.mkLinearMap T A

def scal (T : Submonoid R) : Port T R (Localization T) where
  inb := Algebra.linearMap R _

def pi {I : Type*} [Finite I]
    {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {N : I → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (p : ∀ i, Port T (M i) (N i)) : Port T (∀ i, M i) (∀ i, N i) where
  inb := LinearMap.piMap fun i => (p i).inb
  ok := IsLocalizedModule.pi _ (fun i => (p i).inb)

def free (T : Submonoid R) (I : Type*) [Finite I] : Port T (I → R) (I → Localization T) :=
  pi (fun _ => scal T)

variable (a : Port T A X) (b : Port T B Y) (c : Port T C Z)

def map (f : A →ₗ[R] B) : X →ₗ[Localization T] Y :=
  IsLocalizedModule.mapExtendScalars T a.inb b.inb _ f

theorem on_inb (f : A →ₗ[R] B) (x : A) :
    a.map b f (a.inb x) = b.inb (f x) :=
  IsLocalizedModule.map_apply T a.inb b.inb f x

theorem clear_denom (x : X) :
    ∃ (s : Localization T) (_ : IsUnit s) (y : A), s • x = a.inb y := by
  obtain ⟨⟨y,s⟩,h⟩ := IsLocalizedModule.surj T a.inb x
  exact ⟨_, IsLocalization.map_units (Localization T) s, y,
    (algebraMap_smul _ _ x).trans h⟩

theorem ext_map {W : Type*} [AddCommGroup W] [Module (Localization T) W]
    {f g : X →ₗ[Localization T] W}
    (h : ∀ x, f (a.inb x) = g (a.inb x)) : f = g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨s,u,y,hy⟩ := a.clear_denom x
  exact u.smul_left_cancel.mp (by rw [← map_smul, ← map_smul, hy, h])

theorem map_eq {f : A →ₗ[R] B} {g : X →ₗ[Localization T] Y}
    (h : ∀ x, b.inb (f x) = g (a.inb x)) : a.map b f = g :=
  a.ext_map fun _ => by rw [on_inb,h]

theorem inject {f : A →ₗ[R] B} (hf : Injective f) : Injective (a.map b f) :=
  IsLocalizedModule.map_injective T a.inb b.inb f hf

theorem onto {f : A →ₗ[R] B} (hf : Surjective f) : Surjective (a.map b f) :=
  IsLocalizedModule.map_surjective T a.inb b.inb f hf

theorem ex {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Exact f g) :
    Exact (a.map b f) (b.map c g) :=
  IsLocalizedModule.map_exact T a.inb b.inb c.inb f g h

theorem comp (f : A →ₗ[R] B) (g : B →ₗ[R] C) :
    (b.map c g).comp (a.map b f) = a.map c (g.comp f) :=
  a.ext_map fun x => by rw [LinearMap.comp_apply,on_inb,on_inb,on_inb,LinearMap.comp_apply]

theorem map_lsmul (r : R) :
    a.map a (LinearMap.lsmul R A r) =
      LinearMap.lsmul (Localization T) X (algebraMap R _ r) := by
  apply a.map_eq
  intro x
  change a.inb (r • x) = algebraMap R (Localization T) r • a.inb x
  rw [algebraMap_smul,map_smul]

def equiv (e : A ≃ₗ[R] B) : X ≃ₗ[Localization T] Y :=
  IsLocalizedModule.mapEquiv T a.inb b.inb _ e

theorem equiv_inb (e : A ≃ₗ[R] B) (x : A) :
    a.equiv b e (a.inb x) = b.inb (e x) :=
  a.on_inb b e.toLinearMap x

def center : LocalizedModule T A ≃ₗ[Localization T] X :=
  (std T A).equiv a (.refl _ _)

theorem center_mk (x : A) : a.center (LocalizedModule.mk x 1) = a.inb x :=
  (std T A).equiv_inb a (.refl _ _) _

def transfer (e : X ≃ₗ[Localization T] Y) : Port T A Y where
  inb := (e.restrictScalars R).toLinearMap.comp a.inb
  ok := IsLocalizedModule.of_linearEquiv T a.inb _

def pullback (e : B ≃ₗ[R] A) : Port T B X :=
  (std T B).transfer ((std T B).equiv a e)

theorem pullback_inb (e : B ≃ₗ[R] A) (x : B) :
    (a.pullback e).inb x = a.inb (e x) :=
  (std T B).equiv_inb a e x

variable {I : Type*} [Fintype I]

open Fintype (linearCombination)

theorem free_inb (T : Submonoid R) (x : I → R) (i : I) :
    (free T I).inb x i = algebraMap R (Localization T) (x i) := rfl

theorem lc (z : I → A) :
    (free T I).map a (linearCombination R z) =
    linearCombination (Localization T) (a.inb ∘ z) := by
  apply map_eq
  intro x
  simp [Fintype.linearCombination_apply, free_inb, algebraMap_smul]

theorem singleton (x : A) :
    (scal T).map a (LinearMap.toSpanSingleton R A x) =
    LinearMap.toSpanSingleton (Localization T) X (a.inb x) := by
  apply map_eq
  intro r
  change a.inb (r • x) = (algebraMap R (Localization T) r) • _
  rw [map_smul,algebraMap_smul]

end Port

/-- Length at a localization. -/
def gauge (T : Submonoid R) (A : Type*) [AddCommGroup A] [Module R A] : ℕ∞ :=
  Module.length (Localization T) (LocalizedModule T A)

theorem Port.gauge_eq (a : Port T A X) :
    gauge T A = Module.length (Localization T) X := a.center.length_eq

theorem gauge_equiv (T : Submonoid R) (e : A ≃ₗ[R] B) :
    gauge T A = gauge T B :=
  ((Port.std T A).equiv (Port.std T B) e).length_eq

theorem Port.cok (a : Port T A X) (b : Port T B Y) (f : A →ₗ[R] B) :
    gauge T (Cok f) = idx (a.map b f) := by
  let c := Port.std T (Cok f)
  exact (idx_exact (a.ex b c (fun x => Cok.zero_iff f x))
    (b.onto c (Cok.onto f))).symm

open Port

theorem gauge_exact (T : Submonoid R) {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Exact f g)
    (hf : Injective f) (hg : Surjective g) :
    gauge T B = gauge T A + gauge T C :=
  let a := std T A; let b := std T B; let c := std T C
  Module.length_eq_add_of_exact _ _ (a.inject b hf) (b.onto c hg) (a.ex b c h)

theorem gauge_pi (T : Submonoid R) {I : Type*} [Fintype I]
    (M : I → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    gauge T (∀ i, M i) = ∑ i, gauge T (M i) :=
  (Port.pi fun i => std T (M i)).gauge_eq.trans (Module.length_pi_of_fintype ..)

theorem match_kernel {A' : Type*} [AddCommGroup A'] [Module R A']
    {f : A →ₗ[R] B} {f' : A' →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Injective f) (hf' : Injective f') (ex : Exact f g) (ex' : Exact f' g) :
    ∃ e : A ≃ₗ[R] A', ∀ x, f' (e x) = f x := by
  let e := LinearEquiv.ofInjective f hf
  let e' := LinearEquiv.ofInjective f' hf'
  let d := LinearEquiv.ofEq _ _ (ex.linearMap_ker_eq.symm.trans ex'.linearMap_ker_eq)
  exact ⟨(e.trans d).trans e'.symm,
    fun x => congrArg Subtype.val (e'.apply_symm_apply (d (e x)))⟩

/-- Constructing a localization via kernels. -/
theorem Port.kernel (b : Port T B Y) (c : Port T C Z)
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Injective f) (h : Exact f g)
    {f' : X →ₗ[Localization T] Y}
    (hf' : Injective f') (h' : Exact f' (b.map c g)) :
    ∃ a : Port T A X, ∀ x, b.inb (f x) = f' (a.inb x) := by
  let o := std T A
  obtain ⟨e,he⟩ := match_kernel (o.inject b hf) hf' (o.ex b c h) h'
  exact ⟨o.transfer e, fun x => ((he (o.inb x)).trans (o.on_inb b f x)).symm⟩

theorem Port.zero (a : Port T A X)
    (h : ∀ x : A, ∃ t ∈ T, t • x = 0) (x : X) : x = 0 := by
  obtain ⟨s,u,y,hy⟩ := a.clear_denom x
  obtain ⟨t,ht,h⟩ := h y
  rw [← u.smul_left_cancel, hy, smul_zero, ← map_zero a.inb,
    IsLocalizedModule.eq_iff_exists T]
  exact ⟨⟨t,ht⟩,h.trans (smul_zero _).symm⟩

theorem gauge_zero (h : ∀ x : A, ∃ t ∈ T, t • x = 0) : gauge T A = 0 :=
  let e := (std T A).zero h
  Module.length_eq_zero_iff.mpr ⟨fun _ _ => (e _).trans (e _).symm⟩

theorem Port.quot_span (a : Port T A X) {I : Type*} [Fintype I] (z : I → A) :
    gauge T (A ⧸ Submodule.span R (Set.range z)) =
      idx (Fintype.linearCombination (Localization T) (a.inb ∘ z)) := by
  rw [← Fintype.range_linearCombination, ← a.lc]
  exact Port.cok ..

theorem Port.quot_single (a : Port T A X) (x : A) :
    gauge T (A ⧸ Submodule.span R {x}) =
      idx (LinearMap.toSpanSingleton (Localization T) X (a.inb x)) := by
  rw [← LinearMap.range_toSpanSingleton, ← a.singleton]
  exact Port.cok ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length
