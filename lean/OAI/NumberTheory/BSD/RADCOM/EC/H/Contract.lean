module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Web
public import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# From fiber exactness to contractibility

For good webs, a short complex exact in the middle on field fibers
is split in the middle, via lifting homotopies and a determinant trick.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG.Web
open Function

section Determinant
open Polynomial

variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]

/-- Let `H` be a non-unital subalgebra of endomorphisms of a finite module.
If it contains the identity modulo every maximal ideal, it contains
the identity. -/
lemma one_mem_of_fibers [Module.Finite A V]
    (H : Submodule A (Module.End A V))
    (closed : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H)
    (h : ∀ m : Ideal A, m.IsMaximal →
      ∃ k ∈ H, LinearMap.range (1 - k) ≤ m • (⊤ : Submodule A V)) :
    (1 : Module.End A V) ∈ H := by
  by_contra miss
  let I : Ideal A := H.comap (LinearMap.toSpanSingleton A _ 1)
  have proper : I ≠ ⊤ := fun he =>
    miss (one_smul A (1 : Module.End A V) ▸ (show (1:A) • 1 ∈ H from (show 1 ∈ I by rw [he]; trivial)))
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal I proper
  obtain ⟨k,hk,small⟩ := h m hm
  obtain ⟨p,mon,-,coeff,eq⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero
      A (1 - k) m small
  have he (n : ℕ) : 1 - (1-k)^n ∈ H := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      convert H.add_mem ih (H.sub_mem hk (closed _ ih _ hk)) using 1
      rw [sub_mul, mul_sub, one_mul, mul_one]
      abel
  rw [aeval_eq_sum_range] at eq
  have annih : (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) ∈ m := by
    apply le
    change (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) • (1 : Module.End A V) ∈ H
    rw [← sub_zero ((∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) • (1 : Module.End A V)), ← eq, Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact H.sum_mem fun i _ => by rw [← smul_sub]; exact H.smul_mem _ (he i)
  have low : (∑ i ∈ Finset.range p.natDegree, p.coeff i) ∈ m :=
    m.sum_mem fun i hi => Ideal.pow_le_self (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)) (coeff i)
  rw [Finset.sum_range_succ, mon.coeff_natDegree] at annih
  exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using m.sub_mem annih low))

end Determinant

section Field
variable {F U V W : Type*} [Field F] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module F U] [Module F V] [Module F W]

private lemma quasiInv_field (f : U →ₗ[F] V) : ∃ a : V →ₗ[F] U, ∀ x, f (a (f x)) = f x := by
  obtain ⟨b,hb⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
  obtain ⟨a,ha⟩ := b.exists_extend
  subst b
  exact ⟨a, fun x => congrArg Subtype.val (DFunLike.congr_fun hb (f.rangeRestrict x))⟩

private lemma split_field (f : U →ₗ[F] V) (g : V →ₗ[F] W) (h : Exact f g) :
    ∃ (a : V →ₗ[F] U) (b : W →ₗ[F] V), ∀ x, f (a x) + b (g x) = x := by
  obtain ⟨a,ha⟩ := quasiInv_field f
  obtain ⟨b,hb⟩ := quasiInv_field g
  refine ⟨a.comp (LinearMap.id - b.comp g), b, fun x => ?_⟩
  obtain ⟨y,hy⟩ := (h (x - b (g x))).mp (by rw [map_sub,hb,sub_self])
  rw [← eq_sub_iff_add_eq, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, ← hy]
  exact ha y

end Field

variable {A B : Type} [CommRing A] [CommRing B] {U V W Z : Web A}

private lemma lift_root (hu : U.Good) (hv : V.Good) (φ : A →+* B) (h : Surjective φ)
    (f : U.fiber φ →ₗ[B] V.fiber φ) :
    ∃ a : U.root →ₗ[A] V.root, ∀ x, V.send φ (a x) = f (U.send φ x) := by
  let := Module.compHom (V.fiber φ) φ
  have := hu.projective
  let t := f.comp (U.send φ)
  obtain ⟨a,ha⟩ := Module.projective_lifting_property
    ({ V.send φ with map_smul' := (V.send φ).map_smul' } : V.root →ₗ[A] V.fiber φ)
    ({ t with map_smul' := t.map_smul' } : U.root →ₗ[A] V.fiber φ)
    ((hv.bc φ).surjective h)
  exact ⟨a, DFunLike.congr_fun ha⟩

private lemma mem_smul_of_zero (hv : V.Good) (m : Ideal A) {x : V.root}
    (h : V.send (algebraMap A (A ⧸ m)) x = 0) :
    x ∈ m • (⊤ : Submodule A V.root) := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  rw [← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_eq_zero_iff _ (LinearEquiv.injective _)]
  exact (hv.bc (algebraMap A (A ⧸ m))).equiv.injective (by rw [map_zero, IsBC.equiv_tmul, one_smul, h])

private lemma split_root (hu : U.Good) (hv : V.Good) (hw : W.Good)
    (f : Hom U V) (g : Hom V W)
    (zero : ∀ x, g.root (f.root x) = 0)
    (fiberwise : ∀ {F : Type} [Field F] (φ : A →+* F), Exact (f.app φ) (g.app φ)) :
    ∃ (a : V.root →ₗ[A] U.root) (b : W.root →ₗ[A] V.root),
      f.root.comp a + b.comp g.root = LinearMap.id := by
  have := hv.finite
  let H : Submodule A (Module.End A V.root) :=
    { carrier := {k | ∃ (a : V.root →ₗ[A] U.root) (b : W.root →ₗ[A] V.root),
        f.root.comp a + b.comp g.root = k}
      zero_mem' := ⟨0,0,by simp⟩
      add_mem' := by
        rintro _ _ ⟨a,b,rfl⟩ ⟨a',b',rfl⟩
        exact ⟨a+a',b+b',by rw [LinearMap.comp_add, LinearMap.add_comp, add_add_add_comm]⟩
      smul_mem' := by
        rintro r _ ⟨a,b,rfl⟩
        exact ⟨r • a,r • b,by rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_add]⟩ }
  apply one_mem_of_fibers H
  · rintro _ ⟨a,b,rfl⟩ _ ⟨a',b',rfl⟩
    refine ⟨a.comp (f.root.comp a' + b'.comp g.root), b.comp (g.root.comp b'), ?_⟩
    ext x
    change f.root (a _) + b (g.root _) = f.root (a _) + b (g.root (f.root _ + _))
    rw [map_add g.root, zero, zero_add]; rfl
  · intro m hm
    let := Ideal.Quotient.field m
    let φ := algebraMap A (A ⧸ m)
    have surj : Surjective φ := Ideal.Quotient.mk_surjective
    obtain ⟨r,s,e⟩ := split_field _ _ (fiberwise φ)
    obtain ⟨a,ha⟩ := lift_root hv hu φ surj r
    obtain ⟨b,hb⟩ := lift_root hw hv φ surj s
    refine ⟨_,⟨a,b,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    apply mem_smul_of_zero hv m
    change V.send φ (x - (f.app (.id A) (a x) + b (g.app (.id A) x))) = 0
    rw [map_sub, map_add, ← f.comm, ha, hb, ← g.comm, e, sub_self]

/-- Admits a generalized inverse. -/
def Regular (f : Hom U V) : Prop :=
  ∃ a : Hom V U, ∀ {B} [CommRing B] (φ : A →+* B) (x),
    f.app φ (a.app φ (f.app φ x)) = f.app φ x

def ExactAll (f : Hom U V) (g : Hom V W) : Prop :=
  ∀ {B} [CommRing B] (φ : A →+* B), Exact (f.app φ) (g.app φ)

/-- Fiber criterion for good short complexes. -/
lemma contract (hu : U.Good) (hv : V.Good) (hw : W.Good)
    (f : Hom U V) (g : Hom V W)
    (zero : ∀ {B} [CommRing B] (φ : A →+* B) (x), g.app φ (f.app φ x) = 0)
    (fiberwise : ∀ {F} [Field F] (φ : A →+* F), Exact (f.app φ) (g.app φ)) :
    ExactAll f g ∧ Regular f ∧ Regular g := by
  obtain ⟨a', b', e⟩ := split_root hu hv hw f g (zero _) fiberwise
  obtain ⟨a,rfl⟩ := hv.extend (V := U) a'
  obtain ⟨b,rfl⟩ := hw.extend (V := V) b'
  have eq {B} [CommRing B] (φ : A →+* B) (x) :
      f.app φ (a.app φ x) + b.app φ (g.app φ x) = x := by
    have : (f.app φ).comp (a.app φ) + (b.app φ).comp (g.app φ) = LinearMap.id := by
      apply (hv.bc φ).ext
      intro y
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        a.comm, g.comm, f.comm, b.comm, ← map_add]
      exact congrArg (V.send φ) (DFunLike.congr_fun e y)
    exact DFunLike.congr_fun this x
  have ker {B} [CommRing B] (φ : A →+* B) (x) (h : g.app φ x = 0) :
      f.app φ (a.app φ x) = x := by simpa only [h, map_zero, add_zero] using eq φ x
  refine ⟨?_,⟨a,fun φ x => ker _ _ (zero φ x)⟩,⟨b,?_⟩⟩
  · intro B _ φ x
    exact ⟨fun h => ⟨_,ker _ _ h⟩, by rintro ⟨y,rfl⟩; exact zero _ _⟩
  · intro B _ φ x
    simpa only [map_add, zero, zero_add] using congrArg (g.app φ) (eq φ x)

lemma injective_of_fibers (hu : U.Good) (hv : V.Good) (f : Hom U V)
    (fiberwise : ∀ {F} [Field F] (φ : A →+* F), Injective (f.app φ)) :
    (∀ {B} [CommRing B] (φ : A →+* B), Injective (f.app φ)) ∧ Regular f := by
  obtain ⟨h,-,r⟩ := contract hu hu hv 0 f (fun _ _ => map_zero _)
    (fun φ x => ⟨fun hx => ⟨0, fiberwise φ ((map_zero _).trans hx.symm)⟩, by
      rintro ⟨y,rfl⟩; exact map_zero _⟩)
  refine ⟨fun φ => (injective_iff_map_eq_zero _).mpr fun x hx => ?_, r⟩
  obtain ⟨_,rfl⟩ := (h φ x).mp hx
  rfl

variable {f : Hom U V} {g : Hom V W}

/-- A universal kernel of a regular map out of a good web is good. -/
lemma Regular.good_ker (r : Regular g) (hv : V.Good) (f : Hom U V)
    (inj : ∀ {B} [CommRing B] (φ : A →+* B), Injective (f.app φ)) (ex : ExactAll f g) :
    U.Good := by
  obtain ⟨b,hb⟩ := r
  have h {B} [CommRing B] (φ : A →+* B) (y : V.fiber φ) :
      ∃ x, f.app φ x = y - b.app φ (g.app φ y) :=
    (ex φ _).mp (by rw [map_sub, hb, sub_self])
  choose k hk using @h
  let a : Hom V U :=
    { app := fun φ =>
        { toFun := k φ
          map_add' := fun x y => inj φ (by
            simp only [map_add,hk]
            abel)
          map_smul' := fun c y => inj φ (by rw [hk,map_smul,map_smul,map_smul,hk]; exact (smul_sub ..).symm) }
      comm := fun φ y => inj φ (by
        change f.app φ (k _ _) = f.app φ (U.send φ (k _ _))
        rw [f.comm,hk,hk,g.comm,b.comm,map_sub]) }
  refine hv.retract f a (fun φ x => inj φ ?_)
  change f.app φ (k _ _) = _
  rw [hk, (ex φ _).mpr ⟨x,rfl⟩, map_zero, sub_zero]

lemma Regular.good_coker (r : Regular f) (hv : V.Good) (g : Hom V W)
    (surj : ∀ {B} [CommRing B] (φ : A →+* B), Surjective (g.app φ)) (ex : ExactAll f g) :
    W.Good := by
  obtain ⟨a,ha⟩ := r
  have h := @surj
  choose k hk using @h
  let b {B} [CommRing B] (φ : A →+* B) (z) := k φ z - f.app φ (a.app φ (k φ z))
  have e {B} [CommRing B] (φ : A →+* B) (y) :
      b φ (g.app φ y) = y - f.app φ (a.app φ y) := by
    obtain ⟨x,hx⟩ := (ex φ (k φ (g.app φ y) - y)).mp (by rw [map_sub,hk,sub_self])
    dsimp only [b]
    rw [← sub_eq_sub_iff_sub_eq_sub, ← map_sub, ← map_sub, ← hx, ha]
  let s : Hom W V :=
    { app := fun φ =>
        { toFun := b φ
          map_add' := by
            intro w z
            obtain ⟨x,rfl⟩ := surj φ w
            obtain ⟨y,rfl⟩ := surj φ z
            rw [← map_add, e, e, e, map_add, map_add]
            abel
          map_smul' := by
            intro c w
            obtain ⟨x,rfl⟩ := surj φ w
            rw [← map_smul, e, e, map_smul, map_smul]
            exact (smul_sub ..).symm }
      comm := fun φ z => by
        obtain ⟨y,rfl⟩ := surj _ z
        change b _ _ = V.send φ (b _ _)
        rw [← g.comm, e, e, a.comm, f.comm, map_sub] }
  refine hv.retract s g (fun φ z => ?_)
  change g.app φ (_ - f.app φ _) = _
  rw [map_sub, hk, (ex φ _).mpr ⟨_,rfl⟩, sub_zero]

end OAI.NumberTheory.BSD.RADCOM.AG.Web
