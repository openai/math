module

public import OAI.NumberTheory.Langlands.RingModel
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BaseChange
public import OAI.ArithmeticGeometry.Langlands.Adic.AdicRegular
public import Mathlib.LinearAlgebra.Dimension.Free

/-! Algebraic jets of de Rham periods. -/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open NumberTheory.Langlands

section
variable [PeriodRings] (p : ℕ) [Fact p.Prime]

/-- Jets; we only need the algebraic quotient. -/
def J (d : ℕ) := BdRPlus p ⧸ Ideal.span {BdRPlus.t p ^ d}

namespace J

open ArithmeticGeometry.Langlands

open BdRPlus

variable (d : ℕ)

@[no_expose] instance : CommRing (J p d) :=
  inferInstanceAs (CommRing (BdRPlus p ⧸ Ideal.span {t p ^ d}))

@[no_expose] instance : Algebra ℚ_[p] (J p d) :=
  inferInstanceAs (Algebra ℚ_[p] (BdRPlus p ⧸ Ideal.span {t p ^ d}))

def mk : BdRPlus p →ₐ[ℚ_[p]] J p d :=
  Ideal.Quotient.mkₐ _ _

lemma surj : Function.Surjective (mk p d) := Ideal.Quotient.mk_surjective

lemma mk_zero (x) : mk p d x = 0 ↔ t p ^ d ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

def lift {A : Type} [CommRing A] [Algebra ℚ_[p] A]
    (f : BdRPlus p →ₐ[ℚ_[p]] A) (h : f (t p ^ d) = 0) :
    J p d →ₐ[ℚ_[p]] A :=
  Ideal.Quotient.liftₐ _ f (fun _ e => by
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp e
    rw [map_mul, h, zero_mul])

lemma lift_mk {A : Type} [CommRing A] [Algebra ℚ_[p] A]
    (f : BdRPlus p →ₐ[ℚ_[p]] A) (h : f (t p ^ d) = 0) (x) :
    lift p d f h (mk p d x) = f x :=
  Ideal.Quotient.liftₐ_apply ..

variable {d} [PeriodRingModel]

lemma ext {x y} (h : ∀ d, mk p d x = mk p d y) : x = y := by
  have := (dvr p).adic
  exact sub_eq_zero.mp ((Adic.isHausdorff_iff_dvd _).mp inferInstance _
    (fun n => (mk_zero p n _).mp (by rw [map_sub, h, sub_self])))

def res : J p 1 →ₐ[ℚ_[p]] Cp p :=
  lift p 1 (theta p) (by simp)

lemma res_mk (x) : res p (mk p 1 x) = theta p x := lift_mk ..

variable {p} {e : ℕ}

abbrev action (g : Gp p) : BdRPlus p →ₐ[ℚ_[p]] BdRPlus p :=
  MulSemiringAction.toAlgHom _ _ g

def push (h : e ≤ d) (g : Gp p) : J p d →ₐ[ℚ_[p]] J p e :=
  lift p d ((mk p e).comp (action g)) (by
    rw [AlgHom.comp_apply, mk_zero, map_pow]
    apply (pow_dvd_pow _ h).trans
    apply pow_dvd_pow_of_dvd
    change _ ∣ g • t p
    rw [smul_t, Algebra.smul_def]
    exact dvd_mul_left ..)

lemma push_mk (h : e ≤ d) (g : Gp p) (x) :
    push h g (mk p d x) = mk p e (g • x) :=
  lift_mk p d ((mk p e).comp (action g)) _ x

lemma complete (x : ∀ d, J p d) (h : ∀ {d e} (l : e ≤ d), push l 1 (x d) = x e) :
    ∃ y, ∀ d, mk p d y = x d := by
  have := (dvr p).adic
  choose z hz using fun d => surj p d (x d)
  have c {m n} (l : m ≤ n) : t p ^ m ∣ z m - z n := by
    rw [← mk_zero, map_sub, sub_eq_zero, hz]
    simpa only [← hz n, push_mk, one_smul] using (h l).symm
  obtain ⟨y,hy⟩ := (Adic.isPrecomplete_iff_dvd (t p)).mp inferInstance z c
  exact ⟨y, fun n => by rw [← hz, eq_comm, ← sub_eq_zero, ← map_sub, mk_zero]; exact hy n⟩

end J
end

open scoped TensorProduct
open Module

variable {p : ℕ} [Fact p.Prime]
variable {V W U : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  [AddCommGroup W] [Module ℚ_[p] W] [AddCommGroup U] [Module ℚ_[p] U]
variable {A B C : Type} [CommRing A] [Algebra ℚ_[p] A]
  [CommRing B] [Algebra ℚ_[p] B] [CommRing C] [Algebra ℚ_[p] C]

abbrev across (f : A →ₐ[ℚ_[p]] B) (g : V →ₗ[ℚ_[p]] W) :=
  TensorProduct.map f.toLinearMap g

@[simp] lemma across_tmul (f : A →ₐ[ℚ_[p]] B) (g : V →ₗ[ℚ_[p]] W) (a x) :
    across f g (a ⊗ₜ x) = f a ⊗ₜ g x :=
  TensorProduct.map_tmul ..

abbrev same (f : A →ₐ[ℚ_[p]] B) : A ⊗[ℚ_[p]] V →ₗ[ℚ_[p]] B ⊗[ℚ_[p]] V :=
  across f LinearMap.id

@[simp] lemma same_tmul (f : A →ₐ[ℚ_[p]] B) (a) (x : V) :
    same f (a ⊗ₜ x) = f a ⊗ₜ x :=
  across_tmul ..

lemma same_repr {ι : Type*} (b : Basis ι ℚ_[p] V) (f : A →ₐ[ℚ_[p]] B) (x) (i) :
    (b.baseChange B).repr (same f x) i = f ((b.baseChange A).repr x i) := by
  induction x with
  | add _ _ hx hy => simp [hx,hy]
  | tmul => simp [Basis.baseChange_repr_tmul]

lemma same_cup (f : A →ₐ[ℚ_[p]] B) (g : V →ₗ[ℚ_[p]] W →ₗ[ℚ_[p]] U) (x y) :
    same f (baseChange₂ A g x y) =
      baseChange₂ B g (same f x) (same f y) := by
  induction x with
  | add _ _ hx hy => simp [hx,hy]
  | tmul =>
    induction y with
    | add _ _ hx hy => simp [hx,hy]
    | tmul => simp

lemma across_same {D : Type} [CommRing D] [Algebra ℚ_[p] D]
    (a : A →ₐ[ℚ_[p]] B) (b : B →ₐ[ℚ_[p]] D)
    (c : A →ₐ[ℚ_[p]] C) (d : C →ₐ[ℚ_[p]] D)
    (h : ∀ x, b (a x) = d (c x))
    (g : V →ₗ[ℚ_[p]] W) (x) :
    across b g (same a x) = same d (across c g x) := by
  induction x with
  | add _ _ hx hy => simp [hx,hy]
  | tmul => simp [h]

variable [PeriodRings] [PeriodRingModel]

namespace J

abbrev cut (p : ℕ) [Fact p.Prime] (d : ℕ) {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] :
    BdRPlus p ⊗[ℚ_[p]] V →ₗ[ℚ_[p]] J p d ⊗[ℚ_[p]] V :=
  same (mk p d)

lemma cut_ext {x y : BdRPlus p ⊗[ℚ_[p]] V}
    (h : ∀ d, cut p d x = cut p d y) : x = y := by
  let b := Free.chooseBasis ℚ_[p] V
  refine (b.baseChange _).ext_elem fun i => ext p fun d => ?_
  rw [← same_repr, ← same_repr]
  exact congrArg (fun z => (b.baseChange _).repr z i) (h d)

lemma cut_complete [Module.Finite ℚ_[p] V] (x : ∀ d, J p d ⊗[ℚ_[p]] V)
    (h : ∀ {d e} (l : e ≤ d), same (push l 1) (x d) = x e) :
    ∃ y, ∀ d, cut p d y = x d := by
  let b := Free.chooseBasis ℚ_[p] V
  choose z hz using fun i => complete (fun d => (b.baseChange _).repr (x d) i)
    (fun _ => by rw [← same_repr, h])
  obtain ⟨y,hy⟩ := (b.baseChange _).repr.surjective (Finsupp.equivFunOnFinite.symm z)
  exact ⟨y, fun d => (b.baseChange _).ext_elem fun i => by
    rw [cut, same_repr, hy]
    exact hz i d⟩

end J
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
