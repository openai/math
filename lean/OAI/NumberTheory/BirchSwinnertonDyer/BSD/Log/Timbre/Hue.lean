module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Inlet
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Trace.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap.DRExpansion

/-!
# Idempotent hues after scalar extension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Timbre

open CategoryTheory Module

variable {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]
  {D : Type*} [Category* D] [Preadditive D] [Linear L D] {S : D}
  (c : Timbre K S) (σ : K →ₐ[ℚ] L)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)

def flash : S ⟶ S := ∑ i, σ (b i) • c.scalar (b.traceDual i)

private lemma qscale (q : ℚ) (x : K) :
    c.scalar (q • x) = algebraMap ℚ L q • c.scalar x := by
  let := Module.compHom (S ⟶ S) (algebraMap ℚ L)
  exact map_rat_smul c.scalar q x

private lemma expand (x : K) :
    ∑ i, algebraMap ℚ L (b.traceDual.repr x i) • c.scalar (b.traceDual i) =
      c.scalar x := by
  simp only [← qscale,← map_sum, b.traceDual.sum_repr]


private lemma tr (i j : ι) (x : K) :
    b.traceDual.repr (b.traceDual i * x) j = b.repr (x * b j) i := by
  rw [Basis.traceDual_repr_apply]
  have h := b.traceDual.traceDual_repr_apply (x * b j) i
  rw [b.traceDual_traceDual] at h
  rw [h,Algebra.traceForm_apply,Algebra.traceForm_apply,_root_.mul_assoc,mul_comm (b.traceDual i)]

lemma flash_scalar (x : K) :
    c.flash σ b ≫ c.scalar x = σ x • c.flash σ b := by
  simp only [flash,Preadditive.sum_comp,Linear.smul_comp,c.mul,Finset.smul_sum]
  conv =>
    lhs; arg 2; ext i
    rw [← expand (L := L) c b (b.traceDual i * x)]
  simp only [Finset.smul_sum,smul_smul,tr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul,← map_mul]
  congr 1
  conv => rhs; rw [← b.sum_repr (x * b j), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def,map_mul σ,σ.commutes,mul_comm]


private lemma delta (τ : K →ₐ[ℚ] L) [Decidable (σ = τ)] :
    ∑ i, σ (b i) * τ (b.traceDual i) = if σ = τ then 1 else 0 := by
  classical
  let j := IsScalarTower.toAlgHom ℚ L (AlgebraicClosure L)
  have inj : Function.Injective (fun s : K →ₐ[ℚ] L => j.comp s) :=
    fun _ _ e => AlgHom.ext (fun x => j.injective (DFunLike.congr_fun e x))
  apply j.injective
  simp only [map_sum,map_mul]
  refine (P4.Coeff.GeoMap.traceDual_sum b (j.comp σ) (j.comp τ)).trans ?_
  simp [inj.eq_iff]

lemma flash_comp (τ : K →ₐ[ℚ] L) [Decidable (τ = σ)] :
    c.flash σ b ≫ c.flash τ b = if τ = σ then c.flash σ b else 0 := by
  conv => lhs; rhs; unfold flash
  simp only [Preadditive.comp_sum,Linear.comp_smul,flash_scalar,smul_smul,
    ← Finset.sum_smul,delta]
  split
  · rw [one_smul]
  · rw [zero_smul]


private lemma section_sum (h : Nat.card (K →ₐ[ℚ] L) = finrank ℚ K) (i) :
    ∑ τ : K →ₐ[ℚ] L, τ (b i) = algebraMap ℚ L (b.traceDual.repr 1 i) := by
  let j := IsScalarTower.toAlgHom ℚ L (AlgebraicClosure L)
  have bij : Function.Bijective (fun s : K →ₐ[ℚ] L => j.comp s) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => AlgHom.ext (fun x => j.injective (DFunLike.congr_fun e x)),
       by rw [AlgHom.card ℚ K (AlgebraicClosure L),← Nat.card_eq_fintype_card,h]⟩
  apply j.injective
  change j _ = j _
  rw [map_sum,j.commutes,Basis.traceDual_repr_apply, Algebra.traceForm_apply,one_mul,
      trace_eq_sum_embeddings]
  exact Equiv.sum_comp (Equiv.ofBijective _ bij) (fun s => s (b i))

lemma flash_sum (h : Nat.card (K →ₐ[ℚ] L) = finrank ℚ K) :
    ∑ τ : K →ₐ[ℚ] L, c.flash τ b = c.scalar 1 := by
  unfold flash
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, section_sum b h, expand]

def split : Timbre L S where
  scalar := AddMonoidHom.mk' (fun x => x • c.flash σ b) (fun x y => add_smul ..)
  mul x y := by
    classical
    change (x • c.flash σ b) ≫ (y • _) = (x*y) • _
    rw [Linear.smul_comp,Linear.comp_smul,smul_smul,flash_comp,_root_.ite_eq_left rfl]


lemma split_scalar (x) : (c.split σ b).scalar x = x • c.flash σ b := rfl

lemma split_one : (c.split σ b).scalar 1 = c.flash σ b := one_smul ..

lemma split_scale (x k) :
    (c.split σ b).scalar x ≫ c.scalar k = (c.split σ b).scalar (x * σ k) := by
  rw [split_scalar,split_scalar,Linear.smul_comp,flash_scalar,smul_smul]

lemma split_orth (τ : K →ₐ[ℚ] L) (ne : σ ≠ τ) :
    (c.split σ b).scalar 1 ≫ (c.split τ b).scalar 1 = 0 := by
  classical
  rw [split_one,split_one,flash_comp,_root_.ite_eq_right ne.symm]

/-- Applying additive functor. -/
def push {E : Type*} [Category* E] [Preadditive E] (F : D ⥤ E) [F.Additive] :
    Timbre K (F.obj S) where
  scalar := AddMonoidHom.mk' (fun x => F.map (c.scalar x)) (fun x y => by rw [map_add,F.map_add])
  mul x y := by
    change F.map _ ≫ F.map _ = F.map _
    rw [← F.map_comp,c.mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Timbre
