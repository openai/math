module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm.GmUnit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs

/-!
# Tate module of Gm
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped TensorProduct RepNotation

namespace BSD.Common.GS.Gm

variable {K : Type} [Field K] {p : Nat.Primes}

lemma tate_unit_pow (x : (Gm K).Tp p) (n : ℕ) :
    (unit (x n)).val ^ (p.val ^ n) = 1 := by
  simpa using congrArg (fun z => (unit z).val) (x.pow_smul n)

lemma tate_unit_primitive {x : (Gm K).Tp p} (hx : x 1 ≠ 0) (n : ℕ) :
    IsPrimitiveRoot (unit (x n)).val (p.val ^ n) := by
  rw [IsPrimitiveRoot.iff_orderOf]
  cases n with
  | zero => simp
  | succ n =>
    refine orderOf_eq_prime_pow ?_ (tate_unit_pow _ _)
    have h : p.val ^ n • x (n + 1) = x 1 := by
      rw [Nat.add_comm n]
      exact x.pow_step n 1
    intro hh
    apply hx
    rw [← h]
    apply ext_val
    simpa using hh

lemma bijective_smul_gen {x : (Gm K).Tp p} (hx : x 1 ≠ 0) :
    Function.Bijective (fun r : ℤ_[p] => r • x) := by
  refine ⟨smul_left_injective _ (by rintro rfl; exact hx rfl), ?_⟩
  apply (LinearMap.range_eq_top (f := LinearMap.toSpanSingleton ℤ_[p] _ x)).mp
  apply Tate.top_of_apply_one _ (Submodule.fg_range _)
  intro y
  obtain ⟨i,-,hi⟩ :=
    (tate_unit_primitive hx 1).eq_pow_of_pow_eq_one (tate_unit_pow y 1)
  refine ⟨i • x, ⟨i, Nat.cast_smul_eq_nsmul _ _ _⟩, ext_val ?_⟩
  simpa using hi

lemma smul_surjective {R : Type} [CommRing R] {L : Type} [Field L] [IsAlgClosed L]
    (a : R →+* L) (n : ℕ) [NeZero n] :
    Function.Surjective (fun x : (Gm R).pt a => n • x) := by
  intro x
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (unit x).val (NeZero.pos n)
  have hz₀ : z ≠ 0 := by
    rintro rfl
    exact (unit x).ne_zero (hz.symm.trans (zero_pow (NeZero.ne _)))
  refine ⟨unit.symm (Units.mk0 z hz₀), ext_val ?_⟩
  simpa using hz

lemma exists_gen (K : Type) [Field K] (p : Nat.Primes) [NeZero (p.val : K)] :
    ∃ x : (Gm K).Tp p, x 1 ≠ 0 := by
  have := NeZero.of_faithfulSMul K (AlgebraicClosure K) p.val
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) p.val
  let z : (Gm K).pts (AlgebraicClosure K) := unit.symm (hζ.isUnit (NeZero.ne _)).unit
  have hz : (p.val ^ 1) • z = 0 := by
    apply ext_val
    simpa [z] using hζ.pow_eq_one
  obtain ⟨x,hx⟩ := Tate.proj_surjective (p := p) (smul_surjective _ _) 1
    ⟨z, ntors.mem_iff.mpr hz⟩
  refine ⟨x,?_⟩
  rw [show x 1 = z from congrArg Subtype.val hx]
  intro h
  apply hζ.ne_one p.prop.one_lt
  simpa [z] using congrArg (fun y => (unit y).val) h

variable {x : (Gm K).Tp p}

def genT (hx : x 1 ≠ 0) : ℤ_[p] ≃ₗ[ℤ_[p]] (Gm K).Tp p :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ _) (bijective_smul_gen hx)

def genV (hx : x 1 ≠ 0) : ℚ_[p] ≃ₗ[ℚ_[p]] (Gm K).Vp p :=
  (TensorProduct.AlgebraTensorModule.rid _ _ _).symm.trans ((genT hx).baseChange _ _ _ _)

@[simp] lemma genT_apply (hx : x 1 ≠ 0) (a : ℤ_[p]) :
    genT hx a = a • x := rfl

@[simp] lemma genV_apply (hx : x 1 ≠ 0) (a : ℚ_[p]) :
    genV hx a = a ⊗ₜ x := by simp [genV]

lemma finrank_Tp [NeZero (p.val : K)] :
    Module.finrank ℤ_[p] ((Gm K).Tp p) = 1 := by
  obtain ⟨_,hx⟩ := exists_gen K p
  rw [← (genT hx).finrank_eq, Module.finrank_self]

lemma finrank_Vp [NeZero (p.val : K)] :
    Module.finrank ℚ_[p] ((Gm K).Vp p) = 1 := by
  obtain ⟨_,hx⟩ := exists_gen K p
  rw [← (genV hx).finrank_eq, Module.finrank_self]

variable [CharZero K]

lemma ρT_cyc (σ : GalAbs K) (x : (Gm K).Tp p) :
    (Gm K).ρT p σ x = (cyc K p σ).val • x := by
  refine Tate.ext (fun n => ext_val ?_)
  simpa [Tate.smul_apply, cyc_toZModPow] using cycMod_spec σ (tate_unit_pow x n)

lemma ρV_cyc (σ : GalAbs K) (x : (Gm K).Vp p) :
    (Gm K).ρV p σ x = algebraMap ℤ_[p] ℚ_[p] (cyc K p σ).val • x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add => simp_all [smul_add]
  | tmul a y =>
    rw [ρV_tmul, ρT_cyc, TensorProduct.tmul_smul, ← algebraMap_smul ℚ_[p]]

lemma ρVC_cyc [Algebra ℚ_[p] ℂ] (σ : GalAbs K) (x : (Gm K).VpC p) :
    (Gm K).ρVC p σ x =
      algebraMap ℚ_[p] ℂ (algebraMap ℤ_[p] ℚ_[p] (cyc K p σ).val) • x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add => simp_all [smul_add]
  | tmul a y =>
    rw [ρVC_tmul, ρV_cyc, TensorProduct.tmul_smul, ← algebraMap_smul ℂ]

def isoCycT (hx : x 1 ≠ 0) :
    Representation.line ((Units.coeHom _).comp (cyc K p)) ≃ᵣ (Gm K).ρT p :=
  .ofLinearEquiv (genT hx) (fun σ r => by rw [ρT_cyc, ← map_smul]; rfl)

def isoCycV (hx : x 1 ≠ 0) :
    Representation.line ((algebraMap ℤ_[p] ℚ_[p]).toMonoidHom.comp
      ((Units.coeHom _).comp (cyc K p))) ≃ᵣ (Gm K).ρV p :=
  .ofLinearEquiv (genV hx) (fun σ r => by rw [ρV_cyc, ← map_smul]; rfl)

lemma isoCycT_apply (hx : x 1 ≠ 0) (a : ℤ_[p]) :
    isoCycT hx a = a • x := rfl

lemma isoCycV_apply (hx : x 1 ≠ 0) (a : ℚ_[p]) :
    isoCycV hx a = a ⊗ₜ x := genV_apply ..

end BSD.Common.GS.Gm

end OAI.NumberTheory.BirchSwinnertonDyer
