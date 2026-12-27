module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Field
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.CycloImpl.CycloImpl

/-! Cyclotomic notation and marks. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Modular.GF
open Auto
open scoped Matrix MatrixGroups

variable (N : ℕ) [NeZero N]

lemma qp_primitive : IsPrimitiveRoot (qp N 1) N := by
  simpa [qp,Function.Periodic.qParam] using Complex.isPrimitiveRoot_exp N (NeZero.ne _)

private lemma card : Nat.card (rootsOfUnity N ℂ) = N := by
  simpa [Nat.card_eq_fintype_card] using (qp_primitive N).card_rootsOfUnity

def cyc : (ℂ ≃+* ℂ) →* (ZMod N)ˣ := modularCyclotomicCharacter ℂ (card N)

variable (σ : ℂ ≃+* ℂ)

lemma cyc_spec {z : ℂ} (h : z ^ N = 1) :
    σ z = z ^ (cyc N σ).val.val :=
  modularCyclotomicCharacter.spec _ (card N) σ (rootsOfUnity.mkOfPowEq z h).property

lemma cyc_unique {z : ℂ} (h : IsPrimitiveRoot z N) (a : ZMod N) :
    (cyc N σ).val = a ↔ σ z = z ^ a.val := by
  rw [cyc_spec _ _ h.pow_eq_one]
  exact ⟨fun e ↦ by rw [e],fun e ↦ ZMod.val_injective _ <|
    h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e⟩

private lemma hit (u : (ZMod N)ˣ) :
    ∃ (σ : ℂ ≃+* ℂ) (z : ℂ), IsPrimitiveRoot z N ∧ σ z = z ^ u.val.val := by
  exact CycloImpl.hit N u


lemma cyc_surjective : Function.Surjective (cyc N) := fun u ↦ by
  obtain ⟨σ,z,h,e⟩ := hit N u
  exact ⟨σ, Units.ext ((cyc_unique N σ h _).mpr e)⟩

lemma rat_of_fixed (x : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, σ x = x) : ∃ c : ℚ, ↑c = x := by
  exact CycloImpl.fixed x h

@[expose] def dmat : GL2 (ZMod N) := GL2.diag 1 (cyc N σ)

@[simp] lemma det_dmat : (dmat N σ).det = cyc N σ := by simp [dmat]

lemma dmat_mul (τ : ℂ ≃+* ℂ) : dmat N (σ * τ) = dmat N σ * dmat N τ := by
  simp [dmat, GL2.diag_mul]

variable {M : ℕ} [NeZero M]

lemma cast_cyc (h : N ∣ M) :
    ZMod.castHom h _ (cyc M σ).val = (cyc N σ).val := by
  have k : (qp N 1) ^ M = 1 := by
    obtain ⟨_,e⟩ := h
    rw [e,pow_mul,(qp_primitive N).pow_eq_one,one_pow]
  symm
  apply (cyc_unique N σ (qp_primitive N) _).mpr
  rw [cyc_spec _ _ k]
  generalize (cyc M σ).val = b
  conv_rhs => rw [← ZMod.natCast_zmod_val b,map_natCast,ZMod.val_natCast]
  exact pow_eq_pow_mod _ (qp_primitive N).pow_eq_one


lemma cast_dmat (h : N ∣ M) :
    GL2.map (ZMod.castHom h _) (dmat M σ) = dmat N σ := by
  rw [dmat,dmat,GL2.map_diag,map_one]
  exact congrArg _ (Units.ext (cast_cyc N σ h))

lemma exists_red_dmat (g : GL2 (ZMod N)) :
    ∃ γ σ, red N γ * dmat N σ = g := by
  obtain ⟨s,e⟩ := cyc_surjective N g.det
  obtain ⟨γ,h⟩ := exists_red (g * (dmat N s)⁻¹) (by simp [e])
  exact ⟨γ,s,by simp [h]⟩

lemma exists_twist (γ : SL(2,ℤ)) :
    ∃ δ, red N γ * dmat N σ = dmat N σ * red N δ := by
  obtain ⟨δ,h⟩ := exists_red ((dmat N σ)⁻¹ * (red N γ * dmat N σ)) (by simp)
  exact ⟨δ,by simp [h]⟩

@[expose] def root (a : ZMod N) := qp N 1 ^ a.val

lemma root_nat (n : ℕ) : root N n = qp N 1 ^ n := by
  rw [root,ZMod.val_natCast,pow_eq_pow_mod n (qp_primitive N).pow_eq_one]

@[simp] lemma root_zero : root N 0 = 1 := by simpa using root_nat N 0

lemma root_injective : Function.Injective (root N) := fun _ _ h ↦ ZMod.val_injective _ <|
  (qp_primitive N).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h


lemma root_add (a b : ZMod N) : root N (a+b) = root N a * root N b := by
  rw [← ZMod.natCast_zmod_val a,← ZMod.natCast_zmod_val b,← Nat.cast_add]
  simp only [root_nat,pow_add]

lemma root_neg (a : ZMod N) : root N (-a) = (root N a)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [← root_add,add_neg_cancel,root_zero])).symm

lemma root_int (i : ℤ) : root N i = qp N i := by
  have e : root N i = qp N 1 ^ i := by
    rcases i with n | n
    · simpa using root_nat N n
    · rw [show Int.negSucc n = -((n+1:ℕ):ℤ) from rfl,
         Int.cast_neg, Int.cast_natCast, root_neg,root_nat,zpow_neg,zpow_natCast]
  rw [e]
  simp [qp,Function.Periodic.qParam,← Complex.exp_int_mul,
    div_mul_eq_mul_div,mul_comm (i:ℂ)]

lemma map_root (a : ZMod N) : σ (root N a) = root N (a * (cyc N σ).val) := by
  rw [root,map_pow,cyc_spec _ _ (qp_primitive N).pow_eq_one,← pow_mul,mul_comm,← root_nat]
  simp

end BSD.Modular.GF

@[expose] public section
namespace BSD.Modular.GF
open Auto
open scoped Matrix

/-- Torsion mark, row vector convention. -/
abbrev Mark (N : ℕ) := Fin 2 → ZMod N

namespace Mark
variable {N : ℕ}

def act (t : Mark N) (g : GL2 (ZMod N)) : Mark N := t ᵥ* g.mat

variable (t u : Mark N) (g h : GL2 (ZMod N))

lemma act_apply (i) : t.act g i = t 0 * g 0 i + t 1 * g 1 i :=
  Fin.sum_univ_two (fun j ↦ t j * g j i)


@[simp] lemma act_one : t.act 1 = t := Matrix.vecMul_one _
lemma act_mul : t.act (g*h) = (t.act g).act h := (Matrix.vecMul_vecMul ..).symm

@[simp] lemma act_zero : act 0 g = 0 := Matrix.zero_vecMul _
lemma act_add : act (t+u) g = t.act g + u.act g := Matrix.add_vecMul ..
lemma act_neg : act (-t) g = -t.act g := Matrix.neg_vecMul ..

def acting : Mark N ≃+ Mark N where
  toFun t := act t g
  invFun t := act t g⁻¹
  map_add' _ _ := act_add ..
  left_inv _ := by dsimp; rw [←act_mul,mul_inv_cancel,act_one]
  right_inv _ := by dsimp; rw [←act_mul,inv_mul_cancel,act_one]

@[simp] lemma act_eq_zero : t.act g = 0 ↔ t = 0 := map_eq_zero_iff (acting g) (acting g).injective

lemma row_act (i : Fin 2) : act (g i) h = (g*h) i := rfl

@[simp] lemma act_dmat_zero [NeZero N] (σ : ℂ ≃+* ℂ) :
    t.act (dmat N σ) 0 = t 0 := by simp [act_apply,dmat]

@[simp] lemma act_dmat_one [NeZero N] (σ : ℂ ≃+* ℂ) :
    t.act (dmat N σ) 1 = t 1 * (cyc N σ).val := by simp [act_apply,dmat]

end Mark
end BSD.Modular.GF
end

end OAI.NumberTheory.BirchSwinnertonDyer
