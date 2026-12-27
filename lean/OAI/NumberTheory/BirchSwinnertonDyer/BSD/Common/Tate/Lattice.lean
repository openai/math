module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate.Tower
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# A lattice test for computing the Tate module

Used, e.g., when the Betti lattice maps via exponentials.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate

open TensorProduct IsLocalRing

variable {p : Nat.Primes} {L A : Type*} [AddCommGroup L] [AddCommGroup A]

private theorem approx_tensor (x : ℤ_[p] ⊗[ℤ] L) :
    ∃ l y, x = 1 ⊗ₜ[ℤ] l + (p : ℕ) • y := by
  induction x using _root_.TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨l,u,rfl⟩ := hx
    obtain ⟨k,v,rfl⟩ := hy
    exact ⟨l+k,u+v,by rw [smul_add, tmul_add, add_add_add_comm]⟩
  | tmul z l =>
    let n := (PadicInt.toZMod z).val
    have h : (↑(p : ℕ) : ℤ_[p]) ∣ z - n := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast]
      simp only [n, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨w,hw⟩ := h
    refine ⟨n • l, w ⊗ₜ l, ?_⟩
    conv_lhs => rw [show z = n • 1 + (p : ℕ) • w from by
      rw [nsmul_eq_mul, mul_one, nsmul_eq_mul, ← hw, add_sub_cancel]]
    rw [add_tmul, ← smul_tmul', ← smul_tmul', tmul_smul]


/-- To check `ℤp ⊗ L ≃ Tate p A`, it suffices to check mod p.
Here both tests are phrased via evaluation at layer one. -/
theorem isBaseChange [Module.Finite ℤ L] (f : L →ₗ[ℤ] Tate p A)
    (hs : ∀ x : Tate p A, ∃ l, f l 1 = x 1)
    (hi : ∀ l, f l 1 = 0 → ∃ t, l = (p : ℕ) • t) :
    IsBaseChange ℤ_[p] f := by
  let b := TensorProduct.isBaseChange ℤ L ℤ_[p]
  let F := b.lift f
  have hF (l) : F (1 ⊗ₜ l) = f l := b.lift_eq _ _
  have s : F.range = ⊤ := top_of_apply_one _ (Submodule.fg_range _) fun x =>
    let ⟨l,hl⟩ := hs x
    ⟨_,⟨_,hF l⟩,hl⟩
  suffices F.ker = ⊥ from IsBaseChange.of_equiv (LinearEquiv.ofBijective F
    ⟨LinearMap.ker_eq_bot.mp this, LinearMap.range_eq_top.mp s⟩) hF
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
    (IsNoetherian.noetherian _) ?_ (maximalIdeal_le_jacobson _)
  intro x hx
  rw [LinearMap.mem_ker] at hx
  obtain ⟨l,y,hx'⟩ := approx_tensor x
  have hl : f l 1 = 0 := by
    rw [hx', map_add, hF, map_nsmul] at hx
    have hy := DFunLike.congr_fun hx 1
    rw [add_apply, nsmul_apply, show (p : ℕ) • F y 1 = 0 by simp] at hy
    simpa using hy

  obtain ⟨t,rfl⟩ := hi _ hl
  rw [tmul_smul, ← smul_add, ← Nat.cast_smul_eq_nsmul ℤ_[p]] at hx'
  rw [hx', map_smul] at hx
  rw [hx']
  refine Submodule.smul_mem_smul ?_ ?_
  · rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  · exact (smul_eq_zero.mp hx).resolve_left (by exact_mod_cast p.prop.ne_zero)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate
