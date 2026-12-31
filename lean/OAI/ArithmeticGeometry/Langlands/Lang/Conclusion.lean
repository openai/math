module

public import OAI.ArithmeticGeometry.Langlands.UnramifiedPeriods.LangAPI
public import OAI.ArithmeticGeometry.Langlands.Lang.Model
public import OAI.ArithmeticGeometry.Langlands.CompleteUnramMap
import OAI.ArithmeticGeometry.Langlands.Additive
import OAI.ArithmeticGeometry.Langlands.PeriodInertia

/-!
# Unramified periods from the crystalline period map
-/

public section

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands.Lang

open NumberTheory.Langlands

open AbsGal

variable {p : ℕ} [Fact p.Prime]

private theorem good_completeUnram (g : Gp p) (hg : periodUnram.IsFrob g)
    {f : ℕ} (hf : f ≠ 0) : Good (completeUnram p) (g^f) where
  additive n hn := by
    rw [← pow_mul]
    exact completeUnram.lang_additive hg (mul_ne_zero hf hn)
  resolution n hn := by
    obtain ⟨N,a,b,_,hab,hs⟩ := completeUnram.exists_resolution hg hf hn
    exact ⟨N,a,b, fun j => (hab j).2.2, hs⟩

variable [PeriodRings]

theorem hasModels [CompleteUnramMap] : HasModels where
  exists_model p _ := by
    have hf := periodUnram.isFrob_aFrob p
    have he (g h : Gp p) (hgh : degree ℚ_[p] g = degree ℚ_[p] h)
        (x : QpBar p) (n : ℕ) (hn : p.Coprime n) (hx : x^n = 1) : g x = h x := by
      have hfix : h⁻¹ * g ∈ (periodUnram p).fixingSubgroup := by
        rw [periodUnram.fixingSubgroup_eq]
        change degree ℚ_[p] _ = 1
        rw [map_mul, map_inv, hgh, inv_mul_cancel]
      have e : h.symm (g x) = x := hfix ⟨x, periodUnram.mem p hn hx⟩
      rw [← h.apply_symm_apply (g x), e]
    obtain ⟨i,hg,hφ,hi⟩ := CompleteUnramMap.exists_hom p
    exact ⟨{
      K := completeUnram p
      smul_eq := fun e => completeUnram.smul_eq_of_root (he _ _ e)
      good := fun _ => good_completeUnram _ hf
      map := i
      equivariant := hg
      phi := hφ _ hf
      integral := hi
    }⟩

theorem unramifiedPeriods [HasModels] : UnramifiedPeriods where
  exists_matrix {p} _ _ ho _ _ _ ρ hc hi := by
    obtain ⟨U⟩ := HasModels.exists_model p
    exact U.subgroup ho ρ hc hi

end OAI.ArithmeticGeometry.Langlands.Lang
