module

public import OAI.NumberTheory.EllipticRank.Ambient.Menu.Usher

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Rect

open Usher NumberField

variable {K L J : Type} [Field K]

def Blurred (A : Matrix L L K) (m : ℕ) :=
  ∃ B, Integral B ∧ A = (m : K) • B

theorem blurred_zero (m : ℕ) : Blurred (0 : Matrix L L K) m :=
  ⟨0,integral_zero, by rw [smul_zero]⟩

theorem blurred_multiple {A : Matrix L L K} (h : Integral A)
    {m n : ℕ} (dv : m ∣ n) : Blurred ((n : K) • A) m := by
  obtain ⟨l,rfl⟩ := dv
  rw [Nat.cast_mul,mul_smul]
  exact ⟨_,h.smul (isIntegral_natCast _),rfl⟩

variable [Fintype L]

theorem Blurred.act {A : Matrix L L K} {m : ℕ} (h : Blurred A m)
    (x : L → 𝓞 K) : ∃ y, Track.act A x = m • y := by
  obtain ⟨B,h,rfl⟩ := h
  refine ⟨Track.act B x, ?_⟩
  have e := Track.coe_act (h.smul (isIntegral_natCast m)) x
  rw [Matrix.smul_mulVec, ← Track.coe_act h x] at e
  funext i
  rw [Pi.smul_apply,nsmul_eq_mul]
  ext
  push_cast
  exact congrFun e i

variable [NumberField K] [Fintype J]

theorem blurred_coord {a : Cols K L J} {m : ℕ} (h : ∀ j σ, Blurred (a j σ) m)
    (k : Kit K) (σ) (x) (i) :
    (k.coord L (columns a 1 σ x) i : ZMod m) = 0 := by
  obtain ⟨y,hy⟩ : ∃ y, columns a 1 σ x = m • y := by
    choose y hy using fun j => (h j σ).act (x j)
    exact ⟨∑ j, y j, by simp [columns,hy,Finset.smul_sum]⟩
  rw [hy,map_nsmul,Pi.smul_apply,nsmul_eq_mul]
  simp

end Rect
end OAI.NumberTheory.EllipticRank.Casting
