module

public import OAI.NumberTheory.EllipticRank.Inv.Scale
public import OAI.NumberTheory.EllipticRank.Inv.Grains

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale
open Grains

variable (s : Scale)

/-- Primary internal working scale: e.g. trade rounding, route workload, execution radii. -/
def T : ℕ := s.M ^ s.J

/-- Room for one stabilization layer. -/
def F : ℕ := s.T ^ s.J

/-- Room for `J` layers. -/
def R : ℕ := s.F ^ s.J

theorem H_eq : s.H = (s.R : ℝ)^s.J := by
  simp [H,R,F,T, ← pow_mul, show s.J^4 = s.J*s.J*s.J*s.J by simp [pow_succ]]

theorem grain0 : Grain 1000000 [(s.J,1),(s.l,1),(s.L,32),(s.G,32),(s.M,64)] := by
  simp only [Grain,Gaps,pow_one]
  exact ⟨Nat.cast_le.mpr s.large,Nat.cast_le.mpr s.J_le,s.l_le,s.L_le,s.G_le,trivial⟩

/-- Scale chain used by `pay`. -/
theorem grain : Grain 1000000 [(s.J,1),(s.l,1),(s.L,32),(s.G,32),(s.M,64),
    (s.T,1000000),(s.F,1000000),(s.R,1000000),(s.H,1000000)] := by
  have h := s.grain0
  simp only [Grain,Gaps] at h ⊢
  obtain ⟨a,b,c,d,e,_⟩ := h
  have mup {x : ℕ} (hx : 1 ≤ x) : (x : ℝ)^1000000 ≤ ((x ^ s.J : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hx) s.large
  have m : 1 ≤ s.M := by grains s.grain0
  have t : 1 ≤ s.T := one_le_pow₀ m
  have f : 1 ≤ s.F := one_le_pow₀ t

  refine ⟨a,b,c,d,e,mup m,mup t,mup f,?_,trivial⟩
  simpa [H_eq] using mup (show 1 ≤ s.R from one_le_pow₀ f)

theorem H_pos : 0 < s.H := by grains s.grain
theorem M_pos : 0 < s.M := by grains s.grain
theorem L_pos : 0 < s.L := by grains s.grain
theorem B_pos : 0 < s.B := by grains s.grain [s.B_ge]

end OAI.NumberTheory.EllipticRank.Inv.Scale
