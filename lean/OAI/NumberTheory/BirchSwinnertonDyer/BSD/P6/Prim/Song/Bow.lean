module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Breath
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PassField
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Thetas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Tremble.Tremble

/-!
# Bow: connected variation at P
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

namespace Song

open Filter Topology
open scoped LocalNorm
variable [Palette] (p : Primes)
    {K : Type} [NontriviallyNormedField K] [LocalFld K]
    (e : Qa →+* AlgebraicClosure K)
    (u : Gauss ℤ)
local notation "Ka" => AlgebraicClosure K
local notation "j" => RingHom.toRatAlgHom e
local notation "Eb" => GS.bc refE.toGS (algebraMap ℚ K)
local notation "extPts" => refE.extend K Ka

def ratio (P : refE.pts K) (w : Gauss ℤ) (n : ℕ) (x : refE.pts Ka) : Ka :=
  theta u j (x + (p.val^n) • cmEt j w (extPts P)) / theta u j x

structure Hums (H : AddSubgroup (refE.pts Ka)) (P : refE.pts K) (v : K) : Prop where
  mem : extPts P ∈ H
  close (w : Gauss ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, gNorm u • x ∉ H → ‖ratio p e u P w n x - 1‖ < ε
  lim (w : Gauss ℤ) (x) (hx : gNorm u • x ∉ H) :
    Tendsto (fun n => (ratio p e u P w n x - 1) / (p.val:Ka)^n)
      atTop (𝓝 (dtheta u j x * (e (gEmbed w) * algebraMap K Ka v)))

structure Bow extends Rod p e where
  theta_unit (x) (hx : gNorm u • x ∉ H) : ‖theta u j x‖ = 1
  strike (P : (Eb).bounded) :
    ∃ b : ℕ, 0 < b ∧ Hums p e u H (b • P.val) (b • breath K P)

variable {u} [NormedAlgebra ℚ_[p] K]

private theorem bow (hu : u ≠ 0) (h : Covered e (feathers u)) :
    Nonempty (Bow p e u) := by
  obtain ⟨i,hi⟩ := h.sits
  obtain ⟨B,hB⟩ := exists_rod p h.good hi
  obtain ⟨a,ha,st⟩ := stirs_multiple p hi
  refine ⟨⟨B, ?_, ?_⟩⟩ <;> rw [hB]
  · intro x hx
    have h0 := st 0
    simp only [ZeroMemClass.coe_zero, smul_zero, map_zero] at h0
    exact (Tremble.thetaVaries p h (by rw [map_zero]; apply AddSubgroup.zero_mem)
      h0 1 hu).size ⟨x,hx⟩
  · intro P
    obtain ⟨b,hb,hp⟩ := BowModel.exists_mem_fog h.good p P.val
    refine ⟨a*b, mul_pos ha hb, ?_⟩
    rw [mul_smul,mul_smul,← map_nsmul]
    have hx : extPts (a • b • P.val) ∈ fogA h.good := by
      rw [map_nsmul]; apply AddSubgroup.nsmul_mem; exact hp
    have V (w) := Tremble.thetaVaries p h hx (st (b • P)) w hu
    refine ⟨hx, ?_, fun w x h => (V w).lim ⟨x,h⟩⟩
    intro w ε hε
    filter_upwards [(Metric.tendsto_nhds.mp (V w).close ε hε).curry] with n hn x h
    rw [eventually_top] at hn
    rw [←dist_eq_norm]
    exact hn ⟨x,h⟩

theorem eventually_bow (hu : u ≠ 0) :
    ∀ᶠ K : Port p in atTop, Nonempty (@Bow _ p K inferInstance inferInstance K.emb u) := by
  filter_upwards [eventually_covered p (feathers u) (feathers u).finite_toSet] with K h
  exact @bow _ p K inferInstance inferInstance K.emb _ inferInstance hu h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
