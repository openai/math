module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Cell
import OAI.NumberTheory.Transcendence.Groups.Arith.Neat
import OAI.NumberTheory.Transcendence.Groups.Arith.Levels

/-!
# Integral and neat group

At crisp Jacobi levels the multiplier on Γ is trivial.
Also, the kernel of p on Γ is contained in W.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Tri

lemma int_bottom {g} (hg : g ∈ S.J.pts ℤ) (x y : ℤ) :
    ∃ z : ℤ, (z:ℂ) = botC (run g.val (tri x 0 y)) := by
  apply Subring.mem_bot.mp
  rw [run_eq]
  apply sum_mem
  intro i _
  refine mul_mem (Subring.mem_bot.mpr (mem_subpoints_int.mp hg (false,_,i))) ?_
  rcases i with i|i|i
  · exact intCast_mem _ _
  · exact zero_mem _
  · exact intCast_mem _ _

lemma int_u {z} (hz : S.u z ∈ S.J.pts ℤ) : ∃ a : ℤ, (a:ℂ) = z := by
  simpa [S.run_u] using S.int_bottom hz 1 0

lemma int_mj {g} (hg : g ∈ S.J.pts ℤ) : ∃ a : ℤ, (a:ℂ) = (S.mj g:ℂ) := by
  simpa [S.run_topFree] using S.int_bottom hg 0 1

lemma mj_sq {g} (hg : g ∈ S.J.pts ℤ) : S.mj g ^ 2 = 1 := by
  obtain ⟨a,ha⟩ := S.int_mj hg
  obtain ⟨b,hb⟩ := S.int_mj ((S.J.pts ℤ).inv_mem hg)
  have h : (a:ℂ) * b = 1 := by rw [ha,hb,map_inv]; exact (S.mj g).val_inv
  have e : IsUnit a := IsUnit.of_mul_eq_one b (by exact_mod_cast h)
  have t : a^2 = 1 := by rcases Int.isUnit_iff.mp e with rfl|rfl <;> norm_num
  exact Units.ext (by rw [Units.val_pow_eq_pow_val,← ha,Units.val_one]; exact_mod_cast t)

variable [Needs] {K : S.jac.Level} {g : S.J}

lemma mj_eq (hc : S.jac.IntegralNeat K) (hg : g ∈ S.jac.Gamma K) : S.mj g = 1 :=
  (neat_iff S.J.closed _).mp hc.neat g hg _ S.mj_regular.zClosed_ker 2 (by decide)
    (show S.mj (g^2) = 1 by rw [map_pow,S.mj_sq (hc.integral hg)])

lemma kernel_p (hc : S.jac.IntegralNeat K) (hg : g ∈ S.jac.Gamma K) (hp : S.p g = 1) :
    S.lev g = 1 := by
  have hm : S.m (S.P g) = 1 := by rw [S.m_P,S.mj_eq hc hg]
  rw [S.lev_one]
  rcases S.center_sign ((S.adj.2 _).mp hp) hm with h|h
  · exact h
  refine (neat_iff S.J.closed _).mp hc.neat g hg _ S.P.regular.zClosed_ker 2 (by decide) ?_
  change S.P (g^2) = 1
  rw [map_pow,h,← map_pow,show (-1:ℂˣ)^2 = 1 by apply Units.ext; norm_num,map_one]

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
