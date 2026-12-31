module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Focus.Frame.FocusLower
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FocusSlopeAPI

/-!
# Vanishing capacity penalty from kernel-source concentration
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Focus

open scoped Ac
open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T W X : C}
variable {R : Arith} {F : TFun C R.B} {f : S.Emb (R.wireOver F)}

open Filter Topology

/-- Concentration input needed for a width u, focus mass parameter ν. -/
structure Cheap (u r ν ε : ℝ) (A : R.Bundle) (x : A.Cut) : Prop where
  rat : A.Rational x
  pos : 0 < ν
  size : A.rank - rk x = r * ν
  penalty : (R.capacity ν rat.subbundle.obj +
    R.capacity (ν - u) rat.quotBundle.obj) / ν ≤ ε

variable {u r ν ε : ℝ}

theorem Cheap.frame {k : S.pred W}
    (h : Cheap u r ν ε (F W) (f k)) (hr : 0 < r) :
    ∃ j : Frame f k, j.penalty u ν ≤ ε ∧ S.mass W - rk k = r * ν := by
  have size : S.mass W - rk k = r * ν := by
    rw [← WinRead.rank_map_wire f, ← f.rk_app k]
    exact h.size
  exact ⟨⟨size.symm ▸ mul_pos hr h.pos, h.rat⟩, h.penalty, size⟩

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
variable {κ : KernelSource R G} [R.Coherent]

theorem eventually_cheap (hr : κ.RankLaws) (hs : κ.FocusSlopeLaws)
    (hu : 0 < u) (he : 0 < ε) :
    ∀ᶠ p in κ.focusing u 1, Cheap u κ.mult p.mass ε (κ.T u) (κ.ker u p) := by
  let q (p : Profile G) := κ.residue u p
  have h := κ.aims_focusing u 1
  have hq := hs.concentration hr h hu tendsto_const_nhds
  rw [TimeGroup.scale_one, mul_one] at hq
  have hk := ((tendsto_const_nhds (x := (1:ℝ))).sub h.moment_div_mass).abs
  rw [TimeGroup.scale_one, sub_self, abs_zero] at hk
  have hb := (hk.mul_const (κ.T u).rank).add (hq.add (h.mass.const_mul κ.mult))
  simp only [zero_mul, mul_zero, add_zero] at hb
  filter_upwards [hb.eventually (ge_mem_nhds he), h.rational hr hu tendsto_const_nhds,
    h.mass_lt tendsto_const_nhds hu, h.mass_pos, h.lsc] with p hp rat hpu hpos lsc
  change |1 - p.moment / p.mass| * (κ.T u).rank +
    ((q p).dAbs u / p.mass + κ.mult * p.mass) ≤ ε at hp
  change (κ.T u).Rational (κ.ker u p) at rat

  have sz : (q p).rank = κ.mult * p.mass := hr.rank_residue hpu.le rat
  have qe : q p = rat.quotBundle := KernelSource.residue_eq rat
  have tot := rat.ses.rank
  rw [← qe, sz] at tot
  refine ⟨rat,hpos,by rw [tot]; exact add_sub_cancel_left _ _,?_⟩
  rw [← qe, add_div]
  refine (add_le_add ?_ ?_).trans hp
  · have zero : R.capacity p.moment rat.subbundle.obj = 0 :=
      (rat.capacity_sat _).trans (hs.slope lsc hu.le)
    have est := (le_abs_self _).trans
      (R.abs_capacity_sub_le rat.subbundle.obj p.mass p.moment)
    rw [zero, sub_zero, ← rat.subbundle.rank_eq_rk] at est
    change 0 < p.mass at hpos
    rw [div_le_iff₀ hpos, mul_right_comm _ _ p.mass,
      show ∀ x, |x| * p.mass = |x*p.mass| by intro x; rw [abs_mul, abs_of_pos hpos],
      sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    exact est.trans (mul_le_mul_of_nonneg_left (by
      rw [tot, ← sz]
      exact le_add_of_nonneg_right (R.rank_nonneg _)) (abs_nonneg _))
  · have est : R.capacity (-u) (q p).obj ≤ (q p).dAbs u := by
      have nn := sub_nonneg.mpr (R.chi_le_capacity (-u) (q p).obj)
      rw [Bundle.capacity_sub_chi, neg_neg] at nn
      rw [Bundle.dAbs, Bundle.capacity_eq_dPlus, neg_neg]
      exact le_add_of_nonneg_right nn
    change 0 < p.mass at hpos
    rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne', ← sz]
    have est' := R.capacity_sub_le (q p).obj
      (show -u ≤ p.mass - u by linarith only [hpos])
    rw [← Bundle.rank_eq_rk, sub_neg_eq_add, sub_add_cancel] at est'
    rw [mul_comm]
    exact (sub_le_iff_le_add'.mp est').trans (add_le_add est le_rfl)

end OAI.NumberTheory.Langlands.FundamentalCurve.Focus
