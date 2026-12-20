module

public import OAI.NumberTheory.BSD.C08.Core.GermAPI
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
public import OAI.NumberTheory.BSD.C08.Cross
public import OAI.NumberTheory.BSD.C08.Core.Low
import OAI.NumberTheory.BSD.C08.Core.GermTensor
import OAI.NumberTheory.BSD.C03.Trim.Visible
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false
public section
noncomputable section
namespace OAI.NumberTheory.BSD.Rot.Germ

open Filter Topology ShaFiniteness Stage Obj HeckeWeil.AR AC

variable [_root_.OAI.NumberTheory.BSD.GermAPI] [_root_.OAI.NumberTheory.BSD.AC.BarePlace.EvalGap]
variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
variable {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G}
variable (g : R.Germ) {B C : A.Bundle}

theorem bound_gap_cross
    {U : B.Cut} {W : C.Cut}
    {U' : B.UP} {W' : C.UP} {X : (B ⊗ᵦ C).Cut}
    (hX : (B ⊗ᵦ C).Visible X) (hU : B.Visible U) (hW : C.Visible W)
    (l : Tendsto (fun b => gap (g.red b U') (g.red b (B.fix U)) / b) (𝓝[>] 0) (𝓝 0))
    (r : Tendsto (fun b => gap (g.red b W') (g.red b (C.fix W)) / b) (𝓝[>] 0) (𝓝 0)) :
    gap X (U.cross W) ≤ gap ((B ⊗ᵦ C).fix X) ((B.upRect C).cross U' W') := by
  let D := B ⊗ᵦ C
  let Z := (B.upRect C).cross U' W'
  have t := ((l.const_mul C.rank).add (r.const_mul B.rank)).const_add (gap (D.fix X) Z)
  rw [mul_zero,mul_zero,add_zero,add_zero] at t
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
  have e := gap_triangle (g.red b (D.fix X)) (g.red b Z) (g.red b (D.fix (U.cross W)))
  have v : D.Visible (U.cross W) :=
    (hU.tens C.visible_top).sup (B.visible_top.tens hW)
  rw [(g.exact_visible b hX v).gap_red, Bundle.gap_fix, Bundle.fix_cross] at e
  have f := g.gap_red_le b (D.fix X) Z
  rw [max_eq_left hb.le] at e f
  unfold Z at *
  cash only [e,hb,f, g.gap_red_cross_le B C b U' (B.fix U) W' (C.fix W)]

end OAI.NumberTheory.BSD.Rot.Germ

namespace OAI.NumberTheory.BSD.Kernel.Good

open Filter Topology ShaFiniteness Stage Obj HeckeWeil.AR AC

variable [_root_.OAI.NumberTheory.BSD.KernelCrossAPI]
variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
variable {G : PhaseGroup} {T : Kernel A G} {R : Rot V G}

theorem low_K (h : T.Good R) (w) (P) :
    R.low (T.tape w) (T.K w P) = T.low w P := by
  simp only [Rot.low, h.tr_K, low]

theorem red_gap_tendsto (h : T.Good R)
    (g : R.Germ) (hg : g.θ = 1) (w) (P Q) :
    Tendsto (fun b => gap (g.red b (T.high w P ⊓ T.low w Q))
                           (g.red b (T.high w (P+Q))) / b)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ ha => ?_,fun ε hε => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    exact ha.trans_le (div_nonneg (gap_nonneg ..) hb.le)
  · filter_upwards [self_mem_nhdsWithin, h.red_gap_small g hg w P Q (half_pos hε)]
      with b (hb : 0 < b) h
    exact ((div_le_iff₀' hb).mpr h).trans_lt (half_lt_self hε)

end OAI.NumberTheory.BSD.Kernel.Good
