module

public import OAI.NumberTheory.BSD.C11.B.Starter.Initial
public import OAI.NumberTheory.BSD.C11.B.Moment.Exact
public import OAI.NumberTheory.BSD.C05.Frame.Bench
public import OAI.NumberTheory.BSD.C11.D.Joint.Spec
import OAI.NumberTheory.BSD.C05.Flags.Width
import OAI.NumberTheory.BSD.C05.Initial.Install

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11
open Paints QHerm GFrame D ShaFiniteness HeckeWeil.AR

namespace Initial
variable {C : Stage} [C.Full] [C.Tensor] (k : Initial C)
  (β : Set.Ioc (0:ℝ) 1)

/-! ## Joint degree, probes and prices -/

abbrev palette : Paint := Paint.duo (k.tab.Ax × Fin 4) k.tab.Both β 1

/-- Section matrix degree. -/
def sectM := k.g.matrix k.lines

/-- The joint degree for the frame theorem; both sides now centered. -/
def joint : MatrixDegree (k.palette β) k.X.Cut :=
  ((k.h.real β).duo k.sectM).center

theorem reg_joint (A) :
    (k.joint β).reg A ↔ k.h.reg A ∧ ∀ x, (k.d x).reg A :=
  Iff.rfl

abbrev probeH := k.tab.hprobe k.q
abbrev probeD := k.tab.dprobe k.δ

def Z (b : Bool) : Pair k.tab.P →ₗ[ℝ] ((k.palette β).axis b → ℝ) :=
  Bool.rec (motive := fun b => Pair k.tab.P →ₗ[ℝ] ((k.palette β).axis b → ℝ))
    (QCol.realEquiv.toLinearMap.comp k.probeH) k.probeD b

def test (b : Bool) (z : Pair k.tab.P) := (k.palette β).probe b (k.Z β b z)

theorem test_nonneg (b z) : 0 ≤ k.test β b z := (k.palette β).probe_nonneg _ _

abbrev w := k.tab.sched.wt.weight

lemma sum_w : ∑ s, k.w s = 1 := by
  simpa [StrongArtin.Marked.Law.avg_univ] using k.tab.sched.wt.avg_const (1 : ℝ)

def scores : Bool → Pair k.tab.P → k.tab.Row → ℝ
| false => k.tab.rh k.q
| true => k.tab.cpair

def rateH (s : k.tab.Row) :=
  dye β (k.tab.sched.mu k.q s - k.tab.sched.center k.q)

def rateD (s : k.tab.Row) :=
  k.tab.sched.wt.demean k.lines.rate s

def rates (s : k.tab.Row) : (k.palette β).Swatch :=
  Paint.zip (k.rateH β s) (k.rateD s)

abbrev eH : BSD.Biform k.tab.Ax := k.slate.e (.one ..)

def euler : (k.palette β).Euler :=
  Paint.jointEuler (k.eH.asEuler β) k.w (k.rateH β) k.rateD

/-- Include an arithmetic test. -/
def htest (x : QCol k.tab.Ax) : (k.palette β).Swatch :=
  (k.palette β).probe false (QCol.realEquiv x)

theorem htest_nonneg (x) : 0 ≤ k.htest β x := (k.palette β).probe_nonneg _ _

theorem test_false (z) : k.test β false z = k.htest β (k.probeH z) := rfl

theorem euler_false (z u) :
    k.euler β (k.test β false z) (k.test β false u) =
      k.eH (rankOne (k.probeH z)) (rankOne (k.probeH u)) := by
  simp only [test_false, htest, ← (k.palette β).pour_probe, ← Paint.tapEuler_apply, euler,
    Paint.jointEuler_left, Biform.asEuler_probe]

/-! ## Properties -/

structure ValidBench : Prop where
  closed : (k.joint β).Closed
  ei : (k.joint β).EI (k.euler β)
  block : (k.joint β).BlockRates k.g.blocks (k.rates β)
  eval (b z s) : k.test β b z ⬝ₘ k.rates β s = k.scores b z s
  mass (s) : len (k.g.blocks.block s) = k.w s
  h_part (x) :
    ((k.joint β).view (k.htest β x)).CallPart (k.h.probe x)
  d_part {v x} : k.probeD (v, 0) = rvec x →
    ((k.joint β).view (k.test β true (v, 0))).CallPart (k.d x)
  null {v x} : k.probeD (v, 0) = rvec x → ∀ s, k.lines.q s x = 0


namespace ValidBench
open scoped DuoInstances
variable {k β} (h : k.ValidBench β)

include h

lemma lower (b z v) :
    wdot k.w (k.scores b z) v =
      k.test β b z ⬝ₘ (k.joint β).spread (k.g.blocks.flag v) := by
  rw [(k.joint β).spread_flag _ _ h.block.reg (by simp only [h.block.top, h.block.rate])]
  simp only [wdot, Paint.dot_sum_right, h.block.rate, Paint.dot_smul_right, h.eval, h.mass]
  exact Finset.sum_congr rfl fun _ _ => (mul_comm ..)

lemma quad (b) : Quad (k.scores b) := by
  have ht : Quad (k.test β b) :=
    ((Quad.diag ((k.palette β).mixB b)).congr ((k.palette β).mix_self b)).comp (k.Z β b)
  exact Quad.pi fun s =>
    (ht.map (((k.palette β).dotL.left (k.rates β s)).toLinearMap)).congr (fun z => h.eval b z s)

lemma simple_flag (v) : (k.joint β).Simple (k.g.blocks.flag v) :=
  (k.joint β).simple_flag _ v h.block.reg

lemma size_flag (v) : size (k.g.blocks.flag v) = wnorm k.w v :=
  k.g.blocks.size_flag_eq h.mass v

lemma dist_flag (v u) :
    dist (k.g.blocks.flag v) (k.g.blocks.flag u) = wnorm k.w (v - u) :=
  k.g.blocks.dist_flag_eq h.mass v u

omit h in
lemma flag_smul {a : ℝ} (ha : 0 ≤ a) (v) :
    k.g.blocks.flag (a • v) = dil a (k.g.blocks.flag v) :=
  k.g.blocks.flag_smul v ha

/-- Frame experiment at this stage. -/
abbrev bench : Bench where
  P := k.palette β
  L := k.X.Cut
  d := k.joint β
  e := k.euler β
  closed := h.closed
  ei := h.ei
  ι := k.tab.P
  Lane := k.tab.Row
  w := k.w
  w_nonneg := k.tab.sched.wt.weight_nonneg
  w_sum := k.sum_w
  block := id
  block_injective := Function.injective_id
  true_one := rfl
  p := k.g.blocks.flag
  ok_p v := (h.simple_flag v).regular
  size_p := h.size_flag
  dist_p_le v u := (h.dist_flag v u).le
  p_smul := flag_smul
  Z := k.Z β
  cxy := k.tab.c
  r := k.scores
  quad_r := h.quad
  lower b z v := (h.lower b z v).le

theorem kappa_false : h.bench.κ false = β := rfl

theorem test_eq (b z) : h.bench.test b z = k.test β b z := rfl

theorem h_lift (x) :
    ∃ X, 0 ≤ X ∧ (h.bench.d.view X).CallPart (k.h.probe x) :=
  ⟨_, k.htest_nonneg β x, h.h_part x⟩

theorem h_test (z) :
    (h.bench.d.view (h.bench.test false z)).CallPart (k.h.probe (k.probeH z)) :=
  h.h_part _

theorem h_e (z u) :
    h.bench.e (h.bench.test false z) (h.bench.test false u) =
      k.eH (rankOne (k.probeH z)) (rankOne (k.probeH u)) :=
  k.euler_false β z u

theorem h_lane (z s) :
    (k.h.probe (k.probeH z)).d (k.g.blocks.block s) =
      h.bench.w s * h.bench.r false z s := by
  rw [← (h.h_part _).d (h.block.reg s), h.block.view_rate (k.htest_nonneg _ _),
    h.mass, ← test_false, h.eval]

theorem d_test {v x} (hx : k.probeD (v, 0) = rvec x) :
    (h.bench.d.view (h.bench.test true (v, 0))).CallPart (k.d x) :=
  h.d_part hx

theorem r_true (z) : h.bench.r true z = h.bench.c z := rfl

end ValidBench

end Initial

structure InitialSeries.ValidBench {C : ℕ → Stage}
    [∀ i, (C i).Full] [∀ i, (C i).Tensor]
    (S : InitialSeries C) (β : Set.Ioc (0:ℝ) 1) : Prop where
  stage (i) : (S.stage i).ValidBench β
  inputs : Inputs (fun i => (stage i).bench)

class BuildBench : Prop where
  valid {C : ℕ → Stage} [∀ i, (C i).Full] [∀ i, (C i).Tensor]
    [∀ i, (C i).TensorFlat] [∀ i, (C i).TensorVol]
    {S : InitialSeries C} {σ a β} :
    S.Good σ a β → S.ValidBench β

end OAI.NumberTheory.BSD.C11
