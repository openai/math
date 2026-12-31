module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.SystemDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymAPI
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip.API
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Physical.BuildPatch
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Physical.Restore
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Normalize.SolveNormal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Normalize.SolveScale
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Strip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip.Chart

/-!
# Optical upgrade: obtaining scene hypotheses from the two regimes

Combines the uniform far estimates with the localized envelope estimate.
The main result (`upgrade`) is that, assuming the gate bound, sufficiently
small far output has optical estimates (also comparison).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false
sb_fix_matrix

noncomputable section

open SmoothBranching SmoothBranching.Cone.Extensions SmoothBranching.Extensions
open scoped SmoothBranching.RealArith

namespace Local

/-!
# Localized envelope estimate for the profile system

We have an actual solution (gate smallness relative to a reference); we want
decay into the corner, governed by a slowly varying envelope on the gate.
Apply the uniform strip solver on tails after cutting off very early gate
data outside the domain of dependence.

See `localize` below. We use the solver and local uniqueness. No change of system.
-/

section

open SmoothBranching.Far SmoothBranching.Far.Normalize SmoothBranching.Far.Normalize.Cfg
open _root_.Set SmoothBranching.PDE SmoothBranching.Far.Stable SmoothBranching.Far.Est _root_.Filter Asymptotics
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

attribute [local irreducible] jnorm

variable {ι : Type} [Fintype ι] (P : Cfg ι)

/-! ## Window estimate -/

/-- Modify `W` outside the desired window; quantified pointwise since
we only need gate bounds. -/
lemma cut (k : ℕ) :
    ∃ D > 0, ∀ (l : ℝ) (X W : V 4 → E ι), ∃ Xg, ∀ y : V 4,
      ContDiffAt ℝ k X (fromLog y) → ContDiffAt ℝ k W (fromLog y) →
      ContDiffAt ℝ k Xg (fromLog y) ∧
      (l < y 1 → Xg (fromLog y) = W (fromLog y)) ∧
      ∀ i {E}, 0 ≤ E →
        (l - 1 < y 1 → cnorm k (fun z => W z i - X z i) (fromLog y) ≤ E) →
          cnorm k (fun z => Xg z i - X z i) (fromLog y) ≤ D * E := by
  obtain ⟨c⟩ := Cut.halfspace k (-ContinuousLinearMap.proj 1) zero_lt_one
  refine ⟨max 1 (2 ^ k * c.r), lt_max_of_lt_left one_pos, fun l X W => ?_⟩
  let v : V 4 := fun _ => -l
  let f (y) := c.f (y + v)
  have b : CBall k univ f c.r := c.b.comp_add_right v
  refine ⟨fun z => X z + f (toLog z) • (W z - X z), fun y x w =>
    ⟨x.add (((b.contDiffAt _ trivial).comp _
      (contDiffAt_toLog (fromLog_pos y))).smul (w.sub x)), fun h => ?_, fun i E h e => ?_⟩⟩
  · dsimp only
    rw [toLog_fromLog, show f y = 1 from
      (c.yes (y + v) (show -(y 1 + -l) ≤ 0 by rarith [h])).self_of_nhds,
      one_smul, add_sub_cancel]
  rw [cnorm_fromLog] at e ⊢
  simp only [Function.comp_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, toLog_fromLog, add_sub_cancel_left]
  let g z := W (fromLog z) i - X (fromLog z) i
  change jnorm k (f * g) y ≤ _
  by_cases ht : l - 1 < y 1
  · have cg : ContDiffAt ℝ k g y :=
      contDiffAt_pi.mp ((w.sub x).comp _ contDiff_fromLog.contDiffAt) i
    exact (jnorm_mul (b.contDiffAt _ trivial) cg).trans
      (mul_le_mul ((mul_le_mul_of_nonneg_left (b.bound _ trivial) (by positivity)).trans
        (le_max_right ..)) (e ht) (jnorm_nonneg ..) (zero_le_one.trans (le_max_left ..)))
  · have ez : f * g =ᶠ[𝓝 y] fun _ => 0 := by
      have no := c.no (y + v) (show ¬ -(y 1 + -l) < 1 from
        not_lt_of_ge (by rarith [le_of_not_gt ht]))
      exact ((continuous_id.add continuous_const).continuousAt.eventually no).mono
        fun _ h => mul_eq_zero_of_left h _
    rw [jnorm_congr ez, jnorm_const, norm_zero]
    exact mul_nonneg (zero_le_one.trans (le_max_left ..)) h

structure Window (m : ℕ) (b a C δ : ℝ) (q : V 4) (X W : V 4 → E ι) : Prop where
  ref : ∀ y ∈ domain b (1 + cap q),
    ContDiffAt ℝ (↑(m + 12 : ℕ)) X (fromLog y) ∧ P.At X (fromLog y) ∧
    ∀ i, cnorm (m + 12) (fun z => X z i) (fromLog y) ≤ C * rho y ^ P.r i
  sol : ∀ y ∈ core a (cap q), P.Solution (W ∘ fromLog) y
  gate : ∀ y ∈ domain b (1 + cap q), y 0 = a →
    ContDiffAt ℝ (↑(m + 12 : ℕ)) W (fromLog y) ∧
    ∀ i, foot a q - 1 < y 1 →
      cnorm (m + 12) (fun z => W z i - X z i) (fromLog y) ≤ δ * P.w y

omit [Fintype ι] in
lemma zerol (y) (k : ℕ) (i : ι) :
    cnorm k (fun z => (0 : V 4 → E ι) z i) (fromLog y) = 0 := by
  rw [cnorm_fromLog]
  change jnorm k (fun _ => (0 : ℝ)) y = 0
  rw [jnorm_const, norm_zero]

lemma local_bound [SymAPI] {m : ℕ} (hm : 12 ≤ m) {C Y : ℝ} (hc : 0 ≤ C) (hy : 0 < Y) :
    ∀ᶠ G in 𝓝[>] 0, ∃ J > 0, ∃ B, ∀ q : V 4,
      Y2s G ≤ q 0 → cap q ≤ B → ‖sp (sp q)‖ < 6 →
      ∀ δ > 0, J * δ ≤ 1 → ∀ {X W}, Window P m (Y2s Y) (Y2s G) C δ q X W →
        ContDiffAt ℝ m W (fromLog q) ∧
        ∀ i, cnorm m (fun z => W z i - X z i) (fromLog q) ≤
          J * δ * P.w q * rho q ^ P.tier i := by
  obtain ⟨D, hd, c⟩ := cut (ι := ι) (m + 12)
  obtain ⟨B, t⟩ := P.tail one_pos
  filter_upwards [dependence P (show 0 ≤ C + 2 by positivity),
    gate.eventually_le_const one_pos, Ioo_mem_nhdsGT hy] with G dep g hG
  set a := Y2s G
  have hb := s_anti hG.1 hG.2
  obtain ⟨B', dep⟩ := dep
  obtain ⟨J, hJ, solve⟩ := solve_lip P m hm hb zero_lt_one hc
  refine ⟨J * D, by positivity, min B' (min B 0), ?_⟩
  intro q sq tq aq δ dp d X W w
  obtain ⟨tq', tq⟩ := le_min_iff.mp tq
  obtain ⟨tq, s⟩ := le_min_iff.mp tq
  simp only [mul_assoc J D δ] at d ⊢
  obtain ⟨Xg, c⟩ := c (foot a q) X W
  have solve := @solve (D * δ) (by positivity) d _ le_rfl _ s X 0 Xg
  simp only [zero_add] at solve
  have data : P.Data (m + 11) (Y2s Y) a (1 + cap q) C (D * δ) X 0 Xg := by
    constructor
    · intro y hy
      obtain ⟨x, e, b⟩ := w.ref y hy
      refine ⟨x, contDiffAt_const, e, ?_, fun i => ⟨b i, ?_⟩⟩
      · simp only [Profile.Lin, pd_zero, Pi.zero_apply, smul_zero, add_zero]
        exact hasDerivAt_const _ _
      · rw [zerol]
        have := P.root_pos y
        have := rho_pos y
        positivity
    · intro y hy e
      obtain ⟨cw, b⟩ := w.gate y hy e
      have c := c y (w.ref y hy).1 cw
      simp only [Pi.zero_apply, add_zero, mul_assoc]
      exact ⟨c.1, fun i => c.2.2 i (mul_pos dp (P.w_pos y)).le (b i)⟩
  obtain ⟨u, sol⟩ := solve data
  have eq : u =ᶠ[𝓝 (fromLog q)] W := by
    apply eventual_fromLog
    refine dep q sq tq' aq (u ∘ fromLog) (W ∘ fromLog) (fun y hy => ?_)
    have o := (room hb (lt_add_of_pos_left _ one_pos) hy).self_of_nhds
    obtain ⟨cd, e, ini, b⟩ := sol y hy
    refine ⟨?_, P.solution (cd.of_le (by exact_mod_cast (show 1 ≤ m by omega))) e,
      w.sol y hy, fun l e => ?_⟩
    · refine P.tame hc ((decay_anti hy.1.1).trans g) (t _ (hy.1.2.le.trans tq))
        (fun i => ⟨(w.ref y o).2.2 i, ?_⟩) (fun i => (b i).trans ?_)
      · rw [zerol]
        exact (mul_pos (pow_pos (P.root_pos y) _) (pow_pos (rho_pos y) _)).le
      · rarith [d * P.w_pos y * pow_pos (rho_pos y) (P.tier i)]
    · exact (ini e).trans ((c y (w.ref y o).1 (w.gate y o e).1).2.1 l)
  obtain ⟨cd, -, -, b⟩ := sol q ⟨⟨sq, by unfold cap; rarith⟩, aq.trans (by rarith)⟩
  rw [add_zero] at b
  refine ⟨cd.congr_of_eventuallyEq eq.symm, fun i =>
    (cnorm_congr (fromLog_pos q) ?_).le.trans (b i)⟩
  filter_upwards [eq] with z hz using by rw [hz]

/-! ## Envelope estimate -/

lemma toll (A : Envelope) {q : V 4} {a t : ℝ} (ha : 0 ≤ a) (hs : a ≤ q 0)
    (hl : foot a q - 1 < t) (hr : t < 1 + cap q) :
    A.f t ≤ A.f (Real.log (height (fromLog q))) * Real.exp 1 / rho q := by
  have h : height (fromLog q) = Real.exp (q 1 + -2 * q 0) := by
    rw [Real.exp_add]
    rfl
  unfold foot at hl
  unfold cap at hr
  rw [h, Real.log_exp, mul_div_assoc, rho, decay, ← Real.exp_sub,
    show 1 - -(q 0) / 8 = (512 + 64 * q 0) / 512 by ring]
  exact A.bound (by rarith [ha, hs, hl]) (by rarith [ha, hs, hr])

/-- A priori localized estimate for a profile solution. `X` is the reference
and `W` is the solution; it suffices to impose the higher regularity at
the gate. The gate error over weight `wt` is controlled by the envelope
at `t`; the solution error (in the system weights) is controlled by the
envelope at log-height, paying a small power loss in `Y`. -/
theorem localize [SymAPI] (P₀ : Profile ι) (hp : P₀.Good false)
    {m : ℕ} (hm : 12 ≤ m) {C Y : ℝ} (hc : 0 ≤ C) (hy : 0 < Y) :
    ∀ᶠ G in 𝓝[>] 0, ∀ T L : ℝ, 0 < L → ∃ α > 0, ∃ b D : ℝ,
     ∀ {X W : V 4 → ι → ℝ} {A : Envelope}, (∀ x, A.f x ≤ α) →
      (∀ z : V 4, z 0 ∈ Ioo 0 Y → z 1 < T → ‖sp (sp z)‖ < 8 →
        ContDiffAt ℝ (↑(m + 12 : ℕ)) X z ∧ P₀.At X z ∧
        ∀ i, cnorm (m + 12) (fun x => X x i) z ≤ C * η (z 0) ^ P₀.r i) →
      (∀ z : V 4, z 0 ∈ Ioc 0 G → z 1 < T → ‖sp (sp z)‖ < 8 →
        ContDiffAt ℝ 1 W z ∧ ∀ᶠ x in 𝓝 z, P₀.At W x) →
      (∀ z : V 4, z 0 = G → z 1 < T → ‖sp (sp z)‖ < 8 →
        ContDiffAt ℝ (↑(m + 12 : ℕ)) W z ∧
        ∀ i, cnorm (m + 12) (fun x => W x i - X x i) z ≤ L * A.f (z 1) * wt false (z 1)) →
      ∀ z : V 4, z 0 ∈ Ioc 0 G → z 1 < b → ‖sp (sp z)‖ < 6 →
        ContDiffAt ℝ m W z ∧ ∃ e : ℝ, 0 < e ∧ e ≤ wt false (z 1) ∧ e ≤ D * fee A z ∧
          ∀ i, cnorm m (fun x => W x i - X x i) z ≤ e * η (z 0) ^ P₀.tier i := by
  let P : Cfg ι := ⟨P₀, false, hp⟩
  filter_upwards [local_bound P hm hc hy, Ioo_mem_nhdsGT zero_lt_one] with G bound hG
  obtain ⟨J, hJ, B, bound⟩ := bound
  set a := Y2s G
  have ha : 0 ≤ a := by
    unfold a Y2s
    rarith [Real.log_nonpos hG.1.le hG.2.le]
  intro T L hL
  refine ⟨J⁻¹ / L, by positivity, min B T - 385, J * L * Real.exp 1, ?_⟩
  intro X W A small ref sol g z hz zt zv
  have l t : L * A.f t ≤ J⁻¹ := (le_div_iff₀' hL).mp (small t)
  obtain ⟨q, rfl⟩ : ∃ q, fromLog q = z := ⟨_, fromLog_toLog hz.1⟩
  have sq := (log_gate hG.1).mp hz.2
  have cq : 1 + cap q < min B T := by
    change q 1 < _ at zt
    unfold cap
    rarith [zt]
  obtain ⟨cq, ct⟩ := lt_min_iff.mp cq
  let δ := min J⁻¹ (L * (A.f (Real.log (height (fromLog q))) * Real.exp 1 / rho q))
  have hd : 0 < δ := lt_min (by positivity) (mul_pos hL
    (div_pos (mul_pos (A.pos _) (Real.exp_pos _)) (rho_pos q)))
  have d : J * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_left ..) hJ.le).trans (mul_inv_cancel₀ hJ.ne').le
  have w : Window P m (Y2s Y) a C δ q X W := by
    constructor
    · intro y o
      rw [← decay_eq]
      exact ref _ ⟨fromLog_pos y, Y_small hy o.1⟩ (o.2.1.trans ct)
        (by rw [sp_fromLog]; exact o.2.2)
    · intro y o
      obtain ⟨c, e⟩ := sol _ ⟨fromLog_pos y, (log_gate hG.1).mpr o.1.1⟩
        (o.1.2.trans (by rarith [ct])) (by rw [sp_fromLog]; exact o.2.trans (by rarith))
      exact P.solution c e
    · intro y o e
      obtain ⟨c, h⟩ := g (fromLog y) (by rw [fromLog_zero, e, s2Y_Y2s hG.1])
        (o.2.1.trans ct) (by rw [sp_fromLog]; exact o.2.2)
      exact ⟨c, fun i hl => (h i).trans <| mul_le_mul_of_nonneg_right
        (le_min (l _)
          (mul_le_mul_of_nonneg_left (toll A ha sq hl o.2.1) hL.le)) (P.w_pos y).le⟩
  rw [sp_fromLog] at zv
  obtain ⟨cd, h⟩ := bound q sq (by rarith [cq]) zv δ hd d w
  rw [fee, decay_eq]
  refine ⟨cd, _, mul_pos (mul_pos hJ hd) (P.w_pos q),
    mul_le_of_le_one_left (P.w_pos q).le d, ?_, h⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (min_le_right ..) hJ.le) (P.w_pos q).le).trans ?_
  rw [show wt false (fromLog q 1) = P.w q from rfl]
  exact le_of_eq (by ring)

end

/-!
# Applying the localized solver on an angular patch

Just, packing and unpacking are Lipschitz; hence
we can pass an envelope from a metric at the gate through the profile
system to metric and curvature in the interior. Here we pack the actual
vacuum solution everywhere, using the parallel frame with the same anchor
as for the gate estimates.
-/

open SmoothBranching.Far SmoothBranching.Far.Physical SmoothBranching.Middle _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

section

variable {ι : Type} [Fintype ι] {P : Profile ι} {pack : Packing ι}

lemma segment {G T} {z : V 4} (hz : z ∈ zone G T 8) {y} (hy : y ∈ uIcc G (z 0)) :
    tx y (sp z) ∈ zone G T 8 := by
  rw [uIcc_of_ge hz.1.2] at hy
  exact ⟨⟨hz.1.1.trans_le hy.1, hy.2⟩, hz.2⟩

variable (J : Job 240) {T : ℝ} (ht : T ≤ J.T) {K : Met}
  (vac : ∀ z ∈ zone J.G T 8, LocalVac 400 K z)

include ht in
lemma inside {z} (hz : z ∈ zone J.G T 8) : z ∈ box J.Y J.T :=
  ⟨⟨hz.1.1.le, hz.1.2.trans_lt J.gate⟩, hz.2.1.trans_le ht, hz.2.2⟩

include ht vac in
lemma framed {z} (hz : z ∈ zone J.G T 8) :
    Framed 5 K (J.gateFrame K) z := by
  rcases hz.1.2.eq_or_lt with e | l
  · exact J.gate_framed ⟨K, z, e, inside J ht hz, (vac z hz).of_le (by decide)⟩
  have c {w} (hw : w ∈ zone J.G T 8) : ContDiffAt ℝ 6 (preframe J.K J.E K) w :=
    have b := inside J ht hw
    cd_preframe (J.cd6 b) (J.cdE6 b) ((vac w hw).cd.of_le (by decide))
      (J.sigma_pd b) (vac w hw).shape.self_of_nhds.posDef
  have ho : ∀ᶠ w in 𝓝 z, Ortho (K w) (preframe J.K J.E K w) := by
    have hv := J.framed (inside J ht hz) hz.1.1
    filter_upwards [hv.shape, (vac z hz).shape, hv.ortho] with w h h' ho
    exact ortho_adjust h.posDef h'.posDef ho
  refine ⟨(vac z hz).of_le (by decide), ?_, ho.mono fun _ => ortho_correct _, ?_⟩
  · exact cd_correct (by decide)
      (fun y hy => (vac _ (segment hz hy)).cd.of_le (by decide))
      (fun y hy => c (segment hz hy))
  · have b : z ∈ box J.G T := ⟨⟨hz.1.1.le, l⟩, hz.2⟩
    filter_upwards [box_interior b hz.1.1, ho.eventually_nhds] with w hw ho
    have hw : w ∈ zone J.G T 8 := ⟨⟨hw.1, hw.2.1.2.le⟩, hw.2.2⟩
    exact parallel_correct
      (fun y hy => (vac _ (segment hw hy)).cd.of_le (by decide))
      (fun y hy => (c (segment hw hy)).of_le (by decide)) ho

lemma fades : Tendsto (wt false) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    ((tendsto_id.const_mul_atBot (one_pos.trans_le (rate_ge false))).atBot_div_const (by rarith))

include ht in
lemma packed (hi : P.RegularInput pack) :
    ∃ α > 0, ∃ L > 0, ∀ {K : Met} {A : Envelope},
    (∀ x, A.f x ≤ α) → (∀ z ∈ zone J.G T 8, LocalVac 400 K z) →
    GateBound J.G T J.K K A → ∀ z : V 4, z 0 = J.G → z 1 < T → ‖sp (sp z)‖ < 8 →
      ContDiffAt ℝ 257 (pack K (J.gateFrame K)) z ∧
      ∀ j, cnorm 257 (fun x => pack K (J.gateFrame K) x j - pack J.K J.E x j) z ≤
        L * A.f (z 1) * wt false (z 1) := by
  obtain ⟨M, hM, h⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.mpr (J.gate_i hi))).exists
  obtain ⟨δ, d, h⟩ := eventually_small.mp (eventually_all.mpr h)
  refine ⟨δ / wt false T, div_pos d (wt_pos ..), _, mul_pos (zoomFee_pos 257 J.G) hM, ?_⟩
  intro K A small vac g z e zt za
  have l : A.f (z 1) * wt false (z 1) ≤ δ :=
    (mul_le_mul_of_nonneg_left (wt_mono _ zt.le) (A.pos _).le).trans
      ((le_div_iff₀ (wt_pos ..)).mp (small _))
  have hz : z ∈ zone J.G T 8 := ⟨⟨J.gpos.trans_eq e.symm, e.le⟩, zt, za⟩
  let i : J.GateSample := ⟨K, z, e, inside J ht hz, (vac z hz).of_le (by decide)⟩
  have err : i.error ≤ A.f (z 1) * wt false (z 1) :=
    (jnorm_mono (by decide)).trans (g z e zt za)
  have h := @h i ⟨jnorm_nonneg .., err.trans l⟩
  refine ⟨contDiffAt_pi.mpr (fun j => (h j).cd'), fun j => ?_⟩
  rw [mul_assoc, mul_assoc]
  exact (cnorm_le_jnorm hz.1.1 e.le ((h j).cd'.sub (h j).cd)).trans
    (mul_le_mul_of_nonneg_left ((h j).diff.trans (mul_le_mul_of_nonneg_left err hM.le))
      (zoomFee_pos ..).le)

lemma lower_ref {m n : ℕ} {R : Met} {Y : ℝ} (h : RefPatch n R Y T) (hl : m ≤ n) :
    RefPatch m R Y T := by
  obtain ⟨B, b, hb⟩ := h.bounds
  refine ⟨fun z y t a => (h.cd z y t a).of_le (Nat.cast_le.mpr hl),
    h.shape, h.vacuum, B, b, fun z y t a => ?_⟩
  have hz := hb z y t a
  exact { hz with jet := (jnorm_mono hl).trans hz.jet }

end

/-- Propagation with a lossy cost (`fee`) tracking the gate envelope.
On the sufficiently early region of a patch, assuming physicality on a somewhat
larger region. -/
theorem early [SystemAPI] [PDE.SymAPI]
    {R : Met} {Y T : ℝ} (hy : 0 < Y) (hr : RefPatch 500 R Y T) :
    ∀ᶠ G in 𝓝[>] (0 : ℝ), ∀ T' ≤ T, ∃ α > 0, ∃ b C : ℝ,
      ∀ {A : Envelope}, (∀ t, A.f t ≤ α) →
        ∀ {K}, (∀ z ∈ zone G T' 8, LocalVac 400 K z) →
          GateBound G T' R K A →
          ∀ z ∈ zone G b 2, FarError 240 R K z (C * fee A z) := by
  obtain ⟨ι, inst, P, pack, hp, hs, hi, ho⟩ := SystemAPI.system false
  have hr : RefPatch 340 R Y T := lower_ref hr (by decide)
  obtain ⟨B, hB, b⟩ := hr.bounds
  obtain ⟨g, hg, gy⟩ := exists_between hy
  -- choose the reference constant before the gate (dummy gate g)
  let J₀ : Job 240 := ⟨g, Y, T, B, R, hg, gy, hB, hr, fun z hz => b z hz.1 hz.2.1 hz.2.2⟩
  obtain ⟨C, c⟩ := J₀.start hi
  filter_upwards [Ioo_mem_nhdsGT hy, Ioo_mem_nhdsGT zero_lt_one,
    localize P hp (m := 245) (by decide) (le_max_left 0 C) hy] with G g unit loc
  let J : Job 240 := { J₀ with G := G, gpos := g.1, gate := g.2 }
  intro T' ht
  obtain ⟨α, αp, L, hL, gate⟩ := packed J ht hi
  obtain ⟨β, βp, s, D, d⟩ := loc T' L hL
  obtain ⟨M, hM, m⟩ := ((eventually_gt_atTop 0).and
    (Trial.patch_error (k := 240) (C := C) (B := B) (T := T) hp ho)).exists
  obtain ⟨δ, hδ, m⟩ := eventually_small.mp m
  obtain ⟨r, w⟩ := eventually_atBot.mp (fades.eventually_le_const hδ)
  refine ⟨min α β, lt_min αp βp, min T' (min s r), M * D, ?_⟩
  rintro A small K vac bound z ⟨y, zt, za⟩
  have gate := gate (fun x => (le_min_iff.mp (small x)).1) vac bound
  have d := d (fun x => (le_min_iff.mp (small x)).2) (fun z y zt za =>
    have p := c z ⟨⟨y.1.le, y.2⟩, zt.trans_le ht, za⟩ y.1
    ⟨p.cd, (pack_sol hs y.1 p.vac).2.self_of_nhds, fun j =>
      (p.bound j).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
        (pow_pos (η_pos _) _).le)⟩)
    (fun z y zt za => pack_sol hs y.1 (framed J ht vac ⟨y, zt, za⟩)) gate
  obtain ⟨zt, zsr⟩ := lt_min_iff.mp zt
  obtain ⟨zs, zr⟩ := lt_min_iff.mp zsr
  obtain ⟨cd, e, he, ew, ed, h⟩ := d z y zs (za.trans (by rarith))
  have hz : z ∈ zone G T' 8 := ⟨y, zt, za.trans (by rarith)⟩
  have box := inside J ht hz
  obtain ⟨v, eq⟩ := valid_of_pack hs y.1 (framed J ht vac hz) (EventuallyEq.refl ..)
  let i : Trial 240 P pack C B T :=
    ⟨R, J.E, pack K (J.gateFrame K), z, e, y.1, y.2.trans unit.2.le, box.2.1, he.le,
      (norm_le_jnorm ..).trans (J.bound z box).jet, c z box y.1, cd, h⟩
  have err := @m i ⟨he.le, ew.trans (w _ zr.le)⟩ v
  rw [mul_assoc]
  exact (FarError_mono (Far.Strip.error_congr y.1 err eq.symm)
    (mul_le_mul_of_nonneg_left ed hM.le)).toFarError

end Local

/-!
# Prepare a reference patch
-/

open Critical SmoothBranching.Far SmoothBranching.Far.Sys _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped _root_.Matrix Matrix.Norms.Elementwise

attribute [local irreducible] cnorm jnorm

section

open Metric SmoothBranching.Far.Physical

/-- Uniform kit on a reference gate strip; includes a compact set
with room to perturb (among metrics in the required shape). -/
structure Pack (R : V 4 → Mat 4 4) (G T : ℝ) where
  safe : Set (Mat 4 4)
  compact : IsCompact safe
  robust : ∀ m ∈ safe, Robust m
  room : ℝ
  size : room ∈ Ioc 0 (1 / 256)
  buffer : ∀ z ∈ zone G T 2, ∀ m, Shape m (z 0) → ‖m - R z‖ ≤ room → m ∈ safe
  gate : G ∈ Ioc 0 1
  vac : ∀ z ∈ zone G T 2, LocalVac 400 R z
  metric : SingleJet (zone G T 2) 240 R 1
  normal : SingleJet (zone G T 2) 240 (pd 0 R) 1
  twist : SingleJet (zone G T 2) 240 (pd 0 (bsh ∘ R)) 1
  curvature : SingleJet (zone G T 2) 240 (Coord.schouten R) 1
  trace : SingleJet (zone G T 2) 240 (pd 0 (trS R)) 1
  slow : ∀ z ∈ zone G T 2, cnorm 240 (bsh ∘ R) z ≤ η (z 0) / 256

lemma buffer {t : Set (Mat 4 4)} {c} (hc : 0 < c)
    (k : IsCompact t) (h : t ⊆ safe c) :
    ∃ s, IsCompact s ∧ (∀ m ∈ s, Robust m) ∧ ∃ r ∈ Ioc 0 (1 / 256 : ℝ),
      ∀ m₀ ∈ t, ∀ Y m, Shape m Y → ‖m - m₀‖ ≤ r → m ∈ s := by
  have o : IsOpen ({m | c / 2 < f m} ∩ {m | c / 2 < (σ m).det}) :=
    (isOpen_lt continuous_const (entryL 0 1).continuous).inter
      (isOpen_lt continuous_const (cd_sigma (k := 0)).continuous.matrix_det)
  obtain ⟨r, pos, g⟩ := k.exists_cthickening_subset_open o
    (fun _ hm => ⟨(half_lt_self hc).trans_le (h hm).1, (half_lt_self hc).trans_le (h hm).2.1⟩)
  have thick : IsCompact (cthickening r t) := k.cthickening
  refine ⟨_, thick.inter_right (isClosed_safe (c / 2)), fun _ hm =>
    ⟨safe_pos (half_pos hc) hm.2, safe_pd (half_pos hc) hm.2, safe_det (half_pos hc) hm.2⟩,
    min r (1 / 256), ⟨lt_min pos (by positivity), min_le_right ..⟩, fun m₀ hm Y m b d => ?_⟩
  have x := mem_cthickening_of_dist_le m m₀ r t hm ((dist_eq_norm ..).trans_le
    (d.trans (min_le_left ..)))
  exact ⟨x, (g x).1.le, (g x).2.le, shape_det b, b.posDef.isSymm, b.posDef.bil_nonneg⟩

variable {R : V 4 → Mat 4 4} {Y T G : ℝ}

lemma boxJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : V 4 → E} {n} {t}
    (g : zone G t 2 ⊆ box Y T) (h : BoundedOnBox n Y T a) :
    SingleJet (zone G t 2) n a 1 := by
  obtain ⟨C, d⟩ := (unweighted h).exists
  exact ⟨fun hz => hz.1.1, fun _ _ hz => (d _ (g hz) hz.1.1).1, Bound.of_const (fun _ hz =>
    (Real.norm_of_nonneg (cnorm_nonneg ..)).trans_le (d _ (g hz) hz.1.1).2)⟩

lemma local_ref (h : RefPatch 500 R Y T) {z} (hz : z ∈ box Y T) (p : 0 < z 0) :
    LocalVac 400 R z := by
  refine ⟨(h.cd _ hz.1 hz.2.1 hz.2.2).of_le (by decide), ?_, ?_⟩
  · exact (box_interior hz p).mono fun _ hx => h.shape _ hx.2.1 hx.2.2.1 hx.2.2.2
  · exact (box_interior hz p).mono fun _ hx =>
      h.vacuum _ ⟨hx.1, hx.2.1.2⟩ hx.2.2.1 hx.2.2.2

lemma cheap (C : ℝ) (p : 0 < C) :
    ∀ᶠ G in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioc 0 G, C * x ≤ η x / 256 := by
  have t : Tendsto (fun G => C * √G) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi 0) (((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).sqrt).const_mul C))
  filter_upwards [t.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 256 by positivity)),
    Ioc_mem_nhdsGT one_pos] with G g h x hx
  have a := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.2) p.le).trans g
  have b : √x ≤ η x := by
    rw [← η_pow_eight hx.1]
    simpa using pow_le_pow_of_le_one (η_pos _).le
      (eta_small ⟨hx.1, hx.2.trans h.2⟩) (by decide : 1 ≤ 8)
  rarith [mul_le_mul a b (Real.sqrt_nonneg _) (by positivity),
    congrArg (C * ·) (Real.mul_self_sqrt hx.1.le)]

lemma prepare (hm : 0 < Y) (h : RefPatch 500 R Y T) :
    ∀ᶠ G in 𝓝[>] (0 : ℝ), ∀ t ≤ T, Nonempty (Pack R G t) := by
  obtain ⟨B, p, hb⟩ := h.bounds
  have hb := fun z (hz : z ∈ box Y T) => hb z hz.1 hz.2.1 hz.2.2
  have raw : BoundedOnBox 500 Y T R := ref_twins h hb _ fun i => i.prop
  have pos := inv_pos.mpr p
  have hs := fun i : box Y T => ref_safe h hb i.prop
  have shift : BoundedOnBox 241 Y T (bsh ∘ R) := by
    refine (raw.of_le (by decide : 241 ≤ 500)).post_on (isClosed_safe B⁻¹)
      (g := bsh) (fun m hm => ?_) (.of_forall hs)
    exact ((cd_sigma.contDiffAt.matrix_inv (safe_pd pos hm).det_ne).matrix_mulVec
      (contDiffAt_pi.mpr (fun i => (entryL 1 i.succ.succ).contDiff.contDiffAt))).neg
  have curv : BoundedOnBox 241 Y T (Coord.schouten R) :=
    ((raw.of_le (by decide)).curvature pos (.of_forall hs)).2.2
  have trace : BoundedOnBox 241 Y T (trS R) := by
    refine ((raw.of_le (by decide)).pair curv).post_on
      ((isClosed_safe B⁻¹).preimage continuous_fst)
      (g := fun x => ((σ x.1)⁻¹ * σ x.2).trace) (fun _ hx => ?_) (.of_forall hs)
    exact ContDiffAt.sum (fun i _ =>
      (((cd_σ contDiffAt_fst).matrix_inv (safe_pd pos hx).det_ne).matrix_mul
        (cd_σ contDiffAt_snd)).matrix_elem i i)
  obtain ⟨s, k, r, d, size, f⟩ := buffer pos
    ((isCompact_closedBall 0 B).inter_right (isClosed_safe B⁻¹)) inter_subset_right
  obtain ⟨C, c, small⟩ := ref_shift (k := 495) h
  filter_upwards [cheap C c, Ioo_mem_nhdsGT hm, Ioc_mem_nhdsGT one_pos] with G low gap gate t ht
  have sub : zone G t 2 ⊆ box Y T :=
    fun _ hz => ⟨⟨hz.1.1.le, hz.1.2.trans_lt gap.2⟩, hz.2.1.trans_le ht, hz.2.2.trans (by rarith)⟩
  exact ⟨{
    safe := s
    compact := k
    robust := r
    room := d
    size := size
    buffer := fun z hz => f (R z)
      ⟨mem_closedBall_zero_iff.mpr ((norm_le_jnorm ..).trans (hb _ (sub hz)).jet),
        ref_safe h hb (sub hz)⟩ (z 0)
    gate := gate
    vac := fun _ hz => local_ref h (sub hz) hz.1.1
    metric := boxJet sub (raw.of_le (by decide))
    normal := boxJet sub ((raw.of_le (by decide)).partial_deriv 0)
    twist := boxJet sub (shift.partial_deriv 0)
    curvature := boxJet sub (curv.of_le (by decide))
    trace := boxJet sub (trace.partial_deriv 0)
    slow := fun z hz => (cnorm_mono (by decide)).trans
      ((small z ⟨hz.1.1, (sub hz).1.2⟩ (sub hz).2.1 (sub hz).2.2).1.trans (low _ hz.1))
  }⟩

end

/-!
# Apply to a patch
-/

section

/-- Patchwise input to the optical upgrade. -/
structure Ready (R K : V 4 → M) (G T : ℝ) (A : Envelope) : Prop where
  vacuum : ∀ z ∈ zone G T 8, LocalVac 400 K z
  gate : GateBound G T R K A
  uniform : ∀ z ∈ zone G T 2, FarError 400 R K z (A.f 0 * wt false (z 1))
  closed : ∀ l r, r < T →
    ContinuousOn K (window G l r) ∧ ∀ z ∈ window G l r, Shape (K z) (z 0)

variable {I : Type}

structure Run (I : Type) where
  R : V 4 → M
  G : ℝ
  T : ℝ
  P : Pack R G T
  K : I → V 4 → M
  A : I → Envelope
  small (i) : (A i).f 0 * wt false T ≤ P.room
  ready (i) : Ready R (K i) G T (A i)
  early : ∃ b C : ℝ, ∀ i, ∀ z ∈ zone G b 2, FarError 240 R (K i) z (C * fee (A i) z)

namespace Run
variable (r : Run I) (i : I) {z : V 4}

abbrev W := zone r.G r.T 2

lemma vac (hz : z ∈ r.W) : LocalVac 400 (r.K i) z :=
  (r.ready i).vacuum z ⟨hz.1, hz.2.1, hz.2.2.trans (by rarith)⟩

lemma ref (hz : z ∈ r.W) : LocalVac 400 r.R z := r.P.vac z hz

lemma unit (hz : z ∈ r.W) : z 0 ∈ Ioc 0 1 :=
  ⟨hz.1.1, hz.1.2.trans r.P.gate.2⟩

lemma epsilon (t) :
    (r.A i).f 0 * wt false t ≤ r.P.room * wt false (t - r.T) := by
  calc
    _ = (r.A i).f 0 * wt false r.T * wt false (t - r.T) := by
      rw [mul_assoc, wt_eq, wt_eq, wt_eq, ← Real.exp_add]
      congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (r.small i) (wt_pos ..).le

lemma small_error (hz : z ∈ r.W) : (r.A i).f 0 * wt false (z 1) ≤ r.P.room :=
  (r.epsilon i _).trans (mul_le_of_le_one_right r.P.size.1.le
    (by rw [wt_eq, Real.exp_le_one_iff]; rarith [hz.2.1]))

lemma one (hz : z ∈ r.W) : (r.A i).f 0 * wt false (z 1) ≤ 1 :=
  ((r.small_error i hz).trans r.P.size.2).trans (by rarith)

lemma safeK (z) (hz : z ∈ r.W) : (r.K i) z ∈ r.P.safe :=
  r.P.buffer _ hz _ (r.vac i hz).shape.self_of_nhds
    ((norm_le_cnorm _ _ hz.1.1).trans (((r.ready i).uniform z hz).jet.trans (r.small_error i hz)))

lemma safeR (z) (hz : z ∈ r.W) : r.R z ∈ r.P.safe :=
  r.P.buffer _ hz _ (r.ref hz).shape.self_of_nhds (by simpa using r.P.size.1.le)

lemma shift_cd {K} (h : LocalVac 400 K z) : ContDiffAt ℝ 400 (bsh ∘ K) z :=
  cd_b h.cd h.shape.self_of_nhds.posDef.det_ne

lemma slow (z) (hz : z ∈ r.W) :
    cnorm 240 (bsh ∘ (r.K i)) z ≤ pace r.T z / 256 := by
  have a := (shift_cd (r.vac i hz)).of_le (by decide : (240 : ℕ∞ω) ≤ 400)
  have b := (shift_cd (r.ref hz)).of_le (by decide : (240 : ℕ∞ω) ≤ 400)
  rw [← sub_add_cancel (bsh ∘ (r.K i)) (bsh ∘ r.R)]
  refine (cnorm_add hz.1.1 (a.sub b) b).trans ((add_le_add
    ((cnorm_mono (by decide)).trans (((r.ready i).uniform z hz).shift.trans (r.epsilon i _)))
    (r.P.slow _ hz)).trans ?_)
  unfold pace
  rarith [mul_le_mul_of_nonneg_right r.P.size.2 (wt_pos false (z 1 - r.T)).le]

def stage : Stage I :=
  ⟨r.R, r.K, r.G, r.T, r.A, r.P.gate, fun i _ => r.vac i, r.P.vac⟩

lemma gain {a : I → V 4 → ℝ} (g : ∀ i, ∀ z ∈ r.W, ∀ k e, 240 ≤ k →
    FarError k r.R (r.K i) z e → ‖a i z‖ ≤ e) :
    Bound (cylinder r.W) (Function.uncurry a)
      (Function.uncurry (r.stage.cost .regular)) := by
  obtain ⟨b, C, h⟩ := r.early
  let L := Real.exp (|0 - b| / 512) * wt false r.T / wt false b
  let M := max 1 (max C L)
  have p : 1 ≤ M := le_max_left ..
  have pm := one_pos.trans_le p
  refine ⟨M, pm, ?_⟩
  rintro ⟨i, z⟩ hz
  change ‖a i z‖ ≤ M * min 1 (fee (r.A i) z)
  have u := g i z hz _ _ (by decide) ((r.ready i).uniform z hz)
  rw [mul_min_of_nonneg _ _ pm.le, mul_one]
  refine le_min ((u.trans (r.one i hz)).trans p) ?_
  rcases lt_or_ge (z 1) b with t | t
  · exact (g i z hz _ _ le_rfl (h i z ⟨hz.1, t, hz.2.2⟩)).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left ..)) (fee_pos ..).le)
  calc
    _ ≤ (r.A i).f 0 * wt false r.T := u.trans
      (mul_le_mul_of_nonneg_left (wt_mono _ hz.2.1.le) ((r.A i).pos _).le)
    _ ≤ ((r.A i).f b * Real.exp (|0 - b| / 512)) * wt false r.T :=
      mul_le_mul_of_nonneg_right ((r.A i).slow 0 b) (wt_pos ..).le
    _ = L * ((r.A i).f b * wt false b) := by
      dsimp only [L]; field_simp [(wt_pos false b).ne']
    _ ≤ _ := mul_le_mul (le_max_of_le_right (le_max_right ..))
      (fee_floor _ _ (r.unit hz) t) (mul_pos ((r.A i).pos _) (wt_pos ..)).le pm.le

lemma pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : (V 4 → M) → V 4 → E)
    (ref : SingleJet r.W 240 (u r.R) 1)
    (d : ∀ i, ∀ z ∈ r.W, ContDiffAt ℝ 240 (u (r.K i)) z)
    (g : ∀ i z k e, FarError k r.R (r.K i) z e → cnorm k (u (r.K i) - u r.R) z ≤ e) :
    r.stage.Raw 240 u :=
  ⟨ref.reindex fun _ => (), ref.pos, fun i _ hz => (d i _ hz).sub (ref.cd () hz),
    r.gain (a := fun i => cnorm 240 (u (r.K i) - u r.R)) fun i z _ _ _ k h => by
      rw [Real.norm_of_nonneg (cnorm_nonneg ..)]
      exact (cnorm_mono k).trans (g i z _ _ h)⟩

lemma curv (hz : z ∈ r.W) : ContDiffAt ℝ 240 (Coord.schouten (r.K i)) z := by
  have h := r.vac i hz
  have m : Coord.IsMetricAt 400 (r.K i) z :=
    ⟨h.cd, h.shape.mono (fun _ g => g.isSymm), h.shape.self_of_nhds.lorentz.det_ne⟩
  exact m.schouten_contDiffAt (by decide)

lemma cross : r.stage.Raw 240 mixed := by
  let cost := r.stage.cost .regular
  let Y (z : V 4) := z 0
  let u i := Sya (r.K i) - Sya r.R
  have ref : Jet r.W 240 (fun _ : I => Sya r.R) 1 :=
    Jet.pi fun i => (r.P.curvature.entry 0 (ang i)).reindex fun _ => ()
  have y : Jet r.W 240 (fun _ : I => Y) (fun _ => Y) := yJet ref.pos
  have h : Jet r.W 240 u (fun i z => cost i z / Y z) := by
    refine ⟨ref.pos, fun i _ hz =>
      (contDiffAt_pi.mpr fun a => (r.curv i hz).matrix_elem 0 (ang a)).sub (ref.cd i hz), ?_⟩
    obtain ⟨C, p, g⟩ := r.gain (a := fun i z => Y z * cnorm 240 (u i) z)
      (fun i z hz k _ l err => by
        have m : Y z ≤ η (z 0) ^ 9 :=
          (η_pow hz.1.1).symm.trans_le
            (pow_le_pow_of_le_one (η_pos _).le (eta_small (r.unit hz)) (by decide))
        rw [Real.norm_of_nonneg (mul_nonneg hz.1.1.le (cnorm_nonneg ..))]
        exact (mul_le_mul m (cnorm_mono l) (cnorm_nonneg ..) (pow_pos (η_pos _) _).le).trans err.ya)
    refine ⟨C, p, ?_⟩
    rintro ⟨i, z⟩ hz
    change ‖cnorm 240 (u i) z‖ ≤ C * (cost i z / Y z)
    rw [Real.norm_of_nonneg (cnorm_nonneg ..), ← mul_div_assoc]
    exact (le_div_iff₀' hz.1.1).mpr ((le_abs_self _).trans (g (i, z) hz))
  refine ⟨(y.smul ref).mono (fun _ _ hz => by simpa using (r.unit hz).2),
    ((y.smul h).mono ?_).congr fun _ _ _ => .of_forall fun _ => (smul_sub ..).symm⟩
  intro i z hz
  exact (mul_div_cancel₀ (cost i z) hz.1.1.ne').le

def scene : Scene I where
  toStage := r.stage
  safe := r.P.safe
  compact := r.P.compact
  robust := r.P.robust
  safeK := r.safeK
  safeR := r.safeR
  slow := r.slow
  normalR := r.P.normal.reindex (fun _ => ())
  schoutenR := r.P.curvature.reindex (fun _ => ())
  traceR := r.P.trace.reindex (fun _ => ())
  base := r.pair _ r.P.metric (fun i _ hz => (r.vac i hz).cd.of_le (by decide))
    (fun _ _ _ _ => FarError.jet)
  twist := r.pair _ r.P.twist (fun i _ hz => (shift_cd (r.vac i hz)).pd _ (by decide))
    (fun _ _ _ _ => FarError.normal_shift)
  screen := r.pair Saa (Jet.pi fun a => Jet.pi fun b => r.P.curvature.entry (ang a) (ang b))
    (fun i _ hz => cd_σ (r.curv i hz)) (fun _ _ _ _ => FarError.aa)
  cross := r.cross

end Run

lemma patch_estimates [CurvatureAPI] [BianchiAPI] [SystemAPI] [PDE.SymAPI]
    {R : V 4 → M} {Y T : ℝ} (hm : 0 < Y) (hr : RefPatch 500 R Y T) :
    ∀ᶠ G in 𝓝[>] (0 : ℝ), ∀ t ≤ T, ∃ α > 0, ∀ᶠ C in atTop,
      ∀ {A : Envelope} {K}, (∀ x, A.f x ≤ α) → Ready R K G t A →
        (∀ l r, r < t → ∃ B, ChartEst K (window G l r) B) ∧
        ∀ D : Envelope, (∀ x, C * A.f x ≤ D.f x) → Comparison G t R K D := by
  filter_upwards [prepare hm hr, Local.early hm hr] with G pack early t lt
  obtain ⟨P⟩ := pack t lt
  obtain ⟨β, p, b, C, h⟩ := early t lt
  let α := min β (P.room / wt false t)
  let J := {v : (V 4 → M) × Envelope // (∀ x, v.2.f x ≤ α) ∧ Ready R v.1 G t v.2}
  let r : Run J :=
    ⟨R, G, t, P, fun i => i.val.1, fun i => i.val.2,
      fun i => (le_div_iff₀ (wt_pos ..)).mp ((i.prop.1 0).trans (min_le_right ..)),
      fun i => i.prop.2,
      b, C, fun i => h (fun x => (i.prop.1 x).trans (min_le_left ..)) i.prop.2.vacuum i.prop.2.gate⟩
  refine ⟨α, lt_min p (div_pos P.size.1 (wt_pos ..)), ?_⟩
  filter_upwards [r.scene.comparison] with C cmp A K small ready
  let i : J := ⟨(K, A), small, ready⟩
  exact ⟨fun l u v => r.scene.chart i l u v (ready.closed l u v).1 (ready.closed l u v).2,
    fun D h => cmp i D h ready.vacuum ready.gate⟩

end

/-!
# Optical upgrade for far output
-/

open SmoothBranching.Middle

variable {h R : Met} {z : V 4} {b : Bool}

lemma ext_germ (hz : 0 < z 0) :
    localMetric b (hExt h) =ᶠ[𝓝 z] localMetric b h := by
  filter_upwards [(continuous_apply _).continuousAt.eventually (lt_mem_nhds hz)] with w hw
  rw [localMetric, Coord.pullback, hExt_pos (x := stereo b w) hw]
  rfl

variable [CurvatureAPI] [FrameAPI]

lemma ready {G T ε C} {A : Envelope} (le : ε ≤ A.f 0)
    (u : FarOutput 400 false R h h G T ε C)
    (g : GateBound G T (localMetric b R) (localMetric b h) A) :
    Ready (localMetric b R) (localMetric b (hExt h)) G T A where
  vacuum z hz := by
    have p : 0 < stereo b z 0 := hz.1.1
    have v := u.vac _ (sp_stereo_ne_zero b z) hz.1 ((t_stereo ..).trans_lt hz.2.1)
    exact (Vac.vac_iff (by decide) hz.1.1).mp (Vac.vac_congr (Vac.vac_mono v (by decide))
      (((continuous_apply _).continuousAt.eventually (lt_mem_nhds p)).mono fun _ => hExt_pos))
  gate z y t o := (jnorm_congr ((ext_germ (y.symm ▸ u.sky.G_pos)).sub
      (.refl ..))).trans_le (g z y t o)
  uniform z hz :=
    (Physical.FarError_mono (Far.Strip.error_congr (d := false) hz.1.1
      ⟨u.error b z hz.1 hz.2.1 hz.2.2, by simp⟩ (ext_germ hz.1.1))
      (mul_le_mul_of_nonneg_right le (wt_pos ..).le)).toFarError
  closed l r t := by
    have s := u.sky.mono (by decide : 3 ≤ 400) u.sky.G_pos le_rfl le_rfl le_rfl
    have c : ContDiffOn ℝ 0 (hExt h) (through G T) :=
      contDiffOn_zero.mpr (Lor.goodOn_flat.mp s.good).2.cone_g
    have sub z (hz : z ∈ window G l r) : stereo b z ∈ through G T :=
      ⟨sp_stereo_ne_zero b z, hz.1.2, (t_stereo ..).trans_lt (hz.2.1.2.trans_lt t)⟩
    exact ⟨fun _ hz => (cd_localMetric (c.contDiffAt
      ((isOpen_through ..).mem_nhds (sub _ hz)))).continuousAt.continuousWithinAt,
      fun _ hz => dn_iff_shape.mp (s.dn_ext _ (sub _ hz))⟩

/-- Cost transfer from gate to whole strip, using localized estimates on the
early region and also the ordinary far estimates (assumed).
The final envelope can be the gate envelope enlarged by a constant. -/
public theorem upgrade [BianchiAPI] [SystemAPI] [PDE.SymAPI]
    {href : Met} {Ymax T : ℝ} (hm : 0 < Ymax) (hr : Ref 500 href Ymax T) :
    ∀ᶠ G in 𝓝[>] (0 : ℝ), ∀ t ≤ T, ∃ α > 0, ∃ C > 0,
      ∀ {A : Envelope}, (∀ t, A.f t ≤ α) →
        ∀ {ε L h}, ε ≤ A.f 0 → FarOutput 400 false href h h G t ε L →
          (∀ b, GateBound G t (localMetric b href) (localMetric b h) A) →
          Optical G t h ∧
            ∀ D : Envelope, (∀ x, C * A.f x ≤ D.f x) →
              ∀ b, Comparison G t (localMetric b href) (localMetric b (hExt h)) D := by
  have e b := patch_estimates hm (Far.Strip.ref_patch hr (by decide) le_rfl b)
  filter_upwards [e false, e true] with G f t T' lt
  obtain ⟨α, p, f⟩ := f T' lt
  obtain ⟨β, q, t⟩ := t T' lt
  obtain ⟨C, c, f, t⟩ := ((eventually_gt_atTop 0).and (f.and t)).exists
  refine ⟨min α β, lt_min p q, C, c, ?_⟩
  intro A small ε L h le out gate
  have f := f (fun x => (le_min_iff.mp (small x)).1) (ready le out (gate false))
  have t := t (fun x => (le_min_iff.mp (small x)).2) (ready le out (gate true))
  constructor
  · rintro (_ | _) <;> [exact f.1; exact t.1]
  · rintro D g (_ | _) <;> [exact f.2 D g; exact t.2 D g]

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip
