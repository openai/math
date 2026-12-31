module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Arithmetic.RegisterNormAndStableStorage
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Arithmetic.Wake
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Extract
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Real

/-!
# Reduction to smooth execution

Describe the intermediate specification `SmoothProgram` for an
instruction, including a bound uniform through execution. Show how
to pass to the limit (using a single pulse program), then obtain
the full conclusions about arithmetic and stable storage from these
intermediate specs.
-/

open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace VorticityPreparation.LocalizedVorticity.Arithmetic
open scoped FastVector

/-! ## Reading the results of a run

Accuracy invariant measured on edges, including closedness, and the
passage to the calibrated register norm.
-/

section
namespace Op

/-- Add arrivals at each lane. -/
def collect {G : Type*} [AddCommMonoid G] (g : Op) (z : g.Edge → G) (j : g.Output) :=
  ∑ k with g.dst k = j, z k

set_option backward.isDefEq.respectTransparency false in
private theorem collect_sum {G : Type*} [AddCommMonoid G] {n a b}
    (z : Fin (n + 2) → G) (j : Fin (n + 1)) :
    (sum n a b).collect z j = (if 0 = j then z 0 else 0) + z j.succ := by
  change ∑ k : Fin (n + 2) with Matrix.vecCons 0 id k = j, z k = _
  rw [Finset.sum_filter, Fin.sum_univ_succ]; simp

private theorem trivial_sum {G : Type*} [AddCommMonoid G] {n} (z : Fin n → G) (j : Fin n) :
    ∑ k with k = j, z k = z j := by rw [Finset.sum_filter]; simp

theorem collect_sends (g : Op) (x : g.Input → ℂ) (j) :
    g.collect (g.sends x) j = g.eval x j := by
  cases g with
  | sum n a b =>
    change Fin (n + 1) at j
    rw [collect_sum]
    cases j using Fin.cases <;> simp [eval, sends, Ne.symm (Fin.succ_ne_zero _)]
  | _ => exact trivial_sum (eval _ x) j

theorem collect_cap (g : Op) (j) {A : ℝ} (ha : 0 ≤ A) :
    g.collect (fun _ => A) j ≤ 2 * A := by
  have cap : A ≤ 2 * A := by linarith
  cases g with
  | sum _ _ _ => rw [collect_sum]; split <;> linarith
  | _ => exact (trivial_sum (fun _ => A) j).le.trans cap

theorem continuous_sends (g : Op) (k) : Continuous (fun x => g.sends x k) := by
  cases g
  case' copy n => change Fin (n + 2) at k; cases k using Fin.cases
  case' sum n _ _ =>
    change Fin (n + 2) at k
    refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) k
  case' product n => change Fin (n + 1) at k; cases k using Fin.cases
  all_goals
    simp only [sends, eval, Matrix.cons_val_zero, Matrix.cons_val_succ]
    fun_prop

end Op

variable {α : Type}

/-- Edge-wise accuracy and tail estimates; closed under uniform
convergence of the data and trajectories. -/
structure Performance (g : Op) (p : Cell) (r : Register) (W ε : ℝ)
    (d' : α × g.Output → R3) (a b : ℝ)
    (X : α × g.Input → VF) (w : α × g.Input → ℝ → VF) : Prop where
  state (s k) : IsState p (g.edge p d' b w s k)
  arrow (s k) :
    SupLe (g.edge p d' b w s k - write r (g.sends (fun i => r.read (X (s, i))) k)) ε
  tail (s i) : SupLe (g.discard p d' b w s i) (p.expTail 0.008)
  exterior (i) : ∀ t ∈ Icc a b, ∀ x ∈ perBox p.L,
    W / 2 ≤ ‖x‖ → ‖w i t x‖ ≤ p.expTail 0.008

variable {p : Cell} {r : Register} {W ε : ℝ} {g : Op} {a b C : ℝ}
  {d' : α × g.Output → R3} {X : α × g.Input → VF} {w : α × g.Input → ℝ → VF}

private theorem tu_extract (hR : 0 < p.regRad)
    {f : ℕ → VF} {v : VF} (y : R3)
    (h : TendstoUniformly f v atTop) (hc : ∀ n, Continuous (f n)) :
    TendstoUniformly (fun n => (p.port y).extract p.regRad (f n))
      ((p.port y).extract p.regRad v) atTop := by
  have hv := h.continuous (.of_forall hc)
  refine tu_via (4 * Bog.totalCost) (by linarith [Bog.one_le_totalCost]) h
    (fun n _ hb => ?_)
  have est := (p.port y).sup_extract hR ((hc n).sub hv) (fun _ _ => hb _)
  rwa [(p.port y).extract_sub hR (hc n) hv] at est

private theorem tu_read (hr : Calibrated p r C) {f : ℕ → VF} {v : VF}
    (h : TendstoUniformly f v atTop) : Tendsto (fun n => r.read (f n)) atTop (𝓝 (r.read v)) := by
  refine Metric.tendsto_nhds.mpr fun q hq => ?_
  filter_upwards [tu_iff.mp h (q / (|readCost| + 1)) (by positivity)] with n hn
  rw [dist_eq_norm, ← map_sub]
  refine (hr.read_bd hn).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm readCost]
  exact mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt (lt_add_one _)) hq

namespace Performance

theorem closed
    (hr : Calibrated p r C) (hR : 0 < p.regRad) (fit : ∀ j, p.Fits (d' j) p.regRad) (hle : a ≤ b)
    {x : ℕ → α × g.Input → VF} {u : ℕ → α × g.Input → ℝ → VF}
    (h : ∀ n, Performance g p r W ε d' a b (x n) (u n))
    (hx : ∀ i, TendstoUniformly (fun n => x n i) (X i) atTop)
    (hu : ∀ i, ∀ t ∈ Icc a b, TendstoUniformly (fun n => u n i t) (w i t) atTop)
    (hc : ∀ n i, Continuous (u n i b)) :
    Performance g p r W ε d' a b X w := by
  have fin i := hu i b (right_mem_Icc.mpr hle)
  have edge s k : TendstoUniformly (fun n => g.edge p d' b (u n) s k)
      (g.edge p d' b w s k) atTop :=
    tu_extract hR _ (fin _) (fun n => hc n _)
  have state s k : IsState p (g.edge p d' b w s k) :=
    WeakPacket.closed (fun n => (h n).state s k) (edge s k)
  refine ⟨state, fun s k y => ?_, fun s i => ?_, fun i t ht y hy hy' => ?_⟩
  · have read := tendsto_pi_nhds.mpr (fun i => tu_read hr (hx (s, i)))
    have send := ((g.continuous_sends k).tendsto _).comp read
    exact le_of_tendsto' (((edge s k).tendsto_at y).sub
      (send.smul_const (r.profile y))).norm (fun n => (h n).arrow s k y)
  · exact tu_limit ((fin (s, i)).sub (tu_sum _ fun k =>
      tu_pack (edge s k) (fit _) (fun n => ((h n).state s k).supp)
        (state s k).supp)) (fun n => (h n).tail s i)
  · exact le_of_tendsto' ((hu i t ht).tendsto_at y).norm
      (fun n => (h n).exterior i t ht y hy hy')

variable (h : Performance g p r W ε d' a b X w)
include h

theorem output (hε : 0 ≤ ε) (s j) :
    SupLe (g.result p d' b w (s, j) -
      write r (g.eval (fun i => r.read (X (s, i))) j)) (2 * ε) := by
  rw [← written_apply, ← Op.collect_sends, Op.collect, map_sum, Op.result,
    ← Finset.sum_sub_distrib]
  exact (SupLe.sum fun k _ => h.arrow s k).mono (g.collect_cap j hε)

theorem correct [Fintype α]
    [KernelTheory] (hr : Calibrated p r C) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hR : 0 < p.regRad)
    (ha : C * ((1 + p.regRad) ^ 6 * (2 * ε)) ≤ accuracy p)
    {H : Command} {e : Env} {d m M u} (bg : Background p a b H e)
    (hw : Wake p d a b H e m X M u w) :
    g.Correct p r W d d' a b H e m X w := by
  have acc (Y z) (hy : IsState p Y) (hb : SupLe (Y - write r z) (2 * ε)) :
      Accurate p r Y z := by
    have hs := hy.sub (hr.state z)
    have he := (hr.equiv _ hs).1.trans
      ((mul_le_mul_of_nonneg_left (weight_le hs hb) hC).trans ha)
    exact ⟨hy, he, by rw [← hr.read z, ← map_sub]; exact (read_le ..).trans he⟩
  refine ⟨hw.success bg, hw.blank bg, fun s k hx => ?_, fun s j => ?_, fun s k => ?_,
    h.tail, h.exterior, fun he hm hx => ?_⟩
  · rw [Op.edge, hw.blank bg _ hx b (right_mem_Icc.mpr bg.le)]
    have hc : Continuous (0 : VF) := continuous_const
    simpa using (p.port (d' (s, g.dst k))).extract_sub hR hc hc
  · exact acc _ _ (Finset.sum_induction _ _ (fun _ _ => WeakPacket.add) (IsPacket.zero _).weak
      (fun k _ => h.state s k)) (h.output hε s j)
  · exact acc _ _ (h.state s k) ((h.arrow s k).mono (by linarith only [hε]))
  · have real := hw.real bg he hm hx
    have hb := right_mem_Icc.mpr bg.le
    refine ⟨real, fun (s, _) => RealVF.sum (fun k _ => ?_)⟩
    rw [Op.edge]
    exact Port.real_extract_of _ (real _ _ hb)

end Performance

end

/-! ## Reduction to a smooth instruction

Passing to the full space of packets and measurable-in-time disturbances.
Sup estimates (rather than differentiability results) suffice on smooth
runs: we will get holomorphy on the larger space directly, hence contraction
near a stored assignment.
-/

section
/-- Public budgets. `C` for norm equivalence, `ε` for sup error on edges. -/
structure Headroom (p : Cell) (W B C ε : ℝ) : Prop where
  period : 0 < p.L
  space : 8 * W < p.L / 2
  radius : 0 < p.regRad
  v : 0 < p.V
  ample : 2 ≤ B
  price : 0 ≤ C
  sky : calm p B ≤ 1 / 2
  small : accuracy p ∈ Icc 0 (1 / 1000)
  slack : 0 ≤ ε
  error : C * ((1 + p.regRad) ^ 6 * (2 * ε)) ≤ accuracy p

variable {α : Type} [Fintype α]

/-- The program works in smooth conditions, with headroom
(sup rather than register budgets). Bounds
`M` on internal states are allowed to be very large but must be
uniform. Here `d d'` are physical input/output addresses and
`H` the public command. -/
structure SmoothProgram (g : Op) (p : Cell) (r : Register) (W B C ε M : ℝ)
    (d : α × g.Input → R3) (d' : α × g.Output → R3) (a b : ℝ) (H : Command) : Prop where
  le : a ≤ b
  fit (i) : p.Fits (d i) p.regRad
  fit' (j) : p.Fits (d' j) p.regRad
  go {e : Env} {m : α × g.Input → ℂ} {X : α × g.Input → VF} :
    e.Small p.toRoom (calm p B) (Icc a b) →
    (∀ i, ‖m i‖ ≤ B) → (∀ s, g.weights (fun i => m (s, i))) →
    (∀ i, IsPacket p.regRad (X i)) → (∀ i, SupLe (X i) (1 + C * B)) →
    ∃ u w, Wake p d a b H e m X M u w ∧ Performance g p r W ε d' a b X w

/-- For each instruction, choose one command satisfying `allowed`.
The program with this command must work for all admissible smooth inputs. -/
def SmoothBankFor (p : Cell) (r : Register) (R W B floor C ε : ℝ)
    (allowed : ℝ → ℝ → Command → Prop) : Prop :=
  ∀ {α : Type} [Fintype α] (g : Op) (c : α → R3)
    (u : g.Input → R3) (v : g.Output → R3) (a b : ℝ),
    Sites p.N p.h (p.E ^ 24) R c → Lanes p.N u → Lanes p.N v →
    g.fits B floor → b - a ∈ Icc B⁻¹ 1 →
    ∃ H M, allowed a b H ∧
      SmoothProgram g p r W B C ε M (place p.h c u) (place p.h c v) a b H

/-- A smooth program for each instruction, using a train of four-instrument pulses. -/
def SmoothBank (p : Cell) (β : ℝ → ℝ) (r : Register) (R W P B floor C ε : ℝ) : Prop :=
  SmoothBankFor p r R W B floor C ε (Train β W P)

/-- Weaken the specification of the command. The same program works. -/
theorem SmoothBankFor.mono {p : Cell} {r : Register} {R W B floor C ε : ℝ}
    {F G : ℝ → ℝ → Command → Prop} (h : SmoothBankFor p r R W B floor C ε F)
    (ok : ∀ {a b H}, F a b H → G a b H) : SmoothBankFor p r R W B floor C ε G := by
  intro α _ g c u v a b hc hu hv hg ht
  obtain ⟨H, M, field, run⟩ := h g c u v a b hc hu hv hg ht
  exact ⟨H, M, ok field, run⟩

variable {g : Op} {p : Cell} {r : Register} {R W P B C ε cost M a b : ℝ}
  {d : α × g.Input → R3} {d' : α × g.Output → R3}
  {H : Command} {β : ℝ → ℝ} {e : Env}

theorem IsState.approx {f : VF} (hf : IsState p f)
    (hr : 0 < p.regRad) {A : ℝ} (hb : SupLe f A) :
    ∃ v : ℕ → VF, (∀ n, IsPacket p.regRad (v n)) ∧
      (∀ n, SupLe (v n) (1 + A)) ∧ TendstoUniformly v f atTop := by
  obtain ⟨x, pack, lim⟩ := WeakPacket.approx hf hr
  obtain ⟨k, hk⟩ := eventually_atTop.mp (tu_iff.mp lim 1 one_pos)
  exact ⟨fun n => x (n + k), fun _ => pack _, fun n => by
    simpa using (hk (n + k) (Nat.le_add_left ..)).add hb,
    fun _ hs => (tendsto_add_atTop_nat k).eventually (lim _ hs)⟩

variable [KernelTheory]

namespace SmoothProgram
section
variable (h : SmoothProgram g p r W B C ε M d d' a b H)
  (wave : Wave p.L H P cost) (s : Headroom p W B C ε) (hr : Calibrated p r C)
  (he : Weather p B (Icc a b) e) {m : α × g.Input → ℂ}
  (hm : ∀ i, ‖m i‖ ≤ B) (hw : ∀ z, g.weights (fun i => m (z, i)))
include h wave s hr

include he hm hw in
/-- Pass to the limit to obtain rough executions with full correctness. -/
theorem run {X} (hX : X ∈ Arrays p _) (hb : arrayNorm r X ≤ B) :
    Background p a b H e ∧
      Wake p d a b H e m X M (response p d a b H e m X) (components p d a b H e m X) ∧
      g.Correct p r W d d' a b H e m X (components p d a b H e m X) := by
  obtain ⟨E, small, vis, wind⟩ := he.approx h.le s.period
  have bg := wave.bg h.le s.v s.sky he
  choose v pack sup lim using fun i => (hX i).approx s.radius
    ((hr.sup (hX i)).mono (mul_le_mul_of_nonneg_left ((index_le r X i).trans hb) s.price))
  choose U w wake perf using fun n => h.go (small n) hm hw (fun i => pack i n) (fun i => sup i n)
  have lit n := light_of_small s.period (small n)
  obtain ⟨wa, conv⟩ := Wake.closed bg
    (fun n => wave.bg h.le s.v s.sky (lit n)) wake vis
    ⟨_, fun n => wave.bound (lit n)⟩
    (wind.mono fun _ ht => (tu_const _).add ht)
    (fun i => tu_pack (lim i) (h.fit i) (fun n => (pack i n).supp) (hX i).supp)
  have res := Performance.closed hr s.radius h.fit' h.le perf lim conv
    (fun n i => ((wake n).moves i).slice _ (right_mem_Icc.mpr h.le) |>.smooth.continuous)
  exact ⟨bg, wa, res.correct hr s.price s.slack s.radius s.error bg wa⟩

theorem reliable : g.Reliable p r W B d d' a b H :=
  fun _ he _ hm hw _ hX hb => (h.run wave s hr he hm hw hX hb).2.2

include he hm hw in
/-- Also get holomorphy: we now have solutions throughout a disk with
uniform bounds, and extraction preserves holomorphy. -/
theorem hol {U : Set ℂ} (hU : IsOpen U)
    {X : ℂ → α × g.Input → VF}
    (hX : ∀ z ∈ U, X z ∈ Arrays p _)
    (hb : ∀ z ∈ U, arrayNorm r (X z) ≤ B)
    (hd : ∀ i x, DifferentiableOn ℂ (fun z => X z i x) U) (j x) :
    DifferentiableOn ℂ (fun z =>
      g.result p d' b (components p d a b H e m (X z)) j x) U := by
  have run := fun z hz => h.run wave s hr he hm hw (hX z hz) (hb z hz)
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact differentiableOn_empty
  have wake := fun z hz => (run z hz).2.1
  have dg := Wake.hol (run z₀ hz₀).1 hU wake
    (fun i => (h.fit i).hol_pack (fun z hz => (hX z hz i).supp) (hd i))
  have endt := right_mem_Icc.mpr h.le
  simp only [Op.result, Op.edge, Finset.sum_apply]
  exact .fun_sum fun k _ => Port.hol_extract _ s.radius hU
    (fun z hz => (((wake z hz).moves (j.1, g.src k)).slice _ endt).smooth.continuous)
    (fun z hz => (wake z hz).speed _ _ endt) (dg _ _ endt) x

end

theorem stable {n : ℕ} {κ : Fin n → ℝ} {d : α × Fin n → R3}
    (h : SmoothProgram (.restore n κ) p r W B C ε M d d a b H)
    (wave : Wave p.L H P cost) (s : Headroom p W B C ε) (hr : Calibrated p r C)
    (hκ : ∀ i, κ i ∈ Icc 0 1) :
    Stability p r B (Icc a b) (round p κ d a b H) := by
  let m : α × Fin n → ℂ := fun i => κ i.2
  have hm (i) : ‖m i‖ ≤ B := by
    rw [show m i = ↑(κ i.2) from rfl, Complex.norm_of_nonneg (hκ i.2).1]
    exact (hκ i.2).2.trans ((by norm_num : (1 : ℝ) ≤ 2).trans s.ample)
  have hw z : (Op.restore n κ).weights (fun i => m (z, i)) := fun _ => rfl
  refine stability hr s.price s.small s.ample (fun e he => ?_)
  have ok := fun X hX (hb : arrayNorm r X ≤ 2) =>
    h.reliable wave s hr _ he _ hm hw X hX (hb.trans s.ample)
  refine {
    blank := ?_
    point := fun _ hX hb i => (ok _ hX hb).outputs i.1 i.2
    hol := fun hU hX hb hd =>
      h.hol wave s hr he hm hw hU hX (fun z hz => (hb z hz).trans s.ample) hd
  }
  rintro X hX hb ⟨z, i⟩ zero
  let edge := (Op.restore n κ).edge p d b (components p d a b H e m X) z
  exact (Op.trivial_sum edge i).trans ((ok _ hX hb).blank_edge z i zero)

end SmoothProgram

theorem SmoothBank.capabilities {floor} (h : SmoothBank p β r R W P B floor C ε)
    (s : Headroom p W B C ε) (hr : Calibrated p r C) (hf : 0 ≤ floor) :
    Capabilities p β r R W P B floor where
  instructions g _ _ _ _ _ hc hu hv hg ht := by
    obtain ⟨_, _, t, run⟩ := h g _ _ _ _ _ hc hu hv hg ht
    exact ⟨_, t, run.reliable (t.wave s.period s.space) s hr⟩
  storage _ _ κ _ _ hc hu hk ht := by
    obtain ⟨_, _, t, run⟩ := h (.restore _ κ) _ _ _ _ _ hc hu hu hk ht
    have wave := t.wave s.period s.space
    exact ⟨_, t, run.reliable wave s hr, run.stable wave s hr
      (fun i => ⟨hf.trans (hk i).1, (hk i).2⟩)⟩

end

end VorticityPreparation.LocalizedVorticity.Arithmetic

end

end OAI.MathematicalPhysics.NavierStokes
