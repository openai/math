module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Construction
public import OAI.MathematicalPhysics.NavierStokes.Periodization.SeparatedData
import OAI.Analysis.VectorCalculus.DifferentialOperators
import OAI.Analysis.Calculus.JetBounds.Basic

/-!
# Running the cascade from a periodized launch

We run the original controller on the periodic velocity itself. Its
measurements can vary with the periods. At launch we transfer its vorticity
test on the observation ball. At later times we transfer the test between
successive frames using the local invariant. The physical clock stays below
three, while the speed lower bound diverges.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Periodization

open Set
open scoped FastVector

open StableCascade PhysicalRecovery Board
open scoped Topology

variable {C : Type} {p : GeoBudget} {f : Forecast C} (wins : Wins p f)
include wins

theorem launch_of_germs (cs : Controls C) {u v : ℝ → R3 → R3}
    (aim : Aims p (f cs 0) u .initial 0)
    (eq : ∀ x, d x ≤ p.R → v 0 =ᶠ[𝓝 x] u 0) :
    Aims p (f cs 0) v .initial 0 := by
  unfold Aims at *
  simp only [SlotFrame.time_zero, Epoch.rescale, Epoch.timeLab_zero, Epoch.initial,
    Frame.pull_refl] at aim ⊢
  intro a ha x
  by_cases hx : x ∈ (f cs 0 0 a).zone
  · let F := (rig (f cs 0)).place p.W 0 a
    have h := eq (F.space x) (((wins.block cs 0).panel p.K.zero_le).zone ha hx).2.2
    have cont : Continuous F.space := by unfold Frame.space; fun_prop
    have localEq : F.vel (v 0) =ᶠ[𝓝 x] F.vel (u 0) := by
      filter_upwards [cont.continuousAt.eventually h] with y hy
      simp only [Frame.vel, hy]
    rw [curl_op.congr localEq]
    exact aim a ha x
  · exact (wins.start cs a ha).accepts x _ fun h => (hx h).elim

theorem deadline (cs : Controls C) (q : ℕ) :
    (epochs p (f cs) q).t + 3 * (epochs p (f cs) q).f.l ^ 2 ≤ 3 ∧
      (epochs p (f cs) q).f.l ≤ (1 / 2 : ℝ) ^ q := by
  induction q with
  | zero => simp [epochs, Epoch.initial, Frame.refl]
  | succ q ih =>
    let e := epochs p (f cs) q
    let r := rig (f cs q)
    have half := (wins.block cs q).half e
    have span := mul_le_mul_of_nonneg_right (wins.block cs q).good.span.2 (sq_nonneg e.f.l)
    have sq := sq_le_sq₀ (r.next p.W p.K e).f.pos.le (half_pos e.f.pos).le |>.mpr half
    rw [epochs, pow_succ (1 / 2 : ℝ) q]
    constructor
    · change e.t + r.time p.K * e.f.l ^ 2 + 3 * (r.next p.W p.K e).f.l ^ 2 ≤ 3
      linarith only [ih.1, span, sq, sq_nonneg e.f.l]
    · exact half.trans (by rw [mul_one_div]; exact div_le_div_of_nonneg_right ih.2 zero_le_two)

/-- No regular trajectory satisfying the local tests runs through the deadline. -/
theorem lifespan_le (c : C) {v w : ℝ → R3 → R3} {σ ε : ℝ} {life : EReal} {I}
    (reg : DriftRegular p.ν p.k σ life v w) (err : ε ≤ p.ε)
    (inv : LocalInvariant p ε life v I)
    (aim : Aims p (f (drive p f c v) 0) v .initial 0) : life ≤ (3 : ℝ) := by
  let cs := drive p f c v
  have hits := wins.hits c inv err aim
  by_contra! late
  obtain ⟨M, bd⟩ := (reg.reg 3 (by norm_num) late).bc
  have lim : Filter.Tendsto (fun q => (1 / 2 : ℝ) ^ q * |M|) Filter.atTop (𝓝 (0 * |M|)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  have low : 1 / p.Q ≤ 0 * |M| := ge_of_tendsto' lim fun q => by
    let e := epochs p (f cs) q
    have b := wins.block cs q
    obtain ⟨i, hi, _, x, _, peak⟩ := b.peak_of_hit fun i hi => (hits q i hi).1
    have t := e.timeLab_mem (b.good.time_mem hi.le)
    have here := (inv.trace (hits q _ le_rfl).2).nonneg
    have endTime : e.timeLab ((rig (f cs q)).time p.K) ≤ 3 :=
      (le_add_of_nonneg_right (by positivity)).trans (deadline wins cs (q + 1)).1
    refine peak.trans (mul_le_mul (deadline wins cs q).2 ?_ (norm_nonneg _) (by positivity))
    exact (bd _ ⟨here.trans t.1, t.2.trans endTime⟩ _ (mem_univ _)).norm_le.trans (le_abs_self M)
  rw [zero_mul] at low
  exact (one_div_pos.mpr p.Q_pos).not_ge low

end OAI.MathematicalPhysics.NavierStokes.Periodization
