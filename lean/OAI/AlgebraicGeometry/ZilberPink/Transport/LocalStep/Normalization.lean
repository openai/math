module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.FrameGrowth
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Palette
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CoverPoints
import all OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Norm
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Jets

/-!
# Normalized gate norm bound via moving endpoint disks
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Grid VolumeComparison
open Adapter PeriodCalibration
open Filter Real Equiv
open scoped _root_.Topology Matrix.Norms.L2Operator Alphabet UpperHalfPlane

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
    {G : Type} [Group G] {F : MarkedSystems.Torsor P.A G}

namespace EndpointData

open Jet Metric Curves

variable {c : PuncturedLineData ℂ} {T : MarkedSystems.Torsor c.B G}

lemma patch {t : ℝ} (ht : 1 ≤ t) (p : Dot T) (m : Mild c t (posn p))
    (δ : ℂ) (small : ‖δ‖ ≤ 2*exp t) :
    ∃ s : ℂ → Dot T, s 0 = p ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), posn (s w) = posn (s 0) + δ*w) ∧
      ∀ w ∈ closedBall 0 (exp (-(4*t))),
        LoopPlot (.id ℂ) (fun v => (s v).toRingHom) w ∧ Mild c (2*t) (posn (s w)) := by
  let z := posn p
  let r := exp (-(2*t))
  have rp : 0 < r := exp_pos _
  have h (y : ℂ) (hy : ‖y-z‖ < r) : (line c).d.eval₂ (.id ℂ) y ≠ 0 := by
    rw [← dist_eq_norm] at hy
    have ok := m.whirl ht hy.le
    have un : y ∈ (line c).Base :=
      (mem_base c y).mpr fun i hi => dist_pos.mp ((exp_pos _).trans_le (ok.2 i hi))
    exact mt ((line c).mem_poles (.id ℂ) y).mpr un
  obtain ⟨s,sp,e,a⟩ := Cover.diskBranch rp h (mem_ball_self rp) p rfl
  let f (w : ℂ) := z + δ*w
  have af w : AnalyticAt ℂ f w := by unfold f; fun_prop
  have ep w (hw : f w ∈ ball z r) :
      ∀ᶠ v in 𝓝 w, posn (s (f v)) = f v :=
    ((af w).continuousAt.eventually (isOpen_ball.eventually_mem hw)).mono fun v hv => e _ hv
  have eq0 : s (f 0) = p := by simp [f,sp]
  refine ⟨s ∘ f,eq0,?_,fun w hw => ?_⟩
  · simp only [Function.comp_apply,eq0]
    exact ep 0 (by simp [f,rp])
  have b : f w ∈ ball z r := by
    unfold f; rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul]
    calc
      _ ≤ 2 * exp t * exp (-(4*t)) := by gcongr; exact mem_closedBall_zero_iff.mp hw
      _ < exp t * exp t * exp (-(4*t)) := by gcongr; linarith [add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num), exp_le_exp.mpr ht]
      _ = r := by unfold r; rw [← exp_add,← exp_add]; congr 1; ring
  refine ⟨⟨.of_forall fun v => RingHom.ext (s (f v)).commutes,?_,
    (af w).congr ((ep w b).mono (fun _ e => e.symm))⟩, m.whirl ht ?_⟩
  · exact fun x => ((a x).1.continuousOn.continuousAt (isOpen_ball.mem_nhds b)).comp
      (af w).continuousAt
  · rw [Function.comp_apply,(ep w b).self_of_nhds]
    exact (mem_ball.mp b).le

variable [Fintype G] {I : Type} [Fintype I] [DecidableEq I]

lemma rates_gate {t H : ℝ} (ht : 1 ≤ t) (p q : Dot T)
    (mp : Mild c t (posn p)) (mq : Mild c t (posn q))
    {fr : Kit c T} (rates : Rates fr (2*t) H)
    (ρ : G →* Perm I) (n m : ℕ) :
    ‖Jet.step c T fr qbar.subtype ρ p.toRingHom q.toRingHom true n m‖ ≤
      exp (2 * H + ((n:ℝ) + m) * (6 + 3 * (4*t))) := by
  let δ := posn q - posn p
  have small : ‖δ‖ ≤ 2*exp t :=
    (norm_sub_le ..).trans (by rw [two_mul]; exact add_le_add mq.1 mp.1)
  obtain ⟨s,sp,u,a⟩ := patch ht p mp δ small
  obtain ⟨r,rq,v,b⟩ := patch ht q mq δ small
  let f w := fr.row ρ (fee (r w))
  let g w := fr.col ρ (fee (s w))
  have m0 := mem_closedBall_self (x := (0:ℂ)) (exp_pos (-(4*t))).le
  have ef : Lift.expansion f = fr.row ρ (cut c T qbar.subtype q.toRingHom δ) := by
    rw [← rq]
    ext i j : 1
    exact (b 0 m0).1.row_expansion v _ _ _ _ _
  have eg : Lift.expansion g = fr.col ρ (cut c T qbar.subtype p.toRingHom δ) := by
    rw [← sp]
    ext i j : 1
    exact (a 0 m0).1.col_expansion u _ _ _ _ _
  change ‖Lift.gate _ _ 1 _ _‖ ≤ _
  erw [← eg,← ef]
  apply Lift.norm_gate _ _ (by linarith) (by rw [norm_one]; exact one_le_exp (by linarith))
  · intro w hw
    obtain ⟨an,d⟩ := a w hw
    exact ⟨OAI.NumberTheory.Transcendence.Schanuel.Leakage.analyticAt_l2.mpr (an.col _ _ _),(rates _ _ d).2⟩
  · intro w hw
    obtain ⟨an,d⟩ := b w hw
    exact ⟨OAI.NumberTheory.Transcendence.Schanuel.Leakage.analyticAt_l2.mpr (an.row _ _ _),(rates _ _ d).1⟩

lemma wear (d : Split P ℂ) (o : PlaneStep F) {c₁ : ℕ} (lo : 0 < c₁)
    {L : TensorBand} (ρ : G →* Token L) :
    ∃ B : ℕ, ∀ᶠ t in atTop, ∀ {z z' x y},
      Plane.Lit d.k d.s z x → Plane.Lit d.k d.s z' y →
      Mild d.cage (2*t) z → Mild d.cage (2*t) z' →
      ∀ l i n, ‖o.pair c₁ ρ x y l i n‖ ≤ exp (((B + (100*c₁)*n : ℕ):ℝ)*t) := by
  obtain ⟨N,h⟩ := rates (d.kit o)
  have td : Tendsto (fun t : ℝ => 2*(2*t)) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num)).const_mul_atTop (by norm_num)
  refine ⟨8*N,?_⟩
  filter_upwards [td.eventually h,eventually_ge_atTop 1] with t hr ht
  intro z z' x y hx hy mx my l i n
  obtain ⟨p,lx,rfl,rfl⟩ := d.over hx
  obtain ⟨q,ly,rfl,rfl⟩ := d.over hy
  rw [PlaneStep.pair,← d.step o qbar.subtype]
  let p' : Dot (d.up F) := ⟨p,RingHom.congr_fun lx⟩
  let q' : Dot (d.up F) := ⟨q,RingHom.congr_fun ly⟩
  refine (rates_gate (by linarith : 1 ≤ 2*t) p' q' mx my hr _ _ _).trans (exp_le_exp.mpr ?_)
  push_cast
  have hn : (n:ℝ) ≤ c₁*n := by exact_mod_cast Nat.le_mul_of_pos_left n lo
  calc
    _ ≤ 2 * (N * (2*(2*t))) + (c₁*n + c₁*n) * (50*t) := by gcongr; linarith
    _ = _ := by ring

end EndpointData

end OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep
