module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine.Kit.Run
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Test equation after patching

On the region of actual interest we can compare to a genuine sheet to
negligible jet errors. The criterion does not require this region to be
open, which helps at a wedge edge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

open _root_.Filter Topology Ultra WJ
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Negligible jets -/

section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {ι : Type*} [Fintype ι] {ω : Scale}
variable {k j : ℕ} {x : Hy E} {f f' g g' : Hy (E → F)} {r : Hy ℝ}

abbrev Dust (ω : Scale) (k : ℕ) (f : Hy (E → F)) (x : Hy E) := TinyJet ω k f x

namespace Dust

theorem of_jet (h : JetAt ω.poly k r f x) (hr : r ≺[ω.poly] 1) : Dust ω k f x :=
  ⟨h.cd, by ugrow [h.bound, hr]⟩

theorem some_jet (h : Dust ω k f x) :
    ∃ r : Hy ℝ, JetAt ω.poly k r f x ∧ r ≺[ω.poly] 1 :=
  ⟨_, ⟨h.cd, .rfl⟩, h.tiny⟩

theorem reg (h : Dust ω k f x) : JetAt ω.poly k 1 f x := ⟨h.cd, by ugrow [h.tiny]⟩

theorem test (h : Dust ω k f x) (hr : 1 ≲[ω.poly] r) : JetAt .base k r f x :=
  ⟨h.cd, by ugrow [h.tiny, hr]⟩

theorem of_test (h : ∀ {r : Hy ℝ}, 1 ≲[ω.poly] r → JetAt .base k r f x) :
    Dust ω k f x := by
  refine ⟨(h .rfl).cd, fun g => ?_⟩
  have a : 1 ≲[ω.poly] jnorm k f x / ω.K := by ugrow [g, ω.K_poly]
  exact ω.K_sub (by ugrow [g, (h a).bound])

theorem add (a : Dust ω k f x) (b : Dust ω k g x) : Dust ω k (fun y => f y + g y) x :=
  of_test fun h => (a.test h).add (b.test h)

theorem congr (a : Dust ω k f x) (e : Ev (g =ᶠ[𝓝 x] f)) : Dust ω k g x :=
  of_test fun h => (a.test h).congr e

theorem of_le (a : Dust ω k f x) (hj : j ≤ k) : Dust ω j f x :=
  of_test fun h => (a.test h).of_le (.of_forall hj)

variable {u v : Hy (E → ℂ)}

theorem mul (a : Dust ω k u x) (b : JetAt ω.poly k 1 v x) :
    Dust ω k (fun y => u y * v y) x := by
  obtain ⟨_, a', h⟩ := a.some_jet
  exact of_jet (a'.mul b (.const _)) (by ugrow [h])

theorem mul_left (a : Dust ω k u x) (b : JetAt ω.poly k 1 v x) :
    Dust ω k (fun y => v y * u y) x :=
  (a.mul b).congr (.of_forall (Eventually.of_forall fun _ => mul_comm ..))

end Dust

structure Peer (ω : Scale) (k : ℕ) (x : Hy E) (f g : Hy (E → F)) : Prop where
  right : JetAt ω.poly k 1 g x
  dust : Dust ω k (fun y => f y - g y) x

namespace Peer

theorem left (a : Peer ω k x f f') : JetAt ω.poly k 1 f x := by
  simpa only [sub_add_cancel] using a.dust.reg.add a.right

theorem refl (a : JetAt ω.poly k 1 f x) : Peer ω k x f f :=
  ⟨a, TinyJet.vanish (.of_forall (Eventually.of_forall fun _ => sub_self _))⟩

theorem const {c : Hy F} (h : ‖c‖ ≲[ω.poly] 1) :
    Peer ω k x (fun _ => c) (fun _ => c) := refl (.const h)

theorem tiny (a : Peer ω k x f f') (b : Dust ω k f' x) : Dust ω k f x := by
  simpa only [sub_add_cancel] using a.dust.add b

theorem add (a : Peer ω k x f f') (b : Peer ω k x g g') :
    Peer ω k x (fun y => f y + g y) (fun y => f' y + g' y) :=
  ⟨a.right.add b.right, (a.dust.add b.dust).congr (.of_forall
    (Eventually.of_forall fun _ => add_sub_add_comm ..))⟩

theorem sub (a : Peer ω k x f f') (b : Peer ω k x g g') :
    Peer ω k x (fun y => f y - g y) (fun y => f' y - g' y) :=
  ⟨a.right.sub b.right, Dust.of_test fun h =>
    ((a.dust.test h).sub (b.dust.test h)).congr (.of_forall
      (Eventually.of_forall fun _ => sub_sub_sub_comm ..))⟩

theorem of_le (a : Peer ω k x f f') (h : j ≤ k) : Peer ω j x f f' :=
  ⟨a.right.of_le (.of_forall h), a.dust.of_le h⟩

theorem drop (a : Peer ω (k + 1) x f f') : Peer ω k x f f' := a.of_le (Nat.le_succ _)

theorem sum {f f' : Hy (ι → E → F)} (a : ∀ i, Peer ω k x (f i) (f' i)) :
    Peer ω k x (fun y => ∑ i, f i y) (fun y => ∑ i, f' i y) := by
  refine ⟨.sum (fun i _ => (a i).right), Dust.of_test fun h => ?_⟩
  simp only [← Finset.sum_sub_distrib]
  exact JetAt.sum (f := fun i y => f i y - f' i y) fun i _ => (a i).dust.test h

theorem map (L : F →L[ℝ] G) (a : Peer ω k x f f') :
    Peer ω k x (fun y => L (f y)) (fun y => L (f' y)) := by
  refine ⟨a.right.map L, Dust.of_test fun h => ?_⟩
  simp only [← map_sub]; exact (a.dust.test h).map L

theorem apply {f f' : Hy (E → ι → F)} (a : Peer ω k x f f') (i : ι) :
    Peer ω k x (fun y => f y i) (fun y => f' y i) := a.map (.proj i)

theorem pi {f f' : Hy (E → ι → F)}
    (a : ∀ i, Peer ω k x (fun y => f y i) (fun y => f' y i)) :
    Peer ω k x f f' :=
  ⟨.pi (fun i => (a i).right), Dust.of_test fun h => .pi fun i => (a i).dust.test h⟩

theorem fst {f f' : Hy (E → F × G)} (a : Peer ω k x f f') :
    Peer ω k x (fun y => (f y).1) (fun y => (f' y).1) := a.map (.fst ..)

theorem snd {f f' : Hy (E → F × G)} (a : Peer ω k x f f') :
    Peer ω k x (fun y => (f y).2) (fun y => (f' y).2) := a.map (.snd ..)

theorem coe {f f' : Hy (E → ℝ)} (a : Peer ω k x f f') :
    Peer ω k x (fun y => (f y : ℂ)) (fun y => (f' y : ℂ)) :=
  a.map Complex.ofRealCLM

protected theorem pd {n : ℕ} {x : Hy (V n)} {f f' : Hy (V n → F)}
    (a : Peer ω (k + 1) x f f') (i : Fin n) : Peer ω k x (pd i f) (pd i f') := by
  refine ⟨a.right.pd i, Dust.of_test fun h => ((a.dust.test h).pd i).congr ?_⟩
  filter_upwards [a.left.cd, a.right.cd] with _ l r
  filter_upwards [l.eventually (by simp), r.eventually (by simp)] with y l r
  exact (pd_sub (l.differentiableAt (by simp)) (r.differentiableAt (by simp))).symm

end Peer

theorem reg_mul {u v : Hy (E → ℂ)} (a : JetAt ω.poly k 1 u x) (b : JetAt ω.poly k 1 v x) :
    JetAt ω.poly k 1 (fun y => u y * v y) x := by
  simpa only [one_mul] using a.mul b (.const _)

theorem Peer.mul {f f' g g' : Hy (E → ℂ)} (a : Peer ω k x f f') (b : Peer ω k x g g') :
    Peer ω k x (fun y => f y * g y) (fun y => f' y * g' y) :=
  ⟨reg_mul a.right b.right, ((a.dust.mul b.left).add (b.dust.mul_left a.right)).congr
    (.of_forall (Eventually.of_forall fun _ => by ring))⟩

theorem Dust.near (a : Dust ω k f x) : Near (𝓝 0) (f x) := by
  obtain ⟨_, g, h⟩ := a.some_jet
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  change Ev (dist (f x) 0 < ε)
  simp only [dist_zero_right]
  ugrow [hε, g.val, h]

variable {u v : Hy (E → ℂ)}

theorem Dust.exp (a : Dust ω k u x) : Dust ω k (fun y => Complex.exp (u y) - 1) x := by
  obtain ⟨_, h⟩ := analyticAt_cexp (z := 0)
  have j : ContDiffAt ℝ k (dslope Complex.exp 0) 0 :=
    h.has_fpower_series_dslope_fslope.analyticAt.contDiffAt.restrict_scalars ℝ
  refine (a.mul (a.reg.comp_left (.of_near j a.near) (.const _))).congr
    (.of_forall (Eventually.of_forall fun _ => ?_))
  simpa only [sub_zero, smul_eq_mul, Complex.exp_zero] using (sub_smul_dslope Complex.exp 0 _).symm

theorem Peer.exp (a : Peer ω k x u v) (h : ‖Complex.exp (v x)‖ ≲[ω.poly] 1) :
    Peer ω k x (fun y => Complex.exp (u y)) (fun y => Complex.exp (v y)) := by
  have j := (a.right.sub (.const a.right.val)).comp_left
    (.of_near Complex.contDiff_exp.contDiffAt (y := 0)
      (by simp only [sub_self]; exact tendsto_const_nhds)) (.const _)
  have b := reg_mul j (.const h)
  simp only [←Complex.exp_add, sub_add_cancel] at b
  have c := a.dust.exp.mul b
  simp only [sub_mul, one_mul, ←Complex.exp_add, sub_add_cancel] at c
  exact ⟨b, c⟩

theorem Peer.carrier {b : Hy ℝ} {φ ψ : Hy (E → ℝ)} (hb : Mid ω b)
    (a : Peer ω k x φ ψ) :
    Peer ω k x (fun y => carrier b (φ y)) (fun y => carrier b (ψ y)) := by
  have h : ‖Complex.I * ((b⁻¹ : ℝ) : ℂ)‖ ≲[ω.poly] 1 := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    ugrow [hb.poly]
  apply ((Peer.const h).mul a.coe).exp
  simp only [mul_assoc, ←Complex.ofReal_mul]
  simp only [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  exact .rfl

end

variable {ι : Type} [Fintype ι] {ω : Scale} {n : ℕ} {z : Hy (V 5)}

theorem Peer.oscillate {b : Hy ℝ} {φ ψ : Hy (V 5 → ℝ)} {r s : Hy (V 5 → ι → ℂ)}
    (hb : Mid ω b) (a : Peer ω n z φ ψ) (c : Peer ω n z r s) :
    Peer ω n z (oscillate b φ r) (oscillate b ψ s) :=
  .pi fun i => (a.carrier hb).mul (c.apply i)

variable {e e' : Hy (V 5 → LC ι ℂ)} {q q' : Hy (V 5 → ι → ℂ)}

theorem Peer.op (τ : Bool) (he : Peer ω (n + 2) z e e') (hq : Peer ω (n + 2) z q q') :
    Peer ω n z (op Fin.succ τ e q) (op Fin.succ τ e' q') := by
  have a i j := ((he.fst.apply i).apply j).coe
  have b i u v := ((he.snd.fst.apply i).apply u).apply v
  have c u v := (he.snd.snd.apply u).apply v
  cases τ
  · refine .pi fun u => ?_
    simp only [Engine.op]
    exact .add (.add
      (.sum fun i => .sum fun j =>
        (a i j).drop.drop.mul (((hq.apply u).pd _).pd _))
      (.sum fun i => .sum fun v => (b i u v).drop.drop.mul (((hq.apply v).pd _).drop)))
      (.sum fun v => ((c u v).mul (hq.apply v)).drop.drop)
  · refine .pi fun u => ?_
    simp only [Engine.op]
    exact .add (.sub
      (.sum fun i => .sum fun j => (((a i j).mul (hq.apply u)).pd _).pd _)
      (.sum fun i => .pd (.drop (.sum fun v => (b i v u).mul (hq.apply v))) _))
      (.sum fun v => ((c v u).mul (hq.apply v)).drop.drop)

theorem Peer.equation (τ : Bool) (σ : ℝ) {b : Hy ℝ} (hb : Mid ω b)
    (he : Peer ω (n + 2) z e e') (hq : Peer ω (n + 2) z q q') :
    Peer ω n z (equation τ σ b e q) (equation τ σ b e' q') := by
  have h : ‖-Complex.I * (b : ℂ)‖ ≲[ω.poly] 1 := by
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
    ugrow [hb.poly]
  exact .pi fun i => .add (.mul (.const h) ((he.op τ hq).apply i))
    (.mul (.const (.const _)) ((hq.apply i).pd 0).drop)

/-! ## Outside support -/

theorem pd_vanish {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V n → E} {x : V n} (h : f =ᶠ[𝓝 x] fun _ => 0) (i : Fin n) :
    pd i f =ᶠ[𝓝 x] fun _ => 0 :=
  (h.pd i).trans (Eventually.of_forall fun _ => pd_const _)

theorem equation_vanish {q : V 5 → ι → ℂ} {x : V 5} (h : q =ᶠ[𝓝 x] fun _ => 0)
    (τ σ b e) : equation τ σ b e q x = 0 := by
  funext u
  have hu v : (fun y => q y v) =ᶠ[𝓝 x] fun _ => 0 := h.mono fun _ h => congrFun h v
  have hu1 v i := (pd_vanish (hu v) i).eq_of_nhds
  cases τ
  · have hu2 i j := (pd_vanish (pd_vanish (hu u) j) i).eq_of_nhds
    simp [equation, op, h.eq_of_nhds, hu2, hu1]
  · have ha (i j : Fin 4) : (fun y => (e y).a i j * q y u) =ᶠ[𝓝 x] fun _ => 0 :=
      h.mono fun _ h => by simp [h]
    have hb (i : Fin 4) : (fun y => ∑ v, (e y).b i v u * q y v) =ᶠ[𝓝 x] fun _ => 0 :=
      h.mono fun _ h => by simp [h]
    have ha' i j := (pd_vanish (pd_vanish (ha i j) i.succ) j.succ).eq_of_nhds
    have hb' i := (pd_vanish (hb i) i.succ).eq_of_nhds
    simp [equation, op, h.eq_of_nhds, ha', hb', hu1]

theorem cross_vanish {f : V 4 → ι → ℂ} {x : V 4} (h : f =ᶠ[𝓝 x] fun _ => 0)
    (τ e) : crossOp τ e f x = 0 := by
  cases τ
  · have h₁ i := (pd_vanish h i).eq_of_nhds
    have h₂ i j := (pd_vanish (pd_vanish h j) i).eq_of_nhds
    simp [crossOp, LC.resid, LC.lower, boxJet, j2, hess, j1, grad, h.eq_of_nhds, h₁, h₂]
  · have ha i j : (fun y => (e y).a i j • f y) =ᶠ[𝓝 x] fun _ => 0 :=
      h.mono fun _ h => by simp [h]
    have hb i : (fun y => ((e y).b i)ᵀ *ᵥ f y) =ᶠ[𝓝 x] fun _ => 0 :=
      h.mono fun _ h => by simp [h]
    have ha' i j := (pd_vanish (pd_vanish (ha i j) i) j).eq_of_nhds
    have hb' i := (pd_vanish (hb i) i).eq_of_nhds
    simp [crossOp, ha', hb', h.eq_of_nhds]

/-! ## Detecting the equation -/

namespace Kit.Run

variable {d : Kit ι} (p : Run d)

def eqn : Hy (V 5 → ι → ℂ) := equation p.τ d.P.σ d.b (p.e ∘ sp) (p.w.q d.b)

theorem q_off (hz : d.P.Here z) (hn : ¬d.Disc p.R z) :
    Ev (p.w.q d.b =ᶠ[𝓝 z] fun _ => 0) :=
  (p.off hz hn).mono fun h => h.mono fun _ h => by simp only [Wavelet.q, h, smul_zero]

variable (hn : n ∈ p.L)
include hn

theorem jet_r (hz : d.P.Here z) : JetAt d.ω.poly (n + 2) 1 p.w.r z := by
  by_cases h : d.Disc p.R z
  · exact (p.amplitude.reg h hn).congr (p.mixed h)
  · exact .congr .zero (p.off hz h)

theorem jet_phase (hz : d.Disc p.R z) : JetAt d.ω.poly (n + 2) 1 p.w.φ z :=
  p.phase.reg hz hn

theorem jet_q (hz : d.P.Here z) : JetAt d.ω.poly (n + 2) 1 (p.w.q d.b) z := by
  by_cases h : d.Disc p.R z
  · exact (Peer.oscillate d.wave (.refl (p.jet_phase hn h)) (.refl (p.jet_r hn hz))).right
  · exact .congr .zero (p.q_off hz h)

theorem detect (hz : d.Disc p.R z) (hf : Ev (sp z ∈ p.F)) :
    Dust d.ω n p.eqn z ∧ Ev (ContDiffAt ℝ 2 p.e (sp z)) := by
  obtain ⟨i, ha, de⟩ := p.model _ (p.rad.halo hz) hf n hn
  have hi : (d.disc p.R).Here i z := by
    cases i
    · exact hz
    · exact .inr (hz.band ha.1)
  have he : Peer d.ω (n + 2) z (p.e ∘ sp) (d.physical i) :=
    ⟨(p.model_sym.reg_sheet hz hn ha).mono d.ω.K_poly.1, de⟩
  have hp : Peer d.ω (n + 2) z p.w.φ (p.t.φ i) :=
    ⟨p.phase.reg_sheet hz hn ha, p.phase.diff_tiny hz hn ha .rfl⟩
  have hr : Peer d.ω (n + 2) z p.w.r (p.t.r i) :=
    ⟨p.amplitude.reg_sheet hz hn ha,
      Dust.congr (p.amplitude.diff_tiny hz hn ha .rfl)
        ((p.mixed hz).mono fun e => e.sub .rfl)⟩
  constructor
  · refine (he.equation p.τ d.P.σ d.wave (hp.oscillate d.wave hr)).tiny ?_
    have a := (hp.carrier d.wave).right
    have b := p.residual.reg_sheet hz hn ha
    have g : JetAt d.ω.poly (n + 2) (1 * p.ε)
        (fun y => carrier d.b (p.t.φ i y) • p.t.residual i y) z :=
      .pi fun j => a.mul (b.apply j) (.const _)
    exact ((Dust.of_jet g (by ugrow [p.accuracy])).of_le (by omega)).congr (p.test.eq _ _ hi)
  · filter_upwards [he.left.cd] with _ h
    have g : ContDiffAt ℝ 2 (p.e ∘ sp) (tx (z 0) (sp z)) := by
      rw [tx_sp]; exact h.of_le (by simp)
    exact g.comp _ (contDiffAt_const.tx contDiffAt_id)

theorem eqn_dust (hz : d.P.Here z) (hf : Ev (sp z ∈ p.F)) : Dust d.ω n p.eqn z := by
  by_cases h : d.Disc p.R z
  · exact (p.detect hn h hf).1
  · exact TinyJet.vanish ((p.q_off hz h).mono fun e =>
      (eventually_eventually_nhds.mpr e).mono fun _ e => equation_vanish e ..)

end Kit.Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine
