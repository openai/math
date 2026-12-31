module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Feed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine.Detect
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral

/-!
# Integrating the probe

Commute each wave operator with the test integral in auxiliary time.
By the fundamental theorem the source consists of a launch and a terminal
probe, plus a negligible integrated residual. This finishes the short
crossing theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped Extensions.Matrix

open Filter Topology Ultra WJ
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace Engine

open MeasureTheory
open scoped FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Passage}

def sweep (P : Passage) (u : V 5 → E) (x : V 4) :=
  ∫ s in Set.Icc 0 P.H, u (tx s x)

section Segment
open SmoothBranching.Extensions

def Valid (P : Passage) (x : V 4) (k : ℕ) (u : V 5 → E) : Prop :=
  ∀ s ∈ Set.Icc 0 P.H, ContDiffAt ℝ k u (tx s x)

variable {x : V 4} {k : ℕ} {u : V 5 → E}

theorem compact_near {p : V 5 → Prop}
    (h : ∀ s ∈ Set.Icc 0 P.H, ∀ᶠ y in 𝓝 (tx s x), p y) :
    ∀ᶠ z in 𝓝 x, ∀ s ∈ Set.Icc 0 P.H, p (tx s z) :=
  isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
    (continuousAt_snd.tx continuousAt_fst).eventually (h s hs)

namespace Valid

variable (h : Valid P x k u)
include h

theorem near : ∀ᶠ y in 𝓝 x, Valid P y k u :=
  compact_near fun _ hs => (h _ hs).eventually (by simp)

theorem integral : IntegrableOn (fun s => u (tx s x)) (Set.Icc 0 P.H) volume :=
  ContinuousOn.integrableOn_compact isCompact_Icc fun s hs =>
    ((h s hs).continuousAt.comp (x := s) (continuousAt_id.tx continuousAt_const)).continuousWithinAt

theorem cd : ContDiffAt ℝ k (sweep P u) x :=
  contDiffAt_setIntegral_compact isCompact_Icc
    (fun s hs => (h s hs).comp (x, s) (contDiffAt_snd.tx contDiffAt_fst)) (by simp)

theorem pd_sweep (i : Fin 4) (hk : 1 ≤ k) :
    pd i (sweep P u) x = sweep P (pd i.succ u) x := by
  have h₁ s hs : ContDiffAt ℝ 1 u (tx s x) := (h s hs).of_le (by exact_mod_cast hk)
  unfold sweep
  rw [pd_setIntegral_compact (f := fun y s => u (tx s y)) isCompact_Icc
    (fun s hs => (h₁ s hs).comp (x, s) (contDiffAt_snd.tx contDiffAt_fst))]
  exact setIntegral_congr_fun measurableSet_Icc fun s hs =>
    pd_tx_right ((h₁ s hs).differentiableAt (by simp)) i

end Valid

/-- Pair a spacetime function with its integrand (up to a constant factor). -/
structure Comm (P : Passage) (x : V 4) (c : ℂ) (k : ℕ) (v : V 4 → ℂ)
    (u : V 5 → ℂ) : Prop where
  valid : Valid P x k u
  eq : v =ᶠ[𝓝 x] fun y => c * sweep P u y

namespace Comm

variable {c : ℂ} {f g : V 4 → ℂ} {u v : V 5 → ℂ}

theorem add (a : Comm P x c k f u) (b : Comm P x c k g v) :
    Comm P x c k (fun y => f y + g y) (fun z => u z + v z) := by
  refine ⟨fun s hs => (a.valid s hs).add (b.valid s hs), ?_⟩
  filter_upwards [a.eq, b.eq, a.valid.near, b.valid.near] with y e d p q
  rw [e, d]
  unfold sweep
  rw [integral_add p.integral q.integral, mul_add]

theorem sub (a : Comm P x c k f u) (b : Comm P x c k g v) :
    Comm P x c k (fun y => f y - g y) (fun z => u z - v z) := by
  refine ⟨fun s hs => (a.valid s hs).sub (b.valid s hs), ?_⟩
  filter_upwards [a.eq, b.eq, a.valid.near, b.valid.near] with y e d p q
  rw [e, d]
  unfold sweep
  rw [integral_sub p.integral q.integral, mul_sub]

theorem sum {ι : Type} [Fintype ι] {f : ι → V 4 → ℂ} {u : ι → V 5 → ℂ}
    (a : ∀ i, Comm P x c k (f i) (u i)) :
    Comm P x c k (fun y => ∑ i, f i y) (fun z => ∑ i, u i z) := by
  classical
  induction Finset.univ (α := ι) using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ _ => contDiffAt_const, by simp [sweep]⟩
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (a i).add ih

theorem drop (a : Comm P x c (k + 1) f u) : Comm P x c k f u :=
  ⟨fun s hs => (a.valid s hs).of_le (by simp), a.eq⟩

protected theorem pd (a : Comm P x c (k + 1) f u) (i : Fin 4) :
    Comm P x c k (pd i f) (pd i.succ u) := by
  refine ⟨fun s hs => (a.valid s hs).pd _ (by simp), (a.eq.pd i).trans ?_⟩
  filter_upwards [a.valid.near] with y h
  rw [← h.pd_sweep _ (Nat.succ_pos _)]
  exact ((h.cd.differentiableAt (by simp)).hasFDerivAt.const_mul c).pd

theorem mul (b : ContDiffAt ℝ 2 g x) (a : Comm P x c k f u) (hk : k ≤ 2 := by decide) :
    Comm P x c k (fun y => g y * f y) (fun z => g (sp z) * u z) := by
  constructor
  · intro s hs
    have b' : ContDiffAt ℝ k g (sp (tx s x)) := b.of_le (by exact_mod_cast hk)
    exact (b'.comp _ (spCLM 4).contDiff.contDiffAt).mul (a.valid s hs)
  · filter_upwards [a.eq] with y e
    rw [e]
    simp only [sweep, sp_tx, integral_const_mul]
    exact mul_left_comm ..

end Comm

variable {ι : Type} [Fintype ι] {q : V 5 → ι → ℂ} {e : V 4 → LC ι ℂ}

theorem Valid.coord (h : Valid P x k q) (i : ι) : Valid P x k (fun z => q z i) :=
  fun s hs => contDiffAt_pi.mp (h s hs) i

theorem Valid.eval (h : Valid P x k q) (i : ι) :
    sweep P q x i = sweep P (fun z => q z i) x :=
  ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).integral_comp_comm h.integral).symm

theorem Valid.comm (h : Valid P x 2 q) (he : ContDiffAt ℝ 2 e x)
    (τ : Bool) (c : ℂ) (i : ι) :
    Comm P x c 0
      (fun y => op id τ e (fun w => c • sweep P q w) y i)
      (fun z => op Fin.succ τ (e ∘ sp) q z i) := by
  have v i : Comm P x c 2 (fun y => (c • sweep P q y) i) (fun z => q z i) :=
    ⟨h.coord i, h.near.mono fun _ g => congrArg (c * ·) (g.eval i)⟩
  have a j k : ContDiffAt ℝ 2 (fun y => ((e y).a j k : ℂ)) x :=
    Complex.ofRealCLM.contDiff.comp_contDiffAt _
      (contDiffAt_pi.mp (contDiffAt_pi.mp he.fst j) k)
  have b j u w := contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp he.snd.fst j) u) w
  have c u w := contDiffAt_pi.mp (contDiffAt_pi.mp he.snd.snd u) w
  cases τ <;> simp only [op, id_eq, Function.comp_apply]
  · exact .add (.add
      (.sum fun j => .sum fun k => .mul (a j k) (((v i).pd _).pd _))
      (.sum fun j => .sum fun w => .mul (b j i w) (((v w).pd _).drop)))
      (.sum fun w => .mul (c i w) (v w).drop.drop)
  · exact .add (.sub
      (.sum fun j => .sum fun k => .pd (.pd (.mul (a j k) (v i)) _) _)
      (.sum fun j => .pd (.sum fun w => .mul (b j w i) (v w).drop) _))
      (.sum fun w => .mul (c w i) (v w).drop.drop)

theorem Valid.time {q : V 5 → ℂ} (h : Valid P x 2 q) : Valid P x 0 (pd 0 q) :=
  fun s hs => (h s hs).pd _ (by decide)

theorem Valid.ftc {q : V 5 → ℂ} (hp : P.Good) (h : Valid P x 2 q) :
    sweep P (pd 0 q) x = q (tx P.H x) - q (tx 0 x) := by
  rw [sweep, integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le hp.pos.le]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => q (tx s x))
  · rw [Set.uIcc_of_le hp.pos.le]
    exact fun s hs => hasDerivAt_tx_left ((h s hs).differentiableAt (by decide))
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hp.pos.le).mpr h.time.integral

def factor (P : Passage) (b : ℝ) := -Complex.I * P.σ * b

theorem sweep_pair {f g : V 5 → ℂ} (a b : ℂ) (hf : Valid P x 0 f) (hg : Valid P x 0 g) :
    sweep P (fun y => a * f y + b * g y) x = a * sweep P f x + b * sweep P g x := by
  unfold sweep
  rw [integral_add (hf.integral.const_mul _) (hg.integral.const_mul _),
    integral_const_mul, integral_const_mul]

theorem Valid.source (hp : P.Good) (h : Valid P x 2 q) (he : ContDiffAt ℝ 2 e x)
    (τ : Bool) (b : ℝ) :
    crossOp τ e (fun y => factor P b • sweep P q y) x - q (tx 0 x) + q (tx P.H x) =
      (P.σ : ℂ) • sweep P (equation τ P.σ b (e ∘ sp) q) x := by
  have h₁ := h.comm he τ (factor P b)
  have h₂ i := (h.coord i).time
  have h₃ : Valid P x 0 (equation τ P.σ b (e ∘ sp) q) :=
    fun s hs => contDiffAt_pi.mpr fun i =>
      (contDiffAt_const.mul ((h₁ i).valid s hs)).add (contDiffAt_const.mul (h₂ i s hs))
  have hs : ContDiffAt ℝ 2 (sweep P q) x := h.cd
  have hs' : ContDiffAt ℝ 2 (fun y => factor P b • sweep P q y) x :=
    hs.const_smul _
  rw [← op_cross he hs']
  funext i
  rw [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h₃.eval i, (h₁ i).eq.eq_of_nhds]
  unfold equation
  rw [sweep_pair _ _ (h₁ i).valid (h₂ i), (h.coord i).ftc hp]
  unfold factor
  rcases hp.sign with a|a <;> rw [a] <;> push_cast <;> ring

theorem err_germ (hp : P.Good) (w : Wavelet ι) (τ : Bool) (b : ℝ)
    (h : Valid P x 2 (w.q b)) (he : ContDiffAt ℝ 2 e x) :
    w.err P τ e b =ᶠ[𝓝 x]
      fun y => (P.σ : ℂ) • sweep P (equation τ P.σ b (e ∘ sp) (w.q b)) y := by
  filter_upwards [h.near, he.eventually (by decide)] with y a b
  exact a.source hp b ..

end Segment

theorem jet_sweep {b : Budget} {n : ℕ} {r : Hy ℝ} {u : Hy (V 5 → E)} {x : Hy (V 4)}
    (h : ∀ s : Hy ℝ, Ev (s ∈ Set.Icc 0 P.H) → JetAt b n r u (tx s x)) :
    JetAt b n r (sweep P u) x := by
  let L := (txCLE 4).toContinuousLinearMap.comp
    (ContinuousLinearEquiv.prodComm ℝ _ _).toContinuousLinearMap
  exact (JetAt.setIntegral_compact (f := fun y s => u (tx s y))
    (ev_const.mpr (isCompact_Icc (a := 0) (b := P.H)))
    (fun s hs => jet_pre L (h s hs))).mono
    (Budget.Bound.mul_right (.refl _) (.const _))

namespace Kit.Run
open scoped Ultra.Grow

variable {ι : Type} [Fintype ι] {d : Kit ι} (p : Run d) {n : ℕ} {x : Hy (V 4)}

theorem jet_u (hn : n ∈ p.L) (x : Hy (V 4)) :
    JetAt d.ω.poly (n + 2) 1 (p.w.u d.P d.b) x := by
  have h : JetAt d.ω.poly (n + 2) 1 (sweep d.P (p.w.q d.b)) x :=
    jet_sweep fun _ hs => p.jet_q hn hs
  have a : ‖factor d.P d.b‖ ≲[d.ω.poly] 1 := by
    simp only [factor, norm_mul, Complex.norm_real]
    ugrow [d.wave.poly]
  exact .pi fun i => reg_mul (.const a) (h.apply i)

theorem outside (h : ¬∃ s : Hy ℝ, d.Disc p.R (tx s x)) :
    Ev (p.w.u d.P d.b =ᶠ[𝓝 x] fun _ => 0) ∧
    Ev (p.w.err d.P p.τ p.e d.b =ᶠ[𝓝 x] fun _ => 0) := by
  have a : Ev (∀ s ∈ Set.Icc 0 d.P.H, p.w.q d.b =ᶠ[𝓝 (tx s x)] fun _ => 0) :=
    ev_forall.mpr fun s => ev_imp.mpr fun hs => p.q_off hs fun g => h ⟨s, g⟩
  rw [←ev_and]
  filter_upwards [a] with _ a
  have g := compact_near (p := fun z => p.w.q d.b z = 0) a
  have u : p.w.u d.P d.b =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [g] with y e
    rw [Wavelet.u, setIntegral_congr_fun measurableSet_Icc (g := fun _ => 0) e,
      integral_zero, smul_zero]
  refine ⟨u, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr u, g] with y b e
  rw [Wavelet.err, cross_vanish b, e 0 ⟨le_rfl, p.good.pos.le⟩,
    e _ ⟨p.good.pos.le, le_rfl⟩, sub_zero, add_zero]

theorem supp_u (h : Ev (x ∈ tsupport (p.w.u d.P d.b))) :
    ∃ s : Hy ℝ, d.P.Halo (tx s x) := by
  by_cases g : ∃ s : Hy ℝ, d.Disc p.R (tx s x)
  · exact g.imp fun _ => p.rad.halo
  · exact (ev_not.mp ((p.outside g).1.mono fun e =>
      notMem_tsupport_iff_eventuallyEq.mpr e) h).elim

theorem err (hn : n ∈ p.L) (hf : Ev (x ∈ p.F)) :
    Dust d.ω n (p.w.err d.P p.τ p.e d.b) x := by
  by_cases h : ∃ s : Hy ℝ, d.Disc p.R (tx s x)
  case neg => exact TinyJet.vanish (p.outside h).2
  obtain ⟨s, hs⟩ := h
  have he := (p.detect hn hs hf).2
  have hv : Ev (Valid d.P x 2 (p.w.q d.b)) :=
    ev_forall.mpr fun s => ev_imp.mpr fun hs =>
      (p.jet_q (z := tx s x) hn hs).cd.mono fun h => h.of_le (by simp)
  have hd : Dust d.ω n (fun y => (d.P.σ : ℂ) • sweep d.P p.eqn y) x := by
    refine Dust.of_test fun {r} hr => ?_
    have a : JetAt .base n r (sweep d.P p.eqn) x :=
      jet_sweep fun s hs => Dust.test (p.eqn_dust hn hs hf) hr
    exact a.map (ContinuousLinearMap.lsmul ℝ ℂ (d.P.σ : ℂ))
  exact hd.congr ((hv.and he).mono fun ⟨h, g⟩ => err_germ p.good _ _ _ h g)

theorem shard : Shard d.ω d.P p.τ p.L p.F p.e d.b d.ξ d.c p.w where
  launch := p.launch
  supp _ hz h := p.rad.halo (p.supp_disc hz h)
  tracks _ hz h := p.tracks (p.supp_disc hz h)
  jet_r _ hn _ := p.jet_r hn
  jet_q _ hn _ := p.jet_q hn
  jet_φ _ hn _ hz h := p.jet_phase hn (p.supp_disc hz h)
  supp_u _ := p.supp_u
  jet_u _ := p.jet_u
  error _ hn _ := p.err hn

end Kit.Run
end Engine

/-! ## Combined result -/

section Core

variable {ι : Type} [Fintype ι] {W : Window} {core : Bool → Hy (V 5) → Prop}

theorem normal_core (h : W.Normal) : ({ W with core } : Window).Normal := by
  intro z hz
  obtain ⟨a, b, c, d, e, f, g⟩ := h z hz
  exact ⟨a, b, c, d, e, f, g⟩

theorem bounds_core {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {r : Hy ℝ} {wt : Hy (V 5 → ℝ)} {u : Pair E}
    (h : W.Bounds b r wt u) : ({W with core} : Window).Bounds b r wt u :=
  ⟨h.under, h.low, h.band⟩

variable {P : Passage} {S : Slow ι} {ω : Scale}

theorem bg_core (h : Background W S) : Background ({W with core} : Window) S :=
  ⟨h.symm, bounds_core h.a, bounds_core h.b, bounds_core h.c, h.aligned⟩

theorem signal_core {δ : Hy ℝ} {f : Fast ι} (h : Signal ω P W δ S f) :
    Signal ω P ({W with core} : Window) δ S f := by
  refine ⟨h.small, h.period_pos, h.low, h.launch, h.inactive, ?_, h.transverse⟩
  intro z hz ha
  obtain ⟨s, p, q, r, t, u, a, b, c, d, e, g, m⟩ := h.active z hz ha
  exact ⟨s, p, q, r, t, u, a, b, c, d, e, g, m⟩

end Core

public theorem makeCrossing : Crossing where
  build := by
    intro ι _ ω P W δ b S ξ c f τ χ L F e hb hc hp hn hf hs hg hsig hχ hm
    obtain ⟨core, Ψ, ht, he, htr⟩ := hg
    let d : Engine.Kit ι :=
      ⟨ω, P, {W with core}, S, ξ, c, Ψ, δ, f, b, hb, normal_core hn, bg_core hs,
        he, htr, signal_core hsig⟩
    obtain ⟨R, hR⟩ := d.radius ht hc
    obtain ⟨ε, hε, t, g⟩ := hR.saturated hf
    let p : d.Run :=
      ⟨R, ε, τ, t, χ, L, F, e, hp, hR, hε, g, ⟨hχ.cover, hχ.scaled, hχ.transition, hχ.weight⟩, hm⟩
    refine ⟨p.w, p.shard, fun _ h a => p.clean h.1 a, ?_⟩
    intro z hz ha hq
    obtain ⟨a, b, c⟩ := p.rest hz.1 ha hq
    exact ⟨a, b, c⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Cross.makeCrossing

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross
