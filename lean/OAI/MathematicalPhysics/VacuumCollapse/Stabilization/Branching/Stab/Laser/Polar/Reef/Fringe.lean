module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Stress
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# Exterior lifts and the ordinary ticket operations

Take exterior profiles (mean, phase and wave) and lift them through
the corner. We use this for the ordinary tickets and also as an
ingredient in several other steps of the iteration.

* Away from the axis we're prescribing through *all* orders:
  the lifted fields are literally the pure-power fields given by
  the profiles (for small enough b).
* Through the corner we cut off using the fringe. The profiles need
  the correct radial weights: regular mean (with halo correction),
  singular wave like 1/r, phase vanishing like r, *or* if we accept
  a loss of four powers of b and seek only the weaker phase
  normalization (`Fit` with j=0), also an O(1) axial phase shift.
* There's exact agreement in the region where we might need it
  for actual communication with other nodes (`Seen`).

Sections:
1. Base material at a given order.
2. Fringe lifts.
3. Phase pairing on wave supports.
4. Ordinary tickets.
5. The incident material (including stresses).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Cove hiding diamond
open Polar.Stream (darkWave)

variable {p : Pier} {d e : ℝ} {n : ℕ} {D E : Hy Story}

/-! ## Base material -/

def pulse (n : ℕ) (H : Story) : Story := fun b ↦ b^n • H b

def hum (g : ℝ → MeanFn) (φ : ℝ → Phases) : Story := fun b ↦ (g b, φ b, 0)

namespace Pier

/-- Increment of order n, with proper normalization even for n=1. -/
structure Bolt (p : Pier) (d : ℝ) (n : ℕ) (D : Hy Story) : Prop where
  shift : p.Shift d n D
  fit : p.Fit d 2 D

lemma Bolt.zero : p.Bolt d n 0 := ⟨.zero,.zero⟩

lemma Bolt.add (h : p.Bolt d n D) (k : p.Bolt d n E) : p.Bolt d n (D+E) :=
  ⟨h.shift.add k.shift, h.fit.add k.fit⟩

lemma Bolt.weaken (h : p.Bolt d n D) (k : Kind) : p.Fit d (rating k) D :=
  h.fit.weaken (by cases k <;> decide)

lemma Bolt.congr (h : p.Bolt d n D) (e : Ev (D = E)) : p.Bolt d n E :=
  ⟨h.shift.congr e, h.fit.congr e⟩

lemma Reg.pulse (h : p.Reg d D) (n) : p.Shift d n (pulse n D) :=
  h.congr (.of_forall fun _ hb ↦ (inv_smul_smul₀ (pow_ne_zero n hb.1) _).symm)

lemma Reg.hum {g : Hy (ℝ → MeanFn)} {ψ : Hy (ℝ → Phases)}
    (hg : B p.cost p.a d g) (hs : p.Solid d g)
    (hp : ∀ i, B p.cost p.a d (fun b z ↦ ψ b i z / rho b z)) :
    p.Reg d (hum g ψ) :=
  ⟨⟨hg,hp,Reg.zero.wave,Reg.zero.trig⟩,Reg.zero.hush,Reg.zero.silent,hs⟩

lemma wave_bolt (hn : 0 < n) {v : Hy (ℝ → WaveFn)}
    (he : Ev (Function.Even v))
    (hw : ∀ θ : Hy ℝ, B p.cost p.a d (fun b z ↦ rho b z • v b (z,θ)))
    (hm : ∃ m : ℕ, Ev (∀ b, bOK p.a b → ∀ z, Polar.diamond d z →
      Musical m n (fun θ ↦ v b (z,θ))))
    (hh : ∀ z : Hy (V 4), Ev (Polar.diamond d z) → Away z → p.Cold z →
      Ev (∀ b, bOK p.a b → ∀ θ, v b (z,θ) = 0))
    (hq : ∀ (θ : Hy ℝ) (z : Hy (V 4)), Ev (punct d z) → p.Cold z →
      Ev (∀ k, Weak k (fun b ↦ rho b z • v b (z,θ)))) :
    p.Bolt d n (pulse n (fun b ↦ song (v b))) := by
  obtain ⟨m,t⟩ := hm
  have hr : p.Reg d (fun b ↦ song (v b)) :=
    ⟨⟨.zero,Reg.zero.phase,hw,m,
      t.mono fun t b hb z hz ↦ ⟨(t b hb z hz).trig,(t b hb z hz).mean⟩⟩,hh,hq,Reg.zero.solid⟩
  refine ⟨hr.pulse n,?_,?_⟩
  · have l := Reg.tail (hr.pulse n) hn
    exact l.congr (.of_forall fun b _ ↦ by simp [lower,pulse,song,trim])
  · filter_upwards [t,he] with _ t he b hb z hz
    simp [pulse,song,he b]
    intro θ
    rw [(t b hb z hz).parity, smul_smul, ← mul_pow, mul_neg_one]

end Pier

/-! ## Fringe lifts -/

def shade (b : ℝ) (z : V 4) := fringe (frac b z)

lemma shade_neg (b : ℝ) : shade (-b) = shade b := by
  simp [shade,frac,rho,fourth_neg,funext_iff]

lemma shade_ev {z : V 4} (hz : 0 < rz z) :
    ∀ᶠ b in 𝓝[≠] (0:ℝ), shade b z = 1 :=
  ((frac_lim hz).eventually (ge_mem_nhds (show (0:ℝ)<7/10 by norm_num))).mono
    fun _ ↦ fringe_eq_one

lemma shade_ne {z : V 4} {b : ℝ} (hb : b ≠ 0) (hs : shade b z ≠ 0) : 0 < rz z := by
  refine (rz_nonneg z).lt_of_ne fun he ↦ hs (fringe_eq_zero ?_)
  have h : 0 < b^4 := by positivity
  rw [frac, rho, kap, ← he, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq h.le, div_self h.ne']
  norm_num

lemma shade_away (p : Pier) {z : Hy (V 4)} (h : Away (rz z)) :
    Ev (∀ b, bOK p.a b → shade b z = 1) := by
  refine ev_forall.mpr fun b ↦ ev_imp.mpr fun hb ↦ ?_
  have hs : frac b z ≺ 1 := by
    have hb' : Ev (|b| ≤ p.a) := hb.mono fun x ↦ (le_min_iff.mp x.2).1
    have hr : rz z ≲ rho b z := .of_le (.of_forall (rz_nonneg _)) (.of_forall (rz_le_kap ..))
    unfold Away at h
    rw [near_zero_iff] at h
    unfold frac
    ugrow [hb', near_zero_iff.mp p.a_near, hr, h]
  exact ((near_zero_iff.mpr hs).mem (ge_mem_nhds (show (0:ℝ)<7/10 by norm_num))).mono
    fun x ↦ fringe_eq_one x

lemma fringe_ends : ∀ᶠ t in 𝓝 (1:ℝ), fringe t = 0 :=
  (le_mem_nhds (show (4:ℝ)/5 < 1 by norm_num)).mono fun _ ↦ fringe_eq_zero

lemma fringe_good (x) (_ : x ∈ Set.Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ fringe x :=
  fringe_cd.contDiffAt

def OrderForm.state (m : OrderForm) : State := (m.u, m.ψ, 0)

def pressMean (m : OrderForm) (b : ℝ) : MeanFn := fun z ↦ m.g z + shade b z • m.v z

def pressPhase (m : OrderForm) (b : ℝ) : Phases := fun i z ↦ shade b z * m.ψ i z

/-- Lifting an exterior order (no wave). -/
def press (n : ℕ) (m : OrderForm) := pulse n (hum (pressMean m) (pressPhase m))

lemma press_cue (m : OrderForm) (n k) :
    Cue d n k (press n m) m.state := by
  apply Cue.exact_note
  intro z hz
  filter_upwards [shade_ev hz.2] with b h
  simp [press,pulse,hum,pressMean,pressPhase,h,OrderForm.state, OrderForm.u]

lemma press_symm (m : OrderForm) (a) (hn : Even n) : Symmetric a d (press n m) := by
  intro b _ z _
  simp [press,pulse,hum,pressMean,pressPhase,shade_neg,hn.neg_pow]

namespace Pier

variable {P : Hy (ℝ → Prop)} {m : Hy OrderForm}

lemma press_dark (n) (h : Ev (unlit d P m)) : p.Dark d P (press n m) := by
  filter_upwards [h] with _ h b hb z hz t
  simp [press,pulse,hum,pressMean,pressPhase,h.1 z hz t, h.2.1 z hz t]
  intro i
  by_cases e : shade b z = 0
  · simp [e]
  · simp [h.2.2 i z ⟨hz,shade_ne hb.1 e⟩ t]

namespace InOrder

variable {y : Hy SkyFace} (h : p.InOrder d y m)
include h

lemma u : Axis p.cost d m.u := (Axis.of_tame h.clear).add h.halo.axis

lemma axis [Passages] (g : p.Hall d) (i) : Axis p.cost d (m.ψ i) := by
  apply ((Axis.radius.mul (h.phase i)).add
    (Passages.shift i g.core g.range h.face).1).congr
  exact .of_forall fun z hz ↦ by rw [mul_div_cancel₀ _ hz.2.ne', sub_add_cancel]

lemma sketch [Passages] (g : p.Hall d) : Ev (Sketch d m.state) := by
  have hb := (h.axis g .back).smooth
  have ho := (h.axis g .out).smooth
  filter_upwards [h.u.smooth,hb,ho] with _ hg hb ho
  exact ⟨hg,fun z i ↦ by cases i <;> first | exact hb z | exact ho z,
    fun _ _ _ ↦ contDiffAt_const⟩

lemma seen (n) : p.Seen d (press n m) (outerMean n m) where
  mean z hz ha := by
    filter_upwards [h.halo.gone z hz ha] with _ h b _
    simp [press,pulse,hum,pressMean,outerMean,note,OrderForm.u,h]
  wave _ _ _ := .of_forall fun _ _ _ ↦ rfl
  phase z _ ha := by
    filter_upwards [shade_away p ha] with _ t b hb i
    simp [press,pulse,hum,pressPhase,t _ hb,outerMean,note]

lemma pressed : B p.cost p.a d (pressMean m) :=
  (B.of_tame h.clear).add (h.halo.axis.outer fringe_good fringe_ends)

lemma solid : p.Solid d (pressMean m) :=
  (Solid.cart h.clear).add (f := fun _ ↦ m.g) (g := fun b z ↦ shade b z • m.v z)
    (.halo fun z hz ha ↦ (h.halo.gone z hz ha).mono fun e _ _ ↦ by rw [e,smul_zero])

lemma starter [Passages] (g : p.Hall d) : p.Fit d 0 (press 4 m) := by
  have reg : p.Reg d (hum (pressMean m) (fun b ↦ b^4 • pressPhase m b)) := by
    apply Reg.hum h.pressed h.solid
    intro i
    apply (B.fraction.mul ((h.axis g i).outer fringe_good fringe_ends)).congr
    exact .of_forall fun b _ z _ ↦ by simp [pressPhase,shade,frac,div_mul_eq_mul_div]
  have lower : p.Reg d (cut 4 0 1 (press 4 m)) := by
    apply reg.congr
    exact .of_forall fun b hb ↦ by
      simp [cut,lower,press,pulse,hum,inv_smul_smul₀ (pow_ne_zero 4 hb.1)]
  exact ⟨lower.thinner (by decide) le_rfl le_rfl,.of_forall (press_symm _ _ (by decide))⟩

end InOrder

lemma InOrder.free (h : p.InOrder d 0 m) (hn : 2 ≤ n) (he : Even n) :
    p.Bolt d n (press n m) := by
  have reg : p.Reg d (hum (pressMean m) (pressPhase m)) := by
    apply Reg.hum h.pressed h.solid
    intro i
    apply ((h.phase i).outer_weight fringe_good fringe_ends (w := fun r ↦ r)
      (fun _ _ ↦ contDiffAt_id)).congr
    refine .of_forall fun b hb z _ ↦ ?_
    change shade b z * (_ * ((_ - 0)/_)) = _
    rw [sub_zero, pressPhase, mul_div_assoc]
    by_cases e : shade b z = 0
    · simp [e]
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ (shade_ne hb.1 e).ne']
  have lo := reg.pulse n
  exact ⟨lo, .of_reg lo (.of_forall (press_symm _ _ he)) hn hn⟩

/-- Both propagation halves allowed. -/
structure Sound (p : Pier) (d : ℝ) (n : ℕ) (w : Hy WaveFn) : Prop where
  axis (θ : Hy ℝ) : Axis p.cost d (fun z ↦ rz z • w (z,θ))
  musical : ∃ m : ℕ, Ev (∀ z, Polar.diamond d z → Musical m n (fun θ ↦ w (z,θ)))
  hush (z : Hy (V 4)) : Ev (Polar.diamond d z) → p.Cold z → Ev (∀ θ, w (z,θ) = 0)

variable {w v : Hy WaveFn} {i : Half}

lemma Broadcast.sound (h : p.Broadcast i p.cost d n w) : p.Sound d n w where
  axis := h.axis
  musical := by
    obtain ⟨m,t⟩ := h.musical
    use m
    filter_upwards [t,h.vertex] with _ t v z hz
    rcases (rz_nonneg z).eq_or_lt with e|e
    · exact Musical.zero.congr fun θ ↦ (v z hz e.symm θ).symm
    · exact t z ⟨hz,e⟩
  hush z hz hc := by
    by_cases t : Ev (0 < rz z)
    · exact h.support z (hz.and t) (hc t i)
    filter_upwards [h.vertex,hz,ev_not.mpr t] with _ v hz he
    exact v z hz (le_antisymm (not_lt.mp he) (rz_nonneg z))

lemma Sound.add (h : p.Sound d n w) (k : p.Sound d n v) : p.Sound d n (w + v) where
  axis θ := by simpa [smul_add] using (h.axis θ).add (k.axis θ)
  musical := by
    obtain ⟨m,t⟩ := h.musical
    obtain ⟨m',t'⟩ := k.musical
    use max m m'
    filter_upwards [t,t'] with _ t t' z hz
    exact ((t z hz).mono (le_max_left ..)).add ((t' z hz).mono (le_max_right ..))
  hush z hz hc := by
    filter_upwards [h.hush z hz hc,k.hush z hz hc] with _ a b
    simp [a,b]

lemma Sound.sketch (h : p.Sound d n w) : Ev (Sketch d (song w)) := by
  have a : Ev (∀ θ z, punct d z → ContDiffAt ℝ ∞ (fun z ↦ rz z • w (z,θ)) z) :=
    ev_forall.mpr fun θ ↦ (h.axis θ).smooth
  obtain ⟨m,t⟩ := h.musical
  filter_upwards [a,t] with _ a t
  refine ⟨fun _ _ ↦ contDiffAt_const,fun _ _ _ ↦ contDiffAt_const,?_⟩
  intro z θ hz
  refine Trig.contDiffAt_apply (n := m) (u := fun y θ ↦ w (y.1,θ)) ?_ ?_ contDiffAt_snd
  · filter_upwards [(continuous_fst.tendsto (z,θ)).eventually hz.eventually] with _ hy
    exact (t _ hy.1).trig
  · intro r
    refine ContDiffAt.comp (z,θ) (g := fun z ↦ w (z,r)) ?_ contDiffAt_fst
    refine (((contDiffAt_rz hz.2).inv hz.2.ne').smul (a r _ hz)).congr_of_eventuallyEq ?_
    exact hz.eventually.mono fun _ hx ↦ (inv_smul_smul₀ hx.2.ne' _).symm

end Pier

def haloWave (v : WaveFn) (b : ℝ) : WaveFn := fun z ↦ shade b z.1 • v z

/-- Lift an exterior wave. -/
def strike (n : ℕ) (v : WaveFn) := pulse n (fun b ↦ song (haloWave v b))

lemma strike_cue (v : WaveFn) (n k) : Cue d n k (strike n v) (song v) := by
  apply Cue.exact_note
  intro z hz
  filter_upwards [shade_ev hz.2] with b h
  simp [strike,pulse,song,haloWave,h]

namespace Pier

variable {w : Hy WaveFn}

lemma strike_dark {P : Hy (ℝ → Prop)} (n) (h : Ev (darkWave d P w)) :
    p.Dark d P (strike n w) := by
  filter_upwards [h] with _ h b hb z hz t
  simp [strike,pulse,song,haloWave]
  by_cases e : shade b z = 0
  · simp [e]
  · simp [h z ⟨hz,shade_ne hb.1 e⟩ t]

lemma Sound.strikes (h : p.Sound d n w) (hn : 0 < n) : p.Bolt d n (strike n w) := by
  apply wave_bolt hn
  · exact .of_forall fun b ↦ funext fun z ↦ by simp [haloWave,shade_neg]
  · intro θ
    apply ((h.axis θ).outer_weight fringe_good fringe_ends
      (w := fun r ↦ r⁻¹) (fun _ h ↦ contDiffAt_id.inv h.ne')).congr
    refine .of_forall fun b hb z _ ↦ ?_
    rw [haloWave, smul_comm (rho b z), inv_div]
    change shade b z • _ = _
    by_cases e : shade b z = 0
    · simp [e]
    rw [smul_smul (_ / _), div_mul_cancel₀ _ (shade_ne hb.1 e).ne']
  · exact h.musical.imp fun _ t ↦ t.mono fun t b _ z hz ↦
      (t z hz).const_smul (shade b z)
  · exact fun z hz _ hc ↦ (h.hush z hz hc).mono fun t ↦ by simp [haloWave,t]
  · exact fun θ z hz hc ↦ (h.hush z (hz.mono fun a ↦ a.1) hc).mono fun t _ ↦ by
      simp only [haloWave,t,smul_zero]
      exact Weak.zero

lemma Sound.seen (h : p.Sound d n w) (g : p.Hall d) :
    p.Seen d (strike n w) (note n (song w)) where
  mean _ _ _ := .of_forall fun _ _ ↦ rfl
  phase _ _ _ := .of_forall fun _ _ _ ↦ rfl
  wave z hz ha := by
    by_cases r : Near (𝓝 0) (rz z)
    · filter_upwards [h.hush z hz (g.cold_near_axis hz ha r)] with _ t
      simp [strike,pulse,note,song,haloWave,t]
    · filter_upwards [shade_away p r] with _ t b hb
      simp [strike,pulse,note,song,haloWave,t _ hb]

end Pier

/-! ## Branch localization

Punctured z. A branch wave doesn't merely vanish off a generous
aiming cone: its fast jet vanishes. The *full blend at b=0* has the
correct phase wherever that jet might not vanish. A consequence is
the `handoff` identity, covering transport and even quadratic stress.
-/

namespace Cove

variable (c : Cove)

/-- Fast jet of wave at punctured point. -/
abbrev pulseJet (v : WaveFn) (z : V 4) (θ : ℝ) :=
  jFast (c.waveE v) (c.chart z,θ)

/-- Reserved for a single phase half. -/
def Solo (c : Cove) (d : ℝ) (i : Half) (w : WaveFn) :=
  ∀ z, punct d z → aim i (sp z) ≤ 1/2 → ∀ θ, c.waveE w =ᶠ[𝓝 (c.chart z,θ)] 0

variable {c} {z : V 4} {i : Half}

lemma back_or_out (z) : aim .back (sp z) ≤ 1/2 ∨ aim .out (sp z) ≤ 1/2 := by
  rw [aim_out,aim_back]
  grind

lemma Shell.on_course (g : c.Shell d) (hz : punct d z) (h : 1/2 < aim i (sp z)) :
    c.phase 0 0 =ᶠ[𝓝 (c.chart z)] c.φ i := by
  have ha := (aim_cd i (rad_pos_iff.mp hz.2)).continuousAt.comp continuous_sp.continuousAt
  filter_upwards [(g.core.lim (g.dia hz.1)).eventually (ha.eventually (lt_mem_nhds h))]
    with x hx
  have q : 1/4 ≤ aim i (sp (c.toChart x)) := le_of_lt (lt_trans (by norm_num) hx)
  have r : frac 0 (c.toChart x) ≤ 7/10 := by norm_num [frac]
  simp [phase, blend_eq r q, offset, fringe_eq_one r]

variable {u v : WaveFn}

lemma Solo.zero (h : c.Solo d i u) (hz : punct d z) (a : aim i (sp z) ≤ 1/2) (θ) :
    c.pulseJet u z θ = 0 :=
  (jFast_congr (h z hz a θ)).trans (jFast_zero _)

lemma Solo.quiet (h : c.Solo d i u) (hz : punct d z) (a : aim i (sp z) ≤ 1/2)
    (v : WaveFn) (θ) : c.pulseJet (u+v) z θ = c.pulseJet v z θ := by
  apply jFast_congr
  rw [map_add]
  filter_upwards [h z hz a θ] with x e
  rw [Pi.add_apply, e, Pi.zero_apply, zero_add]

variable {E' : Type*} [AddMonoid E'] (F : Cov → Fast (Ten ℝ) → E')

lemma crossover (h : c.Solo d i u) (g : c.Shell d) (hz : punct d z)
    (f : ∀ ξ, F ξ 0 = 0) (θ) :
    F (jCov (c.phase 0 0) (c.chart z)) (c.pulseJet u z θ) =
    F (jCov (c.φ i) (c.chart z)) (c.pulseJet u z θ) := by
  rcases le_or_gt (aim i (sp z)) (1/2) with a|a
  · rw [h.zero hz a,f,f]
  · rw [jCov_congr (g.on_course hz a)]

lemma handoff (hu : c.Solo d .back u) (hv : c.Solo d .out v)
    (g : c.Shell d) (hz : punct d z) (f : ∀ ξ, F ξ 0 = 0) (θ) :
    F (jCov (c.phase 0 0) (c.chart z)) (c.pulseJet (u+v) z θ) =
    F (jCov (c.φ .back) (c.chart z)) (c.pulseJet u z θ) +
      F (jCov (c.φ .out) (c.chart z)) (c.pulseJet v z θ) := by
  rcases back_or_out z with a|a
  · rw [hu.zero hz a,f,zero_add,hu.quiet hz a,crossover F hv g hz f]
  · rw [hv.zero hz a,f,add_zero,add_comm u,hv.quiet hz a,crossover F hu g hz f]

private def pullTransport (c : Cove) (z : V 4) (ξ : Cov) (v : Fast (Ten ℝ)) :=
  (c.lc (c.chart z)).transport ξ v.2.1

private lemma pull_nil (ξ) : pullTransport c z ξ 0 = 0 :=
  map_zero ((c.lc (c.chart z)).transportL ξ)

lemma crossoverWave (h : c.Solo d i u) (g : c.Shell d) (hz : punct d z) (θ) :
    c.W (c.phase 0 0) (c.voice u) (c.chart z, θ) = c.waveOp i u z θ :=
  crossover (pullTransport c z) h g hz pull_nil θ

lemma handoffWave (hu : c.Solo d .back u) (hv : c.Solo d .out v)
    (g : c.Shell d) (hz : punct d z) (θ) :
    c.W (c.phase 0 0) (c.voice (u+v)) (c.chart z, θ) =
      c.waveOp .back u z θ + c.waveOp .out v z θ :=
  handoff (pullTransport c z) hu hv g hz pull_nil θ

end Cove

namespace Pier

lemma Broadcast.solo {w : Hy WaveFn} {i : Half} {β}
    (h : p.Broadcast i β d n w) (g : p.Hall d) : Ev (p.c.Solo d i w) := by
  have a : Ev (∀ z, punct d z → aim i (sp z) ≤ 0.98 → ∀ θ, w (z,θ) = 0) := by
    refine ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦ ev_imp.mpr fun t ↦
      h.support z hz fun atZ ↦ ?_
    obtain ⟨_,x,y⟩ := (t.and (g.core.active_north g.range hz atZ)).exists_point
    exact (not_lt.mpr x) y
  filter_upwards [a,g.shell] with _ a g z hz ha θ
  have lim := g.core.lim (g.dia hz.1)
  have l := lim.comp (continuous_fst.tendsto (p.c.chart z, θ))
  have ca := (aim_cd i (rad_pos_iff.mp hz.2)).continuousAt.comp continuous_sp.continuousAt
  filter_upwards [l.eventually hz.eventually,
    l.eventually (ca.eventually (ge_mem_nhds (lt_of_le_of_lt ha (by norm_num : (1:ℝ)/2 < 0.98))))]
    with y hy ha
  exact a _ hy ha _

end Pier

/-! ## Tickets -/

lemma OrderSlip.spent {R : Res} (s : OrderSlip d n .a R) {z} (hz : punct d z) :
    Slack (loosen n .a) (fun θ ↦ -charge R z + R.2 (z,θ)) where
  continuous := continuous_const.add (s.continuous z hz)
  mean := by
    rw [circleMean_add continuous_const (s.continuous z hz), circleMean_const]
    exact neg_add_cancel _
  vanishes t θ := by
    have hn : n = 2 := by_contra fun h ↦ t ⟨rfl,h⟩
    rw [s.low hn z hz,neg_add_cancel]

namespace Cove

variable (c : Cove)

lemma W_zero (φ z) : c.W φ 0 z = 0 := by
  rw [W, jFast_zero]
  exact map_zero ((c.lc z.1).transportL (jCov φ z.1))

lemma emanate_order (m : OrderForm) (z θ) :
    (c.emanate m.state).2 (z,θ) = c.bar m.u z := by
  change c.bar m.u z + c.W _ 0 _ = _
  rw [W_zero,add_zero]

lemma mean_zero (x) : c.mean 0 x = 0 := by
  rw [mean, jet_zero]
  exact map_zero (LC.residL _ _ (c.lc x))

lemma emanate_song (v : WaveFn) :
    c.emanate (song v) =
      (0, fun (z,θ) ↦ c.W (c.phase 0 0) (c.voice v) (c.chart z,θ)) := by
  refine Prod.ext (funext fun i ↦ funext fun z ↦ ?_) (funext fun ⟨z,θ⟩ ↦ ?_)
  · change c.D _ 0 _ + c.h _ 0 _ = 0
    have e : grad 0 (c.chart z) = 0 := congrArg Prod.fst (jCov_zero _)
    rw [D, e, dotProduct_zero, neg_zero, zero_add, c.h_vanish _ _ _ rfl]
  · change c.mean 0 _ + _ = c.W _ _ _
    rw [mean_zero,zero_add]

lemma Unison.fade {c : Cove} {r : ℝ → Res} {w : WaveFn} (h : c.Unison d w)
    (im : Image d .ext n r (fun _ ↦ c.emanate (song w))) : At d .ext (n+1) r := by
  rw [c.emanate_song] at im
  exact (Hit.full (S := 0) (P := False) im.eik
    (fun z θ hz ↦ (Hit.wave im z θ hz).congr' (fun _ ↦ rfl) fun _ ↦ h z hz θ)).next

end Cove

namespace Pier

variable [Reduced.ReducedAPI] {X : Hy Story} {k : Kind} {R : Hy Res}

lemma Reg.swing (v : p.Reg d D) (g : p.Hall d) (x : p.Fit d 2 X)
    {u : Hy State} (q : Ev (Cue d n (n+1) D u)) (s : Ev (Sketch d u)) :
    Ev (Image d .ext n (p.c.dResidual 0 X D) (fun _ ↦ p.c.emanate u)) := by
  filter_upwards [x.reg.turnout g,v.turnout g,g.shell,x.first.drop,q,s] with _ x v g a q s
  exact x.swing g a v q s

lemma Bolt.ticket (v : p.Bolt d n D) (g : p.Hall d) (x : p.Fit d 2 X)
    (f : Ev (Faint d 3 D)) {s}
    (y : Ev (Hit d .ext (loosen n s) n (p.c.dResidual 0 X D) (fun _ ↦ -R))) :
    p.Ticket d k n s X R D := by
  refine ⟨v.weaken k,fun _ ↦ v.shift,f,?_⟩
  filter_upwards [Reg.runs g v.shift,x.first.runs g,g.shell,y] with _ v x g y
  exact ⟨v.soft,y,x.variation g v _,False.elim⟩

lemma InOrder.swing [Passages] (g : p.Hall d) (x : p.Fit d 2 X)
    {y : Hy SkyFace} {m : Hy OrderForm} (h : p.InOrder d y m)
    (v : p.Reg d (press n m)) :
    Ev (Image d .ext n (p.c.dResidual 0 X (press n m)) (fun _ ↦ p.c.emanate m.state)) :=
  v.swing g x (.of_forall (press_cue ..)) (h.sketch g)

omit [Reduced.ReducedAPI] in
lemma press_faint (n) (m : OrderForm) : Faint d 3 (press n m) :=
  fun _ _ _ ↦ by simp [press,pulse,hum]; exact Weak.zero

/-- Stage A ticket on a regular (no phase launch) order. -/
lemma free_ticket [Passages] {m : Hy OrderForm}
    (g : p.Hall d) (x : p.Fit d 2 X) (hn : 2 ≤ n) (he : Even n)
    (hs : Ev (OrderSlip d n .a R)) (h : p.InOrder d 0 m)
    (hp : Ev (p.c.ClearsPhase d R m)) (hm : Ev (p.c.ClearsMean d R m)) :
    p.Ticket d k n .a X R (press n m) ∧ p.Seen d (press n m) (outerMean n m) ∧
    ∀ P : Hy (ℝ → Prop), Ev (unlit d P m) → p.Dark d P (press n m) := by
  have v := h.free hn he
  refine ⟨v.ticket g x (.of_forall (press_faint _ _)) ?_,h.seen n,fun _ ↦ press_dark n⟩
  filter_upwards [h.swing g x v.fit.reg,hs,hp,hm] with _ a hs hp hm
  refine Image.cover a (fun z hz i _ ↦ hp i z hz) (fun z hz _ ↦ ?_)
  simpa only [emanate_order,hm z hz] using hs.spent hz

def throwSong (n : ℕ) (w : Half → WaveFn) : Story :=
  strike n (w .back + w .out)

/-- Stage B ticket from two solving waves. -/
lemma driven_ticket {w : Hy (Half → WaveFn)}
    (g : p.Hall d) (x : p.Fit d 2 X) (hn : 3 ≤ n)
    (hs : Ev (OrderSlip d n .b R))
    (hw : ∀ i, p.Broadcast i p.cost d n (w i)) (hc : Ev (p.c.ClearsWave d R w)) :
    p.Ticket d k n .b X R (throwSong n w) ∧
    p.Seen d (throwSong n w) (bothWaves n w) ∧
    ∀ P : Hy (ℝ → Prop), Ev (∀ i, darkWave d P (w i)) → p.Dark d P (throwSong n w) := by
  have h := (hw .back).sound.add (hw .out).sound
  have v := h.strikes (by omega)
  refine ⟨v.ticket g x ((Reg.drop v.shift).mono fun a ↦ (a.down hn).faint) ?_, h.seen g, ?_⟩
  · have a := v.fit.reg.swing g x (n := n) (.of_forall (strike_cue ..)) h.sketch
    filter_upwards [a, g.shell, (hw .back).solo g, (hw .out).solo g, hs, hc]
      with _ a g hb ho hs hc
    rw [emanate_song] at a
    refine Image.cover a (fun z hz i _ ↦ ?_) (fun z hz _ ↦ ?_)
    · rw [(hs.second rfl z hz).2,neg_zero]; rfl
    · convert (Slack.zero (P := loosen n .b)) using 1
      funext θ
      dsimp only
      rw [handoffWave hb ho g hz, hc _ z hz, hc _ z hz, hs.split z hz,
        (hs.second rfl z hz).1]
      abel
  · exact fun _ t ↦ strike_dark _ <| t.mono fun a z hz t ↦ by simp [a _ z hz t]

end Pier

/-! ## The incident material

Each stream is an exterior wave, homogeneous on its phase. By
localization it's homogeneous even using the actual leading phase
in the interior. The same trick computes the quadratic charge and a
cross effect to be used in pinned tickets.
-/

namespace Cove

variable {c : Cove} {z : V 4}

structure Packet (c : Cove) (d : ℝ) (w : WaveFn) : Prop where
  unison : c.Unison d w
  sketch : Sketch d (song w)
  periodic (z : V 4) : punct d z → Function.Periodic (fun θ ↦ w (z,θ)) (2 * Real.pi)

/-- Launch material per branch of a dawn seed. -/
structure Pure (c : Cove) (d : ℝ) (i : Half) (w : WaveFn) : Prop
    extends c.Packet d w where
  solo : c.Solo d i w
  music (z : V 4) : punct d z → Musical 1 1 (fun θ ↦ w (z,θ))
  pol (z : V 4) : punct d z →
    circular (c.base (c.chart z)) (grad (c.φ i) (c.chart z)) (firstHarmonic w z)

/-- Complete dawn seed. -/
structure Starts (c : Cove) (d : ℝ) (A : DomeAmp) : Prop
    extends c.Packet d (c.dawn A) where
  pure (i) : c.Pure d i (c.flash i A)

variable {w v : WaveFn}

lemma Packet.mono (h : c.Packet d w) (he : e ≤ d) : c.Packet e w where
  unison z hz := h.unison z (hz.mono he)
  sketch := ⟨fun z hz ↦ h.sketch.slow z (hz.mono he),
    fun z i hz ↦ h.sketch.phase z i (hz.mono he),
    fun z θ hz ↦ h.sketch.wave z θ (hz.mono he)⟩
  periodic z hz := h.periodic z (hz.mono he)

section
variable {i : Half} (g : c.Shell d) (hz : punct d z)
include g hz

lemma Shell.good : Reduced.Good (c.base (c.chart z)) := g.core.base_good (g.zone hz.1)

lemma Shell.char (i) :
    quadChar (Reduced.body (c.base (c.chart z))) (grad (c.φ i) (c.chart z)) = 0 :=
  (eik_zero_iff (g.good hz)).mp (g.fork_null hz i)

lemma Shell.to_wave (w : WaveFn) :
    (fun θ ↦ c.waveE w (c.chart z,θ)) = fun θ ↦ w (z,θ) := by
  funext θ
  change w (c.toChart _,θ) = _
  rw [g.left hz.1]

lemma Packet.cd (h : c.Packet d w) (θ) : ContDiffAt ℝ ∞ (c.waveE w) (c.chart z,θ) :=
  (h.sketch.smooth g hz).wave θ

lemma Packet.jet (h : c.Packet d w) : Continuous (c.pulseJet w z) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  exact (reads_jFast.cd (m := ∞)
    ((h.cd g hz θ).of_le (by decide))).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)

lemma Pure.seed (h : c.Pure d i w) (θ) :
    c.waveE w (c.chart z,θ) = carrier 1 (firstHarmonic w z) θ := by
  have m := h.music z hz
  refine (congrFun (g.to_wave hz w) θ).trans ?_
  simpa only [firstHarmonic, show Finset.Ioc (0:ℤ) (1:ℕ) = {1} by decide, Finset.sum_singleton] using
    (m.trig.sum_carrier m.mean θ).symm

variable [Reduced.ReducedAPI]

lemma Pure.square (h : c.Pure d i w) (θ) :
    Reduced.qform.fastQuad (c.param (c.chart z), c.base (c.chart z))
      (grad (c.φ i) (c.chart z)) (c.pulseJet w z θ) =
    (-1/2 : ℝ) • c.crossCost i w w z := by
  refine (wave_fastQuad (g.good hz) (g.char hz _) _ (h.pol z hz) (h.seed g hz) _
    ((h.toPacket.cd g hz θ).differentiableAt (by decide))).trans ?_
  rw [crossCost]
  rw [smul_smul, show ∀ r : ℝ, -r / 2 = -1 / 2 * r from fun _ ↦ by ring]

lemma Pure.cross (h : c.Pure d i w) (hv : c.Packet d v)
    (l : lorOK (c.base (c.chart z)) (grad (c.φ i) (c.chart z)) (firstHarmonic v z)) :
    circleMean (fun θ ↦ Reduced.qform.cross (c.param (c.chart z), c.base (c.chart z))
      (grad (c.φ i) (c.chart z)) (c.pulseJet w z θ) (c.pulseJet v z θ)) =
      -c.crossCost i w v z := by
  have e : firstHarmonic (c.waveE v) (c.chart z) = firstHarmonic v z :=
    congrArg (harmon 1) (g.to_wave hz v)
  refine (wave_cross (g.good hz) (g.char hz _) _ (h.pol z hz).1 (h.seed g hz)
    (e.symm ▸ l) (fun θ ↦ (h.toPacket.cd g hz θ).of_le (by decide))
    (fun θ ↦ (hv.cd g hz θ).of_le (by decide)) ?_).trans ?_
  · rw [g.to_wave hz]; exact hv.periodic z hz
  · rw [e,neg_smul]; rfl

variable {A : DomeAmp}

lemma Starts.pair (h : c.Starts d A) (θ) :
    (c.duoResult (c.dawn A)).2 (z,θ) = c.pairCharge .nonlinear A z := by
  refine (handoff (fun ξ ↦ Reduced.qform.fastQuad (_, _) ξ.1)
    (h.pure .back).solo (h.pure .out).solo g hz ?_ θ).trans ?_
  · intro ξ
    rw [QForm.fastQuad_eq, map_zero]
  · exact ((congrArg₂ (· + ·) ((h.pure .back).square g hz θ)
      ((h.pure .out).square g hz θ))).trans (smul_add ..).symm

lemma Starts.feedback (h : c.Starts d A) (hv : c.Packet d v) (so : c.Solo d .out v)
    (l : lorOK (c.base (c.chart z)) (grad (c.φ .out) (c.chart z)) (firstHarmonic v z)) :
    Continuous (fun θ ↦ (c.voltaResult (c.dawn A) v).2 (z,θ)) ∧
    charge (c.voltaResult (c.dawn A) v) z = -c.crossCost .out (c.flash .out A) v z := by
  let q := (c.param (c.chart z), c.base (c.chart z))
  let k (φ : PhaseFn) := grad φ (c.chart z)
  refine ⟨((Reduced.qform.cross q (k (c.phase 0 0))).continuous.comp
    (h.toPacket.jet g hz)).clm_apply (hv.jet g hz), ?_⟩
  refine Eq.trans ?_ ((h.pure .out).cross g hz hv l)
  apply congrArg circleMean
  funext θ
  change Reduced.qform.cross _ _ (c.pulseJet (c.flash .back A + c.flash .out A) z θ)
    (c.pulseJet v z θ) = _
  rcases back_or_out z with a|a
  · rw [(h.pure .back).solo.quiet hz a]
    exact crossover (fun ξ ↦ Reduced.qform.cross q ξ.1 _) so g hz (fun _ ↦ map_zero _) θ
  · rw [so.zero hz a,map_zero,map_zero]

end

lemma dResidual_force (f : MeanFn) (X H : Story) :
    c.dResidual f X H = c.dResidual 0 X H + c.dResidual f X 0 := by
  funext b
  refine Prod.ext (funext fun i ↦ funext fun z ↦ ?_) (funext fun ⟨z,θ⟩ ↦ ?_)
  · simp only [Pi.add_apply,Prod.fst_add,dResidual_eik_zero,add_zero]; rfl
  · simp only [Pi.add_apply,Prod.snd_add,dResidual_wave_zero]
    simp [dResidual,dError,sub_eq_add_neg]

lemma Unison.zero : c.Unison d 0 := fun _ _ _ ↦ c.W_zero ..

end Cove

namespace Pier

variable {i : Half} {w : Hy WaveFn} {b : Hy Screen} {A : Hy DomeAmp} {H : Hy Story}

lemma Sound.packet (h : p.Sound d n w) (u : Ev (p.c.Unison d w)) :
    Ev (p.c.Packet d w) := by
  obtain ⟨_,t⟩ := h.musical
  filter_upwards [u,h.sketch,t] with _ u s t
  exact ⟨u,s,fun z hz ↦ (t z hz.1).trig.periodic⟩

lemma Streams.packet (h : p.Streams i p.cost d n b w) (g : p.Hall d) :
    Ev (p.c.Packet d w) := by
  apply h.regular.sound.packet
  filter_upwards [h.regular.solo g,g.shell,h.homogeneous] with _ so g t z hz θ
  rw [crossoverWave so g hz, t z hz]

section

variable [Transit] (h : p.Rune p.cost d A) (g : p.Hall d)
include h g

lemma Rune.flash (i) :
    p.Streams i p.cost d 1 (sun i A) (p.c.flash i A) :=
  Transit.homogeneous i g.core g.range (h.screen i)

lemma Rune.dawn : p.Sound d 1 (p.c.dawn A) :=
  (h.flash g .back).regular.sound.add (h.flash g .out).regular.sound

lemma Rune.starts : Ev (p.c.Starts d A) := by
  have a (i) : Ev (p.c.Pure d i (p.c.flash i A)) := by
    filter_upwards [(h.flash g i).packet g,(h.flash g i).regular.solo g,h.pure i]
      with _ b so h
    exact ⟨b,so,fun z hz ↦ (h z hz).1,fun z hz ↦ (h z hz).2⟩
  have u : Ev (p.c.Unison d (p.c.dawn A)) := by
    filter_upwards [g.shell,a .back,a .out,(h.flash g .back).homogeneous,(h.flash g .out).homogeneous]
      with _ g hb ho eb eo z hz θ
    exact (handoffWave hb.solo ho.solo g hz θ).trans (by rw [eb z hz,eo z hz,zero_add])
  filter_upwards [(h.dawn g).packet u,a .back,a .out] with _ b hb ho
  refine ⟨b,?_⟩
  rintro (_|_) <;> assumption

end

lemma Built.cue (h : p.Built d n A H) :
    Ev (Cue d 1 2 H (song (p.c.dawn A))) := by
  filter_upwards [h.luster,h.fit.trimmed.folded] with _ t f
  have q := f.drop.scale (.mon 2)
  refine ⟨fun z hz ↦ (q.slow z hz).congr ?_,fun z i hz ↦ (q.phase z i hz).congr ?_,
    fun z θ hz ↦ (t z hz θ).mono (by decide)⟩ <;>
    filter_upwards [self_mem_nhdsWithin] with b hb <;>
    simp [trim,lower,note,song,rating,smul_inv_smul₀ (pow_ne_zero 2 hb)]

/-- Identification of the bill at the low row. -/
lemma Run.pair [Transit] [Reduced.ReducedAPI] {k : Kind} {f : Hy MeanFn} {bg : Hy Story}
    (h : p.Run d k 2 .a A f bg H) (g : p.Hall d) :
    Ev (Image d .ext 2 (p.c.active k f bg H)
      (fun _ ↦ (0, fun (z,_) ↦ p.c.pairCharge k A z))) := by
  by_cases hk : k = .nonlinear
  · subst k
    filter_upwards [h.rune.starts g, h.fit.reg.turnout g, g.shell, h.armor rfl rfl]
      with _ s t g q
    have a := t.duet g q s.sketch s.unison
    refine .full a.eik (fun z θ hz ↦ ?_)
    exact (Hit.wave a z θ hz).congr' (fun _ ↦ rfl) fun _ ↦ s.pair g hz θ
  · have x : Ev (∀ z, Polar.diamond d z → ContinuousAt (f ∘ p.c.chart) z) :=
      ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦
        (h.force hk z hz).sm.mono fun a ↦ a.continuousAt
    have q : Ev (Cue d 2 3 H (song 0)) := by
      simpa only [early, ite_eq_right hk, Cue, song_zero, note_zero] using h.armor rfl rfl
    have s : Sketch d (song 0) := ⟨fun _ _ ↦ contDiffAt_const,
      fun _ _ _ ↦ contDiffAt_const,fun _ _ _ ↦ contDiffAt_const⟩
    filter_upwards [h.fit.reg.swing g (h.backdrop hk) q (.of_forall s), x] with _ a x
    rw [active, ite_eq_right hk, dResidual_force]
    simp only [pairCharge, ite_eq_right hk]
    exact Hit.through ((Unison.zero.fade a).add (((initial x _).down (by decide : 3 ≤ 4)) _))

end Pier

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef
