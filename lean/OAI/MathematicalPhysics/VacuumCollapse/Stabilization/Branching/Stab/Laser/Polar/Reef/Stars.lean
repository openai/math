module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Vigil
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# Stars: low-order evaluation

We evaluate histories at the actual parameter using information on both faces.
Estimates are jet estimates with spatial scaling; Glint, in particular,
measures the wave *as a function of angle* and zooms in on both the
leading oscillation and opposite-parity components. Far off the
propagation directions we get arbitrary powers of relative wavelength.

This completes also the proof of Loom; see end of file.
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

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {β : Budget} {n : ℕ} {p : Pier} {z : Hy (V 4)} {θ : Hy ℝ} {d : ℝ}

/-- Reconstruct from samples based at the present angle, which need not be limited. -/
lemma acoustic {x : Hy E} {f : Hy (E × ℝ → F)} {s : Hy ℝ}
    (t : Ev (∀ᶠ y in 𝓝 x, Trig n (fun u ↦ f (y,u))))
    (h : ∀ u : Hy ℝ, SmoothJetAt β s (fun y ↦ f (y,u)) x) :
    SmoothJetAt β s f (x,θ) := by
  have c := JAt.id_center (β := β) (s := True) (x := (x,θ))
  let v : Hy (Trig.Index n → E × ℝ → F) :=
    fun i w ↦ Trig.wt i (w.2-θ) • f (w.1,Trig.node i+θ)
  have j (i : Trig.Index n) : SmoothJetAt β s (v i) (x,θ) := by
    have w : TameAt β (Trig.wt i) (θ-θ) :=
      JAt.of_near (.of_forall fun _ ↦ (Trig.trig_wt i).contDiff.contDiffAt)
        (by simpa using Near.const (0:ℝ))
    exact ((c.snd.comp_left w).smul
      (JAt.comp_centered (f := Prod.fst) (h (Trig.node i+θ)) c.fst)).mono (by simp; exact .rfl)
  refine (JAt.sum (fun i (_ : i ∈ Finset.univ) ↦ j i)).congr ?_
  filter_upwards [t] with _ t
  filter_upwards [(continuous_fst.tendsto (x,θ)).eventually t] with w hw
  symm
  simpa [v] using (hw.shift θ).reconstruct (w.2-θ)

lemma scaled_lim {b : ℝ} (hb : b ≠ 0) (z) :
    Tendsto (sh (rho b z)) (𝓝 (Polar.base b z)) (𝓝 z) := by
  have h : Continuous (sh (rho b z)) := (shCLM (rho b z)).continuous
  simpa [sh_base hb] using h.tendsto (Polar.base b z)

namespace Pier

def Music {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : Hy (V 4)) (f : Hy (V 4 × ℝ → E)) :=
  ∃ n : ℕ, Ev (∀ᶠ y in 𝓝 z, Trig n (fun θ ↦ f (y,θ)))

lemma Music.angle {f : Hy (V 4 × ℝ → E)} (t : Music z f) {s : Hy ℝ}
    (h : ∀ u : Hy ℝ, p.Con z s (fun y ↦ f (y,u))) : p.Angle z θ s f := by
  obtain ⟨n,t⟩ := t
  refine acoustic (n := n) ?_ h
  filter_upwards [p.a_ok,t] with _ hb t using (scaled_lim hb.1 z).eventually t

namespace Con

variable {s t : Hy ℝ} {f k : Hy (V 4 → E)}

lemma of_B {u : Hy (ℝ → V 4 → E)} (h : B p.cost p.a d u)
    (hz : Ev (Polar.diamond d z)) : p.Con z 1 (u p.a) := h.eval p.a_ok hz p.log_a

lemma weaken (h : p.Con z s f) (a : s ≲[p.cost] t) : p.Con z t f := h.mono a

lemma plus (h : p.Con z s f) (k' : p.Con z s k) :
    p.Con z s (fun y ↦ f y + k y) := h.add k'

lemma germ (h : p.Con z s f) (e : Ev (f =ᶠ[𝓝 z] k)) : p.Con z s k := by
  apply JAt.congr h
  filter_upwards [p.a_ok,e] with _ hb e using (scaled_lim hb.1 z).eventually e.symm

lemma scale {c : Hy (V 4 → ℝ)} (hc : p.Con z t c) (hf : p.Con z s f) :
    p.Con z (t*s) (fun y ↦ c y • f y) := JAt.smul hc hf

lemma number (x : Hy ℝ) : p.Con z x (fun _ ↦ x) :=
  JAt.const (by simp; ugrow [])

lemma radius (p : Pier) (hz : Ev (Polar.diamond d z)) :
    p.Con z (rho p.a z) (rho p.a) := by
  have h := round_jet (g := fun q ↦ kap q.2.1 q.2.2.1)
    ((p.a_ok.and hz).mono fun h ↦ box_one (bDom_canon h.1 h.2))
    (fun q _ k ↦ (contDiffAt_kap k).fun_comp (f := roundQ) q roundQ_cd.contDiffAt)
  have w : TameAt p.cost (kap (frac p.a z)) (Polar.base p.a z) := by
    refine JAt.comp_centered (f := fun y ↦ (rho p.a z, frac p.a z, y, p.a))
      (h.mono_budget (Budget.base_le _)) ?_
    simp only [Prod.mk_sub_mk,sub_self]
    exact JAt.zero.prodMk (JAt.zero.prodMk (JAt.id_center.prodMk .zero))
  refine ((JAt.mul (number (p:=p) (z:=z) (rho p.a z)) w).mono (by simp; exact .rfl)).congr ?_
  filter_upwards [p.a_ok] with _ hb using
    .of_forall (rho_sh (rho_pos hb.1 z).le (rho_mul_frac hb.1 z))

lemma inv_radius (p : Pier) (hz : Ev (Polar.diamond d z)) :
    p.Con z (rho p.a z)⁻¹ (fun y ↦ (rho p.a y)⁻¹) :=
  JAt.inv (radius p hz) (p.a_ok.mono fun hb ↦ norm_ne_zero_iff.mpr (rho_pos hb.1 _).ne')
    (.of_abs_le (p.a_ok.mono fun hb ↦ by rw [sh_base hb.1]; simp))

lemma fraction (p : Pier) (hz : Ev (Polar.diamond d z)) :
    p.Con z (frac p.a z) (frac p.a) := by
  simp only [frac, div_eq_mul_inv]
  exact JAt.mul (number _) (inv_radius p hz)

lemma raise (hz : Ev (Polar.diamond d z))
    (h : p.Con z s (fun y ↦ rho p.a y • (p.a^n)⁻¹ • f y)) :
    p.Con z (p.a^n / rho p.a z * s) f := by
  simp only [div_eq_mul_inv,mul_assoc]
  apply ((number _).scale ((inv_radius p hz).scale h)).germ
  filter_upwards [p.a_ok] with _ hb
  exact .of_forall fun y ↦ by simp only [inv_smul_smul₀ (rho_pos hb.1 y).ne',
    smul_inv_smul₀ (pow_ne_zero _ hb.1)]

end Con

/-! ## Stamping and basic jets -/

variable {H : Hy Story}

lemma Reg.music (h : p.Reg d H) (hz : Ev (Polar.diamond d z)) : Music z (H p.a).2.2 := by
  obtain ⟨n,t⟩ := h.trig
  exact ⟨n,(t.and (p.a_ok.and hz)).mono fun ⟨t,b,hz⟩ ↦ hz.eventually.mono fun _ h ↦ (t _ b _ h).1⟩

structure Mark (p : Pier) (d : ℝ) (i j k : ℕ) (u : Hy State) : Prop where
  mean (z : Hy (V 4)) : Ev (Polar.diamond d z) → p.Con z (p.a^i) u.1
  phase (h : Half) (z : Hy (V 4)) : Ev (Polar.diamond d z) →
    p.Con z (p.a^j * rho p.a z) (u.2.1 h)
  wave (z : Hy (V 4)) (θ : Hy ℝ) : Ev (Polar.diamond d z) →
    p.Angle z θ (p.a^k / rho p.a z) u.2.2

lemma mark {i j k : ℕ} (h : p.Reg d (cut i j k H)) :
    p.Mark d i j k (H p.a) where
  mean z hz := by
    conv => arg 3; ext; rw [← mul_one (p.a^i)]
    apply ((Con.number _).scale (Con.of_B h.mean hz)).germ
    exact p.a_ok.mono fun b ↦ .of_forall fun _ ↦ smul_inv_smul₀ (pow_ne_zero _ b.1) _
  phase l z hz := by
    conv => arg 3; ext; rw [← mul_one (rho p.a z)]
    apply ((Con.number _).scale ((Con.radius p hz).scale (Con.of_B (h.phase l) hz))).germ
    exact p.a_ok.mono fun b ↦ .of_forall fun y ↦ by
      dsimp only
      rw [smul_eq_mul (rho p.a y),mul_div_cancel₀ _ (rho_pos b.1 y).ne']
      exact smul_inv_smul₀ (pow_ne_zero _ b.1) _
  wave z θ hz := by
    have v : p.Reg d H := Reg.unweight (n:=0) (h.thinner (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    conv => arg 4; ext; rw [← mul_one (_ / _)]
    exact (v.music hz).angle fun u ↦ Con.raise hz (Con.of_B (h.wave u) hz)

lemma Shift.nick (h : p.Shift d n H) : p.Nick d n (H p.a) := by
  have r : p.Mark d n n n (H p.a) := mark h
  refine ⟨fun z hz ↦ (r.mean _ hz).bound, fun l z hz ↦ ?_, fun z θ hz ↦ (r.wave _ _ hz).bound⟩
  have u := (r.phase l z hz).bound
  simp only [Real.norm_eq_abs] at u
  ugrow [u]

lemma Solid.clear {f : Hy (ℝ → MeanFn)} (h : p.Solid d @f)
    (hz : Ev (Polar.diamond d z)) (ha : Away z) : TameAt p.cost (f p.a) z := by
  induction h with
  | @halo f h =>
    apply JAt.zero.congr
    filter_upwards [p.a_ok,local_away (p:=fun z ↦ ∀ b, bOK p.a b → f b z = 0) hz ha h]
      with _ hb c using c.mono (fun _ c ↦ c _ hb)
  | cart h => exact h _ hz
  | add _ _ i j => exact i.add j
  | scale h _ i =>
    simpa only [mul_one] using! (h.eval p.a_small.bound p.log_a z hz).smul i

lemma Fit.stamp (h : p.Fit d n H) (g : p.Hall d) : p.Stamp d n (H p.a) := by
  have r : p.Mark d 2 n 1 (H p.a) := mark h.trimmed
  refine ⟨r.mean,r.phase,fun z θ hz ↦ by simpa using r.wave z θ hz, ?_,?_,?_⟩
  · obtain ⟨_,t⟩ := h.reg.trig
    filter_upwards [t,p.a_ok] with _ t b z hz using ⟨(t _ b _ hz).1.periodic,(t _ b _ hz).2⟩
  · intro z hz a
    have c : SmoothJetAt p.cost (p.a^2) (fun _ ↦ p.a^2) z := .const (by simp; ugrow [])
    refine ((c.smul (h.trimmed.solid.clear hz a)).mono (by ugrow [])).congr ?_
    exact p.a_ok.mono fun b ↦ .of_forall fun _ ↦ (smul_inv_smul₀ (pow_ne_zero _ b.1) _).symm
  · intro z hz a c
    filter_upwards [g.hush_germ h.reg hz a c,p.a_ok] with _ j b
    exact j.mono fun _ t ↦ t _ b

lemma Stamp.lag {u : Hy State} (t : p.Stamp d n u) (g : p.Hall d) : p.Lag d n u := by
  have r (z : Hy (V 4)) (hz : Ev (Polar.diamond d z)) :
      p.Con z (p.a^n * rho p.a z) (p.c.bend p.a u ∘ p.c.chart) := by
    have v (i) := (Con.of_B (Clean.mixer i).bclass hz).scale (t.phase i z hz)
    apply (((v .out).plus (v .back)).weaken (by ugrow [])).germ
    filter_upwards [g.shell,hz] with _ g hz
    exact hz.eventually.mono fun y hy ↦ by simp [bend,g.left hy,Shop.blend]
  refine ⟨?_,?_,r⟩
  · intro i z hz
    apply ((((Con.radius p hz).scale (Con.of_B (g.clean_lag i).bclass hz)).weaken
      (by ugrow [])).plus ((t.phase i _ hz).weaken (by ugrow [p.a_small.bound.pow n]))).germ
    filter_upwards [g.shell,hz,p.a_ok] with _ g hz b
    filter_upwards [hz.eventually] with y hy
    simp [mul_div_cancel₀ _ (rho_pos b.1 y).ne',offset,g.left hy]
  · intro z hz
    apply ((((Con.radius p hz).scale (Con.of_B g.clean_peel.bclass hz)).weaken
      (by ugrow [])).plus ((r z hz).weaken (by ugrow [p.a_small.bound.pow n]))).germ
    filter_upwards [p.a_ok] with _ b
    exact .of_forall fun y ↦ by
      simp [peel,mul_div_cancel₀ _ (rho_pos b.1 y).ne',split_phase _ u,add_sub_right_comm]

lemma Con.low [CompleteSpace E] (hz : Ev (Polar.diamond d z)) {f : Hy (ℝ → V 4 → E)}
    (h : B p.cost p.a d f) (o : Ev (OutWeak d 2 f)) :
    p.Con z (frac p.a z + p.a^2) (f p.a) := by
  obtain ⟨u,v,b,c,e⟩ := h.lowSplit p.a_pos (by decide) o
  have hv := (fraction p hz).scale (of_B c hz)
  have hu := (number (p.a^2)).scale (of_B b hz)
  have hf : Ev (0 < frac p.a z) := p.a_ok.mono fun a ↦ frac_pos a.1 _
  apply ((hu.weaken (by ugrow [hf])).plus (hv.weaken (by ugrow [hf]))).germ
  filter_upwards [e,p.a_ok,hz] with _ e a hz
  exact hz.eventually.mono fun y hy ↦ (e _ a _ hy).symm

lemma Con.flash [CompleteSpace E] (g : p.Hall d) (hz : Ev (Polar.diamond d z))
    {f : Hy (ℝ → V 4 → E)}
    (h : B p.cost p.a d f) (q : g.ink.Quiet f)
    {k : Hy (ℝ → V 4 → ℝ)} (hk : B p.cost p.a d k)
    (hw : ∀ y : Hy (V 4), Ev (punct d y) → ¬ p.Cold y →
      Ev (∀ᶠ b in 𝓝[≠] (0:ℝ), k b y = 0))
    (ha : Ev (∀ᶠ y in 𝓝 z, k p.a y = 1)) (m : ℕ) :
    p.Con z (frac p.a z ^ m) (f p.a) := by
  have ht := ((Temper.constant (r := g.ink) h).gain (fun _ ↦ q) hk hw m).slice 0
  have hp : p.Con z (frac p.a z ^ m) (fun y ↦ frac p.a y ^ m) := (fraction p hz).pow m
  apply ((hp.scale (of_B ht hz)).weaken (by ugrow [])).germ
  filter_upwards [ha,p.a_ok] with _ a b
  exact a.mono fun y e ↦ by simp [smul_inv_smul₀ (pow_ne_zero _ (frac_pos b.1 y).ne'),e]

/-! ## Off-axis gains

One inserts an auxiliary scalar cutoff as in the masking argument of
`Regular`; this time a far more flexible one to get the desired region
of rapid decay. We pull such cutoffs along the individual fans. -/

def glare (s : ℝ) (u : SkyPt) := u.1 ^ 2 + ((1-u.2 2) * (s^2)⁻¹) ^ 2

def fleck (s tag : ℝ) (u : SkyPt) :=
  Real.smoothTransition (2 - tag * glare s u)

lemma glare_cont (s : ℝ) : Continuous (glare s) :=
  (continuous_fst.pow _).add (((continuous_const.sub
    ((continuous_apply _).comp continuous_snd)).mul continuous_const).pow _)

namespace Hall
open scoped SmoothBranching.Ultra.JGrow

variable (g : p.Hall d)
include g

lemma origin (hz : Ev (punct d z)) (i) : Ev (Dome d (p.c.origin i z)) := by
  filter_upwards [g.shell,hz] with _ g hz using g.core.origin_dome g.top.le hz

lemma active (hz : Ev (punct d z)) (i) :
    p.Active i z ↔ glare p.spread (p.c.origin i z) ≺ 1 := by
  rw [Active, spotted_gap ((g.origin hz i).mono fun h ↦ h.2)]
  unfold glare
  constructor
  · rintro ⟨a,b⟩; ugrow [a,b]
  · intro h
    constructor <;> ugrow [h, g.core.spread_pos]

lemma fleck_tame (tag : ℝ) : DomeTame p.cost d (fleck p.spread tag) := by
  intro u hu
  have b : Ev (‖u‖ ≤ max d 1) := hu.mono fun h ↦
    max_le_max h.1.le ((norm_le_rad _).trans h.2.le)
  have j : TameAt p.cost id u := JAt.id
    (.trans (.of_le (.of_forall (norm_nonneg _)) b) (.const _))
  have k : 1 ≲[p.cost] p.spread := g.core.spread_slim.mono p.ω.slim_le
  have w : TameAt p.cost (fun v ↦ 2 - tag * glare p.spread v) u := by
    have w := j.fst
    have s := j.snd.apply 2
    change TameAt p.cost (fun v ↦ v.1) u at w
    change TameAt p.cost (fun v ↦ v.2 2) u at s
    unfold glare
    jgrow [w,s,k]
  exact w.comp_left (transition_tame _)

variable [Passages]

lemma cancel (hz : Ev (Polar.diamond d z)) (hc : p.Cold z) (i : Half) :
    ∃ k : Hy (ℝ → V 4 → ℝ), B p.cost p.a d k ∧
      (∀ y : Hy (V 4), Ev (punct d y) → p.Active i y →
        Ev (∀ᶠ b in 𝓝[≠] (0:ℝ), k b y = 0)) ∧
      Ev (∀ᶠ y in 𝓝 z, k p.a y = 1) := by
  have sep : ∃ t : ℝ, Ev (0 < rz z → 2 < t * glare p.spread (p.c.origin i z)) := by
    by_cases a : Ev (0 < rz z)
    · have b : 1 ≲ glare p.spread (p.c.origin i z) :=
        not_not.mp (mt (g.active (hz.and a) i).mpr (hc a i))
      obtain ⟨C,_,b⟩ := b
      refine ⟨3*C, b.mono fun b _ ↦ ?_⟩
      rw [abs_one, abs_of_nonneg (by unfold glare; positivity)] at b
      rw [mul_assoc]; linarith
    exact ⟨0, ev_imp.mpr fun h ↦ (a h).elim⟩
  obtain ⟨t,s⟩ := sep
  have r := (Passages.shift i g.core g.range (g.fleck_tame t)).1
  refine ⟨_,(B.standard 1).sub (r.outer fringe_good fringe_ends),?_,?_⟩
  · intro y hy h
    have u : t * glare p.spread (p.c.origin i y) ≺ 1 := by
      ugrow [(g.active hy i).mp h]
    filter_upwards [(near_zero_iff.mpr u).mem (ge_mem_nhds zero_lt_one),hy]
      with _ u hy
    have k : fleck p.spread t (p.c.origin i y) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    filter_upwards [shade_ev hy.2] with b e
    change 1 - shade b y * fleck _ _ _ = _
    rw [e,k,one_mul,sub_self]
  · filter_upwards [s,hz,g.shell,p.a_pos] with _ s hz g a
    by_cases r : 0 < rz z
    · have h : ContinuousAt (fun y ↦ t * glare p.spread (p.c.origin i y)) z :=
        continuousAt_const.mul ((glare_cont _).continuousAt.comp
          (g.core.origin_cd g.top.le ⟨hz,r⟩).continuousAt)
      filter_upwards [h.eventually (le_mem_nhds (s r))] with y h
      have k : fleck p.spread t (p.c.origin i y) = 0 :=
        Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)
      simp [k]
    · have h : Tendsto (frac p.a) (𝓝 z) (𝓝 1) := by
        have k : frac p.a z = 1 := by
          simp [frac,rho,kap,le_antisymm (not_lt.mp r) (rz_nonneg _),
            Real.sqrt_sq (pow_pos a _).le, a.ne']
        rw [← k]
        exact continuousAt_const.div
          (continuous_rho.comp (continuous_const.prodMk continuous_id)).continuousAt (rho_pos a.ne' z).ne'
      filter_upwards [h.eventually fringe_ends] with y e
      simp [e]

lemma rapid [CompleteSpace E] (hz : Ev (Polar.diamond d z)) (hc : p.Cold z)
    {f : Hy (ℝ → V 4 → E)} (h : B p.cost p.a d f) (q : g.ink.Quiet f) (m : ℕ) :
    p.Con z (frac p.a z ^ m) (f p.a) := by
  obtain ⟨_,a,v,b⟩ := g.cancel hz hc .out
  obtain ⟨_,a',v',b'⟩ := g.cancel hz hc .back
  refine Con.flash g hz h q (a.mul a') ?_ ?_ m
  · intro y hy u
    obtain ⟨i,k⟩ : ∃ i, p.Active i y := by
      by_contra! hn
      exact u fun _ ↦ hn
    cases i
    · exact (v y hy k).mono fun t ↦ t.mono fun _ e ↦ by simp [e]
    · exact (v' y hy k).mono fun t ↦ t.mono fun _ e ↦ by simp [e]
  · filter_upwards [b,b'] with _ u v
    filter_upwards [u,v] with y a b
    simp [a,b]

end Hall

lemma Fit.rapid [Passages] (g : p.Hall d) (h : p.Fit d n H)
    (hz : Ev (Polar.diamond d z)) (hc : p.Cold z) (m : ℕ) :
    p.Angle z θ (p.a / rho p.a z * frac p.a z ^ m) (H p.a).2.2 := by
  apply (h.reg.music hz).angle
  intro τ
  simpa only [pow_one] using Con.raise (n:=1) (f:=fun y ↦ (H p.a).2.2 (y,τ)) hz
    (g.rapid hz hc (h.trimmed.wave τ) (h.trimmed.silent τ) m)

end Pier

/-! ## Low-order splitting -/

/-- Slice after radial normalization and division by one order. -/
def silver (H : Story) (θ b : ℝ) (z : V 4) :=
  rho b z • (b^1)⁻¹ • (H b).2.2 (z,θ)

def shimmer (H : Story) (θ b : ℝ) (z : V 4) :=
  (2:ℝ)⁻¹ • (silver H θ b z + silver H (θ+Real.pi) b z)

lemma silver_low {H : Story} (h : Faint d 3 H) (θ) : OutWeak d 2 (silver H θ) :=
  fun z hz ↦ weak_smul
    (trace_cd ((Face.Site.smooth (s:=.ext) hz))).weak
    (weak_div_pow (m:=1) (h z hz θ))

lemma vanish_even {f c : ℝ → E} (t : Trace n f c) (e : Even n) :
    Weak (n+1) (fun b ↦ f b - f (-b)) :=
  (t.sub t.comp_neg).eq_zero_iff.mp (by funext; simp [e.neg_one_pow])

lemma shimmer_gain {a : ℝ} {H : Story} (ha : 0 < a) (h : Symmetric a d H)
    {θ : ℝ} {s : Face} {z} (hz : s.Site d z) {c}
    (t : Trace n (fun b ↦ silver H θ b (s.path z b)) c) (e : Even n) :
    Weak (n+1) (fun b ↦ shimmer H θ b (s.path z b)) := by
  apply ((vanish_even t e).const_smul (2:ℝ)⁻¹).congr
  filter_upwards [hz.dia, eventually_bOK ha] with b hz hb
  simp [shimmer,silver,Face.path_neg,(h b hb _ hz).2.2 θ,rho,fourth_neg]

/-- The even wave divided by two orders. It needs joint division on
the entire corner, *and* one extra order of exterior cancellation.
Both are accomplished by parity upgrade (`shimmer_gain`). -/
def pearl (H : Story) (θ b : ℝ) (z : V 4) :=
  rho b z • (b^2)⁻¹ • halfEven (H b).2.2 (z,θ)

lemma pearl_eq (H θ) : pearl H θ = fun b z ↦ (b^1)⁻¹ • shimmer H θ b z := by
  funext b z
  simp only [pearl,halfEven,shimmer,silver,←smul_add,smul_smul,pow_two,pow_one,mul_inv_rev]
  congr 1; ring

namespace Pier

variable {H : Hy Story}

lemma Fit.silver (h : p.Fit d n H) (f : Ev (Faint d 3 H)) (hz : Ev (Polar.diamond d z)) :
    p.Angle z θ (p.a / rho p.a z * (frac p.a z + p.a^2)) (H p.a).2.2 := by
  apply (h.reg.music hz).angle
  intro τ
  simpa only [pow_one] using Con.raise (n:=1) (f:=fun y ↦ (H p.a).2.2 (y,τ)) hz
    (Con.low hz (h.trimmed.wave τ) (f.mono fun f ↦ silver_low f τ))

lemma pearl_good (g : p.Hall d) (h : p.Fit d n H) (f : Ev (Faint d 3 H)) (θ : Hy ℝ) :
    B p.cost p.a d (pearl H θ) ∧ g.ink.Quiet (pearl H θ) ∧
      Ev (OutWeak d 2 (pearl H θ)) := by
  simp only [pearl_eq]
  have s : B p.cost p.a d (silver H θ) := h.trimmed.wave θ
  have t : B p.cost p.a d (shimmer H θ) :=
    (B.standard (2:ℝ)⁻¹).smul (s.add (h.trimmed.wave (θ+Real.pi)))
  have q (τ : Hy ℝ) : g.ink.Quiet (silver H τ) := h.trimmed.silent τ
  have q' : g.ink.Quiet (shimmer H θ) :=
    ((q θ).add (q (θ+Real.pi))).smul (B.standard _)
  have o : Ev (OutWeak d 3 (shimmer H θ)) := by
    filter_upwards [s.shape p.a_pos,h.symmetric,p.a_pos,f] with _ s h a f z hz
    exact shimmer_gain a h (s:=.ext) hz (s.outside_trace hz (silver_low f θ z hz)) (by decide)
  refine ⟨t.divide_pow p.a_pos (o.mono fun o z hz ↦ (o z hz).mono (by decide)) ?_,q'.divide 1,
    o.mono fun o z hz ↦ weak_div_pow (m:=1) (o z hz)⟩
  filter_upwards [s.shape p.a_pos,h.symmetric,p.a_pos] with _ s h a z hz
  exact shimmer_gain a h (s:=.int) hz (s.inside_trace_zero hz) (by decide)

lemma Angle.germ {s : Hy ℝ} {f k : Hy (V 4 × ℝ → E)} (h : p.Angle z θ s f)
    (e : Ev (∀ᶠ y in 𝓝 z, ∀ t, f (y,t) = k (y,t))) : p.Angle z θ s k := by
  apply JAt.congr h
  filter_upwards [e,p.a_ok] with _ e b
  filter_upwards [((scaled_lim b.1 z).comp (continuous_fst.tendsto _)).eventually e]
    with w e using (e w.2).symm

lemma Music.half {f : Hy WaveFn} (t : Music z f) : Music z (halfEven f) :=
  t.imp fun _ v ↦ v.mono fun v ↦ v.mono fun _ v ↦ (v.add (v.shift _)).const_smul _

lemma shine [Passages] (g : p.Hall d) {w : Hy WaveFn} (s : p.Sound d 1 w)
    (h : p.Fit d 2 H) (l : Ev (Luster d H w)) :
    p.Glint d w (H p.a) := by
  let J : Hy Story := H - strike 1 w
  have j : p.Fit d 2 J :=
    (h.add ((s.strikes (by decide)).fit.smul (k:=-1) (.const _))).congr
      (.of_forall (by intro; simp [J,sub_eq_add_neg]))
  have f : Ev (Faint d 3 J) := by
    filter_upwards [l] with _ l z hz θ
    apply (l z hz θ).congr
    filter_upwards [shade_ev hz.2] with b e
    simp [J,note,strike,pulse,haloWave,song,e]
  have even (z : Hy (V 4)) (hz : Ev (Polar.diamond d z)) (θ s' : Hy ℝ)
      (b : ∀ τ : Hy ℝ, p.Con z s' (pearl J τ p.a)) :
      p.Angle z θ (p.a^2 / rho p.a z * s') (halfEven (H p.a).2.2) := by
    have v : p.Angle z θ (p.a^2 / rho p.a z * s') (halfEven (J p.a).2.2) :=
      (j.reg.music hz).half.angle fun τ ↦ Con.raise hz (b τ)
    apply v.germ
    obtain ⟨_,t⟩ := s.musical
    filter_upwards [hz,t] with _ hz t
    filter_upwards [hz.eventually] with y hy τ
    simp [halfEven,J,strike,pulse,song,haloWave,(t _ hy).parity]
  have low (z : Hy (V 4)) (θ : Hy ℝ) (hz : Ev (Polar.diamond d z)) :=
    even z hz θ _ (fun τ ↦ Con.low hz (pearl_good g j f τ).1 (pearl_good g j f τ).2.2)
  refine ⟨?_, low, fun m _ _ hz hc ↦ h.rapid g hz hc m, fun m z θ hz hc ↦
    even z hz θ _ (fun τ ↦ g.rapid hz hc (pearl_good g j f τ).1 (pearl_good g j f τ).2.1 m)⟩
  intro z θ hz b
  have v : p.Angle z θ (p.a / rho p.a z * (frac p.a z + p.a^2))
      ((J p.a).2.2 - halfEven (H p.a).2.2) :=
    (j.silver f hz).sub ((low z θ hz).mono (by ugrow [p.a_small]))
  apply v.germ
  filter_upwards [b,p.a_ok] with _ b a
  have q : frac p.a z < 7/10 := b.trans_lt (by norm_num)
  filter_upwards [(frac_cd a.1 z).continuousAt.eventually (ge_mem_nhds q)] with y q τ
  have e : shade p.a y = 1 := fringe_eq_one q
  simp [J,strike,pulse,song,haloWave,e,halfOdd,halfEven]
  module

lemma Built.glint [Passages] [Transit] (g : p.Hall d)
    {A : Hy DomeAmp} (h : p.Built d n A H) : p.Glint d (p.c.dawn A) (H p.a) :=
  shine g (h.rune.dawn g) h.fit h.luster

end Pier

/-! ## Rebasing

History values are stable under negligible changes of the parameter,
as are their physical observations at any fixed angle displacement.
Use a mean value estimate not directly on given observations, but on
expressions made with the box representatives instead of the profiles:
this neatly overcomes the issue that the parameter is *on the edge*
of its allowed range.
-/

namespace Pier

variable {b : Hy ℝ}

structure Twin (p : Pier) (b : Hy ℝ) : Prop where
  ok : Ev (bOK p.a b)
  close : b - p.a ≺[p.ω.poly] 1

namespace Twin

variable (w : p.Twin b)
include w

lemma between {r : Hy ℝ} (hr : Ev (r ∈ segment ℝ p.a b)) :
    Ev (bOK p.a r) ∧ r ≐[p.ω.poly] 1 := by
  have k : Ev (p.a / 2 ≤ b) := by
    by_contra! h
    have t : p.a ≲[p.ω.poly] b - p.a :=
      p.ω.poly.of_bound ⟨2,by norm_num,((ev_not.mpr h).and p.a_pos).mono fun ⟨h,a⟩ ↦ by
        rw [abs_of_pos a]; linarith [neg_le_abs (b-p.a)]⟩
    exact w.close (p.ω.a_poly.2.trans t)
  have u : Ev (p.a / 2 ≤ r ∧ r ≤ p.a) := by
    filter_upwards [hr,w.ok,k,p.a_pos] with _ hr ok k a
    have v : b ≤ p.a := (le_abs_self b).trans (le_min_iff.mp ok.2).1
    rw [segment_eq_uIcc, Set.uIcc_of_ge v] at hr
    exact ⟨k.trans hr.1,hr.2⟩
  refine ⟨?_,by ugrow [u,p.ω.a_poly,p.a_pos]⟩
  filter_upwards [u,p.a_ok,p.a_pos] with _ u ok a
  have r := (half_pos a).trans_le u.1
  exact ⟨r.ne', by rw [abs_of_pos r]; exact u.2.trans ((le_abs_self _).trans ok.2)⟩

lemma jump (hz : Ev (Polar.diamond d z)) {f : Hy (ℝ → V 4 → E)}
    (h : B p.cost p.a d f) (m : ℕ) :
    ‖(b^m)⁻¹ • f b z - (p.a^m)⁻¹ • f p.a z‖ ≺[p.ω.poly] 1 := by
  obtain ⟨g,u,e⟩ := h
  let path : Hy (ℝ → E) := fun t ↦ (t^m)⁻¹ • bEval g t z
  have j : ‖path b - path p.a‖ ≲[p.ω.poly] 1 * ‖b - p.a‖ := by
    apply jet_jump
    intro t ht
    obtain ⟨ok,i⟩ := w.between ht
    have k : 1 ≲[p.ω.poly] rho t z :=
      (by simpa using i.2.pow 4 : 1 ≲[p.ω.poly] t^4).trans
        (.of_le (.of_forall (by intro; positivity)) (.of_forall (le_rho ..)))
    have a : TameAt p.ω.poly id t := .id (by simp; ugrow [i])
    have c : TameAt p.ω.poly (fun _ ↦ z) t := .const (diamond_bound hz)
    have r := a.rho1 c k
    have q : TameAt p.ω.poly (fun t ↦ frac t z) t := (a.pow1 4).div1 r k
    have l : 1 ≲[p.ω.poly] frac t z := by
      have v : rho t z ≲[p.ω.poly] 1 := r.val1
      unfold frac
      ugrow [v,k,i]
    have dom := r.prodMk (q.prodMk (((r.inv1 k).sh1 c).prodMk a))
    have s := (r.log1 k).prodMk (q.log1 l)
    exact ((a.pow1 m).inv1 (by simpa using i.2.pow m)).smul1
      ((dom.prodMk s).comp_left (u.tame _ p.ω.sub_le _
        ((ok.and hz).mono fun h ↦ bDom_canon h.1 h.2) _ s.val))
  have r : ‖(b^m)⁻¹ • f b z - (p.a^m)⁻¹ • f p.a z‖ ≲[p.ω.poly] 1 * ‖b - p.a‖ := by
    refine .trans (.of_ev_eq ?_) j
    filter_upwards [w.ok,p.a_ok,hz,e] with _ i a z e
    rw [e.canon i z,e.canon a z]
  simp only [Real.norm_eq_abs] at r
  ugrow [r,w.close]

end Twin

lemma trig_jet {f : Hy (ℝ → E)} (h : Ev (Trig n f))
    (a : ∀ τ : Hy ℝ, ‖f τ‖ ≲[β] 1) : TameAt β f θ := by
  have c := acoustic (β:=β) (x:=θ) (θ:=θ) (f:=fun x ↦ f x.2)
    (h.mono fun h ↦ .of_forall fun _ ↦ h) (fun τ ↦ JAt.const (a τ))
  exact c.comp_centered (f:=fun t ↦ (t,t)) (JAt.id_center.prodMk JAt.id_center)

variable {H : Hy Story}

lemma Reg.exposure (h : p.Reg d H) (θ : Hy ℝ) :
    B p.cost p.a d (fun b z ↦ (H b).1 z + b^4 • (H b).2.2 (z,θ)) := by
  apply (h.mean.add (B.fraction.smul (h.wave θ))).congr
  exact .of_forall fun b a z _ ↦ by rw [smul_smul,mul_comm (frac b z),rho_mul_frac a.1]

lemma Reg.rotation (h : p.Reg d H) (g : p.Hall d) :
    B p.cost p.a d (fun b z ↦ p.c.phase b (H b) (p.c.chart z)) := by
  have v (i) := (Clean.mixer i).bclass.mul (B.radius.mul (h.phase i))
  have t : B p.cost p.a d (fun _ z ↦ z 0) :=
    B.of_tame fun _ hz ↦ (JAt.id (diamond_bound hz)).apply 0
  apply (((B.radius.mul g.clean_peel.bclass).add t).add ((v .out).add (v .back))).congr
  filter_upwards [g.shell] with _ g b hb z hz
  rw [split_phase _ (H b)]
  simp [peel,mul_div_cancel₀ _ (rho_pos hb.1 z).ne',bend,g.left hz,Shop.blend]

lemma Reg.nearby (g : p.Hall d) (h : p.Reg d H) (ok : Ev (bOK p.a b))
    (close : b - p.a ≺[p.ω.poly] 1)
    (x : Hy (V 4)) (hx : Ev (x ∈ p.c.diamond d)) (θ : Hy ℝ) :
    ‖p.c.cam b (H b) θ x - p.c.cam p.a (H p.a) θ x‖ ≺[p.ω.poly] 1 := by
  have w : p.Twin b := ⟨ok,close⟩
  let z : Hy (V 4) := p.c.toChart x
  have hz : Ev (Polar.diamond d z ∧ p.c.chart z = x) := by
    filter_upwards [g.shell,hx] with _ g hx
    unfold z
    obtain ⟨y,hy,e⟩ := hx
    rw [← e,g.left hy]; exact ⟨hy,rfl⟩
  obtain ⟨hz,e⟩ := ev_and.mp hz
  let α : Hy (ℝ → ℝ) := fun b ↦ p.c.phase b (H b) x / b^4 + θ
  let f : Hy (ℝ → ℝ → Ten ℝ) := fun b t ↦ (H b).1 z + b^4 • (H b).2.2 (z,t)
  have dα : ‖α b - α p.a‖ ≺[p.ω.poly] 1 :=
    fun q ↦ w.jump hz (h.rotation g) 4 (q.trans (.of_ev_eq (e.mono fun e ↦ by
      simp [α,e,div_eq_inv_mul])))
  have a : ‖f b (α b) - f p.a (α b)‖ ≺[p.ω.poly] 1 := by
    simpa using w.jump hz (h.exposure (α b)) 0
  have c : ‖f p.a (α b) - f p.a (α p.a)‖ ≲[p.ω.poly] 1 * ‖α b - α p.a‖ := by
    apply jet_jump
    obtain ⟨n,t⟩ := h.trig
    intro τ _
    refine trig_jet (n:=n) ?_ (fun y ↦ (eval_bound (h.exposure y) hz).mono p.ω.sub_le)
    filter_upwards [t,hz,p.a_ok] with _ t hz b using
      (Trig.const _).add ((t _ b _ hz).1.const_smul _)
  have g : ‖p.c.cam b (H b) θ x - p.c.cam p.a (H p.a) θ x‖ ≲[p.ω.poly]
      ‖f b (α b) - f p.a (α b)‖ + ‖f p.a (α b) - f p.a (α p.a)‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (by
      intro
      rw [cam,cam,media,media,add_assoc,add_assoc,add_sub_add_left_eq_sub]
      exact norm_sub_le_norm_sub_add_norm_sub ..))
  ugrow [a,c,dα,g]

end Pier

/-! ## Assembling the Loom -/

@[instance_reducible]
def makeSpindle [JointSolver] : Spindle where
  kick := Bed.kick
  bill := reckoning
  shim := sought
  free := press
  pin := Bed.pin
  driven := Pier.throwSong
  hem := Bed.hem
  amend := Bed.amend

section

attribute [local instance] makeSpindle

theorem makeLoom [Passages] [Transit] [Reduced.ReducedAPI] [Quart.Theory] [Radiation]
    [BandTheory] [LeakagePlus] [JointSolver] [JointTheory] : @Loom makeSpindle where
  launch := Pier.launch
  report := Pier.Run.report
  zero_bill := reckoning_zero
  through_source := Pier.Run.through_source
  free_ticket := Pier.free_ticket
  pin_ticket := Pier.pin_ticket
  driven_ticket := Pier.driven_ticket
  finish := Pier.finish
  passive := Pier.passive
  stamp g h := h.stamp g
  nick _ h := h.nick
  glint g h := h.glint g
  nearby := Pier.Reg.nearby

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Laser.Polar.Reef.makeSpindle Stabilization.Branching.Stab.Laser.Polar.Reef.makeLoom

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef
