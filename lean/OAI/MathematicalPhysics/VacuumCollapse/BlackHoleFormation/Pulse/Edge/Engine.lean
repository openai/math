module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Characteristics
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.CellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.EngineAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinAngle
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Stability
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchAction
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveBoxLemmas

/-!
# Propagation on AP blocks

We prove `EngineAPI` and `CellAPI`: after basic properties of the
speed Hamiltonian, apply propagation stability in several scenarios,
notably to track the front through arbitrarily short pulses.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open AP

/-!
## The AP Hamiltonian

The spin-lift formula is representative-independent in the equivariant case.
Convergence of the Hamiltonian is a local consequence of convergence of the
fields on all nonzero representatives; this doesn't require equivariance.
-/

section
open AP.Extensions

open scoped ComplexConjugate

private def χ (n : V 3) := Real.smoothTransition (n 0 + 1/2)
private def bump (x : ℝ) := Real.smoothTransition (-2*x-1)
private def off (n : V 3) : ℂ := ⟨n 1, n 2⟩
private def north (n : V 3) : Q := ((1 + n 0 + bump (n 0) : ℝ), off n)
private def south (n : V 3) : Q := (conj (off n), (1 - n 0 + bump (- n 0) : ℝ))

private lemma mix_eqn (n : V 3) (f) :
    mix n f = χ n * f (north n) + (1 - χ n) * f (south n) := rfl

variable {n : V 3}

private lemma poles (hn : rad n = 1) : north n ≠ 0 ∧ south n ≠ 0 := by
  have h : |n 0| ≤ 1 := calc
    _ = ‖n 0‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖n‖ := norm_le_pi_norm n 0
    _ ≤ rad n := norm_le_rad n
    _ = 1 := hn
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have unit {x} (hx : -1 ≤ x) : ((1 + x + bump x : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    rcases hx.eq_or_lt with rfl|hl
    · unfold bump
      rw [Real.smoothTransition.one_of_one_le (by norm_num)]
      norm_num
    · have : 0 ≤ bump x := Real.smoothTransition.nonneg _
      linarith
  refine ⟨fun he => unit h₁ (congrArg Prod.fst he), fun he => ?_⟩
  exact unit (neg_le_neg h₂) (by rw [← sub_eq_add_neg]; exact congrArg Prod.snd he)

lemma mix_fixed (hn : rad n = 1) {f : Q → ℝ} {a : ℝ}
    (h : ∀ u : Q, u ≠ 0 → AP.n u = n → f u = a) :
    mix n f = a := by
  rw [mix_eqn]
  have n1 : χ n * f (north n) = χ n * a := by
    by_cases hp : n 0 + 1/2 ≤ 0
    · rw [χ, Real.smoothTransition.zero_of_nonpos hp, zero_mul, zero_mul]
    have hn' : north n = rawSpinor false n := by
      have hb : bump (n 0) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [north, off, hb, rawSpinor]
    have hr := rawSpinor_spec false hn (show -1 < n 0 by linarith)
    rw [hn', h _ hr.1 hr.2]
  have s1 : (1 - χ n) * f (south n) = (1 - χ n) * a := by
    by_cases hp : 1 ≤ n 0 + 1/2
    · rw [χ, Real.smoothTransition.one_of_one_le hp, sub_self, zero_mul, zero_mul]
    have hs : south n = rawSpinor true n := by
      have hb : bump (- n 0) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [south, off, hb, rawSpinor]
      rfl
    have hr := rawSpinor_spec true hn (show n 0 < 1 by linarith)
    rw [hs, h _ hr.1 hr.2]
  rw [n1, s1]
  ring

lemma mix_scale (hn : rad n = 1) {f g : Q → ℝ} {a : ℝ}
    (h : ∀ u : Q, u ≠ 0 → f u = a * g u) :
    mix n f = a * mix n g := by
  rw [mix_eqn, mix_eqn, h _ (poles hn).1, h _ (poles hn).2]
  ring

lemma mix_congr (hn : rad n = 1) {f g : Q → ℝ} (h : ∀ u : Q, u ≠ 0 → f u = g u) :
    mix n f = mix n g := by
  rw [mix_eqn, mix_eqn, h _ (poles hn).1, h _ (poles hn).2]

/-! ### Speed algebra: spin weight for rotations, and pulse weight for stretching -/

private lemma turn_pair {d : ℂ} (hd : d ≠ 0)
    {A B A' B' : Row} {k : ℤ} (hA : ∀ i, A' i = rot d ^ wt i * A i)
    (hB : ∀ i, B' i = rot d ^ (k - wt i) * B i) :
    pair A' B' = rot d ^ k * pair A B := by
  have h (i) : A' i * B' i = rot d ^ k * (A i * B i) := by
    rw [hA, hB, mul_mul_mul_comm, ← zpow_add₀ (rot_ne_zero hd), add_sub_cancel]
  simp only [pair, h, mul_add]

lemma turn_speed {d : ℂ} (hd : d ≠ 0) {u} (hu : u ≠ 0) (e l : ℝ) (s : State) (r p) :
    speed e l (s.turn d) r (d • u) p = speed e l s r u p := by
  have hA (i) : cov e r (d • u) p 0 i = rot d ^ wt i * cov e r u p 0 i := by
    fin_cases i <;>
      simp [wt, cov, dyad_smul_left hd hu, conj_rot] <;> ring
  unfold speed
  dsimp only
  rw [turn_pair hd hA (s.turn_Y hd _ _), turn_pair hd hA (s.turn_Z hd _),
    zpow_zero, one_mul, map_mul, Complex.normSq_eq_norm_sq, zpow_neg, zpow_one,
    norm_inv, norm_rot hd, inv_one, one_pow, one_mul]

lemma engine_eq (e : ℝ) {L : Pt → ℝ} {s : Pt → State} {v r : ℝ}
    {u} (hu : u ≠ 0) (hn : AP.n u = hat n)
    (hL : InvAt L ((v,r⁻¹),u)) (hs : EquivAt s ((v,r⁻¹),u)) (p : V 3) :
    engine e L s (v,n,r,p) = speed e (L ((v,r⁻¹),u)) (s ((v,r⁻¹),u)) r u p := by
  dsimp only [engine]
  apply mix_fixed (rad_hat n)
  intro u' hu' hn'
  obtain ⟨d,hd,rfl⟩ := (n_eq_iff hu hu').mp (hn'.trans hn.symm)
  change speed _ (L (Pt.turn d ((v,r⁻¹),u))) (s (Pt.turn d ((v,r⁻¹),u))) _ _ _ = _
  rw [hL d hd, hs d hd, turn_speed hd hu]
  unfold speed cov tang
  rw [sub_eq_add_neg p, dyad_add, dyad_neg, dyad_smul, ← hn, dyad_n hu, smul_zero,
    neg_zero, add_zero]

lemma speed_zero (e l : ℝ) (s : State) (r : ℝ) (u : Q) :
    speed e l s r u 0 = -r^2 * s.speed r⁻¹ l := by
  have h (B) : pair (cov e r u 0 0) B = ((-r^2 : ℝ) : ℂ) * B 3 := by
    simp [pair, cov, dyad]
  rw [speed, State.speed]
  rw [h, h, Complex.re_ofReal_mul, map_mul, Complex.normSq_ofReal]
  by_cases hr : r = 0
  · subst r; simp
  field_simp
  ring

lemma stretch_speed (b e l : ℝ) (s : State) (r u p) :
    speed (b*e) l (s.stretch b) r u p = b^2 * speed e l s r u p := by
  have hY : pair (cov (b*e) r u p 0) ((s.stretch b).Y r⁻¹ l) =
      ((b^2 : ℝ) : ℂ) * pair (cov e r u p 0) (s.Y r⁻¹ l) := by
    norm_num [pair, cov, State.stretch_Y, Stretch.wt]
    ring
  have hZ : pair (cov (b*e) r u p 0) ((s.stretch b).Z r⁻¹) =
      (b : ℂ) * pair (cov e r u p 0) (s.Z r⁻¹) := by
    norm_num [pair, cov, State.stretch_Z, Stretch.wt]
    ring
  rw [speed, speed, hY, hZ, Complex.re_ofReal_mul, map_mul, Complex.normSq_ofReal]
  ring

/-- Time scaling law, including at scale zero and without equivariance. -/
lemma stretch_engine {b e e' : ℝ} (he : e = b * e')
    {L L' : Pt → ℝ} {s s' : Pt → State} {v v' : ℝ} {z : Phase}
    (h : ∀ u : Q, u ≠ 0 →
      let a := ((v,z.2.1⁻¹),u)
      let a' := ((v',z.2.1⁻¹),u)
      L a = L' a' ∧ s a = (s' a').stretch b) :
    engine e L s (v,z) = b^2 * engine e' L' s' (v',z) := by
  dsimp only [engine]
  apply mix_scale (rad_hat _)
  intro u hu
  rw [(h u hu).1, (h u hu).2, he, stretch_speed]

lemma engine_congr {e : ℝ} {L L' : Pt → ℝ} {s s' : Pt → State} {v v' : ℝ} {z : Phase}
    (h : ∀ u : Q, u ≠ 0 →
      let a := ((v,z.2.1⁻¹),u)
      let a' := ((v',z.2.1⁻¹),u)
      L a = L' a' ∧ s a = s' a') :
    engine e L s (v,z) = engine e L' s' (v',z) := by
  dsimp only [engine]
  apply mix_congr (rad_hat _)
  intro u hu
  rw [(h u hu).1, (h u hu).2]

/-! ### Smoothness and convergence -/

variable {k : ℕ∞ω} {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {l : Filter ι} {x : P}

private lemma poles_cd (hk : k ≤ ∞) (a) :
    ContDiffAt ℝ k χ a ∧ ContDiffAt ℝ k north a ∧ ContDiffAt ℝ k south a := by
  have h : ContDiff ℝ k Real.smoothTransition := Real.smoothTransition.contDiff.of_le hk
  have hb : ContDiff ℝ k bump := h.comp (by fun_prop)
  have ho : ContDiffAt ℝ k off a := (by fun_prop : ContDiffAt ℝ k (fun z : V 3 => z 1) a)
    |>.ap_complex_mk (by fun_prop)
  refine ⟨h.contDiffAt.comp _ (by fun_prop), ?_, ?_⟩
  · unfold north
    exact ContDiffAt.prodMk (ContDiffAt.ap_ofReal (by fun_prop)) ho
  · unfold south
    exact ho.ap_conj.prodMk (ContDiffAt.ap_ofReal (by fun_prop))

private lemma speed_tends
    {e : ι → ℝ} {e₀ : ℝ} (he : Tendsto e l (𝓝 e₀))
    {L : ι → P → ℝ} {L₀} (hL : TendsCAt k l L L₀ x)
    {s : ι → P → State} {s₀} (hs : TendsCAt k l s s₀ x)
    {r} (hr : ContDiffAt ℝ k r x) (hn : r x ≠ 0)
    {u} (hu : ContDiffAt ℝ k u x) (hu' : u x ≠ 0)
    {p} (hp : ContDiffAt ℝ k p x)
    (hg : (s₀ x).Good (r x)⁻¹ (L₀ x)) :
    TendsCAt k l (fun i y => speed (e i) (L i y) (s i y) (r y) (u y) (p y))
      (fun y => speed e₀ (L₀ y) (s₀ y) (r y) (u y) (p y)) x := by
  have hw := (hr.tendsCAt (l := l)).inv hn
  have hd := ((contDiffAt_dyad hu' (p x)).comp x (hu.prodMk hp)).tendsCAt (l := l)
  have he' := (tendsCAt_const (n := k) (x := x) he).ap_ofReal.neg
  have hc : TendsCAt k l (fun i y => cov (e i) (r y) (u y) (p y) 0)
      (fun y => cov e₀ (r y) (u y) (p y) 0) x :=
    TendsCAt.ap_quad (tendsCAt_const tendsto_const_nhds) (he'.mul hd.ap_conj)
      (he'.mul hd) ((hr.tendsCAt.ap_ofReal.pow 2).neg)
  exact hL.mul ((hc.ap_pair (hs.state_Y hw hL hg)).ap_re.add
    ((hw.pow 2).mul (hc.ap_pair (hs.state_Z hw hg.2.ne')).ap_normSq))

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {y : E} {f₀ : P → E} {g₀ : E → F}

-- Composition variants keeping endpoints nondependent (for elaboration).

lemma chainT {f : ι → P → E} {g : ι → E → F}
    (hf : TendsCAt k l f f₀ x) (hg : TendsCAt k l g g₀ y) (h : f₀ x = y) :
    TendsCAt k l (fun i z => g i (f i z)) (fun z => g₀ (f₀ z)) x := by
  subst y; exact hf.andThen hg

lemma chainC (hf : ContDiffAt ℝ k f₀ x) (hg : ContDiffAt ℝ k g₀ y) (h : f₀ x = y) :
    ContDiffAt ℝ k (fun z => g₀ (f₀ z)) x := by
  subst y; exact hg.comp x hf
end

/-- Stability from fields on spin representatives. -/
lemma engine_tends (hk : k ≤ ∞)
    {e : ι → ℝ} {e₀ : ℝ} (he : Tendsto e l (𝓝 e₀))
    {L : ι → P → Pt → ℝ} {L₀ : P → Pt → ℝ}
    {s : ι → P → Pt → State} {s₀ : P → Pt → State}
    {v : ℝ} {z : Phase} (hn : z.1 ≠ 0) (hr : z.2.1 ≠ 0)
    (h : ∀ u : Q, u ≠ 0 →
      let a := ((v,z.2.1⁻¹),u)
      (s₀ x a).Good z.2.1⁻¹ (L₀ x a) ∧
      TendsCAt k l (fun i => Function.uncurry (L i)) (Function.uncurry L₀) (x,a) ∧
      TendsCAt k l (fun i => Function.uncurry (s i)) (Function.uncurry s₀) (x,a)) :
    TendsCAt k l (fun i y => engine (e i) (L i y.1) (s i y.1) y.2)
      (fun y => engine e₀ (L₀ y.1) (s₀ y.1) y.2) (x,v,z) := by
  have hz := (contDiffAt_id (𝕜 := ℝ) (n := k) (x := (x,v,z))).snd.snd
  have hr' := hz.snd.fst
  have ha : ContDiffAt ℝ k (fun y => hat y.2.2.1) (x,v,z) :=
    chainC hz.fst (smooth_hat hn) rfl
  have hp : ContDiffAt ℝ k (fun y => tang y.2.2.1 y.2.2.2.2) (x,v,z) := by
    unfold tang dotProduct
    fun_prop
  have side (u : V 3 → Q) (hu : ContDiffAt ℝ k u (hat z.1)) (hne : u (hat z.1) ≠ 0) :=
    let hw := contDiffAt_fst.prodMk
      ((contDiffAt_snd.fst.prodMk (hr'.inv hr)).prodMk (chainC ha hu rfl))
    speed_tends he (chainT hw.tendsCAt (h _ hne).2.1 rfl)
      (chainT hw.tendsCAt (h _ hne).2.2 rfl) hr' hr (chainC ha hu rfl) hne hp (h _ hne).1
  obtain ⟨hc,hN,hS⟩ := poles_cd hk (hat z.1)
  have h' := ((chainC ha hc rfl).tendsCAt (l := l))
  obtain ⟨hn',hs'⟩ := poles (rad_hat z.1)
  exact (h'.mul (side north hN hn')).add
    (((tendsCAt_const (tendsto_const_nhds (x := (1:ℝ)))).sub h').mul (side south hS hs'))

lemma engine_cd (hk : k ≤ ∞) {e : ℝ} {L : Pt → ℝ} {s : Pt → State}
    {v : ℝ} {z : Phase} (hn : z.1 ≠ 0) (hr : z.2.1 ≠ 0)
    (h : ∀ u : Q, u ≠ 0 →
      let a := ((v,z.2.1⁻¹),u)
      (s a).Good z.2.1⁻¹ (L a) ∧ ContDiffAt ℝ k L a ∧ ContDiffAt ℝ k s a) :
    ContDiffAt ℝ k (engine e L s).val (v,z) := by
  have ht := engine_tends (x := (0:ℝ)) (l := pure ()) (e₀ := e) (v := v)
    (L := fun _ _ => L) (L₀ := fun _ => L)
    (s := fun _ _ => s) (s₀ := fun _ => s)
    hk tendsto_const_nhds hn hr (fun u hu =>
      ⟨(h u hu).1, (chainC contDiffAt_snd (h u hu).2.1 rfl).tendsCAt,
        (chainC contDiffAt_snd (h u hu).2.2 rfl).tendsCAt⟩)
  exact ht.contDiffAt.comp (v,z) (contDiffAt_const.prodMk contDiffAt_id)

end

/-!
## Propagation tools on AP slabs

Convenience lemmas for convergence and gauges. Proof of the Engine API.
-/

namespace Ham

variable {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : P} {k : ℕ∞ω} {a t : ℝ} {W : ℝ → ℝ}

lemma step_le (hk : k ≤ ∞) : k + 1 ≤ ∞ :=
  (add_le_add_left hk _).trans (by decide)

/-- Test engine convergence with fixed lapse. -/
lemma engine_test (h2 : 2 ≤ k) (hk : k ≤ ∞)
    {l : Filter ι} {e : ι → ℝ} {e₀ : ℝ} (he : Tendsto e l (𝓝 e₀))
    {F : ι → P → Front} {F₀} (hf : Front.Tends k l F F₀ p)
    {L : Pt → ℝ} {s : ι → P → Pt → State} {s₀ : P → Pt → State}
    (hr : (engine e₀ L (s₀ p)).Ride a (F₀ p) t W)
    (h : ∀ z : Pt, z.v ∈ uIcc a t → z.w ∈ Ioo 0 (W z.v) → z.u ≠ 0 →
      (s₀ p z).Good z.w (L z) ∧ ContDiffAt ℝ ∞ L z ∧
      TendsCAt (k+1) l (fun i => Function.uncurry (s i)) (Function.uncurry s₀) (p,z)) :
    Test k l (fun i q => engine (e i) L (s i q)) (fun q => engine e₀ L (s₀ q)) a F F₀ t p := by
  refine ⟨h2, hk, hr.toCross, hf, fun v hv y => ?_⟩
  have hz := hr.clear v hv y
  refine engine_tends (step_le hk) he (nz ((hr.regular v hv).sphere y))
    (afloat_pos hz).ne' (L := fun _ _ => L) (L₀ := fun _ => L) ?_
  intro u hu z
  obtain ⟨hg,hL,hs⟩ := h z hv ⟨inv_pos.mpr (afloat_pos hz), hz.2⟩ hu
  exact ⟨hg, (chainC contDiffAt_snd (hL.of_le (step_le hk)) rfl).tendsCAt, hs⟩

variable {H G : Ham} {W' : ℝ → ℝ} {f : Front}

lemma Ride.push_global (h : H.Ride 0 f t W) (ht : 0 ≤ t) (a b : ℝ) (hb : 0 < b)
    (hW : ∀ u, W u = W' (a+b*u))
    (he : ∀ u q, H (u,q) = b * G (a+b*u,q)) :
    G.Ride a f (a+b*t) W' ∧ ∀ u ∈ Icc 0 t,
      G.advance a f (a+b*u) = H.advance 0 f u := by
  apply h.push ht a b hb (fun u _ => (hW u).le)
  intro u _ q _ _ hd
  refine ⟨?_, he u q⟩
  have eqn : G.val = fun z => H ((z.1-a)/b, z.2) / b := by
    funext z
    rw [he, show a+b*((z.1-a)/b) = z.1 by field_simp; ring,
      mul_div_cancel_left₀ _ hb.ne']
  rw [eqn]
  have hT : ContDiffAt ℝ 3 (fun z => ((z.1-a)/b, z.2)) (a+b*u,q) := by fun_prop
  exact (chainC hT hd (by simp [hb.ne'])).div_const b

/-- Shift a piece of AP propagation into a larger evolution. -/
lemma Ride.embed {e : ℝ} {L L' : Pt → ℝ} {s s' : Pt → State}
    (h : (engine e L s).Ride 0 f t W) (ht : 0 ≤ t) (a : ℝ)
    (hW : ∀ u ∈ Icc 0 t, W u ≤ W' (a+u))
    (he : ∀ z : Pt, z.v ∈ Icc 0 t → z.w ∈ Ioo 0 (W z.v) → z.u ≠ 0 →
      let z' := ((a+z.v,z.w),z.u)
      (L z = L' z' ∧ s z = s' z') ∧
      (s' z').Good z.w (L' z') ∧ ContDiffAt ℝ 3 L' z' ∧ ContDiffAt ℝ 3 s' z') :
    (engine e L' s').Ride a f (a+t) W' ∧ ∀ u ∈ Icc 0 t,
      (engine e L' s').advance a f (a+u) = (engine e L s).advance 0 f u := by
  have hp := h.push (W' := W') (G := engine e L' s') ht a 1 one_pos
  simp only [one_mul] at hp
  apply hp hW
  intro u hu q hq hn _
  have hw := afloat_pos hq
  have e' (x) (hx : x ≠ 0) := he ((u,q.2.1⁻¹),x) hu ⟨inv_pos.mpr hw, hq.2⟩ hx
  exact ⟨engine_cd (by decide) hn hw.ne' (fun x hx => (e' x hx).2),
    engine_congr (fun x hx => (e' x hx).1)⟩

end Ham

theorem engines : EngineAPI where
  engine_eq e _ _ hL hs _ hu _ hn _ _ p := engine_eq e hu hn (hL _ hu) (hs _ hu) p
  engine_cd _ _ _ _ hk _ _ hr _ hn _ h := engine_cd hk hn hr h
  engine_zero := by
    intro e L s hL hs u hu v r z
    rw [engine_eq e hu (hat_eq (rad_n hu)).symm (hL z hu) (hs z hu), speed_zero]
  short := by
    intro P _ _ _ p L s F hcd hf hc H G
    have : CompleteSpace P := FiniteDimensional.complete ℝ P
    let W := fun _ : ℝ => (0.6 : ℝ)
    have test q t (hs : Front.Smooth ∞ F q) (hr : (H q).Ride 0 (F q) t W) :
        Ham.Test ∞ (pure ()) (fun _ => H) H 0 (fun _ => F) F t q := by
      refine Ham.engine_test (s := fun _ => s) (by decide) le_rfl
        tendsto_const_nhds hs.tends hr ?_
      intro z _ _ hu
      obtain ⟨hg,hl,h⟩ := hcd q z hu
      exact ⟨hg, hl, (h.of_le (by decide)).tendsCAt⟩
    have hr : (H p).Ride 0 (F p) 0 W := by
      rw [hc]
      refine Ham.Ride.refl (Front.regular_round _) ?_ ?_
      · intro y
        rw [Front.round_run]
        refine engine_cd (by decide) (nz (rad_hat _)) (by norm_num) ?_
        intro u hu z
        obtain ⟨hg,hl,h⟩ := hcd p z hu
        have hs : ContDiffAt ℝ ∞ (s p) z :=
          h.comp z (contDiffAt_const.prodMk contDiffAt_id)
        exact ⟨hg, hl.of_le (by decide), hs.of_le (by decide)⟩
      · intro y; norm_num [Ham.Afloat, W]
    constructor
    · have h := (test p 0 hf.self_of_nhds.1 hr).near_ride hr (fun _ _ => continuousAt_const)
      filter_upwards [continuousAt_fst.tendsto.eventually hf,
        (tendsto_const_pure.prodMk tendsto_id).eventually h] with z hz h
      have hr' := h hz.2.sphere
      exact ⟨(test _ _ hz.1 hr').tends.smooth, hr'⟩
    · intro n hn
      refine (d_fst (d_snd (hr.toCross.hasDerivAt n))).congr_deriv ?_
      simp [Ham.velocity, hc, hat_eq hn]

/-!
## Proof of front propagation on cells

`stable` applies stability in both stretched (short pulse) and ordinary
(fixed slab) cases. For the former, stretching the planar limiting
Hamiltonian shows it vanishes, so all fronts stand still across the pulse;
stability compares with that identity propagation. The recovered
propagation in the true (very short) pulse agrees exactly at its end by
the same stretching law for speeds.

On joined cells, `embed` realizes each piece of propagation exactly in
the larger propagation. This uses gauge invariance; the speeds only
need to match on the original slabs, not on time neighborhoods.
-/

section

open Block

variable {P ι : Type} {c : Cell P} {d : Cue P} {p : P}

lemma planar_zero (L : Pt → ℝ) (s : Pt → State)
    (hp : ∀ z, (s z).stretch 0 = s z) : engine 0 L s = 0 := by
  apply Ham.ext
  rintro ⟨v,z⟩
  have he := stretch_engine (zero_mul (1:ℝ)).symm
    (L := L) (L' := L) (s := s) (s' := s) (v := v) (v' := v) (z := z)
    (fun _ _ => ⟨rfl, (hp _).symm⟩)
  exact he.trans (by rw [zero_pow (by decide), zero_mul]; rfl)

private lemma ham_zero (hp : c.Planar) : c.ham 0 d p = 0 :=
  planar_zero _ _ (hp p)

private lemma squeeze {f : Front} {r : ℝ} (ht : 0 ≤ d.T) (hr : r ≠ 0)
    (h : c.Ride r d p f) :
    (c.squeeze r).Ride 1 (d.pulse r) p f ∧
      (c.squeeze r).front 1 (d.pulse r) p f (d.pulse r).T = c.front r d p f d.T := by
  have he (v z) : c.ham r d p (v,z) =
      r^2 * (c.squeeze r).ham 1 (d.pulse r) p (0+r^2*v,z) := by
    apply stretch_engine (mul_one r).symm
    intro u _
    simp [Cue.lapse, Scri.tilt, Cue.pulse, Cell.squeeze, Pt.v, Pt.w, Pt.u,
      hr, ← State.stretch_mul]
  have hg := h.push_global (W' := (c.squeeze r).top) ht _ _ (sq_pos_of_ne_zero hr)
    (by simp [Cell.squeeze, hr]) he
  simp only [zero_add] at hg
  exact ⟨hg.1, hg.2 _ ⟨ht, le_rfl⟩⟩

variable [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {n : ℕ} {x y : P → Face}

/-- Cell field information needed for propagation. -/
lemma cell_fields {e} (hc : c.Plays n K e d x y) :
    ∀ᶠ p in 𝓝ˢ K, ∀ z ∈ (c.box d).set,
      (c.u p z).Good z.w (d.lapse z) ∧
      ContDiffAt ℝ ∞ d.lapse z ∧ ContDiffAt ℝ n (c.u p) z := by
  filter_upwards [hc.solves] with p hp z hz
  exact ⟨(hp.onSet _ hz).full.good,
    Scri.contDiffAt_lapse hc.good.cdL.contDiffAt hz.2.2, hp.cd _ hz⟩

/-- Common stability argument before squeezing or choosing final-front representatives. -/
private lemma stable [FiniteDimensional ℝ P] {k m : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    {l : Filter ι} (hK : IsCompact K)
    {C} (hc : Cell.Strong n K d l C c)
    (htop : ∀ᶠ i in l, (C i).top = c.top)
    {e} (hv : c.Plays m K e d x y)
    {r : ι → ℝ} {r₀} (he : Tendsto r l (𝓝 r₀))
    {F : ι → P → Front} {f}
    (hf : ∀ p ∈ K, Front.Tends k l F f p)
    (hf' : ∀ᶠ i in l, ∀ᶠ p in 𝓝ˢ K, (F i p).OnSphere)
    (hr : ∀ p ∈ K, c.Ride r₀ d p (f p)) :
    (∀ᶠ i in l, ∀ᶠ p in 𝓝ˢ K, (C i).Ride (r i) d p (F i p)) ∧
    ∀ p ∈ K, Ham.Test k l (fun i => (C i).ham (r i) d) (c.ham r₀ d) 0 F f d.T p := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  have test p (hp : p ∈ K) :
      Ham.Test k l (fun i => (C i).ham (r i) d) (c.ham r₀ d) 0 F f d.T p := by
    unfold Cell.ham
    refine Ham.engine_test (by exact_mod_cast hk)
      (by exact_mod_cast (show (k:ℕ∞) ≤ ⊤ from le_top)) he (hf p hp) (hr p hp) ?_
    rw [uIcc_of_le hv.good.pos.le]
    intro z ht hw hu
    have hz : z ∈ (c.box d).set := ⟨ht, Ioo_subset_Icc_self hw, hu⟩
    have hg := (cell_fields hv).self_of_nhdsSet _ hp z hz
    exact ⟨hg.1, hg.2.1,
      (hc (p,z) ⟨hp,hz⟩).self_of_nhds.of_le (by exact_mod_cast hn)⟩
  refine ⟨?_, test⟩
  have h : ∀ᶠ i in l, ∀ᶠ p in 𝓝ˢ K, (F i p).OnSphere →
      ((C i).ham (r i) d p).Ride 0 (F i p) d.T c.top := by
    apply around hK
    intro p hp
    apply (test p hp).ride (hr p hp)
    rw [uIcc_of_le hv.good.pos.le]
    exact fun u hu => (hv.box.cd_top _ hu).self_of_nhds.continuousAt
  filter_upwards [htop, hf', h] with i ht hf h
  filter_upwards [hf, h] with p hf h
  rw [Cell.Ride, ht]
  exact h hf

private lemma embed (hn : 3 ≤ n) (hc : c.Valid n K d x y)
    {a : Cell P} {e : Cue P} (he : 0 ≤ e.T) (s : ℝ)
    (hs : ∀ v ∈ Icc 0 e.T, s+v ∈ Icc 0 d.T)
    (hm : ∀ v ∈ Icc 0 e.T, e.L v = d.L (s+v))
    (hj : (c.later s).Covers a K e)
    {f g} (ha : a.Rides e K f g) :
    ∀ᶠ p in 𝓝ˢ K,
      (c.ham 1 d p).Ride s (f p) (s+e.T) c.top ∧
      (c.ham 1 d p).advance s (f p) (s+e.T) = g p ∧
      ∀ v ∈ Icc 0 e.T,
        (c.ham 1 d p).advance s (f p) (s+v) = a.front 1 e p (f p) v := by
  filter_upwards [cell_fields hc, hj.eq, ha] with p hd hj' ha'
  obtain ⟨hr,heq⟩ := ha'.1.embed (L' := d.lapse) (s' := c.u p) (W' := c.top) he s hj.le (by
    intro z ht hw hu z'
    have hL : e.lapse z = d.lapse z' := by
      change Scri.aim (e.L z.v) _ = Scri.aim (d.L (s+z.v)) _
      rw [hm _ ht]
    have hz : z ∈ (a.box e).set := ⟨ht, Ioo_subset_Icc_self hw, hu⟩
    obtain ⟨hg,hl,hcd⟩ := hd z' ⟨hs _ ht, ⟨hw.1.le, hw.2.le.trans (hj.le _ ht)⟩, hu⟩
    exact ⟨⟨hL, (hj' hz).symm⟩, hg, hl.of_le (by decide), hcd.of_le (by exact_mod_cast hn)⟩)
  exact ⟨hr, (heq _ ⟨he, le_rfl⟩).trans ha'.2, heq⟩

theorem cells : CellAPI where
  joined := by
    intro P _ _ K a b c d e f g h ha hb hd he hm n x y hn hc hj
    have left : ∀ᶠ p in 𝓝ˢ K,
        (c.ham 1 (d.concat e) p).Ride 0 (f p) d.T c.top ∧
        (c.ham 1 (d.concat e) p).advance 0 (f p) d.T = g p := by
      have h0 : c.later 0 = c := by
        cases c
        simp [Cell.later, Pt.v, Pt.w, Pt.u]
      have h1 v (hv : v ∈ Icc 0 d.T) : 0 + v ∈ Icc 0 (d.T + e.T) := by
        rw [zero_add]
        exact ⟨hv.1, hv.2.trans (le_add_of_nonneg_right he.pos.le)⟩
      have h2 v (hv : v ∈ Icc 0 d.T) : d.L v = (d.concat e).L (0 + v) := by
        rcases hv.2.eq_or_lt with rfl|hv
        · simpa [Cue.concat, Cue.finish, Cue.start] using hm
        · simp [Cue.concat, hv]
      have hl := embed hn hc hd.pos.le 0 h1 h2 (by rw [h0]; exact hj.first) ha
      simp only [zero_add] at hl
      exact hl.mono fun _ hp => ⟨hp.1, hp.2.1⟩
    have h1 v (hv : v ∈ Icc 0 e.T) : d.T + v ∈ Icc 0 (d.T + e.T) :=
      ⟨add_nonneg hd.pos.le hv.1, by gcongr; exact hv.2⟩
    have h2 v (hv : v ∈ Icc 0 e.T) : e.L v = (d.concat e).L (d.T + v) := by
      simp [Cue.concat, not_lt_of_ge hv.1]
    have right := embed hn hc he.pos.le d.T h1 h2 hj.last hb
    rw [Cell.Rides, ← eventually_and]
    filter_upwards [left,right] with p hl hr
    have both := hl.1.trans (show (c.ham 1 (d.concat e) p).Ride d.T _ (d.T + e.T) c.top
      from by rw [hl.2]; exact hr.1)
    rw [hl.2] at both
    exact ⟨⟨both.1, (both.2 _ right_mem_uIcc).trans hr.2.1⟩, fun v hv =>
      (both.2 _ (Icc_subset_uIcc
        ⟨le_add_of_nonneg_right hv.1, by gcongr; exact hv.2⟩)).trans (hr.2.2 v hv)⟩
  stable := by
    intro P ι _ _ _ k n hk hn l K hK C c d hc ht F f hf hf' m x y hv g hr
    have : CompleteSpace P := FiniteDimensional.complete ℝ P
    unfold Cell.Rides at hr
    obtain ⟨h,test⟩ := stable hk hn hK hc ht hv tendsto_const_nhds hf hf'
      (fun p hp => (hr.self_of_nhdsSet p hp).1)
    refine ⟨h.mono (fun _ hi => hi.mono (fun _ hp => ⟨hp,rfl⟩)), ?_, ?_⟩
    · intro p hp
      exact (test p hp).tends_fixed.congr (Eventually.of_forall fun _ => rfl)
        ((eventually_nhdsSet_iff_forall.mp hr p hp).mono fun _ h => h.2)
    · exact fun p hp _ ht => ((test p hp).sub (Icc_subset_uIcc ht)).tends
  pulse := by
    intro P ι _ _ _ k n hk hn l K hK C c d hc ht F f hf hf' m x y hv hp hr hw r he
    have : CompleteSpace P := FiniteDimensional.complete ℝ P
    have hd : 0 ≤ d.T := hv.good.pos.le
    have h0 p (hp' : p ∈ K) : c.Ride 0 (d.amp 0) p (f p) := by
      rw [Cell.Ride, ham_zero hp]
      refine ⟨Ham.cross_zero (hr p hp'), ?_⟩
      intro u hu y'
      change u ∈ uIcc 0 d.T at hu
      rw [uIcc_of_le hd] at hu
      rw [Ham.advance_zero]
      exact ⟨(hw p hp' y').1, (hw p hp' y').2 u hu⟩
    obtain ⟨h,test⟩ := stable (d := d.amp 0) hk hn hK hc ht hv
      (he.mono_right nhdsWithin_le_nhds) hf hf' h0
    refine ⟨fun i p => (C i).front (r i) d p (F i p) d.T, ?_, ?_⟩
    · filter_upwards [h, he.eventually self_mem_nhdsWithin] with i hi he
      exact hi.mono fun _ hp => squeeze hd he hp
    · intro p hp'
      apply (test p hp').tends_fixed.congr (Eventually.of_forall fun _ => rfl)
      exact Eventually.of_forall fun _ => by simp only [ham_zero hp, Ham.advance_zero]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge
