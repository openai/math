module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Obstruction
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.WaveFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

/-!
# Single-voice test

Point jets of a high-frequency beam are modeled by jets of a plane wave.
This tests any TT polarization, over an open direction patch of null covectors.

Also prepare calculus for testing beats.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow BJ
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Probe

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom _root_.Filter
open _root_.Matrix
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open SmoothBranching.Rig.Pulse (action TT e₀)

lemma pitchCov_eq (s v) : pitchCov s v = v.freq • wav (met s.g s.x) v.p :=
  (path s v 0).covector_event

/-! ## Access through an aperture -/

def Access (s : Scene) (k : V 4) : Prop :=
  ∃ (p : V 3) (f : ℝ), rad p * rad s.x = 1 ∧ Runs s.α s.p s.g s.ν s.x s.Y s.Z p ∧ f ≠ 0 ∧
    f • wav (met s.g s.x) p = k

variable {s : Scene} {F : Mat 4 4}

lemma Access.smul {k : V 4} {a : ℝ} (h : Access s k) (ha : a ≠ 0) : Access s (a • k) := by
  obtain ⟨p, f, b, r, n, rfl⟩ := h
  exact ⟨p, _, b, r, mul_ne_zero ha n, (smul_smul ..).symm⟩

lemma Access.voice {k L H} (h : Access s k) (l : k ⬝ᵥ L s.x ≠ 0)
    (p : cx (einSymbol (s.g s.x) k) *ᵥ H = 0) (a : cx (axial (L s.x)) *ᵥ H = 0) :
    ∃ v, Script s v ∧ pitchCov s v = k ∧ v.L = L ∧ v.H = H := by
  obtain ⟨q, f, b, ⟨B, Q, g, i, c, r⟩, n, e⟩ := h
  let v : Voice := ⟨q, f, B, Q, L, H⟩
  have k : pitchCov s v = k := (pitchCov_eq ..).trans e
  refine ⟨v, ⟨b, n, g, i, c, fun t y => ⟨(r t y).1, (r t y).2.1⟩,
    fun t y => (r t y).2.2.1, fun t y => (r t y).2.2.2, ?_, ?_⟩, k, rfl, rfl⟩
  · rwa [k]
  · rw [k]
    exact ⟨p, a⟩

private lemma access_pos (h : WaveFrame (eta 4) (met s.g s.x) F)
    (a : Aperture s.α s.p s.g s.ν s.x s.Y s.Z) :
    ∃ w : V 3, rad w = 1 ∧ ∀ᶠ w' in 𝓝 w, rad w' = 1 → Access s (Polar.covector F w') := by
  obtain ⟨p, b, g⟩ := a.sky
  have hp : p ≠ 0 := by rintro rfl; simp at b
  have hx : 0 < rad s.x := rad_pos_iff.mpr fun e => by rw [e] at b; simp at b
  let q := WaveFrame.back (met s.g s.x) F p
  have hq : 0 < rad q := rad_pos_iff.mpr (h.back_ne hp)
  let w := -((rad q)⁻¹ • q)
  have hw : rad w = 1 := by
    rw [rad_neg, rad_smul, abs_of_pos (inv_pos.mpr hq), inv_mul_cancel₀ hq.ne']
  refine ⟨w, hw, ?_⟩
  let z (w : V 3) := WaveFrame.push (eta 4) F (-w)
  let r (w : V 3) := rad (z w) * rad s.x
  have ne (w : V 3) (h : rad w = 1) : -w ≠ 0 :=
    rad_pos_iff.mp (by rw [rad_neg, h]; exact zero_lt_one)
  have hr (w : V 3) (e : rad w = 1) : 0 < r w := mul_pos (rad_pos_iff.mpr (h.push_ne (ne w e))) hx
  have cz : ContinuousAt z w :=
    (WaveFrame.cd_push (n := 0) contDiffAt_const contDiffAt_const contDiffAt_id.neg
    h.source h.det_ne (ne w hw)).continuousAt
  have cr : ContinuousAt r w := (continuous_rad.continuousAt.comp cz).mul continuousAt_const
  have e : (r w)⁻¹ • z w = p := by
    unfold r z w q
    rw [neg_neg, WaveFrame.push_smul _ _ _ (inv_pos.mpr hq).le, h.push_back,
      rad_smul, abs_of_pos (inv_pos.mpr hq), mul_assoc, b,
        mul_one, inv_smul_smul₀ (inv_pos.mpr hq).ne']
  have t : Tendsto (fun w => (r w)⁻¹ • z w) (𝓝 w) (𝓝 p) := e ▸ (cr.inv₀ (hr w hw).ne').smul cz
  filter_upwards [t.eventually g] with w g k
  have P := hr w k
  have e : rad ((r w)⁻¹ • z w) * rad s.x = 1 := by
    rw [rad_smul, abs_of_pos (inv_pos.mpr P), mul_assoc, inv_mul_cancel₀ P.ne']
  exact ⟨_, _, e, g e, P.ne', by rw [wav_smul _ _ (inv_pos.mpr P).le, smul_inv_smul₀ P.ne',
    h.wav_push, WaveFrame.wav_eta, rad_neg, k]; rfl⟩

/-- In any Lorentz frame, we can access an open patch on the direction sphere.
Sign reversal, if needed, is absorbed in the real frequency. -/
lemma access (h : Sliced (met s.g s.x)) (f : pull (met s.g s.x) F = eta 4)
    (a : Aperture s.α s.p s.g s.ν s.x s.Y s.Z) :
    ∃ w : V 3, rad w = 1 ∧ ∀ᶠ w' in 𝓝 w, rad w' = 1 → Access s (Polar.covector F w') := by
  have ne : F 0 0 ≠ 0 := by
    intro z
    have m : bil (met s.g s.x) (F.col 0) (F.col 0) < 0 := by
      rw [← mulVec_single_one, ← bil_pull, f, bil_single, eta_zero]
      simp
    rw [h.spacelikeTime _ m.le z] at m
    simp [bil] at m
  rcases lt_or_gt_of_ne ne.symm with k | k
  · exact access_pos (.of_eta h zero_lt_one (by rwa [one_smul]) k) a
  have g : WaveFrame (eta 4) (met s.g s.x) (-F) := by
    refine .of_eta h zero_lt_one ?_ (neg_pos.mpr k)
    simp [← f, pull]
  obtain ⟨w, r, t⟩ := access_pos g a
  refine ⟨w, r, t.mono fun w m e => ?_⟩
  have inv : (-F)⁻¹ = -F⁻¹ := by simpa using mat_inv_real_smul (-1) F
  simpa [Polar.covector, inv, neg_mulVec] using (m e).smul (show (-1 : ℝ) ≠ 0 by norm_num)

lemma extendAxis {x : V 4} {L : VField} {n : ℕ} (hx : x ≠ 0) (h : ContDiffAt ℝ n L x) :
    ∃ f, f =ᶠ[𝓝 x] L ∧ IsCd n f ∧ HasCompactSupport f ∧ tsupport f ⊆ X := by
  obtain ⟨r, p, b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_X.eventually_mem hx).and (h.eventually (by simp)))
  let g : ContDiffBump x := ⟨r / 2, r, half_pos p, half_lt_self p⟩
  let G : V 4 → ℝ := g
  have s : tsupport (G • L) ⊆ Metric.closedBall x r :=
    (tsupport_smul_subset_left g L).trans (le_of_eq g.tsupport_eq)
  have u : tsupport (G • L) ⊆ X := fun _ m => (b (s m)).1
  refine ⟨G • L, ?_, ⟨?_, ?_⟩, g.hasCompactSupport.smul_right, u⟩
  · simpa using! g.eventuallyEq_one.smul (EventuallyEq.refl (𝓝 x) L)
  · exact image_eq_zero_of_notMem_tsupport (fun m => u m rfl)
  · intro y _
    by_cases m : y ∈ tsupport (G • L)
    · have c : ContDiff ℝ (n : ℕ∞) g := g.contDiff
      exact c.contDiffAt.smul (b (s m)).2
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp m)

lemma VoiceCd.of_le {j k v} (h : VoiceCd k v) (e : j ≤ k) : VoiceCd j v :=
  ⟨h.1.of_le (by exact_mod_cast e), h.2⟩

structure Face where
  c : Ch
  y : V 4
  E : Mat 4 4

namespace Face

variable (e : Face)

def frame := Cyl.frame e.c e.y
def ρ := Real.exp (-(scaleLog e.c e.y))

def physical := e.frame * e.E

def pitch (w : V 3) := e.ρ • Polar.covector e.physical w

def encode (H : Ten ℝ) := Pulse.action e.physical⁻¹ *ᵥ H

structure At (s : Scene) : Prop where
  base : place e.c e.y = s.x
  frame : pull (back e.c s.g e.y) e.E = eta 4

lemma collapse : e.physical⁻¹ * e.frame = e.E⁻¹ := by
  rw [physical, Matrix.mul_inv_rev, Matrix.mul_assoc,
    mat_inv_mul (show e.frame.det ≠ 0 from frame_det _ _), Matrix.mul_one]

lemma send (w : V 3) (u : V 4) :
    e.pitch w ⬝ᵥ fderiv ℝ (place e.c) e.y u = Polar.covector e.E w ⬝ᵥ u := by
  rw [pitch, smul_dotProduct, ← dotProduct_smul, ← jacmat_mulVec, ← smul_mulVec,
    Polar.pair, mulVec_mulVec]
  change tx 1 (-w) ⬝ᵥ (e.physical⁻¹ * e.frame) *ᵥ u = _
  rw [collapse, Polar.pair]

lemma decode (H : Ten ℝ) :
    pull (mat (e.encode H)) e.frame = pull (mat H) e.E⁻¹ := by
  rw [encode, Pulse.mat_action, ← pull_mul, collapse]

variable {e}

lemma At.physical (h : e.At s) :
    pull (mat (s.g s.x)) e.physical = eta 4 := by
  rw [Face.physical, pull_mul, ← h.base]
  exact h.frame

lemma At.access (h : e.At s) (g : Good s.g)
    (a : Aperture s.α s.p s.g s.ν s.x s.Y s.Z) :
    ∃ w : V 3, rad w = 1 ∧ ∀ᶠ w' in 𝓝 w, rad w' = 1 → Access s (e.pitch w') := by
  obtain ⟨w, r, t⟩ := Gaussian.access (g _ (h.base ▸ place_ne _ _)) h.physical a
  exact ⟨w, r, t.mono fun _ m k => (m k).smul (Real.exp_pos _).ne'⟩
end Face

abbrev clearC (H : Ten ℝ) := packC (H, 0)

lemma real_clearC (H : Ten ℝ) : realPart (clearC H) = H := rfl

lemma clear_pol {m : Type} {A : Matrix m (Fin 10) ℝ} {H : Ten ℝ}
    (h : A *ᵥ H = 0) (z : ℂ) : cx A *ᵥ (z • clearC H) = 0 := by
  rw [mulVec_smul, clearC, Polar.cx_pack_zero h (mulVec_zero _), smul_zero]

structure Plane extends Face where
  w : V 3
  H : Ten ℝ

namespace Plane

structure Valid (s : Scene) (e : Plane) : Prop extends e.toFace.At s where
  access : Access s (e.pitch e.w)
  unit : rad e.w = 1
  tt : TT e.w e.H

variable {e : Plane}

def color (j : ℕ) : ℂ := (Complex.I ^ j)⁻¹

structure Sent (s : Scene) (e : Plane) (v : Voice) (j : ℕ) : Prop where
  pitch : pitchCov s v = e.pitch e.w
  tensor : v.H = color j • clearC (e.encode e.H)

lemma Valid.send (h : Valid s e) (k j : ℕ) :
    ∃ v, Script s v ∧ VoiceCd k v ∧ Sent s e v j := by
  obtain ⟨L, u, g⟩ := extendAxis (L := fun _ => e.physical *ᵥ e₀) (n := k)
    (show s.x ≠ 0 by rw [← h.base]; exact place_ne _ _) contDiffAt_const
  have d := (Polar.det_frame h.physical).1
  have p : e.pitch e.w ⬝ᵥ L s.x ≠ 0 := by
    rw [u.self_of_nhds, Face.pitch, smul_dotProduct, Polar.time d, smul_eq_mul, mul_one]
    exact Real.exp_ne_zero _
  have w := h.access.voice p
    (clear_pol (Polar.tt_symbol h.physical h.unit h.tt _) (color j))
    (clear_pol (by rw [u.self_of_nhds]; exact Polar.frame_axial d h.tt.time) _)
  obtain ⟨v, s, t, l, r⟩ := w
  subst L
  exact ⟨v, s, g, t, r⟩

end Plane

/-! ## Word derivatives -/

section
variable {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {n j i : ℕ} {f g : E → A} {x : E}

/-- Derivative tested on a word. -/
def tap (v : Fin i → E) (f : E → A) (x : E) := iteratedFDeriv ℝ i f x v

@[simp] lemma tap_zero (v : Fin 0 → E) : tap v f x = f x := iteratedFDeriv_zero_apply _

variable (v : Fin i → E)

lemma tap_map (hf : ContDiffAt ℝ i f x) (L : A →L[ℝ] B) :
    tap v (fun y => L (f y)) x = L (tap v f x) := by
  change iteratedFDeriv ℝ i (L ∘ f) x v = _
  rw [L.iteratedFDeriv_comp_left hf le_rfl]
  rfl

lemma tap_smul (hf : ContDiffAt ℝ i f x) (c : ℝ) :
    tap v (c • f) x = c • tap v f x := tap_map v hf (c • ContinuousLinearMap.id ℝ A)

lemma tap_congr (e : f =ᶠ[𝓝 x] g) : tap v f x = tap v g x := by
  unfold tap
  rw [(e.iteratedFDeriv ℝ i).self_of_nhds]

lemma tap_sub (hf : ContDiffAt ℝ i f x) (hg : ContDiffAt ℝ i g x) :
    tap v (f - g) x = tap v f x - tap v g x := by
  unfold tap
  rw [iteratedFDeriv_sub_apply hf hg]
  rfl

lemma tap_succ (v : Fin (i + 1) → E) (hf : ContDiffAt ℝ (i + 1 : ℕ) f x) :
    tap v f x = tap (Fin.init v) (fun y => fderiv ℝ f y (v (Fin.last i))) x := by
  rw [tap, iteratedFDeriv_succ_apply_right]
  exact (tap_map _ (hf.fderiv_right (by simp))
    (ContinuousLinearMap.apply ℝ A (v (Fin.last i)))).symm

variable [FiniteDimensional ℝ E]

variable (E) in
abbrev Tap (j : ℕ) := Σ i : Fin (j + 1), Fin i.val → Fin (Module.finrank ℝ E)

def Tap.ord (t : Tap E j) := t.1.val

def Tap.letters (t : Tap E j) : Fin t.ord → E := fun i => Module.finBasis ℝ E (t.2 i)

omit [FiniteDimensional ℝ E] in lemma Tap.le (t : Tap E j) :
    t.ord ≤ j := Nat.lt_succ_iff.mp t.1.isLt

/-- Jet bundle indexed by basis words. -/
def taps (j : ℕ) (f : E → A) (x : E) (t : Tap E j) := tap t.letters f x

lemma taps_sub (hf : ContDiffAt ℝ j f x) (hg : ContDiffAt ℝ j g x) :
    taps j (f - g) x = taps j f x - taps j g x :=
  funext fun t => tap_sub _ (hf.of_le (by exact_mod_cast t.le)) (hg.of_le (by exact_mod_cast t.le))

lemma taps_smul (hf : ContDiffAt ℝ j f x) (c : ℝ) :
    taps j (c • f) x = c • taps j f x :=
  funext fun t => tap_smul _ (hf.of_le (by exact_mod_cast t.le)) c

variable {F : B → E → A} {m : B}

lemma taps_cd (h : Probe.Joint (j + n) F m x) :
    ContDiffAt ℝ n (fun p => taps j (F p) x) m :=
  contDiffAt_pi.mpr fun t =>
    (ContinuousMultilinearMap.apply ℝ _ A t.letters).contDiff.contDiffAt.comp m
    (h.iter (Nat.add_le_add t.le le_rfl)).param

lemma taps_jet [FiniteDimensional ℝ A] (h : Probe.Joint (j + 2) F m x)
    (c : ContDiffAt ℝ j f x)
    {D : Dot m} (d : D.Has (fun p => taps j (F p) x) (taps j f x)) : D.Jet j F f x := by
  refine ⟨h, c, fun i hi => ?_⟩
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => Module.finBasis ℝ E)
  intro w
  let t : Tap E j := ⟨⟨i, Nat.lt_succ_iff.mpr hi⟩, w⟩
  have k := D.has (h.iter (show i + 2 ≤ j + 2 by omega)).param
  exact (k.clm (ContinuousMultilinearMap.apply ℝ _ A t.letters)).unique
    (d.clm (ContinuousLinearMap.proj t))
end

section
variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
  {i j : ℕ} (x : E) (L : E →L[ℝ] ℝ) (a : A)

lemma tap_power (v : Fin i → E) (le : i ≤ j) :
    tap v (fun y => L (y - x) ^ j • a) x =
      if i = j then (j.factorial * ∏ k, L (v k)) • a else 0 := by
  induction i generalizing j with
  | zero =>
    cases j <;> simp
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [tap_succ _ (by fun_prop)]
      let c : ℝ := (j + 1) * L (v (Fin.last i))
      have d (y : E) : HasFDerivAt (fun z => L (z - x)) L y := by
        exact (L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x))
      have e : (fun y => fderiv ℝ (fun z => L (z - x) ^ (j + 1) • a) y (v (Fin.last i))) =
        c • (fun y => L (y - x) ^ j • a) := by
        funext y
        rw [(((d y).pow (j + 1)).smul_const a).fderiv]
        simp [c, smul_smul]
        rw [mul_right_comm]
      rw [e, tap_smul _ (by fun_prop), ih _ (Nat.le_of_succ_le_succ le)]
      simp only [Nat.succ.injEq]
      split
      · subst j
        rw [Fin.prod_univ_castSucc, Nat.factorial_succ, smul_smul]
        congr 1
        simp only [c, Fin.init, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
      · rw [smul_zero]
end

/-! ## Zoom at a point -/

section
variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
  {i : ℕ}

/-- View at scale r. -/
def lens (r : ℝ) (f : E → A) (x y : E) := f (x + r • y)

section
variable {x : E} {f : E → A} (r : ℝ)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
@[simp] lemma lens_zero : lens r f x 0 = f x := by simp [lens]

lemma lens_cd (h : ContDiffAt ℝ i f x) : ContDiffAt ℝ i (lens r f x) 0 := by
  have g : ContDiffAt ℝ i (fun y => x + r • y) (0 : E) := by fun_prop
  exact ContDiffAt.comp (g := f) 0 (by simpa using h) g

lemma of_lens_cd {r : ℝ} (h : ContDiffAt ℝ i (lens r f x) 0) (ne : r ≠ 0) : ContDiffAt ℝ i f x := by
  have g : ContDiffAt ℝ i (fun y => r⁻¹ • (y - x)) x := by fun_prop
  simpa [Function.comp_def, lens, smul_inv_smul₀ ne] using
    ContDiffAt.comp (g := lens r f x) x (by simpa using h) g

lemma lens_deriv (h : ContDiffAt ℝ 1 f x) :
    ∀ᶠ y in 𝓝 0, HasFDerivAt (lens r f x) (r • lens r (fderiv ℝ f) x y) y := by
  have t : Tendsto (fun y => x + r • y) (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt] using! (continuousAt_const (y := x)).add
      ((continuousAt_id (x := (0 : E))).const_smul r)
  filter_upwards [t.eventually (h.eventually (by decide))] with y k
  have d := (k.differentiableAt (by decide)).hasFDerivAt.comp y
    (((hasFDerivAt_id y).const_smul r).const_add x)
  simpa using! d

lemma lens_tap (h : ContDiffAt ℝ i f x) (v : Fin i → E) :
    tap v (lens r f x) 0 = r ^ i • tap v f x := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [tap_succ _ (lens_cd _ h), tap_succ _ h]
    let g := fun y => fderiv ℝ f y (v (Fin.last i))
    have k : ContDiffAt ℝ i g x := (h.fderiv_right (by simp)).clm_apply contDiffAt_const
    have e : (fun y => fderiv ℝ (lens r f x) y (v (Fin.last i))) =ᶠ[𝓝 0] r • lens r g x := by
      filter_upwards [lens_deriv r (h.of_le (by simp))] with y hy
      rw [hy.fderiv]
      rfl
    rw [tap_congr _ e, tap_smul _ (lens_cd _ k), ih k, smul_smul, pow_succ']
end

lemma tap_bound {β : Budget} {f : Hy (E → A)} {x : Hy E} {B : Hy ℝ}
    (h : AllJetAt β B f x) (v : Fin i → E) : ‖tap v f x‖ ≲[β] B := by
  induction i generalizing f with
  | zero => simpa using h.val
  | succ i ih =>
    have k := ih (h.fderiv.map (ContinuousLinearMap.apply ℝ A (v (Fin.last i)))) (Fin.init v)
    have e := ((h (i + 1)).1).mono fun c => tap_succ v c
    exact Budget.Bound.trans (.of_ev_eq (e.mono fun t => congrArg norm t)) k

variable [Zoom] [Depth] [Early] [Slow] {f : Hy (E → A)} {x : Hy E} {B : Hy ℝ}

lemma lens_jet (h : AllJetAt subp B f x) :
    AllJetAt subp B (lens r f x) 0 := by
  apply AllJetAt.comp_centered (f := fun y => x + r • y) (g := f)
  · simpa using h
  · simp only [smul_zero, add_zero, add_sub_cancel_left]
    bjet [pitch]

omit [Zoom] [Depth] [Early] [Slow] in
lemma all_deriv {g : Hy (E → E →L[ℝ] A)} {β : Budget}
    (k : AllJetAt β B g x) (a : ‖f x‖ ≲[β] B)
    (e : Ev (∀ᶠ y in 𝓝 x, HasFDerivAt f (g y) y)) : AllJetAt β B f x :=
  fun i => (JetAt.of_hasFDerivAt (k i) a e).of_le (.of_forall (Nat.le_succ _))

lemma lens_freeze (h : AllJetAt subp 1 f x) :
    AllJetAt subp r (fun y => lens r f x y - f x) 0 :=
  all_deriv (g := fun y => r • lens r (fderiv ℝ f) x y)
    (by bjet [lens_jet h.fderiv]) (by simp; ugrow [])
    ((h 1).1.mono fun c => (lens_deriv _ (by simpa using c)).mono fun _ d => d.sub_const _)

lemma lens_linearize (h : AllJetAt subp 1 f x) :
    AllJetAt subp r (fun y => r⁻¹ • (lens r f x y - f x) - fderiv ℝ f x y) 0 := by
  refine all_deriv (lens_freeze h.fderiv) (by simp; ugrow []) ?_
  filter_upwards [(h 1).1, pitch.1] with _ c ne
  filter_upwards [lens_deriv r (by simpa using c)] with y d
  simpa [inv_smul_smul₀ ne.ne'] using!
    ((d.sub_const (f x)).const_smul r⁻¹).sub ((fderiv ℝ f x).hasFDerivAt)

variable {φ : Hy (E → ℂ)}

omit [Zoom] [Depth] [Early] [Slow] in
lemma exp_jet {β : Budget} (h : AllJetAt β 1 φ x) (z : Ev (φ x = 0)) :
    AllJetAt β 1 (fun y => Complex.exp (φ y)) x :=
  h.comp_left ((AllJetAt.of_near Complex.contDiff_exp.contDiffAt tendsto_const_nhds).congr_point
    (z.mono Eq.symm))

lemma exp_flat (h : AllJetAt subp r φ x) (z : Ev (φ x = 0)) :
    AllJetAt subp r (fun y => Complex.exp (φ y) - 1) x := by
  have k := exp_jet (h.mono (by ugrow [pitch])) z
  apply all_deriv (g := fun y => Complex.exp (φ y) • fderiv ℝ φ y)
  · bjet [k, h.fderiv]
  · exact Budget.Bound.trans (.of_ev_eq (z.mono fun e => by rw [e]; simp))
      (show 0 ≲[subp] r by ugrow [])
  · filter_upwards [(h 1).1] with _ c
    filter_upwards [c.eventually (by decide)] with y d
    exact (d.differentiableAt (by decide)).hasFDerivAt.cexp.sub_const 1

/-- Straight wave seen through the lens (including central value). -/
def photo (r : ℝ) (φ : E → ℂ) (x y : E) :=
  cis r (φ x) * Complex.exp (Complex.I * fderiv ℝ φ x y)

structure Chiaroscuro (φ : Hy (E → ℂ)) (x : Hy E) : Prop where
  slow : AllJetAt subp 1 φ x
  sign : Ev (0 ≤ (φ x).im)

namespace Chiaroscuro

variable (h : Chiaroscuro φ x)
include h

lemma size : ‖cis r (φ x)‖ ≲[subp] 1 := by
  have m : Ev (0 ≤ ‖cis r (φ x)‖ ∧ ‖cis r (φ x)‖ ≤ 1) := by
    filter_upwards [pitch.1, h.sign] with _ p z
    refine ⟨norm_nonneg _, ?_⟩
    simpa [cis, Complex.norm_exp] using div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr z) p.le
  ugrow [m]

lemma photo_jet : AllJetAt subp 1 (photo r φ x) 0 := by
  have k : AllJetAt subp 1 (fun y => Complex.I * fderiv ℝ φ x y) 0 := by bjet [h.slow.fderiv.val]
  unfold photo
  bjet [exp_jet k (.of_forall (by simp)), h.size]

lemma error : AllJetAt subp r (fun y => cis r (lens r φ x y) - photo r φ x y) 0 := by
  let e : Hy (E → ℂ) := fun y => Complex.I * (r⁻¹ • (lens r φ x y - φ x) - fderiv ℝ φ x y)
  have k : AllJetAt subp r e 0 := by unfold e; bjet [lens_linearize h.slow]
  have t : AllJetAt subp r (fun y => photo r φ x y * (Complex.exp (e y) - 1)) 0 := by
    bjet [photo_jet h, exp_flat k (.of_forall (by simp [e]))]
  refine t.congr (.of_forall (.of_forall fun y => ?_))
  dsimp only
  rw [mul_sub, mul_one]
  congr 1
  rw [photo, cis, cis, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold e
  rw [Complex.real_smul, Complex.ofReal_inv]
  ring

lemma wave [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A] (hf : AllJetAt subp 1 f x) :
    AllJetAt subp r (fun y => cis r (lens r φ x y) • lens r f x y - photo r φ x y • f x) 0 := by
  have k : AllJetAt subp r (fun y => (cis r (lens r φ x y) - photo r φ x y) • lens r f x y +
    photo r φ x y • (lens r f x y - f x)) 0 := by
    bjet [h.error, h.photo_jet, lens_jet hf, lens_freeze hf]
  simpa [smul_sub, sub_smul] using k
end Chiaroscuro

end

section
variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
  {i j : ℕ}

lemma tap_exp (L : E →L[ℝ] ℂ) (c : ℂ) (v : Fin i → E) :
    tap v (fun y => c * Complex.exp (L y)) 0 = c * ∏ k, L (v k) := by
  induction i generalizing c with
  | zero => simp
  | succ i ih =>
    have e : (fun y => fderiv ℝ (fun z => c * Complex.exp (L z)) y (v (Fin.last i))) =
      (fun y => (c * L (v (Fin.last i))) * Complex.exp (L y)) := by
      funext y
      rw [(L.hasFDerivAt.cexp.const_mul c).fderiv]
      simp
      ring
    rw [tap_succ _ (by fun_prop), e, ih, Fin.prod_univ_castSucc]
    simp only [Fin.init]
    ring

def imprint (φ : E → ℂ) (x : E) (v : Fin i → E) := Complex.I ^ i * ∏ k, fderiv ℝ φ x (v k)

lemma tap_photo (r : ℝ) (φ : E → ℂ) (x : E) (v : Fin i → E) :
    tap v (photo r φ x) 0 = cis r (φ x) * imprint φ x v := by
  simpa [imprint, Finset.prod_mul_distrib, photo] using!
    tap_exp (Complex.I • fderiv ℝ φ x) (cis r (φ x)) v

variable [Zoom] [Depth] [Early] [Slow]

variable {f g : Hy (E → A)} {x : Hy E} {B : Hy ℝ}

/-- After multiplying by the j-th power of wavelength, the through-j jet to
leading order lives wholly in the j-th derivatives. -/
lemma scale_tap (safe : r ≲[subp] B)
    (model : AllJetAt subp 1 g 0)
    (err : AllJetAt subp B (fun y => lens r f x y - g y) 0)
    (v : Fin i → E) (le : i ≤ j) :
    dist (r ^ j • tap v f x) (if i = j then tap v g 0 else 0) ≲[subp] B := by
  have m : ‖r ^ i • tap v f x - tap v g 0‖ ≲[subp] B := by
    refine Budget.Bound.trans (.of_ev_eq ?_) (tap_bound err v)
    filter_upwards [(model i).1, (err i).1, pitch.1] with _ k e p
    have d : ContDiffAt ℝ i (lens r f x) 0 := by simpa using e.add k
    rw [← lens_tap r (of_lens_cd d p.ne'), ← tap_sub v d k]
    rfl
  rcases le.eq_or_lt with rfl|l
  · simpa [dist_eq_norm]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  simp only [ite_eq_right l.ne, dist_zero_right]
  have e : Ev (‖r ^ (i.succ + k) • tap v f x‖ = |r| ^ (k + 1) * ‖r ^ i • tap v f x‖) :=
    .of_forall (by intro; rw [show i.succ + k = k + 1 + i by omega, pow_add, mul_smul, norm_smul,
      Real.norm_eq_abs, abs_pow])
  have n : Ev (‖r ^ i • tap v f x‖ ≤ ‖r ^ i • tap v f x - tap v g 0‖ + ‖tap v g 0‖) :=
    .of_forall (by intro; exact norm_le_norm_sub_add _ _)
  simp_rw [show ∀ a : ℝ, a ^ (k + 1) = a ^ k * a from fun a => pow_succ ..] at e
  have b : |r|^k ≲[subp] 1 := by simpa using (show |r| ≲[subp] 1 by ugrow [pitch]).pow k
  ugrow [b, safe, pitch, e, m, tap_bound model v, n]

end

section
variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
  [Zoom]
  {x : Hy (V 4)} {p : Hy E} {P : Hy (E → V 4)}
  {f : Hy (V 4 → A)} {B : Hy ℝ}

/-- A plotting map for fields in physical coordinates. -/
structure View (x : Hy (V 4)) (P : Hy (E → V 4)) (p : Hy E) : Prop where
  base : Ev (P p = x)
  size : rad x ≐[subp] 1
  jet : AllJetAt subp 1 P p

namespace View

variable (h : View x P p)
include h

lemma mem : Ev (x ∈ X) :=
  (show Ev (rad x ≠ 0) by ugrow [h.size]).mono fun k e => k (by rw [e, rad_zero])

lemma slow (g : Grade 1 B f x) : AllJetAt subp B (fun y => f (P y)) p :=
  g.plot (.one h.mem) h.base (by
    have z : ‖x‖ ≲[subp] 1 :=
      Budget.Bound.trans (.of_ev_eq (h.base.mono fun t => congrArg norm t.symm)) h.jet.val
    bjet [h.jet, h.size, z])

variable [Depth] [Early] [Slow]

lemma fast (g : Grade r B f x) : AllJetAt subp B (fun y => f (lens r P p y)) 0 := by
  apply g.plot (.r_small h.mem) (by simpa using h.base)
  exact ((lens_freeze h.jet).mono (by ugrow [h.size])).congr
    (h.base.mono fun e => by rw [e])

variable {φ : Hy PhaseFun} {u a : Hy CField}

omit [Early] [Slow] in lemma light (m : Model x φ a u) : Chiaroscuro (fun y => φ (P y)) p :=
  ⟨h.slow m.slow, (h.base.and m.im).mono fun t => by simpa [t.1] using t.2⟩

lemma picture (m : Model x φ a u) {H : Hy (Ten ℂ)} (near : ‖a x - H‖ ≲[subp] r) :
    AllJetAt subp (r ^ (0.4 : ℝ))
      (fun y => u (lens r P p y) - photo r (fun y => φ (P y)) p y • H) 0 := by
  let c := h.light m
  have b : ‖a (P p) - H‖ ≲[subp] r :=
    Budget.Bound.trans (.of_ev_eq (h.base.mono fun e => by rw [e])) near
  have k : AllJetAt subp r (fun y => photo r (fun y => φ (P y)) p y • (a (P p) - H)) 0 :=
    by bjet [b, c.photo_jet]
  have t := (c.wave (h.slow m.amp)).add k
  simp only [smul_sub, sub_add_sub_cancel, lens] at t
  have g := (h.fast m.err).add (t.mono (by ugrow [pitch]))
  simpa only [Pi.sub_apply, lens, wave, cis, sub_add_sub_cancel] using g

end View
end

/-! ## The single-voice test -/

lemma frame_cd (c : Ch) : ContDiff ℝ ∞ (frame c) := by
  refine contDiff_iff_contDiffAt.mpr fun _ => ContDiffAt.smul
    (show ContDiffAt ℝ ∞ (fun y => Real.exp (-scaleLog c y)) _ from ?_)
    ((contDiff_place c).contDiffAt.jacmat (r := ∞) (by decide))
  unfold scaleLog
  fun_prop

variable {n p j : ℕ}

lemma joint_back (m : Cell p n) (c : Ch) (y : V 4) :
    Probe.Joint n (fun m => back c m.val) m y := by
  have k := ((contDiff_place c).of_le
    (show ↑n ≤ (∞ : ℕ∞ω) from WithTop.coe_le_coe.mpr le_top)).contDiffAt (x := y)
  have g := ((frame_cd c).of_le (show ↑n ≤ (∞ : ℕ∞ω) from WithTop.coe_le_coe.mpr le_top)).contDiffAt
    (x := y)
  have a : ContDiffAt ℝ n (fun p => p.1.val (place c p.2)) (m, y) :=
    (m.joint (place_ne c y)).comp (f := fun (p : Cell p n × V 4) => (p.1, place c p.2)) _
      (contDiffAt_fst.prodMk (k.comp (m, y) contDiffAt_snd))
  have b : ContDiffAt ℝ n (fun p => mat (p.1.val (place c p.2))) (m, y) :=
    mat.contDiff.contDiffAt.comp _ a
  have d : ContDiffAt ℝ n (fun p => frame c p.2) (m, y) := g.comp (m, y) contDiffAt_snd
  exact b.pull d

def dotMap {i : ℕ} (k : V i) : V i →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun x => k ⬝ᵥ x
    map_add' := dotProduct_add _
    map_smul' := fun _ _ => dotProduct_smul .. }

namespace Plane

def key (e : Plane) := dotMap (Polar.covector e.E e.w)

def tile (e : Plane) := pull (mat e.H) e.E⁻¹

/-- Monomial TT target. -/
def shape (j : ℕ) (e : Plane) (z : V 4) := e.key (z - e.y) ^ j • e.tile

abbrev Output (j : ℕ) := Tap (V 4) j → Mat 4 4

/-- Question for the obstruction test. -/
def Q (j : ℕ) : Question Plane (Output j) :=
  ⟨fun _ e g => taps j (back e.c g) e.y, fun _ e => taps j (shape j e) e.y, Valid⟩

lemma cd (le : j + 2 ≤ n) (s : Scene) (e : Plane) (m : Cell s.p n) :
    ContDiffAt ℝ 2 (reading n s ((Q j).O s e)) m :=
  taps_cd ((joint_back m e.c e.y).trim le)

lemma strike_eq (le : j + 2 ≤ n) (e : Plane) {f : Fabric} (h : Local n s f) :
    strike n s ((Q j).O s e) f = taps j (back e.c f) e.y := by
  let t (m : Cell s.p n) := taps j (back e.c m.val) e.y
  have c (m : Cell s.p n) := ((joint_back m e.c e.y).trim (show j ≤ n by omega)).baseline
  have sub (u v) : t (u - v) = t u - t v := by
    unfold t
    rw [Cyc.val_sub, back_sub]
    exact taps_sub (c _) (c _)
  let T : Cell s.p n →L[ℝ] Output j :=
    { toFun := t
      map_add' := fun u v => by rw [← sub_eq_iff_eq_add, ← sub, add_sub_cancel_right]
      map_smul' := fun r m => by
        show t (r • m) = r • t m
        unfold t
        rw [Cyc.val_smul, back_smul, taps_smul (c m)]
      cont := continuous_iff_continuousAt.mpr fun m => (cd le s e m).continuousAt }
  change fderiv ℝ T _ _ = _
  rw [T.fderiv]
  show taps j (back e.c (cell n s f).val) e.y = _
  rw [cell_val h]

def tint (e : Plane) (H : Ten ℂ) : ℂ →L[ℝ] Mat 4 4 := LinearMap.toContinuousLinearMap
  { toFun := fun z => pull (mat (realPart (z • H))) e.frame
    map_add' := by intros; simp [add_smul, add_pull]
    map_smul' := by intros; simp only [smul_assoc, map_smul, smul_pull]; rfl }

def image (r : ℝ) (e : Plane) (H : Ten ℂ) (ψ : PhaseFun) (y : V 4) :=
  tint e H (photo r ψ e.y y)

lemma Sent.tap_eq {v : Voice} {e : Plane} (h : Sent s e v j) (r : ℝ) {ψ : PhaseFun}
    (z : ψ e.y = 0) (p : ∀ y, fderiv ℝ ψ e.y y = e.key y) (a : Fin j → V 4) :
    (j.factorial : ℝ) • tap a (image r e v.H ψ) 0 = tap a (shape j e) e.y := by
  have k : ContDiffAt ℝ j (photo r ψ e.y) 0 := by unfold photo; fun_prop
  unfold shape image
  rw [tap_power _ _ _ _ le_rfl, ite_eq_left rfl, tap_map a k, tap_photo, z, cis_zero, one_mul, h.tensor]
  simp_rw [imprint, p, ← Complex.ofReal_prod]
  let t := ∏ k, e.key (a k)
  change _ • pull (mat (realPart ((Complex.I ^ j * (t : ℂ)) • color j • _))) _ = _
  rw [smul_smul, color, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ Complex.I_ne_zero), one_mul,
    Complex.coe_smul, map_smul, real_clearC, map_smul, smul_pull, e.toFace.decode, smul_smul]
  rfl

lemma Sent.tap_if {v : Voice} {e : Plane} (h : Sent s e v j) (r : ℝ) {ψ : PhaseFun}
    (z : ψ e.y = 0) (p : ∀ y, fderiv ℝ ψ e.y y = e.key y) {i : ℕ} (le : i ≤ j) (a : Fin i → V 4) :
    (j.factorial : ℝ) • (if i = j then tap a (image r e v.H ψ) 0 else 0)
      = tap a (shape j e) e.y := by
  split
  · subst i; exact h.tap_eq r z p a
  · unfold shape
    rw [tap_power _ _ _ _ le, ite_eq_right (by assumption), smul_zero]

end Plane

lemma std_jet {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Zoom] [Early] {x : Hy E} {f : Hy (E → F)} (s : Std 2 f) (z : Std 2 x)
    (c : ∀ n : ℕ, Ev (ContDiffAt ℝ n f x)) : AllJetAt subp 1 f x :=
  fun n => ⟨c n, cheap (by ustd [s, z])⟩

lemma grad_eq {φ : PhaseFun} {x k : V 4} (h : ∀ i, pd i φ x = k i) (u : V 4) :
    fderiv ℝ φ x u = (k ⬝ᵥ u : ℝ) := by
  induction u using Pi.single_induction with
  | zero => simp
  | add u v a b => simp [a, b, dotProduct_add]
  | single i r =>
    have m : (Pi.single i r : V 4) = r • Pi.single i 1 :=
      by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [m, map_smul, dotProduct_smul, ← pd, h]
    simp

lemma pi_dist {ι B : Type} [Fintype ι] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {u v : Hy (ι → B)} {β : Budget} {A : Hy ℝ}
    (h : ∀ i, dist (u i) (v i) ≲[β] A) : dist u v ≲[β] A := by
  simp only [dist_eq_norm] at *
  have k : AllJetAt β A (fun _ : ℝ => u - v) 0 := .pi fun i => .const (h i)
  exact k.val

namespace Plane

section
variable [Zoom] [Depth] [Early] [Slow] [Flight.TrailTheory]
  {s : Hy Scene} {e : Hy Plane} {v : Hy Voice} {a : Hy Recording}

structure Test (j : ℕ) (s : Hy Scene) (e : Hy Plane) (v : Hy Voice)
    (a : Hy Recording) : Prop extends Tape s v a where
  norm : Std 2 e
  valid : Ev (Valid s e)
  sent : Ev (Sent s e v j)

namespace Test

variable (h : Test j s e v a)
include h

omit [Slow] [Flight.TrailTheory] in
lemma view : View s.x (place e.c) e.y :=
  ⟨h.valid.mono (·.base), h.size, std_jet (by ustd [h.norm]) (by ustd [h.norm]) fun n =>
    .of_forall ((contDiff_place _).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))⟩

omit [Slow] [Flight.TrailTheory] in
lemma frameJet : AllJetAt subp 1 (Cyl.frame e.c) e.y :=
  std_jet (by ustd [h.norm]) (by ustd [h.norm]) fun _ =>
    .of_forall ((frame_cd _).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))

lemma proto : Model s.x a.φ a.A (concert s a) :=
  h.replay_model h.event (by simp only [dist_self, width]; ugrow [pitch])

local notation "ψ" => (fun y => a.φ (place e.c y))
local notation "col" => image r e v.H ψ
local notation "gain" => r ^ (0.4 : ℝ)

lemma model : AllJetAt subp 1 col 0 := by
  have k := (h.view.light h.proto).photo_jet
  have b : ‖tint e v.H‖ ≲[subp] 1 := cheap (by ustd [h.norm, h.std])
  unfold image
  bjet [k, b]

lemma error : AllJetAt subp gain
    (fun y => lens r (back e.c (red (concert s a))) e.y y - col y) 0 := by
  let F : Hy (V 4 → Mat 4 4) := lens r (Cyl.frame e.c) e.y
  let u : Hy CField := fun y => concert s a (lens r (place e.c) e.y y)
  let w : Hy CField := fun y => photo r ψ e.y y • v.H
  let M := mat.comp (realPart (ι := Fin 10))
  have b : ‖e.frame‖ ≲[subp] 1 := h.frameJet.val
  have f : AllJetAt subp 1 F 0 := lens_jet h.frameJet
  have d : AllJetAt subp r (fun y => F y - e.frame) 0 := lens_freeze h.frameJet
  have g : AllJetAt subp 1 u 0 := h.view.fast h.proto.jet
  have m : AllJetAt subp gain (fun y => u y - w y) 0 :=
    h.view.picture h.proto h.played.amp.event
  have bt : ‖e.frameᵀ‖ ≲[subp] 1 := cheap (by ustd [h.norm])
  have k : AllJetAt subp gain (fun y =>
    ((F y - e.frame)ᵀ * M (u y) * F y + e.frameᵀ * M (u y) * (F y - e.frame)) +
    e.frameᵀ * M (u y - w y) * e.frame) 0 := by bjet [m, g, d, f, b, bt, pitch]
  refine k.congr (.of_forall (.of_forall fun y => ?_))
  show (F y)ᵀ * M (u y) * F y - e.frameᵀ * M (w y) * e.frame = _
  dsimp only
  simp [sub_mul, mul_sub]

lemma slope :
    Ev (ψ e.y = 0 ∧ ∀ u, fderiv ℝ ψ e.y u = e.key u) := by
  filter_upwards [h.view.base, h.phase_event, h.sent, h.proto.slow.diff (.one h.mem)] with _ k p t d
  rw [t.pitch, ← k] at p
  rw [← k] at d
  refine ⟨p.1, fun u => ?_⟩
  rw [fderiv_fun_comp _ d ((contDiff_place _).differentiable (by decide) _),
    ContinuousLinearMap.comp_apply, grad_eq p.2, e.toFace.send]
  rfl

/-- The achieved jet, with scalar normalization, approximates the monomial target. -/
lemma approx :
    dist ((j.factorial : ℝ) • r ^ j • taps j (back e.c (red (concert s a))) e.y)
      (taps j (shape j e) e.y) ≲[subp] gain := by
  refine pi_dist fun t => ?_
  have k := scale_tap (by ugrow [pitch]) h.model h.error t.letters t.le
  refine Budget.Bound.trans (.of_ev_eq (y :=
    (j.factorial : ℝ) * dist (r ^ j • tap t.letters (back e.c (red (concert s a))) e.y)
      (if t.ord = j then tap t.letters col 0 else 0)) ?_) (by ugrow [k])
  filter_upwards [h.slope, h.sent] with _ p m
  rw [Pi.smul_apply, Pi.smul_apply, taps, taps, ← m.tap_if r p.1 p.2 t.le, dist_smul₀]
  simp

lemma nohide {d : Hy (Detector (Output j))} (le : j + 2 ≤ n)
    (b : Hidden n s ((Q j).O s e) ((Q j).target s e) d) : False := by
  let u : Hy (Output j) := taps j (back e.c (red (concert s a))) e.y
  let w : Hy (Output j) := taps j (shape j e) e.y
  have tiny : d.L u ≲[subp] r ^ 1 :=
    Budget.Bound.trans (.of_ev_eq ((h.light n 1).mono fun t =>
      congrArg _ (strike_eq le e t.1.loc).symm)) (b.strike_tiny h.toTape 1)
  have k : d.L w ≐[subp] 1 := full (by unfold w; ustd [h.norm, b.std]) (b.blind.mono (·.sees))
  have c : ‖d.L‖ ≲[subp] 1 := cheap (by ustd [b.std])
  have t : dist ((j.factorial : ℝ) • r ^ j • u) w ≲[subp] gain := h.approx
  have e : Ev (|d.L w| ≤ ‖d.L‖ * dist ((j.factorial : ℝ) • r ^ j • u) w +
    |(j.factorial : ℝ) * (r ^ j * d.L u)|) := .of_forall (by
      intro
      rw [← smul_eq_mul (j.factorial : ℝ), ← smul_eq_mul (r ^ j), ← map_smul, ← map_smul]
      apply (norm_le_norm_sub_add _ (d.L ((j.factorial : ℝ) • r ^ j • u))).trans
      rw [← map_sub, dist_comm, dist_eq_norm]
      exact add_le_add (d.L.le_opNorm _) le_rfl)
  have p : r ^ j ≲[subp] 1 := by simpa using (show r ≲[subp] 1 by ugrow [pitch]).pow j
  exact (show d.L w ≺[subp] 1 by ugrow [tiny, c, t, e, p, pitch]) k.2

end Test
end

/-- Eventually there is no obstruction to the plane question. -/
theorem passes [Flight.TrailTheory] [PacketAPI] (le : j + 2 ≤ n) :
    ∀ᶠ k in atTop, Pass (Q j) n k := by
  apply pass
  intro _ _ _ _ s e d lab norm valid hide
  change Ev (Valid s e) at valid
  choose! v script vc sent using fun s e (h : Valid s e) k => h.send k j
  obtain ⟨f, t⟩ := press s
  have a : Audition s (v s e S) :=
    ⟨lab.openScene, by ustd [lab.std, norm, Early.Sstd.mono (by decide : 1 ≤ 2)],
      valid.mono (fun k => script _ _ k S), fun n =>
        (valid.and (Lab.late n)).mono fun k => (vc _ _ k.1 _).of_le k.2⟩
  exact Test.nohide ⟨t _ a, norm, valid, valid.mono fun k => sent _ _ k S⟩ le hide

end Plane

structure Permit {p n : ℕ} (k : ℕ) (α ν : ℝ) (m : Cell p n) (F : Cell p n → ℝ) : Prop where
  level : ceiling n ≤ k
  reg : Render.Reg α p m.val
  cd : IsCd k m.val
  rate : ν ∈ Set.Ioo 0 (Flight.rate k)
  can : CanProbe α p n F m.val

variable {k : ℕ} {α ν : ℝ} {m : Cell p n} {F : Cell p n → ℝ} {Z : Set (V 4)}

lemma Permit.high (h : Permit k α ν m F) {x Y}
    (a : Aperture α p m.val ν x Y Z) (mem : x ∈ Y) (y : Y ⊆ X) :
    High ⟨m.val, x, Y, Z, p, α, ν⟩ k :=
  ⟨h.reg, h.cd, h.rate, y, fun _ m e => a.punct (e ▸ m), mem, a.inside⟩

namespace Plane

theorem rule (pass : Pass (Q j) n k) (pmt : Permit k α ν m F)
    {c : Ch} {y : V 4} (a : Aperture α p m.val ν (place c y) {place c y} Z)
    (hj : j + 8 ≤ n) {E : Mat 4 4} (hf : pull (back c m.val y) E = eta 4) :
    ∃ w₀ : V 3, rad w₀ = 1 ∧ ∀ᶠ w in 𝓝 w₀, rad w = 1 →
      ∀ H : Mat 4 4, H.IsSymm → (∀ i, H i 0 = 0) → H *ᵥ tx 0 w = 0 → H.trace = 0 →
        ∃ D : Dot m, D.In (away Z) ∧ D.Has F 0 ∧
          D.Jet j (fun m => back c m.val)
            (fun z => (tx 1 (-w) ⬝ᵥ (E⁻¹ *ᵥ (z - y))) ^ j • pull H E⁻¹) y := by
  let s : Scene := ⟨m.val, place c y, {place c y}, Z, p, α, ν⟩
  have high : High s k := pmt.high a (Set.mem_singleton _)
    (Set.singleton_subset_iff.mpr (place_ne _ _))
  let f : Face := ⟨c, y, E⟩
  have k : f.At s := ⟨rfl, hf⟩
  obtain ⟨w, u, r⟩ := k.access pmt.reg.good a
  refine ⟨w, u, r.mono fun w t hw H sym col normal tr => ?_⟩
  have g : mat (ten H) = H := by rw [mat_ten]; exact symmMat_of_isSymm sym
  have h : TT w (ten H) := by
    constructor
    · have z : e₀ = Pi.single 0 (1 : ℝ) := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [Pulse.e₀]
      rw [g, z, mulVec_single_one]
      exact funext col
    · rwa [g]
    · rwa [g]
  let e : Plane := ⟨f, w, ten H⟩
  have v : Valid s e := ⟨k, t hw, hw, h⟩
  have le : j + 2 ≤ n := by omega
  obtain ⟨D, i, j₀, jt⟩ := pass.dot (e := e) high v pmt.level m rfl pmt.can (cd le s e m)
  have k := taps_jet ((joint_back m c y).trim le)
    (show ContDiffAt ℝ j (shape j e) y by unfold shape; fun_prop) jt
  refine ⟨D, i, j₀, ?_⟩
  have r (z) : Polar.covector E w ⬝ᵥ z = tx 1 (-w) ⬝ᵥ E⁻¹ *ᵥ z := Polar.pair z
  simp_rw [← r]
  rw [← g]
  exact k

end Plane

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian
