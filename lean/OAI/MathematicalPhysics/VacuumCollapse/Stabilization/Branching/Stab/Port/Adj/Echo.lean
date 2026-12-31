module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj.Flux
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj

/-!
# The echo cancellation

We specialize the flux identity to the smooth time cut obtained
as deck difference of a ramp ζ. The derivative cut therefore
is itself a deck difference of a compact cut; when trying to couple
a mode and its adjoint resonantly, the pairing vanishes in the
real-part combination. This will be used in the Jordan calculation.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter Topology SmoothBranching.Ultra SmoothBranching.Distr Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open scoped _root_.ContDiff _root_.Matrix

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "M" => V 4

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

section

lemma balance {p : ℂ → ℂ → ℝ}
    (h₁ : ∀ b, IsLinearMap ℝ (fun a => p a b)) (h₂ : ∀ a, IsLinearMap ℝ (p a))
    (z : ℂ) :
    p (1 * z) 1 - p 1 (1 * z) =
      p (-Complex.I * z) (-Complex.I) - p (-Complex.I) (-Complex.I * z) := by
  have e₁ : 1 * z = z.re • (1 : ℂ) + (-z.im) • (-Complex.I) := by simp
  have e₂ : -Complex.I * z = z.im • (1 : ℂ) + z.re • (-Complex.I) := by
    apply Complex.ext <;> simp
  have e (r s : ℝ) b :
      p (r • 1 + s • (-Complex.I)) b - p b (r • 1 + s • (-Complex.I)) =
        (r * p 1 b + s * p (-Complex.I) b) - (r * p b 1 + s * p b (-Complex.I)) := by
    change (h₁ b).mk' _ _ - (h₂ b).mk' _ _ = _
    simp only [map_add, map_smul]
    rfl
  rw [e₁, e₂, e, e]
  ring

end

/-! ## The ramp -/

def rise (T t : ℝ) := Real.smoothTransition (t - T + 1)
def spanCut (P T t : ℝ) := rise T (t + P) - rise T t

lemma rise_low {T t} (h : t ≤ T-1) : rise T t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma rise_high {T t} (h : T ≤ t) : rise T t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma rise_cd (T) : ContDiff ℝ ∞ (rise T) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).add contDiff_const)

lemma spanCut_low {P T t} (hp : 0 < P) (h : t ≤ T-1-P) : spanCut P T t = 0 := by
  rw [spanCut, rise_low (by linarith), rise_low (by linarith), sub_self]

lemma spanCut_high {P T t} (hp : 0 < P) (h : T ≤ t) : spanCut P T t = 0 := by
  rw [spanCut, rise_high (by linarith), rise_high h, sub_self]

lemma spanCut_cd (P T) : ContDiff ℝ ∞ (spanCut P T) :=
  ((rise_cd T).comp (contDiff_id.add contDiff_const)).sub (rise_cd T)

def cover (f : ℝ → ℝ) (x : M) := f (x 0) * cap (sp x)

lemma cover_test {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {s t : ℝ} (h₁ : ∀ x < s, f x = 0) (h₂ : ∀ x, t < x → f x = 0) :
    Test (cover f) univ := by
  have hg : ContDiff ℝ ∞ (cover f) :=
    (hf.comp (contDiff_apply ..)).mul (cap_test.cd.comp (contDiff_id.sp))
  refine (Test.of_compact ((isCompact_Icc (a := s) (b := t)).prod
    (cap_test (E := V 3)).compact |>.image (continuous_fst.tx continuous_snd))
    ?_ (fun _ _ => hg.contDiffAt)).mono (subset_univ _)
  intro x hx
  have hh : f (x 0) ≠ 0 ∧ cap (sp x) ≠ 0 := mul_ne_zero_iff.mp hx
  exact ⟨(x 0, sp x), ⟨⟨le_of_not_gt (mt (h₁ _) hh.1),
    le_of_not_gt (mt (h₂ _) hh.1)⟩, subset_tsupport _ hh.2⟩, tx_sp x⟩

def slope (T) := cover (deriv (rise T))

lemma span_test {P} (hp : 0 < P) (T) : Test (cover (spanCut P T)) univ :=
  cover_test (spanCut_cd P T)
    (fun _ h => spanCut_low hp h.le) (fun _ h => spanCut_high hp h.le)

lemma slope_test (T) : Test (slope T) univ := by
  have hc : ContDiff ℝ ∞ (deriv (rise T)) :=
    ((rise_cd T).fderiv_right (by decide)).clm_apply contDiff_const
  refine cover_test hc (s := T-1) (t := T) (fun x hx => ?_) (fun x hx => ?_)
  · have e : rise T =ᶠ[𝓝 x] (fun _ => 0) := (eventually_lt_nhds hx).mono fun _ h => rise_low h.le
    rw [e.deriv_eq, deriv_const]
  · have e : rise T =ᶠ[𝓝 x] (fun _ => 1) := (eventually_gt_nhds hx).mono fun _ h => rise_high h.le
    rw [e.deriv_eq, deriv_const]

lemma test_shift {a : M → ℝ} (ha : Test a univ) (t : M) :
    Test (fun x => a (x + t)) univ :=
  ⟨ha.cd.comp (contDiff_id.add contDiff_const), ha.compact.comp_homeomorph
    (Homeomorph.addRight t), subset_univ _⟩

namespace Canopy

variable [Cal.SiteCore] (c : Canopy b)

lemma cap_eq {x} (hx : x ∈ closure c.D) : cap (sp x) = 1 :=
  (cap_one ((norm_le_rad _).trans ((c.roomy.small hx).trans (by norm_num)))).self_of_nhds

lemma timeSlope (T) :
    c.TimeSlope (cover (spanCut b.P T)) ((fun x => slope T (x + tx b.P 0)) - slope T) := by
  intro x hx i
  have h t := ((rise_cd T).differentiable (by decide) t).hasDerivAt
  have hd t : HasDerivAt (spanCut b.P T) (deriv (rise T) (t + b.P) - deriv (rise T) t) t :=
    (by
      have e := ((h _).comp t ((hasDerivAt_id' t).add_const b.P)).sub (h t)
      rw [mul_one] at e
      exact e)
  have he : cover (spanCut b.P T) =ᶠ[𝓝 x] (spanCut b.P T) ∘ (fun y => y 0) := by
    filter_upwards [c.isOpen.eventually_mem hx] with y hy
    rw [cover, c.cap_eq (subset_closure hy), mul_one]
    rfl
  rw [pd, he.fderiv_eq, ((hd _).comp_hasFDerivAt x (hasFDerivAt_apply 0 x)).fderiv]
  simp [slope, cover, sp_add, c.cap_eq (subset_closure hx), Pi.single_apply, eq_comm]

/-! ## Deck action on the flux -/

include c in
lemma periodic_N : Function.Periodic (matrixN b) (tx b.P 0) := by
  intro x
  simp only [matrixN, Ground.uncurry, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero,
    c.hall.periodic (x 0)]

include c in
lemma shift_phys (x) :
    Beat.phys b.g (x + tx b.P 0) = Real.exp (-(2 * b.P)) • Beat.phys b.g x := by
  simp only [Beat.phys, Beat.scaled, c.hut.periodic_g x, smul_smul]
  simp only [Beat.scale, ← Real.exp_add, Pi.add_apply, tx_zero]
  ring_nf

lemma shift_flux [MoldStencilAPI] {f g : M → G}
    (h : ∀ x, f (x + tx b.P 0) = g x) (x) :
    c.flux 0 f (x + tx b.P 0) = Real.exp (-(2 * b.P)) • c.flux 0 g x := by
  rw [flux, flux, ← Pi.smul_apply, ← map_smul]
  refine wrap_echo (fun y _ => ?_) _
  simp only [h, Pi.smul_apply, edge, ContinuousLinearMap.comp_apply, c.periodic_N y,
    pullL, c.shift_phys, map_smul, Matrix.transpose_smul, smul_apply]
  exact smul_comm _ _ _

def tape (δ : ℝ) (a : M → ℝ) (f : M → G) :=
  c.band δ a • c.flux 0 f

lemma tape_linear (δ a) : IsLinearMap ℝ (c.tape δ a) where
  map_add f g := by
    unfold tape flux
    rw [← smul_add]
    simp only [Pi.add_apply, map_add]
    rw [← map_add]
    rfl
  map_smul r f := by
    unfold tape flux
    rw [smul_comm r]
    simp only [Pi.smul_apply, map_smul]
    rw [← map_smul _ r]
    rfl

lemma tape_sub_left (δ a a' f) : c.tape δ (a - a') f = c.tape δ a f - c.tape δ a' f := by
  simp [tape, band, mul_sub, sub_smul]

variable [MoldStencilAPI]

lemma tape_test {δ} (hd : 0 < δ) {a} (ha : Test a univ) {f} (hf : c.Flow f) :
    Test (c.tape δ a f) b.punctured :=
  c.test_band hd ha (hf.flux_cd 0)

lemma shift_tape (δ a) {f g : M → G} (h : ∀ x, f (x + tx b.P 0) = g x) (x) :
    c.tape δ a f (x + tx b.P 0) =
      Real.exp (-(2 * b.P)) • c.tape δ (fun y => a (y + tx b.P 0)) g x := by
  simp only [tape, band, Pi.smul_apply', Pi.mul_apply, c.cut_periodic δ x, c.shift_flux h]
  exact smul_comm _ _ _

variable [Tracks]
    {v : Cx (V n)} {X : Sq (Cx (M → M))} (rear : ∀ s, Rear b (v s) (X s))
    {z : ℂ}
    (echo : ∀ s, ∀ x ∈ b.punctured,
      (fun y => X (s*z) (y + tx b.P 0)) =ᵈ[x] Real.exp (2 * b.P) • X s)
    {f : ℂ → M → G} (flow : ∀ s, c.Flow (f s)) (linear : IsLinearMap ℝ f)
    (shift : ∀ s x, f s (x + tx b.P 0) = f (s*z) x)

include rear echo flow shift

lemma tape_pair_shift {δ} (hd : 0 < δ) {a} (ha : Test a univ) (s q) :
    dotPair (X (s*z)) (c.tape δ a (f q)) =
      dotPair (X s) (c.tape δ (fun y => a (y + tx b.P 0)) (f (q*z))) := by
  let B := c.tape δ (fun y => a (y + tx b.P 0)) (f (q*z))
  have ht : Test B b.punctured := c.tape_test hd (test_shift ha _) (flow _)
  calc
    _ = dotPair (fun y => X (s*z) (y + tx b.P 0)) (Real.exp (-(2*b.P)) • B) := by
      unfold dotPair
      congr 1
      funext i
      simpa only [c.shift_tape _ _ (shift q)] using!
        (MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume)
          (fun x => c.tape δ a (f q) x ⬝ᵥ X (s*z) x) (tx b.P 0)).symm
    _ = dotPair (Real.exp (2*b.P) • X s) _ :=
      dotPair_congr (echo s) (fun _ hx => smul_weak ((rear s).weak _ hx)
        (to_sm contDiff_const)) (ht.const_smul _)
    _ = _ := by
      rw [smul_dotPair (rear s).weak (ht.const_smul _), dotPair_smul (rear s).weak ht,
        smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

include linear

lemma tape_balance {δ} (hd : 0 < δ) {a} (ha : Test a univ) :
    dotPair (X 1) (c.tape δ ((fun y => a (y + tx b.P 0)) - a) (f (1*z))) =
      dotPair (X (-Complex.I)) (c.tape δ ((fun y => a (y + tx b.P 0)) - a) (f (-Complex.I*z))) := by
  let p s q := dotPair (X s) (c.tape δ a (f q))
  have t q := c.tape_test hd ha (flow q)
  have e s q : dotPair (X s) (c.tape δ ((fun y => a (y + tx b.P 0)) - a) (f (q*z))) =
      p (s*z) q - p s (q*z) := by
    rw [tape_sub_left, dotPair_sub (rear s).weak (c.tape_test hd (test_shift ha _) (flow _)) (t _),
      ← c.tape_pair_shift rear echo flow shift hd ha]
  rw [e, e]
  apply balance
  · intro q
    constructor
    · intro s u
      simpa only [p, map_add] using add_dotPair (rear s).weak (rear u).weak (t q)
    · intro r s
      simpa only [p, map_smul] using smul_dotPair (rear s).weak (t q) r
  · intro s
    unfold p
    constructor
    · intro q u
      rw [linear.map_add, (c.tape_linear _ _).map_add,
        dotPair_add (rear s).weak (t q) (t u)]
    · intro r q
      rw [linear.map_smul, (c.tape_linear _ _).map_smul, dotPair_smul (rear s).weak (t q)]

/-- The resonant coupling vanishes in the real-part combination. -/
lemma balance_flux [Transport] [Tent.API] {T : ℝ} {g : ℂ → Ground G}
    (hg : ∀ s, Brief (g s))
    (he : ∀ s, EqOn (g s).uncurry (cover (spanCut b.P T) • f s) b.closedInside) :
    b.B (g (1*z)) ⬝ᵥ v 1 = b.B (g (-Complex.I*z)) ⬝ᵥ v (-Complex.I) := by
  obtain ⟨δ, hδ⟩ := exists_near (𝓝[>] (0 : ℝ))
  have hn := hδ.mono nhdsWithin_le_nhds
  have hd : Size δ := ⟨hδ.mem self_mem_nhdsWithin, bound_near hn⟩
  have hs := slope_test T
  have h s := c.discharge (rear s) (flow (s*z)) (span_test c.hut.pos T)
    ((test_shift hs _).sub hs) (c.timeSlope T) (hg _) (he _) hd hn
  exact Near.unique (h _) ((h _).tendsto.congr'
    (hd.pos.mono fun hd => (c.tape_balance rear echo flow linear shift hd hs).symm))

end Canopy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj
