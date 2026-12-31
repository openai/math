module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Columns
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Log-polynomial asymptotics to all orders

We frequently have a function smooth *up to logs*: it is given by substituting
`L = log b` into a polynomial in `L`, smooth in the signed variable `b` even
at zero. Such a function has canonical log-polynomial Taylor coefficients,
characterizing flatness and determining traces.

In particular, we prove a two-variable "corner" lemma. If a log-smooth function
is flat along one edge, its asymptotic expansions at the other edge are flat toward
the corner.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Ultra.Grow

section

open Filter Set Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

open Asymptotics Columns

variable {X E F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {m n d : ℕ}

/-! ## Taylor coefficients -/

theorem coeffD_const_smul (n : ℕ) (c : ℝ) (f : ℝ → E) :
    coeffD n (fun t => c • f t) = c • coeffD n f := by
  change coeffD n (c • f) = _
  unfold coeffD
  rw [iteratedDeriv_const_smul_field, smul_comm]

theorem coeffD_scale (n : ℕ) (c : ℝ) (f : ℝ → E) :
    coeffD n (fun t => f (c*t)) = c^n • coeffD n f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [coeffD_succ, coeffD_succ, funext (deriv_comp_mul_left c f), coeffD_const_smul,
      ih, ← mul_smul c, pow_succ', smul_comm]

theorem coeffD_sub {f g : ℝ → E} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    coeffD n (fun t => f t - g t) = coeffD n f - coeffD n g := by
  have h : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  change coeffD n (f - g) = _
  unfold coeffD
  rw [iteratedDeriv_sub (hf.of_le h) (hg.of_le h), smul_sub]

theorem coeffD_comm {f : ℝ × ℝ → E} (hf : ∀ᶠ p in 𝓝 (0, 0), ContDiffAt ℝ ∞ f p) :
    coeffD n (fun t => coeffD m (fun s => f (t, s))) =
      coeffD m (fun s => coeffD n (fun t => f (t, s))) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let g (p : ℝ × ℝ) := deriv (fun t => f (t, p.2)) p.1
    have eq : deriv (fun t => coeffD m (fun s => f (t, s))) =ᶠ[𝓝 0]
        (fun t => coeffD m (fun s => g (t, s))) := by
      have T : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      filter_upwards [T.eventually hf] with t ht
      exact coeffD_fderiv (ht.comp (0, t) (contDiffAt_snd.prodMk contDiffAt_fst)) 1
    simp only [coeffD_succ]
    rw [coeffD_const_smul, coeffD_congr eq]
    rw [ih (f := g)]
    filter_upwards [hf] with p hp
    unfold g deriv
    refine ContDiffAt.clm_apply ?_ contDiffAt_const
    refine ContDiffAt.fderiv ?_ contDiffAt_fst (show ∞+1 ≤ ∞ by simp)
    exact hp.comp (p, p.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)

theorem poly_coeffD {f : ℝ → ℝ → E} (hp : ∀ᶠ b in 𝓝 0, P1 d (f b))
    (hf : ∀ L, ContDiffAt ℝ ∞ (fun b => f b L) 0) (n : ℕ) :
    P1 d (fun L => coeffD n (fun b => f b L)) := by
  have h := P1.iteratedFDeriv_at (f := fun L b => f b L) (k := n) hp
    (fun L => (hf L).of_le (WithTop.coe_le_coe.mpr le_top))
  simp only [coeffD, iteratedDeriv_eq_iteratedFDeriv]
  exact (h.clm (ContinuousMultilinearMap.apply _ _ _ (fun _ => 1))).const_smul _

theorem weak_coeffD {f : ℝ → E} (hf : ContDiffAt ℝ ∞ f 0) (n : ℕ) :
    Weak n (fun b => f b - ∑ m ∈ Finset.range n, b^m • coeffD m f) := by
  have h (k : ℕ) : ContDiffAt ℝ k f 0 := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp ((h n).eventually (by simp))
  have hr' := Metric.mem_ball_self (x := (0 : ℝ)) hr
  have err := taylor_isLittleO (convex_ball ..) hr' (n := n)
    (show ContDiffOn ℝ n f _ from fun x hx => ContDiffAt.contDiffWithinAt (hb hx))
  rw [Metric.isOpen_ball.nhdsWithin_eq hr'] at err
  simp only [sub_zero] at err
  have w := (Weak.mon n).of_isBigO (err.isBigO.mono nhdsWithin_le_nhds)
  refine (w.add ((Weak.mon n).smul (.const (coeffD n f)))).congr' ?_
  intro b
  have eq : taylorWithinEval f n (Metric.ball 0 r) 0 b =
      ∑ m ∈ Finset.range (n+1), b^m • coeffD m f := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn (h k) hr',
      coeffD, sub_zero, smul_smul, mul_comm]
  rw [eq, Finset.sum_range_succ, ← sub_sub, sub_add_cancel]

/-! ## Flatness -/

namespace FlatAlong

variable {l : Filter ℝ} {f g : ℝ → E}
section
omit [NormedSpace ℝ E]

theorem congr (h : FlatAlong l f) (e : f =ᶠ[l] g) : FlatAlong l g :=
  fun n => (h n).congr' e .rfl

theorem zero : FlatAlong l (fun _ => (0 : E)) :=
  fun _ => isBigO_zero _ _

omit [NormedSpace ℝ F] in
theorem of_isBigO (h : FlatAlong l f) {g : ℝ → F} (hg : g =O[l] f) :
    FlatAlong l g :=
  fun n => hg.trans (h n)

theorem mono {l' : Filter ℝ} (h : FlatAlong l f) (hl : l' ≤ l) : FlatAlong l' f :=
  fun n => (h n).mono hl

theorem add (h : FlatAlong l f) (h' : FlatAlong l g) : FlatAlong l (fun b => f b + g b) :=
  fun n => (h n).add (h' n)

theorem sub (h : FlatAlong l f) (h' : FlatAlong l g) : FlatAlong l (fun b => f b - g b) :=
  fun n => (h n).sub (h' n)

theorem right (h : Flat f) : RightFlat f := h.mono (nhdsGT_le_nhdsNE _)

theorem weak (h : Flat f) (n : ℕ) : Weak n f :=
  (Weak.mon n).of_isBigO (h n)

theorem tendsto (h : FlatAlong l f) (hl : l ≤ 𝓝 0) : Tendsto f l (𝓝 0) :=
  (h 1).trans_tendsto (by simp only [pow_one]; exact tendsto_id.mono_left hl)

theorem scale' {l' : Filter ℝ} (h : FlatAlong l f) {c : ℝ} (hc : Tendsto (c * ·) l' l) :
    FlatAlong l' (fun b => f (c*b)) := by
  intro n
  have w := (h n).comp_tendsto hc
  simp only [Function.comp_def, mul_pow] at w
  exact w.trans ((isBigO_refl _ _).const_mul_left _)

theorem right_scale (h : RightFlat f) {c : ℝ} (hc : 0 < c) : RightFlat (fun b => f (c*b)) :=
  h.scale' (tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [id] using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := 0)
        (s := Ioi (0 : ℝ)))).const_mul c,
     Eventually.mono self_mem_nhdsWithin (fun _ hb => mul_pos hc hb)⟩)

theorem scale (h : Flat f) {c : ℝ} (hc : c ≠ 0) : Flat (fun b => f (c*b)) :=
  h.scale' (tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [id] using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := 0)
        (s := {(0 : ℝ)}ᶜ))).const_mul c,
     Eventually.mono self_mem_nhdsWithin (fun _ hb => mul_ne_zero hc hb)⟩)

theorem right_iff_fourth : RightFlat f ↔ Flat (fun b => f (b^4)) := by
  constructor
  · intro h n
    have ht : Tendsto (· ^ 4) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      (by simpa using! ((continuous_id' (X := ℝ)).pow 4).tendsto 0 :
        Tendsto (· ^ 4) (𝓝 (0 : ℝ)) (𝓝 0))
        |>.mono_left nhdsWithin_le_nhds
    have pos : ∀ᶠ b in 𝓝[≠] (0 : ℝ), b ^ 4 ∈ Ioi (0 : ℝ) :=
      eventually_mem_nhdsWithin.mono fun b (hb : b ≠ 0) => by
        exact mem_Ioi.mpr (by positivity)
    have w := (h n).comp_tendsto (tendsto_nhdsWithin_iff.mpr ⟨ht, pos⟩)
    refine w.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with b hb
    rw [Function.comp_apply, ← pow_mul, norm_pow, norm_pow, one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) (by simpa using (Metric.mem_ball.mp hb).le) (by omega)
  · intro h n
    let R (p : ℝ) := √(√p)
    have ht : Tendsto R (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(by simpa [R] using (Real.continuous_sqrt.sqrt.tendsto 0) : Tendsto R (𝓝 0) (𝓝 0))
            |>.mono_left nhdsWithin_le_nhds,
         eventually_mem_nhdsWithin.mono fun p (hp : 0 < p) =>
           show R p ≠ 0 by unfold R; positivity⟩
    have eq : ∀ᶠ p in 𝓝[>] 0, R p ^ 4 = p :=
      eventually_mem_nhdsWithin.mono fun p (hp : 0 < p) => by
        rw [show 4 = 2*2 from rfl, pow_mul]
        simp [R, Real.sq_sqrt hp.le]
    refine ((h (4*n)).comp_tendsto ht).congr' ?_ ?_
    · exact eq.mono fun _ => congrArg f
    · exact eq.mono fun _ hp => by rw [Function.comp_apply, pow_mul, hp]

end

theorem clm (h : FlatAlong l f) (L : E →L[ℝ] F) : FlatAlong l (fun b => L (f b)) :=
  h.of_isBigO (IsBigO.of_bound ‖L‖ (Eventually.of_forall fun _ => L.le_opNorm _))

theorem invPow (h : FlatAlong l f) (m : ℕ) (hl : l ≤ 𝓝[≠] 0) :
    FlatAlong l (fun b => (b^m)⁻¹ • f b) := by
  intro n
  refine ((isBigO_refl (fun b => (b^m)⁻¹) l).smul (h (m+n))).congr' .rfl ?_
  filter_upwards [hl self_mem_nhdsWithin] with b hb
  rw [smul_eq_mul, pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ (show b ≠ 0 from hb))]

theorem cancel (h : FlatAlong l (fun b => b^m • f b)) (hl : l ≤ 𝓝[≠] 0) : FlatAlong l f := by
  refine (h.invPow m hl).congr ?_
  filter_upwards [hl self_mem_nhdsWithin] with b hb
  exact inv_smul_smul₀ (pow_ne_zero _ (show b ≠ 0 from hb)) _

end FlatAlong

theorem weak_div_pow {f : ℝ → E} (h : Weak (m+n) f) :
    Weak n (fun b => (b^m)⁻¹ • f b) := by
  refine Weak.cancel (m := m) (h.congr ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (smul_inv_smul₀ (pow_ne_zero _ (show b ≠ 0 from hb)) _).symm

theorem big_of_weak {f : ℝ → E} (h : Weak (n+1) f) : f =O[𝓝[≠] 0] (· ^ n) := by
  have w := (weak_div_pow h).tendsto.isBigO_one ℝ
  refine ((isBigO_refl (fun b : ℝ => b^n) _).smul w).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact smul_inv_smul₀ (pow_ne_zero _ (show b ≠ 0 from hb)) _
  · exact Eventually.of_forall fun b => mul_one _

theorem flat_iff_weak {f : ℝ → E} : Flat f ↔ ∀ n, Weak n f :=
  ⟨fun h => h.weak, fun h _ => big_of_weak (h _)⟩

theorem trace_zero_of_right {f c : ℝ → E} (h : Trace n f c)
    (hz : Tendsto (fun b => (b^n)⁻¹ • f b) (𝓝[>] 0) (𝓝 0)) (L : ℝ) : c L = 0 := by
  have t : Tendsto (fun b => c (Real.log b)) (𝓝[>] 0) (𝓝 0) := by
    have w := hz.sub ((weak_div_pow h.err).tendsto.mono_left (nhdsGT_le_nhdsNE _))
    rw [sub_self] at w
    refine w.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [smul_sub, sub_sub_cancel, inv_smul_smul₀ (pow_ne_zero _ (ne_of_gt hb))]
  obtain ⟨_, hp⟩ := h.poly
  refine hp.eq_zero_of_tendsto_atBot ?_ L
  have tx : Tendsto Real.exp atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot, Eventually.of_forall Real.exp_pos⟩
  simpa only [Function.comp_def, Real.log_exp] using t.comp tx

/-! ## Univariate log jets -/

/-- `f` represented as `g` evaluated on the graph, where `g` is smooth and polynomial
in the formal log variable. -/
structure LogJet (f : ℝ → E) (g : ℝ → ℝ → E) : Prop where
  eqn : f =ᶠ[𝓝[≠] 0] (fun b => g b (Real.log b))
  poly : ∃ d, ∀ᶠ b in 𝓝 0, P1 d (g b)
  smooth : ∀ L, ContDiffAt ℝ ∞ (fun b => g b L) 0

namespace LogJet

variable {f f' : ℝ → E} {g g' : ℝ → ℝ → E}

theorem plain (hf : ContDiffAt ℝ ∞ f 0) : LogJet f (fun b _ => f b) :=
  ⟨.rfl, ⟨0, .of_forall fun _ => P1.const _⟩, fun _ => hf⟩

theorem congr (h : LogJet f g) (he : f =ᶠ[𝓝[≠] 0] f') : LogJet f' g :=
  ⟨he.symm.trans h.eqn, h.poly, h.smooth⟩

theorem sub (h : LogJet f g) (h' : LogJet f' g') :
    LogJet (fun b => f b - f' b) (fun b L => g b L - g' b L) := by
  obtain ⟨k, hk⟩ := h.poly
  obtain ⟨k', hk'⟩ := h'.poly
  refine ⟨h.eqn.sub h'.eqn, ⟨max k k', ?_⟩, fun L => (h.smooth L).sub (h'.smooth L)⟩
  filter_upwards [hk, hk'] with b a c using
    (a.mono (le_max_left ..)).sub (c.mono (le_max_right ..))

theorem expansion (h : LogJet f g) (n : ℕ) :
    Weak n (fun b => f b - ∑ m ∈ Finset.range n, b^m • coeffD m (fun t => g t (Real.log b))) := by
  obtain ⟨d, hd⟩ := h.poly
  let err b L := g b L - ∑ m ∈ Finset.range n, b^m • coeffD m (fun t => g t L)
  have w : Weak n
      (fun b => ∑ i ∈ Finset.range (d+1), P1.pw d i (Real.log b) • err b i) := by
    refine Weak.sum fun i hi => ?_
    have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have wi : Weak n (fun b => err b i) := weak_coeffD (h.smooth i) n
    simpa only [zero_add] using (P1.pw_poly hi').weak_log.smul wi
  refine w.congr ?_
  filter_upwards [h.eqn, hd.filter_mono nhdsWithin_le_nhds] with b he hp
  have he' : P1 d (err b) :=
    hp.sub (.sum fun m _ => (poly_coeffD hd h.smooth m).const_smul _)
  rw [he]
  exact (he'.interp _).symm

theorem trace (h : LogJet f g)
    (hz : ∀ m < n, ∀ L, coeffD m (fun b => g b L) = 0) :
    Trace n f (fun L => coeffD n (fun b => g b L)) where
  poly := h.poly.imp fun _ hp => poly_coeffD hp h.smooth n
  err := by
    refine (h.expansion _).congr' fun b => ?_
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    intro i hi
    rw [hz i (Finset.mem_range.mp hi), smul_zero]

theorem leading (h : LogJet f g) : Trace 0 f (g 0) := by
  simpa using h.trace (n := 0) (fun _ hm => (Nat.not_lt_zero _ hm).elim)

theorem weak_iff (h : LogJet f g) :
    Weak n f ↔ ∀ m < n, ∀ L, coeffD m (fun b => g b L) = 0 := by
  constructor
  · intro hw m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm L
      exact congrFun ((h.trace (fun i hi => ih i hi (hi.trans hm))).eq_zero_iff.mpr
        (hw.mono hm)) L
  · exact fun hz => (h.trace hz).weak

theorem trace_of_weak (h : LogJet f g) (hw : Weak n f) :
    Trace n f (fun L => coeffD n (fun b => g b L)) :=
  h.trace (h.weak_iff.mp hw)

theorem flat_iff (h : LogJet f g) :
    Flat f ↔ ∀ n L, coeffD n (fun b => g b L) = 0 := by
  simp only [flat_iff_weak, h.weak_iff]
  exact ⟨fun hz m => hz _ m (Nat.lt_succ_self _), fun hz _ m _ => hz m⟩

theorem of_right (h : LogJet f g) (hz : RightFlat f) : Flat f := by
  rw [h.flat_iff]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    exact trace_zero_of_right (h.trace ih)
      ((hz.invPow n (nhdsGT_le_nhdsNE _)).tendsto nhdsWithin_le_nhds)

theorem slice (h : LogJet f g) (hz : RightFlat f) (L : ℝ) : Flat (fun b => g b L) := by
  rw [(plain (h.smooth L)).flat_iff]
  exact fun n _ => h.flat_iff.mp (h.of_right hz) n L

theorem unique (h : LogJet f g) (h' : LogJet f g') (n : ℕ) (L : ℝ) :
    coeffD n (fun b => g b L) = coeffD n (fun b => g' b L) := by
  rw [← sub_eq_zero, ← coeffD_sub (h.smooth L) (h'.smooth L)]
  exact (h.sub h').flat_iff.mp (by simp only [sub_self]; exact FlatAlong.zero) n L

end LogJet

open Classical in
/-- Canonical log-polynomial Taylor coefficient of order `n`, when the germ admits
a smooth representation with polynomial log dependence. -/
def lcoeff (n : ℕ) (f : ℝ → E) (L : ℝ) : E :=
  if h : ∃ g, LogJet f g then coeffD n (fun b => h.choose b L) else 0

theorem LogJet.lcoeff_eq {f : ℝ → E} {g : ℝ → ℝ → E} (h : LogJet f g) (n : ℕ) (L : ℝ) :
    lcoeff n f L = coeffD n (fun b => g b L) := by
  have e : ∃ g, LogJet f g := ⟨_, h⟩
  rw [lcoeff, dite_eq_left e]
  exact e.choose_spec.unique h n L

/-! ## Parameters -/

/-- A log-jet representation uniform throughout a neighborhood of a parameter. -/
def LogFamily (f : ℝ → X → E) (g : ℝ → ℝ → X → E) (x : X) : Prop :=
  ∃ d, ∀ᶠ p : ℝ × X in 𝓝 (0, x),
    (p.1 ≠ 0 → f p.1 p.2 = g p.1 (Real.log p.1) p.2) ∧
    P1 d (fun L => g p.1 L p.2) ∧
    ∀ L, ContDiffAt ℝ ∞ (fun q : ℝ × X => g q.1 L q.2) p

namespace LogFamily

variable {f : ℝ → X → E} {g : ℝ → ℝ → X → E} {x : X}

theorem eventually (h : LogFamily f g x) : ∀ᶠ y in 𝓝 x, LogFamily f g y := by
  obtain ⟨d, hd⟩ := h
  have t : Tendsto (fun y => ((0 : ℝ), y)) (𝓝 x) (𝓝 (0, x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (t.eventually hd.eventually_nhds).mono fun _ hy => ⟨d, hy⟩

theorem smooth (h : LogFamily f g x) (L : ℝ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × X => g q.1 L q.2) (0, x) := by
  obtain ⟨d, hd⟩ := h
  exact hd.self_of_nhds.2.2 L

theorem jet (h : LogFamily f g x) : LogJet (fun b => f b x) (fun b L => g b L x) := by
  obtain ⟨d, hd⟩ := h
  have t : Tendsto (fun b : ℝ => (b, x)) (𝓝 0) (𝓝 (0, x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he := t.eventually hd
  refine ⟨?_, ⟨d, he.mono fun _ h => h.2.1⟩, fun L => ?_⟩
  · filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b hb using hb.1
  · exact (hd.self_of_nhds.2.2 L).comp (0 : ℝ) (contDiffAt_id.prodMk contDiffAt_const)

theorem diff (h : LogFamily f g x) (v : X) :
    LogFamily (fun b y => fderiv ℝ (f b) y v)
      (fun b L y => fderiv ℝ (g b L) y v) x := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, ?_⟩
  filter_upwards [hd.eventually_nhds] with ⟨b, y⟩ h
  have t : Tendsto (fun z => (b, z)) (𝓝 y) (𝓝 (b, y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he := t.eventually h
  have hs := h.self_of_nhds.2.2
  refine ⟨fun hb => ?_, ?_, fun L => ?_⟩
  · have eq : f b =ᶠ[𝓝 y] g b (Real.log b) := he.mono fun _ h => h.1 hb
    rw [eq.fderiv_eq]
  · have hp : P1 d (fun L => fderiv ℝ (g b L) y) :=
      P1.fderiv_at (he.mono fun _ h => h.2.1) fun L =>
        ((hs L).comp y (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    exact hp.clm (ContinuousLinearMap.apply ℝ E v)
  · refine ContDiffAt.clm_apply ?_ contDiffAt_const
    refine ContDiffAt.fderiv ?_ contDiffAt_snd (show ∞+1 ≤ ∞ by simp)
    exact (hs L).comp ((b, y), y) (contDiffAt_fst.fst.prodMk contDiffAt_snd)

theorem lcoeff_germ (h : LogFamily f g x) (n : ℕ) (L : ℝ) :
    (fun y => lcoeff n (fun b => f b y) L) =ᶠ[𝓝 x]
      fun y => coeffD n (fun b => g b L y) :=
  h.eventually.mono fun _ hy => hy.jet.lcoeff_eq n L

theorem cd_lcoeff (h : LogFamily f g x) (n : ℕ) (L : ℝ) :
    ContDiffAt ℝ ∞ (fun y => lcoeff n (fun b => f b y) L) x :=
  (coeffD_cd (h.smooth L)).congr_of_eventuallyEq (h.lcoeff_germ n L)

theorem fderiv_lcoeff (h : LogFamily f g x) (n : ℕ) (L : ℝ) (v : X) :
    fderiv ℝ (fun y => lcoeff n (fun b => f b y) L) x v =
      lcoeff n (fun b => fderiv ℝ (f b) x v) L := by
  rw [(h.lcoeff_germ n L).fderiv_eq, (h.diff v).jet.lcoeff_eq]
  exact coeffD_fderiv (h.smooth L) v

theorem diff_weak (h : LogFamily f g x) (v : X)
    (hw : ∀ᶠ y in 𝓝 x, Weak n (fun b => f b y)) :
    Weak n (fun b => fderiv ℝ (f b) x v) := by
  refine (h.diff v).jet.weak_iff.mpr fun m hm L => ?_
  rw [← (h.diff v).jet.lcoeff_eq, ← h.fderiv_lcoeff]
  have e : (fun y => lcoeff m (fun b => f b y) L) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hw, h.eventually] with y hy h
    rw [h.jet.lcoeff_eq]
    exact h.jet.weak_iff.mp hy m hm L
  rw [e.fderiv_eq]
  simp

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {f : ℝ → (ι → ℝ) → E} {g : ℝ → ℝ → (ι → ℝ) → E} {x : ι → ℝ}

theorem diff_many (h : LogFamily f g x) (l : List ι) :
    LogFamily (fun b => pds l (f b)) (fun b L => pds l (g b L)) x := by
  induction l with
  | nil => exact h
  | cons i _ ih => exact ih.diff (Pi.single i 1)

theorem pds_weak (h : LogFamily f g x) (l : List ι)
    (hw : ∀ᶠ y in 𝓝 x, Weak n (fun b => f b y)) :
    Weak n (fun b => pds l (f b) x) := by
  induction l generalizing x with
  | nil => exact hw.self_of_nhds
  | cons i l ih =>
    refine (h.diff_many l).diff_weak (Pi.single i 1) ?_
    filter_upwards [h.eventually, hw.eventually_nhds] with y hy hy' using ih hy hy'

theorem pds_flat (h : LogFamily f g x) (l : List ι)
    (hf : ∀ᶠ y in 𝓝 x, Flat (fun b => f b y)) :
    Flat (fun b => pds l (f b) x) :=
  flat_iff_weak.mpr fun n => h.pds_weak l (hf.mono fun _ hy => hy.weak n)

end
end LogFamily

/-! ## Switching faces -/

/-- If a log-smooth function is flat on the first open face (here, as `v→0`),
every coefficient at the second face (as `u→0`) is flat as `v→0`. The conclusion even
allows setting both formal log variables as desired, affine-linear in `log v`. -/
theorem switch_flat {g : ℝ → ℝ → ℝ → ℝ → E}
    (hg : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      (∀ U V, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => g q.1 q.2 U V) p) ∧
      ∀ a b c e, P1 d (fun L => g p.1 p.2 (a+b*L) (c+e*L)))
    (hz : ∀ᶠ u in 𝓝[≠] 0, Flat (fun v => g u v (Real.log u) (Real.log v)))
    (n : ℕ) (a b c e : ℝ) :
    Flat (fun v => coeffD n (fun u => g u v (a+b*Real.log v) (c+e*Real.log v))) := by
  let G (m : ℕ) V u U := coeffD m (fun v => g u v U V)
  have mixed (m : ℕ) U V : coeffD n (fun u => G m V u U) = 0 := by
    have hj : LogJet (fun _ => 0) (G m V) := by
      refine ⟨?_, ⟨d, ?_⟩, fun T => ?_⟩
      · -- v-Taylor coefficients vanish, log-u actual, log-v arbitrary
        filter_upwards [hz, hg.curry_nhds.filter_mono nhdsWithin_le_nhds] with u hu huv
        have j : LogJet (fun v => g u v (Real.log u) (Real.log v))
            (fun v => g u v (Real.log u)) :=
          ⟨.rfl, ⟨d, huv.mono fun _ h => by simpa using h.2 (Real.log u) 0 0 1⟩,
            fun T => (huv.self_of_nhds.1 _ _).comp (0 : ℝ)
              (contDiffAt_const.prodMk contDiffAt_id)⟩
        exact (j.flat_iff.mp hu m V).symm
      · filter_upwards [hg.curry_nhds] with u huv
        exact poly_coeffD (f := fun v T => g u v T V)
          (huv.mono fun _ h => by simpa using h.2 0 1 V 0)
          (fun _ => (huv.self_of_nhds.1 _ _).comp (0 : ℝ)
            (contDiffAt_const.prodMk contDiffAt_id)) m
      · exact coeffD_cd ((hg.self_of_nhds.1 T V).comp (0, 0)
          (contDiffAt_snd.prodMk contDiffAt_fst))
    exact hj.flat_iff.mp FlatAlong.zero n U
  let F v L := coeffD n (fun u => g u v (a+b*L) (c+e*L))
  have hj : LogJet (fun v => F v (Real.log v)) F := by
    refine ⟨.rfl, ⟨d, ?_⟩, fun L => coeffD_cd (hg.self_of_nhds.1 _ _)⟩
    have t : Tendsto Prod.swap (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (0, 0)) :=
      continuous_swap.tendsto _
    filter_upwards [(t.eventually hg).curry_nhds] with v hv
    exact poly_coeffD (f := fun u L => g u v (a+b*L) (c+e*L))
      (hv.mono fun _ h => h.2 _ _ _ _)
      (fun _ => (hv.self_of_nhds.1 _ _).comp (0 : ℝ)
        (contDiffAt_id.prodMk contDiffAt_const)) n
  refine hj.flat_iff.mpr fun m L => ?_
  exact (coeffD_comm (hg.mono fun _ h => h.1 (a+b*L) (c+e*L))).symm.trans (mixed m _ _)

end

/-!
# Traces on both faces

Restriction of a profile to a face produces canonically defined log-polynomial
coefficients to all orders. The leading coefficients are respectively `Axis` and
`Far`. There is compatibility at the corner:

* through order three, a radial limit of the outer coefficient toward the axis
  transfers to a radial limit of the inner coefficient toward infinity;
* flatness of the profile at the outer face transfers to rapid decay of *all*
  inner coefficients at infinity.

The compatibility statements apply at a single ray and use only the qualitative
part `BShape` of profile membership.
-/

section

open Filter Set Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

open Columns

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℝ} {k : ℕ}

/-- Ordinary chart for one profile. -/
structure BModel (k : ℕ) (a d : ℝ) (f : ℝ → V 4 → E)
    (g : BCoord × ℝ × ℝ → E) : Prop where
  pos : 0 < a
  rep : BRep a d f g
  smooth : ∀ x ∈ bDom a d, ∀ u, ContDiffAt ℝ ∞ g (x, u)
  lines : ∀ x ∈ bDom a d, ∀ u v : ℝ × ℝ, P1 k (fun t => g (x, u+t•v))

/-- The qualitative statement about each profile separately. -/
def BShape (d : ℝ) (f : ℝ → V 4 → E) := ∃ k a g, BModel k a d f g

section
variable {β : Budget} {a : Hy ℝ} {f : Hy (ℝ → V 4 → E)}

theorem ev_model {g : Hy (BCoord × ℝ × ℝ → E)} (hc : LogChart β (bDom a d) g)
    (hr : Ev (BRep a d f g)) (ha : Ev (0 < a)) :
    ∃ k : ℕ, Ev (BModel k a d f g) := by
  obtain ⟨k, hk⟩ := hc.lines
  refine ⟨k, ?_⟩
  filter_upwards [hk, hc.smooth, hr, ha] with i h s r p using ⟨p, r, s, h⟩

theorem B.shape (hf : B β a d f) (ha : Ev (0 < a)) : Ev (BShape d f) := by
  obtain ⟨g, hc, hr⟩ := hf
  obtain ⟨k, hk⟩ := ev_model hc hr ha
  filter_upwards [hk] with i hi using ⟨_, _, _, hi⟩

end

def outside (n : ℕ) (f : ℝ → V 4 → E) (L : ℝ) (z : V 4) : E :=
  lcoeff n (fun b => f b z) L

def inside (n : ℕ) (f : ℝ → V 4 → E) (L : ℝ) (z : V 4) : E :=
  lcoeff n (fun b => f b (sh (b^4) z)) L

theorem LogFamily.precomp {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → X → E} {g : ℝ → ℝ → X → E} {y : Y} {p : Y → X} {f' : ℝ → Y → E}
    (h : LogFamily f g (p y)) (hp : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ p z)
    (he : ∀ᶠ z in 𝓝 y, ∀ b, f b (p z) = f' b z) :
    LogFamily f' (fun b L z => g b L (p z)) y := by
  obtain ⟨k, hk⟩ := h
  have t₁ := continuous_snd.tendsto ((0 : ℝ), y)
  have t : Tendsto (fun x : ℝ × Y => (x.1, p x.2)) (𝓝 (0, y)) (𝓝 (0, p y)) :=
    (continuous_fst.tendsto _).prodMk_nhds (hp.self_of_nhds.continuousAt.tendsto.comp t₁)
  refine ⟨k, ?_⟩
  filter_upwards [t.eventually hk, t₁.eventually hp, t₁.eventually he] with x hx hp he
  refine ⟨fun hb => (he _).symm.trans (hx.1 hb), hx.2.1, fun L => ?_⟩
  exact (hx.2.2 L).comp x (contDiffAt_fst.prodMk (hp.comp x contDiffAt_snd))

namespace BModel

variable {a s p : ℝ} {z : V 4} {f : ℝ → V 4 → E} {g : BCoord × ℝ × ℝ → E}

theorem affine (h : BModel k a d f g) (x : BCoord) (hx : x ∈ bDom a d)
    (U V c e : ℝ) :
    P1 k (fun L => g (x, U+c*L, V+e*L)) := by
  simpa [mul_comm] using h.lines x hx (U, V) (c, e)

theorem outer_poly (h : BModel k a d f g) (x : BCoord) (hx : x ∈ bDom a d)
    (c : ℝ) : P1 k (fun L => g (x, c, 4*L-c)) := by
  simpa only [zero_mul, add_zero, neg_add_eq_sub] using h.affine x hx c (-c) 0 4

theorem inner_poly (h : BModel k a d f g) (x : BCoord) (hx : x ∈ bDom a d)
    (c : ℝ) : P1 k (fun L => g (x, 4*L-c, c)) := by
  simpa only [zero_mul, add_zero, neg_add_eq_sub] using h.affine x hx (-c) c 4 0

lemma corner_nhds (ha : 0 < a) (hm : (s, p, z, 0) ∈ bDom a d) (hsp : s*p = 0) :
    ∀ᶠ x : BCoord in 𝓝 (s, p, z, 0), 0 ≤ x.1 → 0 ≤ x.2.1 → x ∈ bDom a d := by
  have ht : Continuous (fun x : BCoord => |x.2.2.2|) := continuous_snd.snd.snd.abs
  filter_upwards [bDom_near hm (hsp ▸ zero_lt_one),
    (ht.tendsto (s, p, z, 0)).eventually (ge_mem_nhds (show |(0 : ℝ)| < min a 1 by simp [ha]))]
    with x h h' hs hp using h hs hp h'

theorem outer_family (h : BModel k a d f g) (hz : (p, z) ∈ axisDom d) (hp : 0 < p) :
    LogFamily (fun b (x : ℝ × V 4) => f b (sh x.1 x.2))
      (fun b L x => g ((x.1, b^4/x.1, x.2, b),
        Real.log x.1, 4*L-Real.log x.1)) (p, z) := by
  let v (q : ℝ × ℝ × V 4) : BCoord :=
    (q.2.1, q.1^4/q.2.1, q.2.2, q.1)
  have cv (q : ℝ × ℝ × V 4) (hq : 0 < q.2.1) : ContDiffAt ℝ ∞ v q := by
    unfold v
    fun_prop (disch := exact hq.ne')
  have t := (cv (0, p, z) hp).continuousAt.tendsto
  rw [show v (0, p, z) = (p, 0, z, 0) by simp [v]] at t
  refine ⟨k, ?_⟩
  have hm := bDom_axis h.pos.le hz
  filter_upwards [t.eventually (corner_nhds h.pos hm (by simp)),
    (continuous_snd.fst.tendsto ((0 : ℝ), p, z)).eventually (lt_mem_nhds hp)]
    with ⟨b, r, y⟩ hd hr
  change 0 < r at hr
  have hx : (r, b^4/r, y, b) ∈ bDom a d :=
    hd hr.le (show 0 ≤ b^4/r by positivity)
  refine ⟨fun hb => ?_, h.outer_poly _ hx _, fun L => ?_⟩
  · change b ≠ 0 at hb
    have hs : 0 < b^4/r := by positivity
    have e := h.rep _ _ _ _ hx hr hs (mul_div_cancel₀ _ hr.ne')
    rw [Real.log_div (pow_four_pos hb).ne' hr.ne', Real.log_pow] at e
    exact_mod_cast e
  · have hl : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × V 4 => Real.log q.2.1) (b, r, y) :=
      contDiffAt_snd.fst.log hr.ne'
    exact (h.smooth (v (b, r, y)) hx _).comp (b, r, y) ((cv (b, r, y) hr).prodMk
      (hl.prodMk (contDiffAt_const.sub hl)))

theorem inner_family (h : BModel k a d f g) (hz : (p, z) ∈ farDom d) (hp : 0 < p) :
    LogFamily (fun b (x : ℝ × V 4) => f b (sh (b^4) (sh x.1⁻¹ x.2)))
      (fun b L x => g ((b^4/x.1, x.1, x.2, b),
        4*L-Real.log x.1, Real.log x.1)) (p, z) := by
  let v (q : ℝ × ℝ × V 4) : BCoord :=
    (q.1^4/q.2.1, q.2.1, q.2.2, q.1)
  have cv (q : ℝ × ℝ × V 4) (hq : 0 < q.2.1) : ContDiffAt ℝ ∞ v q := by
    unfold v
    fun_prop (disch := exact hq.ne')
  have t := (cv (0, p, z) hp).continuousAt.tendsto
  rw [show v (0, p, z) = (0, p, z, 0) by simp [v]] at t
  refine ⟨k, ?_⟩
  have hm := bDom_far h.pos.le hz
  filter_upwards [t.eventually (corner_nhds h.pos hm (by simp)),
    (continuous_snd.fst.tendsto ((0 : ℝ), p, z)).eventually (lt_mem_nhds hp)]
    with ⟨b, r, y⟩ hd hr
  change 0 < r at hr
  have hx : (b^4/r, r, y, b) ∈ bDom a d :=
    hd (show 0 ≤ b^4/r by positivity) hr.le
  refine ⟨fun hb => ?_, h.inner_poly _ hx _, fun L => ?_⟩
  · change b ≠ 0 at hb
    have hs : 0 < b^4/r := by positivity
    have e := h.rep _ _ _ _ hx hs hr (div_mul_cancel₀ _ hr.ne')
    rw [Real.log_div (pow_four_pos hb).ne' hr.ne', Real.log_pow] at e
    simpa only [sh_sh, ← div_eq_mul_inv, Nat.cast_ofNat] using e
  · have hl : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × V 4 => Real.log q.2.1) (b, r, y) :=
      contDiffAt_snd.fst.log hr.ne'
    exact (h.smooth (v (b, r, y)) hx _).comp (b, r, y) ((cv (b, r, y) hr).prodMk
      ((contDiffAt_const.sub hl).prodMk hl))

theorem outside_eq (h : BModel k a d f g) (hz : (p, z) ∈ axisDom d) (hp : 0 < p)
    (n : ℕ) (L : ℝ) :
    outside n f L (sh p z) =
      coeffD n (fun b => g ((p, b^4/p, z, b), Real.log p, 4*L-Real.log p)) :=
  (h.outer_family hz hp).jet.lcoeff_eq n L

theorem outer_cover (hz : punct d z) :
    ∃ p y, (p, y) ∈ axisDom d ∧ 0 < p ∧ sh p y = z :=
  ⟨_, _, axisDom_canon hz,
    hz.2, sh_sh_inv hz.2.ne' _⟩

theorem outside_p1 (h : BModel k a d f g) (hz : punct d z) (n : ℕ) :
    P1 k (fun L => outside n f L z) := by
  obtain ⟨p, y, hy, hp, rfl⟩ := outer_cover hz
  simp only [h.outside_eq hy hp]
  exact poly_coeffD
    ((bDom_outer h.pos hy).mono fun b hb => h.outer_poly _ hb (Real.log p))
    (h.outer_family hy hp).jet.smooth n

theorem inside_eq (h : BModel k a d f g) (hz : (p, z) ∈ farDom d) (hp : 0 < p)
    (n : ℕ) (L : ℝ) :
    inside n f L (sh p⁻¹ z) =
      coeffD n (fun b => g ((b^4/p, p, z, b), 4*L-Real.log p, Real.log p)) :=
  (h.inner_family hz hp).jet.lcoeff_eq n L

theorem inner_cover (hz : slab d z) :
    ∃ p y, (p, y) ∈ farDom d ∧ 0 < p ∧ sh p⁻¹ y = z :=
  ⟨_, _, farDom_canon hz,
    inv_pos.mpr (kap_one_pos z), sh_inv_sh (inv_pos.mpr (kap_one_pos z)).ne' _⟩

theorem inside_p1 (h : BModel k a d f g) (hz : slab d z) (n : ℕ) :
    P1 k (fun L => inside n f L z) := by
  obtain ⟨p, y, hy, hp, rfl⟩ := inner_cover hz
  simp only [h.inside_eq hy hp]
  exact poly_coeffD
    ((bDom_inner h.pos hy).mono fun b hb => h.inner_poly _ hb (Real.log p))
    (h.inner_family hy hp).jet.smooth n

end BModel

namespace BShape

variable {z : V 4} {f : ℝ → V 4 → E}

theorem outer (hf : BShape d f) :
    ∃ G, ∀ z, punct d z → LogFamily (fun b z => f b z) G z := by
  obtain ⟨k, a, g, h⟩ := hf
  let v (z : V 4) := rz z
  refine ⟨fun b L z =>
    let p := v z
    g ((p, b^4/p, sh (v z)⁻¹ z, b), Real.log p, 4*L-Real.log p), fun z hz => ?_⟩
  have hp (x) (hx : punct d x) : 0 < v x := hx.2
  have hf := h.outer_family (axisDom_canon hz) (hp _ hz)
  refine hf.precomp (p := fun y => (v y, sh (v y)⁻¹ y)) ?_ ?_
  · filter_upwards [hz.eventually] with x hx
    have H : ContDiffAt ℝ ∞ v x :=
      contDiffAt_rz (hp _ hx)
    have I := H.inv (hp _ hx).ne'
    exact H.prodMk (contDiff_sh.contDiffAt.comp x (I.prodMk contDiffAt_id))
  · filter_upwards [hz.eventually] with x hx b
    rw [sh_sh_inv (hp _ hx).ne']

theorem inner (hf : BShape d f) :
    ∃ G, ∀ z, slab d z → LogFamily (fun b z => f b (sh (b^4) z)) G z := by
  obtain ⟨k, a, g, h⟩ := hf
  let v (z : V 4) := kap 1 z
  refine ⟨fun b L z =>
    let p := (v z)⁻¹
    g ((b^4/p, p, sh (v z)⁻¹ z, b), 4*L-Real.log p, Real.log p), fun z hz => ?_⟩
  have hp (x) (hx : slab d x) : 0 < v x := by exact kap_one_pos x
  have hf := h.inner_family (farDom_canon hz) (inv_pos.mpr (hp _ hz))
  refine hf.precomp (p := fun y => ((v y)⁻¹, sh (v y)⁻¹ y)) ?_ ?_
  · filter_upwards [hz.eventually] with x hx
    have H : ContDiffAt ℝ ∞ v x :=
      (contDiffAt_kap (kap_one_pos x)).comp x (contDiffAt_const.prodMk contDiffAt_id)
    have I := H.inv (hp _ hx).ne'
    exact I.prodMk (contDiff_sh.contDiffAt.comp x (I.prodMk contDiffAt_id))
  · filter_upwards [hz.eventually] with x hx b
    rw [inv_inv, sh_sh_inv (hp _ hx).ne']

theorem outside_trace (hf : BShape d f) (hz : punct d z) {n : ℕ}
    (hw : Weak n (fun b => f b z)) :
    Trace n (fun b => f b z) (fun L => outside n f L z) := by
  obtain ⟨_, h⟩ := hf.outer
  simp only [outside, (h z hz).jet.lcoeff_eq]
  exact (h z hz).jet.trace_of_weak hw

theorem outside_trace_zero (hf : BShape d f) (hz : punct d z) :
    Trace 0 (fun b => f b z) (fun L => outside 0 f L z) := by
  obtain ⟨_, h⟩ := hf.outer
  exact hf.outside_trace hz (h z hz).jet.leading.weak

theorem outside_smooth (hf : BShape d f) (hz : punct d z) (n : ℕ) (L : ℝ) :
    ContDiffAt ℝ ∞ (outside n f L) z := by
  obtain ⟨_, h⟩ := hf.outer
  exact (h z hz).cd_lcoeff n L

theorem inside_trace (hf : BShape d f) (hz : slab d z) {n : ℕ}
    (hw : Weak n (fun b => f b (sh (b^4) z))) :
    Trace n (fun b => f b (sh (b^4) z)) (fun L => inside n f L z) := by
  obtain ⟨_, h⟩ := hf.inner
  simp only [inside, (h z hz).jet.lcoeff_eq]
  exact (h z hz).jet.trace_of_weak hw

theorem inside_trace_zero (hf : BShape d f) (hz : slab d z) :
    Trace 0 (fun b => f b (sh (b^4) z)) (fun L => inside 0 f L z) := by
  obtain ⟨_, h⟩ := hf.inner
  exact hf.inside_trace hz (h z hz).jet.leading.weak

theorem inside_smooth (hf : BShape d f) (hz : slab d z) (n : ℕ) (L : ℝ) :
    ContDiffAt ℝ ∞ (inside n f L) z := by
  obtain ⟨_, h⟩ := hf.inner
  exact (h z hz).cd_lcoeff n L

theorem outer_pds_flat (hf : BShape d f) (hz : punct d z)
    (hw : ∀ᶠ y in 𝓝 z, Flat (fun b => f b y)) (l : List (Fin 4)) :
    Flat (fun b => pds l (f b) z) := by
  obtain ⟨_, h⟩ := hf.outer
  exact (h z hz).pds_flat l hw

end BShape

/-! ## Rapid decay -/

theorem fourth_limit : Tendsto (· ^ 4) (𝓝[≠] (0 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using! (((continuous_id' (X := ℝ)).pow 4).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with b hb using pow_four_pos hb

theorem BShape.inside_rapid {z : V 4} {f : ℝ → V 4 → E}
    (hf : BShape d f) (hz : slab d z) (hann : ann 0 z)
    (hflat : ∀ᶠ s in 𝓝[>] 0, Flat (fun b => f b (sh s z))) (n : ℕ) (L : ℝ) :
    FarFlat (inside n f L) z := by
  obtain ⟨k, a, g, h⟩ := hf
  let v (q : ℝ × ℝ) : BCoord := (q.1^4, q.2^4, z, q.2*q.1)
  let G u w U V := g (v (u, w), 4*U, 4*V)
  have cv : ContDiff ℝ ∞ v := by unfold v; fun_prop
  have h₀ : (0, z) ∈ farDom d := ⟨le_rfl, hann, hz⟩
  have ev : ∀ᶠ q in 𝓝 (0, 0), v q ∈ bDom a d := by
    have t := cv.continuous.tendsto (0, 0)
    rw [show v (0, 0) = (0, 0, z, 0) by simp [v]] at t
    filter_upwards [t.eventually (BModel.corner_nhds h.pos (bDom_far h.pos.le h₀) (by simp))] with q hq
    exact hq (show 0 ≤ q.1^4 by positivity) (show 0 ≤ q.2^4 by positivity)
  have hz' : ∀ᶠ u in 𝓝[≠] 0, Flat (fun w => G u w (Real.log u) (Real.log w)) := by
    filter_upwards [fourth_limit.eventually hflat,
      ev.curry_nhds.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with u hflat hev hu
    refine (hflat.scale hu).congr ?_
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hmem hw
    rw [mul_comm, h.rep _ _ _ _ (show (u^4, w^4, z, w*u) ∈ _ from hmem)
      (pow_four_pos hu) (pow_four_pos hw) (by ring), Real.log_pow, Real.log_pow]
    rw [Nat.cast_ofNat]
  have hswitch : Flat (fun w => coeffD n
      (fun u => G u w (L+(-1)*Real.log w) (0+1*Real.log w))) := by
    refine switch_flat (d := k) ?_ hz' n L (-1) 0 1
    filter_upwards [ev] with q hq
    refine ⟨fun A B => ?_, fun A B C D => ?_⟩
    · exact (h.smooth _ hq (4*A, 4*B)).comp q (cv.contDiffAt.prodMk contDiffAt_const)
    · simpa only [G, mul_add, ← mul_assoc] using h.affine _ hq (4*A) (4*C) (4*B) (4*D)
  rw [FarFlat, FlatAlong.right_iff_fourth]
  refine FlatAlong.cancel (m := n) (hswitch.congr ?_) le_rfl
  filter_upwards [fourth_limit.eventually (hann.eventually_left.filter_mono nhdsWithin_le_nhds),
    self_mem_nhdsWithin] with w hw hw'
  have hp := pow_four_pos hw'
  rw [h.inside_eq ⟨hp.le, hw, hz⟩ hp, ← coeffD_scale]
  simp only [G, v, mul_add, neg_one_mul, mul_neg, one_mul, zero_add,
    mul_pow, mul_div_cancel_left₀ _ hp.ne', Real.log_pow, Nat.cast_ofNat, sub_eq_add_neg]

/-! ## Low coefficients -/

lemma coeffD_freeze {g : ℝ × ℝ → E} (hg : ContDiffAt ℝ ∞ g (0, 0)) {n : ℕ} (hn : n < 4)
    (p : ℝ) :
    coeffD n (fun b => g (b^4/p, b)) = coeffD n (fun b => g (0, b)) := by
  have h : ContDiffAt ℝ ∞ (fun b => g (b^4/p, b)) 0 := by
    refine ContDiffAt.comp (f := fun b => (b^4/p, b)) (g := g) 0 ?_ ?_
    · simpa using hg
    · fun_prop
  have h' : ContDiffAt ℝ ∞ (fun b => g (0, b)) 0 :=
    hg.comp (f := fun b => (0, b)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  have w : Weak 4 (fun b => b^4/p) :=
    ((Weak.mon 4).const_smul p⁻¹).congr' fun _ => (div_eq_inv_mul ..).symm
  have wd : Weak 4 (fun b => g (b^4/p, b) - g (0, b)) := by
    refine Weak.comp_sub ?_ hg ?_ ?_
    · simpa [Prod.mk_sub_mk] using w.prodMk (Weak.zero (E := ℝ))
    · simpa [Prod.mk_sub_mk] using (w.mono (by decide : 1 ≤ 4)).prodMk Weak.id
    · simpa [Prod.mk_sub_mk] using (Weak.zero (E := ℝ)).prodMk Weak.id
  rw [← sub_eq_zero, ← coeffD_sub h h']
  exact (LogJet.plain (h.sub h')).weak_iff.mp wd n hn 0

namespace BModel

variable {a s p : ℝ} {z : V 4} {f : ℝ → V 4 → E} {g : BCoord × ℝ × ℝ → E} {n : ℕ} {L : ℝ}

lemma eventually_b (ha : 0 < a) (h0 : (s, p, z, 0) ∈ bDom a d) :
    ∀ᶠ b in 𝓝 (0 : ℝ), (s, p, z, b) ∈ bDom a d := by
  obtain ⟨hs, hp, hn, hd, hsp, _⟩ := mem_bDom.mp h0
  filter_upwards [continuous_abs.continuousAt.eventually
    (ge_mem_nhds (show |(0:ℝ)| < min a 1 by simp [ha]))] with b hb
  exact ⟨hs, hp, hn, hd, hsp, hb⟩

/-- Chart of low coefficients at the outer face (freezing at the face). -/
def edgeOut (n : ℕ) (g : BCoord × ℝ × ℝ → E) (L : ℝ) : (ℝ × V 4) × ℝ → E :=
  fun ((p, z), V) => coeffD n (fun b => g ((p, 0, z, b), V, 4*L-V))

theorem outside_edge (h : BModel k a d f g) (hz : (p, z) ∈ axisDom d) (hp : 0 < p)
    (hn : n < 4) (L : ℝ) :
    outside n f L (sh p z) = edgeOut n g L ((p, z), Real.log p) := by
  rw [h.outside_eq hz hp]
  refine coeffD_freeze (g := fun q => g ((p, q.1, z, q.2), Real.log p, 4*L-Real.log p)) ?_ hn p
  have hb := bDom_axis h.pos.le hz
  refine (h.smooth _ hb _).comp (f := fun q => ((p, q.1, z, q.2), Real.log p, 4*L-Real.log p)) (0, 0) ?_
  fun_prop

theorem edgeOut_smooth (h : BModel k a d f g) (hz : (p, z) ∈ axisDom d) (V : ℝ) :
    ContDiffAt ℝ ∞ (edgeOut n g L) ((p, z), V) := by
  have hb := bDom_axis h.pos.le hz
  let v (x : ℝ × (ℝ × SmoothBranching.V 4) × ℝ) :=
    ((x.2.1.1, (0 : ℝ), x.2.1.2, x.1), x.2.2, 4*L-x.2.2)
  exact coeffD_cd ((h.smooth _ hb _).comp (f := v) (0, (p, z), V) (by unfold v; fun_prop))

theorem edgeOut_poly (h : BModel k a d f g) (hz : (p, z) ∈ axisDom d) :
    P1 k (fun V => edgeOut n g L ((p, z), V)) := by
  have hb := bDom_axis h.pos.le hz
  refine poly_coeffD (f := fun b V => g ((p, 0, z, b), V, 4*L-V)) ?_ ?_ n
  · filter_upwards [eventually_b h.pos hb] with b hb'
    simpa [sub_eq_add_neg] using h.affine _ hb' 0 (4*L) 1 (-1)
  · intro V
    exact (h.smooth _ hb _).comp (f := fun b => ((p, 0, z, b), V, 4*L-V)) 0 (by fun_prop)

/-- Chart of low coefficients at the inner face (freezing at the face). -/
def edgeIn (n : ℕ) (g : BCoord × ℝ × ℝ → E) (L : ℝ) : (ℝ × V 4) × ℝ → E :=
  fun ((p, z), V) => coeffD n (fun b => g ((0, p, z, b), 4*L-V, V))

theorem inside_edge (h : BModel k a d f g) (hz : (p, z) ∈ farDom d) (hp : 0 < p)
    (hn : n < 4) (L : ℝ) :
    inside n f L (sh p⁻¹ z) = edgeIn n g L ((p, z), Real.log p) := by
  rw [h.inside_eq hz hp]
  refine coeffD_freeze (g := fun q => g ((q.1, p, z, q.2), 4*L-Real.log p, Real.log p)) ?_ hn p
  have hb := bDom_far h.pos.le hz
  refine (h.smooth _ hb _).comp (f := fun q => ((q.1, p, z, q.2), 4*L-Real.log p, Real.log p)) (0, 0) ?_
  fun_prop

theorem edgeIn_smooth (h : BModel k a d f g) (hz : (p, z) ∈ farDom d) (V : ℝ) :
    ContDiffAt ℝ ∞ (edgeIn n g L) ((p, z), V) := by
  have hb := bDom_far h.pos.le hz
  let v (x : ℝ × (ℝ × SmoothBranching.V 4) × ℝ) :=
    (((0 : ℝ), x.2.1.1, x.2.1.2, x.1), 4*L-x.2.2, x.2.2)
  exact coeffD_cd ((h.smooth _ hb _).comp (f := v) (0, (p, z), V) (by unfold v; fun_prop))

theorem edgeIn_poly (h : BModel k a d f g) (hz : (p, z) ∈ farDom d) :
    P1 k (fun V => edgeIn n g L ((p, z), V)) := by
  have hb := bDom_far h.pos.le hz
  refine poly_coeffD (f := fun b V => g ((0, p, z, b), 4*L-V, V)) ?_ ?_ n
  · filter_upwards [eventually_b h.pos hb] with b hb'
    simpa [sub_eq_add_neg] using h.affine _ hb' (4*L) 0 (-1) 1
  · intro V
    exact (h.smooth _ hb _).comp (f := fun b => ((0, p, z, b), 4*L-V, V)) 0 (by fun_prop)

end BModel

theorem right_limit {f : ℝ → E} {g : ℝ → ℝ → E} {c : E}
    (eqn : ∀ᶠ p in 𝓝[>] 0, f p = g p (Real.log p))
    (poly : ∀ᶠ p in 𝓝 0, 0 ≤ p → P1 k (g p))
    (sm : ∀ L, ContDiffAt ℝ ∞ (fun p => g p L) 0) :
    Tendsto f (𝓝[>] 0) (𝓝 c) ↔ ∀ L, g 0 L = c := by
  have t : Tendsto (fun b : ℝ => b^2) (𝓝 0) (𝓝 0) := by
    simpa using! ((continuous_id' (X := ℝ)).pow 2).tendsto 0
  have t' : Tendsto (fun b : ℝ => b^2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨t.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with b hb using sq_pos_of_ne_zero hb
  have h : LogJet (fun b => f (b^2)) (fun b L => g (b^2) (2*L)) := by
    refine ⟨?_, ⟨k, ?_⟩, ?_⟩
    · filter_upwards [t'.eventually eqn] with b hb
      rw [hb, Real.log_pow, Nat.cast_ofNat]
    · filter_upwards [t.eventually poly] with b hb
      have l : P1 1 (fun L : ℝ => 2*L) := P1.id.const_smul _
      simpa using (hb (sq_nonneg b)).comp l
    · intro L
      refine ContDiffAt.comp (g := fun p => g p (2*L)) (f := fun b => b^2) 0 ?_
        (contDiffAt_id.pow _)
      simpa using sm (2*L)
  have tr := h.leading
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at tr
  constructor
  · intro hf L
    have tx : Tendsto (fun b => (b^0)⁻¹ • (f (b^2) - c)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using
        (hf.comp (t'.mono_left (nhdsGT_le_nhdsNE _))).sub_const c
    have := trace_zero_of_right (tr.sub (.const c)) tx (L/2)
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), sub_eq_zero] using this
  · intro hg
    have w : Weak 1 (fun b => f (b^2) - c) := by simpa [hg] using tr.err
    have s : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (by simpa using Real.continuous_sqrt.tendsto 0 :
          Tendsto Real.sqrt (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with p hp using (Real.sqrt_pos.mpr hp).ne'
    refine (w.tendsto_of_sub.comp s).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [Function.comp_apply, Real.sq_sqrt (le_of_lt hp)]

namespace BModel

variable {a s p : ℝ} {z : V 4} {f : ℝ → V 4 → E} {g : BCoord × ℝ × ℝ → E} {n : ℕ}

theorem outside_limit (h : BModel k a d f g) (hz : (0, z) ∈ axisDom d)
    (hn : n < 4) (L : ℝ) (c : E) :
    Tendsto (fun p => outside n f L (sh p z)) (𝓝[>] 0) (𝓝 c) ↔
      ∀ V, edgeOut n g L ((0, z), V) = c := by
  have mem := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (axisDom_near hz)
  refine right_limit (k := k) (g := fun p V => edgeOut n g L ((p, z), V)) ?_ ?_ ?_
  · filter_upwards [mem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p hm hp
    exact h.outside_edge (hm (le_of_lt hp)) hp hn L
  · exact mem.mono fun _ hm hp => h.edgeOut_poly (hm hp)
  · exact fun V => (h.edgeOut_smooth hz V).comp (f := fun p => ((p, z), V)) 0
      ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)

theorem inside_limit (h : BModel k a d f g) (hz : (0, z) ∈ farDom d)
    (hn : n < 4) (L : ℝ) (c : E) :
    Tendsto (fun p => inside n f L (sh p⁻¹ z)) (𝓝[>] 0) (𝓝 c) ↔
      ∀ V, edgeIn n g L ((0, z), V) = c := by
  have mem := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (farDom_near hz)
  refine right_limit (k := k) (g := fun p V => edgeIn n g L ((p, z), V)) ?_ ?_ ?_
  · filter_upwards [mem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p hm hp
    exact h.inside_edge (hm (le_of_lt hp)) hp hn L
  · exact mem.mono fun _ hm hp => h.edgeIn_poly (hm hp)
  · exact fun V => (h.edgeIn_smooth hz V).comp (f := fun p => ((p, z), V)) 0
      ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)

end BModel

theorem BShape.corner {z : V 4} {f : ℝ → V 4 → E} (hf : BShape d f)
    (hz : slab d z) (hann : ann 0 z)
    {n : ℕ} (hn : n < 4) (L : ℝ) (c : E) :
    Tendsto (fun s => outside n f L (sh s z)) (𝓝[>] 0) (𝓝 c) ↔
      Tendsto (fun p => inside n f L (sh p⁻¹ z)) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨k, a, g, h⟩ := hf
  rw [h.outside_limit ⟨le_rfl, hann, diamond_sh_zero.mpr hz⟩ hn,
    h.inside_limit ⟨le_rfl, hann, hz⟩ hn]
  constructor <;> intro h V <;>
    simpa [BModel.edgeIn, BModel.edgeOut] using h (4*L - V)

/-! ## Tame leading traces -/

section

variable {β : Budget} {a : Hy ℝ} {f : Hy (ℝ → V 4 → E)}

theorem B.outside_poly (hf : B β a d f) (ha : Ev (0 < a)) :
    ∃ k : ℕ, Ev (∀ z, punct d z → ∀ n : ℕ, P1 k (fun L => outside n f L z)) := by
  obtain ⟨g, hc, hr⟩ := hf
  obtain ⟨k, hk⟩ := ev_model hc hr ha
  refine ⟨k, ?_⟩
  filter_upwards [hk] with i hi z hz n using hi.outside_p1 hz n

theorem B.inside_poly (hf : B β a d f) (ha : Ev (0 < a)) :
    ∃ k : ℕ, Ev (∀ z, slab d z → ∀ n : ℕ, P1 k (fun L => inside n f L z)) := by
  obtain ⟨g, hc, hr⟩ := hf
  obtain ⟨k, hk⟩ := ev_model hc hr ha
  refine ⟨k, ?_⟩
  filter_upwards [hk] with i hi z hz n using hi.inside_p1 hz n

theorem B.outside_axis (hf : B β a d f) (ha : Ev (0 < a)) {L : Hy ℝ} (hL : L ≲[β] 1) :
    Axis β d (outside 0 f L) := by
  obtain ⟨g, hc, hr⟩ := hf
  obtain ⟨k, hk⟩ := ev_model hc hr ha
  refine ⟨_, hc.pull (fun x => ((x.1.1, 0, x.1.2, 0),
      x.2, 4*L-x.2)) ?_ ?_, ?_⟩
  · filter_upwards [ha] with i hi x hx u v
    refine ⟨_, bDom_axis hi.le hx, (u, 4*L-u), (v, -v), fun r => ?_⟩
    simp [← sub_sub]
    exact sub_eq_add_neg ..
  · intro γ he x hx u hu
    have h : TameAt γ (fun p => p) (x, u) := .id_prod (axis_bound hx) hu
    have hl : TameAt γ (fun _ => 4*L) (x, u) :=
      (.const (by ugrow [hL.mono he]))
    exact (h.fst.fst.prodMk ((JAt.const1 _).prodMk
      (h.fst.snd.prodMk (.const1 _)))).prodMk (h.snd.prodMk (hl.sub h.snd))
  · filter_upwards [hk] with i hi p z hz hp
    rw [hi.outside_eq hz hp, coeffD_zero, zero_pow (by decide), zero_div]

theorem B.inside_far (hf : B β a d f) (ha : Ev (0 < a)) {L : Hy ℝ} (hL : L ≲[β] 1) :
    Far β d (inside 0 f L) := by
  obtain ⟨g, hc, hr⟩ := hf
  obtain ⟨k, hk⟩ := ev_model hc hr ha
  refine ⟨_, hc.pull (fun x => ((0, x.1.1, x.1.2, 0),
      4*L-x.2, x.2)) ?_ ?_, ?_⟩
  · filter_upwards [ha] with i hi x hx u v
    refine ⟨_, bDom_far hi.le hx, (4*L-u, u), (-v, v), fun r => ?_⟩
    simp [← sub_sub]
    exact sub_eq_add_neg ..
  · intro γ he x hx u hu
    have h : TameAt γ (fun p => p) (x, u) := .id_prod (far_bound hx) hu
    have hl : TameAt γ (fun _ => 4*L) (x, u) :=
      (.const (by ugrow [hL.mono he]))
    exact ((JAt.const1 _).prodMk (h.fst.fst.prodMk
      (h.fst.snd.prodMk (.const1 _)))).prodMk ((hl.sub h.snd).prodMk h.snd)
  · filter_upwards [hk] with i hi p z hz hp
    rw [hi.inside_eq hz hp, coeffD_zero, zero_pow (by decide), zero_div]

end

end

/-!
# Inner coefficients of arbitrary order

We want to do some physics calculations at the inner face without quantitative
estimates, for one profile at a time. At this level, each coefficient is Laurent at
infinity (smooth with polynomial log dependence, aside from a pole of order depending
on the coefficient). For convenience we work locally in time; on any compact time
interval we can even use the quantitative `Far` calculus with constants specific to
that profile and interval.

Here we also give some additional results about the far class, including stability of
rapid decay under differentiation.
-/

section

open Filter Set Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

open Columns

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℝ}

/-- Far shape, locally in time. -/
def FarShape (d : ℝ) (f : V 4 → E) := ∀ d' < d, Far .base d' f

namespace FarShape

variable {f : V 4 → E}

/-- Construct from a far chart. No bounds on the chart are assumed. -/
theorem mk {k : ℕ} (g : ℝ × V 4 → ℝ → E)
    (sm : ∀ x ∈ farDom d, ∀ L, ContDiffAt ℝ ∞ (fun y => g y L) x)
    (poly : ∀ x ∈ farDom d, P1 k (g x))
    (rep : ∀ p z, (p, z) ∈ farDom d → 0 < p → f (sh p⁻¹ z) = g (p, z) (Real.log p)) :
    FarShape d f := by
  intro d' hd
  let K := {x : ℝ × V 4 | 0 ≤ x.1 ∧ kap x.1 x.2 = 1 ∧ |x.2 0| ≤ d'}
  have sub : K ⊆ farDom d :=
    fun _ hx => ⟨hx.1, ann_of_kap_one hx.1 hx.2.1, hx.2.2.trans_lt hd⟩
  have compact : IsCompact K := by
    refine (isCompact_closedBall 0 (max d 2)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_eq continuous_kap continuous_const).inter
          (isClosed_le ((continuous_apply 0).comp continuous_snd).abs continuous_const))
    · intro x hx
      simpa [Metric.mem_closedBall] using farDom_norm (sub hx)
  have mem {p z} (hx : (p, z) ∈ farDom d') : (p/kap p z, sh (kap p z)⁻¹ z) ∈ K := by
    obtain ⟨hp, hn, hz⟩ := mem_farDom.mp hx
    exact ⟨div_nonneg hp hn.kap_pos.le,
      (kap_div hn.kap_pos ..).trans (div_self hn.kap_pos.ne'), le_of_lt hz⟩
  let Q (x : (ℝ × V 4) × ℝ) := ∑ i ∈ Finset.range (k+1), P1.pw k i x.2 • g x.1 i
  have eqQ (x) (hx : x ∈ K) (L) : Q (x, L) = g x L := ((poly x (sub hx)).interp L).symm
  have chart : LogChart .base K Q := by
    apply LogChart.sum
    intro i hi
    refine (LogChart.coord.p1 (P1.pw_poly (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))).smul ?_
    exact LogChart.of_base fun _ hx =>
      .of_compact compact (fun _ hx => sm _ (sub hx) _) hx
  refine ⟨_, chart.pull (fun x =>
    let r := kap x.1.1 x.1.2
    ((x.1.1/r, sh r⁻¹ x.1.2), x.2 - Real.log r)) ?_ ?_, ?_⟩
  · exact .of_forall (by
      intro i x hx u v
      refine ⟨_, mem hx, u - Real.log (kap x.1 x.2), v, fun r => ?_⟩
      dsimp only
      rw [add_sub_right_comm])
  · intro γ _ x hx u hu
    have hp : TameAt γ (fun p => p) (x, u) := .id_prod (far_bound hx) hu
    have hb : 1 ≲[γ] kap x.1 x.2 := ann_kap_bound (hx.mono fun hx => hx.2.1)
    have hk := hp.fst.fst.kap1 hp.fst.snd hb
    exact ((hp.fst.fst.div1 hk hb).prodMk ((hk.inv1 hb).sh1 hp.fst.snd)).prodMk
      (hp.snd.sub (hk.log1 hb))
  · refine .of_forall ?_
    intro i p z hx hp
    have hk := hx.2.1.kap_pos
    rw [eqQ _ (mem hx), ← Real.log_div hp.ne' hk.ne',
      ← rep _ _ (sub (mem hx)) (div_pos hp hk), sh_sh, inv_div,
      div_mul_eq_mul_div, mul_inv_cancel₀ hk.ne', one_div]

end FarShape

structure FarModel (k : ℕ) (d : ℝ) (f : V 4 → E) (g : (ℝ × V 4) × ℝ → E) : Prop where
  smooth : ∀ x ∈ farDom d, ∀ L, ContDiffAt ℝ ∞ g (x, L)
  poly : ∀ x ∈ farDom d, P1 k (fun L => g (x, L))
  rep : ∀ p z, (p, z) ∈ farDom d → 0 < p → f (sh p⁻¹ z) = g ((p, z), Real.log p)

theorem Far.model {β : Budget} {f : Hy (V 4 → E)} (hf : Far β d f) :
    Ev (∃ k g, FarModel k d f g) := by
  obtain ⟨g, hg, hr⟩ := hf
  obtain ⟨k, hk⟩ := hg.poly
  filter_upwards [hg.smooth, hk, hr] with i hs hp hr using ⟨k, g, hs, hp, hr⟩

theorem Far.shape {β : Budget} {f : Hy (V 4 → E)} (hf : Far β d f) :
    Ev (FarShape d f) := by
  filter_upwards [hf.model] with i h
  obtain ⟨k, g, hg⟩ := h
  exact FarShape.mk _ (fun x hx L =>
    (hg.smooth x hx L).comp x (contDiffAt_id.prodMk contDiffAt_const)) hg.poly hg.rep

theorem FarShape.model {f : V 4 → E} (hf : FarShape d f) {d' : ℝ} (hd : d' < d) :
    ∃ k g, FarModel k d' f g :=
  ev_const.mp (hf _ hd).model

/-! ## Laurent property of inner coefficients -/

namespace BShape

variable {f : ℝ → V 4 → E}

theorem inside_low (hf : BShape d f) {n : ℕ} (hn : n < 4) (L : ℝ) :
    FarShape d (inside n f L) := by
  obtain ⟨k, a, g, h⟩ := hf
  exact FarShape.mk (fun x V => BModel.edgeIn n g L (x, V))
    (fun x hx V => (h.edgeIn_smooth hx V).comp (f := fun y => (y, V)) x
      (contDiffAt_id.prodMk contDiffAt_const))
    (fun _ hx => h.edgeIn_poly hx)
    (fun _ _ hx hp => h.inside_edge hx hp hn L)

/-- Higher inner coefficients are Laurent. Use `b = p * t` to regularize the path
producing the coefficient. (The claimed pole order is generous.) -/
theorem inside_high (hf : BShape d f) (n : ℕ) (L : ℝ) :
    FarShape d (fun z => (kap 1 z)⁻¹^n • inside n f L z) := by
  obtain ⟨k, a, g, h⟩ := hf
  let v (x : ℝ × ℝ × V 4) :=
    (x.2.1^3 * x.1^4, x.2.1, x.2.2, x.2.1*x.1)
  let G V x := g (v x, 4*L-V, V)
  have cv : ContDiff ℝ ∞ v := by unfold v; fun_prop
  have zero (x : ℝ × V 4) : v (0, x) = (0, x.1, x.2, 0) := by simp [v]
  have sm x (hx : x ∈ farDom d) V : ContDiffAt ℝ ∞ (G V) (0, x) := by
    have : v (0, x) ∈ bDom a d := by rw [zero]; exact bDom_far h.pos.le hx
    exact (h.smooth _ this (4*L-V, V)).comp (0, x) (cv.contDiffAt.prodMk contDiffAt_const)
  refine FarShape.mk (k := k) (fun x V =>
    (kap x.1 x.2)⁻¹^n • coeffD n (fun t => G V (t, x))) ?_ ?_ ?_
  · intro x hx V
    exact (((contDiffAt_kap hx.2.1.kap_pos).inv hx.2.1.kap_pos.ne').pow n).smul
      (coeffD_cd (sm _ hx V))
  · intro x hx
    refine (poly_coeffD (f := fun t V => G V (t, x)) ?_ ?_ n).const_smul _
    · have t : Tendsto (fun t => v (t, x)) (𝓝 0) (𝓝 (0, x.1, x.2, 0)) := by
        rw [← zero]
        exact (cv.continuous.tendsto _).comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
      filter_upwards [t.eventually (BModel.corner_nhds h.pos (bDom_far h.pos.le hx) (by simp))]
        with t ht
      have hp : 0 ≤ x.1 := hx.1
      have hm := ht (show 0 ≤ x.1^3*t^4 by positivity) hp
      simpa [G, sub_eq_add_neg] using h.affine _ hm (4*L) 0 (-1) 1
    · intro V
      exact (sm _ hx V).comp (f := fun t => (t, x)) 0 (contDiffAt_id.prodMk contDiffAt_const)
  · intro p z hx hp
    rw [kap_far hp, inv_div, div_eq_inv_mul, mul_pow, mul_smul,
      h.inside_eq hx hp, ← coeffD_scale]
    have e (t : ℝ) : (p*t)^4/p = p^3*t^4 := (div_eq_iff hp.ne').mpr (by ring)
    simp only [G, v, e]

end BShape

/-! ## Rapid decay and differentiation -/

theorem FlatAlong.pow_smul {f : ℝ → E} (h : Flat f) (n : ℕ) :
    Flat (fun b => b^n • f b) := by
  rw [flat_iff_weak]
  exact fun m => ((Weak.mon n).smul (h.weak m)).mono (Nat.le_add_left ..)

omit [NormedSpace ℝ E] in
theorem FarFlat.scale {f : V 4 → E} {z : V 4} (h : FarFlat f z) {s : ℝ} (hs : 0 < s) :
    FarFlat f (sh s z) := by
  unfold FarFlat at *
  simpa only [sh_sh, mul_inv_rev, inv_inv] using h.right_scale (inv_pos.mpr hs)

protected theorem Far.pd {β : Budget} {f : Hy (V 4 → E)}
    (hf : Far β d f) (i : Fin 4) : Far β d (pd i f) := by
  cases i using Fin.cases with
  | zero => exact hf.pd_time
  | succ i =>
    exact (Far.inv_radius.smul (hf.pd_space i)).congr
      (.of_forall (by intro j y _; rw [inv_smul_smul₀ (kap_one_pos y).ne']))

namespace FarShape

variable {f : V 4 → E} {z : V 4}

protected theorem pd (hf : FarShape d f) (i : Fin 4) : FarShape d (pd i f) :=
  fun _ hd => (hf _ hd).pd i

theorem smooth (hf : FarShape d f) (hz : slab d z) : ContDiffAt ℝ ∞ f z := by
  obtain ⟨d', hz', hd⟩ := exists_between hz
  exact ev_const.mp (hf _ hd).smooth z hz'

theorem family (hf : FarShape d f) (hz : slab d z) (ha : ann 0 z) :
    ∃ g, LogFamily (fun b y => f (sh (b^4)⁻¹ y)) g z := by
  obtain ⟨d', hz', hd⟩ := exists_between hz
  obtain ⟨k, g, hg⟩ := hf.model hd
  refine ⟨fun b L y => g ((b^4, y), 4*L), k, ?_⟩
  have t : Tendsto (fun x : ℝ × V 4 => (x.1^4, x.2)) (𝓝 (0, z)) (𝓝 (0, z)) := by
    have c : Continuous (fun x : ℝ × V 4 => (x.1^4, x.2)) :=
      (continuous_fst.pow _).prodMk continuous_snd
    simpa using c.tendsto (0, z)
  have mem : (0, z) ∈ farDom d' := ⟨le_rfl, ha, hz'⟩
  filter_upwards [t.eventually (farDom_near mem)] with ⟨b, y⟩ hh
  have hm := hh (show 0 ≤ b^4 by positivity)
  refine ⟨fun hb => ?_, ?_, fun L => ?_⟩
  · rw [hg.rep _ _ hm (pow_four_pos hb), Real.log_pow, Nat.cast_ofNat]
  · have p : P1 1 (fun L : ℝ => 4*L) := P1.id.const_smul _
    simpa using (hg.poly _ hm).comp p
  · exact (hg.smooth _ hm (4*L)).comp (b, y)
      (((contDiffAt_fst.pow _).prodMk contDiffAt_snd).prodMk contDiffAt_const)

private theorem pd_flat_ann (hf : FarShape d f) (hz : slab d z) (ha : ann 0 z)
    (hw : ∀ᶠ y in 𝓝 z, FarFlat f y) (i : Fin 4) : FarFlat (pd i f) z := by
  obtain ⟨g, hg⟩ := hf.family hz ha
  have h : Flat (fun b => pd i (fun y => f (sh (b^4)⁻¹ y)) z) :=
    hg.pds_flat [i] (hw.mono fun _ hy => FlatAlong.right_iff_fourth.mp hy)
  have D (b : ℝ) : DifferentiableAt ℝ f (sh (b^4)⁻¹ z) :=
    (hf.smooth (slab_sh.mpr hz)).differentiableAt (by simp)
  rw [FarFlat, FlatAlong.right_iff_fourth]
  cases i using Fin.cases with
  | zero => exact h.congr (.of_forall fun b => pd_time_comp_sh (D b))
  | succ i =>
    refine (h.pow_smul 4).congr ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [pd_space_comp_sh (D b), smul_inv_smul₀ (pow_four_pos hb).ne']

theorem pd_flat (hf : FarShape d f) (hz : slab d z) (hr : 0 < rz z)
    (hw : ∀ᶠ y in 𝓝 z, FarFlat f y) (i : Fin 4) : FarFlat (pd i f) z := by
  let s := rz z
  have hs : 0 < s := hr
  let w := sh s⁻¹ z
  have ha : ann 0 w := by
    unfold w s
    rw [ann_zero_iff, rz_sh (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
    norm_num
  have e : sh s w = z := sh_sh_inv hs.ne' z
  have t : Tendsto (sh s) (𝓝 w) (𝓝 z) := e ▸ (shCLM s).continuous.tendsto w
  have h : ∀ᶠ y in 𝓝 w, FarFlat f y := by
    filter_upwards [t.eventually hw] with y hy
    simpa only [sh_inv_sh hs.ne'] using hy.scale (inv_pos.mpr hs)
  exact e ▸ (hf.pd_flat_ann (slab_sh.mpr hz) ha h i).scale hs

protected theorem pds (hf : FarShape d f) (l : List (Fin 4)) : FarShape d (pds l f) := by
  induction l with
  | nil => exact hf
  | cons i _ ih => exact ih.pd i

theorem pds_flat (hf : FarShape d f) (hz : slab d z) (hr : 0 < rz z)
    (hw : ∀ᶠ y in 𝓝 z, FarFlat f y) (l : List (Fin 4)) : FarFlat (pds l f) z := by
  induction l generalizing z with
  | nil => exact hw.self_of_nhds
  | cons i l ih =>
    refine (hf.pds l).pd_flat hz hr ?_ i
    filter_upwards [hz.eventually, continuous_rz.continuousAt.eventually (lt_mem_nhds hr),
      hw.eventually_nhds] with y hy hy' hy'' using ih hy hy' hy''

end FarShape

end

/-!
# Division on the resolved space

Vanishing traces let us improve the order:
* a far profile tending to zero radially gains an inverse radial factor;
* a profile with both leading traces zero can be divided by `b`, still in `B`.

For the latter we obtain more precise single-face splitting statements with only
one trace assumed zero.
-/

open Filter Set Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {β : Budget}

/-! ## Divided differences of log charts -/

namespace LogChart

variable {X L : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
variable [FiniteDimensional ℝ X] [CompleteSpace E]
variable {s : Hy (Set X)} {g : Hy (X × L → E)}

private theorem ddLocal (hg : LogChart β s g) (p : X → ℝ) (r : X → X) (e : X)
    (hr : ContDiff ℝ ∞ r) (eqn : ∀ x, x - r x = p x • e)
    {C : ℝ} (hb : Ev (∀ x ∈ s, ‖x‖ ≤ C)) (P : X → Prop)
    (hc : Ev (∀ x ∈ s, P x →
      (∀ t ∈ Icc (0:ℝ) 1, r x + (t * p x) • e ∈ s) ∧
      (p x = 0 → ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • e ∈ s))) :
    ∃ q : Hy (X × L → E), LogChart β {x | x ∈ s ∧ P x} q ∧
      Ev (∀ x ∈ s, P x → ∀ u, g (x, u) = g (r x, u) + p x • q (x, u)) := by
  have hs : Ev (∀ x ∈ s, P x → ∀ u : L, ∀ z ∈ segment ℝ (x, u) (r x, u),
      z.1 ∈ s ∧ z.2 = u) := by
    filter_upwards [hc] with i hi x hx hp u
    rw [segment_symm, segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, eqn, smul_smul, sub_self, smul_zero, add_zero, and_true]
      using (hi x hx hp).1 t ht
  let q : Hy (X × L → E) := fun z => chord g (z, (r z.1, z.2)) (e, 0)
  have he : Ev (∀ x ∈ s, P x → ∀ u, g (x, u) = g (r x, u) + p x • q (x, u)) := by
    filter_upwards [hs, hg.smooth] with i hi hd x hx hp u
    have hm z hz := hd _ (hi x hx hp u z hz).1 z.2
    change g (x, u) = _ + p x • chord g _ (e, 0)
    have ee : (x, u)-(r x, u) = p x • (e, (0:L)) := Prod.ext (eqn x) (by simp)
    rw [← map_smul, ← ee, chord_apply_sub (fun z hz => (hm z hz).of_le (by simp)), add_sub_cancel]
  obtain ⟨d, hd⟩ := hg.lines
  refine ⟨q, ⟨⟨d, ?_⟩, ?_⟩, he⟩
  · filter_upwards [he, hc, hd, hg.smooth] with i hi hc hd hs x hx u v
    by_cases hp : p x = 0
    · have er : r x = x := (sub_eq_zero.mp (by rw [eqn, hp, zero_smul])).symm
      refine (p1_direction hd hx.1 (fun w => (hs x hx.1 w).differentiableAt (by simp))
        (e, 0) ((hc x hx.1 hx.2).2 hp) u v).congr (fun t => ?_)
      unfold q
      rw [er, chord_diag]
    · have hm : r x ∈ s := by simpa using (hc x hx.1 hx.2).1 0 ⟨le_rfl, zero_le_one⟩
      refine (((hd x hx.1 u v).sub (hd _ hm u v)).const_smul (p x)⁻¹).congr (fun t => ?_)
      rw [hi x hx.1 hx.2, add_sub_cancel_left, inv_smul_smul₀ hp]
  · intro γ he x hx u hu
    have xb : Ev (‖x‖ ≤ C) := by
      filter_upwards [hb, hx] with i hi h using hi _ h.1
    have tr : TameAt γ r x :=
      .of_compact (isCompact_closedBall 0 C) (fun _ _ => hr.contDiffAt)
        (xb.mono fun h => by simpa [Metric.mem_closedBall] using h)
    have ip : TameAt γ (fun y => y) (x, u) := .id_prod (by ugrow [xb]) hu
    have tc : TameAt γ (chord g) ((x, u), (r x, u)) := by
      constructor
      · apply AllJetAt.chord
        intro z hz
        have hm : Ev (z.1 ∈ s ∧ z.2 = u) := by
          filter_upwards [hz, hs, hx] with i hz hi hx using hi _ hx.1 hx.2 _ _ hz
        have hzu : Ev (‖z.2‖ = ‖u‖) := hm.mono fun h => congrArg norm h.2
        exact (hg.tame γ he z.1 (hm.mono fun h => h.1) z.2 (by ugrow [hzu, hu])).jet
      · intro _
        filter_upwards [hs, hx, hg.smooth] with i hi hx h
        refine contDiffAt_chord (fun z hz => ?_) (by simp)
        simpa using h _ (hi _ hx.1 hx.2 _ _ hz).1 z.2
    exact (((ip.prodMk (tr.pre_fst.prodMk ip.snd)).comp_left tc).clm_apply1 (.const1 _))

theorem divided (hg : LogChart β s g) (p : X → ℝ) (r : X → X) (e : X)
    (hr : ContDiff ℝ ∞ r) (eqn : ∀ x, x - r x = p x • e)
    {C : ℝ} (hb : Ev (∀ x ∈ s, ‖x‖ ≤ C))
    (hc : Ev (∀ x ∈ s,
      (∀ t ∈ Icc (0:ℝ) 1, r x + (t * p x) • e ∈ s) ∧
      (p x = 0 → ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • e ∈ s))) :
    ∃ q : Hy (X × L → E), LogChart β s q ∧
      Ev (∀ x ∈ s, ∀ u, g (x, u) = g (r x, u) + p x • q (x, u)) := by
  obtain ⟨q, hq, h⟩ := hg.ddLocal p r e hr eqn hb (fun _ => True)
    (hc.mono fun hc x hx _ => hc x hx)
  exact ⟨q, hq.mono (.of_forall (fun hx => ⟨hx, trivial⟩)),
    h.mono fun h x hx => h x hx trivial⟩

/-- Divisibility when a restriction vanishes. Only require the segment hypothesis
for small values of the scale; patch with ordinary exact division farther out. -/
theorem divide (hg : LogChart β s g) (p : X → ℝ) (r : X → X) (e : X)
    (hr : ContDiff ℝ ∞ r) (eqn : ∀ x, x - r x = p x • e)
    {C : ℝ} (hb : Ev (∀ x ∈ s, ‖x‖ ≤ C)) (hp : ContDiff ℝ ∞ p)
    (hc : Ev (∀ x ∈ s, p x ≤ 1/2 →
      (∀ t ∈ Icc (0:ℝ) 1, r x + (t * p x) • e ∈ s) ∧
      (p x = 0 → ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • e ∈ s))) :
    ∃ q : Hy (X × L → E), LogChart β s q ∧
      Ev (∀ x ∈ s, ∀ u, (p x ≤ 1/2 → g (r x, u) = 0) → g (x, u) = p x • q (x, u)) := by
  obtain ⟨q, hq, h⟩ := hg.ddLocal p r e hr eqn hb _ hc
  let c : ContDiffBump (0:ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  have off t (ht : 1/2 < t) : c t = 0 :=
    c.zero_of_le_dist (calc
      c.rOut ≤ 1/2 := by change (1:ℝ)/4 ≤ _; norm_num
      _ ≤ t := ht.le
      _ ≤ dist t 0 := by simpa using le_abs_self t)
  let cut t := (1 - c t)/t
  have cc : ContDiff ℝ ∞ cut := by
    refine contDiff_iff_contDiffAt.mpr fun t => ?_
    by_cases ht : t = 0
    · subst t
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [c.eventuallyEq_one] with t ht
      simp [cut, ht]
    · exact (contDiffAt_const.sub c.contDiff.contDiffAt).div contDiffAt_id ht
  have ch (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
      LogChart β s (fun z : X × L => f (p z.1)) := by
    apply of_base (f := f ∘ p)
    intro x hx
    refine .of_compact (isCompact_closedBall 0 C) (fun _ _ => (hf.comp hp).contDiffAt) ?_
    filter_upwards [hb, hx] with i hi hx
    simpa [Metric.mem_closedBall] using hi _ hx
  have a : LogChart β s (fun z => c (p z.1) • q z) := by
    refine (((ch c c.contDiff).mono ?_).smul hq).extend (.of_forall ?_)
    · exact .of_forall (by intro i x h; exact h.1)
    · intro i x hx hn u
      have ht : 1/2 < p x := lt_of_not_ge (fun h => hn ⟨hx, h⟩)
      have t : Tendsto (fun z : X × L => p z.1) (𝓝 (x, u)) (𝓝 (p x)) :=
        (hp.continuous.comp continuous_fst).tendsto _
      filter_upwards [t.eventually (lt_mem_nhds ht)] with z hz
      rw [off _ hz, zero_smul]
  refine ⟨_, a.add ((ch cut cc).smul hg), ?_⟩
  have eqc t : t * cut t = 1 - c t := by
    by_cases ht : t = 0
    · simp [ht, c.eventuallyEq_one.eq_of_nhds]
    · exact mul_div_cancel₀ _ ht
  filter_upwards [h] with i hi x hx u hu
  have e : c (p x) • (p x • q (x, u)) = c (p x) • g (x, u) := by
    rcases le_or_gt (p x) (1/2) with he | he
    · rw [hi x hx he, hu he, zero_add]
    · simp [off _ he]
  rw [smul_add, smul_comm, e, ← mul_smul _ (cut _), eqc, ← add_smul, add_sub_cancel,
    one_smul]

end LogChart

variable [CompleteSpace E] {d : ℝ}

/-! ## One-face gain -/

omit [CompleteSpace E] in
theorem FarModel.limit {k : ℕ} {f : V 4 → E} {g : (ℝ × V 4) × ℝ → E} {z : V 4}
    (h : FarModel k d f g) (hz : (0, z) ∈ farDom d) (v : E) :
    Tendsto (fun p => f (sh p⁻¹ z)) (𝓝[>] 0) (𝓝 v) ↔ ∀ L, g ((0, z), L) = v := by
  have m := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (farDom_near hz)
  refine right_limit (k := k) (g := fun p L => g ((p, z), L)) ?_ ?_ ?_
  · filter_upwards [m.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with p hm hp using h.rep _ _ (hm (le_of_lt hp)) hp
  · exact m.mono fun _ hm hp => h.poly _ (hm hp)
  · exact fun L => (h.smooth _ hz L).comp (f := fun p => ((p, z), L)) 0
      ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)

/-- Radial decay on the far face. -/
def Fades (d : ℝ) (f : V 4 → E) : Prop :=
  ∀ z, slab d z → ann 0 z → Tendsto (fun p => f (sh p⁻¹ z)) (𝓝[>] 0) (𝓝 0)

theorem Far.gain {f : Hy (V 4 → E)} (hf : Far β d f) (hz : Ev (Fades d f)) :
    Far β d (fun z => kap 1 z • f z) := by
  obtain ⟨g, hg, he⟩ := hf
  obtain ⟨k, hk⟩ := hg.poly
  obtain ⟨q, hq, hr⟩ := hg.divide Prod.fst (fun x => (0, x.2)) (1, 0)
    (by fun_prop) (by rintro ⟨p, z⟩; simp)
    (.of_forall (by intro i x; exact farDom_norm)) (by fun_prop)
    (.of_forall (by
      intro i
      rintro ⟨p, z⟩ hx hp
      constructor
      · intro t ht
        simpa using farDom_mono_p hx hp (mul_nonneg ht.1 hx.1)
          (mul_le_of_le_one_left hx.1 ht.2)
      · rintro (he : p = 0)
        subst p
        have m := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (farDom_near hx)
        filter_upwards [m.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h ht
        simpa using h (le_of_lt ht)))
  apply Far.of_canon hq
  filter_upwards [hr, hz, hk, hg.smooth, he] with i hr hz hk sm he z h
  have m : FarModel k d f g := ⟨sm, hk, he⟩
  have hp := inv_pos.mpr (kap_one_pos z)
  have hx := farDom_canon h
  have e := he _ _ hx hp
  rw [sh_inv_sh hp.ne'] at e
  rw [e, hr _ hx _ (fun hl => ?_), smul_inv_smul₀ (kap_one_pos z).ne']
  have h0 := farDom_mono_p hx hl le_rfl hp.le
  exact (m.limit h0 _).mp (hz _ h0.2.2 h0.2.1) _

theorem FarShape.gain {f : V 4 → E} (hf : FarShape d f) (hz : Fades d f) :
    FarShape d (fun z => kap 1 z • f z) :=
  fun _ hd => (hf _ hd).gain (.of_forall (by intro i z h; exact hz z (h.mono hd.le)))

/-! ## Splitting -/

section

variable {a : Hy ℝ} {g : Hy (BCoord × ℝ × ℝ → E)}

theorem LogChart.div_b (h : LogChart β (bDom a d) g) (ha : Ev (0 < a)) :
    ∃ q : Hy (BCoord × ℝ × ℝ → E), LogChart β (bDom a d) q ∧
      Ev (∀ s p z b, (s, p, z, b) ∈ bDom a d → ∀ u,
        g ((s, p, z, b), u) = g ((s, p, z, 0), u) + b • q ((s, p, z, b), u)) := by
  obtain ⟨q, hq, eq⟩ := h.divided (fun x => x.2.2.2)
    (fun x => (x.1, x.2.1, x.2.2.1, 0)) (0, 0, 0, 1)
    (by fun_prop) (by rintro ⟨s, p, z, b⟩; simp)
    (.of_forall (by intro i x; exact bDom_norm))
    (by
      filter_upwards [ha] with i hi
      rintro ⟨s, p, z, b⟩ hx
      constructor
      · intro t ht
        have e : |t*b| ≤ |b| := by
          rw [abs_mul, abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (abs_nonneg _) ht.2
        simpa using bDom_mono_b hx e
      · rintro (he : b = 0)
        subst b
        filter_upwards [BModel.eventually_b hi hx |>.filter_mono nhdsWithin_le_nhds]
          with t ht
        simpa using ht)
  exact ⟨q, hq, eq.mono fun he _ _ _ _ => he _⟩

omit [CompleteSpace E] in
lemma LogChart.delete_b (h : LogChart β (bDom a d) g) :
    LogChart β (bDom a d)
      (fun y => g ((y.1.1, y.1.2.1, y.1.2.2.1, 0), y.2)) := by
  refine h.pull_base (fun x : BCoord => (x.1, x.2.1, x.2.2.1, 0)) (.of_forall ?_) ?_
  · intro i
    rintro ⟨s, p, z, b⟩ hx
    exact bDom_mono_b hx (by simp)
  · intro x hx
    have hx' : TameAt β (fun y => y) x := .id (b_bound hx)
    exact hx'.fst.prodMk (hx'.snd.fst.prodMk (hx'.snd.snd.fst.prodMk (.const1 _)))

theorem LogChart.div_p (h : LogChart β (bDom a d) g) :
    ∃ q : Hy (BCoord × ℝ × ℝ → E), LogChart β (bDom a d) q ∧
      Ev (∀ s p z b, (s, p, z, b) ∈ bDom a d → ∀ u,
        (p ≤ 1/2 → g ((s, 0, z, 0), u) = 0) →
          g ((s, p, z, 0), u) = p • q ((s, p, z, b), u)) := by
  obtain ⟨q, hq, eq⟩ := h.delete_b.divide (fun x => x.2.1)
    (fun x => (x.1, 0, x.2.2)) (0, 1, 0, 0)
    (by fun_prop) (by rintro ⟨s, p, z, b⟩; simp; rfl)
    (.of_forall (by intro i x; exact bDom_norm)) (by fun_prop)
    (.of_forall (by
      intro i
      rintro ⟨s, p, z, b⟩ hx hp
      constructor
      · intro t ht
        have ha : 0 ≤ p := hx.2.1
        simpa using bDom_mono_p hx hp (mul_nonneg ht.1 ha)
          (mul_le_of_le_one_left ha ht.2)
      · rintro (he : p = 0)
        subst p
        have t : Tendsto (fun t => (s, t, z, b)) (𝓝[>] (0:ℝ)) (𝓝 (s, 0, z, b)) :=
          ((show Continuous (fun t : ℝ => (s, t, z, b)) by fun_prop).tendsto 0).mono_left
            nhdsWithin_le_nhds
        filter_upwards [t.eventually (bDom_near hx (by simp)), self_mem_nhdsWithin]
          with t hm ht
        simpa using hm hx.1 (le_of_lt ht) hx.2.2.2.2.2))
  exact ⟨q, hq, eq.mono fun he _ _ _ _ => he _⟩

theorem LogChart.div_s (h : LogChart β (bDom a d) g) :
    ∃ q : Hy (BCoord × ℝ × ℝ → E), LogChart β (bDom a d) q ∧
      Ev (∀ s p z b, (s, p, z, b) ∈ bDom a d → ∀ u,
        (s ≤ 1/2 → g ((0, p, z, 0), u) = 0) →
          g ((s, p, z, 0), u) = s • q ((s, p, z, b), u)) := by
  obtain ⟨q, hq, eq⟩ := h.delete_b.divide (fun x => x.1)
    (fun x => (0, x.2.1, x.2.2)) (1, 0, 0, 0)
    (by fun_prop) (by rintro ⟨s, p, z, b⟩; simp; rfl)
    (.of_forall (by intro i x; exact bDom_norm)) (by fun_prop)
    (.of_forall (by
      intro i
      rintro ⟨s, p, z, b⟩ hx hp
      constructor
      · intro t ht
        have ha : 0 ≤ s := hx.1
        simpa using bDom_mono_s hx (mul_nonneg ht.1 ha)
          (mul_le_of_le_one_left ha ht.2)
      · rintro (he : s = 0)
        subst s
        have t : Tendsto (fun t => (t, p, z, b)) (𝓝[>] (0:ℝ)) (𝓝 (0, p, z, b)) :=
          ((show Continuous (fun t : ℝ => (t, p, z, b)) by fun_prop).tendsto 0).mono_left
            nhdsWithin_le_nhds
        filter_upwards [t.eventually (bDom_near hx (by simp)), self_mem_nhdsWithin]
          with t hm ht
        simpa using hm (le_of_lt ht) hx.2.1 hx.2.2.2.2.2))
  exact ⟨q, hq, eq.mono fun he _ _ _ _ => he _⟩

end

def SplitEq (a d : ℝ) (f g : ℝ → V 4 → E) : Prop :=
  ∀ b, bOK a b → ∀ z, diamond d z → f b z = g b z

def OutWeak (d : ℝ) (n : ℕ) (f : ℝ → V 4 → E) : Prop :=
  ∀ z, punct d z → Weak n (fun b => f b z)

omit [CompleteSpace E] in
lemma BModel.outer_zero {a : ℝ} {k : ℕ} {f : ℝ → V 4 → E} {g : BCoord × ℝ × ℝ → E}
    (h : BModel k a d f g) (hw : OutWeak d 1 f)
    {s p b : ℝ} {z : V 4} (hm : (s, p, z, b) ∈ bDom a d)
    (hc : 0 < s) (hp : p ≤ 1/2) :
    g ((s, 0, z, 0), Real.log s, Real.log p) = 0 := by
  have hx := axis_of_bDom hm hp
  have hz := hw _ (punct_of_axis hx hc)
  have hh := (h.outer_family hx hc).jet.leading.eq_zero_iff.mpr hz
  let L := (Real.log s + Real.log p)/4
  have hL : 4*L - Real.log s = Real.log p := by unfold L; ring
  simpa [hL] using congrFun hh L

def InWeak (d : ℝ) (n : ℕ) (f : ℝ → V 4 → E) : Prop :=
  ∀ z, slab d z → Weak n (fun b => f b (sh (b^4) z))

omit [CompleteSpace E] in
lemma BModel.inner_zero {a : ℝ} {k : ℕ} {f : ℝ → V 4 → E} {g : BCoord × ℝ × ℝ → E}
    (h : BModel k a d f g) (hw : InWeak d 1 f)
    {s p b : ℝ} {z : V 4} (hm : (s, p, z, b) ∈ bDom a d)
    (hc : 0 < p) (_hp : s ≤ 1/2) :
    g ((0, p, z, 0), Real.log s, Real.log p) = 0 := by
  have hx := far_of_bDom hm
  have hz := hw (sh p⁻¹ z) (slab_sh.mpr hx.2.2)
  have hh := (h.inner_family hx hc).jet.leading.eq_zero_iff.mpr hz
  let L := (Real.log s + Real.log p)/4
  have hL : 4*L - Real.log p = Real.log s := by unfold L; ring
  simpa [hL] using congrFun hh L

section
variable {a : Hy ℝ} {f : Hy (ℝ → V 4 → E)}

theorem B.outer_split (hf : B β a d f) (ha : Ev (0 < a))
    (hw : Ev (OutWeak d 1 f)) :
    ∃ u v : Hy (ℝ → V 4 → E), B β a d u ∧ B β a d v ∧
      Ev (SplitEq a d f (fun b z => b • u b z + frac b z • v b z)) := by
  obtain ⟨g, hg, he⟩ := hf
  obtain ⟨_, hk⟩ := ev_model hg he ha
  obtain ⟨u, hu, eu⟩ := hg.div_b ha
  obtain ⟨v, hv, ev⟩ := hg.div_p
  refine ⟨_, _, hu.eval, hv.eval, ?_⟩
  filter_upwards [hk, eu, ev, hw] with i hk eu ev hw b hb z hz
  have hm := bDom_canon hb hz
  rw [hk.rep.canon hb hz]
  unfold bEval
  rw [eu _ _ _ _ hm, ev _ _ _ _ hm _ (hk.outer_zero hw hm (rho_pos hb.1 z)),
    add_comm]

theorem B.inner_split (hf : B β a d f) (ha : Ev (0 < a))
    (hw : Ev (InWeak d 1 f)) :
    ∃ u v : Hy (ℝ → V 4 → E), B β a d u ∧ B β a d v ∧
      Ev (SplitEq a d f (fun b z => b • u b z + rho b z • v b z)) := by
  obtain ⟨g, hg, he⟩ := hf
  obtain ⟨_, hk⟩ := ev_model hg he ha
  obtain ⟨u, hu, eu⟩ := hg.div_b ha
  obtain ⟨v, hv, ev⟩ := hg.div_s
  refine ⟨_, _, hu.eval, hv.eval, ?_⟩
  filter_upwards [hk, eu, ev, hw] with i hk eu ev hw b hb z hz
  have hm := bDom_canon hb hz
  rw [hk.rep.canon hb hz]
  unfold bEval
  rw [eu _ _ _ _ hm, ev _ _ _ _ hm _ (hk.inner_zero hw hm (frac_pos hb.1 z)),
    add_comm]

end

section
omit [CompleteSpace E]

lemma weak_frac {z : V 4} (hz : 0 < rz z) : Weak 4 (fun b => frac b z) := by
  have h : Tendsto (fun b => rho b z) (𝓝[≠] (0:ℝ)) (𝓝 (rz z)) := by
    rw [← rho_zero]
    exact ((continuous_rho.tendsto _).comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)).mono_left nhdsWithin_le_nhds
  simp only [frac, div_eq_mul_inv]
  exact (Weak.mon 4).mul (.of_tendsto (h.inv₀ hz.ne'))

lemma weak_rho (z : V 4) : Weak 4 (fun b => rho b (sh (b^4) z)) := by
  simp only [rho_inner]
  exact (Weak.mon 4).mul (.const _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma SplitEq.outer {a : ℝ} {f g : ℝ → V 4 → E} (h : SplitEq a d f g)
    (ha : 0 < a) {z : V 4} (hz : punct d z) :
    (fun b => f b z) =ᶠ[𝓝[≠] 0] (fun b => g b z) := by
  filter_upwards [eventually_bOK ha]
    with b hb using h b hb _ hz.1

lemma SplitEq.inner {a : ℝ} {f g : ℝ → V 4 → E} (h : SplitEq a d f g)
    (ha : 0 < a) {z : V 4} (hz : slab d z) :
    (fun b => f b (sh (b^4) z)) =ᶠ[𝓝[≠] 0] (fun b => g b (sh (b^4) z)) := by
  filter_upwards [eventually_bOK ha, hz.eventually_inner.filter_mono nhdsWithin_le_nhds]
    with b hb hz using h b hb _ hz

end

namespace B

variable {a : Hy ℝ} {f : Hy (ℝ → V 4 → E)}

/-- The single-face splitting through the first four orders. -/
theorem lowSplit {n : ℕ} (hf : B β a d f) (ha : Ev (0 < a)) (hn : n ≤ 4)
    (hw : Ev (OutWeak d n f)) :
    ∃ u v : Hy (ℝ → V 4 → E), B β a d u ∧ B β a d v ∧
      Ev (SplitEq a d f (fun b z => b^n • u b z + frac b z • v b z)) := by
  induction n generalizing f with
  | zero =>
    exact ⟨_, _, hf, .zero, .of_forall (by intro i b hb z hz; simp)⟩
  | succ n ih =>
    obtain ⟨u, v, hu, hv, e⟩ := hf.outer_split ha
      (hw.mono fun h z hz => (h z hz).mono (Nat.succ_pos n))
    have wu : Ev (OutWeak d n u) := by
      filter_upwards [hv.shape ha, ha, hw, e] with i hv ha hw e z hz
      refine Weak.cancel (m := 1) ?_
      have wv := (weak_frac hz.2).smul (hv.outside_trace_zero hz).weak
      have wf := (hw z hz).congr (e.outer ha hz)
      simpa [Nat.add_comm 1 n] using wf.sub (wv.mono hn)
    obtain ⟨u', v', hu', hv', e'⟩ := ih hu (by omega) wu
    refine ⟨_, _, hu', (parameter.smul hv').add hv, ?_⟩
    filter_upwards [e, e'] with i e e' b hb z hz
    simp only [SplitEq] at e e'
    beta_reduce
    rw [e b hb z hz, e' b hb z hz, smul_add, smul_add, smul_smul, pow_succ', add_assoc,
      smul_comm b]

/-- When the outer leading coefficient vanishes, the inner leading coefficient gains
one order in the radial variable. -/
theorem inside_gain (hf : B β a d f) (ha : Ev (0 < a)) (hw : Ev (OutWeak d 1 f))
    {L : Hy ℝ} (hL : L ≲[β] 1) :
    Far β d (fun z => kap 1 z • inside 0 f L z) := by
  apply (hf.inside_far ha hL).gain
  filter_upwards [hf.shape ha, hw] with i hf hw z hz hn
  rw [← hf.corner hz hn (by decide)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hz.eventually_diamond.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hd hs
  have h := punct_of_axis ⟨le_of_lt hs, hn, hd⟩ hs
  exact (congrFun ((hf.outside_trace_zero h).eq_zero_iff.mpr (hw _ h)) L).symm

/-! ## Joint division -/

theorem divide (hf : B β a d f) (ha : Ev (0 < a))
    (ho : Ev (OutWeak d 1 f)) (hi : Ev (InWeak d 1 f)) :
    B β a d (fun b z => b⁻¹ • f b z) := by
  obtain ⟨u, v, hu, hv, e⟩ := hf.outer_split ha ho
  -- v must vanish at the inner face, since b vanishes there and frac doesn't
  have w : Ev (InWeak d 1 v) := by
    filter_upwards [hu.shape ha, hi, e, ha] with i hu hi e ha z hz
    have wf := (hi z hz).congr (e.inner ha hz)
    have wu := Weak.id.smul (hu.inside_trace_zero hz).weak
    refine ((wf.sub wu).const_smul (kap 1 z)).congr ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [add_sub_cancel_left, frac_inner hb, smul_inv_smul₀ (kap_one_pos z).ne']
  obtain ⟨j, k, hj, hk, e'⟩ := hv.inner_split ha w
  -- f = b • u + frac • b • j + b^4 • k
  refine ((hu.add (fraction.smul hj)).add ((parameter.pow 3).smul hk)).congr ?_
  filter_upwards [e, e'] with i e e' b hb z hz
  simp only [SplitEq] at e e'
  rw [← smul_right_inj hb.1, smul_inv_smul₀ hb.1, e b hb z hz, e' b hb z hz]
  rw [smul_add, smul_add, smul_comm b (frac b z), smul_smul b, add_assoc, smul_add,
    smul_smul (frac b z) (rho b z), mul_comm (frac b z), rho_mul_frac hb.1, ← pow_succ']

theorem divide_pow {n : ℕ} (hf : B β a d f) (ha : Ev (0 < a))
    (ho : Ev (OutWeak d n f)) (hi : Ev (InWeak d n f)) :
    B β a d (fun b z => (b^n)⁻¹ • f b z) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    have h := ih
      (ho.mono fun ho z hz => (ho z hz).mono (Nat.le_succ n))
      (hi.mono fun hi z hz => (hi z hz).mono (Nat.le_succ n))
    have hh := h.divide ha
      (ho.mono fun ho z hz => weak_div_pow (ho z hz))
      (hi.mono fun hi z hz => weak_div_pow (hi z hz))
    simpa only [smul_smul, pow_succ, mul_inv_rev] using hh

end B

omit [CompleteSpace E] in
lemma trace_of_div_pow {f c : ℝ → E} {n : ℕ}
    (h : Trace 0 (fun b => (b^n)⁻¹ • f b) c) : Trace n f c := by
  refine ⟨h.poly, ((Weak.mon n).smul h.err).congr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [smul_sub, smul_inv_smul₀ (pow_ne_zero _ (show b ≠ 0 from hb)), pow_zero, one_smul]

namespace B
variable {a : Hy ℝ} {f : Hy (ℝ → V 4 → E)}

theorem outside_order {n : ℕ} (hf : B β a d f) (ha : Ev (0 < a))
    (ho : Ev (OutWeak d n f)) (hi : Ev (InWeak d n f))
    {L : Hy ℝ} (hL : L ≲[β] 1) :
    Axis β d (outside n f L) := by
  have h := hf.divide_pow ha ho hi
  refine (h.outside_axis ha hL).congr ?_
  filter_upwards [hf.shape ha, h.shape ha, ho] with i h₁ h₂ hw z hz
  exact congrFun ((trace_of_div_pow (h₂.outside_trace_zero hz)).unique
    (h₁.outside_trace hz (hw z hz))) L

theorem inside_order {n : ℕ} (hf : B β a d f) (ha : Ev (0 < a))
    (ho : Ev (OutWeak d n f)) (hi : Ev (InWeak d n f))
    {L : Hy ℝ} (hL : L ≲[β] 1) :
    Far β d (inside n f L) := by
  have h := hf.divide_pow ha ho hi
  refine (h.inside_far ha hL).congr ?_
  filter_upwards [hf.shape ha, h.shape ha, hi] with i h₁ h₂ hw z hz
  exact congrFun ((trace_of_div_pow (h₂.inside_trace_zero hz)).unique
    (h₁.inside_trace hz (hw z hz))) L

theorem inside_gain_order {n : ℕ} (hf : B β a d f) (ha : Ev (0 < a))
    (ho : Ev (OutWeak d (n+1) f)) (hi : Ev (InWeak d n f))
    {L : Hy ℝ} (hL : L ≲[β] 1) :
    Far β d (fun z => kap 1 z • inside n f L z) := by
  have h := hf.divide_pow ha
    (ho.mono fun ho z hz => (ho z hz).mono (Nat.le_succ n)) hi
  refine (h.inside_gain ha (ho.mono fun ho z hz => weak_div_pow (ho z hz)) hL).congr ?_
  filter_upwards [hf.shape ha, h.shape ha, hi] with i h₁ h₂ hw z hz
  exact congrArg (kap 1 z • ·) (congrFun ((trace_of_div_pow (h₂.inside_trace_zero hz)).unique
    (h₁.inside_trace hz (hw z hz))) L)

end B

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar
