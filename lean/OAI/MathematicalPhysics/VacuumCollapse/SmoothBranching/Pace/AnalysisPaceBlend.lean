module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pace.AnalysisPace
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth gauges for diagonal height scales

For the null graph construction at Ai2.2, we need affine height gauges (center and width)
that are genuinely smooth and yet match prescribed second-order expansions in Cᵏ.
Moreover we need subexponential bounds for *higher* jets in the past, as used in the
smooth-source argument (cf. Aj2.2).

We first blend periodic smooth approximants across seams, keeping the higher derivatives
tame by diagonalization. Then we blend the heights of the (much slower) final diagonal
scale. By `Pace.tendsto_d_change`, those heights are effectively constant, to second
order, on each bounded time window. The results `Pace.center` and `Pace.scale`
package the required asymptotics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pace

set_option autoImplicit false
noncomputable section

open Extensions

open _root_.Filter Set Topology
open scoped ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {T : ℝ}

/-! ## Blending periodic panels by interpolation on the first half of each block -/

@[expose] public def weight (T : ℝ) (k : ℤ) (x : ℝ × X) : ℝ :=
  Real.smoothTransition (2 * (x.1 - k * T) / T)

public lemma weight_cd (T : ℝ) (k : ℤ) :
    ContDiff ℝ ∞ (weight (X := X) T k) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).div_const T)

@[expose] public def blend (T : ℝ) (f : ℕ × ℤ → ℝ × X → ℝ)
    (i : ℕ) (x : ℝ × X) : ℝ :=
  let k := cycle T x.1
  f (i, k) x + weight T k x * (f (i, k + 1) x - f (i, k) x)

section
omit [NormedAddCommGroup X] [NormedSpace ℝ X]

public lemma blend_pos {f : ℕ × ℤ → ℝ × X → ℝ}
    (hf : ∀ i x, 0 < f i x) (i : ℕ) (x : ℝ × X) :
    0 < blend T f i x :=
  (convex_Ioi (0 : ℝ)).add_smul_sub_mem (hf _ _) (hf _ _)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

public lemma blend_formula (hT : 0 < T)
    (f : ℕ × ℤ → ℝ × X → ℝ)
    (i : ℕ) (k : ℤ) (x : ℝ × X)
    (hx : x.1 ∈ Ioo (k * T - T / 2) (k * T + T)) :
    blend T f i x = f (i, k) x + weight T k x * (f (i, k + 1) x - f (i, k) x) := by
  simp only [blend]
  rcases le_or_gt (k * T) x.1 with ge | lt
  · rw [(cycle_eq_iff hT).mpr ⟨ge, hx.2⟩]
  · have hc : cycle T x.1 = k - 1 := by
      rw [cycle_eq_iff hT, Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_add_cancel]
      exact ⟨(sub_le_sub_left (half_le_self hT.le) _).trans hx.1.le, lt⟩
    have wz : weight T k x = 0 :=
      Real.smoothTransition.zero_of_nonpos <|
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.mpr lt.le)) hT.le
    have wo : weight T (k - 1) x = 1 := by
      apply Real.smoothTransition.one_of_one_le
      rw [one_le_div₀ hT, Int.cast_sub, Int.cast_one, sub_mul, one_mul]
      linarith only [hx.1]
    rw [hc, wo, wz, sub_add_cancel, zero_mul, add_zero, one_mul, add_sub_cancel]

end

omit [NormedSpace ℝ X] in
public lemma near_cycle (hT : 0 < T) (x : ℝ × X) :
    ∃ k : ℤ, ∀ᶠ y : ℝ × X in 𝓝 x, y.1 ∈ Ioo (k * T - T / 2) (k * T + T) :=
  ⟨_, continuousAt_fst.eventually (Ioo_mem_nhds
      ((sub_lt_self _ (half_pos hT)).trans_le (mem_cycle hT x.1).1) (mem_cycle hT x.1).2)⟩

variable {f : ℕ × ℤ → ℝ × X → ℝ}

public lemma blend_cd (hT : 0 < T) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (i : ℕ) :
    ContDiff ℝ ∞ (blend T f i) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨k, hk⟩ := near_cycle hT x
  refine ((hf (i, k)).add ((weight_cd T k).mul
    ((hf (i, k + 1)).sub (hf (i, k))))).contDiffAt.congr_of_eventuallyEq ?_
  exact hk.mono fun _ => blend_formula hT f i k _

@[expose] public def shiftPanel (T : ℝ) (g : ℕ → ℝ × X → ℝ) (i : ℕ × ℤ) (x : ℝ × X) : ℝ :=
  g i.1 (x + (i.2 * T, 0))

omit [NormedSpace ℝ X] in
public lemma shift_blend (hT : 0 < T)
    (hf : ∀ i, Function.Periodic (f i) (T, 0))
    (i : ℕ × ℤ) (k : ℤ) (x : ℝ × X)
    (hx : x.1 ∈ Ioo (k * T - T / 2) (k * T + T)) :
    shiftPanel T (blend T f) i x =
      f (offset k i) x + weight T k x *
        (f (offset (k + 1) i) x - f (offset k i) x) := by
  have e (j) : Function.Periodic (f j) (i.2 * T, 0) := by
    simpa using (hf j).zsmul i.2
  have w : weight T (i.2 + k) (x + (i.2 * T, 0)) = weight T k x := by
    rw [weight, weight, Prod.fst_add, Int.cast_add, add_mul, ← sub_sub, add_sub_cancel_right]
  rw [shiftPanel, blend_formula hT f i.1 (i.2 + k), w, e, e, add_assoc]
  · rfl
  · rw [Prod.fst_add, Int.cast_add, add_mul]
    change x.1 + i.2 * T ∈ _
    rw [add_comm x.1, add_sub_assoc, add_assoc]
    exact ⟨by gcongr; exact hx.1, by gcongr; exact hx.2⟩

-- To obtain convergence on all bounded windows, check it separately
-- for the panel at each fixed offset from the seam. Here we do this
-- for convergence with an affine rescaling that depends on the seam.

private lemma blend_tends {n : ℕ∞ω} (hn : n ≤ ∞) (hT : 0 < T)
    (hf : ∀ i, Function.Periodic (f i) (T, 0))
    {a b : ℕ × ℤ → ℝ} {g : ℝ × X → ℝ}
    (h : ∀ k, TendsCOn n deep
      (fun i x => a i * (f (offset k i) x - b i)) g univ) :
    TendsCOn n deep
      (fun i x => a i * (shiftPanel T (blend T f) i x - b i)) g univ := by
  intro x hx
  obtain ⟨k, hk⟩ := near_cycle hT x
  refine ((h k x hx).add ((((weight_cd T k).of_le hn).contDiffAt.tendsCAt).mul
    ((h (k + 1) x hx).sub (h k x hx)))).congr ?_ ?_
  · refine (tendsto_snd.eventually hk).mono fun z hz => ?_
    rw [shift_blend hT hf _ k _ hz]
    ring
  · simp

private lemma blend_tends_mul {n : ℕ∞ω} (hn : n ≤ ∞) (hT : 0 < T)
    (hf : ∀ i, Function.Periodic (f i) (T, 0))
    {a : ℕ × ℤ → ℝ} {G : ℝ × X → ℝ}
    (h : ∀ k, TendsCOn n deep
      (fun i x => a i * f (offset k i) x) G univ) :
    TendsCOn n deep
      (fun i x => a i * shiftPanel T (blend T f) i x) G univ := by
  simpa only [sub_zero] using
    blend_tends hn hT hf (a := a) (b := fun _ => 0) (g := G)
      (by simpa only [sub_zero] using h)

private lemma blend_tends_plain {n : ℕ∞ω} (hn : n ≤ ∞) (hT : 0 < T)
    (hf : ∀ i, Function.Periodic (f i) (T, 0))
    {G : ℝ × X → ℝ} (h : TendsCOn n deep f G univ) :
    TendsCOn n deep (shiftPanel T (blend T f)) G univ := by
  simpa only [one_mul] using
    blend_tends_mul hn hT hf (a := fun _ => 1) (G := G)
      (fun k => by simpa only [one_mul] using h.reindex (tendsto_offset k))

/-! ## Keeping the higher jets tame -/

private def baseline : Pace := ⟨id⟩

-- After scaling by the baseline height scale, the higher jets go to zero too.

private structure Tame (T : ℝ) (g : ℕ → ℝ × X → ℝ) : Prop where
  cd (i) : ContDiff ℝ ∞ (g i)
  scaled : TendsCOn ∞ deep
    (fun i x => baseline.d i • shiftPanel T g i x) (fun _ => 0) univ

variable {g h : ℕ → ℝ × X → ℝ}

private lemma Tame.slow (hg : Tame T g) (i : ℕ) (x : ℝ × X) :
    SlowCAt atBot (fun k : ℤ => -(k : ℝ)) (fun k => shiftPanel T g (i, k)) x := by
  have cd (k : ℤ) : ContDiff ℝ ∞ (shiftPanel T g (i, k)) :=
    (hg.cd i).comp (contDiff_id.add contDiff_const)
  refine ⟨Eventually.of_forall (fun z => (cd z.1).contDiffAt), fun j => ?_⟩
  have hj : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have jet := ((hg.scaled x trivial).reindex (tendsto_deeper_mk i)).tendsto_jet j hj
  refine (((baseline.slow_inv i).comp tendsto_fst).smul (.of_tendsto jet)).congr
    (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [iteratedFDeriv_const_smul_apply' ((cd z.1).contDiffAt.of_le hj),
    inv_smul_smul₀ (baseline.d_pos _).ne']

private lemma Tame.sub (hg : Tame T g) (hh : Tame T h) :
    Tame T (fun i x => g i x - h i x) where
  cd i := (hg.cd i).sub (hh.cd i)
  scaled x hx := by
    simpa only [shiftPanel, smul_sub, sub_zero] using
      (hg.scaled x hx).sub (hh.scaled x hx)

private lemma Tame.mul (hg : Tame T g)
    (hd : ∀ i, ContDiff ℝ ∞ (h i))
    (hh : TendsCOn ∞ deep (shiftPanel T h) (fun _ => 0) univ) :
    Tame T (fun i x => g i x * h i x) where
  cd i := (hg.cd i).mul (hd i)
  scaled x hx := by
    simpa only [shiftPanel, smul_eq_mul, mul_assoc, zero_mul] using
      (hg.scaled x hx).mul (hh x hx)

/-! ## Smooth approximation from periodic panels -/

-- If the panels are chosen from a sequence of smooth functions, advancing
-- slowly enough through the sequence keeps even high derivatives affordable.

private lemma choose_pace [FiniteDimensional ℝ X]
    (hd : ∀ m, ContDiff ℝ ∞ (g m)) :
    ∃ p : Pace, ∀ k, TendsCOn ∞ deep
      (fun i x => baseline.d i * g (p.N (depth (offset k i))) x) (fun _ => 0) univ := by
  refine Eventually.exists (f := sluggish) (eventually_countable_forall.mpr fun k => ?_)
  have H (m) : TendsCOn ∞ deep
      (fun i x => baseline.d (offset (-k) i) * g m x) (fun _ => 0) univ := by
    intro x _
    have hz := baseline.tendsto_d.comp (tendsto_offset (-k))
    simpa only [zero_mul, Function.comp_apply] using
      (tendsCAt_const hz).mul ((hd m).contDiffAt (x := x)).tendsCAt
  refine (diagonalC isOpen_univ H).mono fun p hp => ?_
  have e (i) : offset (-k) (offset k i) = i := by simp [offset]
  simpa only [e] using hp.reindex (tendsto_offset k)

variable {n : ℕ} {G : ℝ × X → ℝ}

section
variable [FiniteDimensional ℝ X]

private lemma approx_aux (hT : 0 < T)
    (hd : ∀ m, ContDiff ℝ ∞ (g m)) (hp : ∀ m, Function.Periodic (g m) (T, 0))
    (ht : TendsCOn n atTop g G univ) :
    ∃ h, Tame T h ∧ TendsCOn n deep (shiftPanel T h) G univ ∧
      ((∀ m x, 0 < g m x) → ∀ i x, 0 < h i x) := by
  obtain ⟨p, slow⟩ := choose_pace hd
  let f (i) := g (p.N (depth i))
  have per (i) : Function.Periodic (f i) (T, 0) := hp _
  refine ⟨blend T f, ⟨blend_cd hT (fun i => hd _), ?_⟩, ?_, ?_⟩
  · exact blend_tends_mul le_rfl hT per slow
  · exact blend_tends_plain (WithTop.coe_le_coe.mpr le_top) hT per
      (ht.reindex (p.tendsto_N.comp tendsto_depth))
  · exact fun pos => blend_pos (fun i => pos _)

private lemma approx (hT : 0 < T) (hG : ContDiff ℝ n G) (hGP : Function.Periodic G (T, 0)) :
    ∃ h, Tame T h ∧ TendsCOn n deep (shiftPanel T h) G univ := by
  obtain ⟨g, hd, ht, hp⟩ := PDE.smoothApprox (n := n) hG
  obtain ⟨h, hs, ht, _⟩ := approx_aux hT hd (fun i => hp i _ hGP) ht
  exact ⟨h, hs, ht⟩

private lemma approx_pos (hT : 0 < T) (hG : ContDiff ℝ n G)
    (hGP : Function.Periodic G (T, 0)) (hpos : ∀ x, 0 < G x) :
    ∃ h, Tame T h ∧ TendsCOn n deep (shiftPanel T h) G univ ∧ ∀ i x, 0 < h i x := by
  -- Use panels exp(mollified log G).
  obtain ⟨g, hd, ht, hp⟩ := PDE.smoothApprox (n := n) (hG.log (fun x => (hpos x).ne'))
  have hte : TendsCOn n atTop (fun m x => Real.exp (g m x)) G univ := by
    intro x hx
    refine ((ht x hx).post Real.contDiff_exp.contDiffAt).congr
      (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun y => ?_)
    exact Real.exp_log (hpos y)
  obtain ⟨h, hs, ht, pos⟩ := approx_aux hT (fun i => (hd i).exp)
    (fun i => (hp i _ (hGP.comp Real.log)).comp Real.exp) hte
  exact ⟨h, hs, ht, pos (fun _ _ => Real.exp_pos _)⟩

end

/-! ## Smooth interpolation of the height scale -/

section
variable (p : Pace)

private def ramp (T : ℝ) : ℕ → ℝ × X → ℝ :=
  blend T (fun i _ => p.d i)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private lemma ramp_pos (i : ℕ) (x : ℝ × X) : 0 < p.ramp T i x :=
  blend_pos (fun i _ => p.d_pos i) i x

private lemma ramp_cd (hT : 0 < T) (i : ℕ) :
    ContDiff ℝ ∞ (p.ramp (X := X) T i) :=
  blend_cd hT (fun _ => contDiff_const) i

private lemma ramp_tends (hT : 0 < T) :
    TendsCOn ∞ deep (shiftPanel T (p.ramp (X := X) T)) (fun _ => 0) univ :=
  blend_tends_plain le_rfl hT (fun _ _ => rfl) (fun _ _ => tendsCAt_const p.tendsto_d)

private lemma ramp_tends_scaled (hT : 0 < T) :
    TendsCOn ∞ deep
      (fun i x => (p.d i ^ 2)⁻¹ * (shiftPanel T (p.ramp (X := X) T) i x - p.d i))
      (fun _ => 0) univ :=
  blend_tends le_rfl hT (fun _ _ => rfl)
    (fun k _ _ => tendsCAt_const (p.tendsto_d_change k))

private lemma ramp_tends_ratio (hT : 0 < T) :
    TendsCOn ∞ deep
      (fun i x => (p.d i)⁻¹ * shiftPanel T (p.ramp (X := X) T) i x)
      (fun _ => 1) univ := by
  intro x hx
  refine (((tendsCAt_const p.tendsto_d).mul (p.ramp_tends_scaled hT x hx)).add
    (tendsCAt_fixed (c := 1))).congr (Eventually.of_forall fun z => ?_) ?_
  · have := p.d_pos z.1
    field_simp
    ring
  · simp

private lemma tame_mul_ramp (hT : 0 < T) (hg : Tame T g) :
    Tame T (fun i x => g i x * p.ramp T i x) :=
  hg.mul (p.ramp_cd hT) (p.ramp_tends hT)

end

/-! ## Final asymptotics -/

variable [FiniteDimensional ℝ X]

private lemma accel_shift (ht : TendsCOn n deep (shiftPanel T g) G univ) :
    ∀ᶠ p in sluggish, TendsCOn n deep
      (fun i x => (p.d i ^ 2)⁻¹ * (shiftPanel T g i x - G x))
      (fun _ => 0) univ := by
  refine accelC isOpen_univ (fun x hx => ?_) 2
  simpa only [sub_self] using (ht x hx).sub (ht x hx).contDiffAt.tendsCAt

/-- Smooth center: on windows about each seam it is
`G - d² D + o(d²)` through order `n`, and all orders grow slowly in the past. -/
public theorem center (hT : 0 < T) {D : ℝ × X → ℝ}
    (hG : ContDiff ℝ n G) (hD : ContDiff ℝ n D)
    (hGP : Function.Periodic G (T, 0)) (hDP : Function.Periodic D (T, 0)) :
    ∀ᶠ p in sluggish, ∃ c : ℕ → ℝ × X → ℝ,
      (∀ i, ContDiff ℝ ∞ (c i)) ∧
      (∀ i x, SlowCAt atBot (fun k : ℤ => -(k : ℝ)) (fun k y => c i (y + (k * T, 0))) x) ∧
      TendsCOn n deep
        (fun i x => (p.d i ^ 2)⁻¹ * (c i.1 (x + (i.2 * T, 0)) - G x))
        (fun x => -D x) univ := by
  obtain ⟨g, sg, tg⟩ := approx hT hG hGP
  obtain ⟨h, sh, th⟩ := approx hT hD hDP
  refine (accel_shift tg).mono fun p hp => ?_
  -- c = g - h r² with r the smooth ramp; (c-G)/d² = (g-G)/d² - h (r/d)².
  have sc := sg.sub (p.tame_mul_ramp hT (p.tame_mul_ramp hT sh))
  refine ⟨_, sc.cd, sc.slow, fun x hx => ?_⟩
  have r := (p.ramp_tends_ratio hT x hx).of_le
    (show (n : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  refine ((hp x hx).sub ((th x hx).mul (r.pow 2))).congr
    (Eventually.of_forall fun z => ?_) ?_
  · dsimp only [shiftPanel]
    rw [mul_pow, inv_pow]
    ring
  · simp

/-- Smooth width: `d G + o(d²)`, positive everywhere. -/
public theorem scale (hT : 0 < T)
    (hG : ContDiff ℝ n G) (hGP : Function.Periodic G (T, 0))
    (hpos : ∀ x, 0 < G x) :
    ∀ᶠ p in sluggish, ∃ s : ℕ → ℝ × X → ℝ,
      (∀ i, ContDiff ℝ ∞ (s i)) ∧
      (∀ i x, SlowCAt atBot (fun k : ℤ => -(k : ℝ)) (fun k y => s i (y + (k * T, 0))) x) ∧
      (∀ i x, 0 < s i x) ∧
      TendsCOn n deep
        (fun i x => (p.d i ^ 2)⁻¹ * (s i.1 (x + (i.2 * T, 0)) - p.d i * G x))
        (fun _ => 0) univ := by
  obtain ⟨g, sg, tg, pos⟩ := approx_pos hT hG hGP hpos
  refine (accel_shift tg).mono fun p hp => ?_
  -- s = g r; (s-d G)/d² = d (g-G)/d² + g (r-d)/d².
  have ss := p.tame_mul_ramp hT sg
  refine ⟨_, ss.cd, ss.slow, (fun i x => mul_pos (pos i x) (p.ramp_pos i x)), fun x hx => ?_⟩
  have e := (p.ramp_tends_scaled hT x hx).of_le
    (show (n : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  refine (((tendsCAt_const p.tendsto_d).mul (hp x hx)).add
    ((tg x hx).mul e)).congr (Eventually.of_forall fun z => ?_) ?_
  · dsimp only [shiftPanel]
    ring
  · simp

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pace
