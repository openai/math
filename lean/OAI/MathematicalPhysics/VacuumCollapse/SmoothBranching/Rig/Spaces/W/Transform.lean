module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.W.Hamilton
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Nonstationary
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLP

/-!
# Wave estimates: packets and oscillatory integrals

See also the manuscript's chapter Mf.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.W

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith Ultra.Grow

open MeasureTheory Set Micro Cyl Gauge Ultra Zoom
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Filter Topology
local notation "X" => V 4

open Metric
open scoped RealInnerProductSpace
local notation "μ(" K ")" => volume.restrict K

local notation "O" => AllJetAt subp

/-! ## The two oscillatory integral estimates for the packet parametrix

* On a fixed compact, rapid decay in a linear phase.
* On a fixed compact in four dimensions, stationary phase upper bound for
  a phase with a quantitative gradient separation property. The symbol is
  allowed to vary on the inverse square-root scale. We smooth on this
  scale and estimate by nonstationarity away from a single such ball.

In the application it is useful to allow arbitrary scales and symbol
prices throughout, with the costs measured up to subpower losses.
-/

section

section

variable {E : Type} [NormedAddCommGroup E]

def tail (d : ℕ) (k : ℝ) (w : E) : ℝ :=
  1 / (1 + |k| * ‖w‖)^d

lemma tail_pos (d : ℕ) (k : ℝ) (w : E) : 0 < tail d k w := by
  unfold tail; positivity

lemma tail_neg (d : ℕ) (k : ℝ) (w : E) : tail d k (-w) = tail d k w := by simp [tail]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma tail_l [Zoom] (μ : Measure E) [μ.IsAddHaarMeasure]
    {d : ℕ} (hd : Module.finrank ℝ E < d) {k : Hy ℝ} (hk : Ev (k ≠ 0)) (y : Hy E) :
    (fun x => tail d k (x-y)) ≲g[subp, L1 μ] (k ^ Module.finrank ℝ E)⁻¹ := by
  have i : Integrable (tail d 1) μ := by
    unfold tail
    simpa only [abs_one, one_mul, one_div,
      Real.rpow_neg (add_nonneg zero_le_one (norm_nonneg _)), Real.rpow_natCast]
      using integrable_one_add_norm (μ := μ) (r := d) (by exact_mod_cast hd)
  have e : ∀ r : ℝ, tail (E := E) d r = fun x => tail d 1 (r • x) := by
    intro r; ext; simp only [tail, abs_one, one_mul, norm_smul, Real.norm_eq_abs]
  refine GBound.lof_integral
    (hk.mono fun h => by rw [e k]; exact ((i.comp_smul h).comp_sub_right _).norm) ?_
  have t : Ev ((∫ x, ‖tail d k (x-y)‖ ∂μ) =
      |(k ^ Module.finrank ℝ E)⁻¹| * ∫ x, ‖tail d 1 x‖ ∂μ) := by
    refine .of_forall ?_
    intro
    simp only [sub_eq_add_neg]
    rw [e k, integral_add_right_eq_self (fun x => ‖tail d 1 (k • x)‖)]
    exact μ.integral_comp_smul (fun x => ‖tail d 1 x‖) _
  ugrow [t]

end

variable [Zoom]

lemma tail_X {k : Hy ℝ} (hk : Ev (k ≠ 0)) (y : Hy X) :
    (fun x => tail 5 k (x-y)) ≲g[subp, L1 volume] (k^4)⁻¹ := by
  simpa [V] using tail_l volume (d := 5) (by simp [V]) hk y

section

variable {u : Hy (X → ℂ)} {A : Hy ℝ} {K : Set X}

omit [Zoom] in
lemma set_full {E G : Type} [MeasurableSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {s : Set E} {μ : Measure E} (h : Function.support f ⊆ s) :
    ∫ x in s, f x ∂μ = ∫ x, f x ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx => by_contra fun e => hx (h e)

lemma full {K : Hy (Set X)} (hs : Ev (Function.support u ⊆ K))
    (h : ‖∫ x, u x‖ ≲[subp] A) : ‖∫ x in K, u x‖ ≲[subp] A := by
  vgrow [h, show Ev ((∫ x in K, u x) = ∫ x, u x) from hs.mono set_full]

lemma compact_price (hK : IsCompact K) (hs : Ev (Function.support u ⊆ K))
    (h : ∀ x : Hy X, Ev (x ∈ K) → ‖u x‖ ≲[subp] A) :
    ‖∫ x, u x‖ ≲[subp] A := by
  have i : u ≲g[subp, L1 μ(K)] A :=
    (GBound.lboundOn (.of_forall (isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne))
      (· ∈ K) (.of_forall (ae_restrict_mem hK.measurableSet)) h).trans (by ugrow [])
  vgrow [i.lintegral, show Ev ((∫ x in K, u x) = ∫ x, u x) from
    hs.mono set_full]

lemma rapid {φ : Hy (X → ℝ)}
    (hK : IsCompact K) (hs : Ev (Function.support u ⊆ K))
    (h : ∀ x : Hy X, Ev (x ∈ K) → O 1 φ x ∧
      1 ≲[subp] ‖fderiv ℝ φ x‖ ∧ O A u x)
    (n : Hy ℝ) (d : ℕ) :
    ‖∫ x, cis (n * φ x) * u x‖ ≲[subp] A / (1 + |n|)^d := by
  have v := nonstationary volume n d hK hs (fun x hx =>
    h x ((hx.and hs).mono fun t => closure_minimal t.2 hK.isClosed t.1))
  simp only [cis, Complex.ofReal_mul, mul_comm _ Complex.I, ← mul_assoc]
  have w := compact_price hK (u := fun x =>
    Complex.exp (Complex.I * n * φ x) * u x) (hs.mono fun t _ e =>
      t (right_ne_zero_of_mul e)) (A := A) (by
        intro x hx
        simpa [norm_mul, Complex.norm_exp] using (h x hx).2.2.val)
  simp only [smul_eq_mul] at v
  have e : Ev ((1 + |n|)^d ≠ 0) := .of_forall (by intro; positivity)
  by_cases l : n ≲[subp] 1
  · have h : 1 + |n| ≲[subp] 1 := by ugrow [l]
    have p := h.pow d
    simp only [one_pow] at p
    ugrow [p,e,w]
  · have h : 1 + |n| ≲[subp] |n| := by ugrow [l]
    ugrow [h.pow d,e,v]

def dotL : X →L[ℝ] X →L[ℝ] ℝ :=
  isBoundedBilinearMap_dotProduct.toContinuousLinearMap

omit [Zoom] in
lemma dot_lower (w : X) : ‖w‖ ≤ ‖dotL w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have h := (dotL w).le_opNorm (ei i)
  change ‖w ⬝ᵥ ei i‖ ≤ _ at h
  simpa [ei, Pi.norm_single] using h

omit [Zoom] in
lemma dot_diff (w x : X) : fderiv ℝ (fun y => w ⬝ᵥ y) x = dotL w :=
  (dotL w).fderiv

lemma plane (hK : IsCompact K) (hs : Ev (Function.support u ⊆ K))
    (h : ∀ x : Hy X, Ev (x ∈ K) → O A u x)
    (k : Hy ℝ) (w : Hy X) (d : ℕ) :
    ‖∫ x, cis (k * (w ⬝ᵥ x)) * u x‖ ≲[subp] A * tail d k w := by
  unfold tail
  simp only [mul_one_div]
  by_cases hz : Ev (w = 0)
  · have c := compact_price hK (u := fun x => cis (k * (w ⬝ᵥ x)) * u x)
      (hs.mono fun t _ e => t (right_ne_zero_of_mul e)) (A := A) (by
        intro x hx
        simpa only [norm_mul, cis_norm, one_mul] using (h x hx).val)
    exact c.trans (by ugrow [show Ev ((1 + |k| * ‖w‖)^d = 1) from hz.mono (by simp +contextual)])
  replace hz := ev_not.mpr hz
  let v : Hy X := ‖w‖⁻¹ • w
  have ve : Ev (‖v‖ = 1) := hz.mono fun e => by simp [v, norm_smul, e]
  have r := rapid (φ := fun x => v ⬝ᵥ x) hK hs (A := A) (by
    intro x hx
    refine ⟨(dot_o (.const (A := 1) (by ugrow [ve])) (.id (compact_bd hK hx))).mono
      (by ugrow []), ?_, h x hx⟩
    simp only [dot_diff]
    vgrow [ve, show Ev (‖v‖ ≤ ‖dotL v‖) from .of_forall (by intro; exact dot_lower _)]) (k * ‖w‖) d
  simp only [abs_mul, abs_norm] at r
  vgrow [r, show Ev ((∫ x, cis (k * ‖w‖ * (v ⬝ᵥ x)) * u x) =
      ∫ x, cis (k * (w ⬝ᵥ x)) * u x) from hz.mono fun h => by
    simp only [v, smul_dotProduct, smul_eq_mul, mul_assoc, mul_inv_cancel_left₀
      (norm_ne_zero_iff.mpr h)]]

end

lemma cis_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (E → ℝ)} {x} (h : O 1 f x) :
    O 1 (fun y => cis (f y)) x := by
  have k : O 1 (fun y => cis (f y - f x)) x :=
    (h.sub (.const h.val)).comp_left (.of_compact
      (isCompact_singleton (x := 0)) (fun _ _ => cis_cd.contDiffAt)
      (.of_forall (by simp)))
  have e : O 1 (fun _ => cis (f x)) x := .const (by simp only [cis_norm]; ugrow [])
  exact ((k.mul e).mono (by ugrow [])).congr (.of_forall (by simp [← cis_add]))

structure Profile (b : X → ℝ) : Prop where
  cd : ContDiff ℝ ∞ b
  supp : Function.support b ⊆ room 1
  mass : 0 < ∫ x, b x

omit [Zoom] in
lemma profile_ex : ∃ b, Profile b := by
  obtain ⟨b,h,p,q,s⟩ := one_zero isClosed_singleton isOpen_ball
    (show ({0} : Set X) ⊆ ball 0 1 by simp)
  have t := s.trans ball_subset_closedBall
  refine ⟨b,h,t, integral_pos_of_integrable_nonneg_nonzero h.continuous
    (h.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) t))
    (fun x => (p x).1) (by rw [q 0 rfl]; positivity)⟩

def localized (b : X → ℝ) (ρ : ℝ) (f : X → ℂ) (x : X) : ℂ :=
  ∫ y, b y • f (x + ρ • y)

omit [Zoom] in
lemma Profile.average {b : X → ℝ} (hb : Profile b) (ρ : ℝ)
    {f : X → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ x, localized b ρ f x) = (∫ y, b y) • (∫ x, f x) := by
  unfold localized
  rw [integral_integral_swap]
  · simp only [integral_smul, integral_add_right_eq_self, integral_smul_const]
  have cb := hb.cd.continuous
  have ib := cb.integrable_of_hasCompactSupport (μ := volume)
    (.of_support_subset_isCompact (isCompact_closedBall ..) hb.supp)
  rw [integrable_prod_iff' (Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop))]
  refine ⟨.of_forall fun y => ((hf.integrable_of_hasCompactSupport hs).comp_add_right (ρ • y)).smul (b y),
    ?_⟩
  simpa only [Function.uncurry_apply_pair, norm_smul, integral_const_mul,
    integral_add_right_eq_self (fun x => ‖f x‖)] using ib.norm.mul_const (∫ x, ‖f x‖)

def symbol (n : ℝ) (φ : X → ℝ) (u : X → ℂ) (x : X) : ℂ :=
  cis (n * φ x) * u x

structure Station (n ρ A : Hy ℝ) (φ : Hy (X → ℝ)) (u : Hy (X → ℂ)) : Prop where
  hi : Ev (1 ≤ n)
  radius : Ev (ρ = (√n)⁻¹)
  phase : ∀ x : Hy X, ‖x‖ ≲[subp] 1 → O 1 φ x
  sep : ∀ x y : Hy X, ‖x‖ ≲[subp] 1 → ‖y‖ ≲[subp] 1 →
    ‖x-y‖ ≲[subp] ρ + ‖fderiv ℝ φ x‖ + ‖fderiv ℝ φ y‖
  amp : ∀ x y : Hy X, ‖x‖ ≲[subp] 1 → ‖y‖ ≲[subp] 1 →
    O A (fun z => u (x + ρ • z)) y

omit [Zoom] in
lemma dot_ex (L : X →L[ℝ] ℝ) : ∃ v, dotL v = L := by
  refine ⟨fun i => L (ei i), ?_⟩
  ext x
  change ∑ i, L (ei i) * x i = _
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using congrArg L (coords_X x)

namespace Station
open scoped Ultra.JGrow

variable {n ρ A : Hy ℝ} {φ : Hy (X → ℝ)} {u : Hy (X → ℂ)}

lemma radius_range (h : Station n ρ A φ u) : Ev (0 < ρ ∧ ρ ≤ 1) := by
  filter_upwards [h.radius, h.hi] with i hr hn
  rw [hr]
  have : 0 < n := lt_of_lt_of_le zero_lt_one hn
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by simpa)⟩

lemma remainder (h : Station n ρ A φ u)
    {x y : Hy X} (hx : ‖x‖ ≲[subp] 1) (hy : ‖y‖ ≲[subp] 1) :
    O 1 (fun z => cis (n * (φ (x + ρ • z) - ρ * fderiv ℝ φ x z))) y := by
  have c : O 1 (fun _ => cis (n * φ x)) y := .const (by simp only [cis_norm]; ugrow [])
  have d : O ρ (fun z => (x + ρ • z) - x) y := by
    simp only [add_sub_cancel_left]; jgrow [hy]
  have f : O 1 (fun z => x + ρ • z) y := by jgrow [hx,hy,h.radius,h.hi]
  have g := taylor_o f (.const hx) d (fun w hw => h.phase w (seg_bd f.val hx hw))
  have a := cis_comp ((g.const_smul (c := n) (.refl n)).mono (by ugrow [h.radius,h.hi]))
  refine ((a.mul c).mono (by ugrow [])).congr (.of_forall ?_)
  intro
  refine .of_forall fun z => ?_
  dsimp only
  rw [← cis_add, add_sub_cancel_left, map_smul, smul_eq_mul, smul_eq_mul,
    ← mul_add, sub_right_comm, sub_add_cancel]

lemma window {b} (hb : Profile b) (h : Station n ρ A φ u)
    {x : Hy X} (hx : ‖x‖ ≲[subp] 1) :
    ‖localized b ρ (symbol n φ u) x‖ ≲[subp] A * tail 5 (√n) (fderiv ℝ φ x) := by
  obtain ⟨v,e⟩ : ∃ v : Hy X, Ev (dotL v = fderiv ℝ φ x) :=
    ev_exists.mp (show Ev (∃ v, dotL v = fderiv ℝ φ x) from
      .of_forall (by intro; exact dot_ex _))
  let g : Hy (X → ℂ) := fun z => b z •
    (cis (n * (φ (x + ρ • z) - ρ * fderiv ℝ φ x z)) * u (x + ρ • z))
  have c : IsCompact (room 1) := isCompact_closedBall ..
  have t := plane (A := A) (u := g) c (.of_forall (by
    intro i z hz
    exact hb.supp (left_ne_zero_of_smul hz))) (fun y hy =>
      let r := compact_bd c hy
      let o : O 1 b y := .of_compact c (fun _ _ => hb.cd.contDiffAt) hy
      (o.smul ((h.remainder hx r).mul (h.amp _ _ hx r))).mono (by ugrow [])) (n*ρ) v 5
  have z : Ev (localized b ρ (symbol n φ u) x =
      ∫ y, cis (n*ρ * (v ⬝ᵥ y)) * g y) := e.mono (by
    intro i e
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    have eq : v ⬝ᵥ y = fderiv ℝ φ x y := DFunLike.congr_fun e y
    simp only [symbol, g, mul_smul_comm, ← mul_assoc, ← cis_add, eq]
    rw [mul_assoc (a := n), ← mul_add, add_sub_cancel])
  unfold tail at t ⊢
  vgrow [z,t,h.radius,h.hi,e]

lemma cont (h : Station n ρ A φ u)
    {x : Hy X} (hx : ‖x‖ ≲[subp] 1) :
    Ev (ContinuousAt (symbol n φ u) x) := by
  filter_upwards [h.radius_range, (h.amp _ 0 hx (by vgrow []) 0).cd,
    (h.phase _ hx 0).cd] with i h a p
  apply ContinuousAt.mul (cis_cd (n := 0) |>.continuous.continuousAt.comp
    (p.continuousAt.const_mul _))
  have q : ContinuousAt (fun y => ρ⁻¹ • (y-x)) x := by fun_prop
  simpa only [Function.comp_def, smul_inv_smul₀ h.1.ne', add_sub_cancel]
    using (a.continuousAt.comp_of_eq q (by simp))

omit [Zoom] in
lemma localized_support {b} (hb : Profile b) {f : X → ℂ} {r ρ : ℝ}
    (hr : 0 < ρ ∧ ρ ≤ 1) (s : Function.support f ⊆ room r) :
    Function.support (localized b ρ f) ⊆ room (r+1) := by
  intro x hx
  by_contra he
  apply hx
  unfold localized
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  by_contra h
  have hx := s (right_ne_zero_of_smul h)
  have hy := hb.supp (left_ne_zero_of_smul h)
  apply he
  simp only [room, mem_closedBall_zero_iff] at *
  rw [← add_sub_cancel_right x (ρ • y)]
  apply (norm_sub_le ..).trans
  exact add_le_add hx (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans hy)

lemma minimum {K : Set X} (h : Station n ρ A φ u)
    (c : IsCompact K) (p : K.Nonempty) :
    ∃ y : Hy X, ∀ x : Hy X, Ev (x ∈ K) →
      ‖x-y‖ ≲[subp] ρ + ‖fderiv ℝ φ x‖ := by
  have e : Ev (∃ y ∈ K, ∀ x ∈ K, ‖fderiv ℝ φ y‖ ≤ ‖fderiv ℝ φ x‖) := by
    have v : Ev (ContinuousOn (fderiv ℝ φ) K) :=
      ev_forall.mpr fun x => ev_imp.mpr fun hx =>
        ((h.phase x (compact_bd c hx)).fderiv 0).cd.mono
          fun v => v.continuousAt.continuousWithinAt
    exact v.mono fun v => c.exists_isMinOn p v.norm
  obtain ⟨y,e⟩ := ev_exists.mp e
  refine ⟨y, fun x hx => (h.sep x y (compact_bd c hx)
    (compact_bd c (e.mono And.left))).trans ?_⟩
  vgrow [(e.and hx).mono (fun h => h.1.2 _ h.2),h.radius,h.hi]

lemma estimate (h : Station n ρ A φ u) {r : ℝ} (hr : 0 ≤ r)
    (hs : Ev (Function.support u ⊆ room r)) :
    ‖∫ x, symbol n φ u x‖ ≲[subp] A / n^2 := by
  obtain ⟨b,hb⟩ := profile_ex
  have s : Ev (Function.support (symbol n φ u) ⊆ room r) :=
    hs.mono fun t _ e => t (right_ne_zero_of_mul e)
  have c : Ev (∀ x ∈ room r, ContinuousAt (symbol n φ u) x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      h.cont (compact_bd (isCompact_closedBall ..) hx)
  have m : Ev ((∫ x, localized b ρ (symbol n φ u) x) =
      (∫ y, b y) • ∫ x, symbol n φ u x) := by
    filter_upwards [s,c] with i s c
    refine hb.average _ (continuous_iff_continuousAt.mpr fun x => ?_)
      (.of_support_subset_isCompact (isCompact_closedBall ..) s)
    by_cases hx : x ∈ room r
    · exact c x hx
    exact continuousAt_const (y := (0:ℂ)) |>.congr
      ((eventually_mem_set.mpr (isClosed_closedBall.isOpen_compl.mem_nhds hx)).mono fun _ ht =>
        Eq.symm (by_contra fun e => ht (s e)))
  have k : IsCompact (room (r+1)) := isCompact_closedBall ..
  obtain ⟨y,e⟩ := h.minimum k ⟨0, mem_closedBall_self (by positivity)⟩
  have l := (tail_X (show Ev (√n ≠ 0) by ugrow [h.hi]) y).lscale
    (g := localized b ρ (symbol n φ u)) (s := A) (by
      intro x
      by_cases hx : Ev (x ∈ room (r+1))
      · refine (h.window hb (compact_bd k hx)).trans ?_
        unfold tail
        ugrow [e x hx,h.radius,h.hi]
      · have z : Ev (localized b ρ (symbol n φ u) x = 0) := by
          filter_upwards [ev_not.mpr hx,s,h.radius_range] with i hx s r
          exact by_contra fun e => hx (localized_support hb r s e)
        vgrow [z])
  vgrow [m,l.lintegral,h.hi,hb.mass]

end Station

end

/-!
## The packet transform

First, a continuous Schur test for a correlation of transforms on compact sets.
-/

section

open scoped ComplexConjugate

section

variable {E D G : Type} [NormedAddCommGroup E] [NormedAddCommGroup D]
  [NormedAddCommGroup G]
  {K : Set E} {L : Set D}

lemma c_row {f : E × D → G} (h : ContinuousOn f (K ×ˢ L)) {x} (hx : x ∈ K) :
    ContinuousOn (fun y => f (x,y)) L :=
  h.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨hx,hy⟩

lemma c_col {f : E × D → G} (h : ContinuousOn f (K ×ˢ L)) {y} (hy : y ∈ L) :
    ContinuousOn (fun x => f (x,y)) K :=
  h.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx,hy⟩

variable [NormedSpace ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
  {ν : Measure D} [IsFiniteMeasureOnCompacts ν]

lemma compact_cont [NormedSpace ℝ G] (k : IsCompact K) (l : IsCompact L)
    {f : E → D → G} (h : ContinuousOn (fun p => f p.1 p.2) (K ×ˢ L)) :
    ContinuousOn (fun x => ∫ y in L, f x y ∂ν) K := by
  obtain ⟨c,e⟩ := (k.prod l).exists_bound_of_continuousOn h
  have a := ae_restrict_mem (μ := ν) l.measurableSet
  exact continuousOn_of_dominated
    (fun _ hx => (c_row h hx).aestronglyMeasurable l.measurableSet)
    (bound := fun _ => c) (fun x hx => a.mono fun y hy => e (x,y) ⟨hx,hy⟩)
    (continuousOn_const.integrableOn_compact l)
    (a.mono fun _ hy => c_col h hy)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

lemma compact_int (k : IsCompact K) (l : IsCompact L)
    {f : E × D → G} (h : ContinuousOn f (K ×ˢ L)) :
    Integrable f ((μ.restrict K).prod (ν.restrict L)) := by
  rw [Measure.prod_restrict]
  exact h.integrableOn_compact (k.prod l)

lemma compact_swap [NormedSpace ℝ G] (k : IsCompact K) (l : IsCompact L)
    {f : E → D → G} (h : ContinuousOn (fun p => f p.1 p.2) (K ×ˢ L)) :
    ∫ x in K, ∫ y in L, f x y ∂ν ∂μ = ∫ y in L, ∫ x in K, f x y ∂μ ∂ν :=
  integral_integral_swap (compact_int k l h)

end

abbrev tray := room 4

lemma room_compact (r) : IsCompact (room r) := isCompact_closedBall ..
lemma tray_c : IsCompact tray := room_compact _

abbrev dish (μ : Measure X) := μ.restrict tray

lemma tray_ae (μ : Measure X) : ∀ᵐ x ∂dish μ, x ∈ tray :=
  ae_restrict_mem tray_c.measurableSet

abbrev Lens := X → B → ℂ

def transf (μ : Measure X) (L : Lens) (z : X → ℝ) (b : B) : ℂ :=
  ∫ x, z x • L x b ∂dish μ

def Clear (r : ℝ) (L : Lens) : Prop :=
  ContinuousOn (fun p => L p.1 p.2) (tray ×ˢ box r)

section

variable {r : ℝ} {L N : Lens} {z : X → ℝ}

lemma Clear.row (l : Clear r L) {x} (hx : x ∈ tray) : ContinuousOn (L x) (box r) :=
  c_row l hx

lemma Clear.col (l : Clear r L) {b} (hb : b ∈ box r) :
    ContinuousOn (fun x => L x b) tray :=
  c_col l hb

lemma Clear.flip (l : Clear r L) :
    ContinuousOn (fun p => L p.2 p.1) (box r ×ˢ tray) :=
  ContinuousOn.comp l (continuous_swap.continuousOn) fun _ h => ⟨h.2,h.1⟩

lemma Clear.pair (l : Clear r L) (n : Clear r N) :
    ContinuousOn (fun p => pair (box r) (L p.1) (N p.2)) (tray ×ˢ tray) := by
  unfold W.pair
  apply compact_cont (tray_c.prod tray_c) (box_compact _)
  apply ContinuousOn.inner
  · exact ContinuousOn.comp l (continuousOn_fst.fst.prodMk continuousOn_snd)
      fun _ h => ⟨h.1.1,h.2⟩
  · exact ContinuousOn.comp n (continuousOn_fst.snd.prodMk continuousOn_snd)
      fun _ h => ⟨h.1.2,h.2⟩

variable (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

lemma transf_cd (l : ContDiff ℝ 1 (fun p : X × B => L p.1 p.2)) (h : ContDiff ℝ 1 z) :
    ContDiff ℝ 1 (transf μ L z) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_setIntegral_compact tray_c
    (fun _ _ => ((h.comp contDiff_snd).smul
      (l.comp (contDiff_snd.prodMk contDiff_fst))).contDiffAt) (by decide)

lemma transf_c (l : Clear r L) (h : Continuous z) :
    ContinuousOn (transf μ L z) (box r) :=
  compact_cont (box_compact _) tray_c ((h.comp continuous_snd).continuousOn.smul l.flip)

lemma adjoint {v : B → ℂ} (l : Clear r L) (h : Continuous z)
    (hv : ContinuousOn v (box r)) :
    pair (box r) v (transf μ L z) = ∫ x, z x * pair (box r) v (L x) ∂dish μ := by
  simp only [pair, ← integral_const_mul]
  rw [compact_swap tray_c (box_compact _)]
  · apply setIntegral_congr_fun (box_compact _).measurableSet
    intro b hb
    have i : Integrable (fun x => z x • L x b) (dish μ) :=
      (h.continuousOn.smul (l.col hb)).integrableOn_compact tray_c
    simpa only [transf, innerSL_apply_apply, real_inner_smul_right] using
      ((innerSL ℝ (v b)).integral_comp_comm i).symm
  · exact (h.comp continuous_fst).continuousOn.mul
      ((hv.comp continuousOn_snd (fun _ h => h.2)).inner l)

lemma tt (l : Clear r L) (n : Clear r N) (h : Continuous z) :
    pair (box r) (transf μ L z) (transf μ N z) =
      ∫ p, z p.1 * (z p.2 * pair (box r) (L p.1) (N p.2)) ∂(dish μ).prod (dish μ) := by
  rw [pair_symm, adjoint μ l h (transf_c μ n h), integral_prod]
  · apply integral_congr_ae ((tray_ae μ).mono _)
    intro x hx
    rw [pair_symm, adjoint μ n h (l.row hx), ← integral_const_mul]
  · exact compact_int tray_c tray_c ((h.comp continuous_fst).continuousOn.mul
      ((h.comp continuous_snd).continuousOn.mul (l.pair n)))

end

section

variable [Zoom] {r : ℝ} {L N : Hy Lens} {z : Hy (X → ℝ)}
  {μ : Hy (Measure X)} {P Z : Hy ℝ}

abbrev Regular (μ : Hy (Measure X)) := Ev (IsFiniteMeasureOnCompacts μ)

omit [Zoom] in
lemma Regular.sf (m : Regular μ) : Ev (SFinite (dish μ)) := by
  filter_upwards [m] with i h
  unfold dish; infer_instance

lemma schur_one {K : Hy (X × X → ℝ)} (m : Regular μ)
    (c : Ev (Continuous z)) (h : z ≲g[subp, L2 (dish μ)] Z)
    (k : Ev (ContinuousOn K (tray ×ˢ tray)))
    (w : ∀ x : Hy X, Ev (x ∈ tray) → (fun y => K (x,y)) ≲g[subp, L1 (dish μ)] P) :
    (fun p => ‖z p.1‖^2 * K p) ≲g[subp, L1 ((dish μ).prod (dish μ))] P * Z^2 := by
  refine h.lsq.lunsliceOn m.sf m.sf ?_ (· ∈ tray) (.of_forall (by intro; exact tray_ae _)) ?_
  · filter_upwards [m,c,k] with i m c k
    exact (compact_int tray_c tray_c ((((c.comp continuous_fst).norm.pow 2).continuousOn).mul
      k)).aestronglyMeasurable
  · intro x hx
    exact ((w x hx).lscale (s := ‖z x‖^2) (fun _ => by ugrow [])).trans (by ugrow [])

lemma schur (m : Regular μ)
    (c : Ev (Continuous z)) (h : z ≲g[subp, L2 (dish μ)] Z)
    (l : Ev (Clear r L)) (n : Ev (Clear r N))
    (fee : Hy (X → ℝ)) (sym : Ev (∀ w, fee (-w) = fee w))
    (pay : ∀ x : Hy X, (fun y => fee (y-x)) ≲g[subp, L1 (dish μ)] P)
    (point : ∀ x y : Hy X, Ev (x ∈ tray) → Ev (y ∈ tray) →
      pair (box r) (L x) (N y) ≲[subp] fee (x-y)) :
    pair (box r) (transf μ L z) (transf μ N z) ≲[subp] P * Z^2 := by
  let K : Hy (X × X → ℝ) := fun p => pair (box r) (L p.1) (N p.2)
  have k : Ev (ContinuousOn K (tray ×ˢ tray)) := (l.and n).mono fun t => t.1.pair t.2
  have a : Ev (∀ᵐ x ∂dish μ, x ∈ tray) := .of_forall (by intro; exact tray_ae _)
  have f := schur_one m c h k (P := P) (fun x hx => (pay x).ldomOn _ a fun y hy => by
    dsimp only [K]
    ugrow [point x y hx hy, show Ev (fee (x-y) = fee (y-x)) from sym.mono fun s => by
      rw [← s,neg_sub]])
  have q : Ev (ContinuousOn (fun p => K p.swap) (tray ×ˢ tray)) :=
    k.mono fun k => k.comp continuous_swap.continuousOn fun _ h => ⟨h.2,h.1⟩
  have g := (schur_one m c h q (P := P) (fun x hx => (pay x).ldomOn _ a fun y hy => by
    dsimp only [K,Prod.swap]; ugrow [point y x hy hx])).lswap m.sf m.sf
  simp only [Prod.swap_swap, Prod.fst_swap] at g
  have t := (f.lpair g (h := fun p => z p.1 * (z p.2 * K p)) (fun _ => by ugrow [])).lintegral_real
  ugrow [t, show Ev (pair (box r) (transf μ L z) (transf μ N z) =
    ∫ p, z p.1 * (z p.2 * K p) ∂(dish μ).prod (dish μ)) by
      filter_upwards [m,l,n,c] with i m l n c
      exact tt _ l n c]

end

def cross (r : ℝ) (v w : B → ℂ) (y : X) : ℂ :=
  ∫ η in room (r+2), conj (v (y,η)) * w (y,η)

lemma cross_pair {r : ℝ} {v w : B → ℂ}
    (h : ContinuousOn v (box r)) (j : ContinuousOn w (box r)) :
    pair (box r) v w = (∫ y in room 3, cross r v w y).re := by
  let f : B → ℂ := fun b => conj (v b) * w b
  have c : ContinuousOn f (box r) := h.star.mul j
  have i := c.integrableOn_compact (μ := volume) (box_compact _)
  have a : ∫ b in box r, f b = ∫ y in room 3, cross r v w y := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod f (compact_int (room_compact _) (room_compact _) c)
  rw [← a]
  refine Eq.trans (integral_congr_ae (.of_forall fun b => ?_))
    (Complex.reCLM.integral_comp_comm i)
  change ⟪v b,w b⟫ = (conj (v b) * w b).re
  rw [mul_comm]
  rfl

def offset (k : ℝ) (x y : X) := √k • (x-y)

lemma near_l [Zoom] {k P : Hy ℝ} (hk : Ev (0 < k)) {x : Hy X}
    {G : Type} [NormedAddCommGroup G] {f : Hy (X → G)}
    {r : ℝ} (h : ∀ y : Hy X, Ev (y ∈ room r) → Ev (f y ≠ 0) →
      ‖offset k x y‖ ≲[subp] 1 ∧ ‖f y‖ ≲[subp] P) :
    f ≲g[subp, L1 μ(room r)] P / k^2 := by
  refine ((tail_X (k := √k) (by ugrow [hk]) x).lrestrict.lscaleOn
    (· ∈ room r) (.of_forall (ae_restrict_mem (room_compact _).measurableSet))
    (s := P) ?_).trans (by ugrow [hk])
  intro y hy
  by_cases z : Ev (f y = 0)
  · vgrow [z]
  obtain ⟨o,v⟩ := h y hy (ev_not.mpr z)
  simp only [offset, norm_smul] at o
  unfold tail
  ugrow [o,v,show Ev (‖x-y‖ = ‖y-x‖) from .of_forall (by intro; exact norm_sub_rev ..)]

lemma pair_near [Zoom] {r : ℝ} {k P : Hy ℝ} {v w : Hy (B → ℂ)}
    (hk : Ev (0 < k)) (x : Hy X)
    (c : Ev (ContinuousOn v (box r))) (d : Ev (ContinuousOn w (box r)))
    (h : ∀ y : Hy X, Ev (y ∈ room 3) → Ev (cross r v w y ≠ 0) →
      ‖offset k x y‖ ≲[subp] 1 ∧ ‖cross r v w y‖ ≲[subp] P) :
    pair (box r) v w ≲[subp] P / k^2 := by
  have e : Ev (|pair (box r) v w| ≤ ‖∫ y in room 3, cross r v w y‖) := by
    filter_upwards [c,d] with i c d
    rw [cross_pair c d]
    exact Complex.abs_re_le_norm _
  ugrow [e, (near_l hk h).lintegral]

lemma cross_ne {r : ℝ} {v w : B → ℂ} {y}
    (h : cross r v w y ≠ 0) : ∃ η, v (y,η) ≠ 0 ∧ w (y,η) ≠ 0 := by
  by_contra! t
  apply h
  refine integral_eq_zero_of_ae (.of_forall fun η => ?_)
  by_cases z : v (y,η) = 0
  · simp [z]
  · simp [t η z]

/-! ## L² boundedness of the transform -/

def angle (k : ℝ) (x : X) (b : B) : ℝ :=
  -(k * ((x-b.1) ⬝ᵥ b.2))

def packet (k : ℝ) (a : Lens) (x : X) (b : B) : ℂ :=
  cis (angle k x b) * a x b

lemma angle_cd {n : ℕ∞ω} (k : ℝ) :
    ContDiff ℝ n (fun p : X × B => angle k p.1 p.2) := by
  unfold angle dotProduct
  fun_prop

lemma packet_cd {n : ℕ∞ω} {a : Lens} (h : ContDiff ℝ n (fun p : X × B => a p.1 p.2)) (k : ℝ) :
    ContDiff ℝ n (fun p : X × B => packet k a p.1 p.2) :=
  (cis_cd.comp (angle_cd k)).mul h

lemma packet_cross (k : ℝ) (a b : Lens) (x w y η : X) :
    conj (packet k a x (y,η)) * packet k b w (y,η) =
    cis (k * ((x-w) ⬝ᵥ η)) * (conj (a x (y,η)) * b w (y,η)) := by
  have e : k * ((x-w) ⬝ᵥ η) = - angle k x (y,η) + angle k w (y,η) := by
    simp only [angle, sub_dotProduct]
    rarith
  rw [e,cis_add,cis_neg]
  unfold packet
  rw [map_mul]
  exact mul_mul_mul_comm ..

def Active (r k : ℝ) (x : X) (b : B) : Prop :=
  offset k x b.1 ∈ room 3 ∧ b.2 ∈ ann r

lemma ann_here (r : ℝ) : ann r ⊆ room (r+2) :=
  (ann_room r).trans (closedBall_subset_closedBall (by rarith))

lemma active_closed (r k : ℝ) : IsClosed {p : X × B | Active r k p.1 p.2} :=
  ((room_compact _).isClosed.preimage
    (show Continuous (fun p : X × B => offset k p.1 p.2.1) by unfold offset; fun_prop)).inter
    ((ann_closed r).preimage continuous_snd.snd)

def Localized (r k : ℝ) (L : Lens) : Prop :=
  ∀ x b, L x b ≠ 0 → Active r k x b

lemma Localized.pack {r k : ℝ} {a : Lens} (h : Localized r k a) :
    Localized r k (packet k a) :=
  fun _ _ e => h _ _ (right_ne_zero_of_mul e)

variable [Zoom]

lemma conj_o {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Hy ℝ}
    {f : Hy (E → ℂ)} {x} (h : O P f x) :
    O P (fun y => conj (f y)) x :=
  (h.clm_comp (L := Complex.conjCLE.toContinuousLinearMap) (.refl _)).mono (by ugrow [])

structure Symbol (r : ℝ) (k P : Hy ℝ) (a : Hy Lens) : Prop where
  pos : Ev (0 < k)
  cont : Ev (Continuous (fun p : X × B => a p.1 p.2))
  loc : Ev (Localized r k a)
  jet : ∀ x y η : Hy X, ‖x‖ ≲[subp] 1 → ‖y‖ ≲[subp] 1 →
    ‖offset k x y‖ ≲[subp] 1 →
    ‖η‖ ≲[subp] 1 →
    O (k^3 * P) (fun e => a x (y,e)) η

namespace Symbol

variable {r : ℝ} {k P : Hy ℝ} {a : Hy Lens}

lemma clear (h : Symbol r k P a) : Ev (Clear r (packet k a)) :=
  h.cont.mono fun c =>
    (((cis_cd (n := 1)).comp (angle_cd k)).continuous.mul c).continuousOn

lemma kernel (h : Symbol r k P a)
    {x w : Hy X} (hx : Ev (x ∈ tray)) (hw : Ev (w ∈ tray)) :
    pair (box r) (packet k a x) (packet k a w) ≲[subp]
      (k^4 * P^2) * tail 5 k (x-w) := by
  refine (pair_near h.pos x ((h.clear.and hx).mono (fun t => t.1.row t.2))
    ((h.clear.and hw).mono (fun t => t.1.row t.2))
    (P := (k^3 * P) * (k^3 * P) * tail 5 k (x-w)) ?_).trans (by ugrow [h.pos])
  intro y hy q
  have v : Ev (offset k x y ∈ room 3 ∧ offset k w y ∈ room 3) := by
    filter_upwards [h.loc,q] with i l q
    obtain ⟨η,c,d⟩ := cross_ne q
    exact ⟨(l.pack _ _ c).1, (l.pack _ _ d).1⟩
  have c := room_compact 3
  have u := compact_bd c (v.mono And.left)
  have t := compact_bd c (v.mono And.right)
  refine ⟨u, ?_⟩
  simp only [cross, packet_cross]
  have s : Ev (Function.support (fun η => conj (a x (y,η)) * a w (y,η)) ⊆ room (r+2)) :=
    h.loc.mono fun l _ e => ann_here _ (l _ _ (right_ne_zero_of_mul e)).2
  refine full (s.mono fun s _ e => s (right_ne_zero_of_mul e))
    (plane (room_compact _) s ?_ _ _ _)
  intro η e
  have b := compact_bd c hy
  have d := compact_bd (room_compact _) e
  exact (conj_o (h.jet _ _ _ (compact_bd tray_c hx) b u d)).mul
    (h.jet _ _ _ (compact_bd tray_c hw) b t d)

lemma l2 (h : Symbol r k P a) {μ : Hy (Measure X)} (m : Regular μ)
    (s : Ev (μ ≤ volume)) {z : Hy (X → ℝ)} (c : Ev (Continuous z))
    {Z : Hy ℝ} (l : z ≲g[subp, L2 (dish μ)] Z) :
    transf μ (packet k a) z ≲g[subp, L2 μ(box r)] P * Z := by
  apply box_l2
  · filter_upwards [m,h.clear,c] with i m p c
    exact transf_c μ p c
  refine (schur (P := P^2) m c l h.clear h.clear (fun x => k^4 * P^2 * tail 5 k x)
    (.of_forall (by simp [tail_neg])) ?_ (fun _ _ => h.kernel)).trans (by ugrow [])
  intro x
  exact ((((tail_X (h.pos.mono fun e => e.ne') x).lmeasure s).lrestrict.lscale
    (s := k^4 * P^2) (fun _ => by ugrow [])).trans (by ugrow [h.pos]))

end Symbol

end

/-! ## Choice of windows -/

section

structure Window (r : ℝ) where
  bump : X → ℝ
  cutoff : X → ℝ
  bump_cd : ContDiff ℝ ∞ bump
  cutoff_cd : ContDiff ℝ ∞ cutoff
  bump_s : Function.support bump ⊆ room 3
  cutoff_s : Function.support cutoff ⊆ ann r

structure Frame (C : ℝ) where
  cp : 1 ≤ C
  r : ℝ
  rp : 1 ≤ r
  recv : Window r
  send : Window r
  prof : Profile send.bump
  flat : ∀ x ∈ room 2, recv.bump x = 1
  common : recv.cutoff = send.cutoff
  cover : ∀ k, 2*C ≤ k → ∀ n ∈ freqSet C k, send.cutoff (k⁻¹ • freq n) = 1

lemma frame_range {C k : ℝ} (c : 1 ≤ C) (h : 2*C ≤ k) {n} (hn : n ∈ freqSet C k) :
    k⁻¹ • freq n ∈ ann (8*C) := by
  have cp : 0 < C := by rarith [c]
  have kp : 0 < k := by rarith [cp,h]
  have a := (div_le_iff₀ cp).mp hn.1
  have b := brk_le (freq n)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at b
  change ‖_‖ ∈ Icc _ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr kp)]
  constructor <;> field_simp
  · rarith [a,b*cp.le,h]
  · rarith [(norm_le_brk _).trans hn.2,cp.le*kp.le]

lemma frame_ex {C : ℝ} (c : 1 ≤ C) : Nonempty (Frame C) := by
  let r := 9*C
  have p : 0 < 8*C := by rarith [c]
  have j : 8*C < r := by unfold r; rarith [c]
  obtain ⟨ν,cd,-,one,s⟩ := one_zero (ann_closed (8*C))
    (isOpen_Ioo.preimage continuous_norm) (show ann (8*C) ⊆ norm ⁻¹' Ioo r⁻¹ r from
      fun _ h => ⟨((inv_lt_inv₀ (p.trans j) p).mpr j).trans_le h.1, h.2.trans_lt j⟩)
  have ns : Function.support ν ⊆ ann r := fun _ h => Ioo_subset_Icc_self (s h)
  obtain ⟨g,hg⟩ := profile_ex
  obtain ⟨f,d,-,e,t⟩ := one_zero (room_compact 2).isClosed isOpen_ball
    (closedBall_subset_ball (by norm_num : (2:ℝ) < 3))
  exact ⟨c,r, by unfold r; rarith [c],
    ⟨f,ν,d,cd,t.trans ball_subset_closedBall,ns⟩,
    ⟨g,ν,hg.cd,cd,hg.supp.trans (closedBall_subset_closedBall (by norm_num)),ns⟩,
    hg,e,rfl,fun _ h _ hn => one _ (frame_range c h hn)⟩

lemma template_o [Zoom] {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {K : Set E}
    (cd : ContDiff ℝ ∞ f) (s : Function.support f ⊆ K)
    (c : IsCompact K) (x : Hy E) : O 1 f x := by
  by_cases h : Ev (x ∈ K)
  · exact .of_compact c (fun _ _ => cd.contDiffAt) h
  refine AllJetAt.zero.congr ((ev_not.mpr h).mono fun hx => ?_)
  exact (eventually_mem_set.mpr (c.isClosed.isOpen_compl.mem_nhds hx)).mono
    fun _ ht => by_contra fun e => ht (s e)

def launch (k : ℝ) (x : X) (b : B) : B :=
  (offset k x b.1, b.2)

lemma launch_cd (k : ℝ) : ContDiff ℝ ∞ (fun p : X × B => launch k p.1 p.2) := by
  unfold launch offset; fun_prop

namespace Window

variable {r : ℝ} (w : Window r)

def shape (b : B) : ℂ := ↑(w.bump b.1 * w.cutoff b.2)

def template (k : ℝ) (b : B) : ℂ := k^3 • w.shape b

def amp (k : ℝ) (x : X) (b : B) := w.template k (launch k x b)

def lens (k : ℝ) : Lens := packet k (w.amp k)

lemma shape_cd : ContDiff ℝ ∞ w.shape :=
  Complex.ofRealCLM.contDiff.comp
    ((w.bump_cd.comp contDiff_fst).mul (w.cutoff_cd.comp contDiff_snd))

lemma template_cd (k : ℝ) : ContDiff ℝ ∞ (w.template k) :=
  contDiff_const.smul w.shape_cd

lemma amp_cd (k : ℝ) : ContDiff ℝ ∞ (fun p : X × B => w.amp k p.1 p.2) :=
  (w.template_cd k).comp (launch_cd k)

lemma lens_cd (k : ℝ) : ContDiff ℝ ∞ (fun p : X × B => w.lens k p.1 p.2) :=
  packet_cd (w.amp_cd k) k

lemma clear (k : ℝ) : Clear r (w.lens k) :=
  (w.lens_cd k).continuous.continuousOn

lemma shape_s : Function.support w.shape ⊆ room 3 ×ˢ ann r := by
  rintro ⟨x,y⟩ h
  simp only [Function.mem_support, shape, ne_eq, Complex.ofReal_eq_zero,
    mul_eq_zero, not_or] at h
  exact ⟨w.bump_s h.1, w.cutoff_s h.2⟩

lemma amp_loc (k : ℝ) : Localized r k (w.amp k) := by
  intro x b e
  unfold amp template at e
  have h := w.shape_s (right_ne_zero_of_smul e)
  exact h

lemma loc (k : ℝ) : Localized r k (w.lens k) := (w.amp_loc k).pack

variable [Zoom]

lemma jets (k : Hy ℝ) (b : Hy B) :
    O (k^3) (w.template k) b :=
  ((template_o w.shape_cd w.shape_s
    ((room_compact 3).prod ((room_compact r).of_isClosed_subset
      (ann_closed r) (ann_room r))) b).const_smul (.refl _)).mono (by ugrow [])

lemma symbol {k : Hy ℝ} (hk : Ev (0 < k)) : Symbol r k 1 (w.amp k) :=
  ⟨hk,.of_forall (by intro; exact (w.amp_cd _).continuous),.of_forall (by intro; exact w.amp_loc _),
    fun _ _ _ _ _ ho he =>
      (((AllJetAt.const ho).prodMk (.id he)).comp_left (w.jets k _)).mono (by ugrow [])⟩

lemma mass {k : Hy ℝ} (hk : Ev (0 < k))
    {μ : Hy (Measure X)} (m : Regular μ) (s : Ev (μ ≤ volume))
    {z : Hy (X → ℝ)} (c : Ev (Continuous z))
    {Z : Hy ℝ} (l : z ≲g[subp, L2 (dish μ)] Z) :
    transf μ (w.lens k) z ≲g[subp, L2 μ(box r)] Z :=
  ((w.symbol hk).l2 m s c l).trans (by ugrow [])

end Window

lemma offset_norm (k : ℝ) (x y : X) :
    ‖offset k x y‖ = √k * dist x y := by
  rw [offset, dist_eq_norm_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

lemma Active.dist_le {r k} (hk : 0 < k) {x} {b} (h : Active r k x b) :
    dist x b.1 ≤ 3 / √k := by
  rw [le_div_iff₀ (by positivity), mul_comm, ← offset_norm]
  exact mem_closedBall_zero_iff.mp h.1

lemma active_room {r k : ℝ} {x : X} {b : B} (h : Active r k x b)
    (hk : 100 ≤ k) : dist x b.1 < 1/2 := by
  apply (h.dist_le (by rarith [hk])).trans_lt
  have d : 10 ≤ √k := Real.le_sqrt_of_sq_le (by rarith [hk])
  exact (div_lt_iff₀ (by rarith [d])).mpr (by rarith [d])

lemma transf_loc {r k} {L : Lens} (l : Localized r k L)
    {μ : Measure X} {z : X → ℝ} {b} (e : transf μ L z b ≠ 0)
    {S : Set X} (s : ∀ᵐ x ∂dish μ, x ∈ S) :
    ∃ x ∈ S, Active r k x b := by
  by_contra! h
  apply e
  refine integral_eq_zero_of_ae (s.mono fun x hx => ?_)
  simp [show L x b = 0 from by_contra fun t => h x hx (l _ _ t)]

/-- Norm of the input as measured by a probe. -/
def mass (μ : Measure X) (z : X → ℝ) :=
  √(∫ x, ‖z x‖^2 ∂dish μ)

lemma mass_sq (μ : Measure X) (z : X → ℝ) :
    mass μ z ^ 2 = ∫ x, z x ^ 2 ∂dish μ := by
  rw [mass, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  simp only [Real.norm_eq_abs, sq_abs]

variable [Zoom]

structure Probe (μ : Hy (Measure X)) : Prop where
  reg : Regular μ
  area : (dish μ).real univ ≲[subp] 1
  inside : Ev (∀ᵐ x ∂dish μ, x ∈ room 2)

structure High (k : Hy ℝ) : Prop where
  pos : Ev (0 < k)
  large : 1 ≺[subp] k

variable {k : Hy ℝ}

lemma High.ge (h : High k) (r : ℝ) : Ev (r ≤ k) := by ugrow [h.pos,h.large]

variable {μ : Hy (Measure X)} {z : Hy (X → ℝ)}

omit [Zoom] in
lemma Regular.finite (m : Regular μ) : Ev (IsFiniteMeasure (dish μ)) := by
  filter_upwards [m] with i m
  exact isFiniteMeasure_restrict.mpr tray_c.measure_lt_top.ne

lemma Probe.l2 (h : Probe μ) (c : Ev (Continuous z)) :
    z ≲g[subp, L2 (dish μ)] mass μ z := by
  refine GBound.lof_integral_sq ?_ ?_
  · filter_upwards [h.reg,c] with i m c
    exact (c.norm.pow _).continuousOn.integrableOn_compact tray_c
  · simp only [mass_sq, Real.norm_eq_abs, sq_abs]
    exact .refl _

lemma Probe.l1 (h : Probe μ) (c : Ev (Continuous z)) :
    z ≲g[subp, L1 (dish μ)] mass μ z :=
  ((h.l2 c).lto1 h.reg.finite).trans (by ugrow [h.area])

lemma Probe.test (h : Probe μ) (hi : High k) {r} (w : Window r)
    (c : Ev (ContDiff ℝ 1 z)) :
    Test r (transf μ (w.lens k) z) := by
  constructor
  · filter_upwards [h.reg,c] with i m c
    exact transf_cd μ ((w.lens_cd k).of_le (by simp)) c
  · filter_upwards [h.inside, hi.ge 100] with i s hk
    intro b e
    obtain ⟨x,xs,a⟩ := transf_loc (w.loc k) e s
    exact ⟨(dist_triangle b.1 x 0).trans (by
      rw [dist_comm b.1]; rarith [active_room a hk, mem_closedBall.mp xs]),
      closedBall_subset_closedBall (by rarith) (ann_room _ a.2)⟩

end

/-! ## Reproducing the wave

An input band wave is mapped to phase space with the receiving window.
We can read the wave, up to negligible error, by pairing that transform
with a transform using the sending window. Indeed the cross-kernel is an
exact band-reproducer up to a constant, up to rapidly decaying tails from
the spatial cutoffs.

-/

section

open scoped ComplexConjugate

namespace Frame

variable {C : ℝ} (f : Frame C)

def mask (η : X) : ℂ := ↑(f.send.cutoff η ^ 2)

lemma mask_s : Function.support f.mask ⊆ room (f.r+2) := by
  intro η h
  apply ann_here _ (f.send.cutoff_s _)
  simpa [mask] using h

lemma mask_p : IsProfile f.mask :=
  ⟨Complex.ofRealCLM.contDiff.comp (f.send.cutoff_cd.pow 2),
    .of_support_subset_isCompact (room_compact _) f.mask_s⟩

lemma reproduce {k : ℝ} {z : X → ℝ} (hk : 2*C ≤ k) (h : Band C k z) (x : X) :
    ∫ v, z (x - k⁻¹ • v) * (ift f.mask v).re = z x := by
  have e (L : ℝ →L[ℝ] ℝ) :
      rayAnalyze L z = profOp f.mask k (rayAnalyze L z) := by
    ext n : 1
    rw [profOp_apply]
    by_cases t : rayAnalyze L z n = 0
    · rw [t,mul_zero]
    · simp [mask, f.cover _ hk _ (h.band L t)]
  have p : 0 < k := by rarith [hk,f.cp]
  have s : Physical.Sends (profOp f.mask k) z z := ⟨h.per,h.continuous,e⟩
  have w := congrFun (s.eq_lift (fun L => by rw [e]; exact (f.mask_p.fin p _).summable)) x
  rw [f.mask_p.lift_eq h.per h.continuous p] at w
  simpa only [smul_eq_mul, mul_comm] using w.symm

lemma rec_int {k : ℝ} {z : X → ℝ} (h : Band C k z) (x : X) :
    Integrable (fun v => z (x-k⁻¹ • v) * (ift f.mask v).re) := by
  obtain ⟨d,e⟩ := h.per.exists_bound h.continuous
  exact f.mask_p.kernel.re.bdd_mul
    (h.continuous.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun _ => e _)

def overlap (d : X) : ℝ :=
  (2*Real.pi)^4 * ∫ v, f.send.bump v * f.recv.bump (v-d)

def factor : ℝ := (2*Real.pi)^4 * ∫ v, f.send.bump v

lemma factor_pos : 0 < f.factor := mul_pos (by positivity) f.prof.mass

lemma overlap_near {d : X} (h : ‖d‖ ≤ 1) : f.overlap d = f.factor := by
  refine congrArg _ (integral_congr_ae (.of_forall fun v => ?_))
  by_cases z : f.send.bump v = 0
  · simp [z]
  rw [f.flat, mul_one]
  exact mem_closedBall_zero_iff.mpr ((norm_sub_le ..).trans
    (by rarith [h, mem_closedBall_zero_iff.mp (f.prof.supp z)]))

lemma overlap_s : Function.support f.overlap ⊆ room 4 := by
  intro d hd
  by_contra h
  refine (right_ne_zero_of_mul hd) (integral_eq_zero_of_ae (.of_forall fun v => ?_))
  by_contra e
  have a := mem_closedBall_zero_iff.mp (f.prof.supp (left_ne_zero_of_mul e))
  have b := mem_closedBall_zero_iff.mp (f.recv.bump_s (right_ne_zero_of_mul e))
  apply h; rw [← sub_sub_cancel v d]
  exact mem_closedBall_zero_iff.mpr ((norm_sub_le ..).trans (by rarith [a,b]))

lemma overlap_cd : ContDiff ℝ ∞ f.overlap := by
  have e : f.overlap = fun d =>
      (2*Real.pi)^4 * ∫ v in room 1, f.send.bump v * f.recv.bump (v-d) :=
    funext fun d => congrArg _ (set_full
      (fun _ e => f.prof.supp (left_ne_zero_of_mul e))).symm
  rw [e]
  exact contDiff_const.mul (contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_setIntegral_compact (room_compact _)
      (fun _ _ => ((f.send.bump_cd.comp contDiff_snd).mul
        (f.recv.bump_cd.comp (contDiff_snd.sub contDiff_fst))).contDiffAt) (by decide))

lemma phase_int (k : ℝ) (x : X) :
    (2*Real.pi)^4 • ift f.mask (k • x) =
      ∫ η in room (f.r+2), cis (k * (x ⬝ᵥ η)) * f.mask η := by
  rw [ift, Fintype.card_fin, smul_inv_smul₀ (by positivity)]
  rw [set_full (fun _ e => f.mask_s (right_ne_zero_of_mul e))]
  simp only [dotProduct_smul, smul_eq_mul, dotProduct_comm x, cis, Micro.cis,
    mul_comm Complex.I]

def link (k : ℝ) (x w y : X) :=
  f.send.bump (offset k x y) * f.recv.bump (offset k w y)

lemma cross_id (k : ℝ) (x w y : X) :
    cross f.r (f.send.lens k x) (f.recv.lens k w) y =
      (k^6 * f.link k x w y) • ((2*Real.pi)^4 • ift f.mask (k • (x-w))) := by
  rw [f.phase_int, ← integral_smul]
  simp only [cross, Window.lens, packet_cross]
  refine integral_congr_ae (.of_forall fun η => ?_)
  simp only [Window.amp, Window.template, Window.shape, launch, link, mask,
    f.common, Complex.real_smul, map_mul, Complex.conj_ofReal]
  push_cast
  ring

lemma rescale (g : X → ℝ) {s : ℝ} (hs : 0 < s) (x : X) :
    (∫ y, g (s • (x-y))) = (s^4)⁻¹ * ∫ y, g y := by
  rw [integral_sub_left_eq_self (fun y => g (s • y)), volume.integral_comp_smul,
    show Module.finrank ℝ X = 4 by simp [V], abs_of_pos (by positivity)]
  rfl

lemma overlap_integral {k : ℝ} (hk : 100 ≤ k)
    {x : X} (hx : x ∈ room 2) (w : X) :
    (∫ y in room 3, f.link k x w y) * (2*Real.pi)^4 =
      (k^2)⁻¹ * f.overlap (offset k x w) := by
  have kp : 0 < k := by rarith [hk]
  rw [set_full]
  · have e : f.link k x w = fun y =>
        f.send.bump (√k • (x-y)) * f.recv.bump (√k • (x-y) - offset k x w) := by
      simp only [offset, ← smul_sub, sub_sub_sub_cancel_left]
      rfl
    rw [e,rescale (fun v => f.send.bump v * f.recv.bump (v - offset k x w))
      (by positivity), show √k ^ 4 = k^2 from by rw [show 4=2*2 from rfl,
        pow_mul, Real.sq_sqrt kp.le], overlap, mul_assoc, mul_comm _ ((2*Real.pi)^4)]
  · intro y e
    have a := mem_closedBall_zero_iff.mp (f.prof.supp (left_ne_zero_of_mul e))
    rw [offset_norm] at a
    have u : 1 ≤ √k := Real.le_sqrt_of_sq_le (by rarith [hk])
    exact (dist_triangle y x 0).trans (by
      rw [dist_comm y]
      rarith [a,u*dist_nonneg (x := x) (y := y),mem_closedBall.mp hx])

omit f in
lemma row_c {r : ℝ} (w : Window r) (k : ℝ) (x : X) :
    ContinuousOn (w.lens k x) (box r) :=
  ((w.lens_cd k).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn

lemma kernel_id {k : ℝ} (hk : 100 ≤ k)
    {x : X} (hx : x ∈ room 2) (w : X) :
    pair (box f.r) (f.send.lens k x) (f.recv.lens k w) =
      k^4 * f.overlap (offset k x w) * (ift f.mask (k • (x-w))).re := by
  rw [cross_pair (row_c _ _ _) (row_c _ _ _)]
  simp only [cross_id, integral_smul_const, integral_const_mul]
  rw [smul_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [mul_assoc (k^6), f.overlap_integral hk hx, ← mul_assoc (k^6)]
  rw [show k^6 * (k^2)⁻¹ = k^4 by
    have : 0 < k := by rarith [hk]
    field_simp]

abbrev readout (k : ℝ) (z : X → ℝ) :=
  transf volume (f.recv.lens k) z

abbrev query (μ : Measure X) (k : ℝ) (z : X → ℝ) :=
  transf μ (f.send.lens k) z

def sample (k : ℝ) (z : X → ℝ) (x : X) :=
  pair (box f.r) (f.readout k z) (f.send.lens k x)

lemma sample_c (k : ℝ) {z : X → ℝ} (c : Continuous z) :
    ContinuousOn (f.sample k z) tray :=
  compact_cont tray_c (box_compact _)
    (((transf_c volume (f.recv.clear k) c).comp continuousOn_snd (fun _ h => h.2)).inner
      (f.send.clear k))

lemma kernel_off {k : ℝ} (hk : 100 ≤ k) (x : X)
    {w : X} (hw : w ∉ tray) :
    pair (box f.r) (f.send.lens k x) (f.recv.lens k w) = 0 := by
  refine integral_eq_zero_of_ae
    ((ae_restrict_mem (box_compact _).measurableSet).mono fun b hb => ?_)
  have z : f.recv.lens k w b = 0 := by
    by_contra z
    exact hw ((dist_triangle w b.1 0).trans (by
      rarith [active_room (f.recv.loc _ _ _ z) hk, mem_closedBall.mp hb.1]))
  simp [z]

lemma sample_eq {k : ℝ} (hk : 100 ≤ k) {z : X → ℝ} (c : Continuous z)
    {x : X} (hx : x ∈ room 2) :
    f.sample k z x = ∫ v, f.overlap ((√k)⁻¹ • v) *
      (z (x - k⁻¹ • v) * (ift f.mask v).re) := by
  have p : 0 < k := by rarith [hk]
  rw [sample, pair_symm, readout,
    adjoint volume (f.recv.clear _) c (row_c _ _ _), dish,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by
      rw [f.kernel_off hk x hw, mul_zero])]
  let g : X → ℝ := fun v => f.overlap ((√k)⁻¹ • v) *
    (z (x - k⁻¹ • v) * (ift f.mask v).re)
  have a : (√k)⁻¹ * k = √k := by field_simp; rw [Real.sq_sqrt p.le]
  calc
    _ = ∫ w, k^4 * g (k • (x-w)) := by
      apply integral_congr_ae
      refine .of_forall fun w => ?_
      dsimp only [g]
      rw [f.kernel_id hk hx, offset, inv_smul_smul₀ p.ne', sub_sub_cancel, smul_smul, a]
      ac_rfl
    _ = ∫ v, g v := by
      rw [integral_const_mul, rescale g p, mul_inv_cancel_left₀ (by positivity)]

lemma overlap_bdd : ∃ s, ∀ v, ‖f.overlap v‖ ≤ s :=
  (.of_support_subset_isCompact (room_compact _) f.overlap_s :
    HasCompactSupport f.overlap).exists_bound_of_continuous f.overlap_cd.continuous

lemma sample_error {k : ℝ} (hk : 100 ≤ k) (hk' : 2*C ≤ k)
    {z : X → ℝ} (h : Band C k z) {x} (hx : x ∈ room 2) :
    f.sample k z x - f.factor * z x =
    ∫ v, (f.overlap ((√k)⁻¹ • v) - f.factor) *
      (z (x - k⁻¹ • v) * (ift f.mask v).re) := by
  simp only [sub_mul]
  rw [integral_sub, f.sample_eq hk h.continuous hx, integral_const_mul,
    f.reproduce hk' h]
  · obtain ⟨d,e⟩ := f.overlap_bdd
    exact (f.rec_int h x).bdd_mul
      (f.overlap_cd.continuous.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun _ => e _)
  · exact (f.rec_int h x).const_mul _

variable [Zoom] {k P : Hy ℝ} {z : Hy (X → ℝ)}

lemma overlap_gain (hi : High k) (v : Hy X) :
    f.overlap ((√k)⁻¹ • v) - f.factor ≲[subp] brk v ^ 4 / k^2 := by
  by_cases h : Ev (‖(√k)⁻¹ • v‖ ≤ 1)
  · ugrow [h.mono f.overlap_near]
  obtain ⟨s,e⟩ := f.overlap_bdd
  have o : Ev (‖f.overlap ((√k)⁻¹ • v)‖ ≤ s) := .of_forall (by intro; exact e _)
  vgrow [o,ev_not.mpr h,hi.pos,show Ev (‖v‖ ≤ brk v) from
    .of_forall (by intro; exact norm_le_brk _)]

lemma sample_bound (hi : High k) (h : Ev (Band C k z))
    (v : ∀ x : Hy X, ‖z x‖ ≲[subp] P*k) {x : Hy X} (hx : Ev (x ∈ room 2)) :
    f.sample k z x - f.factor * z x ≲[subp] P/k := by
  let U : Hy (X → ℝ) := fun v => (f.overlap ((√k)⁻¹ • v) - f.factor) *
    (z (x - k⁻¹ • v) * (ift f.mask v).re)
  have e : Ev (f.sample k z x - f.factor * z x = ∫ y, U y) := by
    filter_upwards [hi.ge 100,hi.ge (2*C),h,hx] with i a b h hx
    exact f.sample_error a b h hx
  have a : (fun y => ‖ift f.mask y‖ * brk y ^ 4) ≲g[subp, L1 volume] 1 :=
    GBound.lof_integral (.of_forall ((f.mask_p.integrable_mass _).norm)) (by ugrow [])
  have b := (a.lscale (g := U) (s := P/k) (fun y => by
    have d : Ev (|(ift f.mask y).re| ≤ ‖ift f.mask y‖) :=
      .of_forall (by intro; exact Complex.abs_re_le_norm _)
    dsimp only [U]
    ugrow [f.overlap_gain hi y, v (x - k⁻¹ • y), hi.pos, d])).lintegral_real
  ugrow [e,b]

omit [Zoom] in
lemma adj_sample (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (k : ℝ) {z : X → ℝ} (c : Continuous z) :
    pair (box f.r) (f.readout k z) (f.query μ k z) - f.factor * mass μ z ^ 2 =
      ∫ x, z x * (f.sample k z x - f.factor * z x) ∂dish μ := by
  have e : ∀ x, z x * (f.sample k z x - f.factor * z x) =
      z x * f.sample k z x - f.factor * z x ^ 2 := by intro; ring
  simp only [e]
  rw [query, adjoint μ (f.send.clear k) c (transf_c volume (f.recv.clear k) c),
    integral_sub, integral_const_mul, mass_sq]
  · rfl
  · exact (c.continuousOn.mul (f.sample_c k c)).integrableOn_compact tray_c
  · exact ((c.continuousOn.pow _).integrableOn_compact tray_c).const_mul _

lemma recover [Early] [TorAPI] {m Q : Hy ℝ} {μ : Hy (Measure X)} {g : Hy Coeff}
    (hi : High k) (hg : GoodTor g) (hz : AtomBd g⁻¹ C k m z P) (p : Probe μ)
    (loss : P/k ≲[subp] Q)
    (bound : pair (box f.r) (f.readout k z) (f.query μ k z) ≲[subp] Q * mass μ z) :
    z ≲g[subp, L2 (dish μ)] Q := by
  have c := hz.band.mono Band.continuous
  have t := (p.l1 c).lscaleOn (· ∈ room 2) p.inside (s := P/k)
    (g := fun x => z x * (f.sample k z x - f.factor * z x))
    (fun _ hx => by ugrow [f.sample_bound hi hz.band (atom_sup hg f.cp hz) hx])
  have e : Ev (pair (box f.r) (f.readout k z) (f.query μ k z) - f.factor * mass μ z ^ 2 =
      ∫ x, z x * (f.sample k z x - f.factor * z x) ∂dish μ) := by
    filter_upwards [c,p.reg] with i c m
    exact f.adj_sample μ k c
  exact (p.l2 c).trans (by ugrow [loss,bound,e,t.lintegral_real,f.factor_pos])

end Frame

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.W
