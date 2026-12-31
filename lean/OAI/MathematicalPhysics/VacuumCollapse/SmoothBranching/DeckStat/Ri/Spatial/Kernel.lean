module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierEuclidean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.StatKernel
public import Mathlib.MeasureTheory.Function.Jacobian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Kernel estimates for the spatial change of variables

For Ri4.2 of *Smooth branching at fully visible vacuum singularities*:
the Egorov step for transporting covariance from a launch chart
to the observation disk, after restricting to the graph in the chart.
Here we work in a flexible cost budget b; linearly accumulated cost
over the launches is handled later. Frequency convention:
unscaled angular Fourier frequency ξ, normalized p=ξ/N.

* `Tight`: regularity and support of the symbol in p, freezing position.
* `Tight.wave`: the lattice kernel image/wave sum compared with the
  continuous inverse transform, by Poisson summation and rapid decay;
  `Dust` for rapid-in-N errors.
* `Reads`: a frequency-space operator's physical kernel agrees up to
  dust with `imageKernel` of symbol a (at position x and offset x-y).
  `reads_column` reduces to testing on modes. `Reads.bound` controls
  operator norm, using a Schur estimate from physical kernel bounds.
* `Warp`: change of coordinates near a fixed dilation. `Mark`: matrix of
  amplitudes (including cutoffs; chart footprints avoid the seams of
  the period cells).
* `Transfer`: transformation rule for covariance symbol, under which
  `compare` gains 1/N in operator norm in transforming operators.
  The gain comes from Taylor error in coordinate displacements.
* `Moves`: implementing the coordinate change followed by the matrix
  multiplication as a frequency-space operator P. Then if A and A' read
  a and its transform, `Moves.compare` gives PAP* - A' of size 1/N.
* `pullOp`: our concrete P between finite bands. L² bound `pull_ob`
  here; the remaining property of `Moves` (to implement the desired
  transformation of fields up to dust) can then be checked by
  `moves_column`, for suitable bands.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix KArith Ultra.Grow

open Ultra Stat Micro Filter Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "X" => V 3
local notation "N" => Freq.N
local notation "Γ" => Λ 3

theorem oneN [Freq] : Ev (1 ≤ N) := by
  fgrow [Freq.large, Freq.high.pos]

/-! ## Shortcuts for norm bounds -/

def Pay {E : Type*} [SeminormedAddCommGroup E] (b : Budget)
    (x : Hy E) (a : Hy ℝ) : Prop := ‖x‖ ≲[b] a

scoped notation:50 x:51 " ≲x[" b "] " y:51 => Pay b x y

namespace Pay

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {b : Budget} {x y : Hy E} {a c : Hy ℝ}

theorem of_le (h : Ev (‖x‖ ≤ a)) : x ≲x[b] a :=
  Budget.Bound.of_le (.of_forall (norm_nonneg _)) h

theorem cost (h : x ≲x[b] a) (le : a ≲[b] c) : x ≲x[b] c := Budget.Bound.trans h le

theorem via (h : Ev (‖x‖ ≤ c)) (le : c ≲[b] a) : x ≲x[b] a :=
  (of_le h).cost le

theorem bound (h : x ≲x[b] a) : ‖x‖ ≲[b] a := h

theorem free (h : Ev (x = 0)) : x ≲x[b] a :=
  via (h.mono fun h => by rw [h, norm_zero]) .zero

theorem cnst (x : E) : x ≲x[b] 1 := Budget.Bound.const _

theorem cong (h : y ≲x[b] a) (he : Ev (x = y)) : x ≲x[b] a :=
  via (he.mono fun h => by rw [h]) h

theorem plus (h : x ≲x[b] a) (g : y ≲x[b] a) : x+y ≲x[b] a :=
  via (.of_forall (norm_add_le ..)) (h.bound.add g.bound)

theorem sub (h : x ≲x[b] a) (g : y ≲x[b] a) : x-y ≲x[b] a :=
  via (.of_forall (norm_sub_le ..)) (h.bound.add g.bound)

theorem scale [NormedSpace ℝ E] (h : x ≲x[b] a) (r : Hy ℝ) :
    r • x ≲x[b] r*a :=
  via (.of_forall (norm_smul_le ..)) (Budget.Bound.mul (.abs .rfl) h)

theorem cl [NormedSpace ℝ E] [NormedSpace ℝ F] (h : x ≲x[b] a)
    {L : Hy (E →L[ℝ] F)} (hl : L ≲x[b] c) :
    L x ≲x[b] c*a :=
  via (.of_forall (L.le_opNorm x)) (hl.bound.mul h.bound)

theorem cl_const [NormedSpace ℝ E] [NormedSpace ℝ F]
    (h : x ≲x[b] a) (L : E →L[ℝ] F) : L x ≲x[b] a :=
  via (.of_forall (L.le_opNorm x)) ((Budget.Bound.const _).mul_left h)

theorem finite {ι : Type*} (s : Finset ι) {f : Hy (ι → E)}
    (h : ∀ i, f i ≲x[b] a) :
    ∑ i ∈ s, f i ≲x[b] a := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact free (.of_forall rfl)
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).plus ih

end Pay

theorem bound_finite {ι : Type*} (s : Finset ι) {b : Budget}
    {f : Hy (ι → ℝ)} {a : Hy ℝ} (h : ∀ i, f i ≲[b] a) :
    ∑ i ∈ s, f i ≲[b] a := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem segment_error {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : Budget} {x y : Hy E} {f : Hy (E → F)} {a : Hy ℝ} {L : Hy (E →L[ℝ] F)}
    (hd : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z))
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → fderiv ℝ f z - L ≲x[b] a) :
    f y - f x - L (y-x) ≲x[b] a * ‖y-x‖ := by
  obtain ⟨C, hC, _, hu⟩ := b.uniform (α := E) (fun z => z ∈ segment ℝ x y)
    (fun z => ‖fderiv ℝ f z - L‖) (fun _ => a) h
  refine Pay.via ?_ (((b.bound_one.mpr hC).mul_left (.abs (Budget.Bound.refl a))).mul .rfl)
  filter_upwards [hu, hd] with _ hu hd
  exact (convex_segment ..).norm_image_sub_le_of_norm_fderiv_le' hd
    (fun z hz => (le_abs_self _).trans (hu z hz)) (left_mem_segment ..) (right_mem_segment ..)

theorem segment_pay {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : Budget} {x y : Hy E} {f : Hy (E → F)} {a : Hy ℝ}
    (hd : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z))
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → fderiv ℝ f z ≲x[b] a) :
    f y - f x ≲x[b] a * ‖y-x‖ := by
  simpa using segment_error (L := 0) hd (a := a) (by simpa)

section
variable {b : Budget} {x y z : Hy ℝ}

theorem from_prod (h : x*y ≲[b] z) (hy : Ev (y ≠ 0)) :
    x ≲[b] z*y⁻¹ := by
  exact Budget.Bound.trans (.of_ev_eq (hy.mono fun h => (mul_inv_cancel_right₀ h _).symm))
    (h.mul .rfl)

theorem from_prod_one (h : x*y ≲[b] 1) (hy : Ev (y ≠ 0)) :
    x ≲[b] y⁻¹ := by simpa only [one_mul] using from_prod h hy

theorem inv_rev (h : x ≲[b] y) (hx : Ev (x ≠ 0)) :
    y⁻¹ ≲[b] x⁻¹ := by ugrow [h, hx]

theorem peel (h : x ≲[b] z*y⁻¹) (hy : Ev (y ≠ 0)) :
    x*y ≲[b] z :=
  (h.mul .rfl).trans (.of_ev_eq (hy.mono fun h => inv_mul_cancel_right₀ h _))

theorem bracket_top (x : Hy X) :
    brk x ≲[b] 1 + ‖x‖ := by
  apply Budget.Bound.trans (.of_le (.of_forall (brk_pos _).le)
      (.of_forall (brk_le _)))
  ugrow []

end

/-- A smooth amplitude compact in the budget. -/
structure Tight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Budget) (q : Hy (X → E)) : Prop where
  jet (x : Hy X) : AllJetAt b 1 q x
  small {x : Hy X} : Ev (q x ≠ 0) → ‖x‖ ≲[b] 1

section Regular
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Budget} {q : Hy (X → E)}

theorem Tight.cd (h : Tight b q) (k : ℕ) : Ev (ContDiff ℝ k q) := by
  simpa only [contDiff_iff_contDiffAt, ev_forall] using fun x => (h.jet x k).cd

theorem Tight.radius (h : Tight b q) :
    ∃ R : Hy ℝ, R ≲[b] 1 ∧ Ev (0 < R ∧ tsupport q ⊆ Metric.closedBall 0 R) := by
  obtain ⟨R, hb, hp, h⟩ := b.uniform (α := X) (fun x => q x ≠ 0)
    (fun x => ‖x‖) (fun _ => 1) (fun _ hx => h.small hx)
  refine ⟨R, b.bound_one.mpr hb, ?_⟩
  filter_upwards [hp, h] with _ hp h
  refine ⟨hp, closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall⟩
  simpa using h x hx

theorem Tight.compact (h : Tight b q) : Ev (HasCompactSupport q) :=
  let ⟨_, _, h⟩ := h.radius
  h.mono fun h => (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) h.2

theorem Tight.triangle {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Tight b q) (L : X →L[ℝ] E →L[ℝ] F) :
    Tight b (fun x => L x (q x)) := by
  refine ⟨fun x => ?_, fun hn => h.small
    (hn.mono fun hn he => hn (by rw [he, map_zero]))⟩
  by_cases hx : Ev (x ∈ tsupport q)
  · obtain ⟨R, hR, hs⟩ := h.radius
    have hx' : x ≲x[b] 1 := Pay.via ((hx.and hs).mono fun p =>
      mem_closedBall_zero_iff.mp (p.2.2 p.1)) hR
    simpa only [one_mul] using (AllJetAt.of_clm (L := L) (.const _)
      (hx'.cl_const L)).clm_apply (h.jet x)
  · exact AllJetAt.zero.congr ((ev_not.mpr hx).mono fun hx =>
      (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun _ h => by
        dsimp only; rw [h]; exact map_zero _)

end Regular

section Decay

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {b : Budget} {q : Hy (X → E)}

theorem Tight.rapid (h : Tight b q) (k : ℕ) (x : Hy X) :
    ‖ift q x‖ * brk x ^ k ≲[b] 1 := by
  obtain ⟨R, hR, hs⟩ := h.radius
  obtain ⟨B, hB, _, hu⟩ := jetAt_uniform b (fun _ => True) (fun _ => k) (fun _ => 1)
    (fun _ => q) (fun y => y) (fun y _ => h.jet y k)
  let d := Fintype.card (Fin 3)
  have h₂ : 2*R ≲[b] 1 := (Budget.Bound.const 2).mul_left hR
  have hd : (2*R)^d ≲[b] 1 := by simpa using h₂.pow d
  refine Budget.Bound.trans (.of_le (.of_forall <|
      mul_nonneg (norm_nonneg _) (pow_nonneg (brk_pos _).le _)) ?_)
    (((Budget.Bound.const ((1+(d:ℝ))^k)).mul_left hB).mul_left hd)
  filter_upwards [hs, hu, h.cd k] with i hs hu hc
  simpa only [one_smul] using norm_ift_decay (B := B) zero_lt_one hs.1.le hc hs.2
    (fun _ hl y => (norm_pds_le_jnorm (hu y trivial).1 hl).trans
      (by simpa using (hu y trivial).2)) x

theorem Tight.fast (h : Tight b q) (k : ℕ) (x : Hy X) :
    ift q x ≲x[b] (brk x ^ k)⁻¹ :=
  from_prod_one (h.rapid k x) (.of_forall (pow_pos (brk_pos _) _).ne')

theorem Tight.jet_fast (h : Tight b q) (k : ℕ) (x : Hy X) :
    fderiv ℝ (ift q) x ≲x[b] (brk x ^ k)⁻¹ := by
  refine Pay.via (.of_forall (norm_fderiv_le_sum_pd ..)) (bound_finite _ (fun i => ?_))
  let L : X →L[ℝ] ℂ := (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.proj i)
  exact ((h.triangle ((ContinuousLinearMap.lsmul ℝ ℂ).comp L)).fast k x).cong
    (((h.cd 0).and h.compact).mono fun p => congrFun (pd_ift p.1.continuous p.2 i) _)

theorem Tight.difference (h : Tight b q) (k : ℕ) (x y : Hy X) (r : Hy ℝ)
    (hn : Ev (r ≠ 0))
    (hr : ∀ z : Hy X, Ev (z ∈ segment ℝ x y) → r ≲[b] brk z) :
    ift q y - ift q x ≲x[b] (r ^ k)⁻¹ * ‖y-x‖ :=
  segment_pay
    (((h.cd 0).and h.compact).mono fun p z _ =>
      (contDiff_ift p.1.continuous p.2).differentiable (by decide) z)
    (fun z hz => (h.jet_fast k z).cost
      (inv_rev ((hr z hz).pow k) (hn.mono fun h => pow_ne_zero _ h)))

end Decay

/-! ## Negligible errors -/

section
variable [Freq]

def Dust {E : Type*} [SeminormedAddCommGroup E] (x : Hy E) :=
  Tiny ‖x‖

theorem tiny_of_decay {A : Hy ℝ} (h : ∀ k : ℕ, A * N^k ≲ₛ 1) : Tiny A := by
  by_contra hn
  have hh : 1 ≲[poly] A := not_not.mp hn
  obtain ⟨k, hk⟩ := pow_absorb Freq.large hh (hh.nz (.of_forall one_ne_zero))
  exact hk (by simpa only [mul_comm] using h k)

namespace Dust

variable {E : Type*} [SeminormedAddCommGroup E] {x y : Hy E}

theorem tiny (h : Dust x) : Tiny ‖x‖ := h

theorem free (h : Ev (x = 0)) : Dust x :=
  Tiny.of_zero (h.mono fun h => (congrArg norm h).trans (norm_zero))

theorem cong (h : Dust x) (he : Ev (y = x)) : Dust y :=
  h.tiny.of_eq (he.mono fun h => congrArg norm h.symm)

theorem add (h : Dust x) (g : Dust y) : Dust (x+y) :=
  (h.tiny.add g).of_bound (Pay.of_le (.of_forall (norm_add_le ..)))

theorem sub (h : Dust x) (g : Dust y) : Dust (x-y) :=
  (h.tiny.add g).of_bound (Pay.of_le (.of_forall (norm_sub_le ..)))

theorem scale [NormedSpace ℝ E] (h : Dust x) {a : Hy ℝ} (ha : a ≲[poly] 1) : Dust (a • x) :=
  (h.tiny.mul_left ha.abs).of_bound (Pay.of_le (.of_forall (norm_smul_le ..)))

theorem pay {b : Budget} (h : Dust x) {a : Hy ℝ} (ha : 1 ≲[poly] a) :
    x ≲x[b] a := by
  have hd : ‖x‖ ≺[poly] a := fun n => h (ha.trans n)
  exact b.of_bound hd.strict.bound

end Dust

def weight (k : Γ) : ℝ := brk (grid k)^4

omit [Freq] in
theorem w_pos (k : Γ) : 0 < weight k := pow_pos (brk_pos _) _

omit [Freq] in
theorem w_sum : Summable (fun k => (weight k)⁻¹) := by
  convert summable_brk_grid (n := 3) (s := -(4:ℝ)) (by norm_num) using 2 with k
  simp [Real.rpow_neg (brk_pos _).le, weight]

theorem dust_sum {E : Type*} [SeminormedAddCommGroup E] {f : Hy (Γ → E)} {g : Hy E}
    (hs : Ev (HasSum f g)) (h : ∀ k : Hy Γ, Tiny (‖f k‖ * weight k)) :
    Dust g := by
  obtain ⟨C, hC, hp, hu⟩ := poly.uniform_little (α := Γ) (fun _ => True)
    (fun k => ‖f k‖ * weight k) (fun _ => 1)
    (fun k _ => (h k).little)
  refine (Tiny.mul_right hC (.const (∑' k, (weight k)⁻¹))).of_bound (Pay.of_le ?_)
  filter_upwards [hu, hs] with i hu hs
  apply hs.norm_le_of_bounded (w_sum.hasSum.mul_left C)
  intro k
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (w_pos k)).mpr
    ((le_abs_self _).trans (by simpa only [abs_one, mul_one] using hu k trivial))

end

/-! ## Poisson approximation of a wave sum -/

def imageKernel {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℝ) (q : X → E) (x : X) :=
  n^3 • ift q (n • x)

def waveSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℝ) (S : Finset Γ) (q : X → E) (x : X) :=
  ∑ k ∈ S, osc k x • q (n⁻¹ • freq k)

private theorem wave_formula {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {n : ℝ} (hn : 0 < n) {S : Finset Γ} {q : X → E} (hq : ContDiff ℝ 4 q)
    (hc : HasCompactSupport q)
    (hs : ∀ k ∉ S, q (n⁻¹ • freq k) = 0)
    {r : ℝ} (hd : ∀ x, ‖imageKernel n q x‖ ≤ r * brk x ^ (-(4:ℝ))) (x) :
    HasSum (fun j => imageKernel n q (x + grid j)) (waveSum n S q x) := by
  let := FiniteDimensional.complete ℂ E
  let k := imageKernel n q
  have hk : Continuous k :=
    ((contDiff_ift hq.continuous hc).continuous.comp
      (continuous_id.const_smul n)).const_smul (n^3)
  have hf : ft k = fun ξ => q (n⁻¹ • ξ) := by
    funext ξ
    unfold k imageKernel
    rw [ft_real_smul, ft_comp_smul _ hn, ft_ift_of_compact (k := 4) hq hc (by decide),
      Fintype.card_fin, smul_inv_smul₀ (pow_pos hn _).ne']
  have he : periodSum k x = waveSum n S q x := by
    have ht : Summable (fun p => ft k (freq p)) := by
      rw [hf]
      exact (hasSum_sum_of_ne_finset_zero hs).summable
    have h := hasSum_ft_decay_vec hk (by norm_num) hd ht x
    rw [hf] at h
    exact h.unique (hasSum_sum_of_ne_finset_zero
      (fun p hp => by dsimp; rw [hs p hp, smul_zero]))
  rw [← he]
  exact (summable_grid_decay (by norm_num) hd x).hasSum

section
variable [Freq] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {b : Budget} {q : Hy (X → E)}

theorem Tight.image (h : Tight b q) (x : Hy X) (d : ℕ) :
    imageKernel N q x ≲x[b] N^3 * (brk (N • x) ^ d)⁻¹ :=
  (h.fast d (N • x)).scale _

private theorem scaled (x : Hy X) : brk x ≲[b] brk (N • x) := by
  refine Budget.Bound.of_le (.of_forall (brk_pos _).le) ?_
  filter_upwards [oneN] with i hn
  have hp := zero_lt_one.trans_le hn
  simpa [inv_smul_smul₀ hp.ne'] using brk_smul_le le_rfl
    (show |N⁻¹| ≤ 1 by rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hn) (N • x)

theorem Tight.identity [FiniteDimensional ℂ E] (h : Tight b q) {S : Hy (Finset Γ)}
    (hs : Ev (∀ k ∉ S, q (N⁻¹ • freq k) = 0)) :
    Ev (∀ x, HasSum (fun j => imageKernel N q (x + grid j)) (waveSum N S q x)) := by
  obtain ⟨C, _, _, hu⟩ := b.uniform (α := X) (fun _ => True)
    (fun x => ‖imageKernel N q x‖) (fun x => N^3 * (brk x ^ 4)⁻¹)
    (fun x _ => (h.image x 4).bound.trans (Budget.Bound.mul .rfl
      (inv_rev ((scaled x).pow _) (.of_forall (pow_pos (brk_pos _) _).ne'))))
  filter_upwards [hu, Freq.high.pos, h.cd 4, h.compact, hs] with i hu hn hc hs hh
  apply wave_formula hn hc hs hh (r := C*N^3)
  intro x
  have hp := brk_pos x
  rw [mul_assoc, Real.rpow_neg hp.le, Real.rpow_ofNat]
  simpa only [abs_norm, abs_of_pos (show 0 < N^3 * (brk x ^ 4)⁻¹ by positivity)] using hu x trivial

private theorem far {x : Hy X} {j : Hy Γ} (hx : Ev (‖x‖ ≤ 3/4)) (hj : Ev (j ≠ 0)) :
    brk (grid j) ≲ₛ brk (N • (x + grid j)) ∧ N ≲ₛ brk (N • (x + grid j)) := by
  have h₁ : brk (grid j) ≲ₛ ‖x + grid j‖ := by
    refine Budget.Bound.trans (.of_le (.of_forall (brk_pos _).le) ?_)
      ((Budget.Bound.const 16).mul_left .rfl)
    filter_upwards [hx, hj] with i hx hj
    refine (brk_le _).trans ?_
    have h := norm_sub_le (x + grid j) x
    rw [add_sub_cancel_left] at h
    rw [Fintype.card_fin, Nat.cast_ofNat]
    karith [hx, h, one_le_norm_grid hj]
  have h₂ : N * ‖x + grid j‖ ≲ₛ brk (N • (x + grid j)) := by
    refine Budget.Bound.of_abs_le (.of_forall ?_)
    intro
    rw [abs_mul, abs_norm, ← Real.norm_eq_abs, ← norm_smul]
    exact (norm_le_brk _).trans (le_abs_self _)
  have h₃ : 1 ≲ₛ brk (grid j) :=
    .of_le (.of_forall zero_le_one) (.of_forall (one_le_brk _))
  ugrow [Freq.large, h₁, h₂, h₃]

/-- Lattice sum versus continuous transform in the primary cell
(or partway towards its nearest translates). -/
theorem Tight.wave [FiniteDimensional ℂ E] (h : Tight b q)
    {S : Hy (Finset Γ)} (hs : Ev (∀ k ∉ S, q (N⁻¹ • freq k) = 0))
    (hb : b ≤ subpow) {x : Hy X} (hx : Ev (‖x‖ ≤ 3/4)) :
    Dust (waveSum N S q x - imageKernel N q x) := by
  apply dust_sum ((h.identity hs).mono fun hi => (hi x).sub (hasSum_ite_eq 0 _))
  intro j
  by_cases hj : Ev (j = 0)
  · exact Tiny.of_zero (hj.mono fun hj => by simp [hj])
  replace hj := ev_not.mpr hj
  have hz : Tiny (‖ift q (N • (x + grid j))‖ * weight j) := by
    obtain ⟨hf, hn⟩ := far hx hj
    apply tiny_of_decay
    intro k
    simp only [mul_assoc]
    refine Budget.Bound.trans (Budget.Bound.mul .rfl ((hf.pow 4).mul (hn.pow k))) ?_
    simp only [← pow_add]
    exact (h.rapid _ _).mono hb
  refine (hz.mul_left (Freq.tame.pow 3).1).of_eq ?_
  filter_upwards [hj, Freq.high.pos] with _ hj hn
  simp [hj, imageKernel, norm_smul, abs_of_pos hn, mul_assoc]

end

/-! ## Schur via diagonal shifts

We want an operator norm bound from pointwise physical kernel estimates
of the form K(x, x+z) ≤ c(z) on a cell. Average over z the operators
"translation by z followed by multiplication by K(·, ·+z)".
-/

namespace Sliding

open MeasureTheory
open scoped ComplexConjugate

variable {I J : Type} {A : FOp 3 I J} {S T : Finset Γ}

def cell := Metric.closedBall (0 : X) (1/2)

theorem cmp : IsCompact cell := isCompact_closedBall ..

variable [Fintype I]

def slide (A : FOp 3 I J) (z : X) :=
  vmulOp (fun x => physKernel A x (x+z)) ∘ₗ diagOp (fun k => osc k.1 z)

theorem slide_mat (h : Box (S ×ˢ univ) (T ×ˢ univ) A)
    (k j l i z) :
    mat (slide A z) (k, j) (l, i) =
      ∑ q ∈ S, osc (-q+l) z * mat A (k-l+q, j) (q, i) := by
  rw [slide, mat_comp_diagOp, mat_vmulOp]
  change analyze _ _ * _ = _
  rw [h.analyze_diag, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by rw [osc_add, conj_osc, mul_right_comm]

theorem recover_mat (h : Box (S ×ˢ univ) (T ×ˢ univ) A)
    (k j l i) :
    ∫ z in cell, mat (slide A z) (k, j) (l, i) = mat A (k, j) (l, i) := by
  have osc_cell (p : Γ) : ∫ z in cell, osc p z = unit p 0 := by
    rw [cell, (tper_osc p).integral_closedBall, ← analyze_at_zero, analyze_osc]
    exact integrable_tvol (continuous_osc _)
  simp only [slide_mat h]
  rw [integral_finsetSum]
  · simp only [integral_mul_const, osc_cell]
    rw [Finset.sum_eq_single l]
    · rw [neg_add_cancel, unit_self, sub_add_cancel, one_mul]
    · intro q _ hq
      rw [unit_of_ne (show (0 : Γ) ≠ -q+l by
        rw [Ne, eq_comm, add_comm, ← sub_eq_add_neg, sub_eq_zero]; exact Ne.symm hq), zero_mul]
    · intro hn
      rw [h.inp.mat_eq_zero _ (show (l, i) ∉ (S ×ˢ univ) from fun h => hn h.1), mul_zero]
  · exact fun _ _ => ((continuous_osc _).mul continuous_const).continuousOn.integrableOn_compact cmp

variable [Fintype J]

theorem bound (h : Box (S ×ˢ univ) (T ×ˢ univ) A)
    {c : X → ℝ} (hi : IntegrableOn c cell)
    (hc : ∀ z ∈ cell, ∀ x, ‖physKernel A x (x+z)‖ ≤ c z) :
    Bd 1 1 A (Fintype.card J * Fintype.card I * ∫ z in cell, c z) := by
  apply Bd.of_test ((h.boxed
    (S.finite_toSet.prod finite_univ) (T.finite_toSet.prod finite_univ)).byRows_all _)
  rw [← integral_const_mul]
  refine TestBd.of_integral (A := slide A) ?_ (hi.const_mul _) ?_ ?_
  · rintro ⟨k, j⟩ ⟨l, i⟩
    simp only [slide_mat h]
    exact (continuous_finsetSum _ fun _ _ => (continuous_osc _).mul continuous_const
      ).continuousOn.integrableOn_compact cmp
  · filter_upwards [ae_restrict_mem cmp.measurableSet] with z hz
    apply Bd.test
    have hc' : Continuous (fun x => physKernel A x (x+z)) := by
      refine continuous_matrix fun j i => ?_
      have u : Continuous (fun x : X => (x, x+z)) := by fun_prop
      simpa only [Function.comp_def] using (h.contDiff_physKernel j i (m := 0)).continuous.comp u
    exact ((bd_vmulOp hc' (fun y _ _ =>
      (Matrix.norm_entry_le_entrywise_sup_norm _).trans (hc z hz y))).comp
      (bd_diag_same (d := fun k : Γ × I => osc k.1 z) zero_le_one
        (fun _ => (norm_osc ..).le) _)).mono (mul_one _).le
  · rintro ⟨k, j⟩ ⟨l, i⟩
    exact (recover_mat h k j l i).symm

def density (n : ℝ) (z : X) := n^3 * (brk (n • z) ^ 4)⁻¹

theorem density_nonneg {n : ℝ} (hn : 0 ≤ n) (z) : 0 ≤ density n z :=
  mul_nonneg (pow_nonneg hn _) (inv_nonneg.mpr (pow_pos (brk_pos _) _).le)

def total : ℝ := ∫ z : X, brk z ^ (-(4:ℝ))

theorem density_integral {n : ℝ} (hn : 0 < n) :
    Integrable (density n) ∧ (∫ z, density n z) = total := by
  have : density n = fun z => n^Fintype.card (Fin 3) * brk (n • z) ^ (-(4:ℝ)) := by
    funext z; rw [density, Real.rpow_neg (brk_pos _).le, Real.rpow_ofNat, Fintype.card_fin]
  rw [this]
  exact ⟨integrable_brk_smul hn (by norm_num), integral_brk_smul hn _⟩

theorem density_bound (h : Box (S ×ˢ univ) (T ×ˢ univ) A)
    {n c} (hn : 0 < n) (hc : 0 ≤ c)
    (hk : ∀ z ∈ cell, ∀ x, ‖physKernel A x (x+z)‖ ≤ c * density n z) :
    Bd 1 1 A (Fintype.card J * Fintype.card I * total * c) := by
  obtain ⟨hi, e⟩ := density_integral hn
  apply (bound h (hi.const_mul c).integrableOn hk).mono
  rw [integral_const_mul, mul_assoc _ total, mul_comm total, ← e]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (.of_forall (density_nonneg hn.le))) hc) (by positivity)

end Sliding

abbrev Packed {I J : Type} (S T : Finset Γ) (A : FOp 3 I J) :=
  Box (S ×ˢ univ) (T ×ˢ univ) A

open Sliding in
theorem kernel_schur [Freq] {I J : Type} [Fintype I] [Fintype J]
    {S T : Hy (Finset Γ)} {A : Hy (FOp 3 I J)} {b : Budget} {a : Hy ℝ}
    (h : Ev (Packed S T A))
    (hk : ∀ x z : Hy X, Ev (‖z‖ ≤ 1/2) →
       physKernel A x (x+z) ≲x[b] a * density N z) :
    OBd b 1 1 A a := by
  obtain ⟨C, hC, hp, hu⟩ := b.uniform (α := X × X)
    (fun p => ‖p.2‖ ≤ 1/2)
    (fun p => ‖physKernel A p.1 (p.1+p.2)‖)
    (fun p => a * density N p.2)
    (fun p => hk p.1 p.2)
  have hb : Ev (Bd 1 1 A (Fintype.card J * Fintype.card I * total * (C * |a|))) := by
    filter_upwards [h, hp, hu, Freq.high.pos] with i h hp hu hn
    apply density_bound h hn (by positivity)
    intro z hz x
    simpa only [abs_norm, abs_mul, abs_of_nonneg (density_nonneg hn.le z), ← mul_assoc]
      using hu (x, z) (mem_closedBall_zero_iff.mp hz)
  exact (RBd.of_ball hb).trans ((Budget.Bound.const _).mul_left
    ((b.bound_one.mpr hC).mul_left (.abs .rfl)))

/-! ## Changing variables in the kernel -/

abbrev Block (I J : Type) := Matrix I J ℂ

section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem block_bilin : IsBoundedBilinearMap ℝ
    (fun p : Block I J × Block J K => p.1 * p.2) :=
  isBoundedBilinearMap_of_linear (mulLinearMap (l := I) (m := J) (n := K) (A := ℂ) ℝ)

def flipBy (U : Block I J) : Block J J →L[ℂ] Block I I :=
  LinearMap.toContinuousLinearMap {
    toFun Q := U * Q * Uᴴ
    map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := by intros; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
  }

theorem Pay.mm {b : Budget} {U : Hy (Block I J)} {W : Hy (Block J K)}
    {a c : Hy ℝ} (h : U ≲x[b] a) (g : W ≲x[b] c) :
    U * W ≲x[b] a*c := by
  obtain ⟨C, _, hm⟩ := (block_bilin (I := I) (J := J) (K := K)).bound
  exact Pay.via (.of_forall (hm U W)) (((Budget.Bound.const C).mul_left h).mul g)

theorem Pay.ctr {b : Budget} {U : Hy (Block I J)} {a : Hy ℝ} (h : U ≲x[b] a) :
    Uᴴ ≲x[b] a :=
  Pay.via (.of_forall (Matrix.norm_conjTranspose _).le) h

end

open MeasureTheory

theorem change_transpose {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Mat 3 3} (h : A.det ≠ 0) (f : X → E) :
    ∫ ξ, f ξ = ∫ ξ, |A.det| • f (Aᵀ *ᵥ ξ) := by
  let L : X →L[ℝ] X := LinearMap.toContinuousLinearMap (Matrix.toLin' Aᵀ)
  have hd : L.det = A.det := (LinearMap.det_toLin' Aᵀ).trans A.det_transpose
  have hb : Function.Bijective L :=
    (L.toLinearMap.equivOfDetNeZero (hd.trans_ne h)).bijective
  have := integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ (fun _ _ => L.hasFDerivAt.hasFDerivWithinAt) hb.1.injOn f
  rw [image_univ, hb.2.range_eq, setIntegral_univ, setIntegral_univ] at this
  rw [this, ← hd]
  rfl

theorem ift_transfer {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    {A : Mat 3 3} (h : A.det ≠ 0) (L : E →L[ℂ] F)
    {q : X → E} {q' : X → F} (hi : Integrable q)
    (he : ∀ ξ, |A.det| • q' (Aᵀ *ᵥ ξ) = L (q ξ)) (z) :
    ift q' z = L (ift q (A *ᵥ z)) := by
  rw [← ift_clm _ hi, ift, ift, change_transpose h]
  simp_rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    smul_comm |A.det|, he]

/-- Local coordinate map, here extended globally (near a positive dilation).
All estimates in budget `b` (which may depend on the launch). -/
structure Warp (b : Budget) (φ : Hy (X → X)) : Prop where
  jet (x : Hy X) : x ≲x[b] 1 → AllJetAt b 1 φ x
  angle : ∃ c : Hy ℝ, 1 ≲[b] c ∧ Ev (0 < c ∧ Differentiable ℝ φ ∧ ∀ x,
    ‖fderiv ℝ φ x - c • ContinuousLinearMap.id ℝ X‖ ≤ c/2)

/-- Row factor for transforming waves. Supported in the central cell
and off the wrap locus. -/
structure Mark {I J : Type} [Fintype I] [Fintype J]
    (b : Budget) (φ : Hy (X → X)) (M : Hy (X → Block I J)) : Prop where
  jet (x : Hy X) : AllJetAt b 1 M x
  spot : Ev (∀ x, M x ≠ 0 → ‖x‖ ≤ 1/8 ∧ ‖φ x‖ ≤ 1/4)

variable {b : Budget}

theorem span_sub {x y z : Hy X} (h : Ev (z ∈ segment ℝ x y)) :
    z-x ≲x[b] ‖y-x‖ :=
  .of_le (h.mono fun h => norm_sub_le_of_mem_segment h)

theorem span_pay {x y z : Hy X} (hx : x ≲x[b] 1) (hy : y ≲x[b] 1)
    (hz : Ev (z ∈ segment ℝ x y)) : z ≲x[b] 1 :=
  (((span_sub hz).cost (hy.sub hx).bound).plus hx).cong
    (.of_forall (sub_add_cancel ..).symm)

theorem chord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : Hy X} {f : Hy (X → E)}
    (h : ∀ z : Hy X, z ≲x[b] 1 → AllJetAt b 1 f z)
    (hx : x ≲x[b] 1) (hy : y ≲x[b] 1) :
    f y - f x ≲x[b] ‖y-x‖ :=
  (segment_pay (ev_forall.mpr fun z => ev_imp.mpr fun hz =>
    (h z (span_pay hx hy hz) 1).cd.mono fun h => h.differentiableAt (by decide))
    (fun z hz => (h z (span_pay hx hy hz)).fderiv.val)).cost (by simp only [one_mul]; exact .rfl)

variable {φ : Hy (X → X)}

theorem Warp.taylor (h : Warp b φ)
    {x y : Hy X} (hx : x ≲x[b] 1) (hy : y ≲x[b] 1) :
    (φ x-φ y)-fderiv ℝ φ x (x-y) ≲x[b] ‖x-y‖*‖x-y‖ := by
  obtain ⟨_, _, hd⟩ := h.angle
  refine segment_error (hd.mono fun h z _ => h.2.1 z) (fun z hz =>
    (chord (fun z hz => (h.jet z hz).fderiv) hx (span_pay hy hx hz)).cost ?_)
  exact Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (hz.mono fun hz => by
      rw [segment_symm] at hz
      exact (norm_sub_le_of_mem_segment hz).trans (norm_sub_rev ..).le)

/-- Quantitative nondegeneracy throughout interpolation between
coordinate displacement and its linearization. -/
private theorem lower {f : X → X} {c : ℝ} (hp : 0 < c)
    (hd : Differentiable ℝ f)
    (hc : ∀ x, ‖fderiv ℝ f x - c • ContinuousLinearMap.id ℝ X‖ ≤ c / 2)
    (x y : X) {z} (hz : z ∈ segment ℝ (fderiv ℝ f x (x-y)) (f x-f y)) :
    c * ‖x-y‖ ≤ 2 * ‖z‖ := by
  have h : z ∈ Metric.closedBall (c • (x-y)) (c/2 * ‖x-y‖) := by
    refine (convex_closedBall ..).segment_subset ?_ ?_ hz
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact (fderiv ℝ f x - c • ContinuousLinearMap.id ℝ X).le_of_opNorm_le (hc x) (x-y)
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le'
        (φ := c • ContinuousLinearMap.id ℝ X)
        (fun x _ => hd x) (fun x _ => hc x) (mem_univ y) (mem_univ x)
  rw [Metric.mem_closedBall] at h
  have ht := dist_triangle (0:X) z (c • (x-y))
  rw [dist_zero_left, dist_zero_left, norm_smul, Real.norm_of_nonneg hp.le] at ht
  karith [ht, h]

section
variable [Freq]

theorem Warp.spread (h : Warp b φ) (x y z : Hy X)
    (hz : Ev (z ∈ segment ℝ (N • fderiv ℝ φ x (x-y)) (N • (φ x-φ y)))) :
    brk (N • (x-y)) ≲[b] brk z := by
  obtain ⟨c, hc, hh⟩ := h.angle
  have ha : c*‖N • (x-y)‖ ≲[b] 2*‖z‖ := by
    refine Budget.Bound.of_le (hh.mono fun h => mul_nonneg h.1.le (norm_nonneg _)) ?_
    filter_upwards [hh, hz] with i hi hz
    let L := (N • (LinearMap.id : X →ₗ[ℝ] X)).toAffineMap
    obtain ⟨u, hu, he⟩ := Set.ext_iff.mp (image_segment ℝ L _ _) z |>.mpr hz
    change N • u = z at he
    rw [← he, norm_smul, norm_smul, mul_left_comm c, mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (lower hi.1 hi.2.1 hi.2.2 x y hu) (norm_nonneg _)
  refine (bracket_top _).trans (Budget.Bound.add
    (.of_le (.of_forall zero_le_one) (.of_forall (one_le_brk _))) ?_)
  exact Budget.Bound.trans (.of_ev_eq (.of_forall (one_mul _).symm))
    (((hc.mul .rfl).trans ha).trans ((Budget.Bound.const 2).mul_left
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_brk _)))))

open Sliding

theorem n_dist (z : Hy X) : ‖z‖ ≲[b] N⁻¹ * brk (N • z) := by
  refine Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_
  filter_upwards [Freq.high.pos] with i hi
  rw [le_inv_mul_iff₀ hi]
  exact (show N*‖z‖ = ‖N • z‖ by rw [norm_smul, Real.norm_of_nonneg hi.le]).le.trans
    (norm_le_brk _)

theorem Warp.image_error (h : Warp b φ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q : Hy (X → E)} (hq : Tight b q)
    {x y : Hy X} (hx : x ≲x[b] 1) (hy : y ≲x[b] 1) :
    imageKernel N q (φ x-φ y) - imageKernel N q (fderiv ℝ φ x (x-y))
      ≲x[b] N⁻¹ * density N (x-y) := by
  let u : Hy X := N • fderiv ℝ φ x (x-y)
  let v : Hy X := N • (φ x-φ y)
  let r : Hy ℝ := brk (N • (x-y))
  have hr : Ev (r ≠ 0) := .of_forall (brk_pos _).ne'
  have hd := hq.difference 6 u v r hr (h.spread x y)
  have hd' : v-u ≲x[b] N * ((N⁻¹*r) * (N⁻¹*r)) := by
    simp only [v, u, ← smul_sub]
    exact ((h.taylor hx hy).cost ((n_dist _).mul (n_dist _))).scale N
  simp only [imageKernel, ← smul_sub]
  refine ((hd.cost (Budget.Bound.mul .rfl hd'.bound)).scale _).cost (.of_ev_eq ?_)
  filter_upwards [Freq.high.pos, hr] with i hn hr
  change N^3 * ((r^6)⁻¹ * (N * ((N⁻¹*r) * (N⁻¹*r)))) = N⁻¹ * (N^3 * (r^4)⁻¹)
  field_simp

variable {I J : Type} [Fintype I] [Fintype J]
  {M : Hy (X → Block I J)} {q : Hy (X → Block J J)} {x y : Hy X}

/-- Principal-order spatial change for a covariance at a pair of points. -/
theorem Warp.pair_error (h : Warp b φ) (hm : Mark b φ M) (hq : Tight b q)
    (hx : x ≲x[b] 1) (hy : y ≲x[b] 1) :
    M x * imageKernel N q (φ x-φ y) * (M y)ᴴ -
    M x * imageKernel N q (fderiv ℝ φ x (x-y)) * (M x)ᴴ
      ≲x[b] N⁻¹ * density N (x-y) := by
  let u : Hy X := fderiv ℝ φ x (x-y)
  let r : Hy ℝ := brk (N • (x-y))
  have hr : Ev (r ≠ 0) := .of_forall (brk_pos _).ne'
  have mx : M x ≲x[b] 1 := (hm.jet x).val
  have my : M y ≲x[b] 1 := (hm.jet y).val
  have md : M y-M x ≲x[b] N⁻¹ * r :=
    (chord (fun z _ => hm.jet z) hx hy).cost (Budget.Bound.trans
      (.of_ev_eq (.of_forall (norm_sub_rev ..))) (n_dist _))
  have h₁ := (mx.mm (h.image_error hq hx hy)).mm my.ctr
  have hi : imageKernel N q u ≲x[b] N^3 * (r^5)⁻¹ :=
    (hq.image u 5).cost (Budget.Bound.mul .rfl (inv_rev
      ((h.spread x y _ (.of_forall (left_mem_segment ..))).pow 5)
      (hr.mono fun h => pow_ne_zero _ h)))
  have h₂ := (mx.mm hi).mm md.ctr
  simp only [one_mul, mul_one] at h₁ h₂
  have e : Ev (N^3 * (r^5)⁻¹ * (N⁻¹*r) = N⁻¹ * (N^3 * (r^4)⁻¹)) :=
    hr.mono fun h => by field_simp
  refine (h₁.plus (h₂.cost (.of_ev_eq e))).cong (.of_forall ?_)
  intro i
  dsimp only [u]
  rw [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub]
  abel

def Transfer (φ : X → X) (M : X → Block I J) (x : X)
    (q : X → Block J J) (q' : X → Block I I) :=
  (jacmat φ x).det ≠ 0 ∧
    ∀ ξ, |(jacmat φ x).det| • q' ((jacmat φ x)ᵀ *ᵥ ξ) =
      M x * q ξ * (M x)ᴴ

theorem image_transfer (hq : Tight b q) {q' : Hy (X → Block I I)}
    (he : Ev (Transfer φ M x q q')) (z : Hy X) :
    Ev (imageKernel N q' z = M x * imageKernel N q (fderiv ℝ φ x z) * (M x)ᴴ) := by
  filter_upwards [he, hq.cd 0, hq.compact] with i he hd hs
  rw [imageKernel, imageKernel,
    ift_transfer he.1 (flipBy (M x)) (hd.continuous.integrable_of_hasCompactSupport hs) he.2,
    jacmat_mulVec, map_smul, Matrix.mul_smul, Matrix.smul_mul]
  rfl

end

section
variable [Freq]
open Sliding

omit [Freq] in
theorem exists_center (x : X) : ∃ j, ‖x + grid j‖ ≤ 1/2 := by
  obtain ⟨u, hu⟩ := exists_closedBall_eq_Icc (0:X)
  obtain ⟨j, hj⟩ := exists_grid_Icc u x
  exact ⟨j, mem_closedBall_zero_iff.mp (hu.symm ▸ hj)⟩

theorem kernel_center {I J : Type} [Fintype I] [Fintype J]
    {S T : Hy (Finset Γ)} {A : Hy (FOp 3 I J)} {a : Hy ℝ}
    (h : Ev (Packed S T A))
    (hk : ∀ x y : Hy X, Ev (‖x‖ ≤ 1/2) → Ev (‖x-y‖ ≤ 1/2) →
      physKernel A x y ≲x[b] a * density N (x-y)) :
    OBd b 1 1 A a := by
  apply kernel_schur h
  intro x z hz
  obtain ⟨j, hj⟩ := ev_exists.mp (Ev.of_forall (exists_center x))
  have hlen : Ev (‖x+grid j-(x+z+grid j)‖ ≤ 1/2) := hz.mono fun hz => by simpa using hz
  have hm := hk _ _ hj hlen
  have e : Ev (physKernel A x (x+z) = physKernel A (x+grid j) (x+z+grid j)) :=
    .of_forall ((physKernel_tper_right _ _ _ _).trans
      (physKernel_tper_left _ _ _ _)).symm
  simpa [density, brk_neg] using hm.cong e

theorem density_ok {z : Hy X} (hz : Ev (‖z‖ ≤ 1/2)) :
    1 ≲[poly] density N z := by
  have hz' : z ≲x[poly] 1 := Pay.via hz (.const _)
  have h : brk (N • z) ≲[poly] 1 :=
    (bracket_top _).trans (.add .rfl
      ((hz'.scale N).bound.trans (Freq.tame.1.mul_right .rfl)))
  have hinv : 1 ≲[poly] (brk (N • z) ^ 4)⁻¹ := by
    simpa only [one_pow, inv_one] using inv_rev (h.pow 4)
      (.of_forall (pow_pos (brk_pos _) _).ne')
  exact Budget.Bound.trans (.of_ev_eq (.of_forall (one_mul 1).symm))
    ((Freq.tame.pow 3).2.mul hinv)

variable {I J : Type} [Fintype I] [Fintype J]

abbrev Flavor (I : Type) := X → X → Block I I

/-- Physical-space kernel approximates left quantization. -/
structure Reads (b : Budget) (A : Hy (FOp 3 I I)) (a : Hy (Flavor I)) : Prop where
  tight (x : Hy X) : Tight b (a x)
  err (x y : Hy X) : Ev (‖x-y‖ ≤ 1/2) →
    Dust (physKernel A x y - imageKernel N (a x) (x-y))

theorem Reads.bound {S T : Hy (Finset Γ)} {A : Hy (FOp 3 I I)} {a}
    (h : Reads b A a) (ha : Ev (Packed S T A)) :
    OBd b 1 1 A 1 := by
  apply kernel_center ha
  intro x y _ hd
  simpa only [sub_add_cancel, one_mul] using
    ((h.err x y hd).pay (b := b) (density_ok hd)).plus ((h.tight x).image (x-y) 4)

/-- The kernel of a transformed operator evaluated as if multiplying
by M after composition with φ, up to negligible errors. -/
def Direct (φ : Hy (X → X)) (M : Hy (X → Block I J))
    (A : Hy (FOp 3 J J)) (B : Hy (FOp 3 I I)) :=
  ∀ x y : Hy X, Ev (‖x‖ ≤ 1/2) → Ev (‖x-y‖ ≤ 1/2) →
    Dust (physKernel B x y - M x * physKernel A (φ x) (φ y) * (M y)ᴴ)

/-- Egorov estimate for transforming covariances. -/
theorem compare {S T : Hy (Finset Γ)}
    {M : Hy (X → Block I J)} (h : Warp b φ) (hm : Mark b φ M)
    {A : Hy (FOp 3 J J)} {B A' : Hy (FOp 3 I I)}
    {a a'}
    (ha : Reads b A a) (ha' : Reads b A' a')
    (he : ∀ x : Hy X, Ev (‖x‖ ≤ 1/2) → Ev (Transfer φ M x (a (φ x)) (a' x)))
    (hd : Direct φ M A B)
    (hp : Ev (Packed S T (B-A'))) :
    OBd b 1 1 (B-A') (N⁻¹) := by
  apply kernel_center hp
  intro x y hx hz
  have px : x ≲x[b] 1 := Pay.via hx (.const _)
  have py : y ≲x[b] 1 := (px.sub (Pay.via hz (.const _))).cong
    (.of_forall (sub_sub_cancel ..).symm)
  have hq := ha.tight (φ x)
  have ht := h.pair_error hm hq px py
  have et := image_transfer hq (he x hx) (x-y)
  let c : Hy ℝ := N⁻¹ * density N (x-y)
  have hc : 1 ≲[poly] c :=
    Budget.Bound.trans (.of_ev_eq (.of_forall (one_mul 1).symm))
      (Freq.tame.inv.2.mul (density_ok hz))
  have m : M x * (physKernel A (φ x) (φ y) -
      imageKernel N (a (φ x)) (φ x-φ y)) * (M y)ᴴ ≲x[b] c := by
    by_cases hw : Ev (‖φ x-φ y‖ ≤ 1/2)
    · simpa only [one_mul, mul_one] using
        ((show M x ≲x[b] 1 from (hm.jet x).val).mm
          ((ha.err _ _ hw).pay hc)).mm
          (show M y ≲x[b] 1 from (hm.jet y).val).ctr
    · apply Pay.free
      filter_upwards [ev_not.mpr hw, hm.spot] with _ hw hs
      by_cases hx : M x = 0
      · rw [hx, Matrix.zero_mul, Matrix.zero_mul]
      by_cases hy : M y = 0
      · rw [hy, Matrix.conjTranspose_zero, Matrix.mul_zero]
      exact False.elim (hw ((norm_sub_le ..).trans
        ((add_le_add (hs x hx).2 (hs y hy).2).trans (by norm_num))))
  refine (((((hd x y hx hz).pay hc).plus m).plus ht).sub
    ((ha'.err x y hz).pay hc)).cong ?_
  filter_upwards [et] with i et
  have e : physKernel (B-A') x y = physKernel B x y - physKernel A' x y :=
    (physKernelL x y).map_sub ..
  rw [e, et, Matrix.mul_sub, Matrix.sub_mul]
  abel

end

section
variable [Freq]

/-! ## Column tests -/

def Count {ι : Hy Type} (s : [UIdx] → Finset ι) :=
  Nat.cast s.card ≲[poly] 1

omit [Freq] in
theorem pi_norm_sum {I E : Type} [Fintype I] [SeminormedAddCommGroup E] (x : I → E) :
    ‖x‖ ≤ ∑ i, ‖x i‖ :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
    (fun i => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i))

namespace Dust

variable {E : Type} [SeminormedAddCommGroup E]

theorem finite {ι : Type*} (s : Finset ι) {f : Hy (ι → E)}
    (h : ∀ i, Dust (f i)) : Dust (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact free (.of_forall rfl)
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem total {ι : Hy Type} [∀ [UIdx], Nonempty ι]
    {s : [UIdx] → Finset ι} {f : [UIdx] → ι → E}
    (hs : Count s) (h : ∀ i : ([UIdx] → ι), Ev (i ∈ s) → Dust (f i)) :
    Dust (∑ i ∈ s, f i) := by
  obtain ⟨C, hC, _, hu⟩ := poly.uniform_little
    (fun i => i ∈ s) (fun i => ‖f i‖) (fun _ => 1)
    (fun i hi => (h i hi).tiny.little)
  refine (Tiny.mul_left hC hs).of_bound (Pay.of_le ?_)
  filter_upwards [hu] with i hi
  rw [← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ (by simpa using hi))

theorem pi {I : Type} [Fintype I] {x : Hy (I → E)}
    (h : ∀ i, Dust (x i)) : Dust x := by
  have ht : Dust (∑ i, ‖x i‖) := finite _ (by simpa [Dust] using h)
  exact ht.tiny.of_bound (Pay.of_le
    (.of_forall ((pi_norm_sum x).trans (le_abs_self _))))

theorem coord {I : Type} [Fintype I] {x : Hy (I → E)}
    (h : Dust x) (i : Hy I) : Dust (x i) :=
  h.tiny.of_bound (Pay.of_le (.of_forall (norm_le_pi_norm _ _)))

theorem cscale [NormedSpace ℂ E] {x : Hy E} {z : Hy ℂ}
    (h : Dust x) (hz : z ≲x[poly] 1) : Dust (z • x) :=
  (h.tiny.mul_left hz).of_bound (Pay.of_le (.of_forall (norm_smul_le ..)))

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem block {A : Hy (Block I J)} (h : ∀ i j, Dust (A i j)) : Dust A :=
  pi (x := fun i => A i) fun i => pi (h i)

theorem ctr {A : Hy (Block I J)} (h : Dust A) : Dust Aᴴ := by
  simpa only [Dust, Matrix.norm_conjTranspose] using h

theorem mm {A : Hy (Block I J)} {B : Hy (Block J K)}
    (h : Dust B) (ha : A ≲x[poly] 1) : Dust (A * B) :=
  (h.tiny.mul_left ha).of_bound (Pay.mm (Pay.of_le (.of_forall le_rfl)) (Pay.of_le (.of_forall le_rfl)))

end Dust

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {S T U : Hy (Finset Γ)}

open scoped ComplexConjugate

theorem reads_column {A : Hy (FOp 3 I I)} {a : Hy (Flavor I)}
    (hb : b ≤ subpow) (hs : Count S)
    (ha : Ev (InSupp (S ×ˢ univ) A))
    (hq : ∀ x : Hy X, Tight b (a x))
    (hf : Ev (∀ x k, k ∉ S → a x (N⁻¹ • freq k) = 0))
    (hd : ∀ x : Hy X, ∀ k : Hy Γ, Ev (k ∈ S) → ∀ i j : I,
      Dust (vsynth (A (unit (k, j))) x i - osc k x * a x (N⁻¹ • freq k) i j)) :
    Reads b A a := by
  refine ⟨hq, fun x y hz => ?_⟩
  have hw := (hq x).wave (hf.mono fun h => h x) hb
    (hz.mono fun h => h.trans (by norm_num))
  suffices hv : Dust (physKernel A x y - waveSum N S (a x) (x-y)) by
    simpa only [sub_add_sub_cancel] using hv.add hw
  refine Dust.block fun i j => ?_
  let f : Hy (Γ → ℂ) := fun k =>
    osc (-k) y • (vsynth (A (unit (k, j))) x i - osc k x * a x (N⁻¹ • freq k) i j)
  refine (Dust.total (f := f) hs (fun k hk => (hd x k hk i j).cscale
    (Pay.of_le (.of_forall (norm_osc ..).le)))).cong ?_
  filter_upwards [ha] with _ ha
  rw [Matrix.sub_apply, ha.physKernel_col, waveSum, Matrix.sum_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    dsimp only [f]
    rw [Matrix.smul_apply, smul_eq_mul, sub_eq_add_neg x, osc_at_add, osc_at_neg,
      mul_comm (osc k x), conj_osc, mul_assoc, smul_eq_mul, mul_sub]

abbrev InBand (S : Finset Γ) (v : FSeq 3 I) := Supported (S ×ˢ univ) v

/-- Implementation up to negligible sup errors. -/
structure Moves (b : Budget) (φ : Hy (X → X)) (M : Hy (X → Block I J)) (S T : Hy (Finset Γ))
    (P : Hy (FOp 3 J I)) : Prop where
  pack : Ev (Packed S T P)
  op : OBd b 1 1 P 1
  synth {x : Hy X} {v : Hy (FSeq 3 J)} : Ev (‖x‖ ≤ 3/4) →
    Ev (InBand S v) → OBall poly 1 v 1 →
    Dust (vsynth (P v) x - M x *ᵥ vsynth v (φ x))

omit [Freq] in
theorem adj_ob {I' J' : Hy Type} {P : [UIdx] → Op I' J'} {a : Hy ℝ}
    (h : OBd b 1 1 P a) : OBd b 1 1 (adj P) a :=
  let ⟨c, hp, hc⟩ := h
  ⟨_, hp.mono fun h => show Bd 1 1 (adj P) c by simpa using h.adj, hc⟩

theorem Count.rad (h : Count S) : Real.sqrt S.card ≲[poly] 1 := by
  unfold Count at h
  ugrow [h]

omit [Freq] in
theorem packed_boxed {A : FOp 3 I J} {s t} (h : Packed s t A) : Boxed A :=
  h.boxed (s.finite_toSet.prod finite_univ) (t.finite_toSet.prod finite_univ)

namespace Moves

variable {M : Hy (X → Block I J)} {P : Hy (FOp 3 J I)}

theorem kernel (h : Moves b φ M S T P)
    {B : Hy (FOp 3 K J)} (hp : Ev (Packed U S B)) (ho : OBd poly 1 1 B 1)
    (hu : Count U) {x : Hy X} (hx : Ev (‖x‖ ≤ 3/4)) (y : Hy X) :
    Dust (physKernel (P ∘ₗ B) x y - M x * physKernel B (φ x) y) := by
  refine Dust.block fun i k => ?_
  have hv : OBall poly 1 (evalTest U y k) 1 :=
    (RBall.of_ball (.of_forall (ball_evalTest ..))).trans hu.rad
  refine ((h.synth hx (hp.mono fun h => h.out.write _) (ho.ap_one hv)).coord i).cong ?_
  filter_upwards [hp] with _ hp
  simp only [Matrix.sub_apply, Pi.sub_apply, Matrix.mul_apply, physKernel_eval,
    LinearMap.comp_apply, hp.inp.apply_evalTest]
  rfl

theorem right (h : Moves b φ M S T P)
    {B : Hy (FOp 3 J K)} (hp : Ev (Packed S U B)) (ho : OBd poly 1 1 B 1)
    (hu : Count U) (x : Hy X) {y : Hy X} (hy : Ev (‖y‖ ≤ 3/4)) :
    Dust (physKernel (B ∘ₗ adj P) x y - physKernel B x (φ y) * (M y)ᴴ) := by
  refine (h.kernel (hp.mono fun h => h.adjoint) (adj_ob ho) hu hy x).ctr.cong ?_
  filter_upwards [hp, h.pack] with _ hp ht
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hp.physKernel_adj,
    Matrix.conjTranspose_conjTranspose, ← (ht.comp hp.adjoint).physKernel_adj,
    (packed_boxed hp.adjoint).adj_comp, (packed_boxed hp).adj_adj]

theorem direct (h : Moves b φ M S T P) (hb : b ≤ poly)
    (hm : Mark b φ M) (hs : Count S) (ht : Count T)
    {A : Hy (FOp 3 J J)} (hp : Ev (Packed S S A)) (ho : OBd poly 1 1 A 1) :
    Direct φ M A (P ∘ₗ A ∘ₗ adj P) := by
  intro x y hx hd
  have hdr : Dust (M x * (physKernel (A ∘ₗ adj P) (φ x) y -
      physKernel A (φ x) (φ y) * (M y)ᴴ)) := by
    by_cases hz : Ev (M x = 0)
    · exact .free (hz.mono fun hz => by rw [hz, Matrix.zero_mul])
    have hy : Ev (‖y‖ ≤ 3/4) := by
      filter_upwards [ev_not.mpr hz, hm.spot, hd] with _ hz hs hd
      simpa only [sub_sub_cancel] using ((norm_sub_le x (x-y)).trans
        ((add_le_add (hs _ hz).1 hd).trans (by norm_num)) : ‖x-(x-y)‖ ≤ 3/4)
    exact (h.right hp ho hs (φ x) hy).mm ((hm.jet x).val.mono hb)
  have hp' : Ev (Packed T S (A ∘ₗ adj P)) :=
    (hp.and h.pack).mono fun p => p.1.comp p.2.adjoint
  have ho' : OBd poly 1 1 (A ∘ₗ adj P) 1 := by
    simpa only [mul_one] using ho.comp (adj_ob (h.op.mono hb))
  simpa only [Matrix.mul_sub, Matrix.mul_assoc, sub_add_sub_cancel] using
    (h.kernel hp' ho' ht (hx.mono fun hx => hx.trans (by norm_num)) y).add hdr

theorem compare (h : Moves b φ M S T P) (hb : b ≤ poly)
    (hw : Warp b φ) (hm : Mark b φ M) (hs : Count S) (ht : Count T)
    {A : Hy (FOp 3 J J)} {A' : Hy (FOp 3 I I)} {a a'}
    (hp : Ev (Packed S S A)) (hp' : Ev (Packed T T A'))
    (ha : Reads b A a) (ha' : Reads b A' a')
    (he : ∀ x : Hy X, Ev (‖x‖ ≤ 1/2) → Ev (Transfer φ M x (a (φ x)) (a' x))) :
    OBd b 1 1 (P ∘ₗ A ∘ₗ adj P - A') N⁻¹ := by
  apply Spatial.compare (S := T) (T := T) hw hm ha ha' he
    (h.direct hb hm hs ht hp ((ha.bound hp).mono hb))
  filter_upwards [h.pack, hp, hp'] with _ h hp hp'
  exact (h.comp (hp.comp h.adjoint)).sub hp'

end Moves

omit [Freq] in
theorem decompose {s : Finset Γ} {v : FSeq 3 J} (hv : InBand s v) :
    ∑ k ∈ s, ∑ j, v (k, j) • unit (k, j) = v := by
  rw [← Finset.sum_product']
  have h : Supported (↑(s ×ˢ (Finset.univ : Finset J))) v := by simpa using hv
  rw [← Finset.sum_attach]
  exact h.sum_unit

omit [Freq] [Fintype I] in
theorem wave_unit (A : Block I J) (k : Γ) (j : J) (x : X) :
    A *ᵥ vsynth (unit (k, j)) x = osc k x • A.col j := by
  funext i
  simp only [Matrix.mulVec, dotProduct, vsynth_apply, pr_unit, map_smul, synth_unit,
    Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single j]
  · rw [unit_self, one_mul, mul_comm]
    rfl
  · intro _ hn; rw [unit_of_ne hn, zero_mul, mul_zero]

theorem moves_column {M : Hy (X → Block I J)} {P : Hy (FOp 3 J I)}
    (hp : Ev (Packed S T P)) (ho : OBd b 1 1 P 1) (hs : Count S)
    (hd : ∀ x : Hy X, Ev (‖x‖ ≤ 3/4) → ∀ k : Hy Γ, Ev (k ∈ S) → ∀ j : J,
      Dust (vsynth (P (unit (k, j))) x - osc k (φ x) • (M x).col j)) :
    Moves b φ M S T P := by
  refine ⟨hp, ho, fun {x v} hx hv hu => ?_⟩
  have hc (k : Hy Γ) (j : J) : v (k, j) ≲x[poly] 1 := by
    simpa only [Pay, Wt.one_apply, one_mul] using hu.coord (k, j)
  let f : Hy (Γ → J → I → ℂ) := fun k j => v (k, j) •
    (vsynth (P (unit (k, j))) x - osc k (φ x) • (M x).col j)
  refine (Dust.total (f := fun k => ∑ j, f k j) hs (fun k hk =>
    Dust.finite (f := f k) _ (fun j => (hd x hx k hk j).cscale (hc k j)))).cong ?_
  filter_upwards [hv] with _ hv
  rw [← decompose hv]
  simp only [f, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec_sum,
    Matrix.mulVec_smul, wave_unit, smul_sub, Finset.sum_sub_distrib]

end

/-! ## Quantitative Jacobians -/

theorem prod_finite {ι : Type*} (s : Finset ι) {f : Hy (ι → ℝ)}
    (h : ∀ i, f i ≲[b] 1) : ∏ i ∈ s, f i ≲[b] 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact .rfl
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul_left ih

theorem Pay.det {m : Type} [Fintype m] [DecidableEq m] {A : Hy (Matrix m m ℝ)}
    (h : A ≲x[b] 1) : A.det ≲[b] 1 := by
  simp only [Matrix.det_apply']
  refine bound_finite _ (fun σ => (Budget.Bound.const _).mul_left (prod_finite _ fun i => ?_))
  exact Budget.Bound.trans (.of_abs_le (.of_forall
    ((Matrix.norm_entry_le_entrywise_sup_norm A).trans (le_abs_self _)))) h

theorem Pay.of_mat {m n} {A : Hy (Mat m n)} {a : Hy ℝ}
    (h : matCL m n A ≲x[b] a) : A ≲x[b] a :=
  (h.cl_const (matCL m n).symm.toContinuousLinearMap).cong
    (.of_forall ((matCL m n).symm_apply_apply A).symm)

namespace Warp

theorem clean (h : Warp b φ) : Ev (Differentiable ℝ φ ∧ Function.Injective φ) :=
  let ⟨_, _, hd⟩ := h.angle
  hd.mono fun h => ⟨h.2.1, fun x y he => by
    have hl := lower h.1 h.2.1 h.2.2 x y (right_mem_segment ..)
    by_contra hn
    rw [he, sub_self, norm_zero, mul_zero] at hl
    exact (mul_pos h.1 (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).not_ge hl⟩

theorem jac_small (h : Warp b φ) {x : Hy X} (hx : x ≲x[b] 1) :
    jacmat φ x ≲x[b] 1 := by
  apply Pay.of_mat
  simp only [matCL_jacmat]
  exact (h.jet x hx).fderiv.val

private theorem regular {f : X → X} {c : ℝ} (hp : 0 < c)
    (hd : Differentiable ℝ f)
    (hc : ∀ x, ‖fderiv ℝ f x - c • ContinuousLinearMap.id ℝ X‖ ≤ c/2)
    (x : X) :
    IsUnit (jacmat f x).det ∧ ‖matCL 3 3 (jacmat f x)⁻¹‖ ≤ c⁻¹ * 2 := by
  have h (z : X) : ‖z‖ ≤ c⁻¹ * 2 * ‖jacmat f x *ᵥ z‖ := by
    rw [mul_assoc, le_inv_mul_iff₀ hp, jacmat_mulVec]
    simpa only [sub_sub_cancel] using lower hp hd hc x (x-z) (left_mem_segment ..)
  have hu : IsUnit (jacmat f x).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro y z he
    simpa [Matrix.mulVec_sub, he, sub_eq_zero] using h (y-z)
  refine ⟨hu, ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)⟩
  have hl := h ((jacmat f x)⁻¹ *ᵥ y)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at hl
  exact hl

theorem det_unit (h : Warp b φ) : Ev (∀ x, IsUnit (jacmat φ x).det) :=
  let ⟨_, _, hd⟩ := h.angle
  hd.mono fun h x => (regular h.1 h.2.1 h.2.2 x).1

theorem jac_inv (h : Warp b φ) (x : Hy X) : (jacmat φ x)⁻¹ ≲x[b] 1 := by
  obtain ⟨c, hc, hd⟩ := h.angle
  exact Pay.of_mat (Pay.via (hd.mono fun h => (regular h.1 h.2.1 h.2.2 x).2) (by ugrow [hc]))

theorem det_lower (h : Warp b φ) (x : Hy X) : 1 ≲[b] |(fderiv ℝ φ x).det| := by
  have e : Ev ((fderiv ℝ φ x).det = (jacmat φ x).det) := .of_forall fun [_] => by
    rw [← matCL_jacmat]
    exact LinearMap.det_toLin' _
  have hj := (h.jac_inv x).det
  simp only [Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at hj
  have hn := h.det_unit.mono fun h => (h x).ne_zero
  ugrow [e, hj, hn]

end Warp

/-! ## Implementing the warp: construction and L² bound -/

def ctrPoint (x : X) := x + grid (exists_center x).choose

theorem ctr_small (x : X) : ‖ctrPoint x‖ ≤ 1/2 := (exists_center x).choose_spec

def wrap {E : Type*} (f : X → E) (x) := f (ctrPoint x)

def Spot {E : Type*} [Zero E] (f : X → E) := ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/8

namespace Spot

variable {E : Type*} [NormedAddCommGroup E] {f : X → E}

theorem compact (h : Spot f) : HasCompactSupport f :=
  .of_support_subset_isCompact (isCompact_closedBall 0 (1/8)) fun x hx =>
    mem_closedBall_zero_iff.mpr (h x hx)

theorem period (h : Spot f) : wrap f = periodSum f := by
  funext x
  exact (periodSum_eq_of_small h ((ctr_small x).trans_lt (by norm_num))).symm.trans
    (tper_periodSum _ _ _)

theorem eq (h : Spot f) {x : X} (hx : ‖x‖ ≤ 3/4) : wrap f x = f x := by
  rw [h.period]
  exact periodSum_eq_of_small h (hx.trans_lt (by norm_num))

theorem tper (h : Spot f) : TPer (wrap f) := h.period ▸ tper_periodSum f

theorem continuous (h : Spot f) (hc : Continuous f) : Continuous (wrap f) :=
  h.period ▸ continuous_periodSum h.compact hc

end Spot

open Sliding in
private theorem compare_cell {f g : X → ℝ} {ψ : X → X} {c : ℝ} (hc : 0 ≤ c)
    (hf : Continuous f) (hg : Continuous g) (hp : ∀ x, 0 ≤ f x)
    (hd : Differentiable ℝ ψ) (hi : Function.Injective ψ)
    (he : ∀ x ∈ cell, (g x ≠ 0 → ψ x ∈ cell) ∧
      g x ≤ c * (|(fderiv ℝ ψ x).det| * f (ψ x))) :
    ∫ x in cell, g x ≤ c * ∫ x in cell, f x := by
  let s := cell ∩ ψ ⁻¹' cell
  have hs : IsCompact s := cmp.inter_right (cmp.isClosed.preimage hd.continuous)
  have hz (x) (hx : x ∈ cell \ s) : g x = 0 := by
    by_contra h; exact hx.2 ⟨hx.1, (he x hx.1).1 h⟩
  have hj : IntegrableOn f cell := hf.continuousOn.integrableOn_compact cmp
  have ht : ψ '' s ⊆ cell := image_subset_iff.mpr inter_subset_right
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero cmp.measurableSet inter_subset_left hz]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_mono_set (s := ψ '' s) hj (.of_forall hp)
    (.of_forall ht)) hc)
  have hd' : ∀ x ∈ s, HasFDerivWithinAt ψ (fderiv ℝ ψ x) s x :=
    fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs.measurableSet hd' hi.injOn,
    ← integral_const_mul]
  have hk := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs.measurableSet
    hd' hi.injOn f).mp (hj.mono_set ht)
  exact setIntegral_mono_on (hg.continuousOn.integrableOn_compact hs) (hk.const_mul _)
    hs.measurableSet (fun x hx => (he x hx.1).2)

section

variable {I J : Type}

def rawPull [Fintype J] (ψ : X → X) (M : X → Block I J) :
    (X → J → ℂ) →ₗ[ℂ] (X → I → ℂ) where
  toFun v x := M x *ᵥ v (ψ x)
  map_add' := fun _ _ => funext fun _ => Matrix.mulVec_add ..
  map_smul' := fun c v => funext fun x => Matrix.mulVec_smul _ c (v (ψ x))

def cutBand (I : Type) (S : Finset Γ) : FOp 3 I I := projOp (S ×ˢ univ)

def wrapL (I : Type) : (X → I → ℂ) →ₗ[ℂ] (X → I → ℂ) where
  toFun := wrap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype I] [Fintype J]

def pullOp (ψ : X → X) (M : X → Block I J) (S T : Finset Γ) : FOp 3 J I :=
  cutBand I T ∘ₗ (vanalyze ∘ₗ wrapL I ∘ₗ rawPull ψ M ∘ₗ vsynth) ∘ₗ cutBand J S

omit [Fintype I] in
theorem packed_pull (ψ : X → X) (M : X → Block I J) (S T : Finset Γ) :
    Packed S T (pullOp ψ M S T) :=
  ⟨(inSupp_projOp.comp _).comp _, outSupp_projOp.comp _⟩

def watts (v : I → ℂ) : ℝ := ∑ i, ‖v i‖^2

theorem watts_nonneg (v : I → ℂ) : 0 ≤ watts v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem watts_cont : Continuous (watts (I := I)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

open Sliding

theorem watts_cell {f : X → I → ℂ} (hf : Continuous f) (hp : TPer f) (r : ℝ) :
    Ball 1 (vanalyze f) r ↔ 0 ≤ r ∧ ∫ x in cell, watts (f x) ≤ r^2 := by
  rw [cell, (hp.map watts).integral_closedBall]
  exact ball_vanalyze_iff (memLp_tvol hf _)

private theorem pull_bound {ψ : X → X} {M : X → Block I J}
    (hd : Differentiable ℝ ψ) (hi : Function.Injective ψ) (hm : Continuous M)
    (hs : ∀ x, M x ≠ 0 → ‖x‖ ≤ 1/8 ∧ ‖ψ x‖ ≤ 1/4)
    {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ x v, watts (M x *ᵥ v) ≤ c * (|(fderiv ℝ ψ x).det| * watts v))
    (S T : Finset Γ) : Bd 1 1 (pullOp ψ M S T) (Real.sqrt c) := by
  apply Bd.of_unit_ball
  intro u hu
  have hv : Summable (cutBand J S u) :=
    ((supported_projOp _ u).finSupp (S.finite_toSet.prod finite_univ)).summable
  let f := vsynth (cutBand J S u)
  have hf := continuous_vsynth hv
  have hy := ((watts_cell hf (tper_vsynth _) 1).mp (by
    rw [vanalyze_vsynth' hv]
    exact hu.proj _)).2
  have hs' : Spot (fun x => M x *ᵥ f (ψ x)) :=
    fun x hn => (hs x (fun hz => hn (by simp [hz]))).1
  have hg := hs'.continuous (hm.matrix_mulVec (hf.comp hd.continuous))
  refine Ball.proj ((watts_cell hg hs'.tper _).mpr ⟨Real.sqrt_nonneg _, ?_⟩) _
  rw [Real.sq_sqrt hc, ← mul_one c]
  rw [one_pow] at hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy hc)
  apply compare_cell hc (watts_cont.comp hf) (watts_cont.comp hg)
    (fun _ => watts_nonneg _) hd hi
  intro x hx
  dsimp only [Function.comp_apply]
  rw [hs'.eq ((mem_closedBall_zero_iff.mp hx).trans (by norm_num))]
  refine ⟨fun hn => mem_closedBall_zero_iff.mpr ((hs x ?_).2.trans (by norm_num)), he _ _⟩
  intro hz
  exact hn (by simp [hz, watts])

theorem watts_mul {A : Hy (Block I J)} (ha : A ≲x[b] 1) (v : Hy (J → ℂ)) :
    watts (A *ᵥ v) ≲[b] watts v := by
  have hv (j : J) : Ev (‖v j‖ ≤ Real.sqrt (watts v)) :=
    .of_forall (Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖)
      (Finset.mem_univ j)))
  have hw (i : I) : (A *ᵥ v) i ≲x[b] Real.sqrt (watts v) :=
    Pay.finite _ (fun j => Pay.via (.of_forall (norm_mul_le ..))
      ((Pay.via (.of_forall (Matrix.norm_entry_le_entrywise_sup_norm A)) ha).bound.mul_left
        (Pay.of_le (hv j))))
  exact bound_finite _ (fun i => ((hw i).bound.pow 2).trans
    (.of_ev_eq (.of_forall (Real.sq_sqrt (watts_nonneg _)))))

theorem Mark.cd {M : Hy (X → Block I J)} (hm : Mark b φ M) (d : ℕ) :
    Ev (ContDiff ℝ d M) := by
  simpa only [contDiff_iff_contDiffAt, ev_forall] using fun x => (hm.jet x d).cd

theorem pull_ob {M : Hy (X → Block I J)} (h : Warp b φ) (hm : Mark b φ M)
    (S T : Hy (Finset Γ)) : OBd b 1 1 (pullOp φ M S T) 1 := by
  have hw (x : Hy X) (v : Hy (J → ℂ)) :
      watts (M x *ᵥ v) ≲[b] |(fderiv ℝ φ x).det| * watts v := by
    simpa only [one_mul] using (h.det_lower x).mul (watts_mul (hm.jet x).val v)
  obtain ⟨c, hc, hp, hu⟩ := b.uniform (α := X × (J → ℂ)) (fun _ => True)
    (fun p => watts (M p.1 *ᵥ p.2))
    (fun p => |(fderiv ℝ φ p.1).det| * watts p.2)
    (fun p _ => hw p.1 p.2)
  have hb : Real.sqrt c ≲[b] 1 := by ugrow [b.bound_one.mpr hc]
  apply (RBd.of_ball ?_).trans hb
  filter_upwards [h.clean, hm.cd 0, hm.spot, hp, hu] with _ hd hc hs hp hu
  apply pull_bound hd.1 hd.2 hc.continuous hs hp.le
  intro x v
  simpa only [abs_mul, abs_abs, abs_of_nonneg (watts_nonneg _)] using hu (x, v) trivial

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial
