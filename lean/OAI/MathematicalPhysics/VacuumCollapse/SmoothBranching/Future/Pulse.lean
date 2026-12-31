module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.WaveLin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureSmoothTopology
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Curvature-jet rank via polarized waves (An3)

Here is the geometric-optics lemma (`pulse_symbol`) behind the rank. At any suitable smooth
background it produces approximate linear waves with prescribed leading term at one point
(any order ≥ 2; pure power of the phase times any allowed polarization), fixed higher jets
through arbitrarily large finite order, C¹ tending to zero and residuals tending smoothly
to zero. They are supported on an arbitrarily
specified admissible ray tube; in applications this means in particular that their Cauchy
data are supported in the region of allowed post-side variations. One feeds those data
into the actual control problem. Smallness of residuals is the key input for stability,
both for directed constraint repair and for evolution. Allowing initial lapse-shift variation
lets us work with a single phase.

Inputs:

* An open time slab, periodic in space for compatibility with the PDE estimates
  (`Tube`, `S`).
* A phase solving the eikonal equation on a tube; solvability and uniqueness for linear
  transport there, prescribing data on the slice through the event.
* A non-degenerate ray direction for the parameters tested (`TT`), for `exists_polarization`.
* Linearized operators: wave `L`, gauge `G`, and auxiliary operators `Q`, `B`, with
  the compatibility QG = B (sym L) on tube perturbations, as supplied by linearized Bianchi.
  `Pack` stores their first-order parts; L and Q additionally have the wave principal part.

Proof strategy (variant of the oscillatory argument of An3):

* Use packets linear in a scalar pulse profile f: a sum of amplitudes times derivatives of f
  evaluated on the phase. Build packets whose wave and gauge errors depend on *no*
  derivatives of f. The recursion solves linear transport for each next amplitude,
  with initial value making the gauge error have one less order than otherwise. The latter
  propagates by the Bianchi identity. This handles wave equation and constraints at once;
  we can push the construction to arbitrary orders.
* Use concentrating cutoffs on profiles with monomial germ. Thus we may realize a prescribed
  leading term while making the residuals as small as desired through the order of the packet.
  Raising the order we can keep higher jets fixed.
* For scalar tidal output the symbol can be made nonzero via a trace-reversed rank-one
  polarization in the gauge kernel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Filter _root_.Set Matrix
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

sb_fix_matrix

section
namespace Pulse

/-! ## Scalar profiles -/

section

/-- Normalized monomial. -/
def mon (n : ℕ) (x : ℝ) : ℝ := x ^ n / n.factorial

theorem deriv_mon (n : ℕ) : deriv (mon (n + 1)) = mon n := by
  funext x
  unfold mon
  rw [deriv_div_const, deriv_pow_field, Nat.factorial_succ, Nat.cast_mul]
  simpa using mul_div_mul_left (x ^ n) (n.factorial : ℝ)
    (show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity)

/-- Smooth profile agreeing with a monomial at zero but small in lower orders,
including derivatives. -/
theorem exists_small_mon (n : ℕ) :
    ∃ f : ℕ → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (f i)) ∧
      (∀ i, f i =ᶠ[𝓝 0] mon n) ∧
      ∀ N : ℕ, N < n → ∀ x, TendsCAt N atTop f 0 x := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let g := (b : ℝ → ℝ) * mon n
  have hg : ContDiff ℝ ∞ g := b.contDiff.mul (by unfold mon; fun_prop)
  have hcg : HasCompactSupport g := b.hasCompactSupport.mul_right
  let s (i : ℕ) : ℝ := 1 / (i + 1 : ℝ)
  have spos (i) : 0 < s i := by unfold s; positivity
  let f (i : ℕ) := s i ^ n • fun x => g ((s i)⁻¹ • x)
  have hf (i) : ContDiff ℝ ∞ (f i) :=
    (hg.comp (contDiff_id.const_smul (s i)⁻¹)).const_smul (s i ^ n)
  refine ⟨f, hf, ?_, ?_⟩
  · intro i
    have ht : Tendsto (fun x : ℝ => (s i)⁻¹ • x) (𝓝 0) (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
      simpa only [smul_zero] using h0.const_smul ((s i)⁻¹)
    filter_upwards [ht.eventually b.eventuallyEq_one] with x hx
    simp only [smul_eq_mul, Pi.one_apply] at hx
    simp only [f, Pi.smul_apply, g, Pi.mul_apply, hx, one_mul, smul_eq_mul,
      mon, mul_pow, inv_pow, mul_div_assoc', ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n (spos i).ne')]
  · intro N hN x
    have hN' : (N : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    refine ⟨contDiffAt_const,
      fun hk _ => .of_forall fun p => ((hf p.1).of_le (hk.trans hN')).contDiffAt, ?_⟩
    intro m hm
    have hm : m < n := lt_of_le_of_lt (Nat.cast_le.mp hm) hN
    rw [iteratedFDeriv_zero, Pi.zero_apply]
    have hm' : ContDiff ℝ m g := hg.of_le (WithTop.coe_le_coe.mpr le_top)
    obtain ⟨C, hC⟩ := (hcg.iteratedFDeriv m).exists_bound_of_continuous
      (hm'.continuous_iteratedFDeriv le_rfl)
    apply squeeze_zero_norm (a := fun p => s p.1 ^ (n - m) * C)
    · rintro ⟨i, x⟩
      dsimp only [f]
      rw [iteratedFDeriv_const_smul_apply, iteratedFDeriv_comp_const_smul _ hm',
        smul_smul, inv_pow, ← pow_sub₀ _ (spos i).ne' hm.le,
        norm_smul, Real.norm_of_nonneg (pow_nonneg (spos i).le _)]
      · exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (spos i).le _)
      · exact (hm'.comp (contDiff_id.const_smul (s i)⁻¹)).contDiffAt
    · have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [Function.comp_def, zero_pow (Nat.sub_ne_zero_of_lt hm), zero_mul] using
        ((hs.pow (n - m)).mul_const C).comp tendsto_fst

section Step

variable {X E : Type} [AddCommMonoid E] [Module ℝ E]

/-- The recursion on differential operators in a scalar profile. For orientation:
if H(f) = ∑ aᵢ f⁽ⁱ⁾(φ), step shifts all i up by one and inserts a as the new a₀.
We don't store coefficient lists; instead track the top amplitude at q via Leading.
-/
def step (φ : X → ℝ) (H : (ℝ → ℝ) → X → E) (a : X → E) (f : ℝ → ℝ) : X → E :=
  H (deriv f) + fun x => f (φ x) • a x

theorem smooth_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  ContDiff.deriv' (by simpa using hf)

end Step

section Leading

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Effect on monomial germs of a packet of order N (differential order in the profile),
with leading amplitude M at q. -/
def Leading (q : X) (φ : X → ℝ) (H : (ℝ → ℝ) → X → E) (M : E) (N : ℕ) : Prop :=
  ∀ j : ℕ, ∃ A : X → E, ContDiffAt ℝ ∞ A q ∧ A q = (j.factorial : ℝ)⁻¹ • M ∧
    ∀ f, f =ᶠ[𝓝 0] mon (N + j) → H f =ᶠ[𝓝 q] fun x => φ x ^ j • A x

variable {q : X} {φ : X → ℝ} {a : X → E}

theorem Leading.base (hφ : ContDiffAt ℝ ∞ φ q) (hz : φ q = 0) (ha : ContDiffAt ℝ ∞ a q) :
    Leading q φ (step φ (fun _ => 0) a) (a q) 0 := by
  intro j
  refine ⟨_, ha.const_smul (j.factorial : ℝ)⁻¹, rfl, ?_⟩
  intro f hf
  rw [zero_add, ← hz] at hf
  filter_upwards [hφ.continuousAt.eventually hf] with x hx
  rw [step, zero_add, hx, mon, div_eq_mul_inv, mul_smul]

theorem Leading.step {H : (ℝ → ℝ) → X → E} {M : E} {N : ℕ} (h : Leading q φ H M N)
    (hφ : ContDiffAt ℝ ∞ φ q) (hz : φ q = 0) (ha : ContDiffAt ℝ ∞ a q) :
    Leading q φ (step φ H a) M (N + 1) := by
  intro j
  obtain ⟨A, hA, hAq, hlead⟩ := h j
  let d : ℝ := (N + 1 + j).factorial
  refine ⟨fun x => A x + (φ x ^ (N + 1) / d) • a x, ?_, ?_, ?_⟩
  · exact hA.add (((hφ.pow _).div_const _).smul ha)
  · dsimp only
    rw [hz, pow_succ, mul_zero, zero_div, zero_smul, add_zero, hAq]
  · intro f hf
    have hd := hf.deriv
    rw [add_right_comm, deriv_mon] at hd
    rw [← hz] at hf
    filter_upwards [hlead _ hd, hφ.continuousAt.eventually hf] with x hx hz
    rw [Pulse.step, Pi.add_apply, hx, hz, mon, pow_add, mul_comm (_ ^ (N + 1)) (_ ^ j),
      mul_div_assoc, mul_smul, smul_add]

end Leading

/-! ## Trace reversal and polarization -/

section Algebra

variable {g : Mat 4 4}

/-- Trace reversal in 4D. -/
def rev (g h : Mat 4 4) : Mat 4 4 :=
  h - ((g⁻¹ * h).trace / 2) • g

theorem rev_symm {h : Mat 4 4} (hg : g.IsSymm) (hh : h.IsSymm) :
    (rev g h).IsSymm :=
  hh.sub (hg.smul _)

theorem rev_rev (hg : IsUnit g.det) (h : Mat 4 4) :
    rev g (rev g h) = h := by
  unfold rev
  rw [mul_sub, Matrix.mul_smul, nonsing_inv_mul _ hg,
    trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
    sub_sub, ← add_smul,
    show ∀ x : ℝ, x / 2 + (x - x / 2 * ↑(4 : ℕ)) / 2 = 0 from fun x => by push_cast; ring,
    zero_smul, sub_zero]

theorem rev_mulVec (hg : IsUnit g.det) (h : Mat 4 4) (ξ : V 4) :
    rev g h *ᵥ g⁻¹ *ᵥ ξ =
      h *ᵥ g⁻¹ *ᵥ ξ - ((g⁻¹ * h).trace / 2) • ξ := by
  rw [rev, sub_mulVec, smul_mulVec,
    mulVec_mulVec ξ g, mul_nonsing_inv _ hg, one_mulVec]

theorem outer_mulVec (u v w : V 4) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

/-- Given b with ξ(b) = 0 and g(b,b) ≠ 0, take h to be the trace reversal of
 g(b,·) ⊗ g(b,·). This lies in the gauge kernel and h(b,b) = g(b,b)² / 2 ≠ 0. -/
theorem polarization (hs : g.IsSymm) (hg : IsUnit g.det) (ξ b : V 4)
    (hb : ξ ⬝ᵥ b = 0) (hn : b ⬝ᵥ g *ᵥ b ≠ 0) :
    ∃ h : Mat 4 4, h.IsSymm ∧ rev g h *ᵥ g⁻¹ *ᵥ ξ = 0 ∧ b ⬝ᵥ h *ᵥ b ≠ 0 := by
  refine ⟨rev g (vecMulVec (g *ᵥ b) (g *ᵥ b)), rev_symm hs (transpose_vecMulVec ..), ?_, ?_⟩
  · rw [rev_rev hg, outer_mulVec, ← vecMul_transpose, hs.eq, ← dotProduct_mulVec,
      mulVec_mulVec, mul_nonsing_inv _ hg, one_mulVec, dotProduct_comm, hb, zero_smul]
  · rw [rev, mul_vecMulVec, mulVec_mulVec, nonsing_inv_mul _ hg, one_mulVec, trace_vecMulVec,
      sub_mulVec, smul_mulVec, outer_mulVec, dotProduct_comm _ b, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← sub_mul, sub_half]
    exact mul_ne_zero (div_ne_zero hn (by norm_num)) hn

/-- Right inverse to contraction with phase direction after trace reversal (assuming
that t evaluates to one on l). -/
def lift (g : Mat 4 4) (l t y : V 4) : Mat 4 4 :=
  rev g (vecMulVec y t + vecMulVec t y - (y ⬝ᵥ l) • vecMulVec t t)

theorem lift_symm (hg : g.IsSymm) (l t y : V 4) : (lift g l t y).IsSymm := by
  refine rev_symm hg (.sub ?_ (.smul (transpose_vecMulVec ..) _))
  rw [Matrix.IsSymm, transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm]

theorem lift_spec (hg : IsUnit g.det) {l t : V 4} (ht : t ⬝ᵥ l = 1) (y : V 4) :
    rev g (lift g l t y) *ᵥ l = y := by
  unfold lift
  rw [rev_rev hg, sub_mulVec, add_mulVec, smul_mulVec, outer_mulVec, outer_mulVec,
    outer_mulVec, ht, one_smul, one_smul, add_sub_cancel_right]

theorem lift_zero (g : Mat 4 4) (l t : V 4) : lift g l t 0 = 0 := by
  simp [lift, rev]

end Algebra

open PDE Lin

variable {I : Set ℝ} {K : Set (V 4)} {g : V 4 → Mat 4 4}

theorem symmS {u : V 4 → Mat 4 4} (hu : S I K u) : S I K (fun x => symmMat (u x)) :=
  (S.const (symmMat (ι := Fin 4))).clm_apply hu

section Smooth

variable {u v : V 4 → V 4}

theorem entry (hu : S I univ u) (i : Fin 4) :
    S I univ (fun x => u x i) :=
  hu.comp (g := fun v => v i) fun _ _ => (contDiff_apply ℝ ℝ i).contDiffAt

theorem mat_entry (hg : S I univ g) (i j : Fin 4) :
    S I univ (fun x => g x i j) :=
  hg.comp (g := fun m => m i j) fun _ _ => (contDiff_apply_apply ℝ ℝ i j).contDiffAt

theorem dot (hu : S I univ u) (hv : S I univ v) :
    S I univ (fun x => u x ⬝ᵥ v x) := by
  unfold dotProduct
  exact S.sum fun i _ => (entry hu i).smul (entry hv i)

theorem outer (hu : S I univ u) (hv : S I univ v) :
    S I univ (fun x => vecMulVec (u x) (v x)) := by
  have h : S I univ (fun x i j => u x i * v x j) :=
    S.pi fun i => S.pi fun j => (entry hu i).smul (entry hv j)
  exact h

theorem revS (hg : S I univ g) (hi : S I univ g⁻¹) {m : V 4 → Mat 4 4}
    (hm : S I univ m) : S I univ (fun x => rev (g x) (m x)) := by
  have ht : S I univ (fun x => ((g x)⁻¹ * m x).trace) := by
    change S I univ (fun x => ∑ i, ∑ j, g⁻¹ x i j * m x j i)
    exact S.sum fun i _ => S.sum fun j _ => (mat_entry hi i j).smul (mat_entry hm j i)
  unfold rev
  simp only [div_eq_mul_inv]
  exact hm.sub ((ht.smul (S.const (2⁻¹ : ℝ))).smul hg)

theorem liftS (hg : S I univ g) (hi : S I univ g⁻¹)
    {l t y : V 4 → V 4} (hl : S I univ l) (ht : S I univ t) (hy : S I K y) :
    S I K (fun x => lift (g x) (l x) (t x) (y x)) := by
  refine S.of_univ ?_ ?_
  · have h := hy.univ
    exact revS hg hi
      (((outer h ht).add (outer ht h)).sub ((dot h hl).smul (outer ht ht)))
  · intro x hx hk
    filter_upwards [hy.van x hx hk] with z hz
    rw [hz, lift_zero]

end Smooth

variable {q : V 4} {φ : V 4 → ℝ} {P : Pack}
  (T : Tube I K g q φ) (hp : P.Good I K g)
include T hp

theorem symbol {x : V 4} (hx : x ∈ slab I) {m : Mat 4 4} (hm : m.IsSymm) (ξ : V 4) :
    P.G.symbol x ξ m = rev (g x) m *ᵥ (g x)⁻¹ *ᵥ ξ := by
  rw [hp.symbol hx, symmMat_of_isSymm hm, rev_mulVec (isUnit_iff_ne_zero.mpr (T.g_det x hx))]

/-- Solve the gauge symbol equation with support. -/
theorem phase_onto {y : V 4 → V 4} (hy : S I K y) :
    ∃ d, S I K d ∧ (∀ x ∈ slab I, P.G.phase φ d x = y x) ∧ (y q = 0 → d q = 0) := by
  obtain ⟨f, hf, hi⟩ := T.inv
  let t x : V 4 := f x • Pi.single 0 1
  have ht : S I univ t := hf.smul (S.const _)
  let d x := lift (g x) (rayVec g φ x) (t x) (y x)
  have hd : S I K d := liftS T.g_S T.g_inv_S T.rayVec_S ht hy
  refine ⟨d, hd, ?_, ?_⟩
  · intro x hx
    unfold First.phase
    by_cases hk : x ∈ K
    · have h : t x ⬝ᵥ rayVec g φ x = 1 := by
        unfold t
        rw [smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul, mul_comm, hi x hx hk]
      have hs : (d x).IsSymm := lift_symm (T.g_symm x hx) _ _ _
      rw [symbol T hp hx hs]
      exact lift_spec (isUnit_iff_ne_zero.mpr (T.g_det x hx)) h _
    · rw [hy.eq_zero hx hk, hd.eq_zero hx hk, map_zero]
  · intro h
    unfold d
    rw [h, lift_zero]

end

/-! ## Packet construction -/

open PDE Lin

variable {I : Set ℝ} {K : Set (V 4)} {g : V 4 → Mat 4 4} {q : V 4} {φ : V 4 → ℝ} {P : Pack}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : V 4 → E}

abbrev Ansatz := (ℝ → ℝ) → V 4 → Mat 4 4

/-- Recursion invariant. We apply this to differential operators H in the profile f,
with supported amplitudes on the tube. Both residuals should be order zero in f. -/
structure Packet (I : Set ℝ) (K : Set (V 4)) (g : V 4 → Mat 4 4) (φ : V 4 → ℝ) (P : Pack)
    (H : Ansatz) (r : V 4 → Mat 4 4) (s : V 4 → V 4) : Prop where
  Sr : S I K r
  Ss : S I K s
  supp {f} (hf : ContDiff ℝ ∞ f) : S I K (H f)
  wave {f} (hf : ContDiff ℝ ∞ f) {x} (hx : x ∈ slab I) :
    P.L.wave g⁻¹ (H f) x = f (φ x) • r x
  act {f} (hf : ContDiff ℝ ∞ f) {x} (hx : x ∈ slab I) :
    P.G.act (H f) x = f (φ x) • s x

theorem Packet.zero : Packet I K g φ P (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
  ⟨S.zero, S.zero, fun _ => S.zero,
    fun _ _ _ => (P.L.wave_zero _ _).trans (smul_zero _).symm,
    fun _ _ _ => (P.G.act_zero _).trans (smul_zero _).symm⟩

variable (T : Tube I K g q φ) (hp : P.Good I K g)
  {H : Ansatz} {r : V 4 → Mat 4 4} {s : V 4 → V 4}

include T

theorem profileS {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hu : S I K u) :
    S I K (fun x => f (φ x) • u x) :=
  (T.phi_S.comp (g := f) fun _ _ => hf.contDiffAt).smul hu

omit T in
theorem quadratic (z : ℝ) : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
    f z = 0 ∧ deriv f z = 0 ∧ deriv (deriv f) z = 1 := by
  have hd : deriv (fun x => mon 2 (x - z)) = (fun x => mon 1 (x - z)) := by
    funext x
    rw [deriv_comp_sub_const, deriv_mon]
  refine ⟨fun x => mon 2 (x - z), by unfold mon; fun_prop, by simp [mon], ?_, ?_⟩
  · rw [hd]; simp [mon]
  · rw [hd, deriv_comp_sub_const, deriv_mon]; simp [mon]

include hp

/-- If we have all conditions of a packet, except an extra order-one gauge residual c
vanishing on the initial slice, then c vanishes. In fact QG = B (sym L), in order two, gives
that c satisfies a homogeneous transport equation; test on quadratic profiles. -/
theorem propagate {c : V 4 → V 4}
    (hr : S I K r) (hs : S I K s) (hc : S I K c)
    (hu : ∀ {f}, ContDiff ℝ ∞ f → S I K (H f))
    (hw : ∀ {f}, ContDiff ℝ ∞ f → ∀ {x}, x ∈ slab I →
      P.L.wave g⁻¹ (H f) x = f (φ x) • r x)
    (ha : ∀ {f}, ContDiff ℝ ∞ f → ∀ {x}, x ∈ slab I →
      P.G.act (H f) x = f (φ x) • s x + deriv f (φ x) • c x)
    (hinit : ∀ x, x 0 = q 0 → c x = 0) :
    ∀ x ∈ slab I, c x = 0 := by
  refine T.unique (T.S_lower hp.Q_S) hc ?_ hinit
  intro x hx
  change P.Q.transport g⁻¹ φ c x = 0
  obtain ⟨f, hf, h0, h1, h2⟩ := quadratic (φ x)
  have hd := smooth_deriv hf
  have hμ := (isOpen_slab T.open_I).eventually_mem hx
  have he : P.G.act (H f) =ᶠ[𝓝 x]
      fun y => f (φ y) • s y + deriv f (φ y) • c y :=
    hμ.mono fun _ hy => ha hf hy
  have he' : (fun y => symmMat (P.L.wave g⁻¹ (H f) y)) =ᶠ[𝓝 x]
      fun y => f (φ y) • symmMat (r y) := by
    filter_upwards [hμ] with y hy
    rw [hw hf hy, map_smul]
  have h := hp.bianchi (hu hf) hx
  rw [P.Q.wave_congr _ he, P.B.act_congr he',
      P.Q.wave_add _ ((profileS T hf hs).contDiffAt T.open_I hx)
        ((profileS T hd hc).contDiffAt T.open_I hx),
      T.wave_profile _ hf hs hx, T.wave_profile _ hd hc hx,
      T.act_profile _ hf (symmS hr) hx] at h
  simpa only [h0, h1, h2, one_smul, zero_smul, zero_add] using h

/-- To raise packet order by one we feed it the profile f' instead of f. This raises
both residuals to order one, with coefficients r and s respectively. So we also add
a term a f(φ), where the amplitude a solves a transport equation to cancel r. If its
initial value also cancels s via the gauge symbol, this cancellation propagates and
we get another packet. -/
theorem Packet.next (p : Packet I K g φ P H r s) {a : V 4 → Mat 4 4} (ha : S I K a)
    (ht : ∀ x ∈ slab I, P.L.transport g⁻¹ φ a x = -r x)
    (init : ∀ x, x 0 = q 0 → P.G.phase φ a x = -s x) :
    Packet I K g φ P (step φ H a) (P.L.wave g⁻¹ a) (P.G.act a) := by
  have hr := T.S_wave hp.L_S ha
  have hs := T.S_act hp.G_S ha
  have hu {f} (hf : ContDiff ℝ ∞ f) : S I K (step φ H a f) :=
    (p.supp (smooth_deriv hf)).add (profileS T hf ha)
  have hw {f} (hf : ContDiff ℝ ∞ f) {x} (hx : x ∈ slab I) :
      P.L.wave g⁻¹ (step φ H a f) x = f (φ x) • P.L.wave g⁻¹ a x := by
    have hd := smooth_deriv hf
    change P.L.wave g⁻¹ (fun y => H (deriv f) y + f (φ y) • a y) x = _
    rw [P.L.wave_add _ ((p.supp hd).contDiffAt T.open_I hx)
          ((profileS T hf ha).contDiffAt T.open_I hx),
        p.wave hd hx, T.wave_profile _ hf ha hx, ht x hx, add_left_comm, smul_neg,
        add_neg_cancel, add_zero]
  let c x := s x + P.G.phase φ a x
  have hc : S I K c := p.Ss.add (T.S_phase hp.G_S ha)
  have hg {f} (hf : ContDiff ℝ ∞ f) {x} (hx : x ∈ slab I) :
      P.G.act (step φ H a f) x = f (φ x) • P.G.act a x + deriv f (φ x) • c x := by
    have hd := smooth_deriv hf
    change P.G.act (fun y => H (deriv f) y + f (φ y) • a y) x = _
    rw [P.G.act_add ((p.supp hd).contDiffAt T.open_I hx)
          ((profileS T hf ha).contDiffAt T.open_I hx),
        p.act hd hx, T.act_profile _ hf ha hx, add_left_comm, ← smul_add]
  have hi (x) (hx : x 0 = q 0) : c x = 0 := by unfold c; rw [init x hx, add_neg_cancel]
  have hvan := propagate T hp hr hs hc hu hw hg hi
  refine ⟨hr, hs, hu, hw, ?_⟩
  intro f hf x hx
  rw [hg hf hx, hvan x hx, smul_zero, add_zero]

/-- At each step, amplitudes can be chosen with gauge-compatible initial value.
If s(q) vanishes (e.g., in the first step), we can set an arbitrary polarization
at q in the kernel of the gauge symbol. -/
theorem Packet.extend (p : Packet I K g φ P H r s) (M : Mat 4 4)
    (hM : P.G.symbol q (grad φ q) M = 0) :
    ∃ a r' s', S I K a ∧ (s q = 0 → a q = M) ∧
      Packet I K g φ P (step φ H a) r' s' := by
  obtain ⟨b, hb, hbq⟩ := T.bump
  let w x := b x • M
  have hw : S I K w := hb.smul_left (S.const M)
  have hwq : w q = M := by unfold w; rw [hbq, one_smul]
  -- Initial amplitude: start with w, then subtract a lift of the gauge discrepancy.
  obtain ⟨d, hd, hphase, hvan⟩ :=
    phase_onto T hp (p.Ss.add (T.S_phase hp.G_S hw))
  obtain ⟨a, ha, ht, hi⟩ :=
    T.transport (T.S_lower hp.L_S) p.Sr.neg (hw.sub hd)
  refine ⟨a, _, _, ha, ?_, p.next T hp ha ht ?_⟩
  · intro hs
    have h : d q = 0 := hvan (by rw [hs, First.phase, hwq, hM, add_zero])
    rw [hi q rfl, hwq, h, sub_zero]
  · intro x hx
    have h : x ∈ slab I := by change x 0 ∈ I; rw [hx]; exact T.mem_q
    rw [First.phase, hi x hx, map_sub]
    change _ - P.G.phase φ d x = _
    rw [hphase x h, First.phase, ← sub_sub, sub_right_comm, sub_self, zero_sub]

/-- Packet order at most N: a profile small through order N+1 gives small first jet. -/
def Cost (I : Set ℝ) (H : Ansatz) (N : ℕ) : Prop :=
  ∀ {f : ℕ → ℝ → ℝ}, (∀ x, TendsCAt ((N+1 : ℕ) : ℕ∞ω) atTop f 0 x) →
    TendsCOn 1 atTop (fun i => H (f i)) 0 (slab I)

omit hp in
theorem step_small {a : V 4 → Mat 4 4} (ha : S I K a) {f : ℕ → ℝ → ℝ}
    (hf : ∀ x, TendsCAt 1 atTop f 0 x)
    (h : TendsCOn 1 atTop (fun i => H (deriv (f i))) 0 (slab I)) :
    TendsCOn 1 atTop (fun i => step φ H a (f i)) 0 (slab I) := by
  intro x hx
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hh := (h x hx).prodMk
    ((((T.phi_S.contDiffAt T.open_I hx).of_le h1).tendsCAt.andThen (hf _)).prodMk
      ((ha.contDiffAt T.open_I hx).of_le h1).tendsCAt)
  have hm : ContDiff ℝ 1 (fun z : Mat 4 4 × ℝ × Mat 4 4 => z.1 + z.2.1 • z.2.2) :=
    contDiff_fst.add (contDiff_snd.fst.smul contDiff_snd.snd)
  simpa only [Pi.zero_apply, zero_smul, add_zero] using! hh.andThen hm.contDiffAt.tendsCAt

omit hp in
theorem Cost.step {n : ℕ} (hc : Cost I H n)
    {a : V 4 → Mat 4 4} (ha : S I K a) : Cost I (step φ H a) (n + 1) := by
  intro f hf
  refine step_small T ha (fun x => (hf x).of_le (by exact_mod_cast Nat.succ_pos _)) (hc ?_)
  intro x
  have hd := (hf x).fderiv_right (m := ((n+1 : ℕ) : ℕ∞ω)) (by simp)
  let f := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  simpa only [fderiv_zero, Pi.zero_apply, map_zero] using!
    hd.andThen f.contDiff.contDiffAt.tendsCAt

/-- Arbitrary packet order, with prescribed leading amplitude at q. -/
theorem exists_packet (M : Mat 4 4) (hM : P.G.symbol q (grad φ q) M = 0) (N : ℕ) :
    ∃ H r s, Packet I K g φ P H r s ∧ Leading q φ H M N ∧ Cost I H N := by
  have hφ := T.phi_S.contDiffAt T.open_I T.mem_q
  induction N with
  | zero =>
    obtain ⟨a, r, s, ha, haq, p⟩ := Packet.zero.extend T hp M hM
    refine ⟨_, _, _, p, (haq rfl) ▸
      Leading.base hφ T.phi_q (ha.contDiffAt T.open_I T.mem_q), fun hf => ?_⟩
    exact step_small T ha (by simpa using hf)
      (fun _ _ => contDiffAt_const.tendsCAt)
  | succ n ih =>
    obtain ⟨H, r, s, p, hl, hc⟩ := ih
    obtain ⟨a, r', s', ha, -, p'⟩ := p.extend T hp M hM
    exact ⟨_, _, _, p', hl.step hφ T.phi_q (ha.contDiffAt T.open_I T.mem_q), hc.step T ha⟩

omit T in
theorem Packet.symm (p : Packet I K g φ P H r s) :
    Packet I K g φ P (fun f x => symmMat (H f x)) (fun x => symmMat (r x)) s where
  Sr := symmS p.Sr
  Ss := p.Ss
  supp hf := symmS (p.supp hf)
  wave hf _ hx := by rw [hp.wave_symm (p.supp hf) hx, p.wave hf hx, map_smul]
  act hf _ hx := (hp.act_symm (p.supp hf) hx).trans (p.act hf hx)

def err (P : Pack) (g h : V 4 → Mat 4 4) (x : V 4) :=
  (P.L.wave g⁻¹ h x, P.G.act h x)

omit hp in
theorem Packet.small (p : Packet I K g φ P H r s) {N : ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (ht : ∀ x, TendsCAt N atTop f 0 x) :
    TendsCOn N atTop (fun i => err P g (H (f i))) 0 (slab I) := by
  intro x hx
  have hN : (N : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hφ := (T.phi_S.contDiffAt T.open_I hx).of_le hN
  have hrs := ((p.Sr.prodMk p.Ss).contDiffAt T.open_I hx).of_le hN
  have hm : ContDiff ℝ N (fun z : ℝ × (Mat 4 4 × V 4) => z.1 • z.2) :=
    contDiff_fst.smul contDiff_snd
  refine (((hφ.tendsCAt.andThen (ht _)).prodMk hrs.tendsCAt).andThen
    hm.contDiffAt.tendsCAt).congr ?_ ?_
  · filter_upwards [tendsto_snd.eventually ((isOpen_slab T.open_I).eventually_mem hx)] with z hz
    rw [err, p.wave (hf _) hz, p.act (hf _) hz]
    rfl
  · exact .of_forall fun _ => zero_smul ℝ _

/-! ## Prescribing the jet -/

variable {v e : V 4}

@[expose] public def b (φ : V 4 → ℝ) (q v e : V 4) : V 4 :=
  (grad φ q ⬝ᵥ v) • e - (grad φ q ⬝ᵥ e) • v

public theorem exists_polarization (tt : TT g q φ v e) :
    ∃ M : Mat 4 4, M.IsSymm ∧ P.G.symbol q (grad φ q) M = 0 ∧
      b φ q v e ⬝ᵥ M *ᵥ b φ q v e ≠ 0 := by
  have hb : grad φ q ⬝ᵥ b φ q v e = 0 := by
    rw [b, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      mul_comm, sub_self]
  obtain ⟨M, hM, hk, hn⟩ := polarization (T.g_symm q T.mem_q)
    (isUnit_iff_ne_zero.mpr (T.g_det q T.mem_q)) _ _ hb tt.2
  exact ⟨M, hM, (symbol T hp T.mem_q hM _).trans hk, hn⟩

/-- Germ agreement up to a high power of φ. -/
def jet (q : V 4) (φ : V 4 → ℝ) (j m : ℕ) (A h : V 4 → Mat 4 4) : Prop :=
  ∃ B, ContDiffAt ℝ ∞ B q ∧ h =ᶠ[𝓝 q] fun x => φ x ^ j • A x + φ x ^ m • B x

theorem coherent (M : Mat 4 4) (hM : P.G.symbol q (grad φ q) M = 0) (j m : ℕ) :
    ∃ A, ContDiffAt ℝ ∞ A q ∧ A q = (j.factorial : ℝ)⁻¹ • M ∧
      ∀ N, m ≤ N → ∃ H r s, Packet I K g φ P H r s ∧ Cost I H N ∧
        ∀ f, f =ᶠ[𝓝 0] mon (N + j) → jet q φ j m A (H f) := by
  obtain ⟨H, r, s, p, hl, hc⟩ := exists_packet T hp M hM m
  obtain ⟨A, hA, hAq, hgerm⟩ := hl j
  refine ⟨A, hA, hAq, ?_⟩
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    refine ⟨_, _, _, p, hc, fun f hf => ⟨fun _ => 0, contDiffAt_const, ?_⟩⟩
    simpa only [smul_zero, add_zero] using hgerm f hf
  | succ N hN ih =>
    obtain ⟨H', r', s', p', hc', he⟩ := ih
    obtain ⟨a, _, _, ha, -, p''⟩ := p'.extend T hp M hM
    refine ⟨_, _, _, p'', hc'.step T ha, fun f hf => ?_⟩
    have hd := hf.deriv
    rw [add_right_comm, deriv_mon] at hd
    obtain ⟨B, hB, he⟩ := he _ hd
    have hφ := T.phi_S.contDiffAt T.open_I T.mem_q
    refine ⟨fun x => B x + (φ x ^ (N+1+j-m) / (N+1+j).factorial) • a x,
      hB.add (((hφ.pow _).div_const _).smul (ha.contDiffAt T.open_I T.mem_q)), ?_⟩
    rw [← T.phi_q] at hf
    filter_upwards [he, hφ.continuousAt.eventually hf] with x he hx
    rw [step, Pi.add_apply, he, hx, mon, add_assoc, smul_add, smul_smul, ← mul_div_assoc,
      ← pow_add, Nat.add_sub_of_le (show m ≤ N+1+j by omega)]

end Pulse
end

open PDE Pulse

private theorem curry_neBot : (atTop.curry atTop : Filter (ℕ × ℕ)).NeBot := by
  constructor
  intro hb
  have h : ∀ᶠ _z : ℕ × ℕ in atTop.curry atTop, False := by rw [hb]; simp
  change ∀ᶠ _ : ℕ in atTop, ∀ᶠ _ : ℕ in atTop, False at h
  obtain ⟨_, h⟩ := h.exists
  obtain ⟨_, h⟩ := h.exists
  exact h

private theorem curry_err {P : Lin.Pack} {I : Set ℝ} (ho : IsOpen I)
    {g : V 4 → Mat 4 4} (h : ℕ → ℕ → V 4 → Mat 4 4)
    (ht : ∀ N : ℕ, TendsCOn N atTop (fun i => err P g (h N i)) 0 (slab I)) :
    TendsCOn ∞ (atTop.curry atTop) (fun z => err P g (h z.1 z.2)) 0 (slab I) := by
  let a (z : ℕ × ℕ) := err P g (h z.1 z.2)
  intro x hx
  apply TendsCAt.infty
  intro n
  have h0 : TendsCOn n (atTop : Filter ℕ) (fun _ => 0) (0 : V 4 → Mat 4 4 × V 4) (slab I) :=
    fun _ _ => contDiffAt_const.tendsCAt
  refine TendsCOn.curry (a := a) (isOpen_slab ho) h0 ?_ x hx
  exact (eventually_ge_atTop n).mono fun N hN x hx => (ht N x hx).of_le (by exact_mod_cast hN)

open Lin

/-- Polarized pulses testing the curvature itself. Given an amplitude M satisfying the gauge
symbol constraint, construct approximate waves realizing the corresponding conormal jet of
degree j at q, while tending to zero through first order. -/
public theorem pulse_symbol {I K g q φ} {P : Pack}
    (tube : Tube I K g q φ) (hp : P.Good I K g)
    (M : Mat 4 4) (hM : M.IsSymm) (hk : P.G.symbol q (grad φ q) M = 0)
    (j : ℕ) (hj : 2 ≤ j) (m : ℕ) :
    ∃ (ι : Type) (l : Filter ι) (h : ι → V 4 → Mat 4 4) (A : V 4 → Mat 4 4),
      ContDiffAt ℝ ∞ A q ∧ A q = (j.factorial : ℝ)⁻¹ • M ∧
      l.NeBot ∧ (∀ i, S I K (h i)) ∧ (∀ i x, (h i x).IsSymm) ∧
      (∀ i, ∃ B, ContDiffAt ℝ ∞ B q ∧
        h i =ᶠ[𝓝 q] fun x => φ x ^ j • A x + φ x ^ m • B x) ∧
      TendsCOn 1 l h 0 (slab I) ∧
      TendsCOn ∞ l (fun i x => (P.L.wave g⁻¹ (h i) x, P.G.act (h i) x)) 0 (slab I) := by
  obtain ⟨A, hA, hAq, hpulse⟩ := coherent tube hp M hk j m
  have hsd {n} : ContDiff ℝ n (symmMat (ι := Fin 4)) := (symmMat (ι := Fin 4)).contDiff
  let A' x := symmMat (A x)
  have aux (N : ℕ) : ∃ h : ℕ → V 4 → Mat 4 4, (∀ i, S I K (h i)) ∧
      (∀ i x, (h i x).IsSymm) ∧ (∀ i, jet q φ j m A' (h i)) ∧
      TendsCOn 1 atTop h 0 (slab I) ∧ TendsCOn N atTop (fun i => err P g (h i)) 0 (slab I) := by
    obtain ⟨H, _, _, p, hc, he⟩ := hpulse (N + m) (by omega)
    obtain ⟨f, hf, hg, ht⟩ := exists_small_mon (N + m + j)
    refine ⟨_, fun i => (p.symm hp).supp (hf i), fun _ _ => isSymm_symmMat _, ?_, ?_,
      (p.symm hp).small tube hf (ht N (by omega))⟩
    · intro i
      obtain ⟨B, hB, he⟩ := he _ (hg i)
      refine ⟨fun x => symmMat (B x), hsd.contDiffAt.comp q hB, ?_⟩
      filter_upwards [he] with x hx
      rw [hx, map_add, map_smul, map_smul]
    · intro x hx
      have ht' := hc (ht (N+m+1) (by omega)) x hx
      simpa only [Pi.zero_apply, map_zero] using! ht'.andThen hsd.contDiffAt.tendsCAt
  choose h hs hm he ht herr using aux
  refine ⟨ℕ × ℕ, atTop.curry atTop, fun z => h z.1 z.2, A', hsd.contDiffAt.comp q hA, ?_,
    curry_neBot, fun z => hs _ _, fun z => hm _ _, fun z => he _ _, ?_,
    curry_err tube.open_I h herr⟩
  · unfold A'
    rw [hAq, map_smul, symmMat_of_isSymm hM]
  · exact TendsCOn.curry (isOpen_slab tube.open_I)
      (fun _ _ => contDiffAt_const.tendsCAt) (.of_forall ht)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future
