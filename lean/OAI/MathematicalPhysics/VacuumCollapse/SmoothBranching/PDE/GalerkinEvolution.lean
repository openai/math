module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.GalerkinAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Galerkin.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevNonlinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Galerkin.Peano
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The Galerkin-Euler scheme

Abstract evolution. Given an order-`m` energy equivalent to the Sobolev norm on
trigonometric polynomials and a continuous field `F`, assume (1) `F` is bounded in
order `m-1` and (2) its test against such polynomials in the order-`m` energy is
bounded. Then one gets evolution on the whole interval under the corresponding
smallness condition. Use arbitrarily short Euler steps with trigonometric projection
and uniform exponential energy bound; take a compactness limit. Apply with
the symmetric-hyperbolic RHS using the transport estimate. Separately, prove
homogeneous uniqueness using zeroth-order energy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

noncomputable section
section
namespace Galerkin

open Filter Topology Set

local notation "X" => Fin 3 → ℝ

/-! ## Scalar estimates -/

-- N² penalty (pay one derivative), hedged by short time steps.

lemma step_bound {h N E R cross rhs P Q L d : ℝ} (hd : 0 ≤ d) (hN : 0 < N)
    (small : |h| ≤ (N ^ 2)⁻¹)
    (high : E ≤ R ^ 2)
    (work : |cross| ≤ P * (L * R) ^ 2)
    (quad : rhs ≤ d * (N * (Q * (L * R))) ^ 2) :
    E + 2 * h * cross + h ^ 2 * rhs ≤
      (1 + ((2 * P + d * Q ^ 2) * L ^ 2) * |h|) * R ^ 2 := by
  have x : 2 * h * cross ≤ 2 * |h| * (P * (L * R) ^ 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left work (by positivity)
  have y : h ^ 2 * rhs ≤ |h| * d * (Q * (L * R)) ^ 2 := by
    have z : |h| * N ^ 2 ≤ 1 := (le_div_iff₀ (pow_pos hN 2)).mp (by simpa using small)
    calc
      _ ≤ h ^ 2 * (d * (N * (Q * (L * R))) ^ 2) := mul_le_mul_of_nonneg_left quad (sq_nonneg _)
      _ = |h| * N ^ 2 * (|h| * d * (Q * (L * R)) ^ 2) := by rw [← sq_abs]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) z
  refine (add_le_add (add_le_add high x) y).trans_eq ?_
  ring

lemma envelope {d L g : ℝ} (hd : 0 ≤ d) (hl : 1 ≤ L) (hg : 0 ≤ g) (T : ℝ) :
    ∃ C > 0, ∀ a τ b δ : ℝ, τ ∈ Ioo a b → b - a ≤ T → 0 ≤ δ →
      ∃ R : ℝ → ℝ, d * δ ^ 2 ≤ (R τ) ^ 2 ∧ (∀ t, δ ≤ R t) ∧
        (∀ t ∈ Ioo a b, δ ≤ L * R t ∧ L * R t ≤ C * δ) ∧
        ∀ t s, t ∈ uIcc τ s → (1 + g * |s - t|) * (R t) ^ 2 ≤ (R s) ^ 2 := by
  have hL := zero_lt_one.trans_le hl
  refine ⟨L * (d + 1) * Real.exp (g * T), by positivity, ?_⟩
  intro a τ b δ hτ span hδ
  let R (t : ℝ) := (d + 1) * δ * Real.exp (g * |t - τ|)
  have low t : δ ≤ R t := by
    have h : δ ≤ (d + 1) * δ := le_mul_of_one_le_left hδ (by simpa using hd)
    exact h.trans (le_mul_of_one_le_right (hδ.trans h) (Real.one_le_exp (by positivity)))
  refine ⟨R, ?_, low, ?_, ?_⟩
  · dsimp [R]
    rw [sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith only [hd, sq_nonneg d]
  · intro t ht
    refine ⟨(low t).trans (le_mul_of_one_le_left (hδ.trans (low t)) hl), ?_⟩
    calc
      _ ≤ L * ((d + 1) * δ * Real.exp (g * T)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hL.le
        refine Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hg)
        · linarith only [ht.1, hτ.2, span]
        · linarith only [ht.2, hτ.1, span]
      _ = _ := by ring
  · intro t s between
    have eq : R s = Real.exp (g * |s - t|) * R t := by
      dsimp [R]; rw [split_gap between, mul_add, Real.exp_add]; ring
    rw [eq, mul_pow (Real.exp (g * |s - t|))]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [add_comm]
    refine (Real.add_one_le_exp _).trans ?_
    rw [sq]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by positivity))

/-! ## Higher energy -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Bil E}

lemma abs_sum {k : ℝ} {f : Fin 3 → ℝ} (h : ∀ i, |f i| ≤ k) :
    |∑ i, f i| ≤ 3 * k := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_)
  simp

lemma upper (B : Bil E) (m : ℕ) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ {N u v r}, Poly N u → Poly N v → HBall m u r → HBall m v r →
      |energy B m u v| ≤ d * r ^ 2 := by
  induction m with
  | zero =>
    obtain ⟨d, hd, h⟩ := pair_bound B
    exact ⟨d, hd, fun _ _ hu hv ↦ by rw [energy]; exact h hu hv⟩
  | succ m ih =>
    obtain ⟨d, hd, h⟩ := ih
    refine ⟨d + 3 * d, by positivity, ?_⟩
    intro N u v r pu pv hu hv
    rw [energy, add_mul, mul_assoc]
    exact (abs_add_le ..).trans (add_le_add (h pu pv (hu.lower (by omega)) (hv.lower (by omega)))
      (abs_sum fun i ↦ h (pu.partial_deriv i) (pv.partial_deriv i)
        (hu.pd_of_contDiff pu.cd i) (hv.pd_of_contDiff pv.cd i)))

lemma lower (hB : IsEnergy B) (m : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {N u r}, Poly N u → 0 ≤ r → energy B m u u ≤ r ^ 2 →
      HBall m u (L * r) := by
  induction m with
  | zero =>
    obtain ⟨c, hc, co⟩ := coercivity hB
    refine ⟨c + 1, by simpa using hc.le, ?_⟩
    intro N u r pu hr bd
    rw [energy] at bd
    refine pair_control co pu.per pu.cont (by positivity) ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left bd hc.le).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hc, sq_nonneg c]) (sq_nonneg r))
  | succ m ih =>
    obtain ⟨L, hl, h⟩ := ih
    refine ⟨2 * L, by linarith only [hl], ?_⟩
    intro N u r pu hr bd
    rw [energy] at bd
    rw [mul_assoc]
    have nn i := energy_nonneg hB m (pd i u)
    refine (h pu hr ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ nn i)).trans bd)).succ
      pu.cd (fun i ↦ h (pu.partial_deriv i) hr ?_)
    exact ((Finset.single_le_sum (fun j _ ↦ nn j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (energy_nonneg hB m u))).trans bd

lemma test_bound (B : Bil E) (m : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N u v r}, Poly N u → HBall m u r → HBall m v (K * r) →
      |test B N m u v| ≤ C * r ^ 2 := by
  obtain ⟨d, hd, h⟩ := upper B m
  refine ⟨d * (1 + K) ^ 2, by positivity, ?_⟩
  intro N u v r pu hu hv
  rw [mul_assoc, ← mul_pow]
  have hr := hu.nonneg
  exact h pu (Poly.proj N hv.continuous)
    (hu.mono (le_mul_of_one_le_left hr (by simpa using hK)))
    ((hv.trunc N).mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hr))

abbrev EndOp (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

variable {s : ℕ} {K : ℝ}

lemma multiplier (hs : 7 ≤ s) {k} (hk : k ≤ s) (hK : 0 ≤ K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {A : X → EndOp E} {u : X → E} {r},
      HBall s A K → HBall k u r → HBall k (fun x ↦ A x (u x)) (D * r) := by
  obtain ⟨c, hc, h⟩ := mul_estimate (ContinuousLinearMap.id ℝ (EndOp E)) hk le_rfl (by omega)
  exact ⟨c * K, mul_nonneg hc.le hK, fun ha hu ↦ h ha hu⟩

omit [FiniteDimensional ℝ E] in
lemma commute {u : X → E} {N} (h : Poly N u) (i j : Fin 3) :
    pd i (pd j u) = pd j (pd i u) := by
  funext x
  have c : ContDiff ℝ 1 (fderiv ℝ u) := h.smooth.fderiv_right (by decide)
  have mixed a b : pd a (pd b u) x =
      fderiv ℝ (fderiv ℝ u) x (Pi.single a 1) (Pi.single b 1) := by
    refine (prod_rule c (contDiff_const (c := Pi.single b 1)) a x).trans ?_
    simp [pd]
  rw [mixed, mixed]
  exact (h.smooth.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

def adv (A : X → EndOp E) (i : Fin 3) (u : X → E) (x : X) := A x (pd i u x)

/-- Higher-order energy estimate. Each step commutes through the projection too, avoiding
any need for the full derivatives of the coefficient to be classical. -/
lemma transport_high (hB : IsEnergy B) (hs : 7 ≤ s) (hK : 0 ≤ K) {k} (hk : k ≤ s + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N u r} {A : X → EndOp E}, Poly N u → HBall k u r →
      HBall (s + 1) A K → (∀ x, IsSym B (A x)) → ∀ i,
      |test B N k u (adv A i u)| ≤ C * r ^ 2 := by
  induction k with
  | zero =>
    obtain ⟨c, hc, co⟩ := coercivity hB
    obtain ⟨d, hd, bd⟩ := pair_bound B
    have hsiz := size_nonneg B
    have he := embConst_pos
    let p := size B * (embConst * K) * c
    have hp : 0 ≤ p := by dsimp [p]; positivity
    refine ⟨p * d, by positivity, ?_⟩
    intro N u r A pu hu ha sy i
    have ca := ha.contDiff_one (by omega)
    unfold adv
    rw [test_zero_order hB pu (ha.continuous.clm_apply (cpd pu.cd i)), mul_assoc]
    exact (transport_bound hB co pu.per pu.cd ha.periodic ca sy (by positivity)
      (fun x _ ↦ (ha.pd_of_contDiff ca i).norm_le (by omega) x)).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bd hu hu)) hp)
  | succ k ih =>
    obtain ⟨c, hc, main⟩ := ih (by omega)
    obtain ⟨d, hd, mul⟩ := multiplier (E := E) hs (Nat.succ_le_succ_iff.mp hk) hK
    obtain ⟨f, hf, error⟩ := test_bound B k hd
    refine ⟨c + 3 * (c + f), by positivity, ?_⟩
    intro N u r A pu hu ha sy i
    have ca := ha.contDiff_one (by omega)
    have pi := pu.partial_deriv i
    have per : IsPeriodic (adv A i u) := by
      intro x n; simp only [adv, ha.periodic x n, pi.per x n]
    rw [test_succ per (ca.clm_apply pi.cd), add_mul, mul_assoc]
    refine (abs_add_le ..).trans (add_le_add (main pu (hu.lower (by omega)) ha sy i)
      (abs_sum fun j ↦ ?_))
    have pj := pu.partial_deriv j
    have dj := hu.pd_of_contDiff pu.cd j
    -- Error when derivative falls on the coefficient.
    have eq : pd j (adv A i u) =
        adv A i (pd j u) + adv (pd j A) i u := by
      funext x
      refine (prod_rule ca pi.cd j x).trans ?_
      rw [commute pu j i]
      rfl
    have cont : Continuous (adv A i (pd j u)) := ha.continuous.clm_apply (cpd pj.cd i)
    have loss : HBall k (adv (pd j A) i u) (d * r) :=
      mul (ha.pd_of_contDiff ca j) (hu.pd_of_contDiff pu.cd i)
    rw [eq, test_add pj cont loss.continuous, add_mul]
    exact (abs_add_le ..).trans (add_le_add (main pj dj ha sy i) (error pj dj loss))

def rhs (A : Fin 3 → X → EndOp E) (u g : X → E) (x : X) :=
  (∑ i, adv (A i) i u x) + g x

lemma rhs_estimate (hB : IsEnergy B) (hs : 7 ≤ s) (hK : 0 ≤ K) :
    ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧
      ∀ {N u r} {A : Fin 3 → X → EndOp E} {g}, Poly N u → HBall (s + 1) u r →
      (∀ i x, IsSym B (A i x)) → (∀ i, HBall (s + 1) (A i) K) →
      HBall (s + 1) g ((2 * K) * r) →
      HBall s (rhs A u g) (Q * r) ∧ |test B N (s + 1) u (rhs A u g)| ≤ P * r ^ 2 := by
  obtain ⟨d, hd, mul⟩ := multiplier (E := E) hs le_rfl hK
  obtain ⟨c, hc, high⟩ := transport_high hB hs hK le_rfl
  obtain ⟨f, hf, low⟩ := test_bound B (s + 1) (by positivity : 0 ≤ 2 * K)
  refine ⟨3 * c + f, 3 * d + 2 * K, by positivity, by positivity, ?_⟩
  intro N u r A g pu hu sy ha hg
  have reg i : HBall s (adv (A i) i u) (d * r) :=
    mul ((ha i).lower (by omega)) (hu.pd_of_contDiff pu.cd i)
  let z x := ∑ i, adv (A i) i u x
  have hz : HBall s z (3 * (d * r)) := by
    simpa using HBall.sum (S := Finset.univ) (fun i _ ↦ reg i)
  constructor
  · rw [add_mul, mul_assoc]
    exact hz.add (hg.lower (by omega))
  · rw [show rhs A u g = z + g from rfl, test_add pu hz.continuous hg.continuous,
      add_mul, mul_assoc]
    refine (abs_add_le ..).trans (add_le_add ?_ (low pu hu hg))
    unfold z
    rw [test_sum pu (fun i ↦ (reg i).continuous)]
    exact abs_sum fun i ↦ high pu hu (ha i) (sy i) i

/-! ## Projection errors -/

lemma error
    {k} (hk : 3 ≤ k) {u : X → E} {r} (hu : HBall k u r) {N} (hN : 0 < N) (x : X) :
    ‖truncate N u x - u x‖ ≤ embConst * r / N := by
  rw [mul_div_assoc]
  exact ((hu.lower hk).truncate_error hN).norm_le le_rfl x

lemma approx
    {k} (hk : 3 ≤ k) {u : X → E} {r} (hu : HBall k u r) :
    Tendsto (fun N ↦ truncate N u) atTop (𝓝 u) := by
  rw [tendsto_pi_nhds]
  intro x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun _ h ↦ error hk hu h x)
    (tendsto_const_div_atTop_nhds_zero_nat _)

lemma increment
    {k} (hk : 3 ≤ k) {f : X → E} {r} (hf : HBall k f r) {N} (hN : 0 < N)
    (u : X → E) (h : ℝ) :
    let v := u + h • truncate N f
    (∀ x, dist (v x) (u x) ≤ (embConst * r) * |h|) ∧
    ∀ x, ‖v x - u x - h • f x‖ ≤ (embConst * r / N) * |h| := by
  constructor
  · intro x
    rw [Pi.add_apply, Pi.smul_apply, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hf.trunc N).norm_le (by omega) x) (abs_nonneg _)
  · intro x
    rw [Pi.add_apply, Pi.smul_apply, add_sub_cancel_left, ← smul_sub, norm_smul,
        Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (error hk hf hN x) (abs_nonneg _)

/-! ## Evolution -/

theorem evolve (hB : IsEnergy B)
    {k : ℕ} (hk : 3 ≤ k)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (T : ℝ) :
    ∃ C > 0, ∀ a τ b δ : ℝ, τ ∈ Ioo a b → b - a ≤ T → 0 ≤ δ →
      ∀ F : ℝ → (X → E) → X → E,
      ContinuousOn (Function.uncurry F) (Ioo a b ×ˢ {u | HBall (k + 1) u (C * δ)}) →
      (∀ t ∈ Ioo a b, ∀ r, δ ≤ r → r ≤ C * δ → ∀ N u, Poly N u → HBall (k + 1) u r →
        HBall k (F t u) (Q * r) ∧ |test B N (k + 1) u (F t u)| ≤ P * r ^ 2) →
      ∀ u₀, HBall (k + 1) u₀ δ → ∃ u : ℝ → X → E, u τ = u₀ ∧
        ∀ t ∈ Ioo a b, HBall (k + 1) (u t) (C * δ) ∧
          ∀ x, HasDerivAt (fun s ↦ u s x) (F t (u t) x) t := by
  obtain ⟨d, hd, both⟩ := upper B (k + 1)
  have up {N u r} (p : Poly N u) (h : HBall (k + 1) u r) :=
    (le_abs_self _).trans (both p p h h)
  obtain ⟨L, hl, low⟩ := lower hB (k + 1)
  have he := embConst_pos
  let g := (2 * P + d * Q ^ 2) * L ^ 2
  obtain ⟨C, hC, env⟩ := envelope hd hl (by unfold g; positivity : 0 ≤ g) T
  refine ⟨C, hC, ?_⟩
  intro a τ b δ hτ span hδ F cont est u₀ init
  obtain ⟨R, initR, posR, bounds, growth⟩ := env a τ b δ hτ span hδ
  -- Take the limit of Galerkin steps starting from truncated data.
  let M := embConst * (Q * (C * δ))
  have hm : 0 ≤ M := by unfold M; positivity
  refine compact_euler isOpen_Ioo ordConnected_Ioo hτ (isCompact_hBall (by omega)) cont
    (tendsto_const_div_atTop_nhds_zero_nat M) hm (approx (by omega) init) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  -- Invariant: band-limited, energy below exponential envelope.
  let D t := {u | Poly N u ∧ energy B (k + 1) u u ≤ (R t) ^ 2}
  have bound {t u} (hu : u ∈ D t) : HBall (k + 1) u (L * R t) :=
    low hu.1 (hδ.trans (posR t)) hu.2
  refine ⟨((N : ℝ) ^ 2)⁻¹, by positivity, D,
    fun t ht _ hu ↦ (bound hu).mono (bounds t ht).2, ?_, ?_⟩
  · have p := Poly.proj N init.continuous
    exact ⟨p, (up p (init.trunc N)).trans initR⟩
  intro t ht s _ between gap u hu
  obtain ⟨lr, ur⟩ := bounds t ht
  obtain ⟨reg, cross⟩ := est t ht _ lr ur N u hu.1 (bound hu)
  have reg' := reg.mono (mul_le_mul_of_nonneg_left ur hQ)
  have pv := Poly.proj N reg.continuous
  refine ⟨u + (s - t) • truncate N (F t u),
    ⟨hu.1.add (pv.smul _), ?_⟩, increment hk reg' hN u (s - t)⟩
  have high := up pv (reg.truncate_higher N 1)
  rw [pow_one] at high
  rw [energy_step hB hu.1 pv]
  exact (step_bound hd hn gap hu.2 cross high).trans (growth t s between)

end

theorem existence : Existence := by
  intro E _ _ _ B hB m hm T K _ hK
  obtain _ | s := m
  · omega
  obtain ⟨P, Q, hP, hQ, est⟩ := rhs_estimate hB (by omega : 7 ≤ s) hK
  obtain ⟨C, hC, go⟩ := evolve hB (by omega : 3 ≤ s) hP hQ T
  refine ⟨C, hC, ?_⟩
  intro a τ b δ ρ hτ span hδ small A F ca cf bounds v₀ init
  let G t v := rhs (A t v) v (F t v)
  refine go a τ b δ hτ span hδ G ?_ ?_ v₀ init
  · -- Continuity in pointwise topology on the ball, even for first derivatives.
    suffices ContinuousOn (Function.uncurry G)
        (Ioo a b ×ˢ {v | HBall (s + 1) v ρ}) from
      this.mono (fun _ h ↦ ⟨h.1, HBall.mono h.2 small⟩)
    refine continuousOn_pi.mpr (fun x ↦ ?_)
    change ContinuousOn (fun tv : ℝ × (X → E) ↦
      (∑ i, A tv.1 tv.2 i x (pd i tv.2 x)) + F tv.1 tv.2 x) _
    refine ContinuousOn.add ?_ (continuousOn_pi.mp cf x)
    refine continuousOn_finsetSum _ (fun i _ ↦ ?_)
    exact (continuousOn_pi.mp (continuousOn_pi.mp ca i) x).clm_apply (continuousOn_pi.mp
      ((continuousOn_pd (by omega : 4 ≤ s + 1) i).comp continuousOn_snd (fun _ h ↦ h.2)) x)
  · intro t ht r lr ur N v pv hv
    obtain ⟨sy, reg, force⟩ := bounds t ht r (ur.trans small) v hv
    refine est pv hv sy reg (force.mono ?_)
    calc
      _ ≤ K * (r + r) := mul_le_mul_of_nonneg_left (add_le_add lr le_rfl) hK
      _ = _ := by ring

/-!
## Homogeneous uniqueness

Periodic spacetime `C¹` solution, symmetric principal symbol, locally bounded linear
growth in the lower-order term. No bounds at the open ends of the slab.
-/

open MeasureTheory

section
open Extensions
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : Bil E}

lemma scalar_zero {τ t K : ℝ} {f f' : ℝ → ℝ}
    (h : ∀ s ∈ uIcc τ t, HasDerivAt f (f' s) s ∧ |f' s| ≤ K * |f s|)
    (init : f τ = 0) : f t = 0 := by
  let d := t - τ
  let p (x : ℝ) := τ + d * x
  have mem {x} (hx : x ∈ Icc (0 : ℝ) 1) : p x ∈ uIcc τ t := by
    unfold p; rw [mul_comm]
    exact (convex_uIcc τ t).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hx
  have hd x (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (f ∘ p) (f' (p x) * d) x :=
    (h _ (mem hx)).1.comp x
      (by simpa only [mul_one] using ((hasDerivAt_id' x).const_mul d).const_add τ)
  have bd x (hx : x ∈ Ico (0 : ℝ) 1) :
      ‖f' (p x) * d‖ ≤ (K * |d|) * ‖f (p x)‖ := by
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_right_comm K]
    exact mul_le_mul_of_nonneg_right (h _ (mem (Ico_subset_Icc_self hx))).2 (abs_nonneg _)
  have z : (f ∘ p) 1 = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f' := fun x ↦ f' (p x) * d)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (by simpa [p] using init) bd 1 (right_mem_Icc.mpr zero_le_one)
  simpa [p, d] using z

lemma integral_diff {I : Set ℝ} (hI : IsOpen I) {f g : ℝ → X → ℝ}
    (cf : ContinuousOn (Function.uncurry f) (I ×ˢ univ))
    (cg : ContinuousOn (Function.uncurry g) (I ×ˢ univ))
    (der : ∀ t ∈ I, ∀ x, HasDerivAt (fun s ↦ f s x) (g t x) t)
    {t} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∫ x, f s x ∂vol) (∫ x, g t x ∂vol) t := by
  have integ {φ : ℝ → X → ℝ}
      (c : ContinuousOn (Function.uncurry φ) (I ×ˢ univ)) {s} (hs : s ∈ I) :
      Integrable (φ s) vol := integrable_vol (c.comp_continuous
        (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨hs, trivial⟩))
  obtain ⟨K, cp, near, sub⟩ := exists_compact_subset hI ht
  obtain ⟨M, bd⟩ := (cp.prod isCompact_cube).exists_bound_of_continuousOn
    (cg.mono (prod_mono sub (subset_univ _)))
  have ae : ∀ᵐ x ∂vol, x ∈ cube := ae_restrict_mem isCompact_cube.measurableSet
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := g)
    (mem_interior_iff_mem_nhds.mp near)
    (Eventually.mono (hI.mem_nhds ht) fun _ hs ↦ (integ cf hs).1)
    (integ cf ht) (integ cg ht).1
    (ae.mono fun x hx s hs ↦ bd (s, x) ⟨hs, hx⟩) (integrable_const M)
    (Eventually.of_forall fun x s hs ↦ der s (sub hs) x)).2

lemma pair_diff {I : Set ℝ} (hI : IsOpen I) (hB : IsEnergy B)
    {u d : ℝ → X → E}
    (cu : ContinuousOn (Function.uncurry u) (I ×ˢ univ))
    (cd : ContinuousOn (Function.uncurry d) (I ×ˢ univ))
    (der : ∀ t ∈ I, ∀ x, HasDerivAt (fun s ↦ u s x) (d t x) t)
    {t} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ pair B (u s) (u s)) (2 * pair B (u t) (d t)) t := by
  unfold pair
  rw [← integral_const_mul]
  have cb := B.continuous.comp_continuousOn cu
  refine integral_diff hI (f := fun t x ↦ B (u t x) (u t x))
    (g := fun t x ↦ 2 * B (u t x) (d t x)) (cb.clm_apply cu)
    ((continuousOn_const (c := (2 : ℝ))).mul (cb.clm_apply cd)) ?_ ht
  intro t ht x
  rw [two_mul]
  have h := ContinuousLinearMap.hasDerivAt_of_bilinear (B := B)
    (fun _ ↦ der t ht x) (fun _ ↦ der t ht x)
  rwa [hB.1 (d t x)] at h

lemma uniform_constant {α : Type} [TopologicalSpace α]
    {K : Set α} (cp : IsCompact K) {f g : α → ℝ} (nn : ∀ x, 0 ≤ g x)
    (loc : ∀ x ∈ K, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, f y ≤ C * g y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, f x ≤ C * g x := by
  refine cp.induction_on ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
  · rintro S T sub ⟨c, hc, b⟩
    exact ⟨c, hc, fun _ h ↦ b _ (sub h)⟩
  · rintro S T ⟨c, hc, b⟩ ⟨d, -, e⟩
    refine ⟨max c d, hc.trans (le_max_left ..), fun x h ↦ ?_⟩
    rcases h with h | h
    · exact (b _ h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (nn _))
    · exact (e _ h).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (nn _))
  · intro x hx
    obtain ⟨c, h⟩ := loc x hx
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, max 0 c, le_max_left .., fun x hx ↦
      le_trans hx (mul_le_mul_of_nonneg_right (le_max_right ..) (nn x))⟩

/-- Bound on one slice. -/
lemma slice_estimate (hB : IsEnergy B)
    {c : ℝ} (co : ∀ z, ‖z‖ ^ 2 ≤ c * B z z)
    {A : Fin 3 → X → E →L[ℝ] E}
    {u d : X → E}
    (pu : IsPeriodic u) (cu : ContDiff ℝ 1 u) (cd : Continuous d)
    (pa : ∀ i, IsPeriodic (A i)) (ca : ∀ i, ContDiff ℝ 1 (A i))
    (sy : ∀ i x, IsSym B (A i x))
    {L : Fin 3 → ℝ} (nl : ∀ i, 0 ≤ L i)
    (bl : ∀ i x, x ∈ cube → ‖pd i (A i) x‖ ≤ L i)
    {M : ℝ} (nm : 0 ≤ M)
    (bm : ∀ x ∈ cube, ‖d x - ∑ i, A i x (pd i u x)‖ ≤ M * ‖u x‖) :
    |pair B u d| ≤ (size B * M * c + ∑ i, size B * L i * c) * pair B u u := by
  let g i x := A i x (pd i u x)
  let v x := ∑ i, g i x
  have cg i : Continuous (g i) := (ca i).continuous.clm_apply (cpd cu i)
  have cv : Continuous v := continuous_finsetSum _ fun i _ ↦ cg i
  rw [← sub_add_cancel d v, pair_add cu.continuous (cd.sub cv) cv, add_mul]
  refine (abs_add_le ..).trans (add_le_add (lower_term co cu.continuous nm bm) ?_)
  unfold v
  rw [pair_sum cu.continuous cg, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ ↦
    transport_bound hB co pu cu (pa i) (ca i) (sy i) (nl i) (bl i))

local notation "Y" => Fin 4 → ℝ

variable {I : Set ℝ} {f : Y → E}

lemma cd_slice (cf : ContDiffOn ℝ 1 f (slab I)) {t} (ht : t ∈ I) :
    ContDiff ℝ 1 (slice f t) :=
  cf.comp_contDiff (contDiff_const.tx contDiff_id) (fun _ ↦ ht)

lemma diff_slice (ho : IsOpen (slab I)) (cf : ContDiffOn ℝ 1 f (slab I))
    {t} (ht : t ∈ I) (x : X) : DifferentiableAt ℝ f (tx t x) :=
  (cf.contDiffAt (ho.mem_nhds ht)).differentiableAt one_ne_zero

lemma cont_pd (ho : IsOpen (slab I)) (cf : ContDiffOn ℝ 1 f (slab I)) (i) :
    ContinuousOn (pd i f) (slab I) :=
  (cf.pd (m := 0) ho i (by simp)).continuousOn

omit [NormedSpace ℝ E] in
lemma slice_cont (cf : ContinuousOn f (slab I)) :
    ContinuousOn (Function.uncurry (slice f)) (I ×ˢ univ) :=
  cf.comp (txCLE 3).continuous.continuousOn (fun _ h ↦ h.1)

end

theorem uniqueness : Uniqueness := by
  intro E _ _ _ a τ b hτ B hB A u ca cu pa pu sy loc init
  rw [eqOn_slab_iff]
  intro t ht
  have ho := isOpen_slab (isOpen_Ioo (a := a) (b := b))
  obtain ⟨c, -, co⟩ := coercivity hB
  -- Uniform bounds on the compact sub-slab in use (just on the cube).
  let K := txCLE 3 '' (uIcc τ t ×ˢ cube)
  have cp : IsCompact K := (isCompact_uIcc.prod isCompact_cube).image (txCLE 3).continuous
  have sub := ordConnected_Ioo.uIcc_subset hτ ht
  have subK : K ⊆ slab (Ioo a b) := by
    rintro _ ⟨_, h, rfl⟩
    exact sub h.1
  have mem {s x} (hs : s ∈ uIcc τ t) (hx : x ∈ cube) : tx s x ∈ K :=
    ⟨(s, x), ⟨hs, hx⟩, rfl⟩
  obtain ⟨M, hm, bm⟩ := uniform_constant cp (fun y ↦ norm_nonneg (u y))
    (fun y hy ↦ loc y (subK hy))
  have bounds (i : Fin 3) : ∃ l, 0 ≤ l ∧ ∀ y ∈ K, ‖pd i.succ (A i) y‖ ≤ l := by
    obtain ⟨l, h⟩ := cp.exists_bound_of_continuousOn
      ((cont_pd ho (ca i) i.succ).mono subK)
    exact ⟨max l 0, le_max_right .., fun _ hy ↦ (h _ hy).trans (le_max_left ..)⟩
  choose L hl bl using bounds
  let f s := pair B (slice u s) (slice u s)
  let d := slice (pd 0 u)
  let f' s := 2 * pair B (slice u s) (d s)
  have cd := slice_cont (cont_pd ho cu 0)
  let C := size B * M * c + ∑ i, size B * L i * c
  have vanish : f t = 0 := by
    refine scalar_zero (τ := τ) (f' := f') (K := 2 * C) ?_ ?_
    · intro s hs
      have h := sub hs
      constructor
      · exact pair_diff isOpen_Ioo hB (slice_cont cu.continuousOn) cd
          (fun _ h x ↦ hasDerivAt_tx_left (diff_slice ho cu h x)) h
      · have pos : 0 ≤ f s := pair_nonneg hB _
        have cd' : Continuous (d s) := cd.comp_continuous
          (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨h, trivial⟩)
        unfold f'
        rw [abs_of_nonneg pos, mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine slice_estimate hB co (pu _ h) (cd_slice cu h) cd' (pa _ h)
          (fun i ↦ cd_slice (ca i) h) (fun i x ↦ sy (tx s x) h i) hl ?_ hm ?_
        · intro i x hx
          unfold slice
          rw [pd_tx_right (diff_slice ho (ca i) h x)]
          exact bl i _ (mem hs hx)
        · intro x hx
          unfold slice
          simp only [pd_tx_right (diff_slice ho cu h x)]
          exact bm _ (mem hs hx)
    · unfold f
      rw [init]
      simp [pair]
  have h : HBall 0 (slice u t) 0 :=
    pair_control co (pu _ ht) (cd_slice cu ht).continuous le_rfl
      (by change c * f t ≤ _; simp [vanish])
  exact h.eq_zero

end Galerkin
end

public theorem makeGalerkinAPI : GalerkinAPI := ⟨Galerkin.existence, Galerkin.uniqueness⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.PDE.makeGalerkinAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
