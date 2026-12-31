module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl.Kernels
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierOffset
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControl
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcDomPow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierOffsetAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev

/-!
# Calderón–Vaillancourt bound via squaring

Matrices with order loss are already controlled by Schur. For negative order, iterated
adjoint-squaring hence gives the L² bound. For order zero, complete the principal symbol
square to a larger constant: the difference of the two sides at operator level has strictly
negative order.

Finally conjugate by frequency weights, for Sobolev mapping without loss.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl

set_option autoImplicit false

@[expose] public section
noncomputable section

open Torus Gauge
open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {d : ℕ}

open HScale

/-! ## Sequence matrix arguments -/

section
variable {I : Type} {A B : I → I → ℂ} {w : I → ℝ} {p q C C' c r : ℝ} {a : I → ℂ}

lemma finite_sq (w : I → ℝ) (p : ℝ) (ha : (Function.support a).Finite) :
    ∃ r, Sq w p a r := by
  exact ⟨_, sq_of_finset (finite_off_support ha) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm.le⟩

lemma finite_mv_add (A B : I → I → ℂ) (ha : (Function.support a).Finite) :
    mv (A + B) a = mv A a + mv B a := by
  funext i
  simp only [mv_sum_finset _ (finite_off_support ha), Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

lemma mat_add (hA : MatOp w p w q A C) (hB : MatOp w p w q B C') :
    MatOp w p w q (A + B) (C + C') := by
  refine ⟨hA.one_le, hA.one_le, add_nonneg hA.nonneg hB.nonneg, fun ha h => ?_⟩
  rw [finite_mv_add _ _ ha, add_mul]
  exact (hA.finiteBd ha h).add (hB.finiteBd ha h)

def quad (A : I → I → ℂ) (a : I → ℂ) := (seqPair a (mv A a)).re

lemma quad_add (A B : I → I → ℂ) (ha : (Function.support a).Finite) :
    quad (A + B) a = quad A a + quad B a := by
  simp only [quad, finite_mv_add _ _ ha, seqPair_sum_finset (finite_off_support ha),
    Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.add_re]

variable [Countable I]

lemma quad_upper (h : MatOp w 0 w 0 A C) (ha : Sq w 0 a r) :
    quad A a ≤ r * (C * r) :=
  (Complex.re_le_norm _).trans (ha.seqPair_norm_le h.one_le (by simpa using h.sq ha))

lemma pair_lower (hw : ∀ i, 1 ≤ w i) (ha : Sq w 0 a r) (F : Finset I) :
    ∑ i ∈ F, ‖a i‖ ^ 2 ≤ (seqPair a a).re := by
  have h := (ha.seqPair_summable hw (by simpa using ha)).hasSum
  have h' : HasSum (fun i => ‖a i‖ ^ 2) ((seqPair a a).re) :=
    (Complex.hasSum_re h).congr_fun (fun i => by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re])
  rw [← h'.tsum_eq]
  exact h'.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)

lemma quad_lower (h : MatOp w p w 0 A C) (ha : (Function.support a).Finite) (F : Finset I) :
    ∑ i ∈ F, ‖mv A a i‖ ^ 2 ≤ quad (mm (adj A) A) a := by
  obtain ⟨_, hb⟩ := finite_sq w p ha
  have g := h.adjoint
  rw [neg_zero] at g
  rw [quad, g.mm_mv h hb, g.pair_eq (h.sq hb) (by simpa using hb), adj_adj]
  exact pair_lower h.one_le (h.sq hb) F

/-- Bound `A` from a majorant of `A* A`. The auxiliary estimate on `A` ensures
it maps finite sequences into ℓ² and the quadratic form calculation is valid. -/
lemma via_square (h : MatOp w p w 0 A C)
    (h' : MatOp w 0 w 0 B c)
    (hle : ∀ a : I → ℂ, (Function.support a).Finite →
      quad (mm (adj A) A) a ≤ quad B a) :
    MatOp w 0 w 0 A (Real.sqrt c) := by
  refine ⟨h.one_le, h.one_le, Real.sqrt_nonneg _, fun ha hb =>
    ⟨mul_nonneg (Real.sqrt_nonneg _) hb.nonneg, fun F => ?_⟩⟩
  simp only [Real.rpow_zero, one_mul, mul_pow, Real.sq_sqrt h'.nonneg]
  exact (quad_lower h ha F).trans ((hle _ ha).trans
    ((quad_upper h' hb).trans_eq (by ring)))

lemma via_squares (h : MatOp w p w 0 A C) (g : MatOp w q w 0 B C')
    (h' : MatOp w 0 w 0 (mm (adj A) A + mm (adj B) B) c) :
    MatOp w 0 w 0 A (Real.sqrt c) := by
  refine via_square h h' (fun a ha => ?_)
  rw [quad_add _ _ ha]
  exact le_add_of_nonneg_right (by simpa using quad_lower g ha ∅)

end

section
variable {I : Type} [DecidableEq I] {w : I → ℝ} {p q C : ℝ}

def band (g : I → ℂ) (i j : I) : ℂ := if i = j then g i else 0

lemma band_mv (g : I → ℂ) (a : I → ℂ) (i : I) :
    mv (band g) a i = g i * a i := by simp [band, mv]

lemma band_mm (g : I → ℂ) (A : I → I → ℂ) (i j : I) :
    mm (band g) A i j = g i * A i j := by simp [band, mm]

lemma mm_band (A : I → I → ℂ) (g : I → ℂ) (i j : I) :
    mm A (band g) i j = A i j * g j := by simp [band, mm]

lemma band_mat (hw : ∀ i, 1 ≤ w i) {g : I → ℂ} (hC : 0 ≤ C)
    (hg : ∀ i, w i ^ q * ‖g i‖ = C * w i ^ p) :
    MatOp w p w q (band g) C := by
  refine ⟨hw, hw, hC, fun {a r} _ ha => ⟨mul_nonneg hC ha.nonneg, fun F => ?_⟩⟩
  simp only [band_mv, norm_mul, ← mul_assoc, hg]
  rw [mul_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (ha.sums F) (sq_nonneg C))
  simp only [mul_pow, Finset.mul_sum, mul_assoc]

def shiftW (w : I → ℝ) (m : ℝ) := band (fun i => (w i ^ m : ℝ))

lemma shift_mat (hw : ∀ i, 1 ≤ w i) {m : ℝ} (h : q + m = p) :
    MatOp w p w q (shiftW w m) 1 := by
  refine band_mat hw zero_le_one (fun i => ?_)
  have hw := zero_lt_one.trans_le (hw i)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hw.le _), ← Real.rpow_add hw,
    h, one_mul]

lemma via_shift [Countable I] {A : I → I → ℂ}
    (h : MatOp w 0 w 0 (mm (mm (shiftW w q) A) (shiftW w (-p))) C) :
    MatOp w p w q A C := by
  have hm := ((shift_mat h.one_le (add_neg_cancel q)).comp h).comp
    (shift_mat h.one_le (zero_add p))
  have e : mm (mm (shiftW w (-q))
      (mm (mm (shiftW w q) A) (shiftW w (-p)))) (shiftW w p) = A := by
    funext i j
    simp only [shiftW, mm_band, band_mm]
    have hi := zero_lt_one.trans_le (h.one_le i)
    have hj := zero_lt_one.trans_le (h.one_le j)
    rw [Real.rpow_neg hi.le, Real.rpow_neg hj.le, Complex.ofReal_inv, Complex.ofReal_inv]
    have hi' : ((w i ^ q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hj' : ((w j ^ p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp
  simpa [e] using hm

end

lemma kernel_freq (τ : ℝ) (g : X d → ℂ) :
    kernel τ (fun z => g z.2) = band (fun i => g (lat i)) := by
  funext k l
  by_cases h : k = l
  · subst k; simp [kernel, hat_freq, lat_zero, band]
  · simp [kernel, hat_freq, band, sub_eq_zero, h]

/-! ## Frequency weights -/

open Plan
variable {P : Plan d} {m n : ℝ} {s t : ℋ ℝ} {a b : ℋ (Symb d)}

def weight (P : Plan d) (m : ℝ) [Cur] : Symb d :=
  fun z => (P.L z.2 ^ m : ℝ)

lemma s_complexWeight (P : Plan d) (m : ℝ) : P.S m 1 (weight P m) :=
  (P.s_weight m).ofReal

lemma wtR_eq (P : Plan d) : Ev (wtR P.R = fun i : Z d => P.L (lat i)) := by
  evt [P.one_le_R] with h
  funext i
  rw [wtR, max_eq_right h, L]

lemma kernel_weight (P : Plan d) (τ m : ℝ) :
    Ev (kernel τ (weight P m) = shiftW (wtR P.R) m) := by
  evt [wtR_eq P] with h
  rw [h]
  exact kernel_freq τ (fun ξ => (P.L ξ ^ m : ℝ))

/-! ## Lifting to matrix estimates -/

lemma crude (ha : P.S m s a) (τ q : ℝ) :
    ∃ C : ℋ ℝ, P.g.Dom C s ∧
      Ev (MatOp (wtR P.R) (q + m + toll d) (wtR P.R) q (kernel τ a) C) := by
  obtain ⟨C, hc, h⟩ := lat_mat ha τ 0 q
  refine ⟨C, hc, ?_⟩
  evt [h, wtR_eq P] with h e
  have he : latWt P 0 = wtR P.R := funext fun i => by rw [latWt, zero_add, e]
  rwa [lat_zero_eq, he] at h

lemma kernel_add (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) :
    Ev (kernel τ (a + b) = kernel τ a + kernel τ b) :=
  (hat_add ha hb).mono fun h => funext fun _ => funext fun _ => h _ _

lemma kernel_mm (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) :
    Ev (kernel τ (comp τ a b) = mm (kernel τ a) (kernel τ b)) :=
  (ha.kernel_comp hb τ).mono fun h => funext fun i => funext fun j => (h i j).tsum_eq.symm

def weyl : ℝ := 1 / 2

lemma kernel_adj (τ : ℝ) (a : Symb d) :
    kernel (1 - τ) (fun z => conj (a z)) = adj (kernel τ a) := by
  funext i j
  rw [kernel_star, sub_sub_cancel]
  rfl

lemma kernel_square (ha : P.S m s a) :
    Ev (kernel weyl (comp weyl (fun z => conj (a z)) a) =
      mm (adj (kernel weyl a)) (kernel weyl a)) := by
  evt [kernel_mm ha.conj ha weyl] with h
  rw [h, ← kernel_adj, show 1 - weyl = weyl by unfold weyl; norm_num]

/-- Gauge-controlled bound on ℓ². -/
def L2 (P : Plan d) (s : ℋ ℝ) (A : ℋ (Z d → Z d → ℂ)) : Prop :=
  ∃ C : ℋ ℝ, P.g.Dom C s ∧ Ev (MatOp (wtR P.R) 0 (wtR P.R) 0 A C)

variable {A B : ℋ (Z d → Z d → ℂ)}

lemma L2.congr (h : L2 P s A) (he : Ev (A = B)) : L2 P s B := by
  obtain ⟨C, hc, hm⟩ := h
  refine ⟨C, hc, ?_⟩
  evt [hm, he]
  rwa [← he]

lemma L2.add (h : L2 P s A) (g : L2 P s B) : L2 P s (A + B) := by
  obtain ⟨C, hc, hm⟩ := h
  obtain ⟨C', hc', hm'⟩ := g
  refine ⟨C + C', hc.add hc', ?_⟩
  evt [hm, hm']
  exact mat_add hm hm'

lemma sqrt_dom {G : Gauge} (h : G.Dom t (s * s)) (ht : Ev (0 ≤ t)) :
    G.Dom (Real.sqrt t) s := by
  apply Dom.trans _ Dom.refl.abs_left
  have g := h.rpow ht (Ev.all (mul_self_nonneg _)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  simpa only [← Real.sqrt_eq_rpow, Real.sqrt_mul_self_eq_abs] using g

lemma l2_const {c : ℋ ℝ} (hc : P.g.Dom c s) :
    L2 P s (kernel weyl (fun _ => (c : ℂ))) :=
  ⟨_, hc.abs_left, Ev.all (by
    intro _
    change MatOp _ _ _ _ (kernel weyl (fun _ => (c : ℂ))) _
    rw [kernel_freq weyl (fun _ => (c : ℂ))]
    exact band_mat (one_le_wtR _) (abs_nonneg _) (by simp))⟩

/-! ## Negative order by repeated squaring -/

lemma l2_neg (ha : P.S m s a) (hm : m < 0) :
    L2 P s (kernel weyl a) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (toll d / -m) (show (1 : ℝ) < 2 by norm_num)
  replace hk := (div_lt_iff₀ (by linarith)).mp hk
  clear hm
  induction k generalizing m s a with
  | zero =>
    have h := crude (ha.order (show m ≤ -toll d by linarith)) weyl 0
    simpa [L2] using h
  | succ k ih =>
    rw [pow_succ] at hk
    obtain ⟨C, hc, h⟩ := (ih (ha.conj.comp ha weyl) (by linarith)).congr (kernel_square ha)
    obtain ⟨_, _, g⟩ := crude ha weyl 0
    refine ⟨_, sqrt_dom hc (h.mono fun h => h.nonneg), ?_⟩
    evt [g, h]
    exact via_square g h (fun _ _ => le_rfl)

/-! ## Completing the square -/

lemma bound0 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℋ (Symb d E)}
    (ha : P.S 0 s a) :
    ∃ c : ℋ ℝ, P.g.Dom c 1 ∧ Ev (∀ z, ‖a z‖ ≤ c * |s|) := by
  obtain ⟨c, hc, hb⟩ := Dom.uniform (x := a) (a := fun _ => s) (p := fun _ => True)
    (G := P.g) (fun z _ => by simpa using ha.val z)
  exact ⟨c, hc, hb.mono fun h z => h.2 z trivial⟩

lemma S_root {f : ℋ (Symb d ℝ)} (hf : P.S 0 (s * s) f)
    (h : Ev (∀ z, s * s ≤ f z)) :
    P.S 0 s (fun z => Real.sqrt (f z)) := by
  by_cases hs : Ev (s = 0)
  · obtain ⟨_, _, hb⟩ := bound0 hf
    refine S.zero.congr ?_
    evt [hs, hb]
    simp [hs] at hb
    funext z
    simp [hb]
  have hp : Ev (∀ z, 0 < f z) := by
    evt [h, Ev.not_iff.mpr hs] with h hs
    exact fun z => (mul_self_pos.mpr hs).trans_le (h z)
  have hl (z : ℋ (X d × X d)) : P.g.Dom (s * s * P.L z.2 ^ (0 : ℝ)) (f z) :=
    Dom.of_le (h.mono fun h => by
      rw [Real.rpow_zero, mul_one, Real.norm_of_nonneg (mul_self_nonneg _)]
      exact (h z).trans (le_abs_self _))
  have g := hf.rpow hp hl (1 / 2)
  simp only [zero_mul, ← Real.sqrt_eq_rpow, abs_mul,
    Real.sqrt_mul_self_eq_abs, abs_abs] at g
  exact g.mono le_rfl Dom.refl.abs_left

private def sqSym (a : Symb d) : Symb d := fun z => conj (a z) * a z

private lemma sq_eq (a : Symb d) (z) : sqSym a z = ((‖a z‖ ^ 2 : ℝ) : ℂ) := by
  rw [sqSym, Complex.conj_mul', Complex.ofReal_pow]

private lemma S_sq (ha : P.S 0 s a) : P.S 0 (s * s) (sqSym a) := by
  simpa using! ha.conj.mul ha

/-- Complete `|a|²` to a constant by adding `|b|²`. We choose the constant
large enough that `b` can be taken by smooth square root (or everything vanishes). -/
private lemma complete_square (ha : P.S 0 s a) :
    ∃ (c : ℋ ℝ) (b : ℋ (Symb d)), P.g.Dom c (s * s) ∧ P.S 0 s b ∧
      Ev (sqSym a + sqSym b = fun _ => (c : ℂ)) := by
  have h := (S_sq ha).re
  obtain ⟨k, hk, hb⟩ := bound0 h
  let c : ℋ ℝ := s * s + k * (s * s)
  have hc : P.g.Dom c (s * s) := Dom.refl.add (by simpa using hk.mul_right (s * s))
  let f : ℋ (Symb d ℝ) := fun z => c - (sqSym a z).re
  have hf : P.S 0 (s * s) f := (S.const' hc).sub h
  have hl : Ev (∀ z, s * s ≤ f z) := by
    evt [hb]
    intro z
    have g := hb z
    rw [abs_of_nonneg (mul_self_nonneg _), Real.norm_eq_abs] at g
    unfold f c
    linarith only [g, le_abs_self (sqSym a z).re]
  refine ⟨_, _, hc, (S_root hf hl).ofReal, ?_⟩
  evt [hl]
  funext z
  have hp := (mul_self_nonneg _).trans (hl z)
  simp only [Pi.add_apply, sq_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hp]
  simp only [f, sq_eq, Complex.ofReal_re]
  push_cast
  ring

/-- Quantization error of one pointwise square, bounded thanks to negative order. -/
private lemma sq_error (ha : P.S 0 s a) :
    ∃ E : ℋ (Z d → Z d → ℂ), L2 P (s * s) E ∧
      Ev (mm (adj (kernel weyl a)) (kernel weyl a) = kernel weyl (sqSym a) + E) := by
  have hr : P.S (-P.gain) (s * s) (comp weyl (fun z => conj (a z)) a - sqSym a) := by
    simpa [compRem] using! ha.conj.compRem ha weyl 1
  refine ⟨_, l2_neg hr (neg_neg_of_pos P.gain_pos), ?_⟩
  evt [kernel_add (S_sq ha) hr weyl, kernel_square ha] with e h
  rw [← e, add_sub_cancel, h]

lemma l2_zero (ha : P.S 0 s a) : L2 P s (kernel weyl a) := by
  obtain ⟨c, b, hc, hb, he⟩ := complete_square ha
  obtain ⟨E, hE, h₁⟩ := sq_error ha
  obtain ⟨F, hF, h₂⟩ := sq_error hb
  have h : L2 P (s * s) (mm (adj (kernel weyl a)) (kernel weyl a) +
      mm (adj (kernel weyl b)) (kernel weyl b)) := by
    refine ((l2_const hc).add (hE.add hF)).congr ?_
    evt [he, h₁, h₂, kernel_add (S_sq ha) (S_sq hb) weyl] with he h₁ h₂ de
    rw [← he, de, h₁, h₂]
    exact add_add_add_comm ..
  obtain ⟨_, hc, h⟩ := h
  obtain ⟨_, _, g⟩ := crude ha weyl 0
  obtain ⟨_, _, g'⟩ := crude hb weyl 0
  refine ⟨_, sqrt_dom hc (h.mono fun h => h.nonneg), ?_⟩
  evt [g, g', h]
  exact via_squares g g' h

/-- Sharp-order matrix bound. -/
lemma cv (ha : P.S m s a) (τ k : ℝ) :
    ∃ C : ℋ ℝ, P.g.Dom C s ∧ Ev (MatOp (wtR P.R) k (wtR P.R) (k - m) (kernel τ a) C) := by
  have hl := s_complexWeight P (k - m)
  have hr := s_complexWeight P (-k)
  have hg := hl.comp ha τ
  have hf := hg.comp hr τ
  simp only [sub_add_cancel, add_neg_cancel, one_mul, mul_one] at hf
  obtain ⟨C, hc, h⟩ := l2_zero (hf.rebase (τ - weyl))
  refine ⟨_, hc, ?_⟩
  evt [h, hf.kernel_rebase τ weyl, kernel_mm hg hr τ, kernel_mm hl ha τ,
    kernel_weight P τ (k - m), kernel_weight P τ (-k)] with h e f g l r
  rw [e, f, g, l, r] at h
  exact via_shift h

/-! ## Synthesis -/

/-- Fourier data of a point mass. Used to deduce a formula for the operator
in physical space by applying the adjoint. -/
def tester (x : X d) : D d := fun i => conj (wave (lat i) x)

lemma tester_has (x : X d) (R : ℝ) {q : ℝ} (h : q < -(d : ℝ) / 2) :
    (torR d R).Has q (tester x) := by
  rw [torR_has]
  exact HasOrder.has (t := 0) ⟨1, zero_le_one, by simp [tester]⟩ (by simpa)

lemma tester_adj (ha : P.S m s a) :
    Ev (∀ (x : X d) j, conj (mv (adj (kernel 0 a)) (tester x) j) =
      wave (lat j) x * a (x, lat j)) := by
  evt [hasSum_mode ha] with h
  intro x j
  simp only [mv, adj, kernel, zero_smul, add_zero, tester, Complex.conj_tsum, map_mul,
    starRingEnd_self_apply]
  rw [← (Equiv.addRight j).tsum_eq, ← ((h (x, lat j)).mul_left (wave (lat j) x)).tsum_eq]
  refine tsum_congr (fun i => ?_)
  simp only [Equiv.coe_addRight, add_sub_cancel_right, lat_add, wave_add_left, mode]
  ring

lemma tester_pair (x : X d) (u : D d) : seqPair (tester x) u = syn u x := by
  simp [tester, seqPair, syn]

lemma sq_of_has {R q : ℝ} {u : D d} (hu : (torR d R).Has q u) :
    Sq (wtR R) q u ((torR d R).norm q u) := hu.bd.toSq

lemma syn_mat {R p q C : ℝ} {A : Z d → Z d → ℂ}
    (h : MatOp (wtR R) p (wtR R) q A C)
    {u : D d} (hu : (torR d R).Has p u) (hq : (d : ℝ) / 2 < q) (x : X d) :
    HasSum (fun j => conj (mv (adj A) (tester x) j) * u j) (syn (mv A u) x) := by
  have ha := sq_of_has hu
  have ht := sq_of_has (tester_has x R (show -q < -(d : ℝ) / 2 by linarith))
  rw [← tester_pair, h.pair_eq ha ht]
  exact ((h.adjoint.sq ht).seqPair_summable h.one_le (by simpa using ha)).hasSum

/-! ## Matrix-valued symbols -/

abbrev Vec (d : ℕ) (R : ℝ) (ι : Type) [Countable ι] :=
  (torR d R).pi ι

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def kernelM (τ : ℝ) (a : MS d ι κ) (p : ι × Z d) (q : κ × Z d) :=
  kernel τ (entry a p.1 q.1) p.2 q.2

lemma opM_mat (R τ : ℝ) (a : MS d ι κ) :
    (Vec d R κ).mat (Vec d R ι) (opM τ a) = kernelM τ a := by
  funext ⟨i, k⟩ ⟨j, l⟩
  change Z d at k l
  let u := (Vec d R κ).basis (j, l)
  have eq (r : κ) (m : Z d) : u r m = unitSeq (j, l) (r, m) := rfl
  change (opM τ a u i) k = kernel τ (entry a i j) k l
  rw [opM, Finset.sum_apply, Finset.sum_eq_single j]
  · rw [op, tsum_eq_single l]
    · rw [eq, unitSeq_self, mul_one]
    · intro m hm
      rw [eq, unitSeq_ne (by simp [hm]), mul_zero]
  · intro r _ hr
    rw [op]
    refine (tsum_congr (g := fun _ => 0) (fun m => ?_)).trans tsum_zero
    rw [eq, unitSeq_ne (by simp [hr]), mul_zero]
  · simp

omit [Fintype ι] [Fintype κ] in
lemma kernelM_adj (τ : ℝ) (a : MS d ι κ) :
    kernelM (1 - τ) (fun z => (a z).conjTranspose) = adj (kernelM τ a) := by
  funext i j
  exact congrFun (congrFun (kernel_adj τ (entry a j.1 i.1)) i.2) j.2

/-- Fixed matrix of operators. -/
lemma fixed_op {G : Gauge} {E F : ℋ Type}
    [∀ [Cur], AddCommGroup E] [∀ [Cur], Module ℂ E]
    [∀ [Cur], AddCommGroup F] [∀ [Cur], Module ℂ F]
    {S : ℋ (HScale E)} {T : ℋ (HScale F)} {s t : ℝ}
    {f : ℋ (ι → κ → E → F)} {r : ℋ ℝ}
    (hf : ∀ i j, G.Op S s T t (f i j) r) :
    G.Op (S.pi κ) s (T.pi ι) t (fun u i => ∑ j, f i j (u j)) r := by
  choose c hc h using hf
  let b : ℋ (ι → κ → ℝ) := fun i j => c i j
  refine ⟨∑ i, ∑ j, b i j, .sum _ (fun i _ => .sum _ (fun j _ => hc i j)), ?_⟩
  have he : Ev (∀ i j, S.Op s T t (f i j) (b i j)) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (h i)
  evt [he]
  have hb (i j) := (he i j).nonneg
  have hr (i) := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hb i j)
  have ht := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hr i)
  rw [← Real.sqrt_mul_self ht]
  refine op_pi_sum ht ht he (fun i => ?_) (fun j => ?_)
  · exact Finset.single_le_sum (fun i _ => hr i) (Finset.mem_univ _)
  · exact Finset.sum_le_sum fun i _ => Finset.single_le_sum (fun j _ => hb i j)
      (Finset.mem_univ _)

lemma has_entry {u : ℋ (κ → D d)} {k : ℝ}
    (hu : Ev ((Vec d P.R κ).Has k u)) (i : κ) :
    Ev ((torR d P.R).Has k (u i)) := hu.mono fun h => h.eval i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl
