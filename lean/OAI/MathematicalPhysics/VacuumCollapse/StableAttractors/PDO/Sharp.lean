module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierOffset
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl.WickProof -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom

-- internal

/-!
# Sharp Gårding and sharp norm bounds

For the lower bound we require pointwise non-negative real part (not necessarily Hermitian).
The norm bounds follow by applying the quadratic form bound at the appropriate order.
The estimates are uniform with the indicated gauge controlling the constant at the error
order.
See the final four lemmas for statements (vector Fourier coefficients, component scales
combined in ℓ²; `HScale.pair` conjugates the first argument).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO

set_option autoImplicit false

noncomputable section

open Torus Gauge
open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {d : ℕ} {P : Plan d} {m : ℝ} {s : ℋ ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

local notation "V" => HScale.pi (torR d P.R)

-- begin internal

namespace Impl

open HScale Plan

variable {n : ℝ} {t : ℋ ℝ} {ν : Type} [Fintype ν]

/-- A principal symbol and an exact symbol, with error one pair lower. -/
structure Lead (P : Plan d) (m : ℝ) (s : ℋ ℝ) (a e : ℋ (MS d ι κ)) : Prop where
  main : P.S m s a
  err : P.S (m - P.gain) s (e - a)

variable {a e : ℋ (MS d ι κ)}

lemma lead (ha : P.S m s a) : Lead P m s a a :=
  ⟨ha, by simp only [sub_self]; exact S.zero⟩

lemma Lead.full (h : Lead P m s a e) : P.S m s e :=
  ((h.err.order (sub_le_self _ P.gain_pos.le)).add h.main).congr
    (Ev.all (sub_add_cancel ..))

lemma Lead.update (h : Lead P m s a e) {e' : ℋ (MS d ι κ)}
    (g : P.S (m - P.gain) s (e' - e)) : Lead P m s a e' :=
  ⟨h.main, (g.add h.err).congr (Ev.all (sub_add_sub_cancel ..))⟩

lemma Lead.sub (h : Lead P m s a e) {b f : ℋ (MS d ι κ)} (g : Lead P m s b f) :
    Lead P m s (a - b) (e - f) :=
  ⟨h.main.sub g.main, (h.err.sub g.err).congr (Ev.all (sub_sub_sub_comm ..))⟩

lemma Lead.rebase (h : Lead P m s a e) (τ : ℝ) :
    Lead P m s a (rebaseM τ e) := by
  apply h.update
  simpa [rebaseRemM] using! h.full.rebaseRemM τ 1

lemma Lead.comp (h : Lead P m s a e) {b f : ℋ (MS d κ ν)}
    (g : Lead P n t b f) (τ : ℝ) :
    Lead P (m + n) (s * t) (fun z => a z * b z) (compM τ e f) := by
  refine Lead.update (e := fun z => e z * f z) ⟨h.main.mat_mul g.main, ?_⟩ ?_
  · refine (((h.err.mat_mul g.full).order (by linarith)).add
      ((h.main.mat_mul g.err).order (by linarith))).congr (Ev.all ?_)
    intro
    funext z
    simp [Matrix.sub_mul, Matrix.mul_sub]
  · simpa [compRemM] using! h.full.compRemM g.full τ 1

/-! ## Energy pairing -/

def form (P : Plan d) [Cur] (τ : ℝ) (a : MS d ι ι) (u : ι → D d) : ℝ :=
  ((Vec d P.R ι).pair u (opM τ a u)).re

section
variable {a b : ℋ (MS d ι ι)}

lemma form_add (ha : P.S m s a) (hb : P.S m s b) (τ : ℝ) {k : ℝ} (hk : m ≤ 2 * k) :
    Ev (∀ u, (V ι).Has k u → form P τ (a + b) u = form P τ a u + form P τ b u) := by
  refine Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => ?_
  evt [ha.opM_add_left hb τ hu, ha.opM_has τ hu, hb.opM_has τ hu, hu] with e ha hb hu
  have h : -k ≤ k - m := by linarith
  rw [form, e, hu.pair_add_right (ha.lower h) (hb.lower h)]
  rfl

lemma form_diff (ha : P.S m s a) (hb : P.S m s b) (τ : ℝ) {k : ℝ} (hk : m ≤ 2 * k) :
    Ev (∀ u, (V ι).Has k u → form P τ (a - b) u = form P τ a u - form P τ b u) := by
  evt [form_add (ha.sub hb) hb τ hk] with e
  intro u hu
  rw [eq_sub_iff_add_eq, ← e u hu, sub_add_cancel]

lemma form_rebase (ha : P.S m s a) (τ : ℝ) :
    Ev (form P 0 (rebaseM τ a) = form P τ a) := by
  evt [ha.opM_rebaseM τ 0] with e
  rw [sub_zero] at e
  unfold form
  rw [e]

lemma form_upper (ha : P.S m s a) (τ : ℝ) :
    ∃ C : ℋ ℝ, P.g.Dom C s ∧ Ev (0 ≤ C ∧ ∀ u, (V ι).Has (m / 2) u →
      form P τ a u ≤ C * (V ι).norm (m / 2) u ^ 2) := by
  obtain ⟨_, hc, h⟩ := ha.opM_bound τ (m / 2)
  refine ⟨_, hc, ?_⟩
  evt [h]
  rw [show m / 2 - m = -(m / 2) by ring] at h
  exact ⟨h.nonneg, fun u hu => (Complex.re_le_norm _).trans
    ((hu.bd.pair_norm_le (h.bd hu.bd)).trans_eq (by ring))⟩

/-- Gårding at the principal-symbol level. Use the positive quantization of the
principal symbol, then subtract the lower-order correction using CV. -/
lemma garding (h : Lead P m s a b) (τ : ℝ)
    (ha : Ev (∀ z, acc (a z))) :
    ∃ C : ℋ ℝ, P.g.Dom C s ∧ Ev (0 ≤ C ∧
      ∀ u, (V ι).Has (m / 2) u →
        -C * (V ι).norm ((m - P.gain) / 2) u ^ 2 ≤ form P τ b u) := by
  obtain ⟨c, r, hr, he, hc⟩ := positiveQuant h.main ha
  have g := h.rebase τ
  have herr : (P.atRates r).S (m - P.gain) s (c - rebaseM τ b) :=
    (he.sub (g.err.atRates hr)).congr (Ev.all (by intro; abel))
  obtain ⟨C, hC, hupper⟩ := form_upper herr 0
  have lm : m - P.gain ≤ m := sub_le_self _ P.gain_pos.le
  refine ⟨C, hC, ?_⟩
  evt [hc, hupper, form_rebase h.full τ,
    form_add (herr.order lm) (g.full.atRates hr) 0
      (show m ≤ 2 * (m / 2) by linarith)] with hc hupper e f
  refine ⟨hupper.1, fun u hu => ?_⟩
  have hl : 0 ≤ form (P.atRates r) 0 c u := hc u hu
  have hub := hupper.2 u (hu.lower (by linarith only [lm]))
  rw [← e, neg_mul]
  specialize f u hu
  rw [sub_add_cancel] at f
  exact (neg_le_neg hub).trans (neg_le_iff_add_nonneg'.mpr (hl.trans_eq f))

end

lemma pair_weight {E : Type} [AddCommGroup E] [Module ℂ E] (H : HScale E) (k b : ℝ)
    {x y : E} (h : ∀ i, H.read y i = ((b * H.w i ^ (2 * k) : ℝ) : ℂ) * H.read x i) :
    (H.pair x y).re = b * H.norm k x ^ 2 := by
  rw [← Complex.ofReal_re (b * _)]
  congr 1
  rw [HScale.pair, HScale.norm_sq, ← tsum_mul_left, Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  rw [h, mul_left_comm, Complex.conj_mul',
    show H.w i ^ (2 * k) = (H.w i ^ k) ^ 2 by
      rw [two_mul, Real.rpow_add (zero_lt_one.trans_le (H.one_le i)), sq]]
  push_cast
  ring

section
open scoped Classical

/-- Symbol of (a multiple of) the squared Sobolev norm at order `k`. -/
def energy (P : Plan d) (ι : Type) (k : ℝ) [Cur] (b : ℝ) : MS d ι ι :=
  fun z => ((b * P.L z.2 ^ (2 * k) : ℝ) : ℂ) • 1

lemma energy_S (k : ℝ) {b : ℋ ℝ} (h : P.g.Dom b s) :
    P.S (2 * k) s (energy P ι k b) := by
  simpa [-Complex.ofReal_mul] using! ((S.const' h).mul (P.s_weight (2 * k))).ofReal.smul
    (S.one (E := Matrix ι ι ℂ))

lemma energy_form [Cur] (k τ b : ℝ) (h : 1 ≤ P.R) (u : ι → D d) :
    form P τ (energy P ι k b) u = b * (V ι).norm k u ^ 2 := by
  refine pair_weight _ _ _ (fun ⟨i, l⟩ => ?_)
  change opM τ _ u i l = ((b * wtR _ l ^ _ : ℝ) : ℂ) * u i l
  erw [wtR, max_eq_right h, ← L]
  simpa [Matrix.one_apply, -Complex.ofReal_mul] using!
    congrFun (congrFun (opM_freq τ
      (fun ξ => ((b * P.L ξ ^ (2 * k) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) u) i) l

lemma dot_self (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

lemma acc_energy [Cur] (k b : ℝ) (A : Matrix ι κ ℂ) (z : X d × X d)
    (hz : 0 < P.L z.2) (h : ∀ v, ∑ i, ‖A.mulVec v i‖ ^ 2 ≤
      (b * P.L z.2 ^ m) ^ 2 * ∑ j, ‖v j‖ ^ 2) :
    acc (energy P κ k (b ^ 2) z -
      A.conjTranspose * (energy P ι (k - m) 1 z * A)) := by
  intro v
  unfold energy
  rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec _ A.conjTranspose, ← Matrix.star_mulVec]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dot_self,
    one_mul, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
  rw [sub_nonneg]
  refine (mul_le_mul_of_nonneg_left (h v) (by positivity)).trans_eq ?_
  rw [← mul_assoc, mul_pow, ← Real.rpow_mul_natCast hz.le, mul_left_comm _ (b ^ 2),
    ← Real.rpow_add hz]
  push_cast
  ring_nf

/-- Represent squared Sobolev norm of Op-output by a symbol, with control of its
principal symbol. -/
lemma square_energy (ha : P.S m s a) (k τ : ℝ) :
    ∃ f : ℋ (MS d κ κ), Lead P (2 * k) (s ^ 2)
      (fun z => (a z).conjTranspose * (energy P ι (k - m) 1 z * a z)) f ∧
    Ev (∀ u, (V κ).Has k u →
      form P τ f u = (V ι).norm (k - m) (opM τ a u) ^ 2) := by
  have hw := energy_S (P := P) (ι := ι) (k - m) (b := 1) Dom.refl
  have hl := (lead ha.conjTranspose).rebase (1 - τ - τ)
  have hr := (lead hw).comp (lead ha) τ
  have hg := hl.comp hr τ
  rw [show m + (2 * (k - m) + m) = 2 * k by ring] at hg
  simp only [one_mul, ← sq] at hg
  refine ⟨_, hg, Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => ?_⟩
  have hp := ha.opM_pair τ hu (hw.opM_has τ (ha.opM_has τ hu)) (by linarith)
  evt [hl.full.opM_compM hr.full τ hu, hw.opM_compM ha τ hu,
    ha.conjTranspose.opM_rebaseM (1 - τ) τ, hp, P.one_le_R] with e h g p hR
  rw [form, e, h, g, ← HScale.pair_conj, ← p, HScale.pair_conj]
  exact (energy_form (k - m) τ 1 hR _).trans (one_mul _)

end

/-! ## Scalar specialization -/

def box (a : Symb d) : MS d Unit Unit :=
  fun z => Matrix.of fun _ _ => a z

lemma box_S {a : ℋ (Symb d)} (ha : P.S m s a) : P.S m s (box a) :=
  S.of_entry fun _ _ => ha

lemma box_op (a : Symb d) (u : Unit → D d) (τ : ℝ) :
    opM τ (box a) u () = op τ a (u ()) := by
  rw [opM, Fintype.sum_unique]
  rfl

lemma box_acc {a : Symb d} {z : X d × X d} (h : 0 ≤ (a z).re) :
    acc (box a z) := by
  intro v
  simp only [box, dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_unique, Pi.star_apply,
    Complex.star_def]
  rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_re]
  rw [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  positivity

lemma box_sharp {a : Symb d} {z : X d × X d} {b : ℝ} (h : ‖a z‖ ≤ b)
    (v : Unit → ℂ) :
    ∑ i, ‖(box a z).mulVec v i‖ ^ 2 ≤ b ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  simp only [box, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_unique, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) (sq_nonneg _)

lemma box_norm (R k : ℝ) (u : Unit → D d) :
    (Vec d R Unit).norm k u = (torR d R).norm k (u ()) := by
  apply congrArg Real.sqrt
  exact ((Equiv.uniqueProd (Z d) Unit).symm.tsum_eq _).symm

lemma box_pair (R : ℝ) (u v : Unit → D d) :
    (Vec d R Unit).pair u v = (torR d R).pair (u ()) (v ()) :=
  ((Equiv.uniqueProd (Z d) Unit).symm.tsum_eq _).symm

lemma box_has {R k : ℝ} {u : D d} (hu : (torR d R).Has k u) :
    (Vec d R Unit).Has k (fun _ => u) :=
  pi_has_finite.mpr fun _ => hu

end Impl

open Impl

-- end internal

/-! ## Main results -/

namespace Plan

local notation "H" => torR d P.R

/-- Sharp Gårding (matrix symbols). -/
public lemma S.gardingM {a : ℋ (Symb d (Matrix ι ι ℂ))}
    (ha : P.S m s a) (τ : ℝ)
    (h : Ev (∀ z v, 0 ≤ (dotProduct (star v) ((a z).mulVec v)).re)) :
    ∃ C : ℋ ℝ, P.g.Dom C s ∧ Ev (0 ≤ C ∧
      ∀ u, (V ι).Has (m / 2) u →
        -C * (V ι).norm ((m - P.gain) / 2) u ^ 2 ≤ ((V ι).pair u (opM τ a u)).re) := /-impl-/
  garding (lead ha) τ h

/-- Sharp Gårding (scalar symbols). -/
public lemma S.garding {a : ℋ (Symb d)}
    (ha : P.S m s a) (τ : ℝ)
    (h : Ev (∀ z, 0 ≤ (a z).re)) :
    ∃ C : ℋ ℝ, P.g.Dom C s ∧ Ev (0 ≤ C ∧
      ∀ u, (H).Has (m / 2) u →
        -C * (H).norm ((m - P.gain) / 2) u ^ 2 ≤ ((H).pair u (op τ a u)).re) := /-impl-/ by
  obtain ⟨_, hc, g⟩ := (box_S ha).gardingM τ (h.mono fun h z => box_acc (h z))
  refine ⟨_, hc, ?_⟩
  evt [g]
  refine ⟨g.1, fun u hu => ?_⟩
  have hh := g.2 _ (box_has hu)
  rw [box_norm, box_pair, box_op] at hh
  exact hh

/-- Pointwise symbol bound transfers to operator norm up to lower-order error
(rectangular matrix symbols). -/
public lemma S.sharpM {a : ℋ (Symb d (Matrix ι κ ℂ))}
    (ha : P.S m s a) (τ k : ℝ) (b : ℋ ℝ)
    (h : Ev (∀ z v, ∑ i, ‖(a z).mulVec v i‖ ^ 2 ≤
      (b * P.L z.2 ^ m) ^ 2 * ∑ j, ‖v j‖ ^ 2)) :
    ∃ C : ℋ ℝ, P.g.Dom C (s ^ 2) ∧ Ev (0 ≤ C ∧
      ∀ u, (V κ).Has k u →
        (V ι).norm (k - m) (opM τ a u) ^ 2 ≤
          b ^ 2 * (V κ).norm k u ^ 2 + C * (V κ).norm (k - P.gain / 2) u ^ 2) := /-impl-/ by
  -- We can assume that even `b` is controlled by `s`, else CV is enough.
  obtain ⟨D, hd, hop⟩ := ha.opM_bound τ k
  by_cases hb : Ev (D ≤ |b|)
  · refine ⟨0, Dom.zero, ?_⟩
    evt [hop, hb]
    refine ⟨le_rfl, fun u hu => ?_⟩
    rw [zero_mul, add_zero, ← sq_abs b, ← mul_pow]
    exact pow_le_pow_left₀ (HScale.norm_nonneg ..)
      ((hop.norm_le hu).trans (mul_le_mul_of_nonneg_right hb (HScale.norm_nonneg ..))) _
  have db : P.g.Dom b s := by
    apply Dom.trans _ hd
    apply Dom.of_le
    evt [Ev.not_iff.mpr hb] with hb
    exact (le_of_not_ge hb).trans (le_abs_self _)
  -- Apply Gårding to the difference of `b²` input energy and the output energy.
  obtain ⟨f, hf, he⟩ := square_energy ha k τ
  have hegy := energy_S (ι := κ) k (db.pow 2)
  obtain ⟨C, hc, hlow⟩ := Impl.garding ((lead hegy).sub hf) τ (by
    evt [h, P.one_le_R] with h hR
    exact fun z => acc_energy k b _ z
      (zero_lt_one.trans_le (hR.trans (P.R_le_L _))) (h z))
  refine ⟨_, hc, ?_⟩
  rw [show 2 * k / 2 = k by ring, show (2 * k - P.gain) / 2 = k - P.gain / 2 by ring] at hlow
  evt [hlow, form_diff hegy hf.full τ le_rfl, he, P.one_le_R] with h g e hR
  refine ⟨h.1, fun u hu => ?_⟩
  have h := h.2 u hu
  rw [g u hu, energy_form _ _ _ hR, e u hu] at h
  linarith only [h]

/-- Operator norm bound (scalar symbols). -/
public lemma S.sharp {a : ℋ (Symb d)}
    (ha : P.S m s a) (τ k : ℝ) (b : ℋ ℝ)
    (h : Ev (∀ z, ‖a z‖ ≤ b * P.L z.2 ^ m)) :
    ∃ C : ℋ ℝ, P.g.Dom C (s ^ 2) ∧ Ev (0 ≤ C ∧
      ∀ u, (H).Has k u →
        (H).norm (k - m) (op τ a u) ^ 2 ≤
          b ^ 2 * (H).norm k u ^ 2 + C * (H).norm (k - P.gain / 2) u ^ 2) := /-impl-/ by
  obtain ⟨_, hc, g⟩ := (box_S ha).sharpM τ k b (h.mono fun h z => box_sharp (h z))
  refine ⟨_, hc, ?_⟩
  evt [g]
  refine ⟨g.1, fun u hu => ?_⟩
  have hh := g.2 _ (box_has hu)
  rw [box_norm, box_op, box_norm, box_norm] at hh
  exact hh

end Plan

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO
