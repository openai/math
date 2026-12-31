module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysAction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysActionProof

-- internal

/-!
# A single symmetrizer on a narrow band

Used for Part V purification. In frequency coordinates normalized
by a fixed reference size, through a narrow power range. A small
additional power distortion buys complete absorption of the
off-diagonal costs. Result: `single_good`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action

set_option autoImplicit false

open Fourth ER ER.Raw
open scoped Matrix Matrix.Norms.Elementwise

-- begin internal

section
open Set Filter Topology
open scoped Accelerate FastAdditive

/-! ## Combining the block forms

Give each block a frequency power to cancel the log-frequency drift;
on a narrow band this weight stays close enough to 1. Also give
blocks increasing constant weights (on each member of the family);
then off-diagonal errors are absorbed into a small extra rate.
-/

namespace Single

variable (k : Shape) (H : ℝ) (g : TenF) (n : NormsF) (b : Block)

/-- Small price exponent, increasing by block. -/
def ramp (b : Block) := (20 * b.val : ℝ) * 1e-6

/-- Weight to cancel frequency drift and ramp the block costs. -/
abbrev coeff (p : X 4 × X 4) := H ^ ramp b * freq p.2 ^ (-2 * power k b)

abbrev one (p) := coeff k H b p • fieldQ k b g n p

/-- Combined form, a single symmetrizer. -/
def sumQ (p : X 4 × X 4) := ∑ b, one k H g n b p

lemma transpose (p) : (sumQ k H g n p).transpose = sumQ k H g n p := by
  simp only [sumQ, Matrix.transpose_sum, one, Matrix.transpose_smul, fieldQ, transpose_form']

variable {H g n} {x ξ : X 4}

lemma coeff_pos (c : Cone (g x) ξ) (hH : 0 < H) : 0 < coeff k H b (x, ξ) :=
  mul_pos (Real.rpow_pos_of_pos hH _) (Real.rpow_pos_of_pos c.freq_pos _)

lemma coeff_deriv (H : ℝ) (c : Cone (g x) ξ) :
    ∃ D : X 4 × X 4 →L[ℝ] ℝ, HasFDerivAt (coeff k H b) D (x, ξ) ∧
      D (v g x ξ) = coeff k H b (x, ξ) * (-2 * power k b * logRate g x ξ) := by
  have d := ((c.freq_sm.log c.freq_pos.ne').differentiableAt (by decide))
    |>.hasFDerivAt.comp (x, ξ) (f := Prod.snd) hasFDerivAt_snd
  refine ⟨_,
    (((d.const_mul (-2 * power k b)).exp).const_mul (H ^ ramp b)).congr_of_eventuallyEq ?_, ?_⟩
  · have f := c.freq_sm.continuousAt.comp (x := (x, ξ)) continuousAt_snd
    filter_upwards [f.eventually (lt_mem_nhds c.freq_pos)] with p hp
    simp only [Function.comp_apply, coeff]
    change 0 < freq p.2 at hp
    rw [Real.rpow_def_of_pos hp, mul_comm (Real.log _)]
  · simp only [smul_apply, smul_eq_mul, Function.comp_apply, coeff]
    rw [Real.rpow_def_of_pos c.freq_pos, mul_comm (Real.log _), mul_assoc (H ^ ramp b)]
    rfl

/-- Derivative of one weighted form; the log-frequency correction. -/
lemma change_one (H : ℝ) (c : Cone (g x) ξ) (hg : CAt 1 g x) (hn : CAt 1 n x)
    (s : Frozen) (u) :
    DifferentiableAt ℝ (one k H g n b) (x, ξ) ∧
    changeQ k s g x ξ (one k H g n b) u =
      coeff k H b (x, ξ) * (changeQ k s g x ξ (fieldQ k b g n) u +
        (-2 * power k b * logRate g x ξ) * q k b (g x) (n x) ξ u) := by
  obtain ⟨D, d, e⟩ := coeff_deriv k b H c
  have h := d.smul ((fieldQ_reg k b c hg hn).diff le_rfl).hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  change HasFDerivAt (one k H g n b) _ _ at h
  have hf : fderiv ℝ (one k H g n b) (x, ξ) (v g x ξ) =
      coeff k H b (x, ξ) • fderiv ℝ (fieldQ k b g n) (x, ξ) (v g x ξ) +
        D (v g x ξ) • fieldQ k b g n (x, ξ) :=
    DFunLike.congr_fun h.fderiv _
  rw [changeQ, hf, e]
  simp only [changeQ, energy, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, one, fieldQ, q]
  ring

variable (H g n)

lemma change_sum (c : Cone (g x) ξ) (hg : CAt 1 g x) (hn : CAt 1 n x) (s : Frozen) (u) :
    changeQ k s g x ξ (sumQ k H g n) u = ∑ b, changeQ k s g x ξ (one k H g n b) u := by
  have h : fderiv ℝ (sumQ k H g n) (x, ξ) = ∑ b, fderiv ℝ (one k H g n b) (x, ξ) :=
    fderiv_fun_sum fun b _ => (change_one k b H c hg hn s u).1
  unfold changeQ
  rw [h]
  simp only [energy, sumQ, sum_apply, Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum,
    Finset.sum_add_distrib]

lemma energy_sum (u) :
    energy k (sumQ k H g n (x, ξ)) u =
      ∑ b, coeff k H b (x, ξ) * q k b (g x) (n x) ξ u := by
  simp only [energy, sumQ, one, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_sum, dotProduct_smul, smul_eq_mul, fieldQ, q]

/-- Abstract absorption arithmetic. If the weights `a` increase fast
enough to absorb the constant `C`, we can just lose another `1/2` in the rate. -/
private lemma absorb {z r C : ℝ} (a q p d : Block → ℝ)
    (ha : ∀ b, 0 < a b) (hq : ∀ b, 0 ≤ q b)
    (hd : ∀ b, d b ≤
      2*(z+p b*r+1/2)*q b + C * ∑ j, if b < j then q j else 0)
    (sep : ∀ b j, b < j → 3 * a b * C ≤ a j) :
    ∑ b, a b * (d b + (-2*p b*r)*q b) ≤
      2*(z+1) * ∑ b, a b * q b := by
  let t := ∑ b, a b * q b
  have off b : 3 * a b * C * (∑ j, if b < j then q j else 0) ≤ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split
    · exact mul_le_mul_of_nonneg_right (sep b j ‹_›) (hq j)
    · rw [mul_zero]
      exact mul_nonneg (ha j).le (hq j)
  have one b : a b * (d b + (-2*p b*r)*q b) ≤ 2*(z+1/2)*(a b * q b) + t/3 := by
    linarith only [mul_le_mul_of_nonneg_left (hd b) (ha b).le, off b]
  apply (Finset.sum_le_sum (fun b _ => one b)).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  unfold t
  exact le_of_eq (by push_cast; ring)

lemma damp_nonpos : damp k b (-100) ≤ 0 := by
  unfold damp; split <;> norm_num

variable {H g n}

/-- Derivative bound, given enough separation of weights. -/
lemma test (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H g n s x ξ},
      0 < H → Cone (g x) ξ → Decay s g n x (-100) → conditioning (g x) (n x) ≤ A →
      CAt 2 g x → CAt 0 s.a x → CAt 1 n x →
      (∀ b j, b < j →
        3 * coeff k H b (x, ξ) * (C * cost s g n x (-100) / (1/2)) ≤ coeff k H j (x, ξ)) →
      ∀ u, changeQ k s g x ξ (sumQ k H g n) u ≤
        2 * (scaleRate s g x ξ + 1) * energy k (sumQ k H g n (x, ξ)) u := by
  obtain ⟨C, c, h⟩ := drift' k A
  refine ⟨C, c, fun {H g n s x ξ} hH hc hd hA hg ha hn sep u => ?_⟩
  have hg' : CAt 1 g x := hg.of_le (by decide)
  rw [change_sum _ _ _ _ hc hg' hn, energy_sum]
  simp_rw [fun b => (change_one k b H hc hg' hn s u).2]
  have nn b := hc.q_nn hd.pos k b u
  refine absorb _ _ _ _ (fun b => coeff_pos k b hc hH) nn (fun b => ?_) sep
  apply (h s g n x ξ _ (1/2) hc hd hA hg ha hn ⟨by norm_num, by norm_num⟩ b u).trans
  dsimp only [rate]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_of_nonpos_right (damp_nonpos k b)) _)
      (by norm_num)) (nn b)) _

lemma coercive (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H g n x ξ} {a : ℝ}, Cone (g x) ξ → Positive (n x) →
      conditioning (g x) (n x) ≤ A → 0 ≤ a →
      (∀ b, a*C ≤ coeff k H b (x, ξ)) →
      ∀ u, a * (u ⬝ᵥ u) ≤ energy k (sumQ k H g n (x, ξ)) u := by
  obtain ⟨C, c, h⟩ := form_bounds' k A
  refine ⟨C, c, fun hc hp hA ha sep u => (mul_le_mul_of_nonneg_left ((h hc hp hA).2 u) ha).trans ?_⟩
  rw [← mul_assoc, Finset.mul_sum, energy_sum]
  exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (sep b) (hc.q_nn hp ..)

end Single

namespace Single

/-- Band assumptions, including compactness after frequency normalization. -/
structure Band (K : Scale) (A : ℝ) (g : ℋ TenF) (s : ℋ Frozen) (n : ℋ NormsF)
    (x ξ : ℋ (X 4)) : Prop where
  metric : K.g.Sym ⊤ g x (fun _ => K.val ^ (1e-6 : ℝ)) 1
  norms : K.g.Sym ⊤ n x (fun _ => K.val ^ (1e-6 : ℝ)) 1
  aux : Ev (CAt 0 s.a x)
  aux_bd : K.Bd 1e-6 (s.a x)
  cone : Ev (Cone (g x) ξ)
  hi : K.Bd 1e-6 ξ
  lo : K.Lo (-1e-6) ξ
  decay : Ev (Decay s g n x (-100))
  compact : Ev (conditioning (g x) (n x) ≤ A)

namespace Band
open scoped Dominance VDom

variable {K : Scale} {A : ℝ} {g : ℋ TenF} {s : ℋ Frozen} {n : ℋ NormsF}
  {x ξ : ℋ (X 4)} (h : Band K A g s n x ξ) (k : Shape) (b : Block)
include h

lemma pos : Ev (0 < ‖ξ‖) := h.cone.mono fun hc => norm_pos_iff.mpr hc.ne

private lemma safe : K.g.Safe (states A) (g x, n x, ‖ξ‖⁻¹ • ξ) :=
  .of_compact (compact_states A) (by
    filter_upwards [h.cone, h.decay, h.compact] with _ c d a
    exact in_states (c.scale (inv_ne_zero (norm_ne_zero_iff.mpr c.ne))) d.pos a (unit_norm c.ne))

private lemma f_unit : K.g.Safe (Ioi 0) (freq (‖ξ‖⁻¹ • ξ)) := by
  let f : State → ℝ := fun p => freq p.2.2
  have c : ContinuousOn f (states A) :=
    fun _ hp => (state_freq (states_properties hp).1).continuousAt.continuousWithinAt
  have m : MapsTo f (states A) (Ioi 0) := by
    intro p hp
    have hc : Cone p.1 p.2.2 := (states_properties hp).1
    exact hc.freq_pos
  exact h.safe.map c m

lemma f_bounds : K.Bd 1e-6 (freq ξ) ∧ K.Lo (-1e-6) (freq ξ) := by
  have e : Ev (freq (‖ξ‖⁻¹ • ξ) = |‖ξ‖⁻¹| * freq ξ) := by
    exact Eventually.of_forall (by intros; exact freq_smul ..)
  constructor <;> dominance only [h.f_unit.dom, h.f_unit.dom_one_left, h.hi, h.lo, e]

omit h in
private lemma weight_bounds {z : ℋ ℝ} (hp : Ev (0 < z)) (hi : K.Bd 1e-6 z) (lo : K.Lo (-1e-6) z) :
    K.Bd (ramp b + 3e-6) (K.val ^ ramp b * z ^ (-2 * power k b)) ∧
    K.Lo (ramp b - 3e-6) (K.val ^ ramp b * z ^ (-2 * power k b)) := by
  have d : -2 * power k b = 1 ∨ -2 * power k b = -1 ∨ -2 * power k b = 3 := by
    unfold power; split <;> norm_num
  rcases d with e | e | e <;> rw [e] <;> constructor <;> dominance only [hi, lo, hp]

lemma coeff_bounds :
    K.Bd (ramp b + 3e-6) (coeff k K.val b (x, ξ)) ∧
    K.Lo (ramp b - 3e-6) (coeff k K.val b (x, ξ)) :=
  weight_bounds k b (h.cone.mono fun c => c.freq_pos) h.f_bounds.1 h.f_bounds.2

omit h in
lemma ramp_range : 0 ≤ ramp b ∧ ramp b ≤ 4e-5 := by
  rcases block_cases b with rfl | rfl | rfl <;> norm_num [ramp]

omit h in
lemma ramp_lt {j : Block} (e : b < j) : ramp b + 2e-5 ≤ ramp j := by
  have hj : (b.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show b.val+1 ≤ j.val from e)
  unfold ramp; linarith

omit h in
private lemma grad_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} (hf : K.g.Sym ⊤ f x (fun _ => K.val ^ (1e-6 : ℝ)) 1) :
    K.Bd 1e-6 (grad4 f x) := by
  have q : K.g.Dom (grad4 f x) (K.val ^ (1e-6 : ℝ)) := by
    refine Gauge.Dom.pi (fun i => ?_)
    have a := (hf.pd i (l := 0) le_top).val
    simpa [grad4] using a
  dominance only [q]

lemma cost_bound : K.Bd 2e-6 (cost s g n x (-100)) := by
  unfold cost
  rw [show (2e-6 : ℝ) = 1e-6 * (2 : ℕ) by norm_num]
  have a : K.Bd 1e-6 (1 : ℋ ℝ) := by dominance
  refine ((((a.add (grad_bound h.metric).norm).add (grad_bound h.norms).norm).add
    h.aux_bd.norm).add ?_).pow 2
  dominance

/-- Weight separation on the band. -/
lemma sep (j : Block) (e : b < j) (C : ℝ) :
    Ev (3 * coeff k K.val b (x, ξ) * (C * cost s g n x (-100) / (1/2))
      ≤ coeff k K.val j (x, ξ)) := by
  have pos : Ev (0 < coeff k K.val j (x, ξ)) := by
    exact h.cone.mono fun c => coeff_pos _ _ c K.pos
  vdom [h.cost_bound, (h.coeff_bounds k b).1, (h.coeff_bounds k j).2, ramp_lt b e, pos]

lemma lower (C : ℝ) :
    Ev (K.val ^ (-1e-4 : ℝ) * C ≤ coeff k K.val b (x, ξ)) := by
  have pos : Ev (0 < coeff k K.val b (x, ξ)) := h.cone.mono fun c => coeff_pos _ _ c K.pos
  vdom [(h.coeff_bounds k b).2, pos, (ramp_range b).1]

/-- Coercivity and derivative bound on the band. -/
lemma good :
    Ev (∀ u,
      K.val ^ (-1e-4 : ℝ) * (u ⬝ᵥ u) ≤ energy k (sumQ k K.val g n (x, ξ)) u ∧
      changeQ k s g x ξ (sumQ k K.val g n) u ≤
        2 * (scaleRate s g x ξ + 1) * energy k (sumQ k K.val g n (x, ξ)) u) := by
  obtain ⟨C, _, hc⟩ := test k A
  obtain ⟨B, _, hb⟩ := coercive k A
  have l := eventually_all.mpr (fun b => h.lower k b B)
  have sep := eventually_all.mpr (fun b => eventually_all.mpr (fun j =>
    eventually_all.mpr (fun e => h.sep k b j e C)))
  filter_upwards [l, sep, h.metric.uc 2 le_top, h.norms.uc 1 le_top, h.aux, h.cone,
    h.decay, h.compact] with _ l p g n a c d e u
  exact ⟨hb c d.pos e (Real.rpow_nonneg K.pos.le _) l u, hc K.pos c d e g a n p u⟩

private lemma path_bound (η : ℋ (X 4)) :
    K.g.Drift ⊤ (fun p => (g p.1, n p.1, ‖ξ‖⁻¹ • p.2)) (x, η)
      (fun _ => K.val ^ (1e-5 : ℝ)) 1 := by
  have f : K.g.Fits ⊤ Prod.fst (x, η)
      (fun _ => K.val ^ (1e-5 : ℝ)) (fun _ => K.val ^ (1e-6 : ℝ)) :=
    .of_linear (ContinuousLinearMap.fst ℝ (X 4) (X 4)) (fun i j => by dominance)
  refine (h.metric.comp (x := (x, η)) (f := Prod.fst) f).drift.prodMk
    ((h.norms.comp (x := (x, η)) (f := Prod.fst) f).drift.prodMk ?_)
  refine Gauge.Drift.of_linear (‖ξ‖⁻¹ • ContinuousLinearMap.snd ℝ (X 4) (X 4)) (fun i => ?_)
  simp only [smul_apply]
  dominance only [h.lo]

private lemma near_safe (η : ℋ (X 4)) (he : K.Bd (-0.009) (η-ξ))
    (U : Set State) (ho : IsOpen U) (hs : states A ⊆ U) :
    K.g.Safe U (g x, n x, ‖ξ‖⁻¹ • η) := by
  apply (h.safe.mono hs).perturb ho
  simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  simp only [dist_eq_norm_sub, ← smul_sub]
  dominance only [h.lo, he]

/-- Regularity of symbols built from normalized states, even slightly
off cone. Perturb by a tiny amount into the safe region of any finite order. -/
private lemma inspect (η : ℋ (X 4)) (he : K.Bd (-0.009) (η-ξ))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : State → E)
    (hf : ∀ p, regular p → CAt ⊤ f p) :
    K.g.Sym ⊤ (fun p => f (g p.1, n p.1, ‖ξ‖⁻¹ • p.2)) (x, η)
      (fun _ => K.val ^ (1e-5 : ℝ)) 1 := by
  refine Gauge.Sym.of_fin fun m hm => ?_
  let U := {p | CAt m f p}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun p (hp : CAt m f p) =>
    hp.eventually (by simp)
  have hs := h.near_safe η he U ho (fun p hp =>
    show CAt m f p from (hf p (states_properties hp).1).of_le (by exact_mod_cast hm))
  exact ((h.path_bound η).lower hm).smooth (fun _ hy => hy) hs

/-- Apply `inspect` after scaling frequencies by the fixed central size. -/
private lemma one_sym (η : ℋ (X 4)) (he : K.Bd (-0.009) (η-ξ)) :
    K.g.Sym ⊤ (one k K.val g n b) (x, η)
      (fun _ => K.val ^ (1e-5 : ℝ)) (K.val ^ (1e-4 : ℝ)) := by
  let f (p : State) := (freq p.2.2 ^ (-2 * power k b)) • form k b p.1 p.2.1 p.2.2
  have hf := h.inspect η he f fun _ c =>
    ((state_freq c).rpow contDiffAt_const (Cone.freq_pos c).ne').smul (state_form k b c)
  let a : ℋ ℝ := K.val ^ ramp b * ‖ξ‖ ^ (-2 * power k b)
  have hi : K.Bd 1e-6 ‖ξ‖ := by dominance only [h.hi]
  have lo : K.Lo (-1e-6) ‖ξ‖ := by dominance only [h.lo]
  have bd : K.Bd (ramp b + 3e-6) a := (weight_bounds k b h.pos hi lo).1
  have dom : K.g.Dom a (K.val ^ (1e-4 : ℝ)) := by vdom [bd, (ramp_range b).2]
  refine (((Gauge.Sym.const dom).smul hf).mono (by dominance)).congr ?_
  filter_upwards [h.pos] with i hp
  refine Eventually.of_forall fun p => ?_
  unfold one coeff f a fieldQ
  dsimp only
  rw [form_smul' _ _ _ _ _ (inv_ne_zero hp.ne'), smul_smul, mul_assoc,
    ← Real.mul_rpow hp.le (show 0 ≤ freq (‖ξ‖⁻¹ • p.2) from Real.sqrt_nonneg _), freq_smul,
    abs_of_pos (inv_pos.mpr hp), mul_inv_cancel_left₀ hp.ne']

lemma sum_sym (η : ℋ (X 4)) (he : K.Bd (-0.009) (η-ξ)) :
    K.g.Sym ⊤ (sumQ k K.val g n) (x, η)
      (fun _ => K.val ^ (1e-5 : ℝ)) (K.val ^ (1e-4 : ℝ)) :=
  Gauge.Sym.sum _ (fun b _ => h.one_sym k b η he)

end Band
end Single

end

-- end internal

variable (K : Scale) (k : Shape)

/-- Sum of squared block norms with frequency weights and a small price ramp. -/
public def single (g : ℋ TenF) (n : ℋ NormsF) :
    ℋ (X 4 × X 4 → Matrix k.Idx k.Idx ℝ) :=
  fun p => ∑ b : Block, (K.val ^ ((20 * b.val : ℝ) * 1e-6) *
    freq p.2 ^ (-2 * power k b)) • form k b (g p.1) (n p.1) p.2

public theorem transpose_single (g : ℋ TenF) (n : ℋ NormsF) [Cur] (p : X 4 × X 4) :
    (single K k g n p).transpose = single K k g n p := /-impl-/
  Single.transpose k K.val g n p

/-- Control of the single symmetrizer. Coercivity and symbol bounds
(with a little room in frequency for the latter); growth along
displacement costs only the physical scale rate plus 1. -/
public theorem single_good (g : ℋ TenF) (s : ℋ Frozen) (n : ℋ NormsF) (x ξ : ℋ (X 4))
    (hg : K.g.Sym ⊤ g x (fun _ => K.val ^ (1e-6 : ℝ)) 1)
    (hn : K.g.Sym ⊤ n x (fun _ => K.val ^ (1e-6 : ℝ)) 1)
    (ha : Ev (CAt 0 s.a x)) (hsa : K.Bd 1e-6 (s.a x))
    (hc : Ev (Cone (g x) ξ)) (hu : K.Bd 1e-6 ξ) (hl : K.Lo (-1e-6) ξ)
    (hd : Ev (s.Damped g n x))
    (hb : ∃ A : ℝ, Ev (conditioning (g x) (n x) ≤ A)) :
    (∀ η : ℋ (X 4), K.Bd (-0.009) (η - ξ) →
      K.g.Sym ⊤ (single K k g n) (x, η) (fun _ => K.val ^ (1e-5 : ℝ))
        (K.val ^ (1e-4 : ℝ))) ∧
    Ev (∀ u,
      let Q := fun p : X 4 × X 4 => single K k g n p
      K.val ^ (-1e-4 : ℝ) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q (x, ξ) *ᵥ u) ∧
      u ⬝ᵥ (fderiv ℝ Q (x, ξ) (v g x ξ) *ᵥ u) +
        2 * (u ⬝ᵥ (Q (x, ξ) *ᵥ (Wave.gen (k.wave s g) x ξ *ᵥ u))) ≤
        2 * (scaleRate s g x ξ + 1) * (u ⬝ᵥ (Q (x, ξ) *ᵥ u))) := /-impl-/ by
  obtain ⟨A, hb⟩ := hb
  have h : Single.Band K A g s n x ξ :=
    ⟨hg, hn, ha, hsa, hc, hu, hl, hd.mono fun d => decay_strict' d, hb⟩
  exact ⟨h.sum_sym k, h.good k⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action
