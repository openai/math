module

public import OAI.NumberTheory.BSD.C02.Landing.Airplay
public import OAI.NumberTheory.BSD.C02.Landing.Empirical
public import OAI.NumberTheory.BSD.C02.Spray.Kit
public import OAI.NumberTheory.BSD.C02.Pair.API
import OAI.NumberTheory.BSD.C02.Studio.PanelMore
import OAI.NumberTheory.BSD.C02.MatMore
import OAI.NumberTheory.HeckeWeil.T.Score.Direct
import OAI.NumberTheory.HeckeWeil.T.Score.Reindex

/-!
# Exponential formula on a scored basis

Contraction at separation j of two center tapes, in mutually dual column
bases, contracts to a diagonal whose price is given by direct sum.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Landing

open Filter MeasureTheory HeckeWeil.T
open scoped Topology BigOperators Classical

variable {I : Type 1} {K : Type} [Field K] {c : Canvas I K}
variable {A B : Row I}

private theorem contract_flute (g : Change c.toAtmos A B) (p q : Pitch A)
    (j : ℝ) (i : I) (x y : A i) :
    Spit.contract j (flute g.symm.transpose p i) (flute g q i) (x,y) =
      if x = y then 1 else 0 := by
  change (g.inv * g.hom) i x y = _
  rw [g.inv_hom, Mat.one_apply, Matrix.one_apply]

private theorem ghz_embed (g : Change c.toAtmos A B) (p q : Pitch A)
    (j : ℝ) (i : I) :
    c.score i _ (Spit.contract j (flute g.symm.transpose p i) (flute g q i)) =
      (c.price i).score (ghzView {0,wall j} (A i))
        ((p+q) i) (fun _ => 1) := by
  unfold Canvas.score
  symm
  apply (c.price i).sc_embed (fun x => (x,x)) (fun _ _ h => (Prod.mk.inj h).1)
  · intro s x y
    change (s ∈ ({0,wall j} : Finset Arena2) → x = y) ↔
      (∀ a, a + wall j = s → a = 0 → x = y) ∧ (s = 0 → x = y)
    simp
    constructor
    · intro h
      exact ⟨by rintro a rfl rfl; simpa using h, fun e => h (.inl e)⟩
    · rintro ⟨h,k⟩ (e|e)
      · exact k e
      · exact h 0 (by rw [zero_add,e]) rfl
  · exact fun _ _ => rfl
  · intro x; rw [contract_flute, ite_eq_left rfl]
  · rintro ⟨x,y⟩ hn
    rw [contract_flute] at hn
    split at hn
    · subst y; exact ⟨x,rfl⟩
    · exact (hn rfl).elim

theorem score_flute (g : Change c.toAtmos A B) (p q : Pitch A)
    {j : ℝ} (hj : 0 < j) (i : I) :
    c.score i _ (Spit.contract j (flute g.symm.transpose p i) (flute g q i)) =
      ↑(j * Real.log (𝔼 x, Real.exp ((p+q) i x / j)) +
        j * Real.log (Fintype.card (B i))) := by
  rw [ghz_embed, Price.ghz_score _ (Finset.insert_nonempty ..), width_pair,
    Tariff.c_nonarch _ (c.na i), add_zero, dist_zero_left, wall.norm_map,
    Real.norm_eq_abs, abs_of_pos hj]
  simp only [Tariff.scalar_one, zero_add]
  rw [ExtendedRiemannHypothesis.soft, ite_eq_right hj.ne']
  simp only [ExtendedRiemannHypothesis.scaleBot_coe, ExtendedRiemannHypothesis.expBot_coe, ← div_eq_inv_mul]
  rw [ExtendedRiemannHypothesis.logBot, ite_eq_right (by positivity), ExtendedRiemannHypothesis.scaleBot_coe, Finset.expect_eq_sum_div_card,
    Real.log_div (by positivity) (by positivity), mul_sub, Finset.card_univ,
    g.card, sub_add_cancel]

theorem Empirical.exp_pos {I' : Type*} {A' : Row I'} {l : Filter I'} {p : Pitch A'} {μ : Measure ℝ}
    (h : Empirical l p μ) (j : ℝ) : 0 < ∫ x, Real.exp (x/j) ∂μ := by
  have := h.prob
  rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) (h.int (by fun_prop))]
  simp [Function.support, Real.exp_ne_zero]

variable [CharZero K]

theorem emit_flute_zero {a : Atmos I K} [a.Air] {D : Catalog Arena2}
    (r : Read a D) {g : Change a A B} (hg : g.Integral) :
    r.emit 1 (flute g 0) = r.P.o 1 B := by
  let z := (0 : Pitch A).spin a
  have hz : z.change.Integral :=
    ⟨z.weigh (fun _ _ => le_refl _), z.inv.weigh fun _ _ => (neg_zero).le⟩
  rw [emit_flute r g z, r.P.act_o _ (hz.trans hg)]

variable [c.toAtmos.Air] {D : Catalog Arena2} {lo : Ink c D} {hi : ℝ → Ink c D}
variable (s : Sprayer lo hi)

/-- Exact pairing of opposite column systems. -/
theorem flute_aligned [PairAPI] (g : Change c.toAtmos A B) (p : Pitch A) :
    s.B.Aligned
      (s.L.emit 1 (flute g.symm.transpose (-p)))
      (s.R.emit 1 (flute g p)) := by
  let z := p.spin c.toAtmos
  have hz : z.inv.change = z.change.symm.transpose := by
    apply Change.ext; apply Mat.ext
    intro i
    exact (Matrix.diagonal_transpose _).symm
  rw [emit_flute _ _ z, emit_flute _ _ z.inv, hz,
    ← Change.transpose_trans, ← Change.symm_trans_eq]
  exact s.B.effects.aligned_act _ (s.B.effects.aligned_o ..)

/-- Left tape against origin. Scaled version in terms of unscaled empirical law. -/
theorem flute_voice {g : Change c.toAtmos A B} (hg : g.Integral)
    {p : Pitch A} {μ : Measure ℝ} (h : Empirical c.U p μ)
    {j t : ℝ} (hj : 0 < j) (ht : 0 < t) :
    s.B.q (j*t)
      (s.L.emit 1 (flute g.symm.transpose (t • p)))
      (s.R.P.o 1 B) =
    ↑(t * (j * Real.log (∫ x, Real.exp (x/j) ∂μ))) := by
  rw [← emit_flute_zero s.R hg, s.q_ordinary (mul_pos hj ht)]
  have hm : Tendsto (fun i => 𝔼 x, Real.exp (p i x / j)) c.U
      (𝓝 (∫ x, Real.exp (x/j) ∂μ)) :=
    h.tends (f := fun y => Real.exp (y/j)) (by fun_prop)
  rw [← mul_assoc, mul_comm t j]
  refine tendsto_nhds_unique (Cost.tendsto_stB_mkB ..)
    ((EReal.tendsto_coe.mpr ((hm.log (h.exp_pos j).ne').const_mul (j*t))).congr fun i => ?_)
  rw [Canvas.reward, score_flute _ _ _ (mul_pos hj ht),
    ← WithBot.coe_add, add_neg_cancel_right, Cost.toE_coe]
  simp only [Pitch.add_apply, Pitch.smul_apply, Pitch.zero_apply, add_zero, mul_comm j t,
    mul_div_mul_left _ _ ht.ne']

end OAI.NumberTheory.BSD.C02.Landing
