module

public import OAI.Analysis.Langlands.Age.Mollify
public import OAI.Analysis.Langlands.Age.Note
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import OAI.NumberTheory.Langlands.LieInstance

/-!
# Positive spectral annihilators by Rademacher averages

Finite averages, with subgaussian tails ensuring all exponential moments.
-/

public section
noncomputable section

open MeasureTheory Filter Multiplicative Set
open scoped Topology

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

structure Walk where
  I : Type
  fin : Fintype I
  p : I → ℝ
  x : I → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

attribute [instance] Walk.fin

namespace Walk

variable (W : Walk)

/-- Log-MGF proxy d. -/
@[expose] def Cost (d : ℝ) : Prop :=
  ∀ c : ℝ, (∑ i, W.p i * Real.exp (c * W.x i)) ≤ Real.exp (c^2 * d)

@[expose] def symbol (t : ℝ) : ℂ :=
  ∑ i, W.p i * timeChar t (ofAdd (W.x i))

@[expose] def fee (t : ℝ) : ℝ := (Real.pi/(2*t))^2/2

theorem fee_nonneg (t : ℝ) : 0 ≤ fee t := by unfold fee; positivity

theorem norm_symbol (t : ℝ) : ‖W.symbol t‖ ≤ 1 := calc
  _ ≤ ∑ i, ‖(W.p i : ℂ) * timeChar t (ofAdd (W.x i))‖ := norm_sum_le ..
  _ = 1 := by simp [abs_of_nonneg, W.nonneg,W.total]

private def step (a : ℝ) : Walk where
  I := W.I × Bool
  fin := inferInstance
  p i := W.p i.1 / 2
  x i := W.x i.1 + if i.2 then a else -a
  nonneg i := div_nonneg (W.nonneg i.1) (by norm_num)
  total := by simp only [Fintype.sum_bool,add_halves,Fintype.sum_prod_type,W.total]

private lemma step_symbol (a t : ℝ) :
    (W.step a).symbol t =
      W.symbol t * ((timeChar t (ofAdd a) + timeChar t (ofAdd (-a))) / 2) := by
  change (∑ i : W.I × Bool, (↑(W.p i.1 / 2) : ℂ) *
    timeChar t (ofAdd (W.x i.1 + if i.2 then a else -a))) = _
  simp only [symbol,Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

private lemma step_cost (a : ℝ) {d} (h : W.Cost d) :
    (W.step a).Cost (a^2/2+d) := by
  intro c
  calc
    _ = Real.cosh (c*a) * ∑ i, W.p i * Real.exp (c * W.x i) := by
      change (∑ i : W.I × Bool, W.p i.1 / 2 *
        Real.exp (c * (W.x i.1 + if i.2 then a else -a))) = _
      simp only [Fintype.sum_prod_type,Fintype.sum_bool,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_add, Real.exp_add,Real.cosh_eq]
      ring
    _ ≤ Real.exp ((c*a)^2/2) * Real.exp (c^2 * d) :=
      mul_le_mul (Real.cosh_le_exp_half_sq _) (h c)
        (Finset.sum_nonneg fun i _ => mul_nonneg (W.nonneg i) (by positivity)) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem zeros {ι : Type*} (s : Finset ι) (t : ι → ℝ) (h : ∀ i ∈ s, t i ≠ 0) :
    ∃ W : Walk, W.Cost (∑ i ∈ s, fee (t i)) ∧ ∀ i ∈ s, W.symbol (t i) = 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨⟨Unit,inferInstance,fun _ => 1,fun _ => 0,fun _ => zero_le_one,by simp⟩,?_,by simp⟩
    intro c
    change (∑ _ : Unit, 1 * Real.exp (c * 0)) ≤ _
    simp
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    obtain ⟨W,hc,hz⟩ := ih h.2
    let a := Real.pi/(2 * t i)
    rw [Finset.sum_insert hi]
    refine ⟨_,step_cost W a hc,?_,fun j hj => by rw [step_symbol,hz j hj,zero_mul]⟩
    have e : Complex.I * t i * a = (Real.pi:ℂ) / 2 * Complex.I := by
      have : (t i : ℂ) ≠ 0 := by exact_mod_cast h.1
      dsimp [a]; push_cast; field_simp
    rw [step_symbol,timeChar_apply,timeChar_apply]
    simp [mul_neg,e,Complex.exp_neg]


theorem Cost.mono {W : Walk} {d d'} (h : W.Cost d) (le : d ≤ d') : W.Cost d' :=
  fun c => (h c).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left le (sq_nonneg _)))

theorem Cost.abs {W : Walk} {d} (h : W.Cost d) (c : ℝ) :
    (∑ i, W.p i * Real.exp (c * |W.x i|)) ≤ 2 * Real.exp (c^2*d) := by
  have a := add_le_add (h c) (h (-c))
  rw [neg_sq, ← two_mul] at a
  apply le_trans _ a
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (W.nonneg i)
  rcases le_total 0 (W.x i) with hi|hi
  · rw [abs_of_nonneg hi]; exact le_add_of_nonneg_right (by positivity)
  · rw [abs_of_nonpos hi,mul_neg,neg_mul]; exact le_add_of_nonneg_left (by positivity)

theorem Cost.abs_one {W : Walk} {d} (h : W.Cost d) :
    (∑ i, W.p i * Real.exp |W.x i|) ≤ 2 * Real.exp d := by simpa using h.abs 1

private theorem cosh_cost {d} (h : W.Cost d) :
    (∑ i, W.p i * (Real.cosh (W.x i) - 1)) ≤ Real.exp d - 1 := by
  simp_rw [Real.cosh_eq,mul_sub,mul_one,← mul_div_assoc,mul_add]
  rw [Finset.sum_sub_distrib, W.total, ← Finset.sum_div, Finset.sum_add_distrib]
  have a := add_le_add (h 1) (h (-1))
  simp at a
  linarith


@[expose] def act (f : Age G) : Age G := ∑ i, W.p i • f.slide (W.x i)

theorem sample_act (f : Age G) (ρ t) :
    (W.act f).sample ρ t = W.symbol t • f.sample ρ t := by
  simp [act,sample_slide,symbol,Finset.sum_smul,mul_smul]

@[expose] def transSig (f : Age G) (z : TimeGroup G) (x : ℝ) :=
  f.sig ((ofAdd x,1)⁻¹*z)

theorem sig_act (f : Age G) (z : TimeGroup G) :
    (W.act f).sig z = ∑ i, W.p i * transSig f z (W.x i) := by simp [act,slide,transSig]

variable {f : Age G}

theorem modulus_act {P : Path G} {B} (hm : Modulus f.sig P B) :
    Modulus (W.act f).sig P B := by
  suffices h : ∀ s : Finset W.I,
      Modulus (∑ i ∈ s, W.p i • f.slide (W.x i)).sig P ((∑ i ∈ s, W.p i)*B) by
    simpa only [act,W.total,one_mul] using h Finset.univ
  classical
  intro s; induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty,sig_zero,zero_mul] using Modulus.zero
  | @insert i s hi ih =>
    have l : Modulus (f.slide (W.x i)).sig P B := by
      rw [slide,funext (sig_left _ _)]
      exact hm.left f.regular.integrable _
    rw [Finset.sum_insert hi,Finset.sum_insert hi,sig_add,add_mul]
    refine Modulus.add ?_ ih (Age.regular _).integrable (Age.regular _).integrable
    rw [sig_smul]
    simpa only [abs_of_nonneg (W.nonneg i)] using l.smul (Age.regular _).integrable (W.p i)


private theorem trans_bound {C : ℝ} (hc : 0 ≤ C) (hb : |f| ≤ C • barrier G) (z) (x) :
    |transSig f z x| ≤ Real.exp |x| * (C * tailwt z) := by
  rw [mul_left_comm]
  exact (abs_le_barrier_iff.mp hb _).trans
    (mul_le_mul_of_nonneg_left (tail_shift _ _) hc)

theorem bound_act {C d : ℝ} (hc : 0 ≤ C) (hb : |f| ≤ C • barrier G) (h : W.Cost d) :
    |W.act f| ≤ (2 * Real.exp d * C) • barrier G := by
  refine abs_le_barrier_iff.mpr fun z => ?_
  rw [sig_act,mul_assoc]
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.abs_one (mul_nonneg hc (tail_pos z).le))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (W.nonneg i),mul_assoc]
  exact mul_le_mul_of_nonneg_left (trans_bound hc hb _ _) (W.nonneg i)


theorem barrier_le {d : ℝ} (h : W.Cost d) :
    barrier G ≤ (2 * Real.exp d) • W.act (barrier G) := by
  let A := 2 * Real.exp d
  have ap : 0 < A := by unfold A; positivity
  have am := h.abs_one
  change _ ≤ A at am
  rw [← sig_le_sig,sig_smul]
  intro z
  change tailwt z ≤ A * (W.act _).sig z
  rw [sig_act]
  apply le_of_mul_le_mul_left _ ap
  calc
    _ ≤ (2*A - ∑ i, W.p i * Real.exp |W.x i|) * tailwt z :=
      mul_le_mul_of_nonneg_right (by linarith) (tail_pos z).le
    _ = ∑ i, W.p i * ((2*A - Real.exp |W.x i|) * tailwt z) := by
      simp_rw [← mul_assoc _ _ (tailwt z), ← Finset.sum_mul,mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul,W.total,one_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm A (W.p i),mul_left_comm A (W.p i)]
      apply mul_le_mul_of_nonneg_left _ (W.nonneg i)
      let E := Real.exp |W.x i|
      apply le_of_mul_le_mul_left _ (show 0 < E from Real.exp_pos _)
      have l : tailwt z ≤ E * transSig (barrier G) z (W.x i) := by
        let y : TimeGroup G := (ofAdd (W.x i),1)
        simpa [E,y,transSig,tailwt] using tail_shift y⁻¹ (y⁻¹*z)
      calc
        E * _ = (E * (2*A-E)) * tailwt z := (mul_assoc ..).symm
        _ ≤ (A*A) * (E * transSig (barrier G) z (W.x i)) :=
          mul_le_mul (by nlinarith [sq_nonneg (A-E)]) l (tail_pos z).le (by positivity)
        _ = _ := by ring


private theorem exp_cosh_cut {r : ℝ} (hr : 0 < r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, r ≤ |x| →
      Real.exp |x| + 1 ≤ (Real.cosh x - 1) * A := by
  have cr : 1 < Real.cosh r := by rw [← Real.cosh_zero]; exact Real.cosh_lt_cosh.mpr (by simpa using hr.ne')
  refine ⟨2 + 3 / (Real.cosh r - 1), by have := sub_pos.mpr cr; positivity,fun x hx => ?_⟩
  have cx : Real.cosh r ≤ Real.cosh x := Real.cosh_le_cosh.mpr ((abs_of_pos hr).trans_le hx)
  have e : Real.exp |x| ≤ 2 * Real.cosh x := by
    rw [Real.cosh_eq]
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos h]; linarith [Real.exp_pos x]
  have : 3 ≤ (Real.cosh x - 1) * (3 / (Real.cosh r - 1)) := by
    rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr cr)]
    linarith
  linarith

theorem close_act (hf : f.Compact) (cf : Continuous f) {ε : ℝ} (ep : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ W : Walk, W.Cost d → |W.act f - f| ≤ ε • barrier G := by
  obtain ⟨C,hc,hb⟩ := abs_le_barrier f
  have t : Tendsto (fun x : ℝ => ((ofAdd x,1) : TimeGroup G)) (𝓝 0) (𝓝 1) :=
    (by fun_prop : Continuous _).continuousAt
  obtain ⟨r,rp,hr⟩ := Metric.mem_nhds_iff.mp (t.eventually (hf.uniform_move cf (half_pos ep)))
  obtain ⟨A,ha,m⟩ := exp_cosh_cut rp
  have est z x : |transSig f z x - f.sig z| ≤
      (ε/2 + (Real.cosh x-1)*A*C) * tailwt z := by
    rcases lt_or_ge |x| r with h|h
    · have := sub_nonneg.mpr (Real.one_le_cosh x)
      exact (hr (show x ∈ Metric.ball 0 r by simpa) z).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (tail_pos z).le)
    · refine (abs_sub ..).trans ((add_le_add (trans_bound hc hb z x)
        (abs_le_barrier_iff.mp hb z)).trans ?_)
      rw [← add_one_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (m x h) hc).trans (le_add_of_nonneg_left (by positivity))) (tail_pos z).le
  have ct : Continuous (fun d => ε/2 + (Real.exp d-1)*A*C) := by fun_prop
  have ex := (ct.continuousAt (x := 0)).eventually
    (gt_mem_nhds (show ε/2 + (Real.exp 0-1)*A*C < ε by simpa using half_lt_self ep))
  obtain ⟨d,dp,hd⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and (ex.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨d,dp,fun W hw => abs_le_barrier_iff.mpr fun z => ?_⟩
  rw [sig_sub,Pi.sub_apply,sig_act,
    show f.sig z = ∑ i, W.p i * f.sig z by rw [← Finset.sum_mul,W.total,one_mul],
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, W.p i * ((ε/2 + (Real.cosh (W.x i)-1)*A*C) * tailwt z) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← mul_sub,abs_mul,abs_of_nonneg (W.nonneg i)]
      exact mul_le_mul_of_nonneg_left (est ..) (W.nonneg i)
    _ = (ε/2 + (∑ i, W.p i * (Real.cosh (W.x i)-1))*A*C) * tailwt z := by
      simp only [← mul_assoc,← Finset.sum_mul,mul_add,Finset.sum_add_distrib,W.total,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cosh_cost W hw) ha) hc)).trans hd.le)
      (tail_pos z).le

end Walk
end OAI.Analysis.Langlands.Age
