module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.LatticeGoal
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Bare
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Banner
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Center
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Error
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Ordinary lattice charts

Pair scores read from a dual basis and its primal with arbitrary row
scores. R is the exact two-site-wire moment. Use the second-order
comparison against geometric displacements and test calls against
chart joins to identify all moments with the displacement law.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Print.Rot

open Filter MeasureTheory
open scoped Classical Topology ENNReal BigOperators

/-! ## Compact empirical laws -/

section
variable {C : Type} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
    {A : Type} [Fintype A] [Nonempty A]

def empirical (x : A → C) : ProbabilityMeasure C :=
  ⟨(Fintype.card A : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (x j),
    ⟨by simp [Measure.finsetSum_apply, ENNReal.inv_mul_cancel]⟩⟩

lemma integral_empirical (x : A → C) (f : C → ℝ) :
    (∫ t, f t ∂(empirical x : Measure C)) = 𝔼 j, f (x j) := by
  change (∫ t, f t ∂((Fintype.card A : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (x j))) = _
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  · exact fun _ _ => integrable_dirac (by simp)

end

variable {I : Type 1} {A : Rows I}

lemma empirical_limit (u : Ultrafilter I) (x : Levels A) (B : ℝ)
    (h : ∀ᶠ i in u, ∀ j, |x i j| ≤ B) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      Integrable (fun t => t^2) μ ∧
      ∀ f : ℝ → ℝ, Continuous f →
        Tendsto (fun i => 𝔼 j, f (x i j)) u (𝓝 (∫ t, f t ∂μ)) := by
  have hb : -B ≤ B := by
    obtain ⟨i,k⟩ := h.exists
    exact (abs_le.mp (k (Classical.arbitrary _))).1.trans (abs_le.mp (k _)).2
  let C := Set.Icc (-B) B
  let z i j : C := Set.projIcc _ _ hb (x i j)
  let μ := (u.map fun i => empirical (z i)).lim
  have hm : Tendsto (fun i => empirical (z i)) u (𝓝 μ) := Ultrafilter.le_nhds_lim ..
  let ν := μ.map (Subtype.val : C → ℝ)
  refine ⟨ν, inferInstance, ?_, fun f hf => ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure
      (by fun_prop) (by fun_prop)]
    exact (continuous_subtype_val.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · rw [ProbabilityMeasure.toMeasure_map, integral_map (by fun_prop) hf.aestronglyMeasurable]
    let g := BoundedContinuousFunction.mkOfCompact (⟨_, hf.comp continuous_subtype_val⟩ : ContinuousMap C ℝ)
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm g).congr' ?_
    filter_upwards [h] with i hi
    rw [integral_empirical]
    refine Finset.expect_congr rfl fun j _ => ?_
    change f (max (-B) (min B (x i j))) = _
    rw [min_eq_right (abs_le.mp (hi j)).2, max_eq_right (abs_le.mp (hi j)).1]

/-! ## Pricing the chart -/

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Stamp Moment OAI.NumberTheory.HeckeWeil AR G T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View expBot scaleBot soft)
open Real (exp)

variable {K τ : Type} [Field K]

lemma pin [ScoreAPI] [WidthAPI] {C : Tariff K} (na : ¬ C.arch) (P : Price Site C)
    {v : Plane} {J : ℝ} (hv : ‖v‖ = 1) (hJ : 0 < J) (g : Rot K A)
    (i : I) (h : (g.left i).transpose * g.right i = 1) (b c : Levels A) :
    Gen.pin P ((array g.left (-b) i).move (· - J • v)) (array g.right c i) =
      soft J (fun j => ↑(c i j - b i j)) := by
  let := C.full_of_nonarch na
  let z := Gen.traceProd ((array g.left (-b) i).move (· - J • v)) (array g.right c i)
  have hz (j k : A i) : z.T () (j,k) = if j = k then 1 else 0 := by
    change ∑ᶠ r, g.left i r j * g.right i r k = _
    rw [finsum_eq_sum_of_fintype, ← Matrix.one_apply, ← h]
    rfl
  let s : Finset Plane := {-(J • v),0}
  have hs : 0 ∈ s := by simp [s]
  have w : width s = J := by
    rw [width_pair, dist_zero_right, norm_neg, norm_smul, hv, Real.norm_eq_abs,
      abs_of_pos hJ, mul_one]
  let y : Gen K Unit := {
    X := A i
    view := View.copies s id
    sep := fun _ _ h => h 0 hs
    s := fun j => c i j - b i j
    hs := .site 0 fun _ _ h => congrArg (fun j => c i j - b i j) (h hs)
    T := Matrix.of fun _ _ => 1
  }
  change Gen.ask P z = _
  refine Eq.trans (b := Gen.ask P y) ?_ ?_
  · refine Gen.ask_congr P (fun j => (j,j)) id ?_ ?_ (fun j _ => ⟨j,rfl⟩) ?_
      (fun j => (hz ..).trans (ite_eq_left rfl))
    · intro p j k
      change ((∀ t, t - J • v = p → t = 0 → j = k) ∧ (p = 0 → j = k)) ↔
        (p ∈ s → j = k)
      simp only [s, Finset.mem_insert, Finset.mem_singleton, or_imp]
      refine and_congr_left' ⟨fun h e => h 0 ((zero_sub _).trans e.symm) rfl, ?_⟩
      rintro h _ e rfl
      exact h (e.symm.trans (zero_sub _))
    · rintro ⟨j,k⟩ h
      simp only [hz, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
      exact ⟨j, by rw [h]⟩
    · exact fun j => (add_comm (-b i j) (c i j)).trans (sub_eq_add_neg ..).symm
  · change P.score ((View.copies s id).map (cloud 1)) (fun j => c i j - b i j)
      (fun _ => 1) = _
    rw [View.map_copies, P.score_ghz ((show s.Nonempty from ⟨0,hs⟩).image _), width_cloud]
    simp [w, C.c_nonarch na]
    congr 1
    exact Subsingleton.elim _ _

lemma moment_soft (i : I) (d : A i → ℝ) {J : ℝ} (hJ : 0 < J) :
    𝔼 j, exp (d j/J) = expBot (scaleBot J⁻¹
      (soft J (fun j => ↑(d j)) + ↑(-(J * Real.log (Nat.card (A i)))))) := by
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_add, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft hJ.ne', OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe,
    OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_coe, mul_neg, inv_mul_cancel_left₀ hJ.ne', Real.exp_neg,
    Nat.card_eq_fintype_card, Real.exp_log (by positivity), Fintype.expect_eq_sum_div_card]
  simp only [div_eq_mul_inv, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_coe, mul_comm J⁻¹]

lemma center (M : ∀ i, Matrix (A i) (A i) K) (b : Levels A) (i) :
    (array M b i).Centered :=
  Gen.in_wire (K := K) (R := A i) (a := 0) (s := ∅) (Finset.mem_insert_self ..)

variable [CharZero K] {S : Setup K I} {D : Decor τ} {s : Spec S}

lemma near (M : ∀ i, Matrix (A i) (A i) K) (b : Levels A) :
    Near S.u (array M b) := .centered (Eventually.of_forall (center M b))

variable [Nonempty I] (F : Printer S D) [F.Works]
    {g : Rot K A} {b c : Levels A}

lemma deck_mono (M : ∀ i, Matrix (A i) (A i) K) (h : b ≤ c) :
    F.deck A (array M b) ≤ F.deck A (array M c) := by
  rw [← (F.X A).lift_zero (F.deck A (array M c))]
  refine F.le_lift_of_pushes fun ε he => Eventually.of_forall fun i =>
    ⟨center .., center .., (1 : Matrix (A i) (A i) K), ?_, ?_⟩
  · intro y x
    change A i at y x
    change (S.C i).scalar ((1 : Matrix (A i) (A i) K) y x) ≤ ↑(ε - b i y + c i x)
    by_cases e : y = x
    · subst x
      rw [Matrix.one_apply_eq, Tariff.scalar_one, ← WithBot.coe_zero, WithBot.coe_le_coe]
      linarith [h i y]
    · simp [e]
  · intro j y
    change A i at y
    change ∑ᶠ x, (1 : Matrix (A i) (A i) K) y x * M i j x = M i j y
    simp [finsum_eq_sum_of_fintype, Matrix.one_apply]

lemma deck_le (M : ∀ i, Matrix (A i) (A i) K) {B : ℝ}
    (h : ∀ᶠ i in S.u, ∀ j k, (S.C i).scalar (M i j k) ≤ ↑B) (hb : Bdd S b) :
    ∃ t, F.deck A (array M b) ≤ (F.X A).lift (F.X A).o t := by
  obtain ⟨N,hN⟩ := hb
  refine ⟨B+N, ?_⟩
  rw [← Printer.Ink.deck_wire (F := F)]
  refine F.le_lift_of_pushes fun ε he => ?_
  filter_upwards [h,hN] with i hi hn
  refine ⟨Gen.in_wire (Finset.mem_insert_self ..), center .., (M i).transpose, ?_, ?_⟩
  · exact fun y x => (hi x y).trans (WithBot.coe_le_coe.mpr
      (show B ≤ ε - b i y + 0 by linarith [(abs_le.mp (hn y)).2]))
  · intro j y
    change (∑ᶠ x : A i, M i x y * (Gen.wire K _ 0).T j x) = M i j y
    simp [finsum_eq_sum_of_fintype, Gen.wire_apply]

variable (v : g.Valid S)
include v

lemma fairR (hb : Bdd S b) : (F.bare A).rev.Fair (g.r F b) := by
  obtain ⟨_,h⟩ := v
  obtain ⟨t,k⟩ := deck_le F g.right (h.mono fun _ p => p.2.1) hb
  exact ((F.bare A).rev.fair_o.lift t).down k

lemma fairL (hb : Bdd S b) : (F.bare A).Fair (g.l F b) := by
  obtain ⟨_,h⟩ := v
  have hb' : Bdd S (-b) := by simpa [Bdd] using hb
  obtain ⟨t,k⟩ := deck_le F g.left (h.mono fun _ p => p.2.2) hb'
  exact ((F.bare A).fair_o.lift t).down k

variable [ScoreAPI] [WidthAPI] {ribbon : Ribbon s D} {F} (z : F.Tested ribbon)
include z

omit [F.Works] in
lemma tends_Q (b c : Levels A) {J} (hJ : 0 < J) :
    Tendsto (fun i => ENNReal.ofReal (𝔼 j, exp ((c i j - b i j) / J))) S.u
      (𝓝 ((F.bare A).Q (g.l F b) (g.r F c) J)) := by
  obtain ⟨_,h⟩ := v
  unfold l r
  rw [z.bare hJ (near _ _) (near _ _), simpleQ, Spec.rowPrice, Spec.mkMoney,
    ← map_neg, ← Money.bill_coe, ← Money.bill_add, ← s.map]
  apply tendsto_map'_iff.mpr
  refine (Money.ruler_bill hJ _ _).congr' ?_
  filter_upwards [s.eventually_fst.mpr h] with t ht
  dsimp only [Function.comp_apply, Pi.neg_apply]
  rw [pin (S.na _) _ D.unit hJ g _ ht.1, ← moment_soft _ _ hJ]

lemma aligns (hb : Bdd S b) : (F.bare A).Align (g.l F b) (g.r F b) := by
  refine ⟨fairL F v hb, fairR F v hb, fun J hJ => ?_⟩
  refine tendsto_nhds_unique (tends_Q v z b b hJ) ?_
  simp

lemma moment (hb : Bdd S b) (hc : Bdd S c) {J} (hJ : 0 < J) :
    Tendsto (fun i => 𝔼 j, exp ((c i j - b i j) / J)) S.u
      (𝓝 ((F.bare A).R (g.l F b) (g.r F c) J)) := by
  refine ((ENNReal.tendsto_toReal ((fairL F v hb).finite (fairR F v hc) hJ)).comp
    (tends_Q v z b c hJ)).congr ?_
  exact fun _ => ENNReal.toReal_ofReal (Finset.expect_nonneg (fun _ _ => (Real.exp_pos _).le))

/-! ## Recovering distributions -/

lemma lit (hb : Bdd S b) : F.Lit (g.r F b) := (aligns v z hb).rev.gen

lemma limit (hb : Bdd S b) (hc : Bdd S c) :
    Tendsto (fun J => J * ((F.bare A).T (g.l F b) (g.r F c) J -
      (len (g.pt F c) - len (g.pt F b)))) atTop (𝓝 (dist (g.pt F b) (g.pt F c)^2 / 2)) := by
  refine ((F.bare_match A).exact (aligns v z hb).rev (aligns v z hc).rev).congr ?_
  intro J
  have a := (aligns v z hb).rev.v_eq
  rw [Desk.rev_rev, add_eq_zero_iff_neg_eq] at a
  unfold pt
  rw [F.len_point (lit v z hb), F.len_point (lit v z hc), Desk.err, Desk.rev_rev,
    ← a, sub_eq_add_neg ((F.bare A).rev.v _)]
  rfl

lemma mean_le (hb : Bdd S b) (hc : Bdd S c) {x : ℝ}
    (h : Tendsto (fun i => 𝔼 j, (c i j - b i j)) S.u (𝓝 x)) :
    x ≤ len (g.pt F c) - len (g.pt F b) := by
  have h0 : Tendsto (fun J =>
      (F.bare A).T (g.l F b) (g.r F c) J - (len (g.pt F c) - len (g.pt F b)))
      atTop (𝓝 0) :=
    ((limit v z hb hc).div_atTop tendsto_id).congr'
      ((eventually_gt_atTop 0).mono fun J hJ => mul_div_cancel_left₀ _ hJ.ne')
  apply sub_nonpos.mp
  refine ge_of_tendsto h0 ((eventually_gt_atTop 0).mono fun J hJ => sub_le_sub_right ?_ _)
  rw [Desk.T, ← div_le_iff₀' hJ, le_sub_iff_add_le]
  refine le_of_tendsto_of_tendsto' ((h.div_const J).add_const _) (moment v z hb hc hJ) ?_
  intro i
  have p := Finset.expect_le_expect (s := Finset.univ)
    (fun j _ => Real.add_one_le_exp ((c i j - b i j)/J))
  simpa [Finset.expect_add_distrib, ← Finset.expect_div] using p

lemma mean (hb : Bdd S b) (hc : Bdd S c) {x : ℝ}
    (h : Tendsto (fun i => 𝔼 j, (c i j - b i j)) S.u (𝓝 x)) :
    x = len (g.pt F c) - len (g.pt F b) := by
  apply (mean_le v z hb hc h).antisymm
  rw [← neg_le_neg_iff, neg_sub]
  exact mean_le v z hc hb (by simpa [← Finset.expect_neg_distrib] using h.neg)

-- As in Rays.Peal.
omit v z [ScoreAPI] [WidthAPI] in
open Real in
lemma cosh_bound (x : ℝ) : 2 + x^2 ≤ exp x + exp (-x) := by
  have e : (|x|/2)^2 ≤ sinh (|x|/2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (self_le_sinh_iff.mpr (by positivity)) _
  have h := cosh_two_mul (|x|/2)
  rw [show 2*(|x|/2) = |x| by ring, cosh_abs, cosh_eq, cosh_sq'] at h
  rw [div_pow, sq_abs] at e
  linarith

lemma second (hb : Bdd S b) (hc : Bdd S c) {x : ℝ}
    (h : Tendsto (fun i => 𝔼 j, (c i j - b i j)^2) S.u (𝓝 x)) :
    x ≤ dist (g.pt F b) (g.pt F c)^2 := by
  have p := (limit v z hb hc).add (limit v z hc hb)
  rw [dist_comm (g.pt F c), add_halves] at p
  refine ge_of_tendsto p ((eventually_gt_atTop 0).mono fun J hJ => ?_)
  have e : 2 + x / J^2 ≤ (F.bare A).R (g.l F b) (g.r F c) J +
      (F.bare A).R (g.l F c) (g.r F b) J := by
    refine le_of_tendsto_of_tendsto' ((h.div_const _).const_add _)
      ((moment v z hb hc hJ).add (moment v z hc hb hJ)) ?_
    intro i
    have k := Finset.expect_le_expect (s := Finset.univ)
      (fun j _ => cosh_bound ((c i j - b i j) / J))
    simpa [Finset.expect_add_distrib, div_pow, ← neg_div, ← Finset.expect_div] using k
  rw [← le_sub_iff_add_le', div_le_iff₀ (sq_pos_of_pos hJ)] at e
  dsimp only [Desk.T]
  linarith

lemma point_max (hb : Bdd S b) (hc : Bdd S c) (s : ℝ) :
    let d i j := max (b i j) (c i j - s)
    Bdd S d ∧ g.pt F b ⊔ AR.shift (g.pt F c) (-s) ≤ g.pt F d := by
  intro d
  have hd : Bdd S d := by
    obtain ⟨B,u⟩ := hb
    obtain ⟨C,t⟩ := hc
    refine ⟨max B (C + |s|), ?_⟩
    filter_upwards [u,t] with i hi hci j
    dsimp only [d]
    rcases max_choice (b i j) (c i j - s) with h|h
    · rw [h]; exact le_max_of_le_left (hi j)
    · rw [h]; exact le_max_of_le_right ((abs_sub ..).trans (add_le_add_left (hci j) _))
  refine ⟨hd, sup_le (F.point_mono (lit v z hb) (lit v z hd)
    (deck_mono F g.right (fun _ _ => le_max_left ..))) ?_⟩
  unfold pt
  rw [← F.point_shift (lit v z hc)]
  refine F.point_mono ((lit v z hc).lift _) (lit v z hd) ?_
  unfold r
  rw [← Printer.Ink.deck_shift (near _ _)]
  exact deck_mono F g.right (b := fun i j => c i j + -s)
    (fun _ _ => (sub_eq_add_neg ..).ge.trans (le_max_right ..))

variable [StrikeAPI] [DisplAPI.{1}]

theorem laws : g.Laws F where
  align := aligns v z
  R hb hc hj := moment v z hb hc hj
  displ {b c} hb hc f hf := by
    obtain ⟨B,hB⟩ := hb
    obtain ⟨C,hC⟩ := hc
    obtain ⟨μ,hμ,hi,k⟩ := empirical_limit S.u (fun i j => c i j - b i j) (C+B)
      ((hC.and hB).mono fun i h j => (abs_sub ..).trans (add_le_add (h.1 j) (h.2 j)))
    have hb : Bdd S b := ⟨B,hB⟩
    have hc : Bdd S c := ⟨C,hC⟩
    suffices displ (g.pt F b) (g.pt F c) = μ by
      rw [this]
      exact k f hf
    apply Or.resolve_right (strike_dominance (displ_sq ..) hi ?_ ?_ ?_)
    · rw [displ_second (bt_tight _) (bt_tight _)]
      exact not_lt_of_ge (second v z hb hc (k (fun t => t^2) (by fun_prop)))
    · rw [displ_mass, Lat.rate_one]
      simp
    · rw [displ_mean]
      exact (mean v z hb hc (k (fun t => t) continuous_id)).symm
    · intro t
      obtain ⟨hd,h⟩ := point_max v z hb hc t
      rw [displ_call, call_left, gap_eq_sup, sup_comm]
      refine (sub_le_sub_right (len_mono h) _).trans_eq ?_
      symm
      apply mean v z hb hd
      refine (k (fun x => max (x-t) 0) (by fun_prop)).congr fun i => ?_
      refine Finset.expect_congr rfl fun j _ => ?_
      rw [← max_sub_sub_right, sub_self, max_comm, sub_right_comm]

end OAI.NumberTheory.BSD.RADCOM.Print.Rot

namespace OAI.NumberTheory.BSD.RADCOM.Print
open OAI.NumberTheory.HeckeWeil
public theorem apartment [T.ScoreAPI] [T.WidthAPI]
    [AR.StrikeAPI] [AR.DisplAPI.{1}] : LatticeGoal where
  rot test _ v := Rot.laws v test

end OAI.NumberTheory.BSD.RADCOM.Print
