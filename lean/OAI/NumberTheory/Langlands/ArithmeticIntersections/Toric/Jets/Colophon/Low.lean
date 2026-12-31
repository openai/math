module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Colophon.Triangles
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Affine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.ArtinLaw
import OAI.NumberTheory.Langlands.LFieldNormal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Cyclo

/-!
# Moving a box toward zero frequency
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Colophon
open scoped Ac

open Filter Topology

variable {B : Base} {L : ℝ} {J : Jets B L} (h : J.Laws)
  {a : Shape} {I K : Box L} {w : ℝ}
include h

lemma slot_rank (a I w) : (J.S a I w).rank = a.mult * I.mass := by
  rw [(h.tape a).rankS,h.mult]

lemma valid [B.Valid] [Arith.HaveCanSpec] (a) : (J.tape a).Valid := ⟨h.tape a,B.valid_P⟩

lemma site (a : Shape) (I : Box L) (w i) {d : ℝ} (F : LField)
    (pos : 0 < d) (le : d ≤ a i) :
    ∃ C : ℝ, ∀ P : Site, P.Over F →
      expense (B := B) (J.S a I w) (J.pkt a I w i P d) ≤
        B.R.rank (J.pkt a I w i P d).obj *
          (I.band.moment / I.band.len * (a i - d) * P.height + C) := by
  refine ⟨I.band.moment / I.band.len *
    (w + I.age * Price.rate F.normal I.band.len + d * (3 + Real.log (a i / d))),?_⟩
  intro P hp
  change _ ≤ rk (J.pkt a I w i P d) * _
  rw [packet_rank h,slot_rank h]
  have g := h.cheap F.normal a I w {i} (fun _ => P) (fun _ => d) (by
    simpa using And.intro (hp.mono F.le_normal) (Set.mem_Ioc.mpr ⟨pos,le⟩))
  simp only [rect,rectQuote,Finset.inf_singleton, Finset.sum_singleton, Finset.prod_singleton] at g
  refine g.trans_eq ?_
  rw [Box.mass,Box.moment]
  field_simp [I.band.len_pos.ne']
  ring

private lemma large (wide : I.mass < w) (U : (J.S a I w).Cut) :
    0 ≤ expense (B := B) _ U := by
  rw [expense, ← (J.S a I w).d_push _ ((h.tape a).ev_sat wide)]
  exact neg_nonneg.mpr (EReal.toReal_nonpos
    (((h.tape a).neutral (I.mass_pos.trans wide).le).nonpos _))

variable [B.Valid] [Arith.HaveCanSpec]

private lemma low (a : Shape) (I : Box L) (w : ℝ) (s : Finset ℕ)
    (F : GField) (P : ℕ → Site) (d : ℕ → ℝ)
    (ok : ∀ i ∈ s, (P i).Over F.toLField ∧ d i ∈ Set.Ioc 0 (a i : ℝ)) :
    (w - (I.mass+1)) * (a.mult * I.moment * ∏ i ∈ s, a.frac i (d i)) ≤
      expense (B := B) _ (J.rect a I w s P d) := by
  let c (s) : (J.tape a).CutFam I := fun w => J.rect a I w s P d
  have rad (z) : (c z).Invariant := by
    intro p u v le
    dsimp [c,rect]
    induction z using Finset.induction_on with
    | empty => simpa using ((h.tape a).radSG_iso p I le).epic.range
    | insert i z _ ih =>
      rw [Finset.inf_insert,Finset.inf_insert,
        ((h.tape a).radSG_iso p I le).monic.push_inf,h.rad _ _ _ _ _ _ le,ih]
  let k := a.mult * I.moment * ∏ i ∈ s, a.frac i (d i)
  have run : RunsAt (c s).deg (-k) := by
    have r := (valid h a).runs (rad s) (fun _ => rect_rational h ..)
    have g : RunsAt (fun v => -rectQuote F a I v s P d) (-k) := by
      unfold rectQuote k; intro v; ring
    rw [g.rate_eq r (fun v => neg_le.mp (h.cheap F a I v s P d ok))]
    exact r
  change _ * k ≤ -(c s).deg w
  have v : 0 ≤ -(c s).deg (I.mass+1) :=
    large h (lt_add_one _) (c s (I.mass+1))
  linarith only [v, run.diff w (I.mass+1)]

private lemma fade (a : Shape) (I : Box L) (w : ℝ) (s : Finset ℕ)
    (P : ℕ → Site) (d : ℕ → ℝ)
    (ok : ∀ i ∈ s, d i ∈ Set.Ioc 0 (a i : ℝ)) :
    Tendsto (fun x => expense (B := B) _ (J.rect a (I.shift x) w s P d)) atBot (𝓝 0) := by
  choose k hk using fun i => DyadRoot.site_cyclo (P i)
  let F := DyadRoot.cyclo (s.sup k)
  have ok' i (hi : i ∈ s) : (P i).Over F.toLField ∧ d i ∈ Set.Ioc 0 (a i : ℝ) :=
    ⟨(hk i).mono (DyadRoot.cyclo_mono (Finset.le_sup (f:=k) hi)),ok i hi⟩

  have rule (f : ℝ → ℝ) (h : Tendsto f atBot (𝓝 0)) (b : ℝ) :
      Tendsto (fun x => b * f x) atBot (𝓝 0) ∧ Tendsto (fun x => f x * b) atBot (𝓝 0) :=
    ⟨by simpa using h.const_mul b, by simpa using h.mul_const b⟩
  have z : Tendsto (fun x => (I.shift x).moment) atBot (𝓝 0) := by
    simp only [Box.moment,FBand.moment,FBand.upper,FBand.lower,Box.shift_age,Box.shift_band,
      FBand.shift_hi,FBand.shift_lo,Real.exp_add,← sub_mul,← mul_assoc]
    exact (rule _ Real.tendsto_exp_atBot _).1
  have both := (z.const_mul a.mult).mul_const (∏ i ∈ s, a.frac i (d i))
  rw [mul_zero,zero_mul] at both
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
    (fun x => low h a (I.shift x) w s F P d ok') (fun x => h.cheap F a (I.shift x) w s P d ok')
  · simp only [Box.mass,Box.shift_age,Box.shift_band,FBand.shift_len]
    exact (rule _ both _).1
  · simp only [rectQuote,Box.shift_age,Box.shift_band,FBand.shift_len]
    exact (rule _ both _).2

lemma vanish (a : Shape) (I : Box L) (w : ℝ) (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ) :
    Tendsto (fun x => expense (B := B) _ (J.rect a (I.shift x) w s P d)) atBot (𝓝 0) := by
  by_cases pos : ∀ i ∈ s, 0 < d i
  · let d' i := min (d i) (a i : ℝ)
    refine (fade h a I w s P d' (fun i hi =>
      ⟨lt_min (pos i hi) (a.cast_pos _),min_le_right ..⟩)).congr' ?_
    filter_upwards with x
    have e : J.rect a (I.shift x) w s P d' = J.rect a (I.shift x) w s P d := by
      refine Finset.inf_congr rfl fun i _ =>
        eq_of_le_of_rk_ge (h.mono _ _ _ _ _ (min_le_left ..)) ?_
      rw [packet_rank h,packet_rank h]
      unfold Shape.frac d'
      rcases le_total (d i) (a i : ℝ) with le|le
      · rw [min_eq_left le]
      rw [min_eq_right le,div_self (a.cast_pos i).ne',min_self,
        min_eq_left ((one_le_div (a.cast_pos i)).mpr le)]
    rw [e]
  · push Not at pos
    obtain ⟨i,hi,le⟩ := pos
    refine tendsto_const_nhds.congr' ?_
    filter_upwards with x
    have e : J.rect a (I.shift x) w s P d = ⊥ := by
      refine (eq_of_le_of_rk_ge bot_le ?_).symm
      rw [rk_bot]
      change B.R.rank _ ≤ _
      rw [h.rank, Finset.prod_eq_zero hi ?_,mul_zero]
      unfold Shape.frac
      exact max_eq_left ((min_le_right ..).trans
        (div_nonpos_of_nonpos_of_nonneg le (a.cast_pos i).le))
    simp [e,expense]

omit h [Arith.HaveCanSpec] in
private lemma mark_bound {x d H f : ℝ} (dp : 0 < d) (le : d ≤ x)
    (ht : 0 ≤ H) (fn : 0 ≤ f) (fl : f ≤ d/x) :
    f * ((x - d) * H + d * (3 + Real.log (x / d))) ≤ d * (3 + H) := by
  have xp : 0 < x := dp.trans_le le
  have c : f * x ≤ d := (le_div_iff₀ xp).mp fl
  have r : 1 ≤ x/d := (one_le_div dp).mpr le
  have up : d * (3 + Real.log (x/d)) ≤ x * 3 := by
    suffices 3 + Real.log (x/d) ≤ (x * 3)/d from (le_div_iff₀' dp).mp this
    rw [mul_div_right_comm]
    linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos r)]
  calc
    _ ≤ f * (x * H + x * 3) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (sub_le_self _ dp.le) ht) up) fn
    _ = (f * x) * (3 + H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c (by positivity)

/-- Quantitative form of `vanish`, uniform even in axis lengths. -/
lemma rect_freeze (a : Shape) (I : Box L) (w : ℝ) (s : Finset ℕ)
    (F : GField) (P : ℕ → Site) (d : ℕ → ℝ)
    (ok : ∀ i ∈ s, (P i).Over F.toLField ∧ d i ∈ Set.Ioc 0 (a i : ℝ)) :
    |expense (B := B) _ (J.rect a I w s P d)| ≤
      a.mult * I.moment * (|w| + (I.mass+1) + |I.age * Price.rate F I.band.len| +
        ∑ i ∈ s, d i * (3 + (P i).height)) := by
  let f (s : Finset ℕ) := ∏ i ∈ s, a.frac i (d i)
  have fn : 0 ≤ f s := Finset.prod_nonneg (fun _ _ => le_max_left ..)
  have one t : f t ≤ 1 := Finset.prod_le_one₀
    (fun _ _ => le_max_left ..) (fun _ _ => max_le zero_le_one (min_le_left ..))
  have fm : 0 ≤ a.mult * I.moment := mul_nonneg a.mult_pos.le I.moment_pos.le
  have im : 0 ≤ I.mass+1 := add_nonneg I.mass_pos.le zero_le_one
  have scale {x y : ℝ} (xy : x ≤ y) (yp : 0 ≤ y) : f s * x ≤ y :=
    (mul_le_mul_of_nonneg_left xy fn).trans (mul_le_of_le_one_left yp (one s))
  rw [abs_le]
  constructor
  · refine le_trans ?_ (low h a I w s F P d ok)
    rw [neg_le, mul_comm (w- _), mul_assoc _ (f s), ← mul_neg, ← mul_neg, neg_sub]
    refine mul_le_mul_of_nonneg_left ?_ fm
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (abs_nonneg _))
      (Finset.sum_nonneg fun i hi =>
        mul_nonneg (ok i hi).2.1.le (add_nonneg (by norm_num) (P i).height_nonneg))
    exact scale (by linarith only [neg_le_abs w]) (by positivity)
  · refine (h.cheap F a I w s P d ok).trans ?_
    rw [rectQuote, mul_assoc _ (f s), mul_add (f s), Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (Finset.sum_le_sum fun i hi => ?_)) fm
    · exact scale (add_le_add (le_add_of_le_of_nonneg (le_abs_self _) im)
        (le_abs_self _)) (by positivity)
    have hd := (ok i hi).2
    refine mark_bound hd.1 hd.2 (P i).height_nonneg fn ?_
    calc
      f s = a.frac i (d i) * f (s.erase i) := (Finset.mul_prod_erase _ _ hi).symm
      _ ≤ a.frac i (d i) := mul_le_of_le_one_right (le_max_left ..) (one _)
      _ ≤ _ := max_le (div_nonneg hd.1.le (a.cast_pos _).le) (min_le_right ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Colophon
