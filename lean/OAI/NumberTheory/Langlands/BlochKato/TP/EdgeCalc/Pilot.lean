module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc.Optic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.LeftTiny
import OAI.NumberTheory.Langlands.BlochKato.TP.LocallyConstant
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Plumes: fleeting majorants over wide ranges, by superposing a left spark
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc

open MeasureTheory.Langlands Langlands

open scoped NNReal

open _root_.MeasureTheory Langlands.TimeGroup Langlands.ArithmeticIntersections Langlands.FundamentalCurve
open scoped ENNReal

open Real Set Filter

variable {B : Base}

/-- A fleeting sequence of gentle profiles with a stable (needn't be compact)
limit, controlled height, Lipschitz constant there; all cut off on the right. -/
structure Plume {T : Tower B} (q : LieQuotient T.K) (R C : ℝ) where
  U : ℕ → Profile T.K
  cheap : Fleeting T U
  gentle (n) : GentleAt q (U n)
  mass (n) : (U n).mass ≤ C
  u : TimeGroup T.K → ℝ
  major (n x) : U n x ≤ u x
  agree (b : ℝ) : ∀ᶠ n in atTop, ∀ x, |x.1.toAdd| ≤ b → U n x = u x
  height (x) : u x ≤ C
  slope (x y) : |u x - u y| ≤ C * |x.1.toAdd - y.1.toAdd|
  right (x) : 0 < u x → exp x.1.toAdd ≤ R

namespace Plume

variable {T : Tower B} {q : LieQuotient T.K} {R C : ℝ}

lemma nonneg (p : Plume q R C) (x) : 0 ≤ p.u x :=
  ((p.U 0).nonneg _).trans (p.major 0 x)

lemma budget (p : Plume q R C) : 0 ≤ C :=
  (p.nonneg 1).trans (p.height _)

end Plume

-- The stationary spark, not yet normalized.
variable [B.Valid] [HaveWave] {T : Tower B} [T.Valid]

private def scalar (K : Type) [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [T2Space K] [BorelSpace K] (f : ℝ → ℝ) (hc : Continuous f)
    (hs : HasCompactSupport f) (hn : 0 ≤ f) : Profile K where
  toFun z := f z.1.toAdd
  nonneg z := hn _
  isSignal := by
    refine .of_continuous (hc.comp continuous_fst.toAdd) ?_
    have hp : IsProperMap (fun z : TimeGroup K ↦ z.1.toAdd) := isProperMap_fst_of_compactSpace
    exact .of_support_subset_isCompact (hp.isCompact_preimage hs)
      (fun _ h ↦ subset_closure h)

private lemma spark (q : LieQuotient T.K) :
    ∃ (C : ℝ) (p : Plume q (exp 2) C) (m : ℝ),
      0 < m ∧ ∀ x : TimeGroup T.K, x.1.toAdd ∈ Icc (0 : ℝ) 1 → m ≤ p.u x := by
  obtain ⟨u,v,c,⟨k,hk⟩,uc,up,uz,ub,ui,_,vh,en⟩ :=
    (Tower.motion_wave q).spectrum.left_tiny_lip 2
  let U (n) := scalar T.K (v n) (vh n).1.continuous (vh n).2.1 (vh n).2.2.1
  obtain ⟨t,ht,tm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)) uc.continuousOn
  refine ⟨max (∫ t, u t) (max c k), {
    U := U
    cheap := ?_
    gentle := fun n ↦ ?_
    mass := fun n ↦ ?_
    u := fun x ↦ u x.1.toAdd
    major := fun n x ↦ (vh n).2.2.2.1 _
    agree := fun b ↦ ?_
    height := fun x ↦ (ub _).trans (le_max_of_le_right (le_max_left ..))
    slope := fun x y ↦ ?_
    right := fun x hx ↦ exp_le_exp.mpr
      (le_of_not_ge fun h ↦ hx.ne' (uz _ h))
    }, u t, up _ (ht.2.trans_lt (by norm_num)), fun _ h ↦ tm h⟩
  · refine en.congr (fun n ↦ ?_)
    let f := scalar q.G (v n) (vh n).1.continuous (vh n).2.1 (vh n).2.2.1
    rw [light_level T f (fun _ ↦ rfl)]
    congr; funext; rw [Profile.signal_apply]; rfl
  · refine GentleAt.of_open (U := ⊤) le_top (by intros; rfl)
      (fun _ ↦ (vh n).1.of_le (by simp))
  · change (∫ z : TimeGroup T.K, v n z.1.toAdd ∂(volume.prod (haarProb T.K))) ≤ _
    rw [integral_fun_fst (fun x : Multiplicative ℝ ↦ v n x.toAdd), probReal_univ, one_smul]
    change (∫ t : ℝ, v n t) ≤ _
    exact le_max_of_le_left (integral_mono
      ((vh n).1.continuous.integrable_of_hasCompactSupport (vh n).2.1) ui (vh n).2.2.2.1)
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)]
      with n hn x hx
    exact (vh n).2.2.2.2 _ (hx.trans hn)
  · exact (hk.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_right ..)) dist_nonneg)

lemma plume (q : LieQuotient T.K) :
    ∃ K m : ℝ, 0 ≤ K ∧ 0 < m ∧ ∀ A : ℝ, 1 ≤ A →
      ∃ p : Plume q (exp 2 * A) (K*A), ∀ x : TimeGroup T.K, exp |x.1.toAdd| ≤ A → m ≤ p.u x := by
  obtain ⟨c,p,m,hm,h⟩ := spark q
  have hc := p.budget
  refine ⟨3*c,m,by positivity,hm,fun A ha ↦ ?_⟩
  have ha' : 0 < A := zero_lt_one.trans_le ha
  let a := log A
  let s := Finset.range (⌊2*a⌋₊+1)
  let z (i : ℕ) : TimeGroup T.K := (Multiplicative.ofAdd (i-a),1)
  have : 0 ≤ a := log_nonneg ha
  have card : s.card * c ≤ 3*c*A := by
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ hc
    simp only [s,Finset.card_range,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2*a by positivity), log_le_sub_one_of_pos ha']
  refine ⟨{
    U := fun n ↦ ∑ i ∈ s, (p.U n).right (z i)
    cheap := Fleeting.sum s _ (fun i ↦ p.cheap.right (z i))
    gentle := fun n ↦ ?_
    mass := fun n ↦ ?_
    u := fun x ↦ ∑ i ∈ s, p.u (x*(z i)⁻¹)
    major := fun n x ↦ ?_
    agree := fun b ↦ ?_
    height := fun x ↦ ?_
    slope := fun x y ↦ ?_
    right := fun x hx ↦ ?_ }, ?_⟩
  · exact Finset.sum_induction _ _ (by intros; exact GentleAt.add ‹_› ‹_›)
      (GentleAt.zero _) (fun i _ ↦ (p.gentle n).right _)
  · simp only [Profile.mass_sum, Profile.mass_right, Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (p.mass n) (by positivity)).trans card
  · simp only [Profile.sum_apply, Profile.right_apply]
    exact Finset.sum_le_sum (fun _ _ ↦ p.major ..)
  · have hi (i : ℕ) :
        ∀ᶠ n in atTop, ∀ x : TimeGroup T.K, |x.1.toAdd| ≤ b →
          (p.U n).right (z i) x = p.u (x*(z i)⁻¹) := by
      filter_upwards [p.agree (b+|(z i).1.toAdd|)] with n hn x hx
      apply hn
      simpa [sub_eq_add_neg] using (abs_sub _ _).trans (add_le_add hx (le_refl |(z i).1.toAdd|))
    filter_upwards [s.eventually_all.mpr (fun i _ ↦ hi i)] with n hn x hx
    rw [Profile.sum_apply]
    exact Finset.sum_congr rfl (fun i hi ↦ hn i hi x hx)
  · apply le_trans _ card
    simpa using Finset.sum_le_sum (s := s) (fun i _ ↦ p.height (x*(z i)⁻¹))
  · rw [← Finset.sum_sub_distrib]
    apply le_trans (Finset.abs_sum_le_sum_abs ..)
    apply le_trans _ (mul_le_mul_of_nonneg_right card (abs_nonneg _))
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun i _ ↦ by simpa using p.slope (x*(z i)⁻¹) (y*(z i)⁻¹))
  · obtain ⟨i,hi,hx⟩ : ∃ i ∈ s, 0 < p.u (x*(z i)⁻¹) := by
      by_contra! he
      exact hx.not_ge (Finset.sum_nonpos he)
    have hv : (i:ℝ) ≤ 2*a :=
      (Nat.le_floor_iff (by positivity)).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have hz := exp_le_exp.mp (p.right _ hx)
    simp [z] at hz
    calc
      _ ≤ exp (2+a) := exp_le_exp.mpr (by linarith)
      _ = _ := by rw [exp_add, exp_log ha']
  · intro x hx
    change m ≤ ∑ i ∈ s, p.u (x*(z i)⁻¹)
    let y := x.1.toAdd + a
    have ht : -a ≤ x.1.toAdd ∧ x.1.toAdd ≤ a := abs_le.mp ((le_log_iff_exp_le ha').mpr hx)
    have i : ⌊y⌋₊ ∈ s :=
      Finset.mem_range.mpr (Nat.lt_add_one_of_le (Nat.floor_mono (by unfold y; linarith)))
    apply le_trans _ (Finset.single_le_sum (fun _ _ ↦ p.nonneg _) i)
    apply h
    simp [z]
    constructor <;> linarith [Nat.floor_le (show 0 ≤ y by unfold y; linarith), Nat.lt_floor_add_one y]

end OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc
