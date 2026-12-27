module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ChargePatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ToScore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.ToScoreMetric

/-!
# Tensor rule for charge lattices; properties of the HN output
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open SharedCat _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open scoped SimpleScore Score

variable {A : Arith} {X Y : A.C} {f : SimpleScore (Cut X)} {g : SimpleScore (Cut Y)}

namespace Depth

theorem tensor_onSub (d : Depth A) (S : Subobject X) (T : Subobject Y) :
    S.tensor (d.onSub T) = d.onSub (S.tensor T) := by
  rw [Subobject.tensor_def S T, onSub_image, tr_tensor_assoc, Subobject.image_comp_epi,
    ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, ← Subobject.tensor_image,
    imageSubobject_mono S.arrow, Subobject.mk_arrow, ← onSub_eq]

theorem onSub_tensor (d : Depth A) (S : Subobject X) (T : Subobject Y) :
    (d.onSub S).tensor T = d.onSub (S.tensor T) := by
  rw [← Subobject.push_tensor_braiding T (d.onSub S), tensor_onSub, ← onSub_push,
    Subobject.push_tensor_braiding]

end Depth

private theorem sup_tensor_le {ι : Type*} (s : Finset ι) (F : ι → Subobject X)
    (T : Subobject Y) (U : Subobject (X ⊗ Y))
    (h : ∀ i, (F i).tensor T ≤ U) : (s.sup F).tensor T ≤ U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Subobject.sup_tensor]
    exact sup_le (h i) ih

private theorem tensor_sup_le {ι : Type*} (s : Finset ι) (F : ι → Subobject Y)
    (S : Subobject X) (U : Subobject (X ⊗ Y))
    (h : ∀ i, S.tensor (F i) ≤ U) : S.tensor (s.sup F) ≤ U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Subobject.tensor_sup]
    exact sup_le (h i) ih

private theorem mass_full {S : Subobject X} (h : liftCut S = ⊤) :
    mass (S : A.C) = mass X := by
  simpa using congrArg size h

private theorem tensor_nonpos (hf : f ≤ 0) (hg : g ≤ 0) : f ⊠ₐ g ≤ 0 := by
  simpa using SimpleScore.tensor_mono hf hg

theorem Shift.patch_tensor [Bundle X] [Bundle Y] (v : Shift A)
    (hf : f.Rational) (hg : g.Rational) (hf0 : f ≤ 0) (hg0 : g ≤ 0) :
    v.patch (f ⊠ₐ g) = (v.patch f).tensor (v.patch g) := by
  symm
  apply eq_of_subdeg_le
  · rw [Shift.patch_def v f, Shift.patch_def v g]
    refine sup_tensor_le _ _ _ _ (fun s => tensor_sup_le _ _ _ _ (fun t => ?_))
    by_cases hs : s ≤ 0
    · by_cases ht : t ≤ 0
      · rw [Depth.tensor_onSub, Depth.onSub_tensor, ← Depth.add_onSub,
          ← v.map_add (neg_nonneg.mpr hs) (neg_nonneg.mpr ht), ← neg_add,
          ← (hf _).sat_tensor (hg _)]
        exact le_trans (Depth.onSub_mono _ (((hf _).tensor (hg _)).sat_mono
          (hf.tensor hg _) (SimpleScore.le_level_tensor le_rfl))) (v.onSub_le_patch ..)
      · have hb := hg0 t
        rw [SimpleScore.level_zero, _root_.ite_eq_right ht, le_bot_iff] at hb
        simp [hb]
    · have hb := hf0 s
      rw [SimpleScore.level_zero, _root_.ite_eq_right hs, le_bot_iff] at hb
      simp [hb]
  · rw [liftCut_tensor]
    simp
  · rw [subdeg_patch v (hf.tensor hg) (tensor_nonpos hf0 hg0), subdeg_tensor,
      subdeg_patch v hf hf0, subdeg_patch v hg hg0, mass_full (v.liftCut_patch f),
      mass_full (v.liftCut_patch g), deg_tensor, SimpleScore.trace_tensor]
    exact le_of_eq (by ring)

namespace Region
variable {ι : Type*} [Fintype ι] (R : Region A ι)
    {F : ι → SimpleScore (Cut X)} {G : ι → SimpleScore (Cut Y)}

theorem modify_tensor [Bundle X] [Bundle Y]
    (hf : ∀ i, (F i).Rational) (hg : ∀ i, (G i).Rational)
    (hf0 : ∀ i, F i ≤ 0) (hg0 : ∀ i, G i ≤ 0) :
    R.modify (fun i => F i ⊠ₐ G i) = (R.modify F).tensor (R.modify G) := by
  symm
  apply eq_of_subdeg_le
  · rw [le_modify]
    intro i
    rw [Shift.patch_tensor _ (hf i) (hg i) (hf0 i) (hg0 i)]
    exact Subobject.tensor_mono (R.modify_le_patch ..) (R.modify_le_patch ..)
  · rw [liftCut_tensor]
    simp
  · rw [subdeg_modify R (fun i => (hf i).tensor (hg i)) (fun i => tensor_nonpos (hf0 i) (hg0 i)),
      subdeg_tensor, subdeg_modify R hf hf0, subdeg_modify R hg hg0,
      mass_full (R.liftCut_modify F), mass_full (R.liftCut_modify G), deg_tensor]
    simp_rw [SimpleScore.trace_tensor]
    rw [mul_add, add_mul, add_add_add_comm (_ * deg _) (mass _ * _) (deg _ * _),
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact le_of_eq (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by ring))

private theorem fl_shift (f : SimpleScore (Cut X)) (a b : ℝ) :
    (f.shift a).shift b = f.shift (a + b) :=
  SimpleScore.ext fun s => by rw [SimpleScore.level_shift, SimpleScore.level_shift,
    SimpleScore.level_shift, show s - b - a = s - (a+b) by ring]

private theorem sc_shift (f : Score (Cut X)) (a b : ℝ) :
    (f.shift a).shift b = f.shift (a + b) :=
  Score.ext fun s => by rw [Score.level_shift, Score.level_shift,
    Score.level_shift, show s - b - a = s - (a+b) by ring]

private theorem effective (f : SimpleScore (Cut X)) :
    f.shift (-f.separates.choose) ≤ 0 := by
  rw [SimpleScore.zero_eq, SimpleScore.le_const_iff, SimpleScore.strict_shift,
    zero_sub, neg_neg]
  exact bot_unique ((f.strict_le_level _).trans f.separates.choose_spec.le)

section
variable [Bundle X]

private theorem change_above (hf : ∀ i, (F i).Rational)
    {a b : ι → ℝ} (ha : ∀ i, (F i).shift (-a i) ≤ 0) (h : a ≤ b) :
    (tone (R.modify (fun i => (F i).shift (-a i)))).shift (∑ i, R.weight i * a i) =
      (tone (R.modify (fun i => (F i).shift (-b i)))).shift (∑ i, R.weight i * b i) := by
  have e : (fun i => (F i).shift (-b i)) =
      fun i => ((F i).shift (-a i)).shift (a i - b i) := by
    funext i
    rw [fl_shift]
    congr 1
    ring
  have hc := fun i => sub_nonpos.mpr (h i)
  rw [e, modify_shift R (fun i => (hf i).shift _) ha hc, tone_onSub (R.liftCut_modify _),
    sc_shift, Depth.cost_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Shift.cost_apply _ (neg_nonneg.mpr (hc i))]
  unfold weight
  ring

/-- Use any effective representative, adding the scalar shift back on output. -/
theorem hn_as_tone (hf : ∀ i, (F i).Rational) {a : ι → ℝ}
    (ha : ∀ i, (F i).shift (-a i) ≤ 0) :
    R.hn F = (tone (R.modify (fun i => (F i).shift (-a i)))).shift (∑ i, R.weight i * a i) := by
  rw [hn_def]
  exact (R.change_above hf (fun i => effective (F i)) le_sup_left).trans
    (R.change_above hf ha le_sup_right).symm

theorem hn_eq_tone (hf : ∀ i, (F i).Rational) (hf0 : ∀ i, F i ≤ 0) :
    R.hn F = tone (R.modify F) := by
  simpa using R.hn_as_tone hf (a := fun _ => 0) (by simpa)

theorem hn_shift (hf : ∀ i, (F i).Rational) (a : ι → ℝ) :
    R.hn (fun i => (F i).shift (a i)) = (R.hn F).shift (∑ i, R.weight i * a i) := by
  let b := fun i => (F i).separates.choose
  have hb : ∀ i, (F i).shift (-b i) ≤ 0 := fun i => effective (F i)
  have e (i) : ((F i).shift (a i)).shift (-(b i + a i)) = (F i).shift (-b i) := by
    rw [fl_shift]
    congr 1
    ring
  rw [R.hn_as_tone (fun i => (hf i).shift (a i)) (a := fun i => b i + a i)
      (fun i => (e i).le.trans (hb i)),
    R.hn_as_tone hf hb, sc_shift]
  simp_rw [e, mul_add, Finset.sum_add_distrib]

theorem rational_level_hn (F : ι → SimpleScore (Cut X)) (s : ℝ) :
    Rational ((R.hn F).level s) := by
  rw [hn_def]
  exact rational_level_tone (R.liftCut_modify _) _

theorem l1_hn (F : ι → SimpleScore (Cut X)) : (R.hn F).L1 := by
  rw [hn_def]
  exact (l1_tone (R.liftCut_modify _)).shift _

theorem trace_hn (hf : ∀ i, (F i).Rational) :
    (R.hn F).trace = deg X + ∑ i, R.weight i * (F i).trace := by
  rw [R.hn_as_tone hf (fun i => effective (F i)),
    Score.trace_shift (l1_tone (R.liftCut_modify _)),
    trace_tone (R.liftCut_modify _),
    subdeg_modify R (fun i => (hf i).shift _) (fun i => effective (F i)),
    add_assoc, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [SimpleScore.trace_shift]; ring

@[simp] theorem hn_zero : R.hn (fun _ => (0 : SimpleScore (Cut X))) = pitch X := by
  rw [R.hn_eq_tone (fun _ => SimpleScore.rational_zero) (fun _ => le_rfl),
    modify_zero, tone_top]

theorem hn_const (a : ι → ℝ) :
    R.hn (fun i => SimpleScore.const (a i)) = (pitch X).shift (∑ i, R.weight i * a i) := by
  simpa using R.hn_shift (X := X) (fun _ => SimpleScore.rational_zero) a

theorem push_hn_le [Bundle Y] (hf : ∀ i, (F i).Rational) (hg : ∀ i, (G i).Rational)
    (e : X ⟶ Y) (h : ∀ i s, pushCut e ((F i).level s) ≤ (G i).level s) (s : ℝ) :
    pushCut e ((R.hn F).level s) ≤ (R.hn G).level s := by
  let a i := max (F i).separates.choose (G i).separates.choose
  have hf0 (i) : (F i).shift (-a i) ≤ 0 :=
    (SimpleScore.shift_mono le_rfl (neg_le_neg (le_max_left ..))).trans (effective _)
  have hg0 (i) : (G i).shift (-a i) ≤ 0 :=
    (SimpleScore.shift_mono le_rfl (neg_le_neg (le_max_right ..))).trans (effective _)
  rw [R.hn_as_tone hf hf0, R.hn_as_tone hg hg0]
  exact push_tone_le (R.liftCut_modify _) (R.liftCut_modify _) e
    (R.push_modify_le (fun i => (hf i).shift _) (fun i => (hg i).shift _) e
      (fun i _ => h i _)) _

theorem hn_mono {F' : ι → SimpleScore (Cut X)}
    (hf : ∀ i, (F i).Rational) (hg : ∀ i, (F' i).Rational) (h : ∀ i, F i ≤ F' i) :
    R.hn F ≤ R.hn F' := by
  intro s
  simpa using R.push_hn_le hf hg (𝟙 X) (fun i t => by simpa using h i t) s

theorem hn_slide [Bundle Y] (hf : ∀ i, (F i).Rational) (e : X ≅ Y) :
    R.hn (fun i => e ▶ₐ F i) = e ▶ₛ R.hn F := by
  symm
  have hg := fun i => (hf i).slideIso e
  apply le_antisymm (R.push_hn_le hf hg e.hom (fun _ _ => le_rfl))
  rw [← Score.slideIso_slideIso_symm e (R.hn _)]
  apply Score.map_mono
  apply R.push_hn_le hg hf
  intro i s
  change (e.symm ▶ₐ e ▶ₐ F i).level s ≤ _
  simp

theorem d₁_hn_le {F' : ι → SimpleScore (Cut X)}
    (hf : ∀ i, (F i).Rational) (hg : ∀ i, (F' i).Rational) :
    (R.hn F).d₁ (R.hn F') ≤ ∑ i, R.weight i * (F i).d₁ (F' i) := by
  have hp := fun i => (hf i).sup (hg i)
  have hm := fun i => (hf i).inf (hg i)
  rw [Score.d₁_trace (R.l1_hn _) (R.l1_hn _)]
  apply le_trans (sub_le_sub
    (Score.trace_mono ((R.l1_hn _).sup (R.l1_hn _)) (R.l1_hn _) (sup_le
      (R.hn_mono hf hp fun _ => le_sup_left)
      (R.hn_mono hg hp fun _ => le_sup_right)))
    (Score.trace_mono (R.l1_hn _) ((R.l1_hn _).inf (R.l1_hn _)) (le_inf
      (R.hn_mono hm hf fun _ => inf_le_left)
      (R.hn_mono hm hg fun _ => inf_le_right))))
  rw [R.trace_hn hp, R.trace_hn hm, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp_rw [SimpleScore.d₁_trace, mul_sub]
  exact le_rfl

theorem hn_tensor [TensorSlope A] [Bundle Y]
    (hf : ∀ i, (F i).Rational) (hg : ∀ i, (G i).Rational) :
    R.hn (fun i => F i ⊠ₐ G i) = R.hn F ⊠ₛ R.hn G := by
  let a i := (F i).separates.choose
  let b i := (G i).separates.choose
  have hf0 (i) : (F i).shift (-a i) ≤ 0 := effective _
  have hg0 (i) : (G i).shift (-b i) ≤ 0 := effective _
  have e (i) : (F i ⊠ₐ G i).shift (-(a i+b i)) =
      (F i).shift (-a i) ⊠ₐ (G i).shift (-b i) := by
    rw [SimpleScore.tensor_shift, SimpleScore.shift_tensor, fl_shift, neg_add]
  rw [R.hn_as_tone hf hf0, R.hn_as_tone hg hg0,
    R.hn_as_tone (fun i => (hf i).tensor (hg i)) (a := fun i => a i + b i)
      (fun i => (e i).le.trans (tensor_nonpos (hf0 i) (hg0 i)))]
  simp_rw [e, mul_add, Finset.sum_add_distrib]
  rw [R.modify_tensor (fun i => (hf i).shift _) (fun i => (hg i).shift _) hf0 hg0,
    tone_tensor (R.liftCut_modify _) (R.liftCut_modify _)]
  rw [← sc_shift, Score.boxtimes, ← Score.shift_add, ← Score.add_shift]
  rfl

end

variable [Neutral X]

theorem hn_const_neutral (a : ι → ℝ) :
    R.hn (fun i => (SimpleScore.const (a i) : SimpleScore (Cut X))) =
      Score.const (∑ i, R.weight i * a i) := by
  rw [R.hn_const, pitch_neutral, Score.zero_shift]

theorem const_le_hn (hf : ∀ i, (F i).Rational)
    {a : ι → ℝ} (h : ∀ i, SimpleScore.const (a i) ≤ F i) :
    Score.const (∑ i, R.weight i * a i) ≤ R.hn F := by
  rw [← R.hn_const_neutral a]
  exact R.hn_mono (fun _ => SimpleScore.rational_const _) hf h

theorem hn_le_const (hf : ∀ i, (F i).Rational)
    {a : ι → ℝ} (h : ∀ i, F i ≤ SimpleScore.const (a i)) :
    R.hn F ≤ Score.const (∑ i, R.weight i * a i) := by
  rw [← R.hn_const_neutral a]
  exact R.hn_mono hf (fun _ => SimpleScore.rational_const _) h

theorem bounded_hn (hf : ∀ i, (F i).Rational) : (R.hn F).Bounded := by
  exact ⟨_,_, R.const_le_hn hf (fun i =>
    (SimpleScore.const_le_iff ..).mpr (F i).exhaustive.choose_spec),
    R.hn_le_const hf (fun i =>
      (SimpleScore.le_const_iff ..).mpr (bot_unique (((F i).strict_le_level _).trans
        (F i).separates.choose_spec.le)))⟩

theorem common_le_level_hn (hf : ∀ i, (F i).Rational)
    {U : Cut X} (hu : Clear U)
    {a : ι → ℝ} (h : ∀ i, U ≤ (F i).level (a i)) :
    U ≤ (R.hn F).level (∑ i, R.weight i * a i) := by
  have := hu.neutral
  have hp (i) (s) :
      pushCut (sat U).arrow ((SimpleScore.const (a i)).level s) ≤ (F i).level s := by
    rw [SimpleScore.level_const]
    split
    · rw [pushCut_arrow_top, hu.rational.liftCut_sat]
      exact (h i).trans ((F i).antitone ‹_›)
    · simp
  have h' := R.push_hn_le (fun i => SimpleScore.rational_const (a i)) hf _ hp
    (∑ i, R.weight i * a i)
  rwa [R.hn_const_neutral, Score.level_const, _root_.ite_eq_left le_rfl, pushCut_arrow_top,
    hu.rational.liftCut_sat] at h'

theorem hn_diag (hf : f.Clear) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    R.hn (fun i => f.scale (a i)) = f.toScore.scale (∑ i, R.weight i * a i) := by
  have hf' := fun i => hf.rational.scale (a i)
  have hw : 0 ≤ ∑ i, R.weight i * a i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (R.shift i).weight_pos.le (ha i)
  symm
  apply Score.eq_of_le_of_trace (f.bounded_toScore.l1.scale _) (R.l1_hn _)
  · have h (s : ℝ) : f.level s ≤ (R.hn (fun i => f.scale (a i))).level
        ((∑ i, R.weight i * a i) * s) := by
      rw [Finset.sum_mul]; simp_rw [mul_assoc]
      apply R.common_le_level_hn hf' (hf _)
      intro i
      rcases (ha i).eq_or_lt with hi|hi
      · rw [← hi]; simp
      rw [SimpleScore.level_scale _ hi, mul_div_cancel_left₀ _ hi.ne']
    rcases hw.eq_or_lt with hz|hw
    · obtain ⟨s,hs⟩ := f.exhaustive
      rw [← hz, Score.scale_zero, Score.zero_eq, Score.const_le_iff]
      exact top_unique (by simpa only [hs, ← hz, zero_mul] using h s)
    intro t
    rw [Score.level_scale _ hw]
    exact (h _).trans (by rw [mul_div_cancel₀ _ hw.ne'])
  · rw [R.trace_hn hf', Score.trace_scale _ hw, SimpleScore.trace_toScore, deg_eq_zero,
      zero_add, Finset.sum_mul]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [SimpleScore.trace_scale _ (ha i), mul_assoc])

theorem hn_static (hw : ∑ i, R.weight i = 1) (hf : f.Clear) :
    R.hn (fun _ => f) = f.toScore := by
  simpa [hw] using R.hn_diag hf (a := fun _ => 1) (fun _ => zero_le_one)

end Region

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
