module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Mosaic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mul
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PullDirect
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Binary

/-!
# Playing readings through the output sum

Construct the plane by tensor product, and each reading as pullback
from the output sum by the appropriate block quotient map.
-/

@[expose] public noncomputable section

/-!
## Pulling readings back from an output sum

Degree formula and stability of pairings up to the defect of the map.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P7.Energy
open P2 SharedCat MeasureTheory _root_.CategoryTheory CategoryTheory Limits
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject (pull push pull_mono pull_iInf pull_top push_pull)

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  {X Y : C} (A : X ⟶ Y)

/-- Pull back flags; a cap is used so the blocks separate even if
the ambient map has kernel. -/
def back (h : ℝ) (f : Score (Subobject Y)) : Score (Subobject X) where
  level t := if t ≤ h then pull A (f.level t) else ⊥
  left t := by
    rcases le_or_gt t h with ht | ht
    · rw [_root_.ite_eq_left ht, f.left t, pull_iInf]
      refine iInf_congr fun s => ?_
      rw [pull_iInf]
      exact iInf_congr fun hs => (_root_.ite_eq_left (hs.le.trans ht)).symm
    · obtain ⟨s, hs, hs'⟩ := exists_between ht
      rw [_root_.ite_eq_right ht.not_ge]
      exact (bot_unique (iInf₂_le_of_le s hs' (_root_.ite_eq_right hs.not_ge).le)).symm
  separates := bot_unique (iInf_le_of_le (h + 1) (_root_.ite_eq_right (by linarith)).le)
  exhaustive := by
    apply top_unique
    rw [← pull_top A, ← f.exhaustive, pull_iSup_directed A f.antitone.directed_le]
    refine iSup_mono' fun t => ⟨min t h, ?_⟩
    rw [_root_.ite_eq_left (min_le_right ..)]
    exact pull_mono _ (f.antitone (min_le_left ..))

lemma back_level (h f t) :
    (back A h f).level t = if t ≤ h then pull A (f.level t) else ⊥ := rfl

variable {h : ℝ} (hh : 0 ≤ h) {f g : Score (Subobject Y)} (hf : Box h f)

include hh hf in
lemma back_box : Box h (back A h f) where
  lo := by
    rw [Score.const_le_iff, back_level, _root_.ite_eq_left (neg_le_self hh),
      Score.level_top_of_le hf.lo le_rfl, pull_top]
  hi := by intro t; rw [back_level, Score.level_const]; split <;> simp

omit [Length.Complete C] in
lemma layer_pull (S : Subobject Y) (U : Subobject X) :
    size (pull A S ⊓ U) = size (S ⊓ push A U) + size (U ⊓ kernelSubobject A) := by
  rw [inf_comm _ U, inf_comm S]
  have he := dirDist_push A U S
  unfold dirDist at he
  linarith only [he, size_inf_add_size_push A U]

/-- Exact return for uncapped readings with matching levels modulo kernel. -/
lemma deg_return {g : Score (Subobject X)} (hf : f.L1) (hg : g.L1)
    (he : ∀ t, pull A (f.level t) = kernelSubobject A ⊔ g.level t) (U) :
    f.deg (push A U) = g.deg (U ⊔ kernelSubobject A) - g.deg (kernelSubobject A) := by
  rw [Score.deg_layer hf, Score.deg_layer hg, Score.deg_layer hg,
    ← integral_sub (hg.integrable_deg_layer _) (hg.integrable_deg_layer _)]
  congr 1
  ext t
  let K := kernelSubobject A
  have sz : size (push A U) = size (U ⊔ K) - size K := by
    linarith only [size_inf_add_size_push A U, size_inf_add_size_sup U K]
  have hdir : dirDist (push A U) (f.level t) =
      dirDist (U ⊔ K) (g.level t) - dirDist K (g.level t) := by
    rw [dirDist_push, he, dirDist_eq_size_sup_sub, dirDist_eq_size_sup_sub,
      dirDist_eq_size_sup_sub, sup_assoc]
    unfold K
    ring
  rw [inf_comm (f.level t), inf_comm (g.level t), inf_comm (g.level t)]
  unfold dirDist at hdir
  split <;> linarith only [hdir, sz]

/-- Offset trick of P7: a degree estimate returned modulo K costs little
for small K, even if R is large, so long as D tracks R within h. -/
private lemma offset {L : Type*} [CompleteLattice L] [MetricSpace L]
    [LengthLattice L] [CompleteSpace L] (K U : L) {R D : Score L} {a : ℝ}
    (hr : R.L1) (hd : D.L1) (hlo : R.shift (-h) ≤ D) (hhi : D ≤ R.shift h)
    (ha : R.deg (U ⊔ K) - R.deg K + a ≤ D.deg (U ⊔ K) - D.deg K) :
    R.deg U + (a + h * size (U ⊓ K)) ≤ D.deg U + 2 * h * size K := by
  have h₁ := Score.deg_mono (hr.shift _) hd hlo K
  have h₂ := Score.deg_delta_mono hd (hr.shift _) hhi (show U ≤ U ⊔ K from le_sup_left)
  simp only [Score.deg_shift hr] at h₁ h₂
  linarith only [ha, h₁, h₂, congrArg (h * ·) (size_inf_add_size_sup U K)]

def defect := size (kernelSubobject A) + codim (imageSubobject A)

omit [Length.Complete C] in
lemma defect_eq :
    defect A = codim (⊥ : Subobject Y) - codim (⊥ : Subobject X) +
      2 * size (kernelSubobject A) := by
  have := size_inf_add_size_push A ⊤
  rw [CategoryTheory.Subobject.push_top, top_inf_eq] at this
  simp only [defect, codim, size_bot]
  linarith

include hh hf

lemma back_deg (U) :
    (back A h f).deg U = f.deg (push A U) + h * size (U ⊓ kernelSubobject A) := by
  have hb := back_box A hh hf
  have bh := neg_le_self hh
  have he :
      (∫ t in -h..h, size ((back A h f).level t ⊓ U)) =
        ∫ t in -h..h, size (f.level t ⊓ push A U) + size (U ⊓ kernelSubobject A) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le bh] at ht
    rw [back_level, _root_.ite_eq_left ht.2, layer_pull]
  have m : Antitone fun t => size (f.level t ⊓ push A U) :=
    fun _ _ ht => size_mono (inf_le_inf (f.antitone ht) le_rfl)
  rw [Score.deg_interval bh hb.lo hb.hi, Score.deg_interval bh hf.lo hf.hi,
    he, intervalIntegral.integral_add m.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, ← size_inf_add_size_push A U]
  ring

lemma back_deg_error (S) :
    |(back A h f).deg (pull A S) - f.deg S| ≤ h * defect A := by
  rw [defect, mul_add]
  apply (abs_sub_le _ (f.deg (push A (pull A S))) _).trans
  apply add_le_add
  · rw [back_deg A hh hf, add_sub_cancel_left, abs_of_nonneg
      (mul_nonneg hh (size_nonneg _))]
    exact mul_le_mul_of_nonneg_left (size_mono inf_le_right) hh
  · rw [push_pull, abs_sub_comm]
    apply (Score.deg_delta_abs hf.l2.l1 hf.lo hf.hi inf_le_right).trans
    apply mul_le_mul_of_nonneg_left _ hh
    have := codim_inf_le (imageSubobject A) S
    unfold codim at *
    linarith

lemma back_trace :
    |(back A h f).trace - f.trace| ≤ h * defect A := by
  simpa using back_deg_error A hh hf ⊤

lemma back_inner (hg : Box h g) :
    |(back A h f).inner (back A h g) - f.inner g| ≤ 3 * h ^ 2 * defect A := by
  have fb := back_box A hh hf
  have gb := back_box A hh hg
  have bh := neg_le_self hh
  rw [Score.inner_interval fb.l2 bh gb.lo gb.hi, Score.inner_interval hf.l2 bh hg.lo hg.hi,
    add_sub_add_comm, ← mul_sub]
  apply (abs_add_le ..).trans
  rw [show 3 * h ^ 2 * defect A = h * (h * defect A) + (h * defect A) * |h - -h| by
    rw [abs_of_nonneg (sub_nonneg.mpr bh)]
    ring]
  apply add_le_add
  · rw [abs_mul, abs_neg, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left (back_trace A hh hf) hh
  · rw [← intervalIntegral.integral_sub
      (fb.l2.intervalIntegrable_deg bh gb.lo gb.hi)
      (hf.l2.intervalIntegrable_deg bh hg.lo hg.hi), ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le bh] at ht
    rw [Real.norm_eq_abs, back_level, _root_.ite_eq_left ht.2]
    exact back_deg_error A hh hf _

end BSD.P7.Energy

/-!
## Output flags on a direct sum

The block construction (tensoring with an object per block, then taking
direct sum) preserves the flag operations. Law, including pair law, is
the sum with weights the block masses.
-/

namespace BSD.P7.Energy

open P2 SharedCat MeasureTheory
open scoped NNReal

variable (Y Z : Type*) [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
  [CompleteLattice Z] [MetricSpace Z] [LengthLattice Z]
variable (I : Type) [Fintype I]

/-- A map like taking the direct sum of blocks of specified lengths. -/
structure Stack where
  sum : BoundedLatticeHom (I → Y) Z
  mass : I → ℝ≥0
  size_sum (y) : size (sum y) = ∑ i, (mass i : ℝ) * size (y i)

namespace Stack

variable {Y Z I} (S : Stack Y Z I)

lemma dist_sum (x y) : dist (S.sum x) (S.sum y) = ∑ i, (S.mass i : ℝ) * dist (x i) (y i) := by
  simp [LengthLattice.dist_eq, ← map_sup, ← map_inf, size_sum, mul_sub,
    Finset.sum_sub_distrib]

lemma continuous : Continuous S.sum := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h : Continuous (fun y : I → Y => dist (S.sum y) (S.sum x)) := by
    simp_rw [dist_sum]
    fun_prop
  simpa using h.tendsto x

variable [CompleteSpace Y] [CompleteSpace Z]

def out (f : I → Score Y) : Score Z :=
  .ofValid (fun t => S.sum (fun i => (f i).level t)) (by
    apply Score.valid_of_limits
    · intro t s h
      exact OrderHomClass.mono S.sum fun i => (f i).antitone h
    · intro a
      exact (S.continuous.tendsto _).comp
        (tendsto_pi_nhds.mpr fun i => (f i).tendsto_level_left a)
    · rw [← map_top S.sum]
      exact (S.continuous.tendsto _).comp
        (tendsto_pi_nhds.mpr fun i => (f i).tendsto_level_atBot)
    · rw [← map_bot S.sum]
      exact (S.continuous.tendsto _).comp
        (tendsto_pi_nhds.mpr fun i => (f i).tendsto_level_atTop))

lemma level (f t) : (S.out f).level t = S.sum (fun i => (f i).level t) := rfl

lemma out_add (f g) : S.out f + S.out g = S.out (fun i => f i + g i) := by
  rw [Score.add_eq_iff']
  intro a b
  simp only [level, ← map_sup, ← map_inf]
  exact ⟨OrderHomClass.mono S.sum fun i => Score.inf_le_level_add le_rfl,
    OrderHomClass.mono S.sum fun i => Score.level_add_le_sup le_rfl⟩

private lemma real_sum {Ω : Type*} [MeasurableSpace Ω] (μ : I → Measure Ω)
    [∀ i, IsFiniteMeasure (μ i)] (s) :
    (∑ i, μ i).real s = ∑ i, (μ i).real s := by
  simp [Measure.real, Measure.finsetSum_apply, ENNReal.toReal_sum]

lemma law (f) : (S.out f).law = ∑ i, S.mass i • (f i).law := by
  apply Score.ext_real_Ici
  simp [level, size_sum, real_sum]

lemma pair (f g) : (S.out f).pair (S.out g) = ∑ i, S.mass i • (f i).pair (g i) := by
  apply Score.ext_real_rect
  intro a b
  simp only [real_sum, measureReal_nnreal_smul_apply, Score.pair_rect, level, ← map_inf,
    size_sum, Pi.inf_apply]

variable {f g : I → Score Y}

lemma box {h} (hf : ∀ i, Box h (f i)) : Box h (S.out f) where
  lo := by
    rw [Score.const_le_iff, level]
    simp_rw [Score.level_top_of_le (hf _).lo le_rfl]
    exact map_top _
  hi := by
    intro t
    rw [Score.level_const]
    split
    · exact le_top
    · rename_i ht
      rw [level]
      simp_rw [Score.level_bot_of_lt (hf _).hi (not_le.mp ht)]
      exact (map_bot S.sum).le

lemma l1 (hf : ∀ i, (f i).L1) : (S.out f).L1 := by
  rw [Score.L1, S.law, integrable_finsetSum_measure]
  exact fun i _ => Integrable.smul_measure_nnreal (hf i)

lemma trace (hf : ∀ i, (f i).L1) :
    (S.out f).trace = ∑ i, (S.mass i : ℝ) * (f i).trace := by
  rw [Score.trace, law, integral_finsetSum_measure]
  · simp [Score.trace, integral_smul_nnreal_measure, NNReal.smul_def]
  exact fun i _ => Integrable.smul_measure_nnreal (hf i)

lemma inner (hf : ∀ i, (f i).L2) (hg : ∀ i, (g i).L2) :
    (S.out f).inner (S.out g) = ∑ i, (S.mass i : ℝ) * (f i).inner (g i) := by
  rw [Score.inner, pair, integral_finsetSum_measure]
  · simp [Score.inner, integral_smul_nnreal_measure, NNReal.smul_def]
  exact fun i _ => ((hf i).integrable_mul (hg i)).smul_measure_nnreal

end Stack

end BSD.P7.Energy

/-! ## Tensor construction -/

namespace BSD.P7.Energy

open P2 SharedCat _root_.CategoryTheory CategoryTheory MonoidalCategory

variable {C : Type*} [SmallCategory C] [Abelian C] [Length C] [Length.Complete C]
    [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C]

abbrev tensorPlane {X Y : C} (hx : size (⊤ : Subobject X) = 1) (hy : len Y = 1) :
    Plane (Subobject X) where
  Y := Subobject Y
  Z := Subobject (X ⊗ Y)
  topX := hx
  topY := by simpa
  topZ := by simp [len_tensor_obj, hy]; simpa using hx
  cylX :=
   { toFun a := a.tensor ⊤
     map_bot' := by simp
     map_top' := by simp
     map_sup' _ _ := Subobject.sup_tensor ..
     map_inf' _ _ := Subobject.inf_tensor .. }
  cylY :=
   { toFun b := Subobject.tensor ⊤ b
     map_bot' := by simp
     map_top' := by simp
     map_sup' _ _ := Subobject.tensor_sup ..
     map_inf' _ _ := Subobject.tensor_inf .. }
  independent x y := by
    change size (x.tensor ⊤ ⊓ Subobject.tensor ⊤ y) = _
    rw [← Subobject.tensor_eq_inf, size_tensor]
  rich := .sub _ _

theorem perm_block {X Y : C}
    (hx : size (⊤ : Subobject X) = 1) (hy : len Y = 1)
    (e : Y ≅ Y) (x : Subobject X) (y : Subobject Y) :
    (Subobject.pushOrderIso (X ◁ e.hom)) ((tensorPlane hx hy).block x y) =
      (tensorPlane hx hy).block x (Subobject.pushOrderIso e.hom y) := by
  change Subobject.push (X ◁ e.hom) (x.tensor ⊤ ⊔ Subobject.tensor ⊤ y) = _
  have he : Subobject.push e.hom ⊤ = ⊤ := map_top (Subobject.pushOrderIso e.hom)
  rw [Subobject.push_sup, Subobject.push_tensor_whiskerLeft, Subobject.push_tensor_whiskerLeft,
    he]
  rfl

namespace Output

open Limits
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding map_bot

variable {X : C} (Y : C)
variable {I : Type} [Fintype I] (K : I → Subobject X)

abbrev target := ⨁ (fun i => (K i).quot ⊗ Y)

def blockMap : X ⊗ Y ⟶ target Y K :=
  biproduct.lift (fun i => (K i).proj ⊗ₘ 𝟙 Y)

def latticeMap : BoundedLatticeHom (I → Subobject Y) (Subobject (target Y K)) where
  toFun f := directSum (fun i => Subobject.tensor ⊤ (f i))
  map_bot' := by simp
  map_top' := by simp
  map_sup' _ _ := by simp only [Pi.sup_apply, tensor_sup, directSum_sup]
  map_inf' _ _ := by simp only [Pi.inf_apply, tensor_inf, directSum_inf]

def stack : Stack (Subobject Y) (Subobject (target Y K)) I where
  sum := latticeMap Y K
  mass i := ⟨codim (K i), codim_nonneg _⟩
  size_sum y := by
    change size (directSum _) = ∑ i, codim (K i) * size (y i)
    simp only [size_directSum, size_tensor, size_top, len_quot, codim]

variable {Y} (hx : size (⊤ : Subobject X) = 1) (hy : len Y = 1)
local notation "Q" => tensorPlane hx hy
local notation "S" => stack Y K
local notation "A" => blockMap Y K

lemma pull_sum (y) :
    pull A ((S).sum y) = Finset.univ.inf (fun i => (Q).block (K i) (y i)) := by
  change pull _ (directSum _) = _
  have ker (T : Subobject X) : kernelSubobject T.proj = T := by rw [← pull_bot, pull_proj_bot]
  simp_rw [blockMap, pull_lift_directSum, pull_tensor, tensorHom_id, kernel_whiskerRight, ker,
    pull_top, pull_id]
  rfl

lemma pull_constant (y) :
    pull A ((S).sum fun _ => y) = (Q).block (Finset.univ.inf K) y := by
  rw [pull_sum K hx hy, (Q).block_finset_inf_left]

lemma kernel_eq : kernelSubobject A = (Q).cylX (Finset.univ.inf K) := by
  rw [← pull_bot, ← map_bot (S).sum]
  exact (pull_constant K hx hy ⊥).trans ((Q).block_bot_right _)

include hx hy

lemma defect_arrow : defect A = deficit K := by
  rw [defect_eq, codim_bot, codim_bot, kernel_eq K hx hy, (Q).cylX_size, deficit,
    ← map_top (S).sum, (S).size_sum, (Q).topZ]
  congr 2
  apply Finset.sum_congr rfl
  intros
  simp [stack, hy]
  rfl

lemma deg_constant {f : Score (Subobject Y)} (hf : f.L2) (U) :
    ((S).out fun _ => f).deg (push A U) =
      (raise Q f).deg (U ⊔ kernelSubobject A) - (raise Q f).deg (kernelSubobject A) := by
  refine deg_return A ((S).l1 fun _ => hf.l1) (raise_l2 Q hf).l1 (fun t => ?_) U
  rw [(S).level, pull_constant K hx hy, kernel_eq K hx hy]
  rfl

def play (h) (f) := back A h ((S).out f)

lemma levels (h) (f : I → Score (Subobject Y)) (t) :
    (play K h f).level t =
      if t ≤ h then Finset.univ.inf (fun i => (Q).block (K i) ((f i).level t)) else ⊥ := by
  rw [play, back_level, (S).level, pull_sum K hx hy]

variable {h : ℝ} (hh : 0 ≤ h) {f g : I → Score (Subobject Y)} (hf : ∀ i, Box h (f i))
include hh hf

lemma trace :
    |(play K h f).trace - ∑ i, codim (K i) * (f i).trace| ≤ h * deficit K := by
  have h := back_trace A hh ((S).box hf)
  rw [(S).trace (fun i => (hf i).l2.l1), defect_arrow K hx hy] at h
  exact h

lemma inner (hg : ∀ i, Box h (g i)) :
    |(play K h f).inner (play K h g) - ∑ i, codim (K i) * (f i).inner (g i)| ≤
      3 * h ^ 2 * deficit K := by
  have h := back_inner A hh ((S).box hf) ((S).box hg)
  rw [(S).inner (fun i => (hf i).l2) (fun i => (hg i).l2), defect_arrow K hx hy] at h
  exact h

lemma conserve {R D : Score (Subobject Y)} (hr : R.L2) (hd : D.L2)
    (hlo : R.shift (-h) ≤ D) (hhi : D ≤ R.shift h) (he : ∀ i, R + f i = D) (U) :
    (raise Q R).deg U + (play K h f).deg U ≤ (raise Q D).deg U + 2 * h * deficit K := by
  have hK : size (kernelSubobject A) ≤ deficit K := by
    rw [← defect_arrow K hx hy]; exact le_add_of_nonneg_right (codim_nonneg _)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hK (by positivity)))
  rw [play, back_deg A hh ((S).box hf)]
  apply offset _ _ (raise_l2 Q hr).l1 (raise_l2 Q hd).l1
    (fun t => OrderHomClass.mono (Q).cylY (hlo t)) (fun t => OrderHomClass.mono (Q).cylY (hhi t))
  rw [← deg_constant K hx hy hr, ← deg_constant K hx hy hd]
  apply (Score.deg_add ((S).l1 fun _ => hr.l1) ((S).box hf).l2.l1 _).trans_eq
  rw [(S).out_add]
  simp_rw [he]

end Output

def tensorMosaic {X Y : C} (hx : size (⊤ : Subobject X) = 1) (hy : len Y = 1) :
    Mosaic (tensorPlane hx hy) where
  play h K := Output.play K h
  levels h K := Output.levels K hx hy h
  trace hh K _ hf := Output.trace K hx hy hh hf
  inner hh K _ _ hf hg := Output.inner K hx hy hh hf hg
  conserve hh K _ _ hr hd hlo hhi _ hf := Output.conserve K hx hy hh hf hr hd hlo hhi

end BSD.P7.Energy

end OAI.NumberTheory.BirchSwinnertonDyer
