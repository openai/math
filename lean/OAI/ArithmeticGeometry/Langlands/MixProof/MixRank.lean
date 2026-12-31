module

public import OAI.NumberTheory.Langlands.Mix
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.CategoryTheory.Langlands.LocalProfileTensor
import OAI.CategoryTheory.Langlands.TailTensorExact
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.Topology.Langlands.LatticeFiniteLimit

/-!
# Rank of score mixtures

For finite samples, adding a largest sample yields a new rectangle;
its intersection with the previous mixture is the same rectangle
with second coordinate reduced to the old maximum. Hence exact
integration for the lower staircase. Then monotone limit.
-/

namespace OAI.ArithmeticGeometry.Langlands.MixProof

open CategoryTheory.Langlands NumberTheory.Langlands Topology.Langlands

open scoped Ac
open Depths Filter MeasureTheory

universe u

variable {C : Ac.{u}} [Abel C] [Measured C] {Y : C}

public theorem integrable_rank {W : ℝ → Sb Y} (hw : Monotone W)
    [LengthComplete C] {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (fun t => rk (W t)) μ := by
  refine (integrable_const (rk (⊤ : Sb Y))).mono'
    (rk_strictMono.monotone.comp hw).measurable.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg ((Sb.rk_bot Y).ge.trans (rk_strictMono.monotone bot_le))]
  exact rk_strictMono.monotone le_top

private theorem ladder (s : Finset ℝ) (W : ℝ → Sb Y) [LengthComplete C] :
    Monotone (fun x => (s.filter (· ≤ x)).sup W) := by
  intro x y h
  apply Finset.sup_mono
  intro t ht
  obtain ⟨a,b⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨a,b.trans h⟩

private theorem grid (f : ℝ → ℝ) (hf : Monotone f) :
    ∃ g : ℕ → ℝ, ∀ x b, b < f x → ∃ n, g n ≤ x ∧ b < f (g n) := by
  classical
  let J := fun q : ℚ => {x | (q : ℝ) < f x}
  have : ∀ q, ∃ z, (∃ t, IsLeast (J q) t) → IsLeast (J q) z :=
    by
      intro q
      by_cases h : ∃ t, IsLeast (J q) t
      · exact ⟨_,fun _ => h.choose_spec⟩
      · exact ⟨0,fun w => (h w).elim⟩
  choose z hz using this
  obtain ⟨g,hg⟩ := Set.countable_iff_exists_subset_range.mp
    ((Set.countable_range ((↑) : ℚ → ℝ)).union (Set.countable_range z))
  refine ⟨g, fun x b h => ?_⟩
  obtain ⟨q,bq,qx⟩ := exists_rat_btwn h
  by_cases w : ∃ y ∈ J q, y < x
  · obtain ⟨y,hy,yx⟩ := w
    obtain ⟨r,a,c⟩ := exists_rat_btwn yx
    obtain ⟨n,e⟩ := hg (Or.inl ⟨r,rfl⟩)
    exact ⟨n, e.le.trans c.le, (bq.trans hy).trans_le (hf (a.le.trans e.ge))⟩
  · have m := hz q ⟨x,qx,fun y hy => le_of_not_gt (fun yx => w ⟨y,hy,yx⟩)⟩
    obtain ⟨n,e⟩ := hg (Or.inr ⟨q,rfl⟩)
    exact ⟨n, by rw [e]; exact m.2 qx, by rw [e]; exact bq.trans m.1⟩

variable [GenericKit.{u}] [TauDepth C] [LengthComplete C] [LocalCore C]
variable [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
variable {X : FB C} {H : ℝ}

public theorem price (U : Sb (gen C X))
    (k : Killed H Y) (V : Sb Y) :
    rk ((genRed H U).tensor V) = rk U * rk V := by
  obtain ⟨A,B,f,g,h,rfl⟩ := gen_lift_cut U
  rw [genRed_range h.mono]
  conv_lhs => rw [← V.range_incl, ← Mor.range_tensor]
  change (len C).rk _ = (len (FG C)).rk _ * len C V.obj
  rw [(len (FG C)).rk_monic h.mono.gen, len_gen, ← wr_seq_wl,
    (len C).rk_seq_monic _ (monic_win_tensor X k V.incl_monic)]
  obtain ⟨a,b⟩ := tRight_rightExact V.obj (h H).exact (h H).epic
  have eq := (len C).rk_add a
  have lenMul (D : FB C) :
      len C (win H D ⊗ₒ V.obj) = len C (win 1 D) * len C V.obj := by
    obtain ⟨e⟩ := nonempty_of_isProbabilityMeasure (evalLaw C)
    rw [← evlen_eq_scalar e]
    exact evlen_win_tensor e D (k.monic V.incl_monic)
  rw [(len C).rk_epic b] at eq
  change (len C).rk ((win H).map f ▷ₐ V.obj) + len C (win H B ⊗ₒ V.obj) =
    len C (win H X ⊗ₒ V.obj) at eq
  rw [lenMul, lenMul, (len C).add (h 1), add_mul] at eq
  exact add_right_cancel eq

private theorem increment (k : Killed H Y)
    {U : Sb (gen C X)} {S T : Sb Y} (le : S ≤ T)
    {R : Sb (win H X ⊗ₒ Y)}
    (lo : (genRed H U).tensor S ≤ R) (hi : R ≤ Sb.tensor ⊤ S) :
    gap ((genRed H U).tensor T) R = rk U * (rk T - rk S) := by
  apply le_antisymm
  · refine (gap_anti_right lo _).trans ?_
    rw [gap_eq, sup_eq_left.mpr (Sb.tensor_mono le_rfl le), price _ k, price _ k, mul_sub]
  · refine le_trans ?_ (gap_anti_right hi _)
    refine le_trans ?_ ((win H X ◁ₐ S.proj).gap_push _ _)
    have e : S.proj.push S = ⊥ := by simpa using S.proj.push_ker
    rw [Sb.push_tensor, Sb.push_tensor, e, Sb.tensor_bot, Mor.aid_push, gap_eq, sup_bot_eq,
      Sb.rk_bot, sub_zero, price _ (k.epic S.proj_epic)]
    have h := (len C).sb_push_add S.proj T
    rw [Sb.ker_proj, inf_eq_right.mpr le] at h
    change rk (S.proj.push T) + rk S = rk T at h
    rw [← h, add_sub_cancel_right]

section
variable (A : Score (Sb (gen C X))) (k : Killed H Y)
    {W : ℝ → Sb Y} (hw : Monotone W)
include hw k

private theorem finite (s : Finset ℝ) :
    rk (s.sup (fun t => (genRed H (A.ge t)).tensor (W t))) =
      ∫ x, rk ((s.filter (· ≤ x)).sup W) ∂A.law := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | @insert a s sa ih =>
    let W₀ := s.sup W
    have le : W₀ ≤ W a := Finset.sup_le fun b hb => hw (sa b hb).le
    let δ := rk (W a) - rk W₀
    let f := fun x => (s.filter (· ≤ x)).sup W
    have val (x : ℝ) :
        rk (((insert a s).filter (· ≤ x)).sup W) =
          (Set.Ici a).indicator (fun _ => δ) x + rk (f x) := by
      rw [Finset.filter_insert]
      split
      · rename_i h
        have eq : s.filter (· ≤ x) = s :=
          Finset.filter_true_of_mem fun b hb => (sa b hb).le.trans h
        simp only [Finset.sup_insert, f, eq, Set.indicator_of_mem (Set.mem_Ici.mpr h)]
        rw [sup_eq_left.mpr le]
        exact (sub_add_cancel _ _).symm
      · rename_i h
        rw [Set.indicator_of_notMem (show x ∉ Set.Ici a from h), zero_add]
    simp_rw [val]
    have mono : Monotone f := ladder s W
    rw [integral_add ((integrable_const _).indicator measurableSet_Ici) (integrable_rank mono),
      integral_indicator measurableSet_Ici, setIntegral_const, A.law_real_Ici, smul_eq_mul]
    change _ = _ + ∫ x, rk (f x) ∂A.law
    rw [Finset.sup_insert, ← ih, ← sub_eq_iff_eq_add, ← gap_eq]
    apply increment k le
    · by_cases ne : s.Nonempty
      · let b := s.max' ne
        have hb : b ∈ s := s.max'_mem ne
        refine le_trans ?_ (Finset.le_sup hb)
        exact Sb.tensor_mono (genRed_mono H (A.ge_antitone (sa b hb).le))
          (Finset.sup_le fun t ht => hw (s.le_max' t ht))
      · simp [W₀, Finset.not_nonempty_iff_eq_empty.mp ne, Sb.tensor_bot]
    · exact Finset.sup_le fun t ht => Sb.tensor_mono le_top (Finset.le_sup ht)

open _root_.Topology

attribute [local instance] RankMetric.supConvergenceClass

public theorem rank :
    rk (A.sliceMix H W) = ∫ x, rk (W x) ∂A.law := by
  classical
  let w := fun (s : Finset ℝ) x => rk ((s.filter (· ≤ x)).sup W)
  have wi (s) : Integrable (w s) A.law := integrable_rank (ladder s W)
  have upper (s) (x) : w s x ≤ rk (W x) :=
    rk_strictMono.monotone <| Finset.sup_le fun _ ht => hw (Finset.mem_filter.mp ht).2
  apply le_antisymm
  · unfold Score.sliceMix
    refine le_of_tendsto ((continuous_rk.tendsto _).comp (tendsto_finset_sup _)) ?_
    filter_upwards with s
    rw [Function.comp_apply, finite A k hw s]
    exact integral_mono (wi s) (integrable_rank hw) (upper s)
  obtain ⟨g,hg⟩ := grid _ (rk_strictMono.monotone.comp hw)
  let s := fun n => (Finset.range n).image g
  have lim : Tendsto (fun n => ∫ x, w (s n) x ∂A.law)
      atTop (𝓝 (∫ x, rk (W x) ∂A.law)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (wi _).aestronglyMeasurable) (integrable_rank hw) ?_ ?_
    · intro n
      filter_upwards with x
      have nn : 0 ≤ w (s n) x := (Sb.rk_bot Y).ge.trans (rk_strictMono.monotone bot_le)
      rw [Real.norm_of_nonneg nn]
      exact upper _ _
    · filter_upwards with x
      apply tendsto_order.2
      refine ⟨fun b h => ?_, fun _ h => Eventually.of_forall fun n => (upper ..).trans_lt h⟩
      obtain ⟨m,le,lt⟩ := hg x b h
      filter_upwards [eventually_gt_atTop m] with n hn
      exact lt.trans_le (rk_strictMono.monotone (Finset.le_sup
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn),le⟩)))
  refine le_of_tendsto lim ?_
  filter_upwards with n
  unfold w
  rw [← finite A k hw]
  exact rk_strictMono.monotone (Finset.sup_le fun t _ => A.tensor_le_sliceMix _ _ t)

end
end OAI.ArithmeticGeometry.Langlands.MixProof
