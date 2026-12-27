module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Notes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Wand


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory MonoidalCategory Limits Filter Topology Set SharedCat H MeasureTheory

set_option autoImplicit false


open Tape.K10.Far

namespace Tape.K10.Far
namespace Germ

variable (G : Germ)


lemma in_window : ∃ C : TimeCell, ∀ᶠ i in G.ultra.toFilter, i.2 ∈ C.sectors i.1 := by
  let F := Classical.ofNonempty (α := Level)
  obtain ⟨a,ha⟩ := exists_lt G.θ.t
  obtain ⟨b,hb⟩ := exists_gt G.θ.t
  let C : TimeCell := ⟨F, F.res G.θ.g, a, b, ha.trans hb⟩
  refine ⟨C, ?_⟩
  have hC : C.set ∈ 𝓝 G.θ := inter_mem
    (TimeType.continuous_t.tendsto G.θ (Ico_mem_nhds ha hb))
    ((F.continuous_res.comp TimeType.continuous_g).tendsto G.θ
      (show {F.res G.θ.g} ∈ 𝓝 (F.res G.θ.g) by simp))
  filter_upwards [G.tendsto.eventually (eventually_mem_set.mpr hC)] with i hi
  exact (C.mem_sectors ..).mpr hi

lemma tendsto_cofinite : Tendsto Prod.snd G.ultra.toFilter cofinite := by
  obtain ⟨C,hC⟩ := G.in_window
  apply tendsto_def.2
  intro B h
  filter_upwards [hC,G.high.eventually (C.sectors_eventually (eventually_mem_set.mpr h))]
    with i hi h'
  exact h' i.2 hi

/-- Vanishing by the negligible-set criterion. -/
lemma vanish {f : ℝ × Chair → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ C : TimeCell, Tendsto (fun n => ∑ s ∈ C.sectors n, f (n,s)) atTop (𝓝 0)) :
    Tendsto (fun i => f i / i.2.σ) G.ultra.toFilter (𝓝 0) := by
  obtain ⟨C,hC⟩ := G.in_window
  apply tendsto_order.2
  refine ⟨fun _ hr => Eventually.of_forall (fun _ => hr.trans_le
    (div_nonneg (hf _) (Chair.σ_pos _).le)), ?_⟩
  intro ε hε
  let B (n) := (C.sectors n).filter (fun s => ε * s.σ ≤ f (n,s))
  have t : Tendsto (fun n => ∑ s ∈ B n, s.σ) atTop (𝓝 0) := by
    have hd := (h C).div_const ε
    rw [zero_div] at hd
    refine squeeze_zero (fun _ => Finset.sum_nonneg fun s _ => s.σ_pos.le)
      (fun n => ?_) hd
    rw [le_div_iff₀' hε, Finset.mul_sum]
    exact (Finset.sum_le_sum (fun _ hs => (Finset.mem_filter.mp hs).2)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun _ _ _ => hf _))
  filter_upwards [hC,G.avoid B (t.mono_left G.ω_top)] with i hi hj
  exact (div_lt_iff₀ i.2.σ_pos).mpr (lt_of_not_ge fun bad =>
    hj (Finset.mem_filter.mpr ⟨hi,bad⟩))

variable {A : Arith} [Shifts A] [H.Good A] {X : A.C}
variable {b : ℝ}

section
variable [Bundle X] {U V : Cut X}

private lemma excess_rat (hb : 0 ≤ b) (hu : Rational U) (hv : Rational V) :
    G.excess b (fun _ => U) (fun _ => V) = 0 := by
  refine tendsto_nhds_unique (G.lim_excess hb ..) (G.vanish (f := fun i => (i.2.slice A b).excess U V)
    (fun _ => Depth.excess_nonneg _ hu.visible hv.visible) (fun C => ?_))
  refine C.sectors_sum_vanish (f := fun s => (s.slice A b).excess U V) (summable_of_sum_le
    (c := cutDeg (U ⊔ V) + cutDeg (U ⊓ V) - cutDeg U - cutDeg V)
    (fun _ => Depth.excess_nonneg _ hu.visible hv.visible) (fun s => ?_))
  rw [← Depth.excess_sum hu.visible hv.visible]
  · exact Depth.excess_le _ hu hv
  · exact fun _ _ _ _ h => Chair.slice_coprm A h _ _

lemma lim_bar_const (hb : 0 ≤ b) (hu : Visible U) {ι : Type*} {l : Filter ι} {u : ι → Cut X}
    (hv : ∀ i, Visible (u i)) (h : Tendsto u l (𝓝 U)) :
    Tendsto (fun i => G.bar b (fun _ => u i)) l (𝓝 (G.bar b (fun _ => U))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have t := (tendsto_iff_dist_tendsto_zero.mp h).const_mul b
  rw [mul_zero] at t
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun _ => G.dist_bar_le hb (fun _ => hv _) (fun _ => hu) (fun _ => le_rfl)) t

omit [H.Good A] in
lemma excess_const_eq (U V : Cut X) (b) :
    G.excess b (fun _ => U) (fun _ => V) = b * dirDist U V -
      dirDist (G.bar b (fun _ => U)) (G.bar b (fun _ => V)) := by
  rw [excess, tendsto_nhds_unique (lim_dir ..) tendsto_const_nhds, mul_comm]

lemma excess_fixed (hb : 0 ≤ b) (hu : Visible U) (hv : Visible V) :
    G.excess b (fun _ => U) (fun _ => V) = 0 := by
  obtain ⟨u,ru,tu⟩ := hu.approx
  obtain ⟨v,rv,tv⟩ := hv.approx
  rw [excess_const_eq]
  refine tendsto_nhds_unique
    (((binary_tendsto dirDist continuous_dirDist tu tv).const_mul b).sub
      (binary_tendsto dirDist continuous_dirDist
        (G.lim_bar_const hb hu (fun _ => (ru _).visible) tu)
        (G.lim_bar_const hb hv (fun _ => (rv _).visible) tv)))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
      (G.excess_rat hb (ru i) (rv i)).symm.trans (G.excess_const_eq ..)))

lemma dir_bar_const (hb : 0 ≤ b) (hu : Visible U) (hv : Visible V) :
    dirDist (G.bar b (fun _ => U)) (G.bar b (fun _ => V)) = b * dirDist U V :=
  (sub_eq_zero.mp ((G.excess_const_eq ..).symm.trans (G.excess_fixed hb hu hv))).symm

lemma bar_const_inf (hb : 0 ≤ b) (hu : Visible U) (hv : Visible V) :
    G.bar b (fun _ => U ⊓ V) = G.bar b (fun _ => U) ⊓ G.bar b (fun _ => V) :=
  G.bar_inf_of_excess hb (fun _ => hu) (fun _ => hv) (G.excess_fixed hb hu hv)

lemma bar_const_sup (hb : 0 ≤ b) (hu : Visible U) (hv : Visible V) :
    G.bar b (fun _ => U ⊔ V) = G.bar b (fun _ => U) ⊔ G.bar b (fun _ => V) :=
  G.bar_sup_of_excess hb (fun _ => hu) (fun _ => hv) (G.excess_fixed hb hu hv)

end

variable [Neutral X] {u v : ℝ → Cut X}

lemma excess_free (hb : 0 ≤ b) (hu : Free u) (hv : Free v) :
    G.excess b u v = 0 := by
  refine tendsto_nhds_unique (G.lim_excess hb ..) (G.vanish
    (fun _ => Depth.excess_nonneg _ (hu.rat _).visible (hv.rat _).visible)
    (fun C => ?_))
  have t := (((tendsto_const_nhds (x := (0 : ℝ)))).sub hu.cheap).sub hv.cheap
  rw [sub_zero, sub_zero] at t
  refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ =>
    Depth.excess_nonneg _ (hu.rat _).visible (hv.rat _).visible) (fun n => ?_) t
  simp only
  rw [← Depth.excess_sum (hu.rat _).visible (hv.rat _).visible (C.slice_pairwise A b n)]
  exact (Depth.excess_le _ (hu.rat _) (hv.rat _)).trans (sub_le_sub
    (sub_le_sub (add_nonpos (cutDeg_nonpos _) (cutDeg_nonpos _)) le_rfl) le_rfl)

lemma excess_cheap (hb : 0 ≤ b) (hu : Cheap u) (hv : Cheap v) :
    G.excess b u v = 0 := by
  obtain ⟨x,hx,tx⟩ := hu.approx
  obtain ⟨y,hy,ty⟩ := hv.approx
  have X := tx.mono_left G.ω_top
  have Y := ty.mono_left G.ω_top
  refine le_antisymm (le_trans ?_ (G.excess_free hb hx hy).le)
    (G.excess_nonneg hb hu.visible hv.visible)
  rw [excess, excess, G.bar_eq_of_tendsto b hu.visible hx.toCheap.visible X hb,
    G.bar_eq_of_tendsto b hv.visible hy.toCheap.visible Y hb]
  refine sub_le_sub (mul_le_mul_of_nonneg_right ?_ hb) le_rfl
  have t := X.add ((lim_dir G.ω x y).add Y)
  rw [zero_add, add_zero] at t
  exact le_of_tendsto_of_tendsto' (lim_dir ..) t fun _ =>
    (dirDist_triangle ..).trans (add_le_add (dirDist_le_dist ..)
      ((dirDist_triangle ..).trans (add_le_add le_rfl
        ((dirDist_le_dist ..).trans_eq (dist_comm ..)))))

lemma dir_bar_cheap (hb : 0 ≤ b) (hu : Cheap u) (hv : Cheap v) :
    dirDist (G.bar b u) (G.bar b v) = b * meanDir G.ω u v :=
  ((sub_eq_zero.mp (G.excess_cheap hb hu hv)).symm.trans (mul_comm ..))

lemma bar_cheap_inf (hb : 0 ≤ b) (hu : Cheap u) (hv : Cheap v) :
    G.bar b (fun n => u n ⊓ v n) = G.bar b u ⊓ G.bar b v :=
  G.bar_inf_of_excess hb hu.visible hv.visible (G.excess_cheap hb hu hv)

lemma bar_cheap_sup (hb : 0 ≤ b) (hu : Cheap u) (hv : Cheap v) :
    G.bar b (fun n => u n ⊔ v n) = G.bar b u ⊔ G.bar b v :=
  G.bar_sup_of_excess hb hu.visible hv.visible (G.excess_cheap hb hu hv)

end Germ

/-! ## Windowed sums -/

lemma mean_net (C : TimeCell) (ω : Ultrafilter ℝ) (hω : ω.toFilter ≤ atTop)
    (f : ℝ × Chair → ℝ) (hf : ∃ K, ∀ i, |f i| ≤ K * i.2.σ)
    (z : TimeAxis → ℝ) (hz : IntegrableOn z C.set)
    (h : ∀ G : Germ, G.ω = ω → G.θ ∈ C.set →
      ∃ x, Tendsto (fun i => f i / i.2.σ) G.ultra.toFilter (𝓝 x) ∧ z G.θ ≤ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in ω.toFilter, (∫ x in C.set, z x) ≤ (∑ s ∈ C.sectors n, f (n,s)) + ε := by
  obtain ⟨K,hK⟩ := hf
  refine (mean_ge C ω hω (fun i => f i / i.2.σ) ⟨K,?_⟩ z hz h hε).mono ?_
  · intro i
    rw [abs_div, abs_of_pos i.2.σ_pos, div_le_iff₀ i.2.σ_pos]
    exact hK i
  · intro n e
    exact e.trans_eq (congrArg (· + ε) (Finset.sum_congr rfl fun s _ =>
      mul_div_cancel₀ _ s.σ_pos.ne'))

end Tape.K10.Far

variable {A : Arith} [Shifts A] [H.Good A] {X : A.C} [Bundle X]
variable {b : ℝ}

namespace Film.Stripe

variable {F : Level} (W : Stripe F)

lemma tendsto_cost (A : Arith) [Shifts A] (hb : 0 ≤ b) :
    Tendsto (fun n => (W.depth A b n).cost) atTop (𝓝 (b * W.κ)) := by
  simp only [depth, TimeCell.depth, Depth.cost_sum, Chair.slice_cost _ _ hb, ← Finset.mul_sum]
  exact (sectors_chebotarev _).const_mul _

variable {u v : ℝ → Cut X} {r ε : ℝ}

private lemma signed (hb : 0 ≤ b) (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n))
    (m : ℝ) (h : ∀ G : Germ, G.θ ∈ W.set → r ≤ m * dirDist (G.bar b u) (G.bar b v)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, W.κ * r ≤ m * (W.depth A b n).fee (u n) (v n) + ε := by
  have hf (i : ℝ × Chair) : |m * (i.2.slice A b).fee (u i.1) (v i.1)| ≤
      (|m| * (size (⊤ : Cut X) * b)) * i.2.σ := by
    rw [abs_mul, mul_assoc, mul_assoc (size (⊤ : Cut X)), ← Chair.slice_cost _ A hb]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [Depth.fee, abs_of_nonneg (show 0 ≤ _ from dirDist_nonneg ..)]
    exact (Depth.fee_le _ (hu _) (hv _)).trans (mul_le_mul_of_nonneg_right
      ((dirDist_le_size ..).trans (size_mono le_top)) (Depth.cost_nonneg _))
  apply mem_iff_ultrafilter.mpr
  intro ω hω
  refine (mean_net W.cell ω hω
    (fun i => m * (i.2.slice A b).fee (u i.1) (v i.1)) ⟨_, hf⟩ (fun _ => r)
    (integrableOn_const W.cell.measure_lt_top.ne)
    (fun G _ hg => ⟨_,?_,h G hg⟩) hε).mono ?_
  · simpa only [mul_div_assoc] using (G.dir_bar b u v).const_mul m
  · intro n e
    rw [setIntegral_const, W.cell.volumeReal_set] at e
    rw [depth, TimeCell.depth, Depth.fee_sum (hu _) (hv _) (W.cell.slice_pairwise A b n),
      Finset.mul_sum]
    exact e

lemma mean_fee_ge (hb : 0 ≤ b) (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n))
    (h : ∀ G : Germ, G.θ ∈ W.set → r ≤ dirDist (G.bar b u) (G.bar b v)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, W.κ * r ≤ (W.depth A b n).fee (u n) (v n) + ε := by
  simpa only [one_mul] using W.signed hb hu hv (r := r) 1 (by simpa) hε

lemma mean_fee_le (hb : 0 ≤ b) (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n))
    (h : ∀ G : Germ, G.θ ∈ W.set → dirDist (G.bar b u) (G.bar b v) ≤ r) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (W.depth A b n).fee (u n) (v n) ≤ W.κ * r + ε := by
  filter_upwards [W.signed hb hu hv (r := -r) (-1) (by simpa) hε] with n hn
  linarith only [hn]

lemma fee_const (hb : 0 ≤ b) {U V : Cut X} (hu : Visible U) (hv : Visible V) :
    Tendsto (fun n => (W.depth A b n).fee U V) atTop (𝓝 (W.κ * (b * dirDist U V))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [
    W.mean_fee_ge hb (fun _ => hu) (fun _ => hv) (fun G _ => (G.dir_bar_const hb hu hv).ge)
      (half_pos hε),
    W.mean_fee_le hb (fun _ => hu) (fun _ => hv) (fun G _ => (G.dir_bar_const hb hu hv).le)
      (half_pos hε)] with n l u
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [l,u,hε]

end Film.Stripe
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
