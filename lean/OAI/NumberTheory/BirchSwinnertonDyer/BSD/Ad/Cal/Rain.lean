module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ArenaCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ChargeCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Fund
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.PSeries

/-!
# Arena integration of plot estimates

For a field estimate valid on any étale disk, with a density bound
inverse quadratic in disk radius, total mass in the fundamental
region is bounded by a constant depending only on the arena. This
is the elementary compact-core plus finite-volume-end estimate
(no monodromy or target assumptions).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open RS Set MeasureTheory Filter Metric
open scoped Topology ENNReal

private lemma cost_cover {μ : Measure ℂ} {s : Set ℂ} {c : ℝ≥0∞}
    (h : ∀ z ∈ s, ∀ᶠ r in 𝓝[>] (0:ℝ), μ (closedBall z r) ≤ c * volume (closedBall z r)) :
    μ s ≤ c * (volume s + 1) := by
  obtain ⟨t,r,ct,_,hr,hs,hvol⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le volume one_ne_zero
      (fun z => {r | μ (closedBall z r) ≤ c * volume (closedBall z r)}) s
      (fun z hz δ hδ => ((h z hz).and (Ioo_mem_nhdsGT hδ)).exists)
  let := ct.to_subtype
  rw [biUnion_eq_iUnion] at hs
  refine (measure_mono hs).trans ((measure_iUnion_le _).trans ?_)
  refine le_trans ?_ (mul_le_mul_right hvol c)
  rw [←ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun z => hr z z.property)

universe u
variable {R : Type} [TopologicalSpace R] [Surface R]
variable {M : Type u} [PseudoMetricSpace M]

def Dust (c : Charge M) (f : R → M) (D : ℝ) : Prop :=
  ∀ (p : ℂ → R) (z : ℂ) (s : ℝ), 0 < s → ÉtOn p (ball z s) →
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      c.mass (f ∘ p) (closedBall z r) ≤ ENNReal.ofReal (D/s^2) * volume (closedBall z r)

variable [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]

private def Budget (s : Set R) (b : ℝ≥0∞) : Prop :=
  ∀ {M : Type u} [PseudoMetricSpace M] {c : Charge M} {f : R → M} {D : ℝ},
    Dust c f D → c.mass f s ≤ ENNReal.ofReal D * b

private def Cheap (s : Set R) : Prop := ∃ b : ℝ≥0∞, b < ∞ ∧ Budget.{u} s b

private lemma Cheap.mono {s t : Set R} (h : Cheap.{u} s) (hst : t ⊆ s) :
    Cheap.{u} t := by
  obtain ⟨b,hb,h⟩ := h
  exact ⟨b,hb,fun e => (measure_mono hst).trans (h e)⟩

private lemma Budget.iUnion {ι : Type} [Countable ι] {s : ι → Set R} {b : ι → ℝ≥0∞}
    (h : ∀ i, Budget.{u} (s i) (b i)) :
    Budget.{u} (⋃ i, s i) (∑' i, b i) := by
  intro _ _ _ _ _ e
  rw [←ENNReal.tsum_mul_left]
  exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => h i e)

private lemma Cheap.iUnion {ι : Type} [Finite ι] {s : ι → Set R}
    (h : ∀ i, Cheap.{u} (s i)) : Cheap.{u} (⋃ i, s i) := by
  choose b hb h using h
  let := Fintype.ofFinite ι
  exact ⟨_,by rw [tsum_fintype]; exact ENNReal.sum_lt_top.mpr (fun i _ => hb i),Budget.iUnion h⟩

private lemma Cheap.union {s t : Set R} (h : Cheap.{u} s) (ht : Cheap.{u} t) :
    Cheap.{u} (s ∪ t) := by
  rw [union_eq_iUnion]
  exact Cheap.iUnion (by rintro (_|_) <;> simp [h,ht])

private lemma budget_chart {p : ℂ → R} {s : Set ℂ} (hs : MeasurableSet s)
    {r : ℝ} (hr : 0 < r) (h : ∀ z ∈ s, ÉtOn p (ball z r)) (hi : InjOn p s) :
    Budget.{u} (p '' s) (ENNReal.ofReal (1/r^2) * (volume s + 1)) := by
  intro _ _ c f D e
  rw [c.ét (fun z hz => h z hz z (mem_ball_self hr)) hi _ hs,←mul_assoc,
    ←ENNReal.ofReal_mul' (by positivity),mul_one_div]
  exact cost_cover (fun z hz => e _ _ _ hr (h z hz))

private lemma cheap_nhds (x : R) : ∃ s ∈ 𝓝 x, Cheap.{u} s := by
  obtain ⟨p,hp⟩ := exists_chart x
  have hx := p.map_target hp
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp p.open_source _ hx
  let s := ball (p.symm x) (r/2)
  have hr' : 0 < r/2 := by positivity
  refine ⟨p '' s,?_,_,?_, budget_chart measurableSet_ball hr' ?_
    (p.injOn.mono ((ball_subset_ball (by linarith)).trans h))⟩
  · have he := p.map_nhds_eq hx
    rw [p.right_inv hp] at he
    rw [←he]
    exact image_mem_map (ball_mem_nhds _ hr')
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top,by simp⟩)
  · exact fun y hy z hz => p.étAt (h (mem_ball.mpr
      ((dist_triangle _ y _).trans_lt ((add_lt_add (mem_ball.mp hz) (mem_ball.mp hy)).trans_eq
        (add_halves r)))))

private lemma cheap_compact {s : Set R} (h : IsCompact s) : Cheap.{u} s := by
  choose t ht hc using (@cheap_nhds.{u} R _ _ _ _ _)
  obtain ⟨u,_,h⟩ := h.elim_nhds_subcover _ (fun x _ => ht x)
  change s ⊆ ⋃ x ∈ (u : Set R), t x at h
  rw [biUnion_eq_iUnion] at h
  exact Cheap.mono (Cheap.iUnion (fun _ => hc _)) h

variable {Γ : Type} [Group Γ] [MulAction Γ R]
    (a : Arena R Γ)

private lemma cheap_tail (i : a.Cusp) :
    Cheap.{u} (a.tube i '' a.strip i (a.bottom+1)) := by
  let h := a.bottom+1
  let s := a.strip i h
  let t (n : ℕ) := s ∩ Complex.im ⁻¹' Ico (h+n) (h+n+1)
  have cov : s ⊆ ⋃ n, t n := by
    intro z hz
    apply mem_iUnion.mpr
    exact ⟨⌊z.im-h⌋₊, hz, by
      constructor
      · linarith [Nat.floor_le (sub_nonneg.mpr hz.1.le)]
      · linarith [Nat.lt_floor_add_one (z.im-h)]⟩
  have bd (n : ℕ) :
      Budget.{u} (a.tube i '' t n) (ENNReal.ofReal (1/(n+1 : ℝ)^2) * (volume (t n) + 1)) := by
    refine budget_chart ((a.measurable_strip i).inter
      (Complex.continuous_im.measurable measurableSet_Ico)) (by positivity) ?_
      ((a.strip_inj (by unfold h; linarith) i).mono inter_subset_left)
    rintro z ⟨-,h₁,-⟩ w hw
    have hi := (Complex.im_le_norm (z-w))
    rw [Complex.sub_im,←dist_eq_norm,dist_comm] at hi
    refine a.ét_tube i w ?_
    unfold h at h₁
    exact show a.bottom < w.im by linarith [mem_ball.mp hw]
  have vol (n : ℕ) : volume (t n) ≤ volume (ball (0 : ℂ) (a.width i+1)) := by
    let z : ℂ := ⟨0,h+n⟩
    have : t n ⊆ ball z (a.width i+1) := by
      rintro w ⟨⟨-,hr,hr'⟩,hi,hi'⟩
      rw [mem_ball,dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      rw [Complex.sub_re,Complex.sub_im]
      dsimp [z]
      rw [sub_zero,abs_of_nonneg hr,abs_of_nonneg (sub_nonneg.mpr hi)]
      linarith
    have pos : 0 ≤ a.width i + 1 := by linarith [a.width_pos i]
    exact (measure_mono this).trans (by
      rw [Measure.addHaar_ball _ _ pos, Measure.addHaar_ball _ _ pos])
  have sm : Summable (fun n : ℕ => 1/(n+1 : ℝ)^2) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply Cheap.mono _ (image_mono cov)
  rw [image_iUnion]
  refine ⟨_,?_,Budget.iUnion bd⟩
  refine (ENNReal.tsum_le_tsum (fun n => mul_le_mul_right (add_le_add_left (vol n) _) _)).trans_lt ?_
  rw [ENNReal.tsum_mul_right, ←ENNReal.ofReal_tsum_of_nonneg (by intros; positivity) sm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top,by simp⟩)

theorem rain [T2Space R] [Countable Γ] :
    ∃ K : ℝ, 0 < K ∧
      ∀ {M : Type u} [PseudoMetricSpace M] {c : Charge M} {f : R → M} {D : ℝ},
        Dust c f D → c.mass f a.fund ≤ ENNReal.ofReal (D*K) := by
  have cheap : Cheap.{u} a.fund := by
    let h := a.bottom+1
    rw [←sdiff_union_inter a.fund (a.tail h), a.law_fund.high h le_rfl]
    exact Cheap.union ((cheap_compact (a.law_fund.compact h)).mono subset_closure)
      (Cheap.iUnion (cheap_tail a))
  obtain ⟨b,hb,h⟩ := cheap
  refine ⟨b.toReal+1, by positivity, ?_⟩
  intro M _ c f D e
  rw [ENNReal.ofReal_mul' (by positivity)]
  refine (h e).trans (mul_le_mul_right ?_ _)
  exact (ENNReal.ofReal_toReal hb.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
