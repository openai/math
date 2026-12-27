module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Trap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Calls
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Convex
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.LeftRightLim

/-!
## Displacement law from convexity of gap
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open Set _root_.Filter Filter Topology MeasureTheory

variable {X : Type*} [Lattice X] [Shifted X]
variable {x y z w : X} {r s t : ℝ}


/-- Raw integrability condition (automatic under Loose). -/
class FiniteArea (X : Type*) [Lattice X] [Shifted X] : Prop where
  integrable_gap : ∀ x y : X, IntegrableOn (fun t => gap y (shift t x)) (Ioi 0)

export FiniteArea (integrable_gap)

instance [MetricSpace X] [Loose X] : FiniteArea X := ⟨integrableOn_gap⟩

lemma antitone_gap (x y : X) : Antitone fun t => gap y (shift t x) :=
  fun _ _ h => gap_mono le_rfl (monotone_shift_left x h)

lemma lipschitz_gap (x y : X) :
    LipschitzWith ⟨mass X,mass_nonneg⟩ (fun t => gap y (shift t x)) := by
  refine LipschitzWith.of_dist_le_mul ?_
  suffices h : ∀ s t, s ≤ t → dist (gap y (shift s x)) (gap y (shift t x)) ≤ mass X * dist s t by
    intro s t
    rcases le_total s t with l|l
    · exact h s t l
    · rw [dist_comm, dist_comm s]
      exact h t s l
  intro s t l
  obtain ⟨p,q⟩ := gap_shift_right_aux x y l
  rw [Real.dist_eq,abs_of_nonneg p,dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l),
    mul_comm]
  exact q

lemma continuous_gap (x y : X) : Continuous fun t => gap y (shift t x) :=
  (lipschitz_gap x y).continuous

private lemma convex_of_mid (f : ℝ → ℝ) (hf : Continuous f)
    (hm : ∀ x y, x ≤ y → f ((x+y)/2) ≤ (f x+f y)/2) :
    ConvexOn ℝ univ f := by
  have h (x y : ℝ) : f ((x+y)/2) ≤ (f x+f y)/2 := by
    rcases le_total x y with k|k
    · exact hm _ _ k
    · rw [add_comm x, add_comm (f x)]
      exact hm _ _ k
  refine ⟨convex_univ, fun x _ y _ a b ha hb e => ?_⟩
  rw [show a = 1-b by linarith]
  refine CAT.interval_of_mid (s := {t | f ((1-t)*x+t*y) ≤ (1-t)*f x + t*f y})
    (isClosed_le (by fun_prop) (by fun_prop)) (by simp) (by simp) ?_ ⟨hb,by linarith⟩
  simp only [_root_.Set.mem_ofPred_eq]
  intro r hr s hs
  rw [show (1-(r+s)/2)*x+(r+s)/2*y = ((1-r)*x+r*y+((1-s)*x+s*y))/2 by ring]
  exact (h _ _).trans (by linarith only [hr,hs])

lemma convex_gap (x y : X) :
    ConvexOn ℝ univ (fun t => gap y (shift t x)) := by
  refine convex_of_mid _ (continuous_gap x y) ?_
  intro s t h
  have k := gap_shift_decr x y (show s ≤ (s+t)/2 by linarith)
    (show 0 ≤ (t-s)/2 by linarith)
  rw [show (s+t)/2+(t-s)/2=t by ring, show s+(t-s)/2=(s+t)/2 by ring] at k
  linarith only [k]

variable [FiniteArea X]

lemma tendsto_gap (x y : X) : Tendsto (fun t => gap y (shift t x)) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (gap_nonneg ..), ?_⟩
  intro b hb
  obtain ⟨s,hs⟩ : ∃ s, gap y (shift s x) < b := by
    by_contra! h
    have hi : IntegrableOn (fun _ => b) (Ioi (0:ℝ)) :=
      (integrable_gap x y).mono' aestronglyMeasurable_const
        (Eventually.of_forall fun s => by rw [Real.norm_of_nonneg hb.le]; exact h s)
    simp [integrableOn_const_iff,hb.ne'] at hi
  exact (eventually_ge_atTop s).mono fun t ht => (antitone_gap x y ht).trans_lt hs

private def Tail (x y : X) (f : ℝ → ℝ) :=
  ∀ s t, (t-s) * - f s ≤ gap y (shift t x) - gap y (shift s x)

variable {f : ℝ → ℝ}

section
omit [FiniteArea X]

private lemma exists_tail (x y : X) : ∃ f, Tail x y f := by
  let g := fun t => gap y (shift t x)
  have hc : ConvexOn ℝ univ g := convex_gap x y
  refine ⟨fun s => -derivWithin g (Iio s) s, fun s t => ?_⟩
  rw [neg_neg]
  change _ ≤ g t - g s
  have hs : s ∈ interior (Set.univ : Set ℝ) := by simp
  rcases lt_trichotomy s t with k|rfl|k
  · rw [← le_div_iff₀' (sub_pos.mpr k), ← slope_def_field]
    exact (hc.leftDeriv_le_rightDeriv_of_mem_interior hs).trans
      (hc.rightDeriv_le_slope_of_mem_interior hs trivial k)
  · simp
  · have h := hc.slope_le_leftDeriv_of_mem_interior trivial hs k
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr k)] at h
    linarith only [h]

private lemma Tail.anti (hf : Tail x y f) : Antitone f := by
  intro s t k
  rcases k.eq_or_lt with rfl|h
  · exact le_rfl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [hf s t,hf t s]

private lemma Tail.lim (hf : Tail x y f) (t : ℝ) {l : Filter ℝ} [l.NeBot]
    {s v : ℝ} (hs : Tendsto id l (𝓝 s)) (hv : Tendsto f l (𝓝 v)) :
    (t-s) * -v ≤ gap y (shift t x) - gap y (shift s x) :=
  le_of_tendsto_of_tendsto' ((hs.const_sub t).mul hv.neg)
    (((continuous_gap x y).tendsto s |>.comp hs).const_sub _) (fun u => hf u t)

private lemma Tail.right (hf : Tail x y f) : Tail x y f.rightLim :=
  fun s t => hf.lim t (tendsto_id.mono_left nhdsWithin_le_nhds) (hf.anti.tendsto_rightLim s)

private lemma Tail.left (hf : Tail x y f) : Tail x y f.leftLim :=
  fun s t => hf.lim t (tendsto_id.mono_left nhdsWithin_le_nhds) (hf.anti.tendsto_leftLim s)

private lemma Tail.flip (hf : Tail x y f) : Tail y x (fun s => mass X - f (-s)) := by
  intro s t
  have e (u : ℝ) := gap_sub_gap x (shift u y)
  simp only [gap_shift_left, vol_shift] at e
  linarith only [e s,e t,hf (-s) (-t)]

end

private lemma Tail.top (hf : Tail x y f) : Tendsto f atTop (𝓝 0) := by
  have h := (tendsto_gap x y).comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  refine squeeze_zero (fun t => ?_) (fun t => ?_) h
  · have k := antitone_gap x y (show t ≤ t+1 by linarith)
    linarith only [hf t (t+1),k]
  · change f t ≤ gap y (shift (t + -1) x)
    linarith only [hf t (t + -1),gap_nonneg y (shift t x)]

private lemma Tail.bot (hf : Tail x y f) : Tendsto f atBot (𝓝 (mass X)) := by
  simpa [Function.comp_def] using
    (hf.flip.top.comp tendsto_neg_atBot_atTop).const_sub (mass X)

private structure Law (x y : X) (μ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure μ
  total : μ.real univ = mass X
  int : Integrable (fun t => t) μ
  call (s : ℝ) : (∫ t, (t-s)⁺ ∂μ) = gap y (shift s x)
  neg_call (s : ℝ) : (∫ t, (-t-s)⁺ ∂μ) = gap x (shift s y)

private lemma exists_law (x y : X) : ∃ μ, Law x y μ := by
  obtain ⟨g,hg⟩ := exists_tail x y
  let f := g.rightLim
  have hf : Tail x y f := hg.right
  obtain ⟨μ,hfin,hmu,hge,hgt⟩ := P2.exists_law_of_tail hf.anti hf.top hf.bot
    hf.anti.tendsto_leftLim (fun s => by
      simpa only [show f.rightLim s = f s from rightLim_rightLim (hg.anti.tendsto_rightLim s)]
        using hf.anti.tendsto_rightLim s)
  have hl := P2.integral_call_eq (μ := μ) measurable_id'
    (fun s t => by
      change _ * -μ.real (Ici s) ≤ _
      rw [hge]
      exact hf.left s t)
    (tendsto_gap x y)
  have hr := P2.integral_call_eq (μ := μ) measurable_id'.neg
    (fun s t => by
      simp only [Pi.neg_apply]
      rw [show {v : ℝ | s ≤ -v} = (Ioi (-s))ᶜ by ext; simp; constructor <;> intro <;> linarith,
        measureReal_compl measurableSet_Ioi,hmu,hgt]
      exact hf.flip s t)
    (tendsto_gap y x)
  refine ⟨μ,hfin,hmu,?_,fun s => (hl s).2, fun s => (hr s).2⟩
  refine ((hl 0).1.sub (hr 0).1).congr ?_
  filter_upwards with t
  simp

/-- Displacement measure, oriented from x to y. Mean integral V(y)-V(x). -/
def disp (x y : X) : Measure ℝ := (exists_law x y).choose

private lemma law_disp (x y : X) : Law x y (disp x y) := (exists_law x y).choose_spec

instance (x y : X) : IsFiniteMeasure (disp x y) := (law_disp x y).finite

@[simp] lemma disp_real_univ (x y : X) : (disp x y).real univ = mass X := (law_disp x y).total

@[simp] lemma disp_univ (x y : X) : disp x y univ = ENNReal.ofReal (mass X) := by
  rw [← disp_real_univ x y, ofReal_measureReal]

lemma disp_prob (h : mass X = 1) (x y : X) : IsProbabilityMeasure (disp x y) := ⟨by simp [h]⟩

lemma disp_integrable (x y : X) : Integrable (fun t => t) (disp x y) := (law_disp x y).int

lemma disp_call (x y : X) (s : ℝ) :
    (∫ t, (t-s)⁺ ∂disp x y) = gap y (shift s x) := (law_disp x y).call s

lemma disp_neg_call (x y : X) (s : ℝ) :
    (∫ t, (-t-s)⁺ ∂disp x y) = gap x (shift s y) := (law_disp x y).neg_call s

lemma disp_put (x y : X) (s : ℝ) :
    (∫ t, (s-t)⁺ ∂disp x y) = gap (shift s x) y := by
  simpa [gap_shift_left, sub_eq_add_neg, add_comm] using disp_neg_call x y (-s)

lemma disp_pos (x y : X) : (∫ t, t⁺ ∂disp x y) = gap y x := by
  simpa using disp_call x y 0

lemma disp_neg (x y : X) : (∫ t, t⁻ ∂disp x y) = gap x y := by
  simpa using disp_neg_call x y 0

theorem disp_mean (x y : X) : (∫ t, t ∂disp x y) = vol y - vol x := by
  rw [← gap_sub_gap, ← disp_pos, ← disp_neg,
    ← integral_sub (f := fun t => t⁺) (g := fun t => t⁻) (disp_integrable x y).pos_part (disp_integrable x y).neg_part]
  simp

theorem disp_eq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hi : Integrable (fun t => t) μ)
    (h : ∀ s : ℝ, (∫ t, (t-s)⁺ ∂μ) = gap y (shift s x)) :
    disp x y = μ :=
  P2.ext_of_integral_call (disp_integrable ..) hi
    fun s => (disp_call x y s).trans (h s).symm

theorem disp_eq_map {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hi : Integrable f μ)
    (h : ∀ s : ℝ, (∫ t, (f t-s)⁺ ∂μ) = gap y (shift s x)) :
    disp x y = μ.map f :=
  disp_eq ((integrable_map_measure (by fun_prop) hi.aestronglyMeasurable.aemeasurable).mpr hi)
    fun s => by rw [integral_map hi.aestronglyMeasurable.aemeasurable (by fun_prop)]; exact h s

lemma disp_swap (x y : X) : disp y x = (disp x y).map (fun t => -t) :=
  disp_eq_map (disp_integrable x y).neg (disp_neg_call x y)

lemma disp_shift (x y : X) (r t : ℝ) :
    disp (shift r x) (shift t y) = (disp x y).map (fun u => u + (t-r)) := by
  refine disp_eq_map ((disp_integrable x y).add (integrable_const _)) (fun s => ?_)
  rw [gap_shift_left, shift_shift, shift_shift, ← disp_call]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp
  congr 1
  ring

lemma disp_shift_left (x y : X) (r : ℝ) :
    disp (shift r x) y = (disp x y).map (fun u => u - r) := by
  simpa [sub_eq_add_neg] using disp_shift x y r 0

lemma disp_shift_right (x y : X) (t : ℝ) :
    disp x (shift t y) = (disp x y).map (fun u => u + t) := by
  simpa using disp_shift x y 0 t

@[simp] lemma disp_shift_shift (x y : X) (t : ℝ) :
    disp (shift t x) (shift t y) = disp x y := by
  simp [disp_shift]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
