module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Disp
public import OAI.NumberTheory.BirchSwinnertonDyer.CATBasic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Layer.Layer

/-!
# The metric convolution step

Given mixed derivative response at joint joins, show the crossed displacement
is smaller than the convolution in convex order. Integrate calls (gaps) to
bound the second moment. In the CAT completion, equality of distances follows
by a midpoint argument.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv
open H2 Set _root_.Filter Filter Topology MeasureTheory

section Exercise
variable {X : Type*} [Lattice X] [Shifted X]

/-- Variation of volume when raising the second branch in a join. -/
@[expose] def exercise (a x : X) (t : ℝ) := vol (a ⊔ shift t x) - vol (a ⊔ x)

private lemma exercise_eq (a x : X) (s t : ℝ) :
    exercise (shift s a) x t = gap x (shift (s-t) a) - gap x (shift s a) := by
  rw [show s-t = -t+s by ring, ← shift_shift, ← gap_shift_left, gap, gap, exercise,
    sup_comm (shift t x), sup_comm x]
  ring

variable [FiniteArea X]

private def prob (a x : X) (s : ℝ) := (disp a x).real (Ici s)

private lemma derivative (a x : X) (s : ℝ) :
    Tendsto (fun t => exercise (shift s a) x t / t) (𝓝[>] 0) (𝓝 (prob a x s)) := by
  rw [show prob a x s = ∫ u, (Ici s).indicator (fun _ => (1:ℝ)) u ∂disp a x from by
    rw [integral_indicator_const _ measurableSet_Ici]; simp [prob]]
  suffices h : Tendsto (fun t => ∫ u, ((u-(s-t))⁺-(u-s)⁺)/t ∂disp a x) (𝓝[>] 0)
      (𝓝 (∫ u, (Ici s).indicator (fun _ => (1:ℝ)) u ∂disp a x)) by
    refine h.congr fun t => ?_
    have hi (r : ℝ) : Integrable (fun u => (u-r)⁺) (disp a x) :=
      P2.integrable_call (disp_integrable ..) _
    rw [integral_div, integral_sub (hi _) (hi _), exercise_eq, disp_call, disp_call]
  apply tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun _ => by fun_prop)
  · use 1
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht := mem_Ioi.mp ht
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    simp [posPart_def]
    grind
  · refine Eventually.of_forall fun u => tendsto_const_nhds.congr' ?_
    rcases le_or_gt s u with hs | hs
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [indicator_of_mem (mem_Ici.mpr hs), eq_div_iff (mem_Ioi.mp ht).ne']
      simp [posPart_def]; grind
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hs))] with t ht
      rw [indicator_of_notMem (mt mem_Ici.mp hs.not_ge)]
      simp [show (u-(s-t))⁺=(u-s)⁺ by simp [posPart_def]; grind]

end Exercise

variable {X : Type*} [Lattice X] [Shifted X]
variable {Y : Type*} [Lattice Y] [Shifted Y]
variable {Z : Type*} [Lattice Z] [Shifted Z]

/-- Positive mixed response on a shift-stable core. -/
structure Cross (S : Set X) (U : Set Y) (T : X → Y → Z) : Prop where
  massX : mass X = 1
  massY : mass Y = 1
  massZ : mass Z = 1
  shiftS {x} (t : ℝ) : x ∈ S → shift t x ∈ S
  shiftU {y} (t : ℝ) : y ∈ U → shift t y ∈ U
  shiftL (t x y) : T (shift t x) y = shift t (T x y)
  shiftR (t x y) : T x (shift t y) = shift t (T x y)
  volTen (x y) : vol (T x y) = vol x + vol y
  positive {a x b y} : a ∈ S → x ∈ S → b ∈ U → y ∈ U →
    Response (exercise a x) (exercise b y)
      (exercise (T x b ⊔ T a y ⊔ T a b) (T x y))

namespace Cross

variable {S : Set X} {U : Set Y} {T : X → Y → Z} {a x : X} {b y : Y}

section Gap
variable [FiniteArea X] [FiniteArea Y] [FiniteArea Z]

private lemma min_event (h : Cross S U T) (ha : a ∈ S) (hx : x ∈ S)
    (hb : b ∈ U) (hy : y ∈ U) (s : ℝ) :
    prob a x s * prob b y s ≤ prob (T x b ⊔ T a y) (T x y) s := by
  let d := T x b ⊔ T a y
  let e := d ⊔ T (shift s a) b
  have hh := h.positive (h.shiftS s ha) hx (h.shiftU s hb) hy
  rw [h.shiftR, h.shiftL, ← shift_sup, h.shiftR, ← shift_sup] at hh
  refine (hh _ _ _ (derivative a x s) (derivative b y s)
    (derivative e (T x y) s)).trans ?_
  apply le_of_tendsto_of_tendsto (derivative ..) (derivative d _ s)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht := (mem_Ioi.mp ht).le
  rw [div_le_div_iff_of_pos_right (by assumption)]
  have k (w z : Z) : exercise w z t = gap (shift t z) (w ⊔ z) := by
    rw [gap, sup_comm w z, ← sup_assoc, sup_eq_left.mpr (le_shift_self ht z),
      exercise, sup_comm (shift t z), sup_comm z]
  rw [k, k]
  exact gap_mono le_rfl (sup_le_sup (monotone_shift s le_sup_left) le_rfl)

private lemma mean_stoch {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Measurable f) (hi : Integrable f μ) (hj : Integrable id ν)
    (h : ∀ t, μ.real {z | t ≤ f z} ≤ ν.real (Ici t)) :
    ∫ z, f z ∂μ ≤ ∫ z, z ∂ν := by
  obtain ⟨fi, fe⟩ := P2.Layer.integral_mul (W := fun _ => 1) hf measurable_const
    (integrable_const _) (by simpa using hi)
  obtain ⟨gi, ge⟩ := P2.Layer.layer_cake ν hj
  simp [integral_const] at fi fe gi ge
  rw [fe, ge]
  exact integral_mono fi gi fun t => sub_le_sub (h t) le_rfl

private lemma call_le (h : Cross S U T) (ha : a ∈ S) (hx : x ∈ S)
    (hb : b ∈ U) (hy : y ∈ U) (t : ℝ) :
    ∫ z, (z-t)⁺ ∂disp (T a y) (T x b)
    ≤ ∫ z, (z.1-z.2-t)⁺ ∂(disp a x).prod (disp b y) := by
  let y' := shift t y
  let d := T x b ⊔ T a y'
  let m (z : ℝ × ℝ) := min z.1 (z.2+t)
  have hm (s : ℝ) :
      ((disp a x).prod (disp b y)).real {z | s ≤ m z} ≤ prob d (T x y') s := by
    rw [show {z | s ≤ m z} = Ici s ×ˢ ((· + t) ⁻¹' Ici s) by
          ext z; change s ≤ min _ _ ↔ s ≤ z.1 ∧ s ≤ z.2+t
          exact le_min_iff,
      measureReal_prod_prod]
    have e : prob b y' s = (disp b y).real ((· + t) ⁻¹' Ici s) := by
      unfold prob y' Measure.real
      rw [disp_shift_right, Measure.map_apply (by fun_prop) measurableSet_Ici]
    rw [← e]
    exact h.min_event ha hx hb (h.shiftU t hy) s
  let μ := (disp a x).prod (disp b y)
  have hi : Integrable Prod.fst μ := (disp_integrable ..).comp_fst _
  have hj : Integrable m μ :=
    hi.inf (((disp_integrable b y).comp_snd _).add (integrable_const t))
  have := disp_prob h.massX a x
  have := disp_prob h.massY b y
  have := disp_prob h.massZ d (T x y')
  have hle := mean_stoch (by unfold m; fun_prop) hj (disp_integrable ..) hm
  rw [disp_mean, h.volTen] at hle
  rw [disp_call, ← h.shiftR, gap, h.volTen,
    show (fun z : ℝ × ℝ => (z.1-z.2-t)⁺) = (fun z => z.1-m z) by
      funext z; simp [m, posPart_def]; grind,
    integral_sub hi hj]
  rw [integral_fun_fst (fun x => x), disp_mean, disp_real_univ, h.massY, one_smul]
  change vol d - (vol a+vol y') ≤ vol x-vol a-∫ z, m z ∂μ
  linarith only [hle]

end Gap

open P2.Layer

private lemma tail_call {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hi : Integrable f μ) (r : ℝ) (hr : 0 ≤ r) :
    tail μ f r = (∫ z, (f z-r)⁺ ∂μ)+(∫ z, (f z- -r)⁺ ∂μ)
      -(∫ z, f z ∂μ)-μ.real univ*r := by
  have h (t : ℝ) : Integrable (fun z => (f z-t)⁺) μ := P2.integrable_call hi t
  have j : Integrable (fun z => (f z-r)⁺+(f z- -r)⁺) μ := (h _).add (h _)
  have k : Integrable (fun z => ((f z-r)⁺+(f z- -r)⁺)-f z) μ := j.sub hi
  rw [← integral_add (h _) (h _), ← integral_sub j hi,
    ← smul_eq_mul, ← integral_const, ← integral_sub k (integrable_const r)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [posPart_def, abs_eq_max_neg]
  grind

variable [MetricSpace X] [Loose X] [Tight X] [MetricSpace Y] [Loose Y] [Tight Y]
  [MetricSpace Z] [Loose Z] [Tight Z]

private lemma cross_le (h : Cross S U T) (ha : a ∈ S) (hx : x ∈ S)
    (hb : b ∈ U) (hy : y ∈ U) :
    dist (T a y) (T x b)^2 ≤ dist a x ^ 2 + dist y b ^ 2 +
      2*(vol a-vol x)*(vol y-vol b) := by
  let μ := (disp a x).prod (disp b y)
  have hi : MemLp Prod.fst 2 μ := (disp_memLp ..).comp_fst _
  have hj : MemLp Prod.snd 2 μ := (disp_memLp ..).comp_snd _
  let f (z : ℝ × ℝ) := z.1-z.2
  have hf : MemLp f 2 μ := hi.sub hj
  rw [← (near (T a y) _).disp_sq]
  calc
    _ ≤ ∫ z, f z ^ 2 ∂μ := by
      have := disp_prob h.massX a x
      have := disp_prob h.massY b y
      refine tail_mono hf (disp_memLp ..) fun r hr => ?_
      have fe : (∫ z, f z ∂μ) = ∫ z, z ∂disp (T a y) (T x b) := by
        unfold f μ
        rw [integral_sub (hi.integrable (by norm_num)) (hj.integrable (by norm_num)),
          integral_fun_fst (fun x => x), integral_fun_snd (fun x => x)]
        simp [disp_mean, h.volTen]
        ring
      rw [tail_call (disp_integrable ..) r hr, tail_call (hf.integrable (by norm_num)) r hr,
        fe, probReal_univ (μ := μ), disp_real_univ, h.massZ]
      exact sub_le_sub (sub_le_sub (add_le_add (h.call_le ha hx hb hy r)
        (h.call_le ha hx hb hy (-r))) le_rfl) le_rfl
    _ = _ := by
      rw [show (fun z => f z ^ 2) =
          (fun z => z.1^2 + z.2^2 - 2*(z.1*z.2)) by funext; unfold f; ring,
        integral_sub (f := fun z => z.1^2 + z.2^2) (g := fun z => 2*(z.1*z.2)) (μ := μ)
          (hi.integrable_sq.add hj.integrable_sq)
          ((hi.integrable_mul hj).const_mul 2),
        integral_add hi.integrable_sq hj.integrable_sq, integral_const_mul]
      unfold μ
      rw [integral_prod_mul (fun x => x) (fun x => x),
        integral_fun_fst (fun x => x^2), integral_fun_snd (fun x => x^2)]
      simp [disp_mean, (near _ _).disp_sq, h.massX, h.massY, dist_comm b y]
      ring

open CAT

section Quad

omit [Lattice X] [Shifted X] [Loose X] [Tight X]
  [Lattice Y] [Shifted Y] [Loose Y] [Tight Y]
  [Lattice Z] [Shifted Z] [Loose Z] [Tight Z]

/-- Flat rectangle inequality in a separately isometric product. -/
private lemma rectangle [Busemann X] [CAT0 Z]
    (hL : ∀ x x' y, dist (T x y) (T x' y) = dist x x')
    (hR : ∀ x y y', dist (T x y) (T x y') = dist y y')
    (x x' : X) (y y' : Y) :
    2*dist x x'^2 + 2*dist y y'^2 ≤
      dist (T x y) (T x' y')^2 + dist (T x y') (T x' y)^2 := by
  let m := mid x x'
  have ht : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hm (z : Y) : IsMix (1/2) (T x z) (T x' z) (T m z) := by
    unfold IsMix
    simp only [hL]
    exact isMix_mid x x'
  have a := (hm y).dist_sq_le ht (T m y')
  have b := (hm y').dist_sq_le ht (T x y)
  have c := (hm y').dist_sq_le ht (T x' y)
  rw [hR, hL, dist_comm y' y, dist_comm (T m _) (T x _),
    dist_comm (T m _) (T x' _)] at a
  rw [hR, hL] at b
  rw [hR, hL, dist_comm (T x' _) (T x _)] at c
  linarith only [a, b, c]

end Quad

theorem equality [Busemann X] [CAT0 Z]
    (h : Cross S U T) (hS : Dense S) (hU : Dense U)
    (hL : ∀ x x' y, dist (T x y) (T x' y) = dist x x')
    (hR : ∀ x y y', dist (T x y) (T x y') = dist y y')
    (x : X) (y : Y) (x' : X) (y' : Y) :
    dist (T x y) (T x' y') ^ 2 =
    dist x x' ^ 2 + dist y y' ^ 2 + 2 * (vol x - vol x') * (vol y - vol y') := by
  let t := Function.uncurry T
  have hT : Continuous t := (LipschitzWith.uncurry
    (fun z => (Isometry.of_dist_eq (fun _ _ => hL _ _ z)).lipschitzWith)
    (fun z => (Isometry.of_dist_eq (hR z)).lipschitzWith)).continuous
  let good : Set ((X × Y) × (X × Y)) := {p |
    dist (t p.1) (t p.2) ^ 2 = dist p.1.1 p.2.1 ^ 2 + dist p.1.2 p.2.2 ^ 2 +
      2 * (vol p.1.1 - vol p.2.1) * (vol p.1.2 - vol p.2.2)}
  have hc : IsClosed good := isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hc (((hS.prod hU).prod (hS.prod hU)) ((x, y), (x', y')))
  rintro ⟨⟨v, w⟩, v', w'⟩ ⟨⟨hv, hw⟩, hv', hw'⟩
  simp only [good, _root_.Set.mem_ofPred_eq, t, Function.uncurry]
  dsimp only at hv hw hv' hw'
  have alt := h.cross_le hv hv' hw hw'
  rw [dist_comm w' w] at alt
  linarith only [h.cross_le hv hv' hw' hw, alt, rectangle hL hR v v' w w']

end Cross
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv
