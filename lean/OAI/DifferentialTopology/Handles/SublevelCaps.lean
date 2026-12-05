module

public import OAI.DifferentialTopology.Handles.Extrema

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X E : Type}
 [TopologicalSpace X] [SmoothRetract X]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Proper from below. -/
def OpenSublevelChart (f : X → ℝ) := ∀ s, IsCompact {x | f x ≤ s}

structure SublevelChart {n : ℕ} (f : X → ℝ) (s : ℝ) (c : euclidean n → X) : Prop where
 openEmbedding : IsOpenEmbedding c
 sublevelImage : {x | f x < s} = c '' ball 0 1
 levelImage : {x | f x = s} = c '' sphere 0 1

omit [SmoothRetract X] in
lemma exists_sublevel_chart [CompactSpace X] {f : X → ℝ} (c : Continuous f) : OpenSublevelChart f :=
    fun _ => (isClosed_le c continuous_const).isCompact

omit [FiniteDimensional ℝ E] in
open OpenPartialHomeomorph in
lemma normSq_radialCompression {r : ℝ} (p : 0 < r) (v : E) :
    ‖univBall (0 : E) r v‖^2 = r^2 * ‖v‖^2 / (1 + ‖v‖^2) := by
 rw [univBall, dite_eq_left p]
 change ‖r • ((Real.sqrt (1 + ‖v‖^2))⁻¹ • v) + (0 : E)‖^2 = _
 simp [norm_smul, mul_pow, sq_abs, Real.sq_sqrt (show 0 ≤ 1 + ‖v‖^2 by positivity), div_eq_mul_inv]
 ring

variable {x : X} {f : X → ℝ} {n : ℕ}

-- single-fiber isolation.
lemma OpenSublevelChart.exists_small_sublevel (a : MorsePresentation f)
    (l : OpenSublevelChart f) (m : ∀ y, f x ≤ f y)
     {K : Set X} (k : K ∈ 𝓝 x) :
    ∃ b, f x < b ∧ ∀ y, f y ≤ b → y ∈ K := by
 let U := {y | f y ≤ f x + 1}
 have i := (l (f x + 1)).eventually_forall_fiber a.cont.continuousOn
    (y := f x) (p := fun z => z ∈ K) (by
       rintro y _ e
       rw [a.bottom m e.le]
       exact Eventually.filter_mono nhdsWithin_le_nhds k)

 obtain ⟨p, d, w⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem i (Iio_mem_nhds (show f x < f x + 1 by linarith)))
 refine ⟨f x + p, lt_add_of_pos_right _ d, fun y e => ?_⟩
 have j : f y ∈ closedBall (f x) p := mem_closedBall.mpr
     (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (m y))]; linarith)
 exact (w j).1 y (show f y ≤ f x + 1 from (w j).2.le) rfl

/-- Cut off a round ball around the absolute minimum, as small as desired. -/
lemma extend_across_level (h : localDim x = n) (a : MorsePresentation f)
    (l : OpenSublevelChart f) (m : ∀ y, f x ≤ f y)
    {t : ℝ} (e : f x < t) {K : Set X} (k : K ∈ 𝓝 x) :
    ∃ s, f x < s ∧ s < t ∧ RegularValue f s ∧
       ∃ c : euclidean n → X, SublevelChart f s c ∧ c 0 = x ∧ range c ⊆ K ∧
      ∃ b, DiffeoOn b (sphere 0 1) ∧ EqOn b c (sphere 0 1) := by
 obtain ⟨g, i, d, j⟩ := local_form_at_minimum h a m
 have H : DiffeoOn g {0} := ⟨by simpa, injOn_singleton ..⟩
 obtain ⟨C, y, y', hy⟩ := H.extends_to_partialHomeomorph isCompact_singleton
 -- restrict to formula and desired K
 let V := {z | f (g z) = f x + ‖z‖^2} ∩ (C.source ∩ g ⁻¹' K)
 have o : V ∈ 𝓝 0 := inter_mem j
   (inter_mem (C.open_source.mem_nhds (y rfl))
     (i.smoothAt.continuousAt.preimage_mem_nhds (d.symm ▸ k)))
 obtain ⟨b, p, w⟩ := l.exists_small_sublevel a m (show g '' V ∈ 𝓝 x by rw [←d]; exact i.image_mem_nhds o)
 let level (r : ℝ) := f x + r^2/2

 have cl : Tendsto level (𝓝[>] 0) (𝓝 (f x)) := by
    have c : Continuous level := by unfold level; fun_prop
    simpa [level] using (c.tendsto 0).mono_left nhdsWithin_le_nhds
 obtain ⟨R, _, B⟩ := Metric.mem_nhds_iff.mp o
 rename_i Rg
 obtain ⟨r, ⟨⟨tr, br⟩, jr⟩, ur, pr⟩ := ((cl.eventually
   (inter_mem (inter_mem (Iio_mem_nhds e) (Iio_mem_nhds p)) (a.regular_near_punctured_value _))).and
       ((Eventually.filter_mono (show 𝓝[>] 0 ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
          (gt_mem_nhds Rg)).and eventually_mem_nhdsWithin)).exists
 have sr : f x < level r := lt_add_of_pos_right _ (div_pos (sq_pos_of_pos pr) (by norm_num))
 refine ⟨_, sr, tr, jr sr.ne',?_⟩
 let L : OpenPartialHomeomorph (euclidean n) (euclidean n) := .univBall 0 r
 let c := g ∘ L
 have T : L.target = ball 0 r := OpenPartialHomeomorph.univBall_target (E := euclidean n) 0 pr
 have I (v : euclidean n) : L v ∈ V := B (ball_subset_ball ur.le
    (T ▸ L.map_source (by simp [L])))
 have J (v : euclidean n) : f (c v) = f x + r^2 * ‖v‖^2 / (1 + ‖v‖^2) :=
     (I v).1.trans (congrArg _ (normSq_radialCompression pr v))

 have F (v : euclidean n) :
      (f (c v) < level r ↔ ‖v‖ < 1) ∧ (f (c v) = level r ↔ ‖v‖ = 1) := by
   rw [J]
   dsimp [level]
   rw [add_lt_add_iff_left, add_right_inj, mul_div_assoc,
       show r^2/2 = r^2 * (1/2) by ring, mul_lt_mul_iff_of_pos_left (sq_pos_of_pos pr),
       mul_right_inj' (sq_pos_of_pos pr).ne',
       div_lt_iff₀ (by positivity), div_eq_iff (by positivity)]
   have := norm_nonneg v
   constructor <;> constructor <;> intro l <;> nlinarith
 have O (u) (m : f u ≤ level r) : u ∈ range c := by
   obtain ⟨v, h, rfl⟩ := w _ (m.trans br.le)
   have pos : 0 < r := pr
   have v₁ : v ∈ L.target := by
      have eq : f (g v) = f x + ‖v‖^2 := h.1
      rw [T, mem_ball_zero_iff]
      dsimp [level] at m
      nlinarith
   exact ⟨_, congrArg g (L.right_inv v₁)⟩

 refine ⟨c, ⟨?_,?_,?_⟩, by simp [c, L, d], by rintro _ ⟨v, rfl⟩; exact (I v).2.2,?_⟩
 · convert! (L.trans C).isOpenEmbedding (eq_univ_of_forall fun v =>
          ⟨by simp [L], (I v).2.1⟩)
   unfold c; rw [←hy]; rfl
 · ext u
   change f u < level r ↔ _
   constructor
   · intro j
     obtain ⟨v, rfl⟩ := O _ j.le
     exact mem_image_of_mem _ (mem_ball_zero_iff.mpr ((F v).1.mp j))
   · rintro ⟨v, h, rfl⟩
     exact (F v).1.mpr (mem_ball_zero_iff.mp h)
 · ext u
   change f u = level r ↔ _
   constructor
   · intro j
     obtain ⟨v, rfl⟩ := O _ j.le
     exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr ((F v).2.mp j))
   · rintro ⟨v, h, rfl⟩
     exact (F v).2.mpr (mem_sphere_zero_iff_norm.mp h)
 · let q := r * (Real.sqrt 2)⁻¹
   have j (z : euclidean n) (m : z ∈ sphere (0 : euclidean n) 1) : homothety 0 q z = L z := by
     unfold L
     rw [OpenPartialHomeomorph.univBall, dite_eq_left (show 0 < r from pr)]
     change _ = r • ((Real.sqrt (1 + ‖z‖^2))⁻¹ • z) + (0 : euclidean n)
     simp [homothety, q, mem_sphere_zero_iff_norm.mp m, smul_smul]
     norm_num
   refine ⟨g ∘ homothety 0 q, ((diffeo_homothety _ (by unfold q; have : 0 < r := pr; positivity)).diffeoOn _).join
      (hy ▸ y') (fun z m => (j z m).symm ▸ (I z).2.1),?_⟩
   exact fun z m => congrArg g (j z m)

lemma exists_sublevel_chart_at (h : localDim x = n) (a : MorsePresentation f)
    (l : OpenSublevelChart f) (m : ∀ y, f x ≤ f y)
    {t : ℝ} (e : f x < t) {K : Set X} (k : K ∈ 𝓝 x) :
    ∃ s, f x < s ∧ s < t ∧ RegularValue f s ∧
       ∃ c : euclidean n → X, SublevelChart f s c ∧ c 0 = x ∧ range c ⊆ K := by
 obtain ⟨s, d, j, m, c, w, x, e,-⟩ := extend_across_level h a l m e k
 exact ⟨s, d, j, m, c, w, x, e⟩

end DifferentialTopology.Handles

end

end

end OAI
