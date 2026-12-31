module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.API

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {ι : Type} [Fintype ι]
variable {j : Type} [Fintype j]
variable {κ : Fin 2 → ℝ} {δ L ε : ℝ}

open State

section
variable {s t : State (Test ι)}

lemma Correct.h_probe (h : Correct κ s) a b x y :
    s.h (probe a x) (probe b y) = if a=b then κ a * s.g (mix a x y) (mix a x y) else 0 :=
  h.h_eq ▸ cross_probe ..

lemma Correct.add (h : Correct κ s) (g : Correct κ t) : Correct κ (s+t) where
  h_eq := by rw [h_add,g_add,h.h_eq,g.h_eq,cross_add]
  sees_e := h.sees_e.add g.sees_e
  sees_g := h.sees_g.add g.sees_g

lemma Correct.smul (h : Correct κ s) (a : ℝ) : Correct κ (a • s) where
  h_eq := by rw [h_scale,g_scale,h.h_eq,cross_smul]
  sees_e := h.sees_e.smul _
  sees_g := h.sees_g.smul _

lemma Correct.pull (h : Correct κ s) (C : Fin 2 → Matrix ι j ℝ) :
    Correct κ (s.pull (tests _) (substitute C)) where
  h_eq := by simp only [h_pull,g_pull,h.h_eq,cross_pull]
  sees_e := h.sees_e.pull C
  sees_g := h.sees_g.pull C

lemma isClosed_correct : IsClosed {s : State (Test ι) | Correct κ s} := by
  have e : {s : State (Test ι) | Correct κ s} =
      {s | s.h = cross κ s.g} ∩ {s | SeesSym s.e} ∩ {s | SeesSym s.g} :=
    Set.ext fun _ => ⟨fun h => ⟨⟨h.1,h.2⟩,h.3⟩, fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [e]; exact ((isClosed_eq h_cont (continuous_cross continuous_const g_cont)).inter
      (isClosed_seesSym.preimage e_cont)).inter (isClosed_seesSym.preimage g_cont)

lemma anomaly_pull (C : Fin 2 → Matrix ι j ℝ) {P N} (h : P ∈ tests j) (g : N ∈ tests j) :
    anomaly L (s.pull (tests _) (substitute C)) P N =
      anomaly L s (substitute C P) (substitute C N) := by
  simp only [anomaly,g_pull,Form.pull_app,map_add,
    r_pull _ _ h,r_pull _ _ g,w_pull _ _ h,w_pull _ _ g]

lemma anomaly_affine {a b : ℝ} (hab : a+b=1) (P N) :
    anomaly L (a • s + b • t) P N = a * anomaly L s P N + b * anomaly L t P N := by
  simp only [anomaly,g_add,g_scale,r_add,r_scale,w_add,w_scale,Form.add_app,Form.smul_app]
  linear_combination (2 * L) * hab

lemma continuous_anomaly (P N) : Continuous (fun s : State (Test ι) => anomaly L s P N) := by
  unfold anomaly; fun_prop

end

lemma Seed.mono {s : SS ι} (h : Seed κ δ L ε s) {ε'} (he : ε ≤ ε') :
    Seed κ δ L ε' s where
  toCorrect := h.toCorrect
  e_bound hx hy := (h.e_bound hx hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (mass_nonneg hx)) (mass_nonneg hy))
  calibration hx := (sub_le_sub_left (mul_le_mul_of_nonneg_right he (sq_nonneg _)) _).trans
    (h.calibration hx)
  gap := h.gap

lemma Seed.e_eq {s : SS ι} (h : Seed κ δ L 0 s) : s.e = templateE κ ι := by
  apply h.sees_e.ext (sees_templateE _)
  intro a b x y
  simpa [sub_eq_zero] using h.e_bound (probe_mem a x) (probe_mem b y)

lemma Seed.projected {s : SS ι} (h : Seed κ δ L ε s) {C : Matrix ι j ℝ} (hc : Frame C) :
    Seed κ δ L ε (project C s) where
  toCorrect := h.toCorrect.pull _
  e_bound hx hy := by
    have := h.e_bound (turn_mem C hx) (turn_mem C hy)
    rw [hc.mass_turn,hc.mass_turn] at this
    rw [←hc.templateE_pull]; exact this
  calibration hx := by
    have := h.calibration (turn_mem C hx)
    rw [hc.template_turn,hc.mass_turn] at this
    rw [project_def,w_pull _ _ hx]; exact this
  gap x hx := by
    rw [project_def,turn,anomaly_pull _ (probe_mem _ _) (probe_mem _ _)]
    simp only [substitute_probe,signedMap_at]
    exact h.gap _ ((hc _ _).trans hx)

lemma convex_seed : Convex ℝ {s : SS ι | Seed κ δ L ε s} := by
  rintro s (hs : Seed _ _ _ _ _) t (ht : Seed _ _ _ _ _) a b ha hb hab
  have ineq {l x y : ℝ} (hx : l ≤ x) (hy : l ≤ y) : l ≤ a*x + b*y := by
    linarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
      congrArg (· * l) hab]
  refine ⟨(hs.toCorrect.smul _).add (ht.toCorrect.smul _),?_,?_,?_⟩
  · intro X Y hx hy
    have p := abs_le.mp (hs.e_bound hx hy)
    have q := abs_le.mp (ht.e_bound hx hy)
    have eq := congrArg (· * templateE κ ι X Y) hab
    simp only [e_add,e_scale,Form.add_app,Form.smul_app]
    rw [abs_le]
    constructor
    · linarith [ineq p.1 q.1]
    · linarith [ineq (neg_le_neg p.2) (neg_le_neg q.2)]
  · intro X hx; exact ineq (hs.calibration hx) (ht.calibration hx)
  · intro x hx; rw [anomaly_affine hab]; exact ineq (hs.gap _ hx) (ht.gap _ hx)

lemma seed_limit {I : Type*} {l : Filter I} [l.NeBot] {f : I → SS ι} {s : SS ι}
    {e : I → ℝ} (hs : Tendsto f l (𝓝 s)) (he : Tendsto e l (𝓝 ε))
    (h : ∀ᶠ i in l, Seed κ δ L (e i) (f i)) : Seed κ δ L ε s where
  toCorrect := isClosed_correct.mem_of_tendsto hs (h.mono fun _ g => g.toCorrect)
  e_bound hx hy := le_of_tendsto_of_tendsto
    (((Form.tendsto_iff.mp ((e_cont.tendsto _).comp hs) _ _).sub_const _).abs)
    ((he.mul_const _).mul_const _) (h.mono fun _ g => g.e_bound hx hy)
  calibration hx := le_of_tendsto_of_tendsto ((he.mul_const _).const_sub _)
    (((w_cont _).tendsto _).comp hs) (h.mono fun _ g => g.calibration hx)
  gap x hx := ge_of_tendsto (((continuous_anomaly _ _).tendsto _).comp hs)
    (h.mono fun _ g => g.gap x hx)

lemma isClosed_seed : IsClosed {s : SS ι | Seed κ δ L ε s} := by
  rw [←closure_subset_iff_isClosed]
  intro s hs
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_ultrafilter.mp hs
  exact seed_limit (show Tendsto id (↑u : Filter (SS ι)) (𝓝 s) from hl)
    tendsto_const_nhds hu

lemma seed_zero_of_all {s : SS ι} (h : ∀ ε, 0 < ε → Seed κ δ L ε s) :
    Seed κ δ L 0 s :=
  seed_limit tendsto_const_nhds
    (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ g => h _ g)

/-- Projection maps are pointwise continuous in the state. -/
lemma continuous_project (C : Matrix ι j ℝ) : Continuous (project C) := by
  have cf : Continuous (fun f : Form (ST ι) => f.pull (turn C)) := by
    rw [continuous_iff_continuousAt]
    exact fun _ => Form.tendsto_iff.mpr fun _ _ => (Form.cont ..).continuousAt
  refine Continuous.prodMk ?_ ((cf.comp e_cont).prodMk
    ((cf.comp g_cont).prodMk (cf.comp h_cont)))
  apply continuous_pi
  intro X
  change Continuous (fun s => (project C s).w X)
  simp only [project_def,w_pull_formula]
  split
  · exact w_cont _
  · exact continuous_const

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
