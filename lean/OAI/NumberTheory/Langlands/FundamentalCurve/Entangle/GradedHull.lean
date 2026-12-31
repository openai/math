module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.FormPull

@[expose] public section

open Set Filter Topology
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Set V} {S : Set (State V)} {s t : State V} {x y : V}

open State

lemma Legal.euler_w (h : Legal K s) (hx : x ∈ K) (hy : y ∈ K) :
    s.w x + 2*s.e x y + s.g y y ≤ s.w (x+y) := by
  have d := h.euler hx hy
  simp only [r,b_eq,Form.add1,Form.add2,s.g.sym y x] at d
  linarith [h.h_pos hx hy]

lemma Legal.refine_perturb (h : Legal K t) (hx : x ∈ K) (hy : y ∈ K) (ht : Refines K s t)
    {δ : ℝ} (hw : t.w (x+y) ≤ s.w (x+y)+δ) (hr : t.r (x+y) ≤ δ) :
    let d := s.w (x+y)+δ-s.w x-2*s.e x y
    t.w x ≤ s.w x + d ∧ t.r x ≤ δ - 2*s.e x y + 2*(√(s.w x+d) * √d) := by
  intro d
  have h1 := h.euler_w hx hy
  rw [←ht.e_eq] at h1
  have h2 : t.w x ≤ s.w x+d := by unfold d; linarith [h.g_pos y]
  have h3 : t.g y y ≤ d := by unfold d; linarith [ht.w_le x]
  have h4 : t.g x y ≤ √(s.w x+d) * √d :=
    (le_abs_self _).trans ((Form.abs_le h.g_pos x y).trans
      (mul_le_mul (Real.sqrt_le_sqrt ((h.w_ge hx).trans h2)) (Real.sqrt_le_sqrt h3)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have h5 := h.euler hx hy
  rw [b_eq,←ht.e_eq] at h5
  exact ⟨h2,by linarith [h.h_pos hx hy]⟩

/-- Approximate grading works also at boundary tests. -/
lemma Graded.refine_mem [FiniteDimensional ℝ V] (h : Graded K S) (c : Cone K)
    (hs : s ∈ S) (hx : x ∈ K) {ε : ℝ} (hp : 0 < ε) :
    ∃ t ∈ S, Refines K s t ∧ t.w x ≤ s.w x + ε ∧ t.r x ≤ ε := by
  obtain ⟨z,hz⟩ := c.thick
  let l := 𝓝[>] (0:ℝ)
  let E (a : ℝ) := 2*s.e x (a • z)
  let D (a : ℝ) := s.w (x + a • z) + a - s.w x - E a
  have h0 : Tendsto (fun a => a) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hE : Tendsto E l (𝓝 0) := by
    simpa [E] using ((h0.mul_const (s.e x z)).const_mul 2)
  have hD : Tendsto D l (𝓝 0) := by
    have hw : Tendsto (fun a => s.w (x + a • z)) l (𝓝 (s.w x)) :=
      state_w_limit c (Eventually.of_forall fun _ => h.legal hs) tendsto_const_nhds
        (by simpa using (h0.smul (tendsto_const_nhds (x:=z))).const_add x) hx
        (by filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
            exact c.add hx (c.smul ha.le (interior_subset hz)))
    simpa using ((hw.add h0).sub_const (s.w x)).sub hE
  have hB : Tendsto (fun a => a - E a + 2 * (√(s.w x+D a) * √(D a))) l (𝓝 0) := by
    simpa using (h0.sub hE).add
      ((((hD.const_add (s.w x)).sqrt).mul hD.sqrt).const_mul 2)
  obtain ⟨a,⟨ha,hb⟩,(hpos : 0 < a)⟩ := (((hD.eventually_lt_const hp).and
    (hB.eventually_lt_const hp)).and self_mem_nhdsWithin).exists
  obtain ⟨t,ht,hr,hw,hg⟩ := h.refine hs (c.add_int hx (c.smul_int hpos hz)) hpos
  obtain ⟨hw',hg'⟩ := (h.legal ht).refine_perturb hx
    (c.smul hpos.le (interior_subset hz)) hr hw hg
  exact ⟨t,ht,hr,hw'.trans (by gcongr),hg'.trans hb.le⟩

lemma Graded.pull [FiniteDimensional ℝ V] (h : Graded K S) (c : Cone K)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {J : Set W} (d : Cone J)
    {L : W →ₗ[ℝ] V} (m : MapsTo L J K) : Graded J ((fun s => s.pull J L) '' S) where
  legal := by rintro _ ⟨s,hs,rfl⟩; exact (h.legal hs).pull d m
  refine := by
    rintro _ x ε ⟨s,hs,rfl⟩ hx hp
    obtain ⟨t,ht,hr,hw,hg⟩ := h.refine_mem c hs (m (interior_subset hx)) hp
    refine ⟨_,⟨t,ht,rfl⟩,hr.pull m,?_,?_⟩
    · rwa [w_pull _ _ (interior_subset hx), w_pull _ _ (interior_subset hx)]
    · rwa [r_pull _ _ (interior_subset hx)]

/-- Local membership criterion; in particular grading survives arbitrary unions. -/
lemma Graded.cover (h : ∀ s ∈ S, ∃ T, s ∈ T ∧ T ⊆ S ∧ Graded K T) : Graded K S where
  legal hs := by obtain ⟨_,ht,-,g⟩ := h _ hs; exact g.legal ht
  refine hs hx hp := by
    obtain ⟨_,ht,sub,g⟩ := h _ hs
    obtain ⟨_,h1,h2⟩ := g.refine ht hx hp
    exact ⟨_,sub h1,h2⟩

lemma Legal.add (h : Legal K s) (k : Legal K t) : Legal K (s+t) where
  off hx := by rw [w_add,h.off hx,k.off hx,add_zero]
  g_pos x := add_nonneg (h.g_pos x) (k.g_pos x)
  h_pos hx hy := add_nonneg (h.h_pos hx hy) (k.h_pos hx hy)
  w_smul hx ha := by rw [w_add,w_add,h.w_smul hx ha,k.w_smul hx ha,mul_add]
  r_pos hx := by rw [r_add]; exact add_nonneg (h.r_pos hx) (k.r_pos hx)
  convex hx hy ha hb hab := by
    simp only [r_add]
    linarith [h.convex hx hy ha hb hab,k.convex hx hy ha hb hab]
  euler hx hy := by
    simp only [r_add,b_add,Form.add_app]
    linarith [h.euler hx hy,k.euler hx hy]

lemma Legal.smul (h : Legal K s) {c : ℝ} (hc : 0 ≤ c) : Legal K (c • s) where
  off hx := by rw [w_scale,h.off hx,mul_zero]
  g_pos x := mul_nonneg hc (h.g_pos x)
  h_pos hx hy := mul_nonneg hc (h.h_pos hx hy)
  w_smul hx ha := by rw [w_scale,w_scale,h.w_smul hx ha]; ring
  r_pos hx := by rw [r_scale]; exact mul_nonneg hc (h.r_pos hx)
  convex hx hy ha hb hab := by
    simp only [r_scale]
    linarith [mul_le_mul_of_nonneg_left (h.convex hx hy ha hb hab) hc]
  euler hx hy := by
    simp only [r_scale,b_scale,Form.smul_app]
    linarith [mul_le_mul_of_nonneg_left (h.euler hx hy) hc]

lemma Refines.add {u v} (h : Refines K s t) (k : Refines K u v) :
    Refines K (s+u) (t+v) where
  e_eq := by rw [e_add,e_add,h.e_eq,k.e_eq]
  w_le x := add_le_add (h.w_le x) (k.w_le x)
  g_le x := add_le_add (h.g_le x) (k.g_le x)
  h_le hx hy := add_le_add (h.h_le hx hy) (k.h_le hx hy)

lemma Refines.smul (h : Refines K s t) {c : ℝ} (hc : 0 ≤ c) : Refines K (c • s) (c • t) where
  e_eq := by rw [e_scale,e_scale,h.e_eq]
  w_le x := mul_le_mul_of_nonneg_left (h.w_le x) hc
  g_le x := mul_le_mul_of_nonneg_left (h.g_le x) hc
  h_le hx hy := mul_le_mul_of_nonneg_left (h.h_le hx hy) hc

lemma convex_legal : Convex ℝ {s | Legal K s} :=
  fun _ hs _ ht _ _ ha hb _ => (Legal.smul hs ha).add (Legal.smul ht hb)

lemma Graded.hull (h : Graded K S) : Graded K (convexHull ℝ S) where
  legal hs := convexHull_min (fun _ hs => h.legal hs) convex_legal hs
  refine {s x ε} hs hx hp := by
    let T := convexHull ℝ S
    let R := {u | ∃ t ∈ T, Refines K u t ∧ t.w x ≤ u.w x + ε ∧ t.r x ≤ ε}
    have sub : S ⊆ R := by
      intro u hu; obtain ⟨t,ht,hr⟩ := h.refine hu hx hp
      exact ⟨t,subset_convexHull ℝ S ht,hr⟩
    suffices cv : Convex ℝ R from convexHull_min sub cv hs
    rintro u ⟨i,hi,hui,hwi,hri⟩ v ⟨j,hj,hvj,hwj,hrj⟩ a b ha hb hab
    refine ⟨_,convex_convexHull ℝ S hi hj ha hb hab,(hui.smul ha).add (hvj.smul hb),?_,?_⟩
    · simp only [w_add,w_scale]
      linarith [mul_le_mul_of_nonneg_left hwi ha,mul_le_mul_of_nonneg_left hwj hb,
        congrArg (· * ε) hab]
    · simp only [r_add,r_scale]
      linarith [mul_le_mul_of_nonneg_left hri ha,mul_le_mul_of_nonneg_left hrj hb,
        congrArg (· * ε) hab]

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
