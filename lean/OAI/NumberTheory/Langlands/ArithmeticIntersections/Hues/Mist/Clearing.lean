module

public import OAI.NumberTheory.Langlands.Study.StudyLine
public import OAI.NumberTheory.Langlands.BLine.Fronds

/-!
# Gauss germs

The perfected rational approximation algebra at d, modulo the cofinite
frond filter. We can slightly enlarge the source-algebra of germs to this
one, which is closed under modification outside fronds (and we'll in
particular use its subring of functions bounded by one).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist

open Filter Topology BLine Study

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
variable (d : Disk K)

omit [IsAlgClosed K] in
lemma fronds_linear (b : K) : ∀ᶠ z in d.fronds, dist z b = d.g b := by
  classical
  refine ⟨{b}, fun z hz h => ?_⟩
  change dist z d.c ≤ d.r at hz
  have hr := h b (Finset.mem_singleton_self _)
  apply le_antisymm
  · exact (dist_triangle_max z d.c b).trans
      (max_le (hz.trans (le_max_right ..)) (le_max_left ..))
  · refine max_le ((dist_triangle_max d.c z b).trans (max_le ?_ le_rfl)) hr
    rw [dist_comm]
    exact hz.trans hr

omit [IsAlgClosed K] in
lemma fronds_cn : d.fronds ≤ d.g.cn := by
  refine map_le_iff_le_comap.mp ?_
  change Tendsto pt d.fronds (𝓝 d.g)
  have hi : IsInducing (BLine.toFun (K:=K)) := ⟨rfl⟩
  exact hi.tendsto_nhds_iff.mpr <| tendsto_pi_nhds.mpr fun b =>
    tendsto_const_nhds.congr' ((fronds_linear d b).mono fun _ h => h.symm)

lemma poly_limit (f) (hf : f ∈ poly K) : NormLimit d.fronds f :=
  let ⟨w,h⟩ := normLimit_poly d.g hf
  ⟨w, h.mono_left (fronds_cn d)⟩

/-- Slightly enlarging line.germ. -/
def clearing : Subalgebra K (K → K) where
  carrier := {f | ApproxAt (poly K) d.fronds f}
  add_mem' h k := ApproxAt.add h k
  mul_mem' h k := ApproxAt.mul h k (poly_limit d)
  algebraMap_mem' c := ⟨_, univ_mem, (perfOn_mem ((poly K).algebraMap_mem c)).approx⟩

lemma germ_le : (line K).germ d.g ≤ clearing d := by
  intro _ hf
  obtain ⟨_, h, e⟩ := mem_line_germ.mp hf
  exact ⟨_, fronds_cn d h, e⟩

lemma clearing_congr {f g : K → K} (hf : f ∈ clearing d) (h : f =ᶠ[d.fronds] g) :
    g ∈ clearing d := by
  obtain ⟨_, hm, ha⟩ := hf
  exact ⟨_, inter_mem hm h, (ha.mono Set.inter_subset_left).congr fun _ ht => ht.2⟩

lemma clearing_root {f : K → K} (h : f ^ ringExpChar K ∈ clearing d) :
    f ∈ clearing d :=
  let ⟨_,hm,ha⟩ := h; ⟨_,hm,ha.root⟩

lemma clearing_limit (f : clearing d) : NormLimit d.fronds f.val :=
  ApproxAt.limit f.property (poly_limit d)

open Polynomial

-- As StudyLine.normLimit_poly; convergence here is eventually exact.
private lemma poly_exact {f} (hf : f ∈ poly K) :
    ∃ c, ∀ᶠ z in d.fronds, ‖f z‖ = c := by
  obtain ⟨p,rfl⟩ := mem_poly.mp hf
  clear hf
  have h := IsAlgClosed.splits p
  unfold Splits at h
  induction h using Submonoid.closure_induction with
  | one =>
    exact ⟨_, Eventually.of_forall fun _ => congrArg _ eval_one⟩
  | mul _ _ _ _ i j =>
    obtain ⟨a,hi⟩ := i
    obtain ⟨b,hj⟩ := j
    refine ⟨a*b, ?_⟩
    filter_upwards [hi,hj] with z hiz hjz
    rw [eval_mul, norm_mul, hiz, hjz]
  | mem _ hp =>
    rcases hp with (⟨a,rfl⟩|⟨a,rfl⟩)
    · simp only [eval_C]
      exact ⟨_, Eventually.of_forall fun _ => rfl⟩
    · exact ⟨d.g (-a), by simpa [dist_eq_norm_sub] using fronds_linear d (-a)⟩

private lemma perf_exact {g : K → K} {D : Set K} (h : PerfOn (poly K) D g)
    (hD : D ∈ d.fronds) : ∃ c, ∀ᶠ z in d.fronds, ‖g z‖ = c := by
  obtain ⟨n,p,hp,q,hq,w,hw,eqn⟩ := h
  obtain ⟨a,hpa⟩ := poly_exact d hp
  obtain ⟨b,hqb⟩ := poly_exact d hq
  have e : ∀ᶠ z in d.fronds, ‖g z‖ ^ (ringExpChar K ^ n) = a / b := by
    filter_upwards [hpa,hqb,hD] with z h1 h2 hz
    obtain ⟨e,t⟩ := eqn z hz
    rw [← h1, ← h2, ← e, Pi.pow_apply, norm_mul, norm_pow,
      mul_div_cancel_right₀ _ (hw.trans_le t).ne']
  obtain ⟨z₀,h₀⟩ := e.exists
  exact ⟨‖g z₀‖, e.mono fun z hz => (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _)
    (pow_ne_zero _ (expChar_ne_zero K (ringExpChar K)))).mp (hz.trans h₀.symm)⟩

lemma clearing_exact (f : clearing d) {c : ℝ}
    (ht : Tendsto (fun z => ‖f.val z‖) d.fronds (𝓝 c)) (hc : 0 < c) :
    ∀ᶠ z in d.fronds, ‖f.val z‖ = c := by
  obtain ⟨D,hD,ha⟩ := f.property
  obtain ⟨g,hg,he⟩ := ha _ (half_pos hc)
  obtain ⟨a,h⟩ := perf_exact d hg hD
  have e : ∀ᶠ z in d.fronds, ‖f.val z‖ = a := by
    filter_upwards [h,hD,ht.eventually (eventually_gt_nhds (half_lt_self hc))]
      with z h₁ h₂ h₃
    have hy : dist (g z) (f.val z) < dist (f.val z) 0 := by
      rw [dist_comm, dist_zero_right]
      exact (he z h₂).trans_lt h₃
    rw [← h₁, ← dist_zero_right, ← dist_zero_right (g z),
      IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ hy.ne, max_eq_right hy.le]
  have hu : c = a := tendsto_nhds_unique (ht.congr' e) tendsto_const_nhds
  rwa [hu]

lemma clearing_inv (f : clearing d) {c : ℝ}
    (ht : Tendsto (fun z => ‖f.val z‖) d.fronds (𝓝 c)) (hc : 0 < c) :
    f.val⁻¹ ∈ clearing d := by
  obtain ⟨_,hD,ha⟩ := f.property
  exact ⟨_, inter_mem hD (clearing_exact d f ht hc),
    (ha.mono Set.inter_subset_left).inv hc fun _ hx => le_of_eq (Eq.symm hx.2)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist
