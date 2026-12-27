module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Box
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Almost-orthogonal bases in ultrametric spaces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

variable (p : Nat.Primes)

open IsUltrametricDist Filter Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℚ_[p] X] {ι : Type}

/-- Almost-orthogonal basis, with bound c (orthogonal if c=1). -/
structure Frame (c : ℝ) (e : ι → X) : Prop where
  one_le : 1 ≤ c
  ne (i) : e i ≠ 0
  dense : Dense (Submodule.span ℚ_[p] (Set.range e) : Set X)
  le (s : Finset ι) (a : ι → ℚ_[p]) (i : ι) (_ : i ∈ s) :
    ‖a i‖ * ‖e i‖ ≤ c * ‖∑ j ∈ s, a j • e j‖

namespace Frame

variable {p} {c : ℝ} {e : ι → X}

lemma pos (h : Frame p c e) : 0 < c := one_pos.trans_le h.one_le

lemma denseRange (h : Frame p c e) :
    DenseRange (Finsupp.linearCombination ℚ_[p] e) := by
  have := h.dense
  rw [← Finsupp.range_linearCombination] at this
  exact this

@[no_expose] def coord (_h : Frame p c e) (i : ι) : X →L[ℚ_[p]] ℚ_[p] :=
  (Finsupp.lapply i).extendOfNorm (Finsupp.linearCombination ℚ_[p] e)

private lemma aux (h : Frame p c e) (i : ι) (a : ι →₀ ℚ_[p]) :
    ‖Finsupp.lapply (R := ℚ_[p]) i a‖ ≤ c / ‖e i‖ * ‖Finsupp.linearCombination ℚ_[p] e a‖ := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr (h.ne _))]
  by_cases hi : i ∈ a.support
  · exact h.le _ _ _ hi
  simp only [Finsupp.notMem_support_iff] at hi
  simpa [hi] using mul_nonneg h.pos.le (norm_nonneg (Finsupp.linearCombination ℚ_[p] e a))

lemma norm_coord_le (h : Frame p c e) (i) (x) :
    ‖h.coord i x‖ * ‖e i‖ ≤ c * ‖x‖ := by
  rw [← le_div_iff₀ (norm_pos_iff.mpr (h.ne _)), ← div_mul_eq_mul_div]
  exact LinearMap.norm_extendOfNorm_apply_le h.denseRange _ (h.aux i) x

lemma norm_coord (h : Frame p c e) (i) :
    ‖h.coord i‖ ≤ c / ‖e i‖ := by
  have := h.pos
  refine (h.coord i).opNorm_le_bound (by positivity) fun x => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr (h.ne _))]
  exact h.norm_coord_le ..

@[simp]
lemma coord_lc (h : Frame p c e) (i) (a) :
    h.coord i (Finsupp.linearCombination ℚ_[p] e a) = a i :=
  LinearMap.extendOfNorm_eq h.denseRange ⟨_, h.aux _⟩ a

lemma coord_e [DecidableEq ι] (h : Frame p c e) (i j) :
    h.coord i (e j) = if j = i then 1 else 0 := by
  simpa [Finsupp.single_apply] using h.coord_lc i (Finsupp.single j 1)

@[simp] lemma coord_self (h : Frame p c e) (i) : h.coord i (e i) = 1 := by
  classical
  simp [coord_e]

section
variable [NormedAddCommGroup Y] [NormedSpace ℚ_[p] Y]

lemma ext (h : Frame p c e) {f g : X →L[ℚ_[p]] Y}
    (eq : ∀ i, f (e i) = g (e i)) : f = g := by
  ext x
  refine h.denseRange.induction_on x (isClosed_eq f.cont g.cont) fun a => ?_
  simp [Finsupp.linearCombination_apply, Finsupp.sum, eq]

lemma op_le [IsUltrametricDist Y] (h : Frame p c e)
    (f : X →L[ℚ_[p]] Y) {d : ℝ} (hd : 0 ≤ d)
    (he : ∀ i, ‖f (e i)‖ ≤ d * ‖e i‖) :
    ‖f‖ ≤ d * c := by
  refine f.opNorm_le_bound (mul_nonneg hd h.pos.le) ?_
  intro x
  refine h.denseRange.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun a => ?_
  have := h.pos
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (he i) (norm_nonneg _)).trans ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.le _ _ _ hi) hd

@[no_expose]
def extend [CompleteSpace Y] (_ : Frame p c e) (f : ι → Y) :
    X →L[ℚ_[p]] Y :=
  (Finsupp.linearCombination ℚ_[p] f).extendOfNorm (Finsupp.linearCombination ℚ_[p] e)

lemma extend_e [CompleteSpace Y] [IsUltrametricDist Y] (h : Frame p c e)
    (f : ι → Y) {d : ℝ} (he : ∀ i, ‖f i‖ ≤ d * ‖e i‖)
    (i : ι) : h.extend f (e i) = f i := by
  have hd : 0 ≤ d := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (he i)) (norm_pos_iff.mpr (h.ne i))
  have := h.pos
  have hb (a) : ‖Finsupp.linearCombination ℚ_[p] f a‖ ≤
      d * c * ‖Finsupp.linearCombination ℚ_[p] e a‖ := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj => ?_
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (he j) (norm_nonneg _)).trans ?_
    rw [mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.le _ _ _ hj) hd
  simpa [extend] using LinearMap.extendOfNorm_eq h.denseRange ⟨_, hb⟩ (Finsupp.single i 1)

end

end Frame

/- Pass from dense spanning set approximate projection to everywhere. -/
omit [NormedSpace ℚ_[p] X] in
lemma tendsto_dense [IsUltrametricDist X] (f : ι → X → X) (add : ∀ i x y, f i (x+y) = f i x + f i y)
    {c : ℝ} (hc : 1 ≤ c) (le : ∀ i x, ‖f i x‖ ≤ c * ‖x‖) (l : Filter ι)
    {s : Set X} (ds : Dense s) (h : ∀ x ∈ s, Tendsto (f · x) l (𝓝 x)) (x) :
    Tendsto (f · x) l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have := one_pos.trans_le hc
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (ds x) (ε/c) (by positivity)
  have hd : dist x y < ε := hxy.trans_le (div_le_self he.le hc)
  filter_upwards [Metric.tendsto_nhds.mp (h y hy) ε he] with i hi
  refine (_root_.dist_triangle_max (f i x) (f i y) _).trans_lt (max_lt ?_ ?_)
  · have eq : f i (x-y) = f i x - f i y := map_sub (AddMonoidHom.mk' _ (add i)) x y
    rw [dist_eq_norm, ← eq]
    exact (le i _).trans_lt (by rw [← dist_eq_norm]; exact (lt_div_iff₀' this).mp hxy)
  exact (_root_.dist_triangle_max _ y _).trans_lt (max_lt hi ((dist_comm y x).trans_lt hd))

namespace Frame
variable {p} {c : ℝ} {e : ι → X}

lemma hasSum [IsUltrametricDist X] (h : Frame p c e) (x : X) :
    HasSum (fun i => h.coord i x • e i) x := by
  refine tendsto_dense (fun s x => ∑ i ∈ s, h.coord i x • e i)
    (by simp [add_smul, Finset.sum_add_distrib]) h.one_le ?_ _ h.denseRange ?_ x
  · exact fun _ x => norm_sum_le_of_forall_le_of_nonneg (mul_nonneg h.pos.le (norm_nonneg _))
      (fun i _ => (norm_smul_le ..).trans (h.norm_coord_le i x))
  rintro _ ⟨a, rfl⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop a.support] with s hs
  simp only [coord_lc]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_subset hs (fun _ _ hi => by rw [Finsupp.notMem_support_iff.mp hi, zero_smul])

end Frame

namespace Lattice

/- For Zorn we use cuts at powers of r. -/
structure Grid (r : ℝ) (B : Set X) : Prop where
  nz : 0 ∉ B
  le (s : Finset X) (_ : (s : Set X) ⊆ B) (a : X → ℚ_[p]) (k : ℤ)
    (_ : ‖∑ i ∈ s, a i • i‖ < r ^ k) (x : X) (_ : x ∈ s) : ‖a x • x‖ < r ^ k

variable {r : ℝ}

lemma maximal (r : ℝ) : ∃ B : Set X, Maximal (Grid p r) B := by
  have hz : Grid p r (∅ : Set X) := ⟨by simp, fun _ sub _ _ _ _ h => (sub h).elim⟩
  have h : ∃ B : Set X, ∅ ⊆ B ∧ Maximal (Grid p r) B := by
    refine zorn_subset_nonempty {B | Grid p r B} ?_ ∅ hz
    intro c sub hc ne
    refine ⟨⋃₀ c, show Grid p r _ from ⟨?_, ?_⟩, fun B h => Set.subset_sUnion_of_mem h⟩
    · rintro ⟨B, b, h⟩; exact (show Grid p r B from sub b).nz h
    intro s ss
    obtain ⟨B, b, h⟩ := hc.directedOn.exists_mem_subset_of_finite_of_subset_sUnion
      ne s.finite_toSet ss
    exact (show Grid p r B from sub b).le s h
  exact h.imp fun _ => And.right

lemma span [IsUltrametricDist X] (hr : 1 < r)
    (hz : ∀ a : ℚ_[p], a ≠ 0 → ∃ j : ℤ, ‖a‖ = r ^ j)
    {B : Set X} (h : Maximal (Grid p r) B) :
    Dense (Submodule.span ℚ_[p] B : Set X) := by
  classical
  have hr0 := one_pos.trans hr
  let S := Submodule.span ℚ_[p] B
  intro x
  by_contra hx
  have ne : (S : Set X).Nonempty := ⟨0, S.zero_mem⟩
  have pd : 0 < Metric.infDist x (S : Set X) := lt_of_le_of_ne Metric.infDist_nonneg
    (Ne.symm (mt (Metric.mem_closure_iff_infDist_zero ne).mpr hx))
  obtain ⟨m, lo, hi⟩ := exists_mem_Ico_zpow pd hr
  obtain ⟨y, hy, yd⟩ := (Metric.infDist_lt_iff ne).mp hi
  let z := x - y
  rw [dist_eq_norm] at yd
  have nz : z ∉ S := fun hz =>
    hx (subset_closure (by simpa [z] using S.add_mem hz hy))
  have good (a : ℚ_[p]) (v : X) (hv : v ∈ S) (k : ℤ) (h : ‖a • z + v‖ < r ^ k) :
      ‖a • z‖ < r ^ k := by
    by_cases a0 : a = 0
    · rw [a0, zero_smul, norm_zero]; exact zpow_pos hr0 _
    obtain ⟨j, he⟩ := hz a a0
    have b := lo.trans (Metric.infDist_le_dist_of_mem
      (show y - a⁻¹ • v ∈ (S : Set X) from S.sub_mem hy (S.smul_mem _ hv)))
    rw [dist_eq_norm, sub_sub_eq_add_sub] at b
    have e : a • z + v = a • (x + a⁻¹ • v - y) := by
      rw [add_sub_right_comm, smul_add, smul_inv_smul₀ a0]
    rw [e, norm_smul, he] at h
    have ij : j + m < k := (zpow_right_strictMono₀ hr).lt_iff_lt.mp (by
      rw [zpow_add₀ hr0.ne']
      exact (mul_le_mul_of_nonneg_left b (zpow_pos hr0 _).le).trans_lt h)
    rw [norm_smul, he]
    refine (mul_lt_mul_of_pos_left yd (zpow_pos hr0 j)).trans_le ?_
    rw [← zpow_add₀ hr0.ne']
    exact (zpow_right_strictMono₀ hr).monotone (by omega)
  apply nz
  refine Submodule.subset_span (h.2 (y := insert z B) ?_
    (Set.subset_insert ..) (Set.mem_insert ..))
  refine ⟨?_, ?_⟩
  · rintro (e|e)
    · exact nz (by rw [← e]; apply S.zero_mem)
    · exact h.1.nz e
  intro s ss a k hk
  by_cases iz : z ∈ s
  · rw [← Finset.add_sum_erase _ _ iz] at hk
    have st : ((s.erase z : Finset X) : Set X) ⊆ B := by
      intro i ii
      have ⟨n,m⟩ := Finset.mem_erase.mp ii
      exact (ss m).resolve_left n
    have g := good (a z) _ (S.sum_mem fun i hi => S.smul_mem _
      (Submodule.subset_span (st hi))) k hk
    intro i ii
    by_cases e : i = z
    · exact e.symm ▸ g
    refine h.1.le _ st a k ?_ i (Finset.mem_erase.mpr ⟨e,ii⟩)
    exact (show ‖_‖ < r ^ k by
      rw [← neg_add_cancel_left (a z • z) (∑ j ∈ s.erase z, a j • j)]
      exact (norm_add_le_max ..).trans_lt (max_lt (by rwa [norm_neg]) hk))
  exact h.1.le s (fun i ii => (ss ii).resolve_left (by rintro rfl; exact iz ii)) a k hk

end Lattice

variable (X) in
lemma Frame.exists_frame [IsUltrametricDist X] {c : ℝ} (hc : 1 < c) :
    ∃ (ι : Type) (e : ι → X), Frame p c e := by
  classical
  let P : ℝ := ((p : ℕ) : ℝ)
  have hp : 1 < P := by unfold P; exact_mod_cast p.2.one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt P hc
  obtain ⟨r, ⟨hr, rc⟩, hn⟩ := intermediate_value_Icc (f := fun r => r ^ n)
    hc.le (by fun_prop) (show P ∈ _ from ⟨by simpa using hp.le, hn.le⟩)
  change r ^ n = P at hn
  have hr : 1 < r := lt_of_le_of_ne hr (by rintro rfl; exact hp.ne (by simpa using hn))
  have hz (a : ℚ_[p]) (ne : a ≠ 0) : ∃ j : ℤ, ‖a‖ = r ^ j :=
    ⟨n * (-a.valuation), by rw [zpow_mul, zpow_natCast, hn, Padic.norm_eq_zpow_neg_valuation ne]⟩
  obtain ⟨B, hB⟩ := Lattice.maximal (X := X) p r
  refine ⟨B, Subtype.val, hc.le, fun i hi => hB.1.nz (hi ▸ i.property),
    by rw [Subtype.range_coe_subtype]; exact Lattice.span p hr hz hB, ?_⟩
  intro s a i hi
  obtain ⟨g, eg⟩ : ∃ g : X → ℚ_[p], ∀ i : B, g i = a i :=
    ⟨fun x => if hx : x ∈ B then a ⟨x,hx⟩ else 0, by simp⟩
  rw [← norm_smul]
  by_cases he : a i • i.val = 0
  · rw [he, norm_zero]; exact mul_nonneg (zero_le_one.trans hc.le) (norm_nonneg _)
  obtain ⟨m, lo, hi'⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr he) hr
  rw [zpow_add_one₀ (one_pos.trans hr).ne', mul_comm] at hi'
  refine hi'.le.trans (mul_le_mul rc ?_ (zpow_pos (one_pos.trans hr) _).le
    (zero_le_one.trans hc.le))
  by_contra! e
  apply not_lt_of_ge lo
  rw [← eg i]
  refine hB.1.le (s.image Subtype.val) ?_ g m ?_ i (Finset.mem_image_of_mem _ hi)
  · simp [Set.subset_def]; intros; assumption
  · rw [Finset.sum_image (Subtype.val_injective.injOn)]
    simp only [eg]
    exact e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
