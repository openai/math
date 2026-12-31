module

public import OAI.AlgebraicGeometry.Langlands.Betti.KData.Hilbert
public import OAI.AlgebraicGeometry.Langlands.Betti.Stokes
import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section
noncomputable section

/-!
Density of test forms. Bounded multiplication and cutoff convergence.
-/

namespace OAI.AlgebraicGeometry.Langlands.Betti


open Set

lemma compact_cut {X : Type} [TopologicalSpace X] [PlotSpace X] [Nice X] {K U : Set X}
    (hc : IsCompact K) (hu : IsOpen U) (hs : K ⊆ U) :
    ∃ f : X → ℝ, PSmooth f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ x, f x ∈ Icc 0 1) ∧ (∀ x ∈ K, f x = 1) := by
  obtain ⟨L,hL,hk,hlu⟩ := exists_compact_between hc hu hs
  obtain ⟨f,hf,hB,hs,h⟩ := psmooth_cutoff hc.isClosed isOpen_interior hk
  have hs' := hs.trans interior_subset
  exact ⟨f,hf,hL.of_isClosed_subset (isClosed_tsupport _) hs',hs'.trans hlu,hB,
    fun _ hx => (h _ hx).self_of_nhds⟩

namespace KData
open Form Filter Topology _root_.MeasureTheory
open scoped ComplexConjugate

variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ} [PureDim X n]
  [Nice X] [MeasurableSpace X] [BorelSpace X] (s : KData X n)

variable {a : Form X}

lemma cut_inc {f : ℕ → X → ℝ} (hf : ∀ i, PSmooth (f i)) (hb : ∀ i x, f i x ∈ Icc 0 1)
    (h : ∀ x, ∀ᶠ i in atTop, f i x = 1) (ha : s.Sq a) :
    Tendsto (fun i => s.inc (cR (hf i) * a)) atTop (𝓝 (s.inc a)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  simp_rw [← map_sub]
  apply s.tendsto_zero ha 2
  · refine Eventually.of_forall fun i x => ?_
    obtain ⟨e,z,hz,rfl⟩ := s.normal x
    rw [s.size_normal hz, s.size_normal hz, ev_sub, ev_cR_mul, two_mul]
    refine (norm_sub_le ..).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _ _).2
  · intro x
    obtain ⟨e,z,hz,rfl⟩ := s.normal x
    apply tendsto_const_nhds.congr'
    filter_upwards [h (e z)] with i hi
    rw [s.size_normal hz, ev_sub, ev_cR_mul, hi]
    simp

lemma dense_test : DenseRange (s.inc.comp (compact X).subtype) := by
  choose f hf hc _ hb h using fun i => compact_cut (isCompact_compactCovering X i)
    isOpen_univ (subset_univ _)
  have h' x : ∀ᶠ i in atTop, f i x = 1 := by
    obtain ⟨i,hi⟩ : ∃ i, x ∈ compactCovering X i := mem_iUnion.mp (by rw [iUnion_compactCovering]; trivial)
    exact (eventually_ge_atTop i).mono fun j hj => h j _ (compactCovering_subset X hj hi)
  intro u
  induction u using s.induction with
  | closed => exact isClosed_closure
  | forms a ha =>
    refine mem_closure_of_tendsto (s.cut_inc hf hb h' ha) ?_
    exact Eventually.of_forall fun i =>
      ⟨⟨_,(compactly_cR (hf i) (hc i)).mul_right a⟩, rfl⟩

@[elab_as_elim]
lemma tests {P : s.H → Prop} (u : s.H) (closed : IsClosed {x | P x})
    (test : ∀ a : Form X, a.Compactly → P (s.inc a)) : P u :=
  s.dense_test.induction_on u closed (fun a => test _ a.property)

@[elab_as_elim]
lemma tests₂ {P : s.H → s.H → Prop} (u v : s.H) (closed : IsClosed {x : s.H × s.H | P x.1 x.2})
    (test : ∀ a b : Form X, a.Compactly → b.Compactly → P (s.inc a) (s.inc b)) : P u v :=
  s.dense_test.induction_on₂ closed (fun a b => test _ _ a.property b.property) u v

lemma closed_strong {ι : Type*} {l : Filter ι} (F : ι → s.H →L[ℂ] s.H) (B : ℝ)
    (h : ∀ i u, ‖F i u‖ ≤ B * ‖u‖) {g : s.H → s.H} (hg : Continuous g) :
    IsClosed {u | Tendsto (fun i => F i u) l (𝓝 (g u))} := by
  apply Equicontinuous.isClosed_setOfPred_tendsto _ hg
  apply UniformEquicontinuous.equicontinuous
  refine LipschitzWith.uniformEquicontinuous _ B.toNNReal fun i =>
    LipschitzWith.of_dist_le_mul ?_
  intro x y
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact (h i _).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

/-- Left wedge multiplication (as expected if multiplier is bounded). -/
def wedge (p : Form X) := s.lift s (LinearMap.mulLeft ℂ p)

variable {p : Form X} {B : ℝ}
section
omit [MeasurableSpace X] [BorelSpace X]

lemma size_mul (hp : Bound n s.Ω p B) (a : Form X) (x) :
    s.size (p * a) x ≤ ‖Blade.mulL (n := n)‖ * B * s.size a x := by
  obtain ⟨e,z,hz,rfl⟩ := s.normal x
  rw [s.size_normal hz, s.size_normal hz, ev_mul, ← Blade.mulL_apply]
  exact (Blade.mulL.le_opNorm₂ ..).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hp _ _ hz) (norm_nonneg (Blade.mulL (n := n)))) (norm_nonneg _))

lemma fiber_mul (hp : Bounded n s.Ω p) : s.Fiber (LinearMap.mulLeft ℂ p) := by
  obtain ⟨M,hM,h⟩ := hp
  exact ⟨_,mul_nonneg (norm_nonneg (Blade.mulL (n := n))) hM,s.size_mul h⟩
end

lemma wedge_inc (hp : Bounded n s.Ω p) (ha : s.Sq a) :
    s.wedge p (s.inc a) = s.inc (p*a) :=
  (s.fiber_mul hp).inc ha

lemma wedge_test (hp : p.Compactly) (ha : s.Sq a) :
    s.wedge p (s.inc a) = s.inc (p*a) :=
  s.wedge_inc (s.test_bounded hp) ha

lemma norm_wedge (hB : 0 ≤ B) (hp : Bound n s.Ω p B) (u : s.H) :
    ‖s.wedge p u‖ ≤ ‖Blade.mulL (n := n)‖ * B * ‖u‖ := by
  induction u using s.induction with
  | closed => exact isClosed_le (by fun_prop) (by fun_prop)
  | forms a ha =>
    rw [s.wedge_inc ⟨_,hB,hp⟩ ha]
    exact s.norm_le ha (mul_nonneg (norm_nonneg (Blade.mulL (n := n))) hB) (s.size_mul hp _)

end KData

namespace Form.Cutoffs

variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ} {Ω : Form X}
  (c : Cutoffs n Ω)

abbrev p (i) := cR (c.smooth i)

lemma compactly (i) : (c.p i).Compactly :=
  compactly_cR _ (c.compact i)

lemma bound (i) : Bound n Ω (c.p i) 1 := by
  intro e z _
  rw [p, ev_cR, norm_smul, Blade.norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (c.range _ _).1]
  exact (c.range _ _).2

end Form.Cutoffs

namespace KData
open Form Filter Topology _root_.MeasureTheory
open scoped ComplexConjugate

variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ} [PureDim X n]
  [Nice X] [MeasurableSpace X] [BorelSpace X] (s : KData X n)

variable (c : Cutoffs n s.Ω)

lemma cut_lim (u : s.H) : Tendsto (fun i => s.wedge (c.p i) u) atTop (𝓝 u) := by
  induction u using s.induction with
  | closed =>
    exact s.closed_strong _ _ (fun i => s.norm_wedge zero_le_one (c.bound i)) continuous_id
  | forms a ha =>
    simp_rw [fun i => s.wedge_test (c.compactly i) ha]
    exact s.cut_inc _ c.range c.one ha

lemma grad_lim (u : s.H) : Tendsto (fun i => s.wedge (d (c.p i)) u) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun i => s.norm_wedge (c.nonneg i) (c.grad i) u)
  simpa using (c.lim.const_mul ‖Blade.mulL (n := n)‖).mul_const ‖u‖

end KData
end OAI.AlgebraicGeometry.Langlands.Betti

/-!
The J operator, Mukai pairing, and weak exterior derivative in L².
-/

namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace KData
open Form Filter Topology _root_.MeasureTheory
open scoped ComplexConjugate

variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ} [PureDim X n]
  [Nice X] [MeasurableSpace X] [BorelSpace X] (s : KData X n)

variable {a b : Form X}

lemma inner_congr {a' b'} (ha : s.Sq a) (hb : s.Sq b) (ha' : s.Sq a') (hb' : s.Sq b')
    (h : ∀ (e : Patch X n) z, Normal s.Ω e z →
      inner ℂ (a.ev e z) (b.ev e z) = inner ℂ (a'.ev e z) (b'.ev e z)) :
    inner ℂ (s.inc a) (s.inc b) = inner ℂ (s.inc a') (s.inc b') := by
  rw [s.inner_inc ha hb, s.inner_inc ha' hb']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  obtain ⟨e,z,hz,rfl⟩ := s.normal x
  rw [s.ratio_pairForm hz, s.ratio_pairForm hz, h _ _ hz]

section
omit [MeasurableSpace X] [BorelSpace X]

lemma fiber_J : s.Fiber s.J :=
  s.fiber_of_normal zero_le_one (fun _ _ hz _ => by rw [s.ev_J hz, Blade.norm_J, one_mul])

lemma fiber_Ji : s.Fiber s.Ji :=
  s.fiber_of_normal zero_le_one (fun _ _ hz _ => by
    rw [s.Ji_eq, ev_smul, s.ev_J hz, norm_smul, Blade.norm_J]
    simp)

end

def j : s.H →L[ℂ] s.H := s.lift s s.J
def ji : s.H →L[ℂ] s.H := s.lift s s.Ji

lemma j_inc (ha : s.Sq a) : s.j (s.inc a) = s.inc (s.J a) := s.fiber_J.inc ha
lemma ji_inc (ha : s.Sq a) : s.ji (s.inc a) = s.inc (s.Ji a) := s.fiber_Ji.inc ha

lemma j_ji (u) : s.j (s.ji u) = u := by
  refine s.induction u (isClosed_eq (by fun_prop) (by fun_prop)) fun a ha => ?_
  rw [s.ji_inc ha, s.j_inc (s.fiber_Ji.sq ha), s.J_Ji]

lemma ji_j (u) : s.ji (s.j u) = u := by
  refine s.induction u (isClosed_eq (by fun_prop) (by fun_prop)) fun a ha => ?_
  rw [s.j_inc ha, s.ji_inc (s.fiber_J.sq ha), s.Ji_J]

lemma j_j (u) : s.j (s.j u) = (-1 : ℂ)^n • u := by
  refine s.induction u (isClosed_eq (by fun_prop) (by fun_prop)) fun a ha => ?_
  rw [s.j_inc ha, s.j_inc (s.fiber_J.sq ha), s.J_J, map_smul]

lemma ji_eq (u) : s.ji u = (-1 : ℂ)^n • s.j u := by
  refine s.induction u (isClosed_eq (by fun_prop) (by fun_prop)) fun a ha => ?_
  rw [s.ji_inc ha, s.j_inc ha, s.Ji_eq, map_smul]

lemma inner_j (u v) : inner ℂ (s.j u) (s.j v) = inner ℂ u v := by
  refine s.tests₂ u v (isClosed_eq (by fun_prop) (by fun_prop)) fun a b ha hb => ?_
  replace ha := s.test ha
  replace hb := s.test hb
  rw [s.j_inc ha, s.j_inc hb]
  exact s.inner_congr (s.fiber_J.sq ha) (s.fiber_J.sq hb) ha hb
    (fun _ _ hz => by rw [s.ev_J hz, s.ev_J hz, Blade.inner_J])

lemma j_adjoint (u v) : inner ℂ (s.j u) v = inner ℂ u (s.ji v) := by
  rw [← s.inner_j u, s.j_ji]

lemma ji_adjoint (u v) : inner ℂ (s.ji u) v = inner ℂ u (s.j v) := by
  rw [← s.inner_j (s.ji u), s.j_ji]

lemma norm_j (u) : ‖s.j u‖ = ‖u‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ _ _ _ _ (s.j u), s.inner_j, ← norm_eq_sqrt_re_inner]

lemma norm_ji (u) : ‖s.ji u‖ = ‖u‖ := by rw [← s.norm_j (s.ji u), s.j_ji]

lemma mukai (ha : s.Sq a) (hb : s.Sq b) :
    inner ℂ (s.j (s.inc a)) (s.inc b) = total n (rev (cc a) * b) := by
  rw [s.j_adjoint, s.ji_inc hb, s.inner_inc ha (s.fiber_Ji.sq hb), pairForm, s.J_Ji]

/-- Weak d graph against compact tests; using the Mukai pairing. -/
def Weak (u v : s.H) : Prop :=
  ∀ a : Form X, a.Compactly →
    inner ℂ (s.j v) (s.inc a) = -inner ℂ (s.j u) (s.inc (d a))

lemma weak_form (ha : s.Sq a) (hd : s.Sq (d a)) : s.Weak (s.inc a) (s.inc (d a)) := by
  intro b hb
  rw [s.mukai hd (s.test hb), s.mukai ha (s.test hb.d), ← d_cc, eq_neg_iff_add_eq_zero,
    ← total_add ((hb.mul_left _).lOne n) ((hb.d.mul_left _).lOne n), mukai_d]
  exact stokes n (hb.mul_left _)

lemma weak_test (ha : a.Compactly) : s.Weak (s.inc a) (s.inc (d a)) :=
  s.weak_form (s.test ha) (s.test ha.d)

lemma Weak.unique {s : KData X n} {u v w : s.H} (h : s.Weak u v) (g : s.Weak u w) : v = w := by
  rw [← s.ji_j v, ← s.ji_j w]
  refine congrArg _ (ext_inner_right ℂ fun y => ?_)
  exact s.tests y (isClosed_eq (by fun_prop) (by fun_prop)) (fun a ha => by rw [h a ha, g a ha])

lemma weak_closed : IsClosed {x : s.H × s.H | s.Weak x.1 x.2} := by
  simp only [Weak, Set.ofPred_forall]
  exact isClosed_iInter (fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop))

def weak : Submodule ℂ (s.H × s.H) where
  carrier := {x | s.Weak x.1 x.2}
  zero_mem' _ _ := by simp
  add_mem' {x y} hx hy a ha := by
    have hx : s.Weak x.1 x.2 := hx
    have hy : s.Weak y.1 y.2 := hy
    simp only [Prod.snd_add, map_add, inner_add_left, hx a ha, hy a ha, Prod.fst_add, neg_add_rev]
    abel
  smul_mem' c x hx a ha := by
    have hx : s.Weak x.1 x.2 := hx
    simp [inner_smul_left, hx a ha]

lemma weak_iff (x) : x ∈ s.weak ↔ s.Weak x.1 x.2 := Iff.rfl

variable {p : Form X}

omit [Nice X] [MeasurableSpace X] [BorelSpace X] in
lemma J_mul_zero (h : p ∈ grade X 0) (a) : s.J (p*a) = p * s.J a := by
  obtain ⟨f,hf,rfl⟩ := grade_zero h
  exact s.ext_normal fun _ _ hz => by rw [s.ev_J hz, ev_c_mul, map_smul, ev_c_mul, s.ev_J hz]

lemma j_wedge (hp : p.Compactly) (h : p ∈ grade X 0) (u) :
    s.j (s.wedge p u) = s.wedge p (s.j u) := by
  refine s.induction u (isClosed_eq (by fun_prop) (by fun_prop)) fun a ha => ?_
  rw [s.wedge_test hp ha, s.j_inc (s.test (hp.mul_right _)), s.j_inc ha,
    s.wedge_test hp (s.fiber_J.sq ha), s.J_mul_zero h]

lemma mukai_wedge (hp : p.Compactly) (h : rev (cc p) = p) (hb : s.Sq b) (u) :
    inner ℂ (s.j (s.wedge p u)) (s.inc b) = inner ℂ (s.j u) (s.inc (p*b)) := by
  refine s.induction u (isClosed_eq (by fun_prop) (by fun_prop)) fun a ha => ?_
  rw [s.wedge_test hp ha, s.mukai (s.test (hp.mul_right _)) hb,
    s.mukai ha (s.test (hp.mul_right _)), map_mul cc, rev_mul, h, mul_assoc]

omit [PureDim X n] [Nice X] [MeasurableSpace X] [BorelSpace X] in
lemma sym_d (h : rev (cc p) = p) (h0 : p ∈ grade X 0) : rev (cc (d p)) = d p := by
  rw [← d_cc, rev_d, h, flip_of_grade h0, pow_zero, one_smul]

lemma weak_wedge {u v} (hw : s.Weak u v) (hp : p.Compactly) (h : rev (cc p) = p)
    (h0 : p ∈ grade X 0) :
    s.Weak (s.wedge p u) (s.wedge (d p) u + s.wedge p v) := by
  intro a ha
  rw [map_add, inner_add_left, s.mukai_wedge hp.d (sym_d h h0) (s.test ha),
    s.mukai_wedge hp h (s.test ha), hw _ (hp.mul_right _), d_mul_grade h0, pow_zero, one_smul,
    s.mukai_wedge hp h (s.test ha.d), map_add, inner_add_right]
  abel

end KData
end OAI.AlgebraicGeometry.Langlands.Betti

/-!
Joint minimal d,dσ graph and reduction of graph approximation to patches.
-/

namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace KData
open Form Filter Topology _root_.MeasureTheory
open scoped ComplexConjugate

variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ} [PureDim X n]
  [Nice X] [MeasurableSpace X] [BorelSpace X] (s : KData X n)

variable (σ : Module.End ℂ (Form X))

/-- Joint minimal graph. -/
def minimal : Submodule ℂ (s.H × s.H × s.H) :=
  ((compact X).map (s.inc.prod ((s.inc.comp d).prod ((s.inc.comp d).comp σ)))).topologicalClosure

lemma minimal_closed : IsClosed (s.minimal σ : Set (s.H × s.H × s.H)) :=
  isClosed_closure

/-- Graph condition. -/
def Min (u v w) := (u,v,w) ∈ s.minimal σ

lemma min_test {a : Form X} (ha : a.Compactly) :
    s.Min σ (s.inc a) (s.inc (d a)) (s.inc (d (σ a))) :=
  Submodule.le_topologicalClosure _ (Submodule.mem_map.mpr ⟨a,ha,rfl⟩)

lemma min_closed : IsClosed {x : s.H × s.H × s.H | s.Min σ x.1 x.2.1 x.2.2} :=
  s.minimal_closed σ

lemma closed_min {E : Type*} [TopologicalSpace E] {f g h : E → s.H}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    IsClosed {x | s.Min σ (f x) (g x) (h x)} :=
  (s.min_closed σ).preimage (hf.prodMk (hg.prodMk hh))

/-- Joint minimal domain. -/
def domain := (s.minimal σ).map (LinearMap.fst ℂ _ _)

variable {σ} {u v w : s.H}

lemma mem_domain : u ∈ s.domain σ ↔ ∃ v w, s.Min σ u v w := by
  constructor
  · rintro ⟨⟨u,v,w⟩,h,rfl⟩; exact ⟨v,w,h⟩
  · rintro ⟨v,w,h⟩; exact ⟨_,h,rfl⟩

namespace Min
variable {s}

@[elab_as_elim]
lemma induction {P : s.H → s.H → s.H → Prop} (h : s.Min σ u v w)
    (closed : IsClosed {x : s.H × s.H × s.H | P x.1 x.2.1 x.2.2})
    (test : ∀ a : Form X, a.Compactly → P (s.inc a) (s.inc (d a)) (s.inc (d (σ a)))) :
    P u v w := by
  refine closure_minimal ?_ closed h
  rintro _ ⟨a,ha,rfl⟩
  exact test _ ha

lemma domain (h : s.Min σ u v w) : u ∈ s.domain σ := s.mem_domain.mpr ⟨v,w,h⟩

lemma weak (h : s.Min σ u v w) : s.Weak u v :=
  induction h (s.weak_closed.preimage
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))) (fun _ ha => s.weak_test ha)

lemma weak' (h : s.Min σ u v w) (hσ : s.Fiber σ) : s.Weak (s.lift s σ u) w :=
  induction h (s.weak_closed.preimage (((s.lift s σ).continuous.comp continuous_fst).prodMk
    (continuous_snd.comp continuous_snd))) (fun a ha => by
      rw [hσ.inc (s.test ha)]; exact s.weak_test (hσ.compact ha))

end Min

lemma min_of_domain (hσ : s.Fiber σ) (h : u ∈ s.domain σ) (hv : s.Weak u v)
    (hw : s.Weak (s.lift s σ u) w) : s.Min σ u v w := by
  obtain ⟨v',w',h⟩ := s.mem_domain.mp h
  rwa [hv.unique h.weak, hw.unique (h.weak' hσ)]

/-- Local to global by partition and cutoff. -/
lemma globalize (c : Cutoffs n s.Ω) (hv : s.Weak u v) (hw : s.Weak (s.j u) w)
    (hloc : ∀ (e : Patch X n) (p : Form X), p.Compactly → p.supp ⊆ e.target →
      rev (cc p) = p → p ∈ grade X 0 → s.wedge p u ∈ s.domain s.J) :
    s.Min s.J u v w := by
  obtain ⟨f,hf,hs⟩ := patch_partition (X := X) n
  have hdom i : s.wedge (c.p i) u ∈ s.domain s.J := by
    have hc := c.compactly i
    obtain ⟨r,hr⟩ := hf.piece_decomposition hc
    have he : ∀ y, ∑ e ∈ r, s.wedge (hf.piece e * c.p i) y = s.wedge (c.p i) y := by
      intro y
      induction y using s.induction with
      | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | forms a ha =>
        simp_rw [fun b => s.wedge_test (hc.mul_left b) ha]
        rw [← map_sum, ← Finset.sum_mul, hr, s.wedge_test hc ha]
    rw [← he]
    refine Submodule.sum_mem _ (fun e _ => ?_)
    have h0 : hf.piece e * c.p i ∈ grade X 0 :=
      mul_mem_grade (cR_mem_grade _) (cR_mem_grade _)
    refine hloc e _ (hc.mul_left _) ?_ ?_ h0
    · apply (supp_mul_left ..).trans
      rw [hf.piece_supp]
      exact hs e
    · rw [map_mul cc, show cc (hf.piece e) = _ from cc_cR _,
        show cc (c.p i) = _ from cc_cR _, rev_zero h0]
  have ht (x y : s.H) : Tendsto (fun i => s.wedge (d (c.p i)) x + s.wedge (c.p i) y)
      atTop (𝓝 y) := by simpa using (s.grad_lim c x).add (s.cut_lim c y)
  refine (s.min_closed s.J).mem_of_tendsto
    ((s.cut_lim c u).prodMk_nhds ((ht u v).prodMk_nhds (ht (s.j u) w)))
    (Eventually.of_forall fun i => ?_)
  have h0 : c.p i ∈ grade X 0 := cR_mem_grade _
  have hp : rev (cc (c.p i)) = c.p i := by
    rw [show cc (c.p i) = c.p i from cc_cR _, rev_zero h0]
  refine s.min_of_domain s.fiber_J (hdom i) (s.weak_wedge hv (c.compactly i) hp h0) ?_
  change s.Weak (s.j _) _
  rw [s.j_wedge (c.compactly i) h0]
  exact s.weak_wedge hw (c.compactly i) hp h0

end KData
end OAI.AlgebraicGeometry.Langlands.Betti
