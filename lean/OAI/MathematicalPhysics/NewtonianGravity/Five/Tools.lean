module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.System.Classical
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Tubes through ordinary times; cutoff tools

Ordinary motion: transport a smooth bump supported near the launch, through a
compact segment of trajectory (`Tube.through`). We can attach such a tube to
a test which should apply going forward from some suitable checkpoint
(`Sends.follow`). We can also glue tests for a compact set of launches
(`Glue.compact`). Both use a smooth OR.

We develop common ingredients for building the gates in `Test`. In particular,
a `Gate` here specifies a pair of level functions. With control of material
derivatives at the boundaries we get a monotone smooth gate, and thus
a `Sends` result: we can transport to the target.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

open Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : System E} {s : Side}

@[expose] public section

/-- There is one test which
* at the start: is high on a neighborhood of `C`;
* up to the terminal time: has nonnegative transport derivative;
* at the end: tests only in the target.

Here the latter two hold for all sufficiently late terminal times in the filter. -/
def Sends (S : System E) (s : Side) (C : Set (E × E)) (l : Filter ℝ)
    (target : ℝ → Set (E × E)) : Prop :=
  ∃ b : ℝ × (E × E) → ℝ, IsTest S b ∧
    C ⊆ interior {z | b (0, z) = 1} ∧
    ∀ᶠ T in l, Subsolution S s b T ∧ ∀ z, b (T, z) ≠ 0 → z ∈ target T

theorem System.vec_orient (z : E × E) : (S.vf.orient s).vec z = s.time 1 • S.field z := by
  cases s <;> simp

/-- Subsolutions are monotone along the classical flow. -/
theorem Subsolution.le_terminal {b : ℝ × E × E → ℝ} {T : ℝ}
    (h : Subsolution S s b T) (hb : IsTest S b) (hT : 0 ≤ T)
    {z} (ht : s.time T ∈ S.vf.times z) :
    b (0, z) ≤ b (T, S.vf.flow (s.time T) z) := by
  let X := S.vf.orient s
  have sub : Icc 0 T ⊆ X.times z :=
    (X.uIcc_subset_times (S.vf.mem_times_orient.mpr ht)).trans' Icc_subset_uIcc
  let f' (t) := fderiv ℝ b (t, X.flow t z) (1, s.time 1 • S.field (X.flow t z))
  have hd t (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun t => b (t, X.flow t z)) (f' t) t := by
    have hf := X.hasDerivAt_flow (sub ht)
    rw [System.vec_orient] at hf
    exact ((hb.smooth.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk hf))
  have q := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => h t (interior_subset ht) _) (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simpa only [X, VF.flow_zero, VF.flow_orient] using q

end

/-! ## Ordinary trajectory tubes -/

namespace Tube

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A compactly supported transported bump following a compact segment of trajectory,
inside a prescribed spacetime open set `W`. We push a time × launch bump with
compact support in the flow domain. -/
lemma inside (X : VF F) {x : F} {d : ℝ} (hd : 0 ≤ d) (hv : d ∈ X.times x)
    {W : Set (ℝ × F)} (ho : IsOpen W) (hw : ∀ t ∈ Icc 0 d, (t, X.flow t x) ∈ W) :
    ∃ b : ℝ × F → ℝ, ContDiff ℝ 1 b ∧ (∀ z, b z ∈ Icc 0 1) ∧
      (IsCompact (tsupport b) ∧ tsupport b ⊆ Prod.snd ⁻¹' X.dom ∩ W) ∧
      x ∈ interior {y | b (0, y) = 1} ∧
      ∀ t ∈ Icc 0 d, ∀ y, fderiv ℝ b (t, y) (1, X.vec y) = 0 := by
  classical
  let ψ (z : ℝ × F) := (z.1, X.flow z.1 z.2)
  have hc : ContinuousOn ψ X.domain := continuousOn_fst.prodMk X.continuousOn_flow
  have hs : Icc 0 d ×ˢ {x} ⊆ X.domain ∩ ψ ⁻¹' W := by
    rintro ⟨t, y⟩ ⟨ht, (rfl : y = x)⟩
    exact ⟨X.uIcc_subset_times hv (Icc_subset_uIcc ht), hw _ ht⟩
  obtain ⟨U, V, hu, hV, hU, hx, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton
      (hc.isOpen_inter_preimage X.isOpen_domain ho) hs
  obtain ⟨g, gd, gr, gplateau, I, hi, hiu, gi⟩ := exists_bump isCompact_Icc hu hU
  obtain ⟨f, fd, fr, fplateau, K, hk, hkv, fk⟩ := exists_bump isCompact_singleton hV hx
  replace gd : ContDiff ℝ 1 g := gd.of_le (by simp)
  replace fd : ContDiff ℝ 1 f := fd.of_le (by simp)
  let b (z : ℝ × F) :=
    if -z.1 ∈ X.times z.2 then g z.1 * f (X.flow (-z.1) z.2) else 0
  have rule (t) (y) (h : t ∈ X.times y) : b (t, X.flow t y) = g t * f y := by
    dsimp only [b]
    rw [ite_eq_left (X.neg_pair h).1, (X.neg_pair h).2]

  -- Support within compact flow image
  have him := (prod_mono hiu hkv).trans huv
  have compact := (hi.prod hk).image_of_continuousOn (hc.mono (him.trans inter_subset_left))
  have supp : tsupport b ⊆ ψ '' (I ×ˢ K) := by
    apply compact.isClosed.closure_subset_iff.mpr
    rintro ⟨t, y⟩ (h : b (t, y) ≠ 0)
    dsimp only [b] at h
    split at h
    · rename_i hv
      obtain ⟨ht, hy⟩ := mul_ne_zero_iff.mp h
      refine ⟨(t, X.flow (-t) y), ⟨gi ht, fk hy⟩, ?_⟩
      have e := (X.neg_pair hv).2
      rw [neg_neg] at e
      exact Prod.ext rfl e
    · exact (h rfl).elim

  -- Smoothness by the backward-flow formula
  have bd : ContDiff ℝ 1 b := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z ∈ tsupport b
    · have hm : -z.1 ∈ X.times z.2 := by
        obtain ⟨w, hw, rfl⟩ := supp hz
        exact (X.neg_pair (him hw).1).1
      have flip : ContDiffAt ℝ 1 (fun z => (-z.1, z.2)) z :=
        contDiffAt_fst.neg.prodMk contDiffAt_snd
      have back := (X.contDiffAt_flow X.contDiff hm).comp z flip
      refine ((gd.contDiffAt.comp z contDiffAt_fst).mul
        (fd.contDiffAt.comp z back)).congr_of_eventuallyEq ?_
      have valid : ∀ᶠ w in 𝓝 z, -w.1 ∈ X.times w.2 :=
        flip.continuousAt (X.domain_mem_nhds hm)
      exact valid.mono fun _ h => ite_eq_left h
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  refine ⟨b, bd, ?_, ⟨compact.of_isClosed_subset (isClosed_tsupport _) supp, ?_⟩, ?_, ?_⟩
  · intro z
    dsimp only [b]
    split
    · exact ⟨mul_nonneg (gr _).1 (fr _).1, (mul_le_of_le_one_left (fr _).1 (gr _).2).trans (fr _).2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := supp hz
    exact ⟨X.flow_mem (him hw).1, (him hw).2⟩
  · apply mem_interior_iff_mem_nhds.mpr
    have h0 : 0 ∈ Icc 0 d := left_mem_Icc.mpr hd
    filter_upwards [hV.mem_nhds (hx rfl), fplateau x rfl] with y hy hf
    have e := rule 0 y (huv (show (0, y) ∈ U ×ˢ V from ⟨hU h0, hy⟩)).1
    rw [X.flow_zero, (gplateau _ h0).self_of_nhds, hf, one_mul] at e
    exact e
  · -- Differentiate along an ordinary trajectory.
    intro t ht y
    by_cases hs : (t, y) ∈ tsupport b
    · obtain ⟨⟨u, w⟩, hw, he⟩ := supp hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (u, X.flow u w) = (t, y) from he)
      have hv := (him hw).1
      have path := (hasDerivAt_id' u).prodMk (X.hasDerivAt_flow hv)
      refine ((bd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ path).unique
        ((hasDerivAt_const u (f w)).congr_of_eventuallyEq ?_)
      filter_upwards [(X.isOpen_times w).mem_nhds hv, gplateau u ht] with a ha hg
      exact (rule a w ha).trans (by rw [hg, one_mul])
    · rw [fderiv_of_notMem_tsupport ℝ hs, zero_apply]

end Tube

namespace Tube

lemma compact_test {b : ℝ × E × E → ℝ}
    (hd : ContDiff ℝ 1 b) (hr : ∀ z, b z ∈ Icc 0 1)
    (hc : IsCompact (tsupport b))
    (hs : tsupport b ⊆ Prod.snd ⁻¹' S.omega) : IsTest S b where
  smooth := hd
  range := hr
  bound := by
    obtain ⟨C, hC⟩ := hd.lipschitzWith_of_hasCompactSupport hc one_ne_zero
    refine ⟨C, fun t x p v => ?_⟩
    refine ((fderiv ℝ b _).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hC) _).trans_eq ?_
    simp only [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  tangent := by
    have he : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ z ∈ tsupport b, ∀ i,
        c * (1 + z.1) < ‖(S.pair i).Q z.2.1‖ := by
      refine hc.eventually_forall_of_forall_eventually fun z hz => eventually_all.mpr fun i => ?_
      apply ContinuousAt.eventually_lt
      · exact continuousAt_fst.mul (continuousAt_const.add continuousAt_snd.fst)
      · exact ((S.pair i).Q.continuous.comp continuous_snd.snd.fst).norm.continuousAt
      · simpa only [zero_mul] using norm_pos_iff.mpr (hs hz i)
    obtain ⟨c, hc, h⟩ := ((frequently_gt_nhds 0).and_eventually he).exists
    refine ⟨c, hc, fun t _ i x p hx w => ?_⟩
    have hn : (t, x, p) ∉ tsupport b := fun hy => (h _ hy i).not_ge hx
    rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply]

/-- A tube through the endpoint seen at an ordinary time `τ`.
There is slack: it obeys transport even up to some `d > τ`, and
its support is within the target from some time `r < τ` onwards. -/
public lemma through {z} {τ : ℝ} (hτ : 0 ≤ τ) (hv : τ ∈ (S.vf.orient s).times z)
    {W} (hw : W ∈ 𝓝 (τ, (S.vf.orient s).flow τ z)) :
    ∃ b r d, IsTest S b ∧ z ∈ interior {y | b (0, y) = 1} ∧
      r < τ ∧ τ < d ∧ Subsolution S s b d ∧
      ∀ t ≥ r, ∀ y, b (t, y) ≠ 0 → (t, y) ∈ W := by
  let X := S.vf.orient s
  have hc := continuousAt_id.prodMk (X.hasDerivAt_flow hv).continuousAt
  have he : ∀ᶠ t in 𝓝 τ, t ∈ X.times z ∧ (t, X.flow t z) ∈ interior W :=
    inter_mem ((X.isOpen_times z).mem_nhds hv) (hc (interior_mem_nhds.mpr hw))
  obtain ⟨r, d, -, hI, hi⟩ := exists_Icc_mem_subset_of_mem_nhds he
  obtain ⟨hr, hd⟩ := Icc_mem_nhds_iff.mp hI
  have vd := (hi (right_mem_Icc.mpr (hr.trans hd).le)).1
  obtain ⟨b, hb, range, ⟨compact, hs⟩, hz, deriv⟩ :=
    inside X (hτ.trans hd.le) vd
      ((isOpen_lt continuous_fst (continuous_const (y := r))).union isOpen_interior)
      (fun t ht => (lt_or_ge t r).imp id (fun h => (hi ⟨h, ht.2⟩).2))
  refine ⟨b, r, d, compact_test hb range compact ?_, hz, hr, hd, ?_, ?_⟩
  · rw [← S.vf_dom, ← S.vf.dom_orient (s := s)]
    exact hs.trans inter_subset_left
  · intro t ht y
    rw [← System.vec_orient]
    exact (deriv t ht y).ge
  · intro t ht y hy
    rcases (hs (subset_tsupport b hy)).2 with h | h
    · exact (ht.not_gt h).elim
    · exact interior_subset h

end Tube

/-! ## Gluing -/

namespace Glue

/-- Smooth OR, allowing us to glue any finite collection of tests. -/
def either {F : Type*} (b c : F → ℝ) (z : F) := 1 - (1 - b z) * (1 - c z)

lemma either_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b c : F → ℝ} (hb : ContDiff ℝ 1 b) (hc : ContDiff ℝ 1 c) (z v) :
    fderiv ℝ (either b c) z v =
      (1 - b z) * fderiv ℝ c z v + (1 - c z) * fderiv ℝ b z v := by
  unfold either
  rw [fderiv_const_sub, fderiv_fun_mul, fderiv_const_sub, fderiv_const_sub,
    neg_add, smul_neg, smul_neg, neg_neg, neg_neg]
  · rfl
  · exact (hb.differentiable one_ne_zero z).const_sub _
  · exact (hc.differentiable one_ne_zero z).const_sub _

lemma interval {a : ℝ} (ha : a ∈ Icc 0 1) : 1 - a ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩

lemma abs_mul_le {a : ℝ} (ha : a ∈ Icc 0 1) (b : ℝ) : |a * b| ≤ |b| := by
  rw [abs_mul, abs_of_nonneg ha.1]
  exact mul_le_of_le_one_left (abs_nonneg _) ha.2

variable {b c : ℝ × E × E → ℝ}

lemma either_test (hb : IsTest S b) (hc : IsTest S c) : IsTest S (either b c) where
  smooth :=
    contDiff_const.sub ((contDiff_const.sub hb.smooth).mul (contDiff_const.sub hc.smooth))
  range z := by
    have h₁ := interval (hb.range z)
    have h₂ := interval (hc.range z)
    exact interval ⟨mul_nonneg h₁.1 h₂.1, (mul_le_of_le_one_left h₂.1 h₁.2).trans h₂.2⟩
  bound := by
    obtain ⟨r, hr⟩ := hb.bound
    obtain ⟨s, hs⟩ := hc.bound
    refine ⟨s + r, fun t x p v => ?_⟩
    rw [either_deriv hb.smooth hc.smooth, add_mul]
    exact (abs_add_le ..).trans (add_le_add
      ((abs_mul_le (interval (hb.range _)) _).trans (hs ..))
      ((abs_mul_le (interval (hc.range _)) _).trans (hr ..)))
  tangent := by
    obtain ⟨r, hr, h⟩ := hb.tangent
    obtain ⟨s, hs, h'⟩ := hc.tangent
    refine ⟨min r s, lt_min hr hs, fun t ht i x p hx v => ?_⟩
    have hn := add_nonneg zero_le_one ht
    rw [either_deriv hb.smooth hc.smooth,
      h _ ht i x p (hx.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hn)),
      h' _ ht i x p (hx.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hn)),
      mul_zero, mul_zero, zero_add]

lemma either_sub {T : ℝ} (hb : IsTest S b) (hc : IsTest S c)
    (gb : Subsolution S s b T) (gc : Subsolution S s c T) :
    Subsolution S s (either b c) T := by
  intro t ht z
  rw [either_deriv hb.smooth hc.smooth]
  exact add_nonneg (mul_nonneg (interval (hb.range _)).1 (gc _ ht z))
    (mul_nonneg (interval (hc.range _)).1 (gb _ ht z))

def initial (b : ℝ × E × E → ℝ) := interior {z | b (0, z) = 1}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma either_initial : initial b ∪ initial c ⊆ initial (either b c) := by
  refine union_subset (interior_mono ?_) (interior_mono ?_)
  · intro z (hz : b (0, z) = 1)
    change either b c (0, z) = 1
    rw [either, hz, sub_self, zero_mul, sub_zero]
  · intro z (hz : c (0, z) = 1)
    change either b c (0, z) = 1
    rw [either, hz, sub_self, mul_zero, sub_zero]

variable {l : Filter ℝ} {target : ℝ → Set (E × E)}

/-- Compactness step: enough to handle a single launch. -/
public lemma compact {C : Set (E × E)} (hc : IsCompact C)
    (h : ∀ z ∈ C, Sends S s {z} l target) :
    Sends S s C l target := by
  refine hc.induction_on (p := fun D => Sends S s D l target) ?_ ?_ ?_ ?_
  · refine ⟨0, Tube.compact_test contDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩)
      (by rw [tsupport_zero]; exact isCompact_empty)
      (by rw [tsupport_zero]; exact empty_subset _),
      empty_subset _, Eventually.of_forall fun _ => ⟨?_, fun _ hn => (hn rfl).elim⟩⟩
    intro t ht z
    rw [fderiv_zero, Pi.zero_apply, zero_apply]
  · rintro _ _ hs ⟨b, hb, hi, he⟩
    exact ⟨b, hb, hs.trans hi, he⟩
  · rintro _ _ ⟨b, hb, hi, he⟩ ⟨c, hc, hi', he'⟩
    refine ⟨either b c, either_test hb hc,
      (union_subset_union hi hi').trans either_initial, ?_⟩
    refine (he.and he').mono fun T ⟨⟨gb, tb⟩, ⟨gc, tc⟩⟩ =>
      ⟨either_sub hb hc gb gc, fun z hz => ?_⟩
    by_cases hb : b (T, z) = 0
    · rw [either, hb, sub_zero, one_mul, sub_sub_cancel] at hz
      exact tc z hz
    · exact tb z hb
  · intro z hz
    obtain ⟨b, hb, hi, he⟩ := h z hz
    exact ⟨initial b, mem_nhdsWithin_of_mem_nhds
      (isOpen_interior.mem_nhds (hi rfl)), b, hb, Subset.rfl, he⟩

end Glue

@[expose] public section

/-- A later ordinary checkpoint on an orbit. We include the trivial
zero-time checkpoint even for non-regular launches. -/
def Checkpoint (S : System E) (s : Side) (z : E × E) (τ : ℝ) (w : E × E) :=
  0 ≤ τ ∧ ((τ = 0 ∧ w = z) ∨
    (τ ∈ (S.vf.orient s).times z ∧ w = (S.vf.orient s).flow τ z))

lemma Checkpoint.zero (S : System E) (s z) : Checkpoint S s z 0 z :=
  ⟨le_rfl, .inl ⟨rfl, rfl⟩⟩

abbrev material (S : System E) (s : Side) (b : ℝ × E × E → ℝ) (z : ℝ × E × E) :=
  fderiv ℝ b z (1, s.time 1 • S.field z.2)

end

variable {l : Filter ℝ} {target : ℝ → Set (E × E)}
variable {z w : E × E} {τ u : ℝ} {b : ℝ × E × E → ℝ}

open Glue in
lemma Sends.follow' (p : Checkpoint S s z τ w) (hl : ∀ᶠ t in l, τ ≤ t)
    (hb : IsTest S b) (gb : ∀ T, Subsolution S s b T)
    (high : ∀ᶠ x in 𝓝 (τ, w), b x = 1)
    (goal : ∀ T ≥ τ, ∀ y, b (T, y) ≠ 0 → y ∈ target T) :
    Sends S s {z} l target := by
  rcases p with ⟨hτ, (⟨rfl, rfl⟩ | ⟨hv, rfl⟩)⟩
  · refine ⟨b, hb, singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr ?_),
      hl.mono fun t ht => ⟨gb t, goal t ht⟩⟩
    exact (continuousAt_const.prodMk continuousAt_id).eventually high
  obtain ⟨c, r, d, hc, hi, hr, hd, gc, tc⟩ := Tube.through hτ hv high
  -- By the time the tube may shut down, the glued test is just b.
  have same (t) (ht : τ ≤ t) (y) : either b c (t, y) = b (t, y) := by
    by_cases h : c (t, y) = 0
    · rw [either, h, sub_zero, mul_one, sub_sub_cancel]
    · have he : b (t, y) = 1 := tc t (hr.le.trans ht) y h
      rw [either, he, sub_self, zero_mul, sub_zero]
  refine ⟨either b c, either_test hb hc,
    singleton_subset_iff.mpr (either_initial (.inr hi)), ?_⟩
  refine hl.mono fun T hT => ⟨?_, ?_⟩
  · intro t ht y
    rcases le_total t d with h | h
    · exact either_sub hb hc (gb d) gc t ⟨ht.1, h⟩ y
    · have he : either b c =ᶠ[𝓝 (t, y)] b :=
        (continuousAt_fst.eventually (lt_mem_nhds (hd.trans_le h))).mono
          fun w (hw : τ < w.1) => same w.1 hw.le w.2
      rw [he.fderiv_eq]
      exact gb T t ht y
  · intro y hy
    rw [same T hT] at hy
    exact goal T hT y hy

open Real
open Real renaming smoothTransition → χ
open Real.smoothTransition

/-- Glue a tube up to the checkpoint. The other test only needs to be
active a little before the checkpoint; we turn it on at that time. -/
lemma Sends.follow (p : Checkpoint S s z τ w) (hl : ∀ᶠ t in l, τ ≤ t)
    (hu : u < τ) (hb : IsTest S b)
    (active : ∀ z, u < z.1 → 0 ≤ material S s b z)
    (high : ∀ᶠ x in 𝓝 (τ, w), b x = 1)
    (goal : ∀ T ≥ τ, ∀ y, b (T, y) ≠ 0 → y ∈ target T) :
    Sends S s {z} l target := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (sub_pos.mpr hu)
  let f (t : ℝ) := χ ((t - u) / δ)
  let c (y : ℝ × E × E) := f y.1 * b y
  have hs : ContDiff ℝ 1 f := by unfold f; cd [@smoothTransition.contDiff 1]
  have hd y v : fderiv ℝ c y v = f y.1 * fderiv ℝ b y v + deriv f y.1 * v.1 * b y := by
    unfold c
    fd [hb.smooth, (hs.differentiable one_ne_zero y.1).hasDerivAt]
    vector
  have hm : Monotone f := fun _ _ h => smoothTransition.monotone (by gcongr)
  refine Sends.follow' (b := c) p hl ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ ?_
  · unfold c; cd [hs, hb.smooth]
  · intro y
    exact ⟨mul_nonneg (nonneg _) (hb.range y).1,
      (mul_le_of_le_one_left (hb.range y).1 (le_one _)).trans (hb.range y).2⟩
  · obtain ⟨B, hB⟩ := hb.bound
    refine ⟨B, fun t x p v => ?_⟩
    rw [hd, mul_zero, zero_mul, add_zero]
    exact (Glue.abs_mul_le (a := f t) ⟨nonneg _, le_one _⟩ _).trans (hB ..)
  · obtain ⟨κ, hκ, h⟩ := hb.tangent
    refine ⟨κ, hκ, fun t ht i x p hx w => ?_⟩
    rw [hd, h t ht i x p hx, mul_zero, mul_zero, zero_mul, zero_add]
  · intro T t _ y
    rw [hd, mul_one]
    refine add_nonneg ?_ (mul_nonneg hm.deriv_nonneg (hb.range _).1)
    rcases le_or_gt t u with ht | ht
    · rw [show f t = 0 from zero_of_nonpos (by est [ht, hδ]), zero_mul]
    · exact mul_nonneg (nonneg _) (active (t, y) ht)
  · have ht : ∀ᶠ y : ℝ × E × E in 𝓝 (τ, w), δ < y.1 - u :=
      (continuousAt_fst.sub continuousAt_const).eventually (lt_mem_nhds hδ')
    filter_upwards [high, ht] with y hy h
    unfold c
    rw [hy, mul_one]
    exact one_of_one_le ((one_le_div hδ).mpr h.le)
  · exact fun t ht y hy => goal t ht y (mul_ne_zero_iff.mp hy).2

/-! ## Two-cutoff gates -/

lemma cut_smooth : ContDiff ℝ 1 χ := @smoothTransition.contDiff 1
lemma cut_deriv_nonneg (x) : 0 ≤ deriv χ x := smoothTransition.monotone.deriv_nonneg

lemma cut_deriv_zero {x} (hx : x ≤ 0) : deriv χ x = 0 :=
  IsLocalMin.deriv_eq_zero
    (Eventually.of_forall fun y => (zero_of_nonpos hx).le.trans (nonneg y))

lemma cut_deriv_bound : ∃ C, ∀ x, deriv χ x ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (cut_smooth.continuous_deriv le_rfl).continuousOn
  refine ⟨max 0 C, fun x => ?_⟩
  rcases le_total x 0 with h | h
  · exact (cut_deriv_zero h).le.trans (le_max_left ..)
  rcases le_total x 1 with h' | h'
  · exact ((le_abs_self _).trans (hC x ⟨h, h'⟩)).trans (le_max_right ..)
  have hm : IsLocalMax χ x :=
    Eventually.of_forall fun y => (le_one y).trans (one_of_one_le h').ge
  exact hm.deriv_eq_zero.le.trans (le_max_left ..)

@[expose] public section

/-- Two cutoffs, with material derivative control (nonnegative for an exit
or beam gate, nonpositive for a cone gate to be used complemented). -/
structure Gate (S : System E) (s : Side) (u sign : ℝ) (f g : (ℝ × E × E) → ℝ) : Prop where
  cf : ContDiff ℝ 1 f
  cg : ContDiff ℝ 1 g
  position : ∀ z v, fderiv ℝ f z (0, 0, v) = 0
  bound : ∃ B, 0 ≤ B ∧ ∀ z, 0 ≤ g z → ∀ v, |fderiv ℝ g z (0, 0, v)| ≤ B * ‖v‖
  tangent : ∃ c, 0 < c ∧ ∀ z, 0 ≤ z.1 → 0 ≤ f z →
    ∀ i, ‖(S.pair i).Q z.2.1‖ ≤ c * (1 + z.1) →
      ∀ w, fderiv ℝ g z (0, 0, (S.pair i).Q.adjoint w) = 0
  direction : ∀ z, u < z.1 → 0 ≤ f z → 0 ≤ g z →
    (f z ≤ 1 → 0 ≤ sign * material S s f z) ∧
    (g z ≤ 1 → 0 ≤ sign * material S s g z)

end

namespace Gate

def val (f g : (ℝ × E × E) → ℝ) (z : ℝ × E × E) := χ (f z) * χ (g z)

variable {sign : ℝ} {f g : (ℝ × E × E) → ℝ} (h : Gate S s u sign f g)
include h

lemma deriv_val z v :
    fderiv ℝ (val f g) z v =
    χ (g z) * (deriv χ (f z) * fderiv ℝ f z v) +
    χ (f z) * (deriv χ (g z) * fderiv ℝ g z v) := by
  have d x := (cut_smooth.differentiable one_ne_zero x).hasDerivAt
  unfold val
  fd [d, h.cf, h.cg]
  vector

lemma test : IsTest S (val f g) where
  smooth := by unfold val; cd [h.cf, h.cg, cut_smooth]
  range _ := ⟨mul_nonneg (nonneg _) (nonneg _), (mul_le_of_le_one_left (nonneg _) (le_one _)).trans
    (le_one _)⟩
  bound := by
    obtain ⟨B, hB, b⟩ := h.bound
    obtain ⟨C, c⟩ := cut_deriv_bound
    refine ⟨C * B, fun t x p v => ?_⟩
    rw [h.deriv_val, h.position, mul_zero, mul_zero, zero_add, mul_assoc C]
    apply (Glue.abs_mul_le ⟨nonneg _, le_one _⟩ _).trans
    have hc := (cut_deriv_nonneg 0).trans (c 0)
    rw [abs_mul, abs_of_nonneg (cut_deriv_nonneg _)]
    rcases le_total (g (t, x, p)) 0 with hg | hg
    · rw [cut_deriv_zero hg, zero_mul]; positivity
    · exact mul_le_mul (c _) (b _ hg _) (abs_nonneg _) hc
  tangent := by
    obtain ⟨c, hc, hg⟩ := h.tangent
    refine ⟨c, hc, fun t ht i x p hx w => ?_⟩
    rw [h.deriv_val, h.position, mul_zero, mul_zero, zero_add]
    rcases le_total (f (t, x, p)) 0 with hf | hf
    · rw [zero_of_nonpos hf, zero_mul]
    · rw [hg _ ht hf i hx, mul_zero, mul_zero]

omit h in
lemma cut_sign {x v : ℝ} (hv : x ≤ 1 → 0 ≤ sign * v) :
    0 ≤ sign * (deriv χ x * v) := by
  rcases le_total x 1 with h | h
  · rw [mul_left_comm]
    exact mul_nonneg (cut_deriv_nonneg _) (hv h)
  · have hm : IsLocalMax χ x :=
      Eventually.of_forall fun y => (le_one y).trans (one_of_one_le h).ge
    rw [hm.deriv_eq_zero, zero_mul, mul_zero]

lemma mono (z) (hz : u < z.1) :
    0 ≤ sign * material S s (val f g) z := by
  rw [material, h.deriv_val]
  rcases le_total (f z) 0 with hf | hf
  · rw [zero_of_nonpos hf, cut_deriv_zero hf, zero_mul, mul_zero, zero_mul, zero_add, mul_zero]
  rcases le_total (g z) 0 with hg | hg
  · rw [zero_of_nonpos hg, cut_deriv_zero hg, zero_mul, zero_mul, mul_zero, zero_add, mul_zero]
  rw [mul_add, mul_left_comm sign, mul_left_comm sign (χ (f z))]
  obtain ⟨df, dg⟩ := h.direction z hz hf hg
  exact add_nonneg (mul_nonneg (nonneg _) (cut_sign df))
    (mul_nonneg (nonneg _) (cut_sign dg))

omit h
variable (p : Checkpoint S s z τ w) (hl : ∀ᶠ t in l, τ ≤ t) (hu : u < τ)
include p hl hu

/-- Send with a two-cutoff gate. -/
public theorem send (h : Gate S s u 1 f g) (hf : 1 < f (τ, w)) (hg : 1 < g (τ, w))
    (goal : ∀ t ≥ τ, ∀ y, 0 ≤ f (t, y) → 0 ≤ g (t, y) → y ∈ target t) :
    Sends S s {z} l target := by
  refine Sends.follow p hl hu h.test (fun z hz => by simpa only [one_mul] using h.mono z hz) ?_ ?_
  · filter_upwards [h.cf.continuous.continuousAt.eventually (le_mem_nhds hf),
      h.cg.continuous.continuousAt.eventually (le_mem_nhds hg)] with x hf hg
    rw [val, one_of_one_le hf, one_of_one_le hg, one_mul]
  · intro t ht y hy
    obtain ⟨hf, hg⟩ := mul_ne_zero_iff.mp hy
    exact goal t ht y (lt_of_not_ge fun h => hf (zero_of_nonpos h)).le
      (lt_of_not_ge fun h => hg (zero_of_nonpos h)).le

/-- Send with the complement of a two-cutoff gate. -/
public theorem send_compl (h : Gate S s u (-1) f g) (hf : f (τ, w) < 0)
    (goal : ∀ t ≥ τ, ∀ y, f (t, y) ≤ 1 ∨ g (t, y) ≤ 1 → y ∈ target t) :
    Sends S s {z} l target := by
  let c (y) := 1 - val f g y
  have hd y v : fderiv ℝ c y v = - fderiv ℝ (val f g) y v := by
    unfold c; rw [fderiv_const_sub]; rfl
  refine Sends.follow (b := c) p hl hu ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ ?_
  · exact contDiff_const.sub h.test.smooth
  · exact fun y => Glue.interval (h.test.range y)
  · simpa only [hd, abs_neg] using h.test.bound
  · simpa only [hd, neg_eq_zero] using h.test.tangent
  · intro y hy
    rw [material, hd, ← neg_one_mul]
    exact h.mono y hy
  · filter_upwards [h.cf.continuous.continuousAt.eventually (gt_mem_nhds hf)] with y hy
    unfold c
    rw [val, zero_of_nonpos hy.le, zero_mul, sub_zero]
  · intro t ht y hy
    refine goal t ht y ?_
    by_contra! both
    apply hy
    unfold c
    rw [val, one_of_one_le both.1.le, one_of_one_le both.2.le, one_mul, sub_self]

end Gate

/-! ## Smooth elapsed time

A strictly positive smooth clock, moving at rate one for `t > start`. -/

@[expose] public section

structure Clock where
  L : ℝ → ℝ
  pos : ∀ t, 0 < L t
  smooth : ContDiff ℝ 1 L
  start : ℝ
  rate : ∀ t > start, HasDerivAt L 1 t
  grows : ∃ d > (0 : ℝ), ∀ t ≥ (0 : ℝ), d * (1 + t) ≤ L t

end

public lemma Clock.exists (u : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ C : Clock, C.start < u ∧ ∀ t ≥ u, C.L t = a + (t - u) := by
  let d := a / 3
  have hd : 0 < d := by est +zeta [ha]
  have e : 3 * d = a := by est +zeta
  let L (t) := d + χ ((t - u + 2 * d) / d) * (t - u + 2 * d)
  have low t : d ≤ L t := by
    rcases le_total (t - u + 2 * d) 0 with h | h
    · unfold L; rw [zero_of_nonpos (by est [h, hd]), zero_mul, add_zero]
    · exact le_add_of_nonneg_right (mul_nonneg (nonneg _) h)
  have hi t (ht : u - d ≤ t) : L t = a + (t - u) := by
    unfold L; rw [one_of_one_le (by est [ht, hd])]; est [e]
  refine ⟨⟨L, fun t => hd.trans_le (low t), ?_, u - d, ?_, ?_⟩, sub_lt_self _ hd,
    fun t ht => hi t ((sub_lt_self _ hd).le.trans ht)⟩
  · unfold L; cd [cut_smooth]
  · intro t ht
    have : HasDerivAt (fun x => a + (x - u)) 1 t := by cd
    exact this.congr_of_eventuallyEq (mem_of_superset (Ici_mem_nhds ht) hi)
  · refine ⟨min 1 (d / (1 + |u|)), by est [hd], fun t ht => ?_⟩
    rcases le_total t u with h|h
    · est [low t, h, ht, hd]
    · rw [hi t (by est [h, hd])]
      est [h, e, hd]

/-! ## Force cost and reserve -/

@[expose] public section

def Tangent (S : System E) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c r : ℝ) (x : E) (A : E →L[ℝ] F) :=
  ∀ i, ‖(S.pair i).Q x‖ ≤ c * r → ∀ w, A ((S.pair i).Q.adjoint w) = 0

/-- Reserve. Pay in advance for the possible effect of far forces. -/
structure Reserve (S : System E) (c : ℝ) where
  fee : ℝ → ℝ
  nonneg {r} : 0 < r → 0 ≤ fee r
  smooth {r} : 0 < r → ContDiffAt ℝ 1 fee r
  tail : Tendsto fee atTop (𝓝 0)
  loss : ℝ → ℝ
  pay {r} : 0 < r → HasDerivAt fee (-loss r) r
  loss_nonneg {r} : 0 < r → 0 ≤ loss r
  force {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →L[ℝ] F}
    {r : ℝ} (hr : 0 < r) {x} (h : Tangent S c r x A) :
    ‖A (S.force x)‖ ≤ ‖A‖ * loss r

end

public lemma System.reserve (S : System E) {c : ℝ} (hc : 0 < c) : Nonempty (Reserve S c) := by
  let k i := |(S.pair i).c| * c ^ (-(S.pair i).alpha - 1)
  have hk i : 0 ≤ k i := by unfold k; positivity
  let f i (r : ℝ) := k i * r ^ (-(S.pair i).alpha)
  let g i (r : ℝ) := k i * ((S.pair i).alpha * r ^ (-(S.pair i).alpha - 1))
  have hg i r (hr : 0 < r) : 0 ≤ g i r :=
    mul_nonneg (hk _) (mul_nonneg (S.pair i).alpha_pos.le (rpow_nonneg hr.le _))
  refine ⟨⟨fun r => ∑ i, f i r, ?_, ?_, ?_, fun r => ∑ i, g i r, ?_,
    fun hr => Finset.sum_nonneg fun i _ => hg i _ hr, ?_⟩⟩
  · intro r hr
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hk _) (rpow_nonneg hr.le _)
  · intro r hr
    exact ContDiffAt.sum fun _ _ =>
      contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hr.ne')
  · have ht i : Tendsto (f i) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (S.pair i).alpha_pos).const_mul (k i)
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => ht i)
  · intro r hr
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ => ?_
    unfold g
    rw [← mul_neg, ← neg_mul]
    exact (hasDerivAt_rpow_const (.inl hr.ne')).const_mul _
  · intro F _ _ A r hr x h
    rw [System.force, map_sum, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    let P := S.pair i
    rcases le_total ‖P.Q x‖ (c * r) with hi | hi
    · rw [Pair.force, map_smul, h i hi, smul_zero, norm_zero]
      exact mul_nonneg (norm_nonneg _) (hg i r hr)
    apply (A.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have ha := P.alpha_pos.le
    rw [Pair.norm_force]
    have hh := rpow_le_rpow_of_nonpos (mul_pos hc hr) hi
      (sub_nonpos.mpr ((neg_nonpos.mpr ha).trans zero_le_one))
    refine (mul_le_mul_of_nonneg_left hh (mul_nonneg ha (abs_nonneg P.c))).trans ?_
    rw [mul_rpow hc.le hr.le]
    unfold g k P
    exact le_of_eq (by vector)

end OAI.MathematicalPhysics.NewtonianGravity.Five
