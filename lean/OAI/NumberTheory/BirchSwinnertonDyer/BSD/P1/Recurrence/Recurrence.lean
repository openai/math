module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Recurrence

open Filter
open scoped Topology

variable {E G : Type*} [NormedAddCommGroup E]

/-- The orbit returns near each of its points with bounded gaps. -/
@[expose] def Recurrent (z : ℝ → E) : Prop :=
  ∀ u ε : ℝ, 0 < ε → ∃ L > (0 : ℝ), ∀ a : ℝ,
    ∃ t ∈ Set.Icc a (a + L), ‖z t - z u‖ < ε

lemma Recurrent.of_compact_group
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (φ : ℝ → H) (hφ : ∀ x y, φ (x + y) = φ x * φ y)
    (v : H → E) (hv : Continuous v) :
    Recurrent (fun t => v (φ t)) := by
  intro u ε hε
  let U (i : ℝ) := {x | ‖v (x / φ i * φ u) - v (φ u)‖ < ε}
  have ho (i : ℝ) : IsOpen (U i) := isOpen_lt (by fun_prop) continuous_const
  have hc : closure (Set.range φ) ⊆ ⋃ i, U i := by
    intro x hx
    let S := {y | ‖v (x / y * φ u) - v (φ u)‖ < ε}
    have hs : IsOpen S := isOpen_lt (by fun_prop) continuous_const
    obtain ⟨_,hy,i,rfl⟩ := mem_closure_iff.mp hx S hs (by simpa [S])
    exact Set.mem_iUnion.mpr ⟨i,hy⟩
  obtain ⟨s,hs⟩ := isClosed_closure.isCompact.elim_finite_subcover U ho hc
  obtain ⟨B,hB⟩ := s.finite_toSet.bddAbove
  obtain ⟨C,hC⟩ := s.finite_toSet.bddBelow
  refine ⟨max 1 (B-C), lt_of_lt_of_le zero_lt_one (le_max_left ..), fun a ↦ ?_⟩
  let b := a + B - u
  obtain ⟨i,hi,hbi⟩ := Set.mem_iUnion₂.mp (hs (subset_closure ⟨b,rfl⟩))
  refine ⟨b-i+u, ⟨by dsimp [b]; linarith [hB hi], ?_⟩, ?_⟩
  · dsimp [b]; linarith [hC hi, le_max_right 1 (B-C)]
  · dsimp only
    rw [hφ, show φ (b-i) = φ b / φ i by rw [eq_div_iff_mul_eq', ← hφ, sub_add_cancel]]
    exact hbi

lemma Recurrent.of_approx {z : ℝ → E}
    (ha : ∀ ε > (0 : ℝ), ∃ w, Recurrent w ∧ ∀ t, ‖z t - w t‖ < ε) : Recurrent z := by
  intro u ε hε
  have h : 0 < ε / 3 := by positivity
  obtain ⟨w,hw,ha⟩ := ha _ h
  obtain ⟨L,hL,h⟩ := hw u _ h
  refine ⟨L,hL,fun a ↦ ?_⟩
  obtain ⟨t,ht,h⟩ := h a
  refine ⟨t,ht,?_⟩
  linarith [ha t, ha u, norm_sub_rev (z u) (w u),
    norm_sub_le_norm_sub_add_norm_sub (z t) (w t) (z u),
    norm_sub_le_norm_sub_add_norm_sub (w t) (w u) (z u)]

open Set (Ici)
open MeasureTheory
open scoped NNReal

/-- Weight with divergent reciprocal integral. -/
structure Weight (W : ℝ → ℝ) : Prop where
  lower : ∀ t ≥ 1, 1 ≤ W t
  mono : MonotoneOn W (Ici 1)
  diverges : Tendsto (fun u : ℝ ↦ ∫ t in (1:ℝ)..u, 1 / W t) atTop atTop

lemma Weight.harmonic : Weight (fun t ↦ t) := by
  refine ⟨fun _ h ↦ h, monotone_id.monotoneOn _, Real.tendsto_log_atTop.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [integral_one_div_of_pos zero_lt_one hx, div_one]

variable {W : ℝ → ℝ}

private lemma Weight.pos (h : Weight W) {t} (ht : 1 ≤ t) : 0 < W t :=
  lt_of_lt_of_le zero_lt_one (h.lower _ ht)

private lemma Weight.invAnti (h : Weight W) :
    AntitoneOn (fun t ↦ 1 / W t) (Ici 1) :=
  fun _ hs _ ht hst ↦ one_div_le_one_div_of_le (h.pos hs) (h.mono hs ht hst)

private lemma Weight.integrable (h : Weight W) {a b} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun t ↦ 1 / W t) volume a b :=
  (h.invAnti.mono (fun _ hx ↦ (le_min ha hb).trans hx.1)).intervalIntegrable

open Finset

/-- Reciprocal sum divergence along any such return sequence. -/
private lemma Weight.grid (h : Weight W) {Δ D : ℝ} (hΔ : 0 < Δ)
    (x : ℕ → ℝ) (hl : ∀ i, 1 ≤ x i)
    (hlo : ∀ i, Δ ≤ x (i+1) - x i) (hhi : ∀ i, x (i+1) - x i ≤ D) (c : ℝ) :
    ∃ n : ℕ, c ≤ ∑ i ∈ range n, 1 / W (x i) := by
  let I t := ∫ z in (1:ℝ)..t, 1 / W z
  have hD := hΔ.trans_le ((hlo 0).trans (hhi 0))
  have hx : Tendsto x atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const hΔ)
    intro i
    induction i with
    | zero => simpa using zero_le_one.trans (hl 0)
    | succ i ih => rw [Nat.cast_succ]; linarith [hlo i]
  obtain ⟨n,hn⟩ := ((h.diverges.comp hx).eventually
    (eventually_ge_atTop (D*c+I (x 0)))).exists
  change _ ≤ I (x n) at hn
  refine ⟨n, (mul_le_mul_iff_right₀ hD).mp ((le_sub_iff_add_le.mpr hn).trans ?_)⟩
  rw [← Finset.sum_range_sub (fun i ↦ I (x i)), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hd := h.integrable (hl i) (hl (i+1))
  dsimp only [I]
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.integrable le_rfl (hl i)) hd,
    add_sub_cancel_left]
  have hh : x i ≤ x (i+1) := by linarith [hlo i]
  refine (intervalIntegral.integral_mono_on (g := fun _ ↦ 1 / W (x i)) hh hd
    intervalIntegrable_const (fun _ ht ↦ h.invAnti (hl i) ((hl i).trans ht.1) ht.1)).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hhi i) (one_div_pos.mpr (h.pos (hl i))).le

/-- Accumulate any amount of amplitude (up to a bounded overshoot) with
separated good times, using reciprocal sum divergence. -/
private lemma accumulate (P : ℝ → Prop) (hP : ∃ L > (0 : ℝ), ∀ a : ℝ,
    ∃ t ∈ Set.Icc a (a + L), P t)
    (Δ R : ℝ) (hΔ : 0 < Δ) (hR : 1 ≤ R) (hw : Weight W) (b : ℝ → ℝ)
    (hb : ∀ t, R ≤ t → 1 / W t ≤ b t ∧ b t ≤ 2)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ s : Finset ℝ, (∀ t ∈ s, R ≤ t ∧ P t) ∧
      (s : Set ℝ).Pairwise (fun x y => Δ ≤ |x - y|) ∧
      (∑ t ∈ s, b t) ∈ Set.Icc c (c+2) := by
  obtain ⟨L,hL,hP⟩ := hP
  choose g hg hp using hP
  let t := Nat.rec (motive := fun _ => ℝ) (g R) (fun _ x => g (x + Δ))
  have lo (i) : t i + Δ ≤ t (i+1) := (hg _).1
  have hi (i) : t (i+1) ≤ t i + Δ + L := (hg _).2
  have hm : StrictMono t :=
    strictMono_nat_of_lt_succ fun i => (lt_add_of_pos_right _ hΔ).trans_le (lo i)
  have hr (i) : R ≤ t i := (hg R).1.trans (hm.monotone (Nat.zero_le i))
  have he : ∃ n : ℕ, c ≤ ∑ i ∈ range n, b (t i) := by
    obtain ⟨n, hn⟩ := hw.grid (D := Δ+L) hΔ t (fun i => hR.trans (hr i))
      (fun i => by linarith [lo i]) (fun i => by linarith [hi i]) c
    exact ⟨n, hn.trans (sum_le_sum (fun i _ ↦ (hb _ (hr i)).1))⟩
  obtain ⟨n,hn,hmin⟩ := Nat.findX he
  refine ⟨(range n).image t, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine ⟨hr i, ?_⟩
    cases i with
    | zero => exact hp R
    | succ i => exact hp (t i + Δ)
  · intro x hx y hy hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have gap {k l : ℕ} (h : k < l) : t k + Δ ≤ t l :=
      (lo k).trans (hm.monotone h)
    rcases lt_or_gt_of_ne (ne_of_apply_ne t hne) with h | h
    · exact le_trans (by linarith only [gap h]) (neg_le_abs (t i - t j))
    · exact le_trans (by linarith only [gap h]) (le_abs_self (t i - t j))
  · rw [sum_image hm.injective.injOn]
    refine ⟨hn, ?_⟩
    cases n with
    | zero => simp; linarith
    | succ n =>
      rw [sum_range_succ]
      exact add_le_add (le_of_not_ge (hmin n (Nat.lt_succ_self n))) (hb _ (hr n)).2

variable [NormedSpace ℝ E]

variable {Δ T : ℝ} {b : ℝ → ℝ} {z : ℝ → G → E} {e : ℝ → G → ℝ}

/-- Approximation property with linear cost bound and controlled error,
at any scale and return tolerance δ and arbitrarily late times, even if the perturbations
are chosen afterwards. -/
private def Collect (Δ : ℝ) (b : ℝ → ℝ) (z : ℝ → G → E) (e : ℝ → G → ℝ) (Y : E) : Prop :=
  ∃ c n d : ℝ, ∀ A a δ : ℝ, 0 ≤ a → 0 < δ →
    ∃ (s : Finset ℝ) (g : ℝ → G), (∀ t ∈ s, A ≤ t) ∧
      (s : Set ℝ).Pairwise (fun x y => Δ ≤ |x - y|) ∧
      (∑ t ∈ s, b t) ≤ a * c + 2*n ∧
      ∀ f : ℝ → E, (∀ t ∈ s, ‖f t - z t (g t)‖ ≤ e t (g t)) →
        ‖(∑ t ∈ s, b t • f t) - a • Y‖ ≤ 2*δ*(a*c + 2*n) + d

private lemma Collect.add (hΔ : 0 < Δ)
    {Y X : E} (hY : Collect Δ b z e Y) (hX : Collect Δ b z e X) :
    Collect Δ b z e (Y+X) := by
  obtain ⟨c,n,d,hY⟩ := hY
  obtain ⟨c',n',d',hX⟩ := hX
  refine ⟨c+c', n+n', d+d', fun A a δ ha hδ ↦ ?_⟩
  obtain ⟨s,g,hs,ps,cs,es⟩ := hY A a δ ha hδ
  obtain ⟨B,hB⟩ := s.finite_toSet.bddAbove
  obtain ⟨t,f,ht,pt,ct,et⟩ := hX (max A (B+Δ)) a δ ha hδ
  have hgap (x) (hx : x ∈ s) (y) (hy : y ∈ t) : x + Δ ≤ y :=
    (add_le_add (hB hx) le_rfl).trans ((le_max_right ..).trans (ht y hy))
  have hd : Disjoint s t := disjoint_left.mpr fun {x} hx hy ↦ by linarith [hgap x hx x hy]
  let g' x := if x ∈ s then g x else f x
  refine ⟨s ∪ t, g', ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (mem_union.mp hx).elim (hs x) (fun h ↦ (le_max_left ..).trans (ht x h))
  · rw [coe_union, Set.pairwise_union]
    refine ⟨ps, pt, fun x hx y hy _ ↦ ?_⟩
    have : Δ ≤ |y - x| :=
      (show Δ ≤ y - x by linarith [hgap x hx y hy]).trans (le_abs_self _)
    exact ⟨by rwa [abs_sub_comm], this⟩
  · rw [sum_union hd]
    exact (add_le_add cs ct).trans (by apply le_of_eq; ring)
  · intro F hF
    rw [sum_union hd, smul_add, add_sub_add_comm]
    refine (norm_add_le ..).trans
      ((add_le_add (es F ?_) (et F ?_)).trans (by apply le_of_eq; ring))
    · intro x hx
      simpa [g', hx] using hF x (mem_union_left _ hx)
    · intro x hx
      simpa [g', disjoint_right.mp hd hx] using hF x (mem_union_right _ hx)

private lemma Collect.smul (r : ℝ≥0) {Y : E} (hY : Collect Δ b z e Y) :
    Collect Δ b z e (r • Y) := by
  obtain ⟨c,n,d,hY⟩ := hY
  refine ⟨r*c,n,d, fun A a δ ha hδ ↦ ?_⟩
  rw [NNReal.smul_def, smul_smul, ← mul_assoc a]
  exact hY A (a*r) δ (mul_nonneg ha r.coe_nonneg) hδ

private lemma collect_orbit (hΔ : 0 < Δ) (hw : Weight W)
    (hb : ∀ t, T ≤ t → 1 ≤ W t * b t ∧ W t * b t ≤ 2)
    (u : ℝ) (g : G) (hz : Recurrent (fun t ↦ z t g))
    (he : Tendsto (fun t ↦ e t g) atTop (𝓝 0)) :
    Collect Δ b z e (z u g) := by
  refine ⟨1, 1, 2 * ‖z u g‖, fun A a δ ha hδ ↦ ?_⟩
  have hev : ∀ᶠ t in atTop, 1 ≤ t ∧ A ≤ t ∧ T ≤ t ∧ e t g ≤ δ :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and (he.eventually (ge_mem_nhds hδ))))
  obtain ⟨R,hR⟩ := eventually_atTop.mp hev
  have hb' (t) (ht : R ≤ t) : 1 / W t ≤ b t ∧ b t ≤ 2 := by
    obtain ⟨hl,hu⟩ := hb t (hR t ht).2.2.1
    have ht' := (hR t ht).1
    refine ⟨(div_le_iff₀' (hw.pos ht')).mpr hl,
      le_of_mul_le_mul_left (hu.trans ?_) (hw.pos ht')⟩
    linarith [hw.lower t ht']
  rw [mul_one, mul_one]
  obtain ⟨s,hs,ps,cs⟩ := accumulate (fun t ↦ ‖z t g - z u g‖ < δ)
    (hz u _ hδ) Δ R hΔ (hR R le_rfl).1 hw b hb' a ha
  refine ⟨s, fun _ ↦ g, fun t ht ↦ (hR t (hs t ht).1).2.1,
    ps, cs.2, fun f hf ↦ ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((∑ t ∈ s, b t) • z u g) _).trans
    (add_le_add ?_ ?_)
  · rw [sum_smul, ← sum_sub_distrib]
    rw [mul_comm (2*δ)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right cs.2 (by positivity))
    rw [sum_mul]
    refine norm_sum_le_of_le s (fun t ht ↦ ?_)
    obtain ⟨htr,ht'⟩ := hs t ht
    have hn : 0 ≤ b t :=
      (one_div_pos.mpr (hw.pos (hR t htr).1)).le.trans (hb' t htr).1
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hn]
    refine mul_le_mul_of_nonneg_left ?_ hn
    exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
      ((add_le_add ((hf t ht).trans (hR t htr).2.2.2) ht'.le).trans (two_mul δ).symm.le)
  · rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact abs_le.mpr ⟨by linarith [cs.1], by linarith [cs.2]⟩

private lemma scale
    (q : E → ℝ) (hq : Continuous q)
    (hqs : ∀ (a : ℝ) x, q (a • x) = a ^ 2 * q x)
    (X Y : E) (C c n d : ℝ)
    (h : ∀ a : ℝ, 0 < a →
      ∃ y, ‖y - a • Y‖ ≤ 2*a⁻¹*(a*c + 2*n) + d ∧
        -C * (1 + 2*(a*c + 2*n)) ≤ q (X+y)) :
    0 ≤ q Y := by
  choose! y hy hy' using h
  -- Blow up the amplitude by a; the cost bound is linear, whereas q is quadratic.
  have hi : Tendsto (fun a : ℝ ↦ a⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have ty : Tendsto (fun a ↦ a⁻¹ • y a) atTop (𝓝 Y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have td : Tendsto (fun a : ℝ ↦ a⁻¹ * (2*(c + a⁻¹*(2*n)) + d)) atTop (𝓝 0) := by
      simpa using hi.mul ((((hi.mul_const (2*n)).const_add c).const_mul 2).add_const d)
    refine squeeze_zero' (.of_forall (fun _ ↦ norm_nonneg _)) ?_ td
    filter_upwards [eventually_gt_atTop 0] with a ha
    rw [← inv_smul_smul₀ ha.ne' Y, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((hy a ha).trans (by apply le_of_eq; field_simp)) (by positivity)
  have tl : Tendsto (fun a : ℝ ↦ -C * (a⁻¹ * (a⁻¹ + 2*(c + a⁻¹*(2*n))))) atTop (𝓝 0) := by
    simpa using ((hi.mul (hi.add (((hi.mul_const (2*n)).const_add c).const_mul 2))).const_mul (-C))
  have tr : Tendsto (fun a : ℝ ↦ q (a⁻¹ • X + a⁻¹ • y a)) atTop (𝓝 (q Y)) := by
    apply (hq.tendsto Y).comp
    simpa using ((hi.smul_const X).add ty)
  refine le_of_tendsto_of_tendsto tl tr ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [← smul_add, hqs]
  exact le_trans (by apply le_of_eq; field_simp)
    (mul_le_mul_of_nonneg_left (hy' a ha) (sq_nonneg _))

/-- Positivity by recurrence: approximate and possibly negative lower bounds
on q for separated times imply genuine positivity on the closed cone.
Only continuity and homogeneity of the quadratic form are needed. The
error bound on perturbations may depend on the label. -/
theorem positive
    (q : E → ℝ) (hq : Continuous q)
    (hqs : ∀ (a : ℝ) x, q (a • x) = a ^ 2 * q x)
    (hz : ∀ g, Recurrent (fun t ↦ z t g))
    (he : ∀ g, Tendsto (fun t ↦ e t g) atTop (𝓝 0))
    (hΔ : 0 < Δ) (hw : Weight W)
    (hb : ∀ t, T ≤ t → 1 ≤ W t * b t ∧ W t * b t ≤ 2)
    (X : E) {C : ℝ} (hC : 0 ≤ C)
    (hl : ∀ s : Finset ℝ, (∀ t ∈ s, T ≤ t) →
      (s : Set ℝ).Pairwise (fun x y => Δ ≤ |x - y|) → ∀ g : ℝ → G,
      ∃ f : ℝ → E, (∀ t ∈ s, ‖f t - z t (g t)‖ ≤ e t (g t)) ∧
        -C * (1 + ∑ t ∈ s, W t * b t ^ 2) ≤ q (X + ∑ t ∈ s, b t • f t)) :
    closure (Submodule.span ℝ≥0 (Set.range (Function.uncurry z)) : Set E) ⊆
      {Y | 0 ≤ q Y} := by
  refine closure_minimal ?_ (isClosed_le continuous_const hq)
  intro Y hY
  change Y ∈ Submodule.span ℝ≥0 _ at hY
  change 0 ≤ q Y
  cases isEmpty_or_nonempty G
  · have : Y = 0 := by simpa [Set.range_eq_empty] using hY
    subst Y
    exact le_of_eq (by simpa using (hqs 0 0).symm)
  have hc : Collect Δ b z e Y := by
    induction hY using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨⟨u,g⟩,rfl⟩ := h
      exact collect_orbit hΔ hw hb u g (hz g) (he g)
    | zero =>
      exact ⟨0,0,0, fun _ _ _ _ _ ↦ ⟨∅, fun _ ↦ Classical.ofNonempty, by simp⟩⟩
    | add _ _ _ _ ih ih' => exact Collect.add hΔ ih ih'
    | smul r _ _ ih => exact ih.smul r
  obtain ⟨c,n,d,h⟩ := hc
  refine scale q hq hqs X Y C c n d (fun a ha ↦ ?_)
  obtain ⟨s,g,hA,hp,hc',hd⟩ := h (max 1 T) a a⁻¹ ha.le (by positivity)
  have ht t ht := (le_max_right ..).trans (hA t ht)
  obtain ⟨f,hf,hf'⟩ := hl s ht hp g
  refine ⟨_, hd f hf, le_trans ?_ hf'⟩
  refine mul_le_mul_of_nonpos_left (add_le_add le_rfl ?_) (neg_nonpos.mpr hC)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc' (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun t hts ↦ ?_
  obtain ⟨hb₁,hb₂⟩ := hb t (ht t hts)
  have hw' := hw.pos ((le_max_left ..).trans (hA t hts))
  have hb' : 0 ≤ b t := le_of_mul_le_mul_left (by simpa using zero_le_one.trans hb₁) hw'
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb₂ hb'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Recurrence
