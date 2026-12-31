module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Strong
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame

/-!
# Mixed differences under smooth maps

Here we prove stability of `CubePoly` bounds (all differences polynomial,
including mixed) under postcomposition with smooth maps in the regime where
the order-zero data (center) are bounded with values in a fixed compact.
Locally this applies with a smoothly prescribed center.

Two applications of first differences. Replace a smooth function by a
smooth CLM-valued secant on pairs of points; then taking a first difference
just means applying the secant to an input difference. We do this once for
one axis (`Edge.post`), then again to bound the difference in the other axis
of that expression. Also, though postcomposition requires order zero
(rather than mere polynomial) bounds on the values themselves, we can
recover these on all corners from the center bound since `δ` is negligible.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Set
open scoped Accelerate FastAdditive

variable {E V W ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {K : Scale} {δ : ℋ ℝ} {U : Set E}

section
variable {f : ℋ (E → V)} {g : ℋ (E → W)}

theorem Poly.congr {g : ℋ (E → V)} (hf : Poly K U f) (ho : IsOpen U)
    (he : Ev (U.EqOn f g)) : Poly K U g :=
  (hf.choose_spec.congr ho he).poly

theorem Poly.prod (hf : Poly K U f) (hg : Poly K U g) :
    Poly K U (fun x => (f x, g x)) :=
  let ⟨_, hf⟩ := hf
  let ⟨_, hg⟩ := hg
  ((hf.inc (le_max_left ..)).prodMk (hg.inc (le_max_right ..))).poly

theorem Poly.eval {g : ℋ (E → V →L[ℝ] W)} (hg : Poly K U g) (hf : Poly K U f) :
    Poly K U (fun x => g x (f x)) := by
  obtain ⟨a, hg⟩ := hg
  obtain ⟨b, hf⟩ := hf
  exact ⟨a+b, .of_tame fun _ hx => (hg.tame hx).eval (hf.tame hx)⟩

theorem Bound.post [FiniteDimensional ℝ V] {c : ℝ} (hf : Bound K U c 0 f)
    {g : V → W} {S : Set V} (hg : COn ⊤ g S) (hc : IsCompact S) (hm : Ev (MapsTo f U S)) :
    Bound K U c 0 (fun x => g (f x)) :=
  .of_tame fun _ hx =>
    (hf.tame hx).post hg (.of_compact hc ((hm.and hx).mono fun h => h.1 h.2))

end

/-- Polynomial bounds on differences along one axis. -/
def Edge (K : Scale) (δ : ℋ ℝ) (U : Set E) (f : ℋ (Slot → E → V)) : Prop :=
  ∀ i, Poly K U (Cube.diff1 δ f i)

namespace Edge
variable {f : ℋ (Slot → E → V)}

theorem tiny (h : Edge K δ U f) (hs : IsStep K δ) (i) :
    Tiny K U (fun x => f i x - f none x) := by
  cases i with
  | none => simpa using (Tiny.zero (K := K) (U := U) (V := V))
  | some i =>
    obtain ⟨b, hb⟩ := h i
    intro a
    have ht := ((Bound.const (hs.negl (a-b))).smul hb).inc (sub_add_cancel ..).le
    have e : Ev ((fun x => δ • Cube.diff1 δ f i x) = fun x => f i x - f none x) :=
      hs.positive.mono fun h => funext fun x => smul_inv_smul₀ h.ne' _
    exact .of_tame fun _ hx => (ht.tame hx).congr (e.mono fun h => EventuallyEq.of_eq h.symm)

theorem corner (h : Edge K δ U f) (hs : IsStep K δ) (i) : Poly K U (f i) := by
  have hp : Poly K U (f none) := h none
  simpa only [sub_add_cancel] using (h.tiny hs i).poly.add hp

theorem prod {g : ℋ (Slot → E → W)} (hf : Edge K δ U f) (hg : Edge K δ U g) :
    Edge K δ U (fun i x => (f i x, g i x)) := by
  intro i
  have h := (hf i).prod (hg i)
  cases i <;> exact h

theorem congr {g : ℋ (Slot → E → V)} (hf : Edge K δ U f) (ho : IsOpen U)
    (he : ∀ i, Ev (U.EqOn (f i) (g i))) : Edge K δ U g := by
  intro i
  apply (hf i).congr ho
  cases i with
  | none => exact he none
  | some i => exact ((he i).and (he none)).mono fun h _ hx =>
      congrArg (δ⁻¹ • ·) (congrArg₂ (· - ·) (h.1 hx) (h.2 hx))

theorem eval {g : ℋ (Slot → E → V →L[ℝ] W)} (hg : Edge K δ U g) (hf : Edge K δ U f)
    (hs : IsStep K δ) (ho : IsOpen U) :
    Edge K δ U (fun i x => g i x (f i x)) := by
  rintro (_ | i)
  · exact (hg.corner hs _).eval (hf.corner hs _)
  · apply (((hg i).eval (hf.corner hs i)).add ((hg.corner hs none).eval (hf i))).congr ho
    evt []; intro x _
    simp [Cube.diff1, ← smul_add]

end Edge

private def sec (g : V → W) (p : V × V) : V →L[ℝ] W :=
  slopeMap g (p.1, p.2 - p.1)

private theorem seg {S : Set V} (hv : Convex ℝ S) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) : x + t • (y - x) ∈ S := by
  rw [uIcc_of_le zero_le_one] at ht
  exact hv.add_smul_sub_mem hx hy ht

private theorem sec_c [CompleteSpace W] {g : V → W} {S : Set V} (hg : COn ⊤ g S)
    (hv : Convex ℝ S) : COn ⊤ (sec g) (S ×ˢ S) := by
  intro p hp
  have h : CAt ⊤ (fun x : V × V => (x.1, x.2 - x.1)) p :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_fst)
  refine CAt.chain (g := slopeMap g) ?_ h
  apply contDiffAt_slopeMap
  intro t ht
  simpa using hg _ (seg hv hp.1 hp.2 ht)

private theorem sec_apply [CompleteSpace W] {g : V → W} {S : Set V} (hg : COn ⊤ g S)
    (hv : Convex ℝ S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (c : ℝ) :
    sec g (x, y) (c • (y-x)) = c • (g y - g x) := by
  rw [map_smul, sec, slopeMap_apply, add_sub_cancel]
  exact fun t ht => (hg _ (seg hv hx hy ht)).lower le_top

/-- Postcomposition along one axis; no step size assumption. -/
theorem Edge.post [FiniteDimensional ℝ V] [CompleteSpace W]
    {f : ℋ (Slot → E → V)} {g : V → W} {S : Set V}
    (hf : Edge K δ U f) (hb : ∀ i : Slot, Bound K U 1 0 (f i))
    (hg : COn ⊤ g S) (hc : IsCompact S) (hv : Convex ℝ S)
    (hm : ∀ i, Ev (MapsTo (f i) U S)) (ho : IsOpen U) :
    Edge K δ U (fun i x => g (f i x)) := by
  rintro (_ | i)
  · exact ((hb none).post hg hc (hm none)).poly
  · have hb := ((hb none).prodMk (hb i)).post (sec_c hg hv) (hc.prod hc)
      (((hm none).and (hm i)).mono fun h _ hx => ⟨h.1 hx, h.2 hx⟩)
    apply (hb.poly.eval (hf i)).congr ho
    evt [hm none, hm i] with h k
    exact fun _ hx => sec_apply hg hv (h hx) (k hx) _

theorem Cube.diff_flip {V : Type*} [AddCommGroup V] [Module ℝ V]
    (δ : ℝ) (f : Cube V) (i j : Slot) :
    diff δ (fun i j => f j i) i j = diff δ f j i := by
  cases i <;> cases j
  · rfl
  · rfl
  · rfl
  · simp only [diff, diff1, ← smul_sub]
    rw [sub_sub_sub_comm]

namespace CubePoly

variable {f : ℋ (Cube (E → V))}

theorem flip (hf : CubePoly K δ U f) : CubePoly K δ U (fun i j => f j i) := by
  intro i j
  simp only [Cube.diff_flip]
  exact hf j i

theorem diff_edge (hf : CubePoly K δ U f) (j) :
    Edge K δ U (fun i => Cube.diff1 δ (f i) j) := fun i => hf i j

theorem row (hf : CubePoly K δ U f) (hs : IsStep K δ) (i) : Edge K δ U (f i) :=
  fun j => (hf.diff_edge j).corner hs i

theorem col (hf : CubePoly K δ U f) (hs : IsStep K δ) (j) :
    Edge K δ U (fun i => f i j) :=
  hf.flip.row hs j

theorem tiny (hf : CubePoly K δ U f) (hs : IsStep K δ) (i j) :
    Tiny K U (fun x => f i j x - f none none x) := by
  simpa only [sub_add_sub_cancel] using
    ((hf.row hs i).tiny hs j).add ((hf.col hs none).tiny hs i)

theorem bound (hf : CubePoly K δ U f) (hs : IsStep K δ)
    {c a : ℝ} (hb : Bound K U c a (f none none)) (i j) :
    Bound K U c a (f i j) := by
  simpa only [sub_add_cancel] using (hf.tiny hs i j).bound.add hb

theorem post [FiniteDimensional ℝ V] [CompleteSpace W]
    {g : V → W} {S : Set V}
    (hf : CubePoly K δ U f) (hs : IsStep K δ) (hb : Bound K U 1 0 (f none none))
    (hg : COn ⊤ g S) (hc : IsCompact S) (hv : Convex ℝ S)
    (hm : ∀ i j, Ev (MapsTo (f i j) U S)) (ho : IsOpen U) :
    CubePoly K δ U (fun i j x => g (f i j x)) := by
  have b := hf.bound hs hb
  suffices h : ∀ j, Edge K δ U (fun i => Cube.diff1 δ (fun j x => g (f i j x)) j) from
    fun i j => h j i
  rintro (_ | j)
  · exact (hf.col hs none).post (fun i => b i _) hg hc hv (fun i => hm i _) ho
  · have h := ((hf.col hs none).prod (hf.col hs j)).post
      (fun i => (b i none).prodMk (b i j)) (sec_c hg hv) (hc.prod hc) (hv.prod hv)
      (fun i => ((hm i none).and (hm i j)).mono fun h _ hx => ⟨h.1 hx, h.2 hx⟩) ho
    apply (h.eval (hf.diff_edge j) hs ho).congr ho
    intro i
    evt [hm i none, hm i j] with h k
    exact fun _ hx => sec_apply hg hv (h hx) (k hx) _

theorem near_corners {x : E} (hf : ∀ᶠ U in patches x, CubePoly K δ U f)
    (hs : IsStep K δ) {y : V}
    (hy : ∀ T ∈ 𝓝 y, ∀ᶠ U in patches x, Ev (MapsTo (f none none) U T))
    {T : Set V} (ht : T ∈ 𝓝 y) :
    ∀ᶠ U in patches x, Ev (∀ i j, MapsTo (f i j) U T) := by
  obtain ⟨r, hr, ht⟩ := Metric.mem_nhds_iff.mp ht
  filter_upwards [hf, hy _ (Metric.ball_mem_nhds _ (half_pos hr))] with U hf hy
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  change Ev (∀ x ∈ U, f i j x ∈ T)
  refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
  have h := ((hf.tiny hs i j (-1)).val hz).ev_lt (K.const_mag (half_pos hr).ne').lo
    (by norm_num)
  evt [h, hy, hz]
  rw [Real.norm_of_nonneg (half_pos hr).le] at h
  refine ht (Metric.mem_ball.mpr ((dist_triangle _ (f none none z) _).trans_lt ?_))
  simpa only [dist_eq_norm, add_halves] using add_lt_add h (Metric.mem_ball.mp (hy hz))

/-- Local stability under smooth maps. -/
public theorem post_near [LocallyCompactSpace E] [FiniteDimensional ℝ V] [CompleteSpace W]
    {x : E} {f₀ : E → V} {g : V → W}
    (hf : ∀ᶠ U in patches x, CubePoly K δ U f)
    (hs : IsStep K δ) (he : ∀ᶠ U in patches x, Ev (U.EqOn f₀ (f none none)))
    (hc : ∀ᶠ x' in 𝓝 x, CAt ⊤ f₀ x') (hg : ∀ᶠ y in 𝓝 (f₀ x), CAt ⊤ g y) :
    ∀ᶠ U in patches x, CubePoly K δ U (fun i j x => g (f i j x)) := by
  obtain ⟨r, hr, hg⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hg
  have ht := near_corners hf hs (fun T hT =>
      (he.and (patches_subset (hc.self_of_nhds.continuousAt hT))).mono fun _ ⟨h, k⟩ =>
        h.mono fun he _ hx => he hx ▸ (show f₀ _ ∈ T from k hx))
    (Metric.closedBall_mem_nhds (f₀ x) hr)
  filter_upwards [patches_open x, hf, he, Bound.near K hc, ht] with U ho hf he hb ht
  have := FiniteDimensional.proper_real V
  exact hf.post hs ((hb.congr ho he).cap zero_le_one) (fun _ hy => hg hy)
    (isCompact_closedBall ..) (convex_closedBall ..)
    (fun i j => ht.mono fun h => h i j) ho

public theorem prod {g : ℋ (Cube (E → W))}
    (hf : CubePoly K δ U f) (hg : CubePoly K δ U g) :
    CubePoly K δ U (fun i j x => (f i j x, g i j x)) := by
  intro i j
  have h := (hf i j).prod (hg i j)
  cases i <;> cases j <;> exact h

public theorem const {f : ℋ (E → V)} (hf : Poly K U f) : CubePoly K δ U (fun _ _ => f) := by
  intro i j
  cases i <;> cases j <;> simp only [Cube.diff, Cube.diff1, sub_self, smul_zero]
  · exact hf
  all_goals exact Poly.zero

public theorem pre {κ : Type} [Axes W κ] [Fintype ι] {U' : Set W}
    (hf : CubePoly K δ U f) (L : W →L[ℝ] E) (hm : MapsTo L U' U) :
    CubePoly K δ U' (fun i j x => f i j (L x)) := by
  intro i j
  obtain ⟨a, h⟩ := hf i j
  have g := (h.pre L hm).poly
  cases i <;> cases j <;> exact g

end CubePoly

omit [Axes E ι] [NormedAddCommGroup E] [NormedSpace ℝ E] in
public theorem Cube.diff_clm (δ : ℝ) (L : V →L[ℝ] W) (f : Cube (E → V)) (i j) :
    diff δ (fun i j x => L (f i j x)) i j = fun x => L (diff δ f i j x) := by
  funext x
  cases i <;> cases j <;> simp [diff, diff1]

public theorem CubePoly.clm {f : ℋ (Cube (E → V))} (hf : CubePoly K δ U f)
    (L : V →L[ℝ] W) : CubePoly K δ U (fun i j x => L (f i j x)) := by
  intro i j
  simp only [Cube.diff_clm]
  exact (hf i j).clm L

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
