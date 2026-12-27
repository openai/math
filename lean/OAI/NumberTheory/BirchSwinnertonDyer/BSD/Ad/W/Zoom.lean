module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Limit

/-!
# W systems after rescaling

Zoom and its pointed ultralimit, used for tangent flat comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal

namespace W
open Zoom

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Finite ι] [Nonempty ι]

namespace ZoomAux

variable (r : ℝ) (H : Config S ι)

def solver : Solver (Zoom r X) H where
  solve x := zoom r ∘ solve H (val ∘ x)
  j x := factor r ^ 2 * j H (val ∘ x)
  eq_disk x i z hz := congrArg (zoom r) (solve_disk H _ i hz)
  solve_const _ := by simp [Function.comp_def,zoom]
  j_const _ := by simp [Function.comp_def]

lemma fro (x y : ι → Zoom r X) (t i) :
    frozen H x y ((solver r H).solve x) t i =
      factor r ^ 2 * frozen H (val ∘ x) (val ∘ y) (solve H (val ∘ x)) t i := by
  unfold frozen solver
  simp_rw [dist_def,mul_pow,← mul_sub,show ∀ a : ℝ, factor r ^ 2 * a = factor r ^ 2 • a from
    fun _ => rfl]
  rw [Real.circleAverage_fun_smul]
  simp only [smul_eq_mul,zoom,Function.comp_def]
  ring

lemma regular {C δ} (h : Regular X H C δ) : (solver (X:=X) r H).Regular C δ := by
  let := Fintype.ofFinite ι
  have hr := factor_pos r
  refine ⟨h.c_pos,h.pos,h.room,?_,?_⟩
  · intro x o D hx s t
    have hx₀ : ∀ i, dist ((val ∘ x) i) o.val ≤ D / factor r := fun i =>
      (le_div_iff₀' hr).mpr (hx i)
    rw [dist_def]
    exact (mul_le_mul_of_nonneg_left (h.lip (val ∘ x) _ _ hx₀ s t) hr.le).trans
      (le_of_eq (by field_simp))
  · intro x y o D d hx hy hd t ht
    have ha := h.cost (val ∘ x) (val ∘ y) o.val (D/factor r) (d/factor r)
      (fun i => (le_div_iff₀' hr).mpr (hx i)) (fun i => (le_div_iff₀' hr).mpr (hy i))
      (fun i => (le_div_iff₀' hr).mpr (hd i)) t ht
    rw [finsum_eq_sum_of_fintype] at ha ⊢
    simp_rw [fro]
    rw [← Finset.mul_sum]
    change factor r ^ 2 * _ - factor r ^ 2 * _ ≤ _
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left ha (sq_nonneg (factor r))).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (le_of_eq (by have := ht.1; field_simp))

private lemma scale_sub {R : Type} [TopologicalSpace R] [Surface R] {f : R → ℝ} {x : R}
    (hf : SubAt f x) {c : ℝ} (hc : 0 ≤ c) :
    SubAt (fun z => c * f z) x := by
  filter_upwards [hf] with w hw
  refine ⟨continuousAt_const.mul hw.continuousAt,?_⟩
  rintro p z hp rfl
  filter_upwards [hw.test hp rfl] with t ht
  change c * _ ≤ Real.circleAverage (fun ζ => c • (f ∘ p) ζ) _ _
  rw [Real.circleAverage_fun_smul]
  exact mul_le_mul_of_nonneg_left ht hc

instance : WSpace (Zoom r X) where
  solver H := solver r H
  regular H := by
    obtain ⟨_,_,h⟩ := W.regular X H
    exact ⟨_,_,regular _ H h⟩
  insertion H _ _ _ e x :=
    mul_le_mul_of_nonneg_left (j_reindex_le H e (val ∘ x)) (sq_nonneg _)
  comparison := by
    intro _ _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ G x y p q z hp hp' hq hq'
    exact scale_sub (WSpace.comparison H G (val ∘ x) (val ∘ y) p q z hp hp' hq hq')
      (factor_pos _).le
  jensen := by
    intro _ _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ G x z hz
    exact scale_sub (WSpace.jensen H G (fun i => val ∘ x i) z hz) (sq_nonneg _)

end ZoomAux

lemma zoom_j (H : Config S ι) (x : ι → X) {r : ℝ} (hr : 0 < r) :
    j H (zoom r ∘ x) = r ^ 2 * j H x := by
  change factor r ^ 2 * j H x = _
  rw [factor,_root_.ite_eq_left hr]

instance {I : Type*} (r : I → ℝ) : Uniform (fun i => Zoom (r i) X) where
  regular H := by
    obtain ⟨_,_,h⟩ := regular X H
    exact ⟨_,_,fun i => ZoomAux.regular _ _ h⟩

/-! ## Sets with bisector flats

A convex set admitting extension through every point as a midpoint,
retaining equality in midpoint contraction of squared distances
against all points of the same set. Such sets are suitable substitutes
for vector spaces, avoiding seminorm quotients.

Only CAT needed in this block.
-/

section
variable {Y : Type*} [MetricSpace Y] [CAT0 Y]

structure Flat (s : Set Y) : Prop where
  mix : MixClosed s
  bisect : ∀ x ∈ s, ∀ y ∈ s, ∃ z ∈ s, mid x z = y ∧
    ∀ p ∈ s, dist p y ^ 2 =
      (dist p x ^ 2 + dist p z ^ 2)/2 - dist x z ^ 2/4

/-- Scaled vector coordinates, possibly noninjective.
Common examples are images onto tangent planes, possibly of deficient rank. -/
structure Frame {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : E → Y) (D : E → ℝ) : Prop where
  dist_eq : ∀ x y, dist (q x) (q y) = D (x-y)
  scale : ∀ t : ℝ, ∀ x, D (t • x) = |t| * D x

namespace Frame

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {q : E → Y} {D : E → ℝ}

lemma mix (h : Frame q D) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x y) :
    q ((1-t) • x + t • y) = mix t (q x) (q y) := by
  refine IsMix.eq_mix ?_ ht
  simp only [IsMix,h.dist_eq]
  rw [show x - ((1-t) • x + t • y) = t • (x-y) by module,
    show (1-t) • x + t • y - y = (1-t) • (x-y) by module,
    h.scale,h.scale,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact ⟨le_rfl,le_rfl⟩

lemma mid_reflect (h : Frame q D) (x y) :
    mid (q x) (q (y+y-x)) = q y := by
  rw [mid, ← h.mix in_half]
  congr 1
  module

lemma parallelogram_le (h : Frame q D) (u v) :
    D (u+v)^2 + D (u-v)^2 ≤ 2 * D u^2 + 2 * D v^2 := by
  have a := quad_strong (q (u+v)) (q u) (q 0) (q v)
  replace a := (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (sq_nonneg _))).trans a
  rw [dist_comm (q 0) (q v), dist_comm (q v) (q (u+v))] at a
  simp only [h.dist_eq,add_sub_cancel_left,add_sub_cancel_right,sub_zero] at a
  linarith only [a]

lemma parallelogram (h : Frame q D) (u v) :
    D (u+v)^2 + D (u-v)^2 = 2 * D u^2 + 2 * D v^2 := by
  apply (h.parallelogram_le ..).antisymm
  have a := h.parallelogram_le (u+v) (u-v)
  rw [show (u+v)+(u-v)=(2:ℝ) • u by module,
    show (u+v)-(u-v)=(2:ℝ) • v by module,
    h.scale,h.scale, abs_of_pos (by norm_num : (0:ℝ)<2)] at a
  linarith only [a]

lemma flat (h : Frame q D) : Flat (range q) := by
  constructor
  · exact ⟨by
      rintro t ht _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨_, h.mix ht x y⟩⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    refine ⟨_,mem_range_self _,h.mid_reflect x y, ?_⟩
    rintro _ ⟨p,rfl⟩
    have a := h.parallelogram (p-y) (x-y)
    rw [show (p-y)+(x-y)=p-(y+y-x) by abel,
      show (p-y)-(x-y)=p-x by abel] at a
    simp only [h.dist_eq]
    rw [show x - (y+y-x) = (2:ℝ) • (x-y) by module, h.scale,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [a]

end Frame

omit [MetricSpace Y] [CAT0 Y] in
/-- A bounded midpoint-convex function on an extendible flat is constant. -/
lemma midpoint_rigid {s : Set Y} {R : Y → ℝ} (hb : ∀ x ∈ s, R x ≤ 0)
    (h : ∀ x ∈ s, ∀ y ∈ s, ∃ z ∈ s, 2 * R y ≤ R x + R z)
    {x y} (hx : x ∈ s) (hy : y ∈ s) :
    R x = R y := by
  have bdd : BddAbove (R '' s) := ⟨0, by rintro _ ⟨x,hx,rfl⟩; exact hb x hx⟩
  let M := sSup (R '' s)
  have he (x) (hx : x ∈ s) : R x = M := by
    refine (le_csSup bdd ⟨x,hx,rfl⟩).antisymm ?_
    have : M ≤ (R x + M)/2 := by
      refine csSup_le ⟨_,x,hx,rfl⟩ ?_
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨z,hz,hz'⟩ := h x hx y hy
      have hzM : R z ≤ M := le_csSup bdd ⟨z,hz,rfl⟩
      linarith
    linarith
  exact (he x hx).trans (he y hy).symm

end

/-! ## Asymptotic flats

To compute a limit of finite-hole costs, it suffices to compute the cost in
any target carrying the asymptotic frame. -/

universe u v w

lemma tendsto_flat {X : Type u} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
    {E : Type w} [AddCommGroup E] [Module ℝ E]
    (H : Config S ι) (v : ι → E) (D : E → ℝ)
    (scale : ∀ t : ℝ, ∀ x, D (t • x) = |t| * D x)
    {I : Type v} {l : Filter I}
    (q : I → E → X) {x : I → ι → X}
    {h : I → ℝ} (hh : ∀ᶠ i in l, 0 < h i)
    (hd : ∀ a b, Tendsto (fun i => dist (q i a) (q i b) / h i) l (𝓝 (D (a-b))))
    (hx : ∀ k, Tendsto (fun i => dist (x i k) (q i (v k)) / h i) l (𝓝 0))
    {p : ℝ}
    (hp : ∀ {Y : Type (max u v)} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
      (b : E → Y), Frame b D → j H (b ∘ v) = p) :
    Tendsto (fun i => j H (x i) / h i ^ 2) l (𝓝 p) := by
  let P (i) := zoom (X:=X) (h i)⁻¹
  have hP (a b : I → X) (t)
      (ht : Tendsto (fun i => dist (a i) (b i) / h i) l (𝓝 t)) :
      Tendsto (fun i => dist (P i (a i)) (P i (b i))) l (𝓝 t) := by
    refine ht.congr' ?_
    filter_upwards [hh] with i hi
    dsimp [P]
    rw [dist_zoom (inv_pos.mpr hi), div_eq_inv_mul]
  rw [tendsto_iff_ultrafilter]
  intro g hg
  let o := fun i => P i (q i 0)
  let b (e : E) := UL.mk g o (fun i => P i (q i e))
  have rep (e) : (b e).Rep (fun i => P i (q i e)) :=
    (UL.bd_of_le ((hP _ _ _ (hd e 0)).mono_left hg)
      (Eventually.of_forall fun _ => le_rfl)).rep
  have fr : Frame b D := ⟨fun e f =>
    tendsto_nhds_unique ((rep e).dist_lim (rep f))
      ((hP _ _ _ (hd e f)).mono_left hg), scale⟩
  have hb : Tendsto (fun i => j H (P i ∘ x i)) (g : Filter I) (𝓝 (j H (b ∘ v))) :=
    ul_j H (fun k => (UL.rep_iff (rep (v k))).mpr
      ((hP _ _ _ (hx k)).mono_left hg))
  rw [hp b fr] at hb
  refine hb.congr' ?_
  filter_upwards [hh.filter_mono hg] with i hi
  dsimp [P]
  rw [zoom_j _ _ (inv_pos.mpr hi), inv_pow, div_eq_inv_mul]

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
