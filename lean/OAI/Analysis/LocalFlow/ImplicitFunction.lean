module

public import OAI.Analysis.LocalFlow.Integration

/-! A smooth local inverse and an implicit function with identity partial derivative. -/

@[expose] public section

open Function ContinuousLinearMap Set Filter
open scoped ContDiff Topology

noncomputable section

namespace OAI.Analysis.LocalFlow

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

lemma exists_smooth_local_inverse (h : E → F) (x : E) (y : F) (c : ContDiff ℝ ∞ h) (z : h x = y)
    (J : Bijective (fderiv ℝ h x)) : ∃ f : F → E,
    f y = x ∧ (∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ f z) ∧
      (h ∘ f =ᶠ[𝓝 y] _root_.id) ∧ f ∘ h =ᶠ[𝓝 x] _root_.id := by
  subst y
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ h x) (LinearMap.ker_eq_bot.mpr J.1)
    (LinearMap.range_eq_top.mpr J.2)
  let C := c.contDiffAt (x := x)
  let K : HasFDerivAt h L.toContinuousLinearMap x := (C.differentiableAt (by simp)).hasFDerivAt
  let e := C.toOpenPartialHomeomorph h K (by simp)
  have hsrc : x ∈ e.source := C.mem_toOpenPartialHomeomorph_source K (by simp)
  have Z : e x ∈ e.target := e.map_source hsrc
  have w : (e : _ → _) = h := rfl
  have a : 𝓝 (e x) = 𝓝 (h x) := by rfl
  have k : Tendsto e.symm (𝓝 (h x)) (𝓝 x) := by
    have H := e.continuousAt_symm Z
    rw [← a]
    simpa [ContinuousAt, e.left_inv hsrc] using H
  have l : ∀ᶠ y in 𝓝 (h x), y ∈ e.target := e.open_target.mem_nhds Z
  refine ⟨_, e.left_inv hsrc, ?_, l.mono fun _ H => e.right_inv H, ?_⟩
  · have H := ContinuousLinearEquiv.nhds L
    have J := ((c.fderiv_right (m := ∞) (by simp)).continuous.continuousAt (x := x))
    have J : ∀ᶠ z in 𝓝 x, (fderiv ℝ h z).IsInvertible := J H
    filter_upwards [k.eventually J, l] with y ⟨R, m⟩ i
    apply e.contDiffAt_symm i (f₀' := R)
    · rw [w]
      exact m.symm ▸ (c.differentiable (by simp) _).hasFDerivAt
    · exact c.contDiffAt
  filter_upwards [e.open_source.mem_nhds hsrc] with z m using e.left_inv m

/-- Near a zero of `f`, the equation `f (x, y) = 0` determines `y` smoothly and
uniquely as a function of `x` if the partial derivative in `y` is the identity. -/
theorem exists_smooth_implicit_function (f : E × F → F) (x : E) (y : F) (c : ContDiff ℝ ∞ f)
    (K : f (x, y) = 0)
    (H : (fderiv ℝ f (x, y)).comp (inr ℝ E F) = ContinuousLinearMap.id ℝ F) :
    ∃ g : E → F, g x = y ∧
    (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ g z) ∧
    (∀ᶠ z in 𝓝 x, f (z, g z) = 0) ∧ ∀ᶠ z in 𝓝 (x, y), f z = 0 → g z.1 = z.2 := by
  let j : E × F → E × F := fun z => (z.1, f z)
  have S (e : F) : fderiv ℝ f (x, y) (0, e) = e := congrArg (· e) H
  have T (z : E × F) : fderiv ℝ j (x, y) z = (z.1, fderiv ℝ f (x, y) (z.1, 0) + z.2) := by
    have C :=
      (((fst ℝ E F).hasFDerivAt).prodMk ((c.differentiable (by simp) _).hasFDerivAt) :
        HasFDerivAt j _ (x, y)).fderiv
    change fderiv ℝ j _ = _ at C
    rw [C]
    change (z.1, _) = _
    congr 1
    calc
      _ = fderiv ℝ f (x, y) ((z.1, 0) + (0, z.2)) := congrArg (fderiv ℝ f (x, y)) (by simp)
      _ = _ := by rw [map_add, S]
  have J : Bijective (fderiv ℝ j (x, y)) := by
    constructor
    · intro u v h
      rw [T, T] at h
      have p := congrArg Prod.fst h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext p (add_left_cancel (p ▸ h.2))
    rintro ⟨i, j⟩
    exact ⟨(i, j - fderiv ℝ f (x, y) (i, 0)), by rw [T]; simp⟩
  obtain ⟨r, a, b, d, e⟩ := exists_smooth_local_inverse j (x, y) (x, 0)
    (contDiff_fst.prodMk c) (Prod.ext rfl K) J
  refine ⟨fun z => (r (z, 0)).2, congrArg Prod.snd a, ?_, ?_, ?_⟩
  · exact ((continuous_id.prodMk (continuous_const (y := 0))).continuousAt.eventually b).mono
      (fun z H => (H.comp z (contDiffAt_id.prodMk contDiffAt_const)).snd)
  · filter_upwards
      [(continuous_id.prodMk (continuous_const (y := (0 : F)))).continuousAt.eventually d]
      with z h
    have p : (r (z, 0)).1 = z := congrArg Prod.fst h
    have r2 : f (r (z, 0)) = 0 := congrArg Prod.snd h
    rw [show (z, (r (z, 0)).2) = r (z, 0) from Prod.ext p.symm rfl]
    exact r2
  exact e.mono fun z h H => by
    have U : r (z.1, 0) = z := by rw [← H]; exact h
    exact congrArg Prod.snd U

end OAI.Analysis.LocalFlow
