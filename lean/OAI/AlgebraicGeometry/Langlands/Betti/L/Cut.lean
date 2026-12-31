module

public import OAI.AlgebraicGeometry.Langlands.Betti.L.Beam
public import OAI.AlgebraicGeometry.Langlands.Betti.Local
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Radial cutoff around a coordinate origin -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.L

open Form Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  [TopologicalSpace Z] [PlotSpace Z] {n : ℕ}

open scoped ContDiff

structure Cut (s : Set X) (z : X → V n) (x : X) where
  region : Set X
  sub : region ⊆ s
  isOpen : IsOpen region
  iso {y} : y ∈ region → IsoAt z y
  f : ℝ → ℝ
  cd : ContDiff ℝ ∞ f
  antitone : Antitone f
  nonneg (t) : 0 ≤ f t
  w : X → ℂ
  eq {y} : y ∈ region → w y = f (size (z y))
  zero {y} : y ∉ region → w =ᶠ[𝓝 y] 0
  one : w =ᶠ[𝓝 x] 1
  point : ∃ y ∈ region, y ≠ x ∧ 0 < f (size (z y)) ∧ deriv f (size (z y)) < 0

variable {s : Set X} {z : X → V n} {x : X}

lemma Cut.smooth (c : Cut s z x) : PSmooth c.w := by
  intro y
  by_cases h : y ∈ c.region
  · have hx := (c.iso h).holoAt.psmoothAtV
    apply (hx.post (Complex.ofRealCLM.contDiff.comp (c.cd.comp size_smooth)).contDiffAt).congr
    filter_upwards [c.isOpen.mem_nhds h] with _ hy using (c.eq hy).symm
  exact (psmooth_const (X := X) (0 : ℂ) y).congr (c.zero h).symm

lemma size_zero : size (0 : V n) = 0 := by simp [size]

lemma ball_size {r : ℝ} (hr : 0 < r) {v : V n} (h : size v ≤ r^2) :
    v ∈ Metric.closedBall (0 : V n) r := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr.le]
  intro i
  have : Complex.normSq (v i) ≤ size v :=
    Finset.single_le_sum (f := fun j => Complex.normSq (v j))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq (by rw [Complex.sq_norm]; exact this.trans h) hr.le

lemma exists_size (hn : 0 < n) {a : ℝ} (ha : 0 < a) : ∃ v : V n, size v = a := by
  let i : Fin n := ⟨0,hn⟩
  refine ⟨Pi.single i (Real.sqrt a : ℂ), ?_⟩
  simp [size, Pi.single_apply, apply_ite, Real.mul_self_sqrt ha.le]

private lemma radial (a : ℝ) (ha : 0 < a) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Antitone f ∧ (∀ t, 0 ≤ f t) ∧
      (∀ t, a < t → f t = 0) ∧ (f =ᶠ[𝓝 0] 1) ∧
      ∃ b ∈ Set.Ioo 0 a, 0 < f b ∧ deriv f b < 0 := by
  let f (t : ℝ) := Real.smoothTransition (2 - 2 * t / a)
  have cd : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp (by fun_prop)
  have z t (h : a ≤ t) : f t = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    rw [sub_nonpos, le_div_iff₀ ha]; linarith
  have u : f =ᶠ[𝓝 0] 1 := by
    filter_upwards [gt_mem_nhds (half_pos ha)] with t ht
    apply Real.smoothTransition.one_of_one_le
    rw [le_sub_comm, div_le_iff₀ ha]; linarith
  obtain ⟨b, hb, eq⟩ := exists_deriv_eq_slope f ha cd.continuous.continuousOn
    (cd.differentiable (by simp)).differentiableOn
  rw [z _ le_rfl, u.eq_of_nhds, Pi.one_apply, sub_zero] at eq
  refine ⟨f, cd, fun _ _ h => Real.smoothTransition.monotone (by gcongr),
    fun _ => Real.smoothTransition.nonneg _, fun _ h => z _ h.le, u,
    b, hb, Real.smoothTransition.pos_of_pos ?_, eq ▸ div_neg_of_neg_of_pos (by norm_num) ha⟩
  rw [sub_pos, div_lt_iff₀ ha]
  linarith [hb.2]

lemma cut [T2Space X] (hs : s ∈ 𝓝 x) (hi : IsoAt z x)
    (h0 : z x = 0) (hn : 0 < n) : Nonempty (Cut s z x) := by
  classical
  obtain ⟨e, hx, he⟩ := hi
  have e0 : e x = 0 := he.eq_of_nhds ▸ h0
  obtain ⟨u, us, huo, hu⟩ := mem_nhds_iff.mp
    (inter_mem hs (inter_mem (e.open_source.mem_nhds hx) he))
  have es {y} (h : y ∈ u) : z y = e y := (us h).2.2
  have isoo {y} (hy : y ∈ u) : IsoAt z y :=
    (e.isoAt (us hy).2.1).congr <| by
      filter_upwards [huo.mem_nhds hy] with _ h using (es h).symm
  have h : e.target ∩ e.symm ⁻¹' u ∈ 𝓝 0 := by
    rw [← e0]
    refine inter_mem (e.open_target.mem_nhds (e.map_source hx))
      ((e.holoAt_symm (e.map_source hx)).continuousAt
        (huo.mem_nhds ((e.left_inv hx).symm ▸ hu)))
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  obtain ⟨f, cd, anti, pos, van, one, b, bnd, bp, bd⟩ := radial _ (sq_pos_of_pos hr)
  have cl : IsClosed (e.symm '' Metric.closedBall (0 : V n) r) :=
    ((isCompact_closedBall _ _).image_of_continuousOn fun _ hy =>
      (e.holoAt_symm (hb hy).1).continuousAt.continuousWithinAt).isClosed
  refine ⟨⟨u, fun _ h => (us h).1, huo, isoo, f, cd, anti, pos,
    fun y => if y ∈ u then f (size (z y)) else 0, fun h => ite_eq_left h, ?_, ?_, ?_⟩⟩
  · intro y hy
    have ho : y ∉ e.symm '' Metric.closedBall (0 : V n) r := by
      rintro ⟨_, hv, rfl⟩
      exact hy (hb hv).2
    filter_upwards [cl.isOpen_compl.mem_nhds ho] with y hy
    dsimp only [Pi.zero_apply]
    split
    next h =>
      have hr : r^2 < size (z y) := lt_of_not_ge fun hl =>
        hy ⟨_, ball_size hr hl, by rw [es h, e.left_inv (us h).2.1]⟩
      rw [van _ hr, Complex.ofReal_zero]
    · rfl
  · have c0 : Tendsto (size ∘ z) (𝓝 x) (𝓝 0) := by
      rw [← size_zero (n := n), ← h0]
      exact (size_smooth.continuous.tendsto _).comp (isoo hu).holoAt.continuousAt
    filter_upwards [huo.mem_nhds hu, one.comp_tendsto c0] with y hy ey
    change f (size (z y)) = 1 at ey
    simp [hy, ey]
  · obtain ⟨v, hv⟩ := exists_size hn bnd.1
    obtain ⟨vt, vu⟩ := hb (ball_size hr (hv.trans_le bnd.2.le))
    have e : size (z (e.symm v)) = b := by rw [es vu, e.right_inv vt, hv]
    exact ⟨_, vu, fun h => bnd.1.ne (by rw [h, h0, size_zero] at e; exact e),
      e.symm ▸ bp, e.symm ▸ bd⟩

end OAI.AlgebraicGeometry.Langlands.Betti.L
