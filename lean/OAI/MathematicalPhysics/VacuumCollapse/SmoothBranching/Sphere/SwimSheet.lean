module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Swim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonComparison

/-!
# Sheet models along a slow cycle

From a loop of stationary sheets varying continuously (through order
one), we get periodic slice locators for the sheet comparison theorem.
Here and more generally for tracking pole directions, we sample the loop
at phase `s / Q`, with `s` chamber time and `Q` the cycle length.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section

open Ultra Bichar Geometry Filter
open scoped Topology Matrix.Norms.Elementwise

variable {n : ℕ} {P τ s : Hy ℝ} {u s₀ : ℝ}
  {g : Hy Met} {c : Hy Corr} {seed : ℝ → Met} {U : Set (V 4)}

theorem Tick.add_left (h : Tick P τ u) (hP : Near atTop P)
    (hs : Near (𝓝 s₀) s) : Tick P (s + τ) u := by
  apply h.shift_small
  simpa only [add_sub_cancel_right, Near] using hs.tendsto.div_atTop hP.tendsto

theorem tick_follows {E : Type*} [TopologicalSpace E] {q : ℝ → E}
    (hc : Continuous q) (hp : Function.Periodic q 1) (hP : Near atTop P) :
    ∃ z : Hy (ℝ → E), Ev (Function.Periodic z P) ∧
      ∀ τ u, Tick P τ u → Sheet.Follows z τ (fun _ => q u) := by
  refine ⟨fun t => q (t / P), ?_, fun _ _ h _ _ hs => ?_⟩
  · filter_upwards [hP.ev (eventually_gt_atTop 0)] with i hi t
    simp only [add_div, div_self hi.ne', hp (t / P)]
  · exact (h.add_left hP hs).map hc.continuousAt hp

/-- Supply sheet transfer models along a slow cycle. -/
theorem Swim.models {Q : Hy ℝ} {h : ℝ → Sheet} {k : ℕ}
    (H : Swim n P g c seed U Q) (kn : k + 3 ≤ n)
    (hv : ∀ u, (h u).Valid (seed u))
    (hp : ∀ u, ∃ L, (h u).Periodic (seed u) L)
    (hcss : ∀ u a, (h u).shift a = h u)
    (hc : ∀ u, TendsCOn 1 (𝓝 u) (fun v => (h v).state) (h u).state {y | rad y.2 = 1})
    (hu : ∀ u, (h u).InRegion U)
    (hper : Function.Periodic h 1) :
    ∃ guide : Hy Sheet, Ev (Sheet.Repeat g c guide P) ∧
      ∀ τ u, Tick Q τ u → Sheet.Model k False g c guide τ (seed u) (h u) U := by
  let guide : Hy Sheet := ⟨fun y => (h (y.1 / Q)).state (0, y.2)⟩
  refine ⟨guide, ?_, fun τ u ht => ⟨⟨hv u, hu u, (H.plus ht).toWeak⟩, hp u, ?_,
    H.eventually_regular kn (by omega) _, False.elim⟩⟩
  · filter_upwards [H.pos, H.periodic, H.periodic_corr, H.multiple,
      H.big.ev (eventually_gt_atTop 0)] with i hP hg hc' hm hq
    refine ⟨⟨hP, hg, Sheet.ext ?_⟩, hc'⟩
    funext y
    obtain ⟨z, -, e⟩ := hm
    have hd : P / Q = z • (1 : ℝ) := by
      rw [zsmul_eq_mul, mul_one, e, mul_div_cancel_right₀ _ hq.ne']
    simp only [Sheet.shift, guide, add_div, hd, (hper.zsmul z) (y.1 / Q)]
  · intro s₀ s hs x hx
    obtain ⟨j, hj⟩ := ht.add_left H.big hs
    have hp' (v : ℝ) (z : ℤ) : h (v - z) = h v := by
      simpa only [zsmul_eq_mul, mul_one] using hper.sub_zsmul_eq (x := v) z
    have he (y) : (h u).state (s₀, y) = (h u).state (0, y) := by
      simpa only [Sheet.shift, zero_add] using congrArg (fun H : Sheet => H.state (0, y)) (hcss u s₀)
    simp only [he]
    have lim : TendsCAt 1 uf (fun _ => (h ((s + τ) / Q)).state) (h u).state (0, x) := by
      simpa only [hp'] using (hc u (0, x) hx).reindex hj.tendsto
    exact ((tendsCAt_const tendsto_const_nhds).prodMk tendsCAt_id).andThen lim

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
