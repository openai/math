module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Theory

/-!
# Laurent criterion by smaller ends

Recover an expansion on a positive end from expansions on every
slightly smaller end, assuming boundedness.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck

set_option autoImplicit false

noncomputable section

open ZoomCalc

variable [Zoom] [TateTheory] [ExpansionTheory] [NeckTheory]
  {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

private lemma trunc_scale {c : ℤ → K → A} (hc : Table c) (n : ℕ) {b : K} (hb : b ≠ 0) :
    End (fun x => trunc 0 c n (x / b)) := by
  refine Both.sum .zero fun j _ => ?_
  have hm : End (fun x => monom 0 (x / b) j) := by
    by_cases hj : 0 ≤ j
    · simp only [monom_nonneg hj, div_eq_mul_inv]
      exact ((Both.id .zero).mul (.const .zero b⁻¹)).pow _
    simp only [monom_neg (not_le.mp hj), zero_div]
    exact .const .zero _
  have ht := (hc.tate j).comp (Tate.id.sub (.const b.log)) fun u hu =>
    (mem_logDisk.mp hu).sub (.log b)
  refine hm.smul ((ht.both_log .zero).congr fun x hx => ?_)
  rw [K.log_div hx.1.ne' hb]

theorem end_of_shrink {f : K → A} {q : ℝ} (hq : ∀ x ∈ belt 0, Price q (f x))
    (h : ∀ ε : ℝ, 0 < ε → End (fun x => f (mon ε * x))) :
    End f := by
  refine Both.of_approx ⟨_, hq⟩ fun r hr p => ?_
  have hε : 0 < r/2 := half_pos hr
  let b := mon (r/2)
  have hb : 0 < b := mon_pos _
  let g (x : K) := f (b*x)
  have hg : End g := h _ hε
  obtain ⟨s, hs⟩ := hg.bound
  obtain ⟨n, hn⟩ : ∃ n : ℕ, p - s < n*(r/2) := by
    simp only [← div_lt_iff₀ hε]
    exact exists_nat_gt _
  refine ⟨_, trunc_scale hg.table n hb.ne', fun x hx hrx _ => ?_⟩
  have hp : Price (r/2) (x/b) := by
    simpa only [sub_half] using hrx.div (ExactPrice.mon (r/2)).low
  have hv : x/b ∈ belt 0 := mem_belt_zero.mpr ⟨div_pos hx.1 hb, hp.high hε⟩
  have hd := hg.price_sub_trunc hs hv hp (by rw [zero_div]; exact .zero) n
  have : g (x/b) = f x := congrArg f (mul_div_cancel₀ _ hb.ne')
  rw [this] at hd
  exact hd.mono (by linarith)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck
