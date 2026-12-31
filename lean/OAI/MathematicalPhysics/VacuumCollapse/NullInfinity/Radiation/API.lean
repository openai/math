module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsPowerAPI

/-!
# Changing marking on incoming news

This is for II.C: realizing incoming news near a regular solution in
a prescribed frame. A priori we have the result in some round marking,
and we want to work in **any** round marking with early shear normalized to zero.

`FramesAPI` says that the induced transformation takes news to news,
independently of the geometry, in a way also respecting constraints and
topology. Compare §NP3 and after the proof of thm:news (fixed change
of marking).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

public section
noncomputable section

open SmoothBranching

open SmoothBranching.News SmoothBranching.NP
open scoped ContDiff Matrix.Norms.Elementwise

namespace Frames

/-- Properties of a transformation of news. In addition to honoring
the seminorms, it is also continuous in pointwise topology. -/
structure Good (F : News → News) : Prop where
  continuous : Continuous F
  sub (f g) : F (f - g) = F f - F g
  smooth {f} : Smooth f → Smooth (F f)
  bound (k : ℕ) (w : ℝ) : ∃ C > 0, ∀ {f : News} {c : ℝ},
    (∀ p ∈ cyl, ContDiffAt ℝ ∞ f p) → Control k w f c → Control k w (F f) (C * c)
  band (R : ℝ) : ∃ R' : ℝ, ∀ f, (∀ p, R ≤ |p 0| → f p = 0) →
    ∀ p, R' ≤ |p 0| → F f p = 0
  power {f g} : Smooth f → Smooth g →
    (∀ p ∈ cyl, Power.power f p = Power.power g p) →
    ∀ p ∈ cyl, Power.power (F f) p = Power.power (F g) p
  memory {f g} : Smooth f → CompactTime f → Smooth g → CompactTime g →
    (∀ n ∈ sky, News.memory f n = News.memory g n) →
    ∀ n ∈ sky, News.memory (F f) n = News.memory (F g) n
  valid {X : Collar} {f} : X.Valid f → ∃ z, ({ X with z }).Valid (F f)

variable {F : News → News} {f g : News}

lemma Good.schwartz (h : Good F) (hf : Schwartz f) : Schwartz (F f) where
  toSmooth := h.smooth hf.toSmooth
  rapid k w := by
    obtain ⟨c, hc⟩ := hf.rapid k w
    obtain ⟨C, _, hb⟩ := h.bound k w
    exact ⟨_, hb (fun _ hp => (hf.angular _ hp).cd) hc⟩

lemma Good.small (h : Good F) (k : ℕ) (w ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {f g}, Smooth f → Smooth g → Control k w (f - g) δ →
      Control k w (F f - F g) ε := by
  obtain ⟨C, hC, hb⟩ := h.bound k w
  refine ⟨_, div_pos hε hC, fun hf hg hc => ?_⟩
  rw [← h.sub, ← mul_div_cancel₀ ε hC.ne']
  exact hb (fun _ hp => (hf.angular _ hp).cd.sub (hg.angular _ hp).cd) hc

end Frames

class FramesAPI : Prop where
  change {f g : News} {X : Collar} {z} : Smooth f → Smooth g →
    X.Valid f → ({ X with z }).Valid g →
    ∃ F G, Frames.Good F ∧ Frames.Good G ∧
      (∀ h, Smooth h → G (F h) = h) ∧ (∀ h, Smooth h → F (G h) = h) ∧ F f = g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation
