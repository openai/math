module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Toll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Outer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReading

/-!
Rail-based increment estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace World

open Assembly Oscillator Literal _root_.MeasureTheory Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {D : Stage p N κ} {w v : World D}
variable {x y : Raw p Ls} {l u d : ℝ}

namespace Rails

lemma cost_zone (hx : w.Rails x l u d) (a) (f) :
    incrementCost (w.Secured a x) f =
      ∫⁻ z in zone l u, excess (w.Secured a x) f z ∂(Λ Plane) := by
  classical
  let s : Finset Price := {vert (-1) l, vert 1 (-u)}
  have he : zone l u = region s := by
    ext
    simp [zone,region,s, ← sub_eq_add_neg,
      neg_add_eq_sub, sub_neg]
  have hn : ∀ h ∈ s, h.1 ≠ 0 := by simp [s,vert]
  have hr : ∀ h ∈ s, w.Ray a x h := by
    simpa [s] using And.intro (hx.ray_left a) (hx.ray_right a)
  rw [he]
  exact cost_ray hn hr

lemma cost_toll (hx : w.Rails x l u d) {h : Price}
    (hg : (0 < l ∨ u < 0) ∨ h.2 < 0) (a) :
    incrementCost (w.Secured a x) (vert 0 d + h) ≤ ENNReal.ofReal (toll l u h) := by
  rw [hx.cost_zone,ofReal_toll hg]
  refine lintegral_mono (fun z => ?_)
  refine (excess_le (hx.baseline a) z).trans ?_
  change ENNReal.ofReal (eval (vert 0 d + h) z - eval (vert 0 d) z) ≤ _
  simp

lemma higher (hx : w.Rails x l u d) {h : Price}
    (hg : (0 < l ∨ u < 0) ∨ h.2 < 0) (a) :
    ∃ k, w.Secured a x k ∧ (vert 0 d + h).2 < k.2 := by
  rcases hg with hg|hg
  · exact hx.high hg ..
  · exact ⟨_,hx.baseline a,by simpa⟩

variable [Process] [Helpers] [Bose.NuAPI] [IncrementAPI]

lemma buy_step (hx : w.Rails x l u d) {h : Price}
    (hg : (0 < l ∨ u < 0) ∨ h.2 < 0) (a : Apt N) (q) :
    w.Afford (D.step (a.site h.1) x (d+h.2) q) (toll l u h) := by
  simpa [vert] using
    increment_step_strict (hx.higher hg a) (hx.cost_toll hg a) (toll_nonneg ..) q

lemma buy (hx : w.Rails x l u d) {h : Price}
    (hg : (0 < l ∨ u < 0) ∨ h.2 < 0) (a) :
    ∃ v, w.Cost v (toll l u h) ∧ v.Secured a x (vert 0 d + h) := by
  obtain ⟨_,hs,ht⟩ := hx.higher hg a
  exact increment_read (.of_le hs ht.le) (hx.cost_toll hg a) (toll_nonneg ..)

lemma full (hx : w.Rails x l u d) (hout : 0 < l ∨ u < 0) {a b}
    (hb : w.Secured a x (vert 0 b)) :
    w.Has (D.full (0,0) x b) := by
  refine Firm.live_full ?_ (hx.live 0)
  intro q
  simpa using has_step_strict (hx.high hout a _) hb q

end Rails

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
