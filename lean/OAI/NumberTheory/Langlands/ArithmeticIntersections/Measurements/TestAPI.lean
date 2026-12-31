module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileAPI

/-!
# Laws for reading tests

`[TestAPI]` provides the results of this file. Also see `TestBasics` for useful
consequences such as operations and simple cost. For record prices and specialized
calculations on tests there are more interfaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace LocalScene

/-- Laws for reading tests. -/
class TestLaws [semiOutParam VerticalSystem] : Prop where
  /-- Exact criterion for a test in one scene. -/
  test_le_iff {p : ℕ} [Fact p.Prime] {N X : Type} [Nontrivial N] [Finite X]
      (c : LocalScene p N)
      {a t} {L : Type} [Finite L] [Nonempty L] {s : State c.D.data L} {x : L → X}
      {r : Reading p X} {f} (hr : r.Valid) (hf : IsDepth f) :
    (c.test a t r f).pull x ≤ s ↔ (c.spectrum s).Accepts a t x r f
  /-- Incremental colength bound, capacity form. -/
  colength {p : ℕ} [Fact p.Prime] {N X : Type} [Nontrivial N] [Finite X]
      (c : LocalScene p N)
      {a t} {L : Type} [Finite L] [Nonempty L] {s : State c.D.data L} {x : L → X}
      (hx : c.Held s (0,t) x) {ι : Type} [Finite ι]
      {r : ι → Reading p X} {f : ι → Plane → ℝ}
      (hr : ∀ i, (r i).Valid) (hf : ∀ i, IsDepth (f i)) :
    s.gap (⨆ i, (c.test a t (r i) (f i)).pull x) ≤
    ∫⁻ q, (c.spectrum s).capacity a t x q (Reading.balls r (fun i => f i q)) ∂Λ Plane
  /-- Translation. -/
  vert_test {p : ℕ} [Fact p.Prime] {N X : Type} [Nontrivial N] [Finite X]
      (c : LocalScene p N)
      {r : Reading p X} {f} (hr : r.Valid) (hf : IsDepth f) (a t u) :
    c.D.vertState u (c.test a t r f) = c.test a (t+u) r f
  /-- Convexity in center and depth simultaneously. -/
  blend_test {p : ℕ} [Fact p.Prime] {N X : Type} [Nontrivial N] [Finite X]
      (c : LocalScene p N)
      {r : Reading p X} {f} (hr : r.Valid) (hf : IsDepth f) (a t)
      {ι : Type} [Finite ι] (w : Weight ι) (u : ι → ℝ) (ht : t = w.bary u)
      {g : ι → Plane → ℝ} (hg : ∀ i, IsDepth (g i))
      (h : ∀ᵐ q ∂Λ Plane, f q ≤ w.bary (fun i => (g i q)⁺)) :
    c.D.Blend w (c.test a t r f).val (fun i => (c.test a (u i) r (g i)).val)
  /-- Mosaic from guards, when the positive depth has a Lipschitz bound. -/
  test_mosaic {p : ℕ} [Fact p.Prime] {N X : Type} [Nontrivial N] [Finite X]
      (c : LocalScene p N)
      {r : Reading p X} {f} (hr : r.Valid) (hf : IsDepth f) (hf0 : f 0 ≤ 0)
      (a t) (v : Plane) (hlip : ∀ q q', (f q)⁺ ≤ (f q')⁺ + |⟪v,q-q'⟫|)
      {L : Type} [Finite L] (b : L → Bool) (x y : L → X) :
    (c.test a t r f).pull (fun l => if b l then x l else y l) ≤
      (c.D.record (0,t) b ⊔ c.D.record (a.atTime t v) b ⊔ c.D.record (a.atTime t (-v)) b) ⊔
      (c.test a t r f).pull x ⊔ (c.test a t r f).pull y

export TestLaws (test_le_iff colength vert_test blend_test test_mosaic)

end LocalScene

namespace Window

class TestLaws [semiOutParam VerticalSystem] : Prop where
  /-- Necessity always applies. -/
  accepts_test {p : ℕ} [Fact p.Prime] {N L X : Type} [Nontrivial N] [Finite X]
      [Finite L] [Nonempty L]
      (w : Window p N)
      {s : w.State L} {a t} {x : L → X}
      {r : Reading p X} {f} (hr : r.Valid) (hf : IsDepth f)
      (h : w.Free s (w.pull x (w.test a t r f))) :
    (w.spectrum s).Accepts a t x r f
  /-- Incremental colength bound, along the ultrafilter. -/
  colength {p : ℕ} [Fact p.Prime] {N L X : Type} [Nontrivial N] [Finite X]
      [Finite L] [Nonempty L]
      (w : Window p N)
      {s : w.State L} {a t} {x : L → X}
      (hx : w.Held s (0,t) x) {ι : Type} [Finite ι]
      {r : ι → Reading p X} {f : ι → Plane → ℝ}
      (hr : ∀ i, (r i).Valid) (hf : ∀ i, IsDepth (f i))
      (ha : ∀ i, w.Affordable s a t x (r i) (f i)) :
    w.gap s (⨆ i, w.pull x (w.test a t (r i) (f i))) ≤
    ∫⁻ q, (w.spectrum s).capacity a t x q (Reading.balls r (fun i => f i q)) ∂Λ Plane
  /-- Persistence off zero (under alphabet change or state enlargement). -/
  profile_le {p : ℕ} [Fact p.Prime] {N L X : Type} [Nontrivial N] [Finite X]
      [Finite L] [Nonempty L]
      (w : Window p N)
      {s : w.State L} {t} {x : L → X}
      (hx : w.Held s (0,t) x) {M : Type} [Finite M] [Nonempty M]
      {s' : w.State M} (f : M → L) (h : w.Free s' (w.pull f s))
      (a) {r : Reading p X} (hr : r.Valid) {q} (hq : q ≠ 0) :
    (w.spectrum s).profile a t x r q ≤ (w.spectrum s').profile a t (x ∘ f) r q

export TestLaws (accepts_test colength profile_le)

end Window

/-- Block: reading tests. -/
class TestAPI [VerticalSystem] : Prop extends ProfileAPI where
  localScene : LocalScene.TestLaws
  window : Window.TestLaws

attribute [instance] TestAPI.localScene TestAPI.window

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
