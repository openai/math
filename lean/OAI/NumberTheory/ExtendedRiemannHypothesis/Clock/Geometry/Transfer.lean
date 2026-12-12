module

import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Tree
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Motion
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Rigid
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Speed

/-!
# Transfer speed geometry to compactified momentum space

Both forward and target bounds are decided in rigid approximation, as they're
given by finitely many linear inequalities. This lets us transfer the local
propagation estimates for a transition `R = Q + P` to the closed addition relation.
-/

public section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

namespace Frame

variable (c : Frame p)

/-- The truth of a predicate is eventually locally testable: one sufficiently
good approximation exhibiting the property means it holds eventually. -/
private def Testable (P : Momentum) (f : Plane → Prop) : Prop :=
  ∀ᶠ x in P.rigid, f x → ∀ᶠ y in P.rigid, f y

private lemma testable {P : Momentum} {f : Plane → Prop} {r : Prop}
    (h : ∀ᶠ x in P.rigid, f x ↔ r) :
    Testable P f :=
  h.mono fun _ hx hx' ↦ h.mono fun _ hy ↦ hy.mpr (hx.mp hx')

private lemma test_forward (P : Momentum) (n : ℕ) : Testable P (c.Forward n) := by
  unfold Forward
  simp only [← c.lag_inner]
  exact testable (P.eventually_inner_ge_iff ..)

private lemma Testable.and {P : Momentum} {f g : Plane → Prop}
    (hf : Testable P f) (hg : Testable P g) : Testable P (fun x ↦ f x ∧ g x) :=
  (Eventually.and hf hg).mono fun _ h hx ↦ (h.1 hx.1).and (h.2 hx.2)

private lemma test_target (P : Momentum) (n : ℕ) : Testable P (c.Target n) := by
  unfold Target ell
  simp only [← axis_inner, ← c.lag_inner]
  exact (testable (P.eventually_inner_ge_iff ..)).and
    ((testable (P.eventually_inner_le_iff ..)).and (testable (P.eventually_inner_le_iff ..)))

private lemma step_rigid {n : ℕ} {P Q R : Momentum} (h : Q.SumsTo P R)
    (hq : ∀ᶠ y in Q.rigid, c.Letter y) :
    ((∀ᶠ x in P.rigid, c.Forward n x) → ∀ᶠ z in R.rigid, c.Forward (n + 1) z) ∧
    ((∀ᶠ z in R.rigid, c.Target (n + 1) z) → ∀ᶠ x in P.rigid, c.Target n x) := by
  constructor
  · intro hf
    obtain ⟨y, x, hy, hx, hz⟩ := h.realize hq hf (c.test_forward _ (n + 1))
    exact hz ((c.step hy).1 hx)
  · intro ht
    obtain ⟨y, x, hy, hx, hz⟩ := h.realize hq (c.test_target _ n) ht
    exact hx ((c.step hy).2 hz)

end Frame

namespace Grid

variable {c : Frame p} (g : Grid c)

/-- Sufficient conditions on the spectral regions of the scene, formulated via
rigid approximation on the plane. -/
structure Fits (s : Tag.Scene g.Bin) : Prop where
  time : s.time = g.time
  ends : s.ends = g.ends
  anchor {P} (h : P ∈ s.anchor) : ∀ᶠ x in P.rigid, c.Anchor x
  letter {P} (h : P ∈ s.letter) : ∀ᶠ x in P.rigid, c.Letter x
  cone {i P} (h : P ∈ s.cone i) : ∀ᶠ x in P.rigid, x ∈ g.fan.cover i
  safe {i P} (h : P ∈ s.safe i) : ∀ᶠ x in P.rigid, x ∈ g.fan.inside i ∨ p.Z * ‖x‖ ≤ 1
  endpoint {P} (h : P ∈ s.endpoint) :
    ∀ᶠ x in P.rigid, x 0 ∈ Set.Icc 0.9 1.1 ∧ c.Iw.interior x
  rest {P} (h : P ∈ s.rest) :
    ∀ᶠ x in P.rigid, x 0 ∈ Set.Icc 0.9 1.1 ∧ ¬ c.Iw.interior x

variable {g} {s : Tag.Scene g.Bin}

private lemma endpoint_bin (h : g.Fits s) {P : Momentum} {i : g.Bin}
    (he : P ∈ s.endpoint) (hi : P ∈ s.cone i) : i ∈ g.ends := by
  obtain ⟨x, ⟨-, hx⟩, hx'⟩ := ((h.endpoint he).and (h.cone hi)).exists
  exact g.end_of_cover hx' hx

private lemma slack_mono (p : Params) {n m : ℕ} (h : n ≤ m) : n * δ p ≤ m * δ p :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by linarith only [rates p])

theorem speed_scene (h : g.Fits s) :
    Nonempty (Tag.Speed p s) := by
  exact ⟨{
    forward n := {P | ∀ᶠ x in P.rigid, c.Forward n x}
    target n := {P | ∀ᶠ x in P.rigid, c.Target n x}
    forward_mono := by
      intro n m hnm P hp
      refine Eventually.mono hp fun x hx ↦ ?_
      unfold Frame.Forward at hx ⊢
      linarith only [slack_mono p hnm, hx]
    target_anti := by
      intro n m hnm P hp
      refine Eventually.mono hp fun x hx ↦ ?_
      unfold Frame.Target at hx ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith only [slack_mono p hnm, hx]
    anchor_forward := fun _ hp ↦ (h.anchor hp).mono fun _ ↦ c.anchor_forward
    endpoint_target := fun _ hp ↦ (h.endpoint hp).mono fun _ hx ↦ c.endpoint_target hx.1 hx.2
    step := fun _ ha hq ↦ c.step_rigid ha (h.letter hq)
    speed := by
      intro n i j P Q R hn ha hq hp hr hj hi
      have hlow := Q.eventually_inner_le_iff (EuclideanSpace.single 0 1) (p.a / 4)
      have hhigh := Q.eventually_inner_ge_iff (EuclideanSpace.single 0 1) (4 * p.b)
      simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
        at hlow hhigh
      obtain ⟨y, x, ⟨hy, hyl, hyh⟩, ⟨hx, hx'⟩, hz, hz'⟩ := ha.realize
        ((h.letter hq).and (hlow.and hhigh))
        (Eventually.and hp (h.cone hj))
        (Eventually.and hr (h.cone hi))
      have hs := g.speed hn hy hx hz hx' hz'
      rw [h.time]
      exact ⟨fun hl ↦ hs.1 (hyl.mpr hl), fun hh ↦ hs.2 (hyh.mpr hh)⟩
    gap := by
      intro i j P R hp ht hr hj hi
      obtain ⟨x, hx, hxt, hx'⟩ := ((h.anchor hp).and (Eventually.and ht (h.cone hj))).exists
      rw [h.time, two_k_mul_a]
      linarith only [(rates p).1, g.anchor_time hx hxt hx', g.end_time_ge (endpoint_bin h hr hi)]
    unique := by
      intro i j P ht hi hj
      obtain ⟨x, hxt, hxi, hxj⟩ := (Eventually.and ht ((h.safe hi).and (h.cone hj))).exists
      rcases hxi with hxi | he
      · exact g.fan.unique hxi hxj
      · have hl : 0.8 ≤ c.ell x := by simpa using hxt.1
        linarith only [rates p, hl, le_of_abs_le (c.tiny (Frame.tiny_letter he)).2.1]
    mem_ends := by rw [h.ends]; exact fun he hi ↦ endpoint_bin h he hi
    not_safe := by
      rw [h.ends]
      intro i P hr hi hp
      obtain ⟨x, ⟨hs, hw⟩, hxi⟩ := ((h.rest hr).and (h.safe hp)).exists
      rcases hxi with hxi | he
      · exact hw (g.end_inside hi hxi)
      · linarith only [rates p, hs.1, le_of_abs_le (c.tiny (Frame.tiny_letter he)).1]
  }⟩

end Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
