module

import OAI.NumberTheory.Langlands.CAT0RadialCalculus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Venue
public import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# Requests with all positive dilation budgets
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Booth

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements _root_.Filter Node
open scoped Ac PF.PrimeCentral SG

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable [HaveSun] {E : Finset Nat.Primes} {d : Press B} {b : Booth d E}
variable {s u : (d.raw E).stack}

variable (b) in
abbrev Itinerary (s : (d.raw E).stack) :=
  ∀ p (_ : ℝ), b.W.T p (b.L.sensorRow s)

variable (b) in
def Satchel (X : b.Itinerary s) (k : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ y, b.req.cap s y (r*k) ∧
    ∀ p t, 0 ≤ t → b.W.solar p (dilate t (y p)) = X p (r*t)

namespace Satchel
variable {X : b.Itinerary s} {k : ℝ}

lemma scale (h : b.Satchel X k) {a : ℝ} (ha : 0 < a) :
    b.Satchel (s := s) (fun p t => X p (a*t)) (a*k) := by
  intro r hr
  obtain ⟨y,l,e⟩ := h (a*r) (mul_pos ha hr)
  rw [← mul_assoc, mul_comm r a]
  exact ⟨y,l,fun p t ht => by rw [e p t ht, mul_assoc]⟩

variable [VerticalSystem] {S : Story.Schedule}

lemma trip (good : b.Valid S) {x : (d.raw E).Path s} (h : (d.menu S E).cap s x k) :
    b.Satchel (s := s) (fun p t => b.W.take p s (fun j => x p j.n j.ω j.m t)) k := by
  intro r hr
  have h' := good.press.menu.scale h r hr
  exact ⟨_,good.offers h',good.spoke h'⟩

lemma trivial (good : b.Valid S) : b.Satchel (s := s) 0 0 := by
  intro r _
  rw [mul_zero]
  refine ⟨0,b.req.zero _,fun p t _ => ?_⟩
  let : (b.W.M p).Cone := good.problem.cone p
  change (b.W.solar p) (dilate t (0 : b.W.M p (b.L.sensorRow s))) = 0
  rw [dilate_zero, ← dist_eq_zero, (b.W.solar p).dist_zero, dist_self]

lemma pair (good : b.Valid S) (h : b.Satchel X k) {Y : b.Itinerary u} {l} (g : b.Satchel Y l) :
    b.Satchel (s := s ⋄₉ u) (fun p t =>
      (b.W.T p).act (b.L.sensorMul s u) ((b.W.T p).mul (X p t) (Y p t))) (k+l) := by
  intro r hr
  obtain ⟨x,x₁,x₂⟩ := h r hr
  obtain ⟨y,y₁,y₂⟩ := g r hr
  rw [mul_add]
  refine ⟨_,b.req.mul x₁ y₁,fun p t ht => ?_⟩
  let : (b.W.M p).Cone := good.problem.cone p
  rw [← LMS.act_dilate, ← LMS.mul_dilate, (b.W.solar p).map_act, (b.W.solar p).map_mul,
    x₂ p t ht, y₂ p t ht]

end Satchel
end Booth
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
