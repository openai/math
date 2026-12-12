/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Analysis.Analytic.Order
Copyright (c) 2022 Vincent Beffara. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Beffara, Stefan Kebekus
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.DerivativeBounds
public import Mathlib.Analysis.Analytic.Order

/-!
# Descent on the external disc
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Nonstandard
namespace SmallDisc

section

variable [M : World]

abbrev Temp := ★(ℂ → ℂ)
abbrev Height := ★ℕ∞
abbrev peak : Height := ☆((⊤ : ℕ∞))
abbrev rank (f : Temp) : Height := ☆(analyticOrderAt f 0)

structure OrderLaws (M : World) : Prop where
  linear : HasLinearOrder M ℕ∞
  max (i) : i ≤ peak
  le_add (i j : Height) : j ≤ i + j
  prime (i j) : i + j = peak → i = peak ∨ j = peak

variable [Arith M]
variable (p : ★ℝ → Prop)

abbrev Patch := {z // InSmallDisc p z}
abbrev DiscFunction := Patch p → ★ℂ
def line (f : Temp) : DiscFunction p := fun w => notate f w.1
def note (f : Temp) : DiscFunction p := fun w => writeD f w.1
def pin : Patch p := ⟨0,wet_zero p⟩

structure Axes : Prop where
  const {x} : Holds p x → ∃ f, Drop p f ∧ line p f = (fun _ => x) ∧ note p f = 0
  zero : ∃ f, Drop p f ∧ line p f = 0 ∧ rank f = peak
  coord : ∃ f, Drop p f ∧ line p f = Subtype.val ∧ note p f = 1

structure Arithmetic : Prop where
  add {f g} : Drop p f → Drop p g →
    ∃ h, Drop p h ∧ line p h = line p f + line p g ∧ note p h = note p f + note p g ∧
      min (rank f) (rank g) ≤ rank h
  mul {f g} : Drop p f → Drop p g →
    ∃ h, Drop p h ∧ line p h = line p f * line p g ∧
      note p h = line p f * note p g + line p g * note p f ∧ rank h = rank f + rank g

structure Closure : Prop where
  slope {f} : Drop p f → ∃ g, Drop p g ∧ ∀ z,
    line p f z - line p f (pin p) = z.1 * line p g z
  unit {f} : Drop p f → line p f (pin p) = 1 → ∃ g, Drop p g ∧ line p f * line p g = 1
  derive {f} : Drop p f → ∃ g, Drop p g ∧ line p g = note p f ∧
    (line p f (pin p) = 0 → rank f ≠ peak → rank g < rank f)

structure Descent : Prop where
  high {f} : Drop p f → rank f = peak → line p f = 0
  unique {f g} : line p f = line p g → note p f = note p g ∧ rank f = rank g

structure Clear : Prop extends OrderLaws M, Axes p, Arithmetic p, Closure p, Descent p

def Deep : Prop := ∃ r : ★ℝ, 0 < r ∧ Mist p r

end

theorem peaks : ∀ᵂ M, OrderLaws M := by
  eventually M =>
  exact {
    linear := ‡(HasLinearOrder.event ℕ∞)
    max := by transfer; simp
    le_add := by transfer; simp
    prime := by transfer; simp
  }

theorem axes : ∀ᵂ M, ∀ p, [Alcove p] → Axes p := by
  eventually M =>
  intro p _
  constructor
  · intro x hx
    refine ⟨☆(fun _ => x),⟨?_,?_⟩,?_,?_⟩
    · intro z _
      transfer; exact analyticAt_const
    · intro z _
      have e : notate ☆(fun _ : ℂ => x) z = x := by transfer; rfl
      rwa [e]
    · funext z; unfold line; transfer; rfl
    · funext z; simp only [note,Pi.zero_apply]; transfer; simp
  · refine ⟨☆0,⟨?_,?_⟩,?_,?_⟩
    · intro z _
      transfer; exact analyticAt_const
    · intro z _
      have e : notate ☆((0 : ℂ → ℂ)) z = 0 := by transfer; rfl
      rw [e]
      exact Holds.zero
    · funext z; simp only [line,Pi.zero_apply]; transfer; rfl
    · transfer; rw [analyticOrderAt_eq_top]; exact Filter.Eventually.of_forall (fun _ => rfl)
  · refine ⟨☆id,⟨?_,?_⟩,?_,?_⟩
    · intro z _
      transfer; exact analyticAt_id
    · intro z hz
      have e : notate ☆(@id ℂ) z = z := by transfer; rfl
      rw [e]; exact hz.relax Mist.cheaper
    · funext z; unfold line; transfer; rfl
    · funext z; simp only [note,Pi.one_apply]; transfer; simp

theorem arithmetic : ∀ᵂ M, ∀ p, [Alcove p] → Arithmetic p := by
  eventually M =>
  intro p _
  constructor
  · intro f g a b
    have e z : notate ☆(f+g) z = notate f z + notate g z := by transfer; rfl
    refine ⟨☆(f + g), ⟨?_,?_⟩, funext fun _ => e _, ?_, ?_⟩
    · intro z hz
      transfer [a.hol hz,b.hol hz]; exact AnalyticAt.add ‹_› ‹_›
    · intro z hz
      rw [e]; exact (a.soft hz).add (b.soft hz)
    · funext z; simp only [note,Pi.add_apply]
      have c := a.hol z.2
      have d := b.hol z.2
      transfer [c,d]
      exact deriv_add c.differentiableAt d.differentiableAt
    · transfer; exact le_analyticOrderAt_add
  · intro f g a b
    have e z : notate ☆(f*g) z = notate f z * notate g z := by transfer; rfl
    refine ⟨☆(f * g), ⟨?_,?_⟩, funext fun _ => e _, ?_, ?_⟩
    · intro z hz
      transfer [a.hol hz,b.hol hz]; exact AnalyticAt.mul ‹_› ‹_›
    · intro z hz
      rw [e]; exact (a.soft hz).mul (b.soft hz)
    · funext z; simp only [note,line,Pi.add_apply,Pi.mul_apply]
      have c := a.hol z.2
      have d := b.hol z.2
      transfer [c,d]
      rw [deriv_mul c.differentiableAt d.differentiableAt]; ring
    · transfer [a.hol (wet_zero p),b.hol (wet_zero p)]
      exact analyticOrderAt_mul ‹_› ‹_›

theorem closure : ∀ᵂ M, ∀ p, [Alcove p] → Closure p := by
  eventually M =>
  intro p _
  constructor
  · intro f a
    obtain ⟨_,b,e⟩ := ‡drop_div a
    exact ⟨_,b,fun z => e z.1⟩
  · intro f a t
    obtain ⟨_,b,e⟩ := ‡drop_inv a t
    exact ⟨_,b,funext fun z => e z.2⟩
  · intro f a
    have e z : notate ☆(deriv f) z = writeD f z := by transfer; rfl
    refine ⟨_,⟨?_,?_⟩,funext (fun _ => e _),?_⟩
    · intro z hz
      transfer [a.hol hz]; exact AnalyticAt.deriv ‹_›
    · intro z hz
      rw [e]
      exact ‡drop_writeD a hz
    · change notate f 0 = 0 → _
      have c := a.hol (wet_zero p)
      transfer [c]
      intro h
      have eq : analyticOrderAt (deriv f) 0 + 1 = analyticOrderAt f 0 := by
        simpa [h] using c.analyticOrderAt_deriv_add_one
      rw [←eq]
      cases analyticOrderAt (deriv f) 0 with
      | top => simp
      | coe n => intro _; exact_mod_cast Nat.lt_succ_self n

open Filter Topology Metric

theorem descent : ∀ᵂ M, ∀ p, [Alcove p] → Deep p → Descent p := by
  eventually M =>
  intro p _
  rintro ⟨r,h,k⟩
  constructor
  · intro f a e
    funext w
    rcases w with ⟨x,hx⟩
    change notate f x = 0
    have b (z : ★ℂ) (hz : cnorm z ≤ cnorm x) : ☆(AnalyticAt ℂ f z) :=
      a.hol (Mist.mono hx hz)
    transfer [b,e]
    have t : AnalyticOnNhd ℂ f (closedBall 0 ‖x‖) := fun z hz => b z (by simpa using hz)
    exact t.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected
      (by simp) (analyticOrderAt_eq_top.mp e) (by simp)
  · intro f g e
    have b (x : ★ℂ) (hx : InSmallDisc p x) : ☆(f =ᶠ[𝓝 x] g) := by
      have c (z : ★ℂ) (hz : cnorm (z - x) < r) : notate f z = notate g z :=
        congrFun e ⟨z, by
          rw [← sub_add_cancel z x]
          exact (show InSmallDisc p (z-x) from k.mono hz.le).add hx⟩
      transfer [c,h]
      exact eventually_of_mem (ball_mem_nhds x h) fun z hz => c z (by rwa [← dist_eq_norm_sub])
    constructor
    · funext z; unfold note
      transfer [b _ z.2]; exact EventuallyEq.deriv_eq ‹_›
    · transfer [b _ (wet_zero p)]
      exact analyticOrderAt_congr ‹_›

theorem clear : ∀ᵂ M, ∀ p, [Alcove p] → Deep p → Clear p := by
  eventually M =>
  intro p _ h
  exact {
    toOrderLaws := ‡peaks
    toAxes := ‡axes p
    toArithmetic := ‡arithmetic p
    toClosure := ‡closure p
    toDescent := ‡descent p h
  }

end SmallDisc
end OAI.AlgebraicGeometry.ZilberPink.Availability
