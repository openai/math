module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Barn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings
import Mathlib.Tactic.IrreducibleDef

/-!
# Palette criteria
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Realization.Digits

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable (R : Realization)

variable {R}

/-- Digit recovery (standardness). -/
theorem standard_of_sequence (f : Word R)
    (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    (td : Tendsto d atTop atTop) (a : ∀ i, Bin R (d i))
    (h : ∀ i, (Paint R (d i)).Good (a i)) (c : CloseTo d (fun _ => snap _ f) a) :
    Standard f := by
  apply standard_of_shadows
  exact shadows_joint (fun _ _ => Paint R _) f d td a (fun i => by rw [joint_paint]; exact h i) c

namespace Season

variable (b : Season R) {S : Set ℝ} {p : Nat.Primes} {κ : Coil R p} {f : R.W.Λ}

theorem rational_fixed_iff :
    f ∈ b.rational S ↔ f ∈ b.rational Set.univ ∧
      OnCountable S (fun U => Still R U (R.W.act f)) := by
  rw [b.mem_rational,b.mem_rational]
  refine ⟨fun h => ⟨(b.mono (Set.subset_univ _)).2 h,
    (b.rat_small h).imp fun _ _ hf => (b.fixed _).2 hf⟩, ?_⟩
  rintro ⟨h,U,c,u,t⟩
  exact (b.mono u).2 (b.rat_of_fixed c h t)

theorem rational_standard (h : f ∈ b.rational S) : Standard (R.W.act f) :=
  (b.paint S).2 (b.mem_rational.mp h)

theorem rational_acts (h : f ∈ b.rational S) (a : κ.Acts (R.W.act f)) (j : ℕ) :
    κ.entry j ∈ (b.system _ S).maps := by
  rw [b.system_prime]
  exact (b.firm S).acts (b.mem_rational.mp h) a j

theorem ink_mem (m : ℕ) [NeZero m] {g : Word R} (h : g ∈ (b.assign S).2)
    (i : Integral g) :
    ink m i ∈ (b.system _ S).maps := by
  refine b.mem_system.mpr fun p => ?_
  rw [ink_red]
  exact (b.firm S).acts h (integralCoil_acts p i) _

/-- Recovery: the compatible-tower case. -/
theorem finite_of_tracks
    (h : Tracks (fun j => (b.system (p.val ^ j) S).Good) κ) (j : ℕ) :
    κ.entry j ∈ (b.system _ S).maps := by
  simp only [b.system_prime] at h ⊢
  exact (b.firm S).tracks h j

/-- Recovery: the integral-operator case. -/
theorem rational_of_sequence (i : Integral (R.W.act f))
    (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    (td : Tendsto d atTop atTop) (a : ∀ i, Bin R (d i))
    (h : ∀ i, (b.system (d i) S).Good (a i)) (c : CloseTo d (fun _ => snap _ (R.W.act f)) a) :
    f ∈ b.rational S :=
  b.mem_rational.mpr ((b.firm S).shadows i
    (shadows_joint (b.assign S).1 _ d td a h c))

theorem display_iff :
    R.W.act f ∈ screen b.w (fun q => ((b.system (q.val^1) S).maps : Set _))
      (R.W.act '' (b.rational S : Set R.W.Λ)) ↔ f ∈ b.rational S := by
  simp only [b.system_prime]
  exact b.screen_iff


theorem real_red (m : ℕ) [NeZero m] {x : End R.W.arch} {y : At R 0}
    (h : Lat.HasDisc R.W R.W x.asHom y.asHom)
    (hx : x ∈ b.real S) :
    R.red (dvd_zero m) y ∈ (b.system m S).maps := by
  let g : Word R := End.of (show R.W ⟶ R.W from ⟨x.asHom,h.rational⟩)
  have i : Integral g := ⟨y.asHom,h⟩
  have e : g.asHom.disc i = y.asHom := Lat.Hom.disc_eq i h
  have t := b.ink_mem m ((b.firm S).hearth i hx) i
  rw [ink,e] at t
  exact t

lemma snap_A (m : ℕ) (x : R.A) :
    snap m (R.W.act (R.W.toΛ x)) = picture (R.reduce m x) := by
  rw [← R.red_reduce (dvd_zero m),reduce_zero]
  exact snap_ink m (f := R.W.act (R.W.toΛ x)) (R.W.integral_actA x)

theorem sequence_A (d : ℕ → ℕ) [∀ i, NeZero (d i)] (td : Tendsto d atTop atTop)
    {x : R.A} (h : ∀ i, R.reduce (d i) x ∈ (b.system _ S).maps) :
    R.W.toΛ x ∈ b.rational S :=
  b.rational_of_sequence (R.W.integral_actA x) d td _
    (fun i => by rw [snap_A]; exact h i) (closeTo_self ..)

end Season

end BSD.P2.Realization.Digits

namespace BSD.P2.Realization

def program (R : Realization) : Digits.Season R where
  w := Digits.chosen
  guard := true

-- These projections are irreducible so kernel replay preserves the abstraction
-- used by the support lemmas. ContractAccess provides their defining equations.

/-- The real operators supported on each set of axes in the chosen program. -/
irreducible_def programReal (R : Realization) := R.program.real

/-- The relations on `Wmod m` supported on each set of axes in the chosen program. -/
irreducible_def programSystem (R : Realization) (m : ℕ) [NeZero m] :=
  R.program.system m

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
