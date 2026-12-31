module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirShell
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.DraftCurve

/-!
# Digit-wave stream
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set
open scoped NNReal
open Measurements Digit

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]
variable {Z : Type} {r : Range}
variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Filter Epoch

variable (xs : List (Note p D Z r))

lemma braced :
    ∀ᶠ s in atTop, ∀ z, Braced (packet xs z) (reach s) := by
  have h : ∀ᶠ s in atTop, ∀ x ∈ xs, ∀ a b,
      x.w.full a ≤ x.w.full b + reach s * |a-b| := by
    refine (eventually_all_finite xs.finite_toSet).mpr fun x _ => ?_
    obtain ⟨K,k⟩ := x.w.full_lip
    filter_upwards [reach_top.eventually (eventually_ge_atTop (K : ℝ))] with s hs a b
    have v := k.dist_le_mul a b
    rw [Real.dist_eq,Real.dist_eq] at v
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans
      (v.trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _))))
  filter_upwards [reach_top.eventually (eventually_ge_atTop r.base),h] with s hs k z
  refine ⟨hs,fun y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  rw [depth]
  exact fun _ _ => k x hx _ _

variable {N : Type} [Nontrivial N] [VerticalSystem] [Finite D]
variable (e : Epoch p N)

def draft (v : ℕ → Z) := e.sketch (fun s => packet xs (v s))

variable [PacketAPI] [PeriodAPI] [PPower p D]

lemma mild (hr : r.Octave p) : ∃ C, ∀ v,
    e.Tame (fun _ => 1) (draft xs e v) ∧ ∃ d ≤ C,
      e.Curve (fun _ => 1) (draft xs e v) e.blank d ∧
      e.Curve (fun _ => 1) e.blank (draft xs e v) d := by
  obtain ⟨B,hB⟩ := window xs
  obtain ⟨C,hC⟩ := e.moderate (D := D) B
  exact ⟨C,fun _ => hC _ (fun _ => valid xs hr _) (fun _ => hB _) ((braced xs).mono fun _ h => h _)⟩

lemma etch (hr : r.Octave p) (z) :
    e.Etch (draft xs e (fun _ => z)) (lattice xs z) := by
  obtain ⟨B,hB⟩ := window xs
  refine e.etch ⟨fun _ => valid xs hr _,⟨B,hB z,fun _ => hB _⟩,?_⟩ ((braced xs).mono fun _ h => h _)
  exact tendsto_const_nhds.congr fun _ => ((physical p D).rank_self (shell xs z)).symm

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
