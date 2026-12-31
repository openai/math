module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Storm

/-! # Narrow-width conclusion (permanent quay, fee system and accepted carriers) -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {y : Yard s} {L : Lock y} {m : L.Officers}
open Topology

/-- A carrier. -/
structure Sight {L : Lock y} (m : L.Officers) where
  c : Pilot m
  B : L.Wire
  Z : (L.pier m).C.Obj
  t : c.seat B ⟶ Z

def Sight.Storm (t : Sight m) (q : Sirocco) (P : K) (u : (L.pier m).Rate) : Prop :=
  Jewel.Storm q P t.c u t.t

structure Quay (y : Yard s) where
  I : Type
  U : UFrame I
  m : (show Theme I from fun _ => y.g).Records

namespace Quay
variable (x : Quay y)

abbrev lock (d : Duration) : Lock y := ⟨x.I, x.U, fun _ => d⟩
abbrev captain (d : Duration) : (x.lock d).Officers := x.m
abbrev pier (d : Duration) := (x.lock d).pier (x.captain d)
abbrev Fee := ∀ d, (x.pier d).Rate
abbrev Test := ∀ d, Sight (x.captain d) → Prop

/-- Narrow-width conclusion at this quay, for this system of fees
and this family of carriers. -/
def Badge (u : x.Fee) (A : x.Test) : Prop :=
  ∀ (P : K) {lo hi δ : ℝ}, -3 / 4 ≤ lo → lo < hi → hi ≤ -1 / 4 → 0 < δ →
    ∀ᶠ α in 𝓝[>] (0 : ℝ), ∃ h : α ∈ Set.Ioo 0 1, ∃ ε > 0,
      ∀ d : Duration, d.val < ε → ∀ t, A d t →
        ¬ t.Storm ⟨α, h.2.le, δ * α, lo, hi⟩ P (u d)

theorem Badge.quiet {x : Quay y} {u : x.Fee} {A : x.Test} (h : x.Badge u A)
    {δ : ℝ} (δ0 : 0 < δ) :
    ∃ ε > 0, ∀ d : Duration, d.val < ε → ∀ t, A d t → |u d t.Z| < δ := by
  obtain ⟨α, hα, ε, hε, small⟩ := (h (0 : K) le_rfl (by norm_num) le_rfl δ0).exists
  refine ⟨ε, hε, fun d dε t ht => lt_trans ?_ (mul_lt_of_lt_one_right δ0 hα.2)⟩
  exact lt_of_not_ge fun he => small d dε t ht (.inl he)

end Quay
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
