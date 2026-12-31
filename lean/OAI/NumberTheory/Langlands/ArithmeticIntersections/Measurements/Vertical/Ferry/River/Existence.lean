module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.River
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Common
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Carries.Basics

/-!
# Address existence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N : Type}

open Filter

universe u

variable {Ω : Type} {I : Type u} {f : Frame s}

namespace River

variable (R : River Ω I f p N) {L M : Ω → Type}
variable [∀ ω, Finite (L ω)] [∀ ω, Finite (M ω)]

variable [Nonempty I]

private lemma step {L : Type} [Finite L]
    {x : (c : FixedScene f p N) → State c.D.data L}
    (h : Exposure.Common x) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Page s p N L, ∃ hg : P.Good, ∃ r : ℝ, ∀ i,
      Carries (R.c i) (.single (o := o) P hg r) (x (R.scene i)) ε := by
  obtain ⟨K,r,h⟩ := h ε hε
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨P,hg,rfl⟩ := printed_page (h (R.scene i)).printed (h (R.scene i)).good
  exact ⟨P, hg, r, fun i => .single (c := R.c i) hg (h (R.scene i))⟩

/-- Sale with empty pin (no one-offs, no gates). -/
theorem exists_single (n : Ω → ℕ) (hn : Tendsto n R.U atTop)
    {x : (ω : Ω) → (c : FixedScene f p N) → State c.D.data (L ω)}
    (h : ∀ ω, Exposure.Common (x ω)) :
    ∃ P : (ω : Ω) → Page s p N (L ω), ∃ hg : ∀ ω, (P ω).Good, ∃ r : Ω → ℝ,
      R.Addresses (fun ω _ => .single (o := o) (P ω) (hg ω) (r ω))
        (fun ω i => x ω (R.scene i)) := by
  choose P hg r k using fun ω =>
    R.step (o := o) (h ω) (ε := 1/((n ω:ℝ)+1)) (by positivity)
  refine ⟨P,hg,r, fun ε hε => ?_⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.comp hn).eventually
    (ge_mem_nhds hε)] with ω hω i
  exact (k ω i).mono hω

theorem exists_sale (n : Ω → ℕ) (hn : Tendsto n R.U atTop)
    {x : (ω : Ω) → (c : FixedScene f p N) → State c.D.data (L ω)}
    (h : ∀ ω, Exposure.Common (x ω)) :
    ∃ S : (ω : Ω) → Sale o s p N (L ω), R.Addresses (fun ω _ => S ω) (fun ω i => x ω (R.scene i)) :=
  let ⟨_, _, _, k⟩ := R.exists_single (o := o) n hn h
  ⟨_,k⟩

end River

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
