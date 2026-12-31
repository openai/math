module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Model

/-!
# Tests by voucher allowance

An ideal of purchases costs nothing, pricing records and upgrades by a spectrum.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open scoped ENNReal
open Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N X L : Type} [Finite X]
variable {D : Data p N L} [Law D] {u : D.W} {M : Model D} [M.Good] {x : L → X}
variable [Nontrivial N] [VerticalSystem]

/-- A transaction on a symbol alphabet (as state at each scene). -/
abbrev ShopItem (p : ℕ) [Fact p.Prime] (N X : Type) [Finite X] :=
  (c : LocalScene p N) → State c.D.data X

/-- An allowance measured by a spectrum on records and polynomial upgrades. -/
structure Voucher (M : Model D) [M.Good] (u : D.W)
    (x : L → X) (ok : ShopItem p N X → Prop) : Prop where
  all {I : Type} [Finite I] (z : I → ShopItem p N X) :
    ok (fun c => ⨆ i, z i c) ↔ ∀ i, ok (z i)
  approx {z} : (∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ y, ok y ∧ ∀ c, (y c).gap (z c) ≤ ε) → ok z
  bit b (V : Set X) :
    ok (fun c => c.D.record b (bitOf V)) ↔ D.Holds u b (x ⁻¹' V)
  upgrade (a t) (P : UpgradeProgram p X) (r b) :
    ok (fun c => VerticalSystem.upgrade c P a t r b) ↔
      Bits (D.Holds u) (0,t) x ∧ ∀ hu : D.Proper u, Grade (P.output (M.spectrum hu) a t x r) b

namespace Voucher

variable {ok : ShopItem p N X → Prop} (w : Voucher M u x ok)
include w

theorem sup (y z) :
    ok (fun c => y c ⊔ z c) ↔ ok y ∧ ok z := by
  simpa [iSup_bool_eq, and_comm] using (w.all (fun i : Bool => cond i y z))

theorem mono {y z} (h : ok z) (le : ∀ c, y c ≤ z c) : ok y :=
  w.approx fun _ _ => ⟨z,h,fun c => (State.gap_eq_zero.mpr (le c)).trans_le zero_le⟩

theorem record {Y : Type} [Finite Y] (b) (f : X → Y) :
    ok (fun c => c.D.record b f) ↔ Bits (D.Holds u) b (f ∘ x) := by
  simp_rw [Scene.record_bits _ _ f]
  rw [w.all (fun u c => c.D.record b (bitOf (f ⁻¹' u)))]
  exact forall_congr' fun u => w.bit b (f ⁻¹' u)

theorem rec_id (b) : ok (fun c => c.D.record b id) ↔ Bits (D.Holds u) b x :=
  w.record b id

theorem letters {b} (h : ∀ i, D.Holds u b (x ⁻¹' {i})) : Bits (D.Holds u) b x := by
  let z (i : X) (c : LocalScene p N) := c.D.record b (bitOf {i})
  have g := (w.all z).mpr (fun i => (w.bit _ _).mpr (h i))
  refine (w.rec_id b).mp (w.mono g fun c => ?_)
  refine c.D.record_span b _ fun l l' e => ?_
  simpa using e l'

end Voucher

omit [Nontrivial N] [VerticalSystem] in
/-- In a non-proper world all algebras are zero; all grade conditions are true. -/
lemma zero_if_improper (h : ¬ D.Proper u) {t} (z : M.A u t) : z = 0 := by
  simp only [Data.Proper,not_forall,not_not] at h
  obtain ⟨s,hs⟩ := h
  have hs' : (1 : M.A u s) = 0 := by
    rw [← map_one (algebraMap (Cp p) _),← Model.Good.val_sc,BaseLaw.sc_one]
    exact eq_zero_of_grade fun b => (Model.Good.grade_val (hs b).1 b).mpr (hs b).2
  have e (c : Cp p) :
      M.rel (algebraMap (Cp p) (M.A u s) c) (algebraMap (Cp p) (M.A u t) c) :=
    Model.SpectrumLaw.rel_scalar ..
  have ht : (1 : M.A u t) = 0 := Model.Span.unique
    (by simpa [hs'] using e 1)
    (show M.rel (0 : M.A u s) (0 : M.A u t) by simpa using e 0)
  rw [← mul_one z, ht, mul_zero]

omit [Nontrivial N] [VerticalSystem] in
lemma grade_proper {t} (z : M.A u t) (b) : Grade z b ↔ (D.Proper u → Grade z b) := by
  by_cases h : D.Proper u
  · simp [h]
  · simp [zero_if_improper h z]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
