module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Carol
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Vocalise

/-!
# Choosing the solutions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Slot Filter
open scoped NNReal
open Cap hiding Cost

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData] [Code.Phases]
variable {h : V → ℝ} {w : Widths}
variable (W : World (Chart.little K) w h)
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

variable [Module ℚ V] [Quartic] [Package] [ActorLaws]

variable {W} [W.B.Scalar] [SMulCommClass K0 W.E.R W.R] [RadAPI]
variable {z M : ℕ} [NeZero M]

theorem Yard.carol_aux (yard : Yard W c μ) (hz : w.b z = 1)
    {p : V} (hit : Paint h M p) (tiny : ∀ u, h u = 1 → Paint h M (whisper M u)) :
    ∃ car : Carol W M z, car.p = p := by
  classical
  obtain ⟨base,floor⟩ := yard.stem hz hit
  choose! bar bar_ok using fun (x : ℕ) (u : V) (hx : Singing w z x) (hu : h u = 1) =>
    yard.stem hx.2 (tiny u hu)
  choose! verse verse_ok using fun (x : ℕ) (u : V) (v : Place ℚ) (b : ℝ)
      (hx : Singing w z x) (hb : 1 ≤ b) =>
    yard.vocal hx.2 hz hx.1 hit u v hb
  exact ⟨⟨hz,p,hit,base,floor,bar,fun hx _ hu => bar_ok _ _ hx hu,
    verse,fun hx _ _ _ hb => verse_ok _ _ _ _ hx hb⟩, rfl⟩

theorem Yard.carol (yard : Yard W c μ) (hz : w.b z = 1)
    {p : V} (hit : Paint h M p) (tiny : ∀ u, h u = 1 → Paint h M (whisper M u)) :
    Nonempty (Carol W M z) :=
  (yard.carol_aux hz hit tiny).elim fun car _ => ⟨car⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
