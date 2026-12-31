module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Label
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Folio

/-!
# Schedule of Gear tests
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio Filter
open scoped Classical

variable {K : Type} [Group K] [TopologicalSpace K]

def following (l : ℕ → Label K) (k : ℕ → ℕ) : ℕ → ℕ :=
  fun n => (l n).next (k n)

structure Drive (l : ℕ → Label K) (k : ℕ → ℕ) : Prop where
  swift : swift k
  reaches : ∀ᶠ n in uf.f, n ≤ 10 * dy (k n)
  valid : ∀ᶠ n in uf.f, (l n).Valid
  cheap : ∃ U C, ∀ᶠ n in uf.f, (l n).Cheap U C (dy (k n))

variable (I : Batch)

@[no_expose] def path (l : ℕ → Label K) : HS I K :=
  if h : SeamFit (fun n (_ : I n) => (l n).e) then HS.mk _ h else 0

lemma path_draw {l : ℕ → Label K} (h : SeamFit (fun n (_ : I n) => (l n).e)) :
    Draw (path I l) (fun n _ => (l n).e) := by
  rw [path, dite_eq_left h]; exact HS.draw_mk ..

def pace (k : ℕ → ℕ) := hrate I (fun n => dy (k n))

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def fee (S : Finset (Place ℚ)) (x : ℕ) (k : ℕ → ℕ) : HD I K :=
  mark x (HP.stamp S (pace I k ^ 10))

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
