module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bunch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord.ChordPass

/-!
# Uniform star debit from chord guards

Use pins on two distinct fibers to move arbitrary amounts from any
bounded-span leaf constraint to the root. Cost linear in height and
payout.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R] {P : Packets K} {b : ℕ → ℝ}
  {F : Fabric R (Paint K)}
  (g : F.Loom (P.bed b) (shortRoad K)) (c : F.Chord)

include g c

theorem strum (T : ℝ) (n : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃i j⦄, i ≠ j → ∀ ⦃p : Seam K⦄, 0 ≤ p →
      (∀ z, p z ≠ 0 → |z.1.toAdd| ≤ T) →
      ∀ ⦃H⦄, (∀ z, p z ≤ H) →
      ∀ ⦃x : ℝ⦄, 0 ≤ x →
      F.Debit (P.bed b) (seam i j p)
        (Finsupp.single i (-x) + Finsupp.single j (C * (H+x))) := by
  refine c.strum g.covered g.ok ?_ T n
  intro j i ne p pn pc x hx
  have tree : Arbor {seam j i p} {j} (insert j {i}) :=
    by simpa using Arbor.add (i:=i) (j:=j) (u:={i}) Arbor.nil (by simp) (by simpa)
          ⟨pn,pc⟩
  exact tree.mono_dot g.reg (by simpa using ne.symm) hx

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
