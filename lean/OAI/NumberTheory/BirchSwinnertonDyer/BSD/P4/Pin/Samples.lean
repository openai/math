module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandCat
import Mathlib.Tactic.Linarith

/-!
# Band shifts sampled at equal widths

Compatibility with transitions narrowing widths suffices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin

open CategoryTheory Wide
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]

structure Samples (X Y : Band C) (s : ℝ) where
  read (k l : ℝ) : X.B k l ⟶ Y.B (k-s) (l-s)
  narrow {k l i j} (a : i ≤ k) (b : j ≤ l) (h : j-i ≤ l-k) :
    X.tr a b ≫ read i j = read k l ≫ Y.tr (by gcongr) (by gcongr)

variable {X Y : Band C} {s : ℝ}

namespace Samples
variable (m : Samples X Y s)
variable {k l i j : ℝ}

@[reassoc]
lemma naturality (a : i ≤ k) (b : j ≤ l) :
    X.tr a b ≫ m.read i j = m.read k l ≫ Y.tr (by gcongr) (by gcongr) := by
  have bl : l ≤ l + (k-i) := by linarith
  have := X.epi_tr k bl
  rw [← cancel_epi (X.tr (le_refl k) bl), X.tr_tr_assoc, narrow _ _ _ (by linarith),
    ← Category.assoc _ (m.read k l), narrow _ _ _ (by linarith)]
  simp

def rep : Band.Rep X Y where
  Allows k i := i ≤ k-s
  mono h a b := b.trans (h.trans (by gcongr))
  exists_toll := ⟨Toll.shift s, by simp⟩
  app a b := m.read _ _ ≫ Y.tr a b
  tr_app _ _ _ _ := by rw [naturality_assoc]; simp
  app_tr _ _ _ _ := by simp

def hom : X ⟶ Y := m.rep.hom

lemma allows (a : i ≤ k-s) : m.hom.Allows k i := m.rep.allows a

lemma fits : m.hom.Fits (Toll.shift s) := fun _ => m.allows (by simp)

lemma hom_read (k l : ℝ) :
    m.hom.app (m.allows (le_refl (k-s))) (m.allows (le_refl (l-s))) = m.read k l :=
  (m.rep.hom_app (le_refl _) (le_refl _)).trans (by simp [rep])

end Samples

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin
