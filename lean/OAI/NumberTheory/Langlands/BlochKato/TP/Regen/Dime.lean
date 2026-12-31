module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Turntable
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Inks
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Wage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stroke

/-!
# A feedback stroke
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Studio Local Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def dime (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (x : ℕ) : Toll K x where
  fee n := Pole.pin K (debit n)
  nn n := (Pole.pin_nonneg ..).mpr (debit_nonneg n)
  qp := by simpa [debit] using POL.qp poly_toll

open scoped Studio.Slices in
lemma dime_pay (x : ℕ) (I : Batch) (k : ℕ) :
    k • (dime K x).cost I ≤ wage := by
  have h : ∀ᶠ n in uf.f, k * toll n ≤ time n * l n ^ 22 := by
    growth unfold [toll,time,l] [huge_N]
  rw [← Nat.cast_smul_eq_nsmul (R := HB I)]
  unfold wage Toll.cost
  ultra [h] with n hn i
  dsimp only [dime,debit]
  rw [← map_smul,smul_smul,Pole.pin_le_pin]
  exact smul_le_smul_of_nonneg_right hn Pin.H_nonneg

variable {A : Aura K} {G : ℕ → Globe} {g : A.D.Gnomon G} (p : A.L.Meridian g) (x : ℕ)

def line (U : ℕ → Coef) : (A.raw U).Pen :=
  fun n => play p x (U n) n

lemma stroke (U : ℕ → Coef) : (A.raw U).Stroke (dime K x) (line p x U) :=
  fun n _ hd => p.pays x _ _ _ (record_cost _ n) hd

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
