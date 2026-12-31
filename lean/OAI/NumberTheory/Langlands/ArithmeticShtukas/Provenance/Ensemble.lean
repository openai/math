module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Telegram
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Contest

/-!
# Explicit fraction criterion + kernels in movements, at the era level
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications PIT Emission Supply Filter

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Costume.Yearly E S} {v : ∀ i, (x i).View}
variable {y : Costume.Yearly E T} {w : ∀ j, (y j).View}

variable (Z : ∀ i, Chime (x i) (v i) y w)

abbrev score : Exam (x.years v) (y.years w) :=
  fun i => telegram (Z i)

variable [Serre.Available.{0}]
variable {U : UFrame I} {V : UFrame J} {b : U.Branch V}

def Ensemble (k : Shift (x.years v) b (y.years w)) : Prop :=
  ∀ᶠ i in U.f, (Z i).Valid (b.over i) ∧ Sounding (Z i) (k.coil i)

variable {Z} {k : Shift (x.years v) b (y.years w)}

lemma Ensemble.passes (h : Ensemble Z k) : Passes k (score Z) := by
  filter_upwards [h] with i e
  exact fun t n c => e.2.tests t n c.accept

lemma Ensemble.hears (h : Ensemble Z k)
    {p : (x.years v).Buttons} {q : (y.years w).Buttons} {s : ℕ → ℕ}
    {F : Face} {m : S.Records} {n : T.Records} {r : ℝ} (a : k.Air p q s F m n r) :
    ∀ᶠ i in U.f,
      (m i).Sound ∧
      (∀ᶠ j in (b.over i).f, (n j).Sound ∧ (m i).tray = (n j).tray) ∧
      Melody (Z i) (m i) n := by
  filter_upwards [h, contests a] with _ e c
  exact ⟨c.src, c.tgt, e.2.melody _ _ c.accept⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
