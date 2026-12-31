module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Honor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Coast
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Coast
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Plain
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lit

/-!
# Good booths on a coast
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
variable {b : Spark g} {A : Face}
  {s : Stage g.d.N} {y : s.Packet} {k : s.Packet → ℤ} {z : Cyc.Pt p}

lemma Sash.coast_holds (r : Sash g l floor)
    (hk : ∀ j, 0 ≤ k j) (hz : Real.log p ≤ Cyc.v z.val) :
    r.Holds (g.coast l y k z b.colors) b.slot b.face :=
  ⟨rfl, b.slots,
    r.fits (g.bay_standard y k z) (g.coast_pale_lag l _ (fun j _ => hk j) hz _)⟩

lemma Spark.Short.coast_fits (h : b.Short) (le : b.face ⊆ A) :
    (g.coast l y k z b.colors).Fits A :=
  Config.plain_fits (g.bay_standard y k z) (Service.spark_lights p h le).range

end OAI.NumberTheory.Langlands.ArithmeticShtukas
