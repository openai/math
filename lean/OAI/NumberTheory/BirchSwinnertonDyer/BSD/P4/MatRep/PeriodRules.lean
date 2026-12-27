module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PeriodRuleImpl

/-!
# Properties of crystalline columns
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open BSD.Common BSD.Common.Hodge Disk
open scoped _root_.Matrix

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X : LocalRep p ι} {Y : LocalRep p κ}
  {B : MIso ι ι (Mer p)} {C : MIso κ κ (Mer p)}
  {j k : ℤ} {R S : Type} [CommRing R] [CommRing S] {f : AInf p →+* R}

namespace IsFrame
variable (h : X.IsFrame j B)
  (hp : IsUnit (p : R)) (hz : IsNilpotent (f (AInf.z p)))
include h hp hz

lemma map_period (g : R →+* S) (v : X.DC) :
    g ∘ X.period j B f v = X.period j B (g.comp f) v := by
  exact map_period_proof h hp hz g v

lemma period_smul (c : ℤ_[p]) (v : X.DC) :
    X.period j B f ((c : ℚ_[p]) • v) =
      f (algebraMap _ _ c) • X.period j B f v := by
  exact period_smul_proof h hp hz c v

lemma exists_periodIso (hX : X.IsCris) (b : Module.Basis κ ℚ_[p] X.DC) :
    ∃ e : MIso ι κ R, ∀ i l, e.val l i = X.period j B f (b i) l := by
  exact exists_periodIso_proof h hp hz hX b

end IsFrame

lemma IsEquivariant.period {A : Matrix κ ι ℤ_[p]} (hA : X.IsEquivariant Y A)
    (h : X.IsFrame j B) (h' : Y.IsFrame k C) {F : Matrix κ ι (AInf p)} {w : AInf p}
    (hF : F.map (Mer.of p) =
      Mer.of p w • (C.inv * A.map (algebraMap _ (Mer p)) * B.val))
    (hp : IsUnit (p : R)) (hz : IsNilpotent (f (AInf.z p))) (v : X.DC) :
    F.map f *ᵥ X.period j B f v =
      f w • Y.period k C f (Cris.map (base p) hA.Vhom v) := by
  exact IsEquivariant.period_proof hA h h' hF hp hz v

lemma IsFrame.period_pure (h : X.IsFrame j B) (hp : IsUnit (p : R))
    (hz : IsNilpotent (f (AInf.z p))) {v : X.DC} {x : ι → ℤ_[p]}
    (hv : v.val = Periods.pure p _ (algebraMap _ _ ∘ x)) {a : ι → AInf p}
    (ha : Mer.of p ∘ a = B.inv *ᵥ (algebraMap _ _ ∘ x)) :
    X.period j B f v = f ∘ a := by
  exact IsFrame.period_pure_proof h hp hz hv ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
