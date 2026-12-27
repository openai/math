module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.PeriodBridge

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


lemma IsFrame.eval_series (h : X.IsFrame j B) {c : Cut p} (le : c.j ≤ j) (g : c.D →+* R)
    (hz : IsNilpotent ((g.comp c.of) (AInf.z p))) (v : X.DC) :
    g ∘ X.series c B v = X.period j B (g.comp c.of) v := by
  rw [period_eq]; exact h.periodImpl_eq le g hz v

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Cut.factor (c : Cut p)
    (hp : IsUnit (p : R)) (hz : IsNilpotent (f (AInf.z p))) :
    ∃ g : c.D →+* R, g.comp c.of = f :=
  c.visible_z.thick.exists_extend c.visible_z.reg f hp hz

namespace IsFrame
variable (h : X.IsFrame j B)
  (hp : IsUnit (p : R)) (hz : IsNilpotent (f (AInf.z p)))
include h hp hz

lemma map_period_proof (g : R →+* S) (v : X.DC) :
    g ∘ X.period j B f v = X.period j B (g.comp f) v := by
  obtain ⟨l, rfl⟩ := (Cut.least p j).factor hp hz
  rw [← h.eval_series le_rfl l hz, ← RingHom.comp_assoc,
    ← h.eval_series le_rfl (g.comp l) (hz.map g)]
  rfl

lemma period_smul_proof (c : ℤ_[p]) (v : X.DC) :
    X.period j B f ((c : ℚ_[p]) • v) =
      f (algebraMap _ _ c) • X.period j B f v := by
  obtain ⟨l, rfl⟩ := (Cut.least p j).factor hp hz
  rw [← h.eval_series le_rfl l hz, ← h.eval_series le_rfl l hz, map_smul]
  funext i
  rw [Function.comp_apply, Pi.smul_apply, Algebra.smul_def, map_mul]
  rw [show (c : ℚ_[p]) = algebraMap _ _ c from rfl, ← IsScalarTower.algebraMap_apply]
  rfl

lemma exists_periodIso_proof (hX : X.IsCris) (b : Module.Basis κ ℚ_[p] X.DC) :
    ∃ e : MIso ι κ R, ∀ i l, e.val l i = X.period j B f (b i) l := by
  obtain ⟨l, rfl⟩ := (Cut.least p j).factor hp hz
  obtain ⟨F, e⟩ := h.exists_seriesIso (c := Cut.least p j) le_rfl hX b
  exact ⟨F.map l, fun i m => by rw [← h.eval_series le_rfl l hz, ← e]; rfl⟩

end IsFrame

lemma IsEquivariant.period_proof {A : Matrix κ ι ℤ_[p]} (hA : X.IsEquivariant Y A)
    (h : X.IsFrame j B) (h' : Y.IsFrame k C) {F : Matrix κ ι (AInf p)} {w : AInf p}
    (hF : F.map (Mer.of p) =
      Mer.of p w • (C.inv * A.map (algebraMap _ (Mer p)) * B.val))
    (hp : IsUnit (p : R)) (hz : IsNilpotent (f (AInf.z p))) (v : X.DC) :
    F.map f *ᵥ X.period j B f v =
      f w • Y.period k C f (Cris.map (base p) hA.Vhom v) := by
  let c := Cut.least p (min j k)
  have le : c.j ≤ j := min_le_left _ _
  have le' : c.j ≤ k := min_le_right _ _
  obtain ⟨l, rfl⟩ := c.factor hp hz
  rw [← h.eval_series le l hz, ← h'.eval_series le' l hz]
  exact (map_mulVec_eq l (M := F.map c.of)).mp
    (congrArg (fun u => l ∘ u) (hA.series_clear h h' hF le le' v))

lemma IsFrame.period_pure_proof (h : X.IsFrame j B) (hp : IsUnit (p : R))
    (hz : IsNilpotent (f (AInf.z p))) {v : X.DC} {x : ι → ℤ_[p]}
    (hv : v.val = Periods.pure p _ (algebraMap _ _ ∘ x)) {a : ι → AInf p}
    (ha : Mer.of p ∘ a = B.inv *ᵥ (algebraMap _ _ ∘ x)) :
    X.period j B f v = f ∘ a := by
  obtain ⟨l, rfl⟩ := (Cut.least p j).factor hp hz
  rw [← h.eval_series le_rfl l hz, h.series_pure le_rfl hv ha]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
