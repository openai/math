module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Ell.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Independence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Result
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Beacon

/-!
# Joint independence of columns and higher values
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped _root_.Topology

open Common Extension Ell

/-- Such extensions always exist, via modularity and the
Eisenstein regulator construction. -/
theorem exists_coordinates (E : EC ℚ) {m : ℕ} (hm : 2 ≤ m) :
    ∃ u : Extension (kernel E m), u.Nonsplit ∧
      ∃ y, u.Coordinates (plateField 2) ![E.L m, y] := by
  obtain _|n := m
  · omega
  obtain ⟨b⟩ := beacon E n (by omega)
  exact ⟨b.ext, b.nonsplit, b.coordinates⟩

/-! ## Joint independence -/

variable {ι : Type*} {b : ℕ} (hb : 2 ≤ b)
  (E : ι → EC ℚ) (m : ι → ℕ) (hm : ∀ i, b ≤ m i)
  (hd : Pairwise fun i j => m i = m j → ¬ (E i).toGS.Isogenous (E j).toGS)
include hb hm hd

/-- For any eligible extensions nonsplit on Galois, any coordinates:
joint independence over the exhibit field. -/
theorem joint
    (u : ∀ i, Extension (kernel (E i) (m i))) (hn : ∀ i, (u i).Nonsplit)
    (z : ι → Fin 2 → ℂ) (hz : ∀ i, (u i).Coordinates (exhibitField b) (z i)) :
    AlgebraicIndependent (exhibitField b) (fun p : ι × Fin 2 => z p.1 p.2) := by
  let S (i) : Strand b := Strand.ofWeight (u i) (hn i)
    (kernel_f _ (hb.trans (hm i))) (kernel_odd ..) (hm i) (kernel_range _ _)
  have hs : Strand.Separate S := fun _ _ h => kernel_apart _ _ (hd h)
  exact hs.independent le_rfl hz

/-- The L-values themselves. -/
theorem joint_values :
    AlgebraicIndependent (exhibitField b) (fun i => (E i).L (m i)) := by
  choose u hn hc using fun i => exists_coordinates (E i) (hb.trans (hm i))
  choose y hy using hc
  have le := (plateField_mono hb).trans ((plateField_le hb).trans (periodField_le hb))
  exact (joint hb E m hm hd u hn
    _ (fun i => (hy i).mono le)).comp (fun i => (i, 0)) (fun _ _ h => congrArg Prod.fst h)

omit hb hm hd in
theorem ai_mono {x : ι → ℂ} {K B : IntermediateField ℚ ℂ}
    (h : AlgebraicIndependent B x) (le : K ≤ B) :
    AlgebraicIndependent K x := by
  let := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsScalarTower K B ℂ := IsScalarTower.of_algebraMap_eq' rfl
  exact h.restrictScalars (algebraMap K B).injective

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
