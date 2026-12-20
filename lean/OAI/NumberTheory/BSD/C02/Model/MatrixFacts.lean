module
public import OAI.NumberTheory.BSD.C02.Model.Local
public import OAI.NumberTheory.BSD.C02.Tape.Tint
public import OAI.NumberTheory.BSD.C02.Tape.Write

/-!
# Slot action of matrices

Field inclusion and scalar action on slots; vanishing for entries
in the precision ideal at the selected places. Also an additional
short-range estimate for the radix action between boxes of
different thickness.
-/

public section
set_option autoImplicit false

open Filter Topology

namespace OAI.NumberTheory.BSD.C02

class MatrixFacts : Prop where
  /-- Compatibility with field inclusion and multiplication. -/
  slot_expand {K F : NF} {v : K.Pl} (T : Tower v)
      (leF : F ≤ K) {s} {X Y : Coord s} (k : ℕ)
      (B : Box) (D : ℝ) {A : Finset K.Gal} {A' : Finset F.Gal}
      {a : Tbl X Y ℂ} (ha : a.Intg K) (hc : ∀ σ ∈ A, NF.res leF σ ∈ A') :
    T.slot leF Y k B A' D ≤
      (T.slot le_rfl X k B A D).comap (a.expand K F)

  slot_expand_killed {K : NF} {v : K.Pl} (T : Tower v)
      {s} {X Y : Coord s} (k : ℕ)
      (B : Box) (D : ℝ) {A : Finset K.Gal}
      {a : Tbl X Y ℂ} (ha : a.Intg K)
      (hz : ∀ σ ∈ A, ∀ᶠ n in divF, ∀ i j,
        ‖(v.twist σ).lift (a n i j)‖ ≤ ((v.1.val : ℝ) ^ (n.val * k))⁻¹) :
    (T.slot le_rfl X k B A D).comap (a.expand K K) = ⊤

  slot_radix_le {K F : NF} {v : K.Pl} (T : Tower v)
      (leF : F ≤ K) {s} (X : Coord s) (k : ℕ)
      {B B' : Box} (A : Finset F.Gal) {D t : ℝ} (e : ℕ+ → ℕ)
      (ht : Tendsto (fun n => (e n : ℝ) * Real.log v.1.val / n) divF (𝓝 t))
      (hb : B'.band = B.band) (hh : B'.h ≤ B.h)
      (hd : D < (t - (B.h - B'.h) * Real.log v.1.val) * B.band.lower) :
    T.slot leF X k B' A D ≤
      (T.slot leF X k B A D).comap (Tbl.scalar _ (fun n => (v.1.val : ℤ)^e n))

namespace Tower
export MatrixFacts (slot_expand slot_expand_killed slot_radix_le)

lemma slot_expand_self [MatrixFacts] {K : NF} {v : K.Pl} (T : Tower v)
    {s} {X Y : Coord s} (k : ℕ) (B : Box) (D : ℝ) (A : Finset K.Gal)
    {a : Tbl X Y ℂ} (ha : a.Intg K) :
    T.slot le_rfl Y k B A D ≤
      (T.slot le_rfl X k B A D).comap (a.expand K K) :=
  T.slot_expand le_rfl k B D ha (by simp)

end Tower
end OAI.NumberTheory.BSD.C02
