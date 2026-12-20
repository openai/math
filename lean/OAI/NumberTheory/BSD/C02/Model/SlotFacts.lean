module
public import OAI.NumberTheory.BSD.C02.Model.Local

public section
set_option autoImplicit false

open Filter Topology

namespace OAI.NumberTheory.BSD.C02

class SlotFacts : Prop where
  eventually_slotKer {K F : NF} {v : K.Pl} (T : Tower v)
      (leF : F ≤ K) {s} (X : Coord s) {k B D} (A : Finset F.Gal)
      (hD : 0 ≤ D) (he : Enough v.1 k B D) :
    ∀ᶠ n in divF, ∀ c, (T.slot leF X k B A D).app n c = T.slotKer leF X B A D n c

  col_slot {K F : NF} {v : K.Pl} (T : Tower v)
      (leF : F ≤ K) {s} (X : Coord s) {k B D} (A : Finset F.Gal)
      (hD : 0 ≤ D) (he : Enough v.1 k B D) :
    (T.slot leF X k B A D).col = D * X.mult * A.card * B.m

  slot_anti {K F : NF} {v : K.Pl} (T : Tower v)
      (leF : F ≤ K) {s} (X : Coord s) (k : ℕ)
      {B B' : Box} {A A' : Finset F.Gal} {D D' : ℝ}
      (hB : B ≤ B') (hA : A ⊆ A') (hD : D ≤ D') :
    T.slot leF X k B' A' D' ≤ T.slot leF X k B A D

  slot_empty {K F : NF} {v : K.Pl} (T : Tower v)
      (leF : F ≤ K) {s} (X : Coord s) (k : ℕ) (B : Box) (D : ℝ) :
    T.slot leF X k B ∅ D = ⊤

  slot_cut {K F : NF} {v : K.Pl} (T : Tower v)
      (leF : F ≤ K) {s} (X : Coord s)
      {k B} (A : Finset F.Gal) {D D' : ℝ}
      (hD : 0 ≤ D) (hD' : 0 ≤ D') (he : Enough v.1 k B (D + D')) :
    T.slot leF X k B A (D + D') ⊔ T.anchor (X.base F) k D = T.slot leF X k B A D ∧
    T.slot leF X k B A (D + D') ⊓ T.anchor (X.base F) k D =
      (T.slot leF X k B A D').shift D

  col_inf_slot {K F : NF} {v : K.Pl} (T : Tower v)
      (leF : F ≤ K) {s} (X : Coord s) (k : ℕ)
      {ι : Type} (s₀ : Finset ι) (B : ι → Box) (A : ι → Finset F.Gal) (D : ℝ)
      (hdis : ∀ i ∈ s₀, ∀ j ∈ s₀, i ≠ j → ∀ m : ℤ,
        (B i).band.Apart ((B j).band.shift (m * Real.log v.1.val))) :
    (s₀.inf (fun i => T.slot leF X k (B i) (A i) D)).col =
      ∑ i ∈ s₀, (T.slot leF X k (B i) (A i) D).col

  slot_parts {K F : NF} {v : K.Pl} (T : Tower v)
      (leF : F ≤ K) {s} (X : Coord s) (k : ℕ)
      {B : Box} (A : Finset F.Gal) (D : ℝ)
      {s₀ : Finset Band} (h : Band.Parts s₀ B.band.lo B.band.hi) :
    T.slot leF X k B A D = s₀.inf (fun I => T.slot leF X k { B with band := I } A D)

  slot_killed {K F : NF} {v : K.Pl} (T : Tower v)
      (leF : F ≤ K) {s} (X : Coord s) (k : ℕ)
      (B : Box) (A : Finset F.Gal) {D t : ℝ} (e : ℕ+ → ℕ)
      (ht : Tendsto (fun n => (e n : ℝ) * Real.log v.1.val / n) divF (𝓝 t))
      (hshort : D < (t - B.h * Real.log v.1.val) * B.band.lower) :
    (T.slot leF X k B A D).comap (Tbl.scalar _ (fun n => (v.1.val : ℤ)^e n)) = ⊤

  col_comap_slot {K F : NF} {v : K.Pl} (T : Tower v)
      (leF : F ≤ K) {s} (X : Coord s) {k B D} (A : Finset F.Gal)
      (hD : 0 ≤ D) (he : Enough v.1 k B D)
      {t : ℝ} (e : ℕ+ → ℕ)
      (ht : Tendsto (fun n => (e n : ℝ) * Real.log v.1.val / n) divF (𝓝 t))
      (hlong : (t + B.h * Real.log v.1.val) * B.band.upper < D) :
    ((T.slot leF X k B A D).comap (Tbl.scalar _ (fun n => (v.1.val : ℤ)^e n))).col =
      (T.slot leF X k B A D).col - t * X.mult * A.card * B.M

  comap_other {K : NF} {v : K.Pl} {T : Tower v}
      {s} {X : Coord s} {k : ℕ} (U : T.Lat X k)
      {q : Nat.Primes} (hne : q ≠ v.1) (e : ℕ+ → ℕ) :
    U.comap (Tbl.scalar _ (fun n => (q.val : ℤ)^e n)) = U

namespace Tower
export SlotFacts (eventually_slotKer col_slot slot_anti slot_empty slot_cut
  col_inf_slot slot_parts slot_killed col_comap_slot)
namespace Lat
export SlotFacts (comap_other)
end Lat
end Tower

end OAI.NumberTheory.BSD.C02
