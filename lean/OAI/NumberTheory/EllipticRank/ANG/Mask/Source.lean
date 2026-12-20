module

public import OAI.NumberTheory.EllipticRank.ANG.Mask.Pallet
public import OAI.NumberTheory.EllipticRank.ANG.Mask.Broad
public import OAI.NumberTheory.EllipticRank.Apex.Huge.API
public import OAI.NumberTheory.EllipticRank.Gate.House

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex

namespace Mask

variable {t : Theater} {A : t.Item}

abbrev Source (A : t.Item) (r : Shard) := Pallet A (Huge.source t.toDial) r 0 0

structure CheapSource {r} (P : Source A r) : Prop where
  cost : P.desk.ht ≤ A.h * t.n * (t.base * Nat.card r.label)
  rate : (A.e - t.s^10) * (t.base * Nat.card r.label) ≤ P.desk.e

lemma axes (t : Theater) : (Fintype.card (Axis t.d) : ℝ) ≤ t.s⁻¹ := by
  rw [Housing.axis_card]
  push_cast
  have k : (t.d : ℝ) ≤ t.s⁻¹ / 2 := by gpay geometry t
  linarith only [k,t.d_large]

lemma source [WAPI] (h : t.House) (A : t.Item) :
    ∃ (r : Shard) (P : Source A r), CheapSource P := by
  obtain ⟨I, Ω, fi, ne, d, x, cost, rate, inj, fit⟩ := A.supply
  have inj' := recover_inj (t := t) (by unfold room; positivity) (fun i => (fit i).1) inj
  obtain ⟨y,j,c,f,hue,haze⟩ := broaden (k := Huge.source t.toDial) (Huge.U_pos _)
    rfl h.estate d t.frame
  have on' (i) := (fit i).2.carry (j.comp (fun u => x u i))
  have less : d.e - y.e ≤ t.s^10 * (t.base * Nat.card I) := f.trans (by
    have log : Real.log (Nat.card Ω) ≤
        Nat.card I * (Nat.card t.Lane * (t.k * Real.log 2)) := by
      rcases Nat.eq_zero_or_pos (Nat.card Ω) with e|e
      · simp only [e,Nat.cast_zero,Real.log_zero]
        positivity
      apply le_trans (Real.log_le_log (by exact_mod_cast e)
        (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ inj')))
      rw [Nat.card_fun,Nat.card_fun,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,t.log_ring]
    gpay t [axes t, base_ge t, width t, lanes t, log] unfold [Huge.U])
  refine ⟨⟨I⟩, ⟨Ω, y, x, fun i => ⟨⟨on' i, fun _ => haze _⟩,
    fun u a => by simpa using (fit i).1 u a⟩, fun _ _ =>
    hue.by_eq (fun _ _ e => by cases e; rfl), inj'⟩, ⟨c.trans (cost.trans ?_),?_⟩⟩
  · exact le_of_eq (by ring)
  · change (A.e - t.s^10) * (t.base * Nat.card I) ≤ y.e
    linarith only [less,rate]

lemma CheapSource.nn {r} {P : Source A r} (h : CheapSource P) :
    0 ≤ A.h := by
  gpay t [P.desk.ht_nonneg, h.cost, base_ge t, Nat.card_pos (α := r.label)]

end Mask
end OAI.NumberTheory.EllipticRank.ANG
