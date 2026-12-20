module

public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Cleat
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Soundings

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField WPrism DeskTheory DeskTheory.Proof Gate Gems FQ

namespace Production
variable (P : Production) {p : Nat.Primes}

abbrev laneFactor (I : Type) : ℝ := Nat.card I / (Nat.card P.L : ℝ)

/-- Charge at engine normalization. -/
def tonnage (A : P.Port p) {I} (X Y : A.Land I) : ℝ :=
  (∑ v, wt P.K * A.fee X Y v) / P.rent

lemma dial_add (a b : FinEmb P.K p → ℝ) :
    P.dialFee p (fun v => a v + b v) = P.dialFee p a + P.dialFee p b := by
  simp only [dialFee, mul_add, Finset.sum_add_distrib, add_div]

lemma dialScan (x : ℝ) :
    P.dialFee p (fun _ => P.scanTime * x) = 2*P.bar * (x / P.entryUnit) := by
  unfold dialFee Scenery.scanTime entryUnit Stage.Z
  rw [← Finset.sum_mul,Atlas.wt_total,one_mul]
  have n : (P.n : ℝ) ≠ 0 := P.stage.n_pos.ne'
  change _ / (_ * (P.n : ℝ)) = _
  field_simp

namespace Panel
variable {P} {S : P.Shape} (F : P.Panel S)

abbrev Seats := F.T × P.Seat P.shard

abbrev count : ℝ := Nat.card F.T

def stops : P.Stops F.Seats := fun i => P.aperture i.2

lemma stopMass : P.stopMass F.stops = F.count * P.audience P.shard := by
  rw [Scenery.stopMass,FSum.prod]
  simp only [stops, FSum.const]
  rfl

lemma taper (I) :
    P.taper F.stops I / P.entryUnit = F.count * P.laneFactor I / P.n := by
  rw [entryUnit, ← P.audience_par, Scenery.par, ← P.rows, Scenery.taper,stopMass]
  simp only [Scenery.Rows,Nat.card_prod,Nat.cast_mul,laneFactor]
  have a := (P.audience_pos P.shard).ne'
  have k : (Nat.card (Arch P.K) : ℝ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card, NumberField.Embeddings.card]
    exact_mod_cast Module.finrank_pos.ne'
  field_simp

lemma dial_charge (A : P.Port p) {I} (X Y : A.Land I) :
    P.dialFee p (fun v => P.stopMass F.stops * P.charge A X Y v) =
      F.count * P.tonnage A X Y := by
  unfold dialFee
  simp_rw [mul_left_comm (wt P.K) (P.stopMass F.stops)]
  rw [← Finset.mul_sum, ← P.audience_rent, tonnage,stopMass]
  change (_ * _ * (∑ v, wt P.K * A.fee X Y v)) / _ = _
  rw [mul_assoc F.count, mul_div_assoc,mul_div_mul_left _ _ (P.audience_pos _).ne']

variable {R : P.Shape} {r : Voice R} {I : Type} [Finite I]

lemma weighing [Spectrum.WAPI] [Laws P.theater.P] (E : Estate P.desk)
    {w} (hw : 0 ≤ w) {x : P.Ore R} {f : P.BandRead F.Seats I r}
    (h : P.Focus F.stops w (P.floor x) (P.broadcast x f))
    (hp : p ∈ P.primes) {A : P.Port p} {X : A.Land I} (hX : A.sea I ≤ X) :
    P.fee x p (P.siren A f X) ≤
      F.count * P.tonnage A X (A.earth I) +
        2*P.bar * (8 * (F.count * P.laneFactor I / P.n)) ∧
    P.fee x p (P.siren A f (A.sea I)) ≤
      P.fee x p (P.siren A f X) +
        F.count * P.tonnage A (A.sea I) (X ⊓ A.earth I) +
        2*P.bar * ((w+8)*(F.count * P.laneFactor I / P.n) - P.heardEnt x LinearMap.id) := by
  have : Flow.Laws P.script.P.flow := DeskTheory.Proof.Kit.flow_laws P.script.kit
  have en : P.heardEnt x LinearMap.id =
      (P.floor x).ent (P.broadcast x f) / P.entryUnit := by
    rw [heardEnt,Flow.Ctx.ent_inj _ h.inj,Flow.Ctx.ent_inj]
    exact P.call_injective x
  rw [P.siren_fee _ _ _ hp,P.siren_fee _ _ _ hp]
  have u := sounding _ E hw h hX
  constructor
  · apply (P.dial_mono fun v => (u v).1).trans_eq
    rw [P.dial_add,F.dial_charge,P.dialScan,mul_div_assoc 8,F.taper]
  · apply (P.dial_mono fun v => (u v).2).trans_eq
    rw [P.dial_add,P.dial_add,F.dial_charge,P.dialScan,sub_div,mul_div_assoc,F.taper,en]

end Panel
end Production

end OAI.NumberTheory.EllipticRank.Casting
