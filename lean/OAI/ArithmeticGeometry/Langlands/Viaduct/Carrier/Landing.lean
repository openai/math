module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Pilot
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Wharf
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.License
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.CarrierKit.Theorem

/-!
# Landing the carrier on the experiment
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open FundamentalCurve Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor]

private lemma aperture_sub (m k : ℕ) (h : m ≤ k) : aperture (k-m) = 2 ^ m * aperture k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold aperture
  rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow]
  norm_num

private lemma shifted [BandKit] (c : Camera) {X} (x y : B.R.wires.pred X)
    (m k j n : ℕ) (h : m ≤ k) :
    2 ^ m * overlap B (c.band j) (k-m) n x y =
      ((pilot c).w (k,j,n)).rim B.P m x y / (pilot c).vol (k,j,n) := by
  change 2 ^ m * ((∑ p ∈ (c.band j).win n, meetLen B.P p (dur (k-m) p) x y) /
    (aperture (k-m) * (c.band j).length)) = _
  simp_rw [dur, aperture_sub m k h, mul_assoc ((2:ℝ) ^ m)]
  rw [← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]
  rfl

section

variable [B.Valid] {T : Tower B} [T.Valid] {c : Camera} [MixedKit]

def landing (E : Exhibit T c) :
    Wharf c.U E.clow (table E.J E.law) where
  t := ⟨_, E.N.Q, E.N.low.incl⟩
  d := pilot c
  short := pilot_short c
  cheap y := by
    obtain ⟨u,h,r⟩ := E.N.exists_cheap y
    exact ⟨u,r, Eventually.of_forall h.rat, by simpa using! h.tendsto.neg⟩
  read x y a h m := by
    refine ((E.limit x y h m).const_mul (2^m)).congr' ?_
    apply Camera.eventually_frame.mpr
    filter_upwards [c.thin (eventually_ge_atTop m)] with k hk
    exact Eventually.of_forall fun j => Eventually.of_forall fun n => shifted c x (a n) m k j n hk
  common := common _ _ E.agree

end

theorem carrierKit_of_outfit [MixedKit] [TierKit] [Modification] [Outfit] : CarrierKit := by
  constructor
  intro B _ _ T _ c E _ _ _ _
  have := (MixedKit.base B).scalar_attained
  have := (MixedKit.base B).universal.hasTransverse _ (funext B.D.sub.incl.mass_eq)
  obtain ⟨r⟩ := Outfit.issued B
  let f := landing E
  have high := (admit_test _ _).mp (f.admits r)
  have low := TierKit.test_swap high E.agree
  obtain ⟨m, hm⟩ := Modification.stamp _ r.valid
  refine ⟨high, low, Stacks.sums (f.stacks_high r hm), Stacks.sums (f.stacks_low r hm ?_)⟩
  rwa [table_swap, admit_test]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
