module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Gales

/-!
# From relay tariffs to guided stock

Two fees: buy the seam signs, then reimburse leaf deficit and buy
leaf bids via relay. Nano(h+c.back) price.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

open Fabric

namespace Rudder

variable {I : ℕ → Type}

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {P : Packets K} {E : HS I K} {a b : HB I} {x y : ℕ}

private lemma price (t m : HB I) (hm : 0 ≤ m) : t ≤ t + m + m :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right hm) hm

private lemma two_bids (hab : P.HAllows E a b)
    (hx : 0 ≤ E.mass) (hy : 0 ≤ (turn E).mass)
    (r : ℕ → ℝ) (hot : Bool) :
    Bid (P.hbed I r) hot Set.univ x y (-E) (a+E.mass) (b+(turn E).mass) ∧
    Bid (P.hbed I r) hot Set.univ x y E (a+E.mass) (b+(turn E).mass) := by
  constructor
  · refine ⟨a,b,hab.nonneg,hab.flip.nonneg,fun _ _ => ⟨hab.neg,hab.neg.flip⟩,?_,?_⟩
    · cases hot
      · simpa using price a _ hx
      · simp
    · cases hot
      · simpa using price b _ hy
      · simp
  · refine ⟨a,b,hab.nonneg,hab.flip.nonneg,fun _ _ => ⟨hab,hab.flip⟩,?_,?_⟩
    · cases hot
      · simp
      · exact price a _ hx
    · cases hot
      · simp
      · exact price b _ hy

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {p : Panel K} {x y : ℕ} {E : HS I K} {c : HT I} {r : ℝ} {h : HB I}

/-- Uniform relay tariff. -/
def Tariff (p : Panel K) (x y : ℕ) (E : HS I K) (c : HT I) (h : HB I) : Prop :=
  ∃ k : HB I, 0 ≤ k ∧ k ≪ₙ 1 ∧
  ∀ {R : Type} [Ring R] {F : Fabric R (HD I K)}, p.Use F → ∀ d : HB I, 0 ≤ d →
    F.Debit (p.bed I) (seam x y E)
      (Finsupp.single x (k * (h + c.back*d)) + Finsupp.single y (-d))

private lemma cost {u v k : HB I}
    (hu : u ≪ₙ h) (hv : v ≪ₙ c.front*h) (hk : k ≪ₙ 1) (hv' : 0 ≤ v) :
    u + k * (h + c.back*(v+1)) ≪ₙ h + c.back := by
  have hh := hu.nonneg
  have hp := mul_nonneg c.back_nonneg hv'
  have hd := hv.mul_left c.back_nonneg
  rw [← mul_assoc _ c.front, c.back_front, one_mul] at hd
  rw [mul_add c.back, mul_one, ← add_assoc h]
  apply (hu.mono_right (le_add_of_nonneg_right c.back_nonneg)).add_left
  exact (hk.mul_right_one (add_nonneg (add_nonneg hh hp) c.back_nonneg)).trans
    (((Nano.refl hh).add_left hd).add (Nano.refl c.back_nonneg))

private lemma cost_le {u v k W : HB I}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : 0 ≤ k) (hh : 0 ≤ h) (hW : 1 ≤ W) :
    u + k * (h + c.back*(v+W)) ≤ (u + k * (h + c.back*(v+1))) * W := by
  have aux {t} (ht : 0 ≤ t) : t ≤ t*W := by
    simpa using mul_le_mul_of_nonneg_left hW ht
  rw [add_mul, mul_assoc k, add_mul, mul_assoc c.back, add_mul, one_mul]
  exact add_le_add (aux hu) (mul_le_mul_of_nonneg_left
    (add_le_add (aux hh) (mul_le_mul_of_nonneg_left (add_le_add (aux hv) le_rfl) c.back_nonneg)) hk)

lemma Tariff.steer (tariff : Tariff p x y E c h)
    (he : E.Tinted p.P c r h) (hxy : x ≠ y) :
    ∃ k, k ≪ₙ h + c.back ∧ Guided p x y E k := by
  obtain ⟨k,hk,hk',pay⟩ := tariff
  obtain ⟨a,b,hab,ha,hb⟩ := he.allows
  have hx : 0 ≤ E.mass := by simpa using HS.mass_mono he.dab.nonneg
  have hy : 0 ≤ (turn E).mass := by simpa using HS.mass_mono (turn_nonneg.mpr he.dab.nonneg)
  have hu := add_nonneg hab.nonneg hx
  have hv := add_nonneg hab.flip.nonneg hy
  have hs : hRoad I K x y E := he.dab.short
  have ht : hRoad I K y x (turn E) := he.dab.short.turn
  refine ⟨_, cost (ha.add_left he.left) (hb.add_left he.right) hk' hv, ?_⟩
  constructor
  all_goals
    intro R _ F hot use
    constructor
    intro W hW
    apply Stock.mono _ Set.Subset.rfl (fun _ _ _ => le_rfl)
      (cost_le hu hv hk he.dab.thick hW)
    have hd := pay use _ (add_nonneg hv (zero_le_one.trans hW))
    have bids := two_bids (x := x) (y := y) hab hx hy p.b hot
  · exact Stock.plain use.loom.ok hxy he.dab.nonneg hs ht bids.1 hu hv hd
      (fun _ => le_of_eq (by abel))
  · exact Stock.ending use.loom.ok hxy he.dab.nonneg hs ht bids.2 hu hv hd
      (fun _ => le_of_eq (by abel))

/-- Uniform conversion rate for pins on any (fixed) finite stamp set. -/
def SharpSpray (x y : ℕ) (E : HS I K) (c : HT I) (h : HB I) : Prop :=
  ∀ S : Finset (Place ℚ), ∃ k : HB I, 0 ≤ k ∧ k ≪ₙ 1 ∧
    ∀ {a b : HB I}, 0 ≤ b → k * (h + c.back*b) ≤ a →
      HEligible (seam x y E) (mark y (HP.stamp S b)) (mark x (HP.stamp S a))

lemma SharpSpray.spray (ss : SharpSpray x y E c h)
    (S : Finset (Place ℚ)) {a b : HB I} (hh : 0 ≤ h) (hb : 0 ≤ b)
    (ha : h + c.back*b ≪ₚ a) :
    HEligible (seam x y E) (mark y (HP.stamp S b)) (mark x (HP.stamp S a)) := by
  obtain ⟨k,_,hk,ok⟩ := ss S
  exact ok hb (((hk.mul_right_one
    (add_nonneg hh (mul_nonneg c.back_nonneg hb))).trans_pico ha).le)

lemma SharpSpray.tariff (ss : SharpSpray x y E c h)
    (he : E.Dab c r h) (hxy : x ≠ y) :
    Tariff p x y E c h := by
  obtain ⟨v,w,hvw⟩ := exists_pair_ne (Place ℚ)
  obtain ⟨a,ha,ha',ok⟩ := ss {v}
  obtain ⟨b,hb,hb',ok'⟩ := ss {w}
  refine ⟨a+b,add_nonneg ha hb,ha'.add_left hb',?_⟩
  intro R _ F use d hd
  have aux {S z} (el : HEligible (seam x y E) (mark y (HP.stamp S d))
      (mark x (HP.stamp S z))) :
      F.Relay (seam x y E) (mark y (HP.stamp S d)) (mark x (HP.stamp S z)) := by
    have safe : SafeCuts (seam x y E) (mark y (HP.stamp S d)) :=
      .seam_mark hxy he.nonneg (HP.stamp_nonneg _ hd) he.short
    exact ⟨use.monic safe.symm, by rw [Set.pair_comm]; exact use.guard safe el⟩
  have width (t : Place ℚ) (z : HB I) : (p.bed I).pole (HP.stamp {t} z) = z := by
    simp [Panel.bed]
  have nn := add_nonneg he.thick (mul_nonneg c.back_nonneg hd)
  have disj {z z' : HB I} (hz : 0 ≤ z) (hz' : 0 ≤ z') :
      HP.stamp {v} z ⊓ (HP.stamp {w} z' : HP I K) = 0 := by
    simpa [HP.stamp] using HP.tag_inf_stamp (K := K) (fun _ _ => v) {w}
      (Eventually.of_forall fun _ _ => by simpa) hz hz'
  rw [add_comm, add_mul]
  simpa only [width] using Debit.step use.loom.covered use.loom.ok
    (aux (ok hd le_rfl)) (aux (ok' hd le_rfl))
    (disj (mul_nonneg ha nn) (mul_nonneg hb nn))
    (width _ _).ge (width _ _).ge

end Rudder

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
