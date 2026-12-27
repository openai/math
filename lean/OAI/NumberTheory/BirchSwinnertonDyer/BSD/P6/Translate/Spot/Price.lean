module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Beacon


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

namespace P6.Translate

set_option maxHeartbeats 30000
open Epoch Divide

variable {I J : Type} {b : Bgt I} {c : Bgt J} {r : J → I}

variable {L : ℝ} {p : Spend b} {d e : Rise b.u}

variable {X : Stage}

namespace Spot

variable (A : Spot X)

/-- A supervised depth bid. -/
structure Bid (A : Spot X) (t : Tariff) where
  L : ℝ
  one_le : 1 ≤ L
  rate : t.K * Real.exp A.q ≤ L
  head (i : Bool) : (A.atTag i).head .spark () ≤ L

lemma bid (t : Tariff) : Nonempty (Bid A t) :=
  ⟨_,le_max_left ..,le_max_of_le_right (le_max_left ..),
    fun i => le_max_of_le_right (le_max_of_le_right
      (show _ ≤ max ((A.atTag false).head .spark () : ℝ) ((A.atTag true).head .spark ()) from
        Bool.rec (motive := fun i => ((A.atTag i).head .spark () : ℝ) ≤ _)
          (le_max_left ..) (le_max_right ..) i))⟩

variable (t : Tariff)

abbrev wageTate (p : Spend b) : (X.W b).Depth :=
  ⟨_,(ExpLin.const _ (t.K * Real.exp A.q)).mul ((p.bound.add (ExpLin.const _ 1)).mono (X.W b).b.v_lin)⟩

abbrev raise (p : Spend b) : (X.W b).Cap :=
  (Places.const _ X.source.station.z).single (A.wageTate t p)

lemma raise_nonneg (p : Spend b) : 0 ≤ A.raise t p := by
  have ht := t.one_le
  have h (j) := mul_nonneg (show 0 ≤ t.K * Real.exp A.q by positivity)
    (add_nonneg (p.nonneg j) zero_le_one)
  simpa using (Places.single_le_single (Places.const _ X.source.station.z) 0
    (A.wageTate t p)).mpr h

abbrev price (p : Spend b) : Cut (X.W b).P :=
  ⟨(A.raise t p ⊔ 0).uniform, (show 0 ≤ (A.raise t p ⊔ 0).uniform by
    rw [← Ctrl.uniform_zero,Ctrl.uniform_le_uniform]; exact le_sup_right)⟩

lemma covers (p : Spend b) : t.Covers (fun _ => A.q) p.N (A.price t p) := by
  intro j
  change _ ≤ Pole.uniform ((A.raise t p ⊔ 0) j)
  rw [sup_eq_left.mpr (A.raise_nonneg t p)]
  exact (Pole.uniform_single X.source.station.z _).ge

abbrev fee (p : Spend b) : Cut (X.W b).T :=
  LegTwist.pinCut A.pivot (A.price t p)

lemma fee_punct (p : Spend b) : A.fee t p ∈ (X.W b).punct :=
  WX.Pins.poleCut (Set.mem_univ A.pivot) (A.raise t p)

namespace Bid

variable {A t} (s : Bid A t)

lemma dep (h : Close s.L p d e) (i : Bool) :
    (A.atTag i).head b ≤ e :=
  fun j => Nat.cast_le.mp ((s.head i).trans (h.high j))

lemma free (S : Scenario X) (h : Close s.L p d e) :
    S.Affordable (A.atTag true) (A.atTag false) b d e 0 :=
  fun z =>
    let ⟨u,l,g⟩ := Avatar.high ((s.dep h true).trans h.le) z
    let ⟨_,l',g'⟩ := Avatar.high (s.dep h false) u
    ⟨_,l,g,_,g',fun _ => (add_zero _).le.trans (S.pos_mono _ _ h.le l' le_rfl)⟩

lemma afford (S : Scenario X) (h : Gap s.L p d e) :
    S.Affordable (A.atTag false) (A.atTag true) b d e (A.fee t p).val := by
  intro z
  obtain ⟨u,l,g⟩ := Avatar.high ((s.dep h.toClose false).trans h.le) z
  obtain ⟨_,l',g'⟩ := Avatar.high (s.dep h.toClose true) u
  refine ⟨_,l,g,_,g',fun m => ?_⟩
  have eq : (S.border b).lin ((X.starZone.wx b.u).pole A.root (A.raise t p)) =
      (A.fee t p).val :=
    ((X.inl b).tm_pole ..).trans (congrArg ((X.W b).pole A.pivot)
      (sup_eq_left.mpr (A.raise_nonneg t p)).symm)
  rw [Scenario.pos, ← eq, ← (S.border b).add]
  refine (S.border b).monotone ((A.roster b false).hat_arch (w := A.wageTate t p) h.le l' le_rfl ?_)
  intro i
  rw [show (A.roster b false).scale i = 1 from rfl,one_mul]
  exact le_trans (mul_le_mul_of_nonneg_right s.rate (add_nonneg (p.nonneg i) zero_le_one))
    (le_sub_iff_add_le'.mpr (h.wide i))

end Bid

/-! ## Coast -/

abbrev melody (b : Bgt I) (i : Bool) := (A.atTag i).solo b

lemma melody_valid (b : Bgt I) (i : Bool) : (X.W b).Valid (A.melody b i) :=
  X.C.model.valid (Budget.light_basic _) (X.W b).allows
    (.const _ (.ins (.plus (X.epoch i).V) A.pivot A.q))

lemma melody_step (h : b.Change c r) (i : Bool) :
    (X.hop h).word (A.melody b i) = A.melody c i :=
  X.zone.step_word ..

abbrev lane (b : Bgt I) : Lane (X.W b) :=
  ⟨A.pivot,X.center,A.ne_center.symm,Budget.light_basic _⟩

abbrev coast (b : Bgt I) : Coast (X.W b) :=
  ⟨A.lane b,fun _ => A.q, A.melody b true,X.beacon b,.const ..,A.melody_valid ..⟩

abbrev split (b : Bgt I) := (A.coast b).X

abbrev left (b : Bgt I) := (A.atTag false).score b
abbrev right (b : Bgt I) := (A.atTag true).score b

lemma coast_right (b : Bgt I) : (A.coast b).Y = A.right b := rfl

lemma split_valid (b : Bgt I) : (X.W b).Valid (A.split b) := (A.coast b).validX

lemma obtainGauge (p : Spend b) (O : Offers X.C t) :
    Nonempty ((A.coast b).Gauge p.N (A.price t p)) :=
  O (A.coast b) p.nonneg (A.covers t p)

end Spot
end P6.Translate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
