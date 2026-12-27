module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Splitting

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.Probe.Stone.Privacy.Ribbon
open Real RAb

variable {P : Probe.{0}} {B : P.Stone}
variable {q S T U V : B.Privacy} {g f : Ribbon q S}

abbrev boxAll (q : B.Privacy) (m : ℕ) (s : ℝ) :=
  (⊤ : B.Privacy).mbox q m ⌊s⌋₊

structure Price (g : Ribbon q S) (n : ℕ) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  cost (m : ℕ) [NeZero m] (R r : ℝ) (hR : 4 ≤ R) (hr : 0 < r) :
    h (S.pBox q m r) ((boxAll q m (R^n * r)).preimage (g.out m)) ≤
      ENNReal.ofReal (4*w/R)

lemma price_start (q S : B.Privacy) : (start q S).Price 0 0 := by
  refine ⟨le_rfl, fun m _ R r _ _ => ?_⟩
  rw [pow_zero, one_mul, h_eq_zero.mpr]
  · exact zero_le
  · exact Part.preimage_mono _ (box_mono le_top le_rfl)

variable {n k : ℕ} {w v : ℝ}

lemma Price.mono (x : g.Price n w) (hk : n ≤ k) (le : w ≤ v) : g.Price k v := by
  refine ⟨x.nonneg.trans le, fun m _ R r hR hr => ?_⟩
  refine (h_anti_right _ ?_).trans ((x.cost _ _ _ hR hr).trans (ENNReal.ofReal_le_ofReal ?_))
  · exact Part.preimage_mono _ (mbox_mono _ _ _ (Nat.floor_mono
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hk) hr.le)))
  · gcongr

lemma Price.neg (x : g.Price n w) : g.neg.Price n w := by
  refine ⟨x.nonneg, fun m _ R r hR hr => le_trans (h_anti_right _ ?_) (x.cost _ _ _ hR hr)⟩
  intro A y hy
  rw [Part.preimage_apply] at *
  dsimp [Ribbon.neg]
  unfold boxAll
  rw [← neg_mbox]
  rwa [Part.neg_apply,neg_neg]

private lemma fee_add (R : ℝ) (hw : 0 ≤ w) (hv : 0 ≤ v) (hR : 4 ≤ R) :
    ENNReal.ofReal (4*(w+v)/R) = ENNReal.ofReal (4*w/R) + ENNReal.ofReal (4*v/R) := by
  rw [mul_add,add_div,ENNReal.ofReal_add (by positivity) (by positivity)]

lemma Price.add (x : g.Price n w) (y : f.Price n v) :
    (g.add f).Price (n+1) (w+v) := by
  refine ⟨add_nonneg x.nonneg y.nonneg, fun m _ R r hR hr => ?_⟩
  rw [fee_add _ x.nonneg y.nonneg hR]
  refine (h_anti_right _ ?_).trans ((h_inf_le ..).trans
    (add_le_add (x.cost _ _ _ hR hr) (y.cost _ _ _ hR hr)))
  have a : 0 ≤ R^n * r := by positivity
  have b := Nat.floor_le a
  have incl : boxAll q m (R^n*r) + boxAll q m (R^n*r) ≤ boxAll q m (R^(n+1)*r) := by
    rw [boxAll,← mbox_add]
    apply mbox_mono
    refine Nat.le_floor ?_
    rw [Nat.cast_add,pow_succ',mul_assoc]
    nlinarith
  rintro A z ⟨hz,hw⟩
  rw [Part.preimage_apply] at hz hw
  exact Part.mono_mem incl (Part.mem_add hz hw)

private lemma pair_price (vu : U.Width q v) (ht : q ≤ V)
    (m : ℕ) [NeZero m] (R r : ℝ) (hR : 4 ≤ R) (hr : 0 < r) :
    h (boxAll q m r ⊓ ((U.group q (ZMod m)).part + (V.group q (ZMod m)).part))
      (U.mbox q m ⌊R*r⌋₊ + V.mbox q m ⌊R*r⌋₊) ≤ ENNReal.ofReal (4*v/R) := by
  have b := mul_le_mul_of_nonneg_left (Nat.floor_le hr.le) (show 0 ≤ R by positivity)
  have k := b.trans (Nat.lt_floor_add_one _).le
  refine (vu.split_mbox_small ht m ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · exact_mod_cast (mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg ⌊r⌋₊)).trans k
  · rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc (4*v),mul_comm _ R]
    exact mul_le_mul_of_nonneg_left k (mul_nonneg (by norm_num) vu.nonneg)

lemma Price.split (x : g.Price n w) (h : g.Resolves U V)
    (vv : U.Width q v ∨ V.Width q v) :
    h.left.Price (n+1) (w+v) := by
  have hv : 0 ≤ v := vv.elim Width.nonneg Width.nonneg
  refine ⟨add_nonneg x.nonneg hv, fun m _ R r hR hr => ?_⟩
  rw [fee_add _ x.nonneg hv hR,pow_succ',mul_assoc]
  refine (h_triangle ..).trans (add_le_add (x.cost _ _ _ hR hr)
    ((h_pre_split (h.disjoint m) _ _ (h.first m) (h.second m) _ _).trans ?_))
  rw [inf_comm]
  let k := ⌊R * (R^n * r)⌋₊
  refine (h_anti_right _ (B := U.mbox q m k + V.mbox q m k) (add_le_add
    (le_inf (box_le_group _) (box_mono le_top le_rfl)) (box_le_group _))).trans ?_
  rcases vv with v|v
  · exact pair_price v (h.apart.ge.trans inf_le_right) _ _ _ hR (by positivity)
  · rw [add_comm,add_comm (U.mbox ..)]
    exact pair_price v (h.apart.ge.trans inf_le_left) _ _ _ hR (by positivity)

lemma Price.program (x : g.Price n w) (h : g.Ends T) (tq : q ≤ T) :
    h.program.Price (n * log 4) n w := by
  intro m _ _ t ht r hr
  have hR : 4 ≤ 4*exp t := by linarith [add_one_le_exp t]
  have box (s : ℝ) : T.pBox q m s = (boxAll q m s).preimage (T.pInc q m) := by
    rw [← Part.same_image (T.pInc q m),pBox_image,Part.image_preimage,inf_comm]
    exact box_eq_inf_group tq _
  rw [box,← Part.preimage_comp,h.program_inc,← mul_add,exp_nat_mul,exp_add,exp_log (by norm_num)]
  rw [exp_neg,← div_eq_mul_inv,← mul_div_mul_left _ _ (show (4:ℝ) ≠ 0 by norm_num)]
  exact x.cost m _ _ hR hr

end BSD.Probe.Stone.Privacy.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
