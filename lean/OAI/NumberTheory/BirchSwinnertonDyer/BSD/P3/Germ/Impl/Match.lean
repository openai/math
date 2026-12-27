module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VectorPi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Upper


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl

open _root_.CategoryTheory CategoryTheory Filter Real
open Vol Vol.Ban Probe
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated] {X Y : Ban ℂ S}

/-! ## The shear for bounded matching -/

variable {ι : Type*} [Nonempty ι]

/-- If `N` steps together have cost less than `N` and the step sums
are covered by parts Vᵢ, then a single step has cost at most 1 up to
correction by a *single* such part. -/
lemma select_shear {P : Probe} {A : P.RAb} {N : ℕ}
    (K : ℕ → A.Part) (step : ∀ n, K 1 + K n ≤ K (n+1))
    {V : ι → A.Part} (cover : ∀ n ≤ N, K n ≤ ⨆ i, V i)
    {B : A.Part} (hc : h (K N) B < N) :
    ∃ i, h (K 1) (B - V i) ≤ 1 := by
  by_contra! hp
  have g : ∀ n ≤ N, ↑n ≤ h (K n) B := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n ≤ N := by omega
      rw [Nat.cast_succ, add_comm]
      refine (add_le_add le_rfl (ih hn')).trans ?_
      rw [← inf_eq_left.mpr (cover n hn'), inf_iSup_eq, h_iSup, ENNReal.add_iSup]
      refine iSup_le fun i => ?_
      calc
        _ ≤ h (K 1) (B - (K n ⊓ V i)) + h (K n ⊓ V i) B := add_le_add
          ((hp i).le.trans (h_anti_right _ (RAb.Part.sub_mono le_rfl inf_le_right))) le_rfl
        _ ≤ _ := (h_shear ..).trans (h_mono_left
          ((add_le_add le_rfl inf_le_left).trans (step n)) _)
  exact hc.not_ge (g N le_rfl)

open Ban

private lemma correct_one (proj : X ⟶ Y) {W : ι → X.obj.Part}
    (exhaust : ∀ t : ℝ, 0 < t → (Y.ball t).preimage proj.hom ≤ ⨆ i, X.ball (2*t) - W i)
    (f : X ⟶ X) {N : ℕ} (hN : 0 < N) {r t : ℝ} (ht : exp r * (2*N) + 2*N ≤ t)
    (hc : ocost f r < N) :
    ∃ i, ∀ x : X.E, x.Bd 2 → (proj.act (f.act x)).Bd 1 →
      Pay 1 (fun p : S.Operator => ∃ z : X.E, z ∈ₑ W i ∧ (f.act (p • x) - z).Bd t) := by
  let K (n : ℕ) := ((X.ball (2*n)).image f.hom) ⊓ (Y.ball n).preimage proj.hom
  have mem n (x : X.E) : x ∈ₑ K n ↔
      (∃ y : X.E, y.Bd (2*n) ∧ f.act y = x) ∧ (proj.act x).Bd n := by
    simp [K, E.bd_iff (show 0 ≤ (n:ℝ) by positivity), E.bd_iff (show 0 ≤ 2*(n:ℝ) by positivity)]
  have step n : K 1 + K n ≤ K (n+1) := by
    rw [le_iff_emem]
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := E.mem_add.mp hx
    obtain ⟨⟨y,hy,rfl⟩,ha'⟩ := (mem ..).mp ha
    obtain ⟨⟨z,hz,rfl⟩,hb'⟩ := (mem ..).mp hb
    rw [mem, Nat.add_comm n, Nat.cast_add, mul_add, map_add]
    exact ⟨⟨y+z,hy.add hz,map_add ..⟩, ha'.add hb'⟩
  have cover n (hn : n ≤ N) : K n ≤ ⨆ i, X.ball (2*N) - W i := by
    refine inf_le_right.trans (le_trans ?_ (exhaust _ (by positivity)))
    exact RAb.Part.preimage_mono _ (Y.gauge.ball_mono (by exact_mod_cast hn))
  rw [ocost_scaled _ _ (show 0 < 2*(N:ℝ) by positivity)] at hc
  obtain ⟨i,hi⟩ := select_shear K step cover ((h_mono_left inf_le_left _).trans_lt hc)
  refine ⟨i, fun x hx hf => ?_⟩
  have hx' : f.act x ∈ₑ K 1 := by rw [mem, Nat.cast_one, mul_one]; exact ⟨⟨x,hx,rfl⟩,hf⟩
  refine (h_le_iff_payE.mp hi _ hx').map fun p hp => ?_
  obtain ⟨u,hu,v,hv,e⟩ := E.mem_sub.mp hp
  obtain ⟨w,hw,z,hz,rfl⟩ := E.mem_sub.mp hv
  refine ⟨z,hz,?_⟩
  rw [← op_act, ← e, sub_sub_eq_add_sub, add_sub_right_comm, add_sub_cancel_right]
  exact ((hu.bd (by positivity)).sub (hw.bd (by positivity))).mono ht



open TopologicalSpace ArcCat
variable {U : Opens ℂ} {A B : ArcCat U S}
    {f : A ⟶ B} {P Q : Idx} (r : Reg f P) (s : Reg f Q)

open RAb in
lemma exhaust (u : Mult P f) (t : ℝ) (ht : 0 < t) :
    ((M P f).ball t).preimage (K P f).π.hom ≤
      ⨆ i, (box B.base).ball (2*t) - ((box A.base).ball i).image u.map.hom := by
  have hk : Part.preimage 0 (K P f).π.hom = (K P f).part :=
    (part_ker _).symm.trans (by rw [Space.ker_π])
  refine (Part.preimage_mono _ ((K P f).quot_le_image
    (show t < 3*t/2 by linarith))).trans ?_
  rw [Part.preimage_image, hk, ← u.range_map, part_range]
  refine (add_le_add le_rfl
    ((box B.base).gauge.cl_le _ (show 0 < t/2 by positivity))).trans ?_
  rw [add_comm _ ((box B.base).gauge.ball _), ← add_assoc,
    ← (box A.base).gauge.exhaust, Part.image_iSup, Part.add_iSup]
  refine iSup_mono fun i => ?_
  rw [sub_eq_add_neg, ← Part.image_neg, ball, Balls.neg_ball]
  exact add_le_add ((box B.base).gauge.add_ball (by positivity) (by positivity) |>.trans
    ((box B.base).gauge.ball_mono (by linarith))) le_rfl

namespace Reg

variable {J J' : ℝ}

/-- Match k coefficients with output control. The corrected residual
has bound linear in k, the preimage a bound depending only on k.
Apply small-increment shear to whole residuals: cost for their sums
has the required linear bound at a suitable tolerance by Jensen. -/
lemma correct (u : Mult P f) (hj : r.At J) :
    ∃ C : ℝ, ∀ k, ∃ H, 0 ≤ H ∧ ∀ x : (box B.base).E, x.Bd 2 →
      ((r.back k).act ((K P f).π.act x)).Bd 1 →
      Pay 2 (fun p : S.Operator =>
        ∃ (q : (box A.base).E) (w : (box B.base).E),
          q.Bd H ∧ w.Bd (C*(k+1)) ∧ p • x = u.map.act q + (shift k _).act w) := by
  obtain ⟨b,hb⟩ := ENNReal.exists_nat_gt (ENNReal.ofReal_ne_top (r := J))
  obtain ⟨t,-,cb⟩ := r.paying u hj hb
  let C := 2*b*(exp t+1)
  refine ⟨C,fun k => ?_⟩
  let N := (k+1)*b
  have hb0 : 0 < b := by exact_mod_cast zero_le.trans_lt hb
  have hn : 0 < N := Nat.mul_pos (by omega) hb0
  have hr : exp t * (2*N) + 2*N ≤ C*(k+1) := by
    unfold N C
    push_cast
    exact le_of_eq (by ring)
  have hc : ocost (r.err k) t < N := by
    refine (ocost_le_iff_pay.mpr (fun x hx => cb k x (hx.mono (by norm_num)))).trans_lt ?_
    exact_mod_cast Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) hb0
  obtain ⟨i,hi⟩ := correct_one (K P f).π (exhaust u) _ hn hr hc
  obtain ⟨s,hs⟩ := ((ocost_tendsto (r.p k)).eventually (ge_mem_nhds zero_lt_one)).exists
  refine ⟨exp s * 2 + |i|, by positivity, fun x hx hj => ?_⟩
  rw [← comp_act,π_back,comp_act] at hj
  rw [← one_add_one_eq_two]
  refine (((hx.pay _ _).mono hs).and (hi x hx hj)).map ?_
  rintro p ⟨hp,z,hz,hw⟩
  obtain ⟨v,hv,rfl⟩ := E.mem_image.mp hz
  have hv' : v.Bd |i| := (hv.mono
    ((box A.base).gauge.ball_mono (le_abs_self _))).bd (abs_nonneg _)
  refine ⟨_,_,(hp.contract (ocost_enter ..)).add (hv'.contract (ocost_shift k _)),hw,?_⟩
  rw [map_add,map_sub,← comp_act,← comp_act,← comp_act,← comp_act,
    err_shift,sub_act,id_act,u.enter_map,u.shift_map,comp_act]
  simp only [comp_act]
  abel

/-! ## Mixed iteration -/

@[reassoc] lemma map_p (v : Mult P f) (n : ℕ) :
    v.map ≫ r.p n = cut n _ := by
  rw [Reg.p,v.map_cut_assoc,r.jetCol_jinv,Category.comp_id]

include r in
lemma residual_in (v : Mult P f) (x w : (box B.base).E) (q : (box A.base).E) (k : ℕ)
    (hx : (K P f).π.act x = 0)
    (e : x = v.map.act q + (shift k _).act w) :
    (K P f).π.act w = 0 := by
  have hv := (Space.comp_π_eq_zero_iff ..).mpr v.range_map.le
  rw [e,map_add,← comp_act,hv,zero_act,zero_add,← comp_act,← π_forward,comp_act] at hx
  simpa [← comp_act,r.forward_back] using congrArg (r.back k).act hx

/-- Mixed inputs for matching on `Q`, using blocks of length `k`.
They combine a unit input on `P` with an exponentially small (in k)
pure input on `Q`. -/
def Mixed (f : A ⟶ B) (P Q : Idx) (k : ℕ) (D : Prop) (u : (box B.base).E) : Prop :=
  ∃ x y : (box B.base).E, x.Bd ((P.relR Q)^k) ∧ y.Bd 1 ∧
    (D → x = 0 ∧ (K P f).π.act y = 0) ∧ x + (move P Q _).act y = u

lemma mixed_step (h : Con P Q) (hL : P.relR Q < 1)
    (u : Mult P f) (v : Mult Q f) (hj : r.At J)
    (D : Prop) (d : ℕ → ℝ≥0∞) (hd : ¬D → ∀ k, ocost (r.back k) (-1) ≤ d k) :
    ∀ᶠ k in atTop, ∃ H, 0 ≤ H ∧ ∀ z, Mixed f P Q k D z →
      Pay (d k + 2) (fun p : S.Operator =>
        ∃ (q : (box A.base).E), ∃ w,
          q.Bd H ∧ Mixed f P Q k D w ∧
          p • z = v.map.act ((move P Q _).act q) + (shift k _).act w) := by
  obtain ⟨C,b⟩ := r.correct u hj
  have ha := P.relR_pos Q
  have ht := ((tendsto_pow_const_mul_const_pow_of_lt_one 1 ha.le hL).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le hL)).const_mul C
  rw [add_zero,mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with k hk
  obtain ⟨H,hH,hb⟩ := b k
  refine ⟨H,hH,?_⟩
  rintro _ ⟨x,y,hx,hy,hd0,rfl⟩
  obtain ⟨z,hz,hz0,e⟩ := h.prepare k (hx.mono (by rw [mul_one])) hy
  have hz : z.Bd 2 := hz.mono (by norm_num)
  have hz0 (g : D) : (K P f).π.act z = 0 := by rw [hz0 (hd0 g).1,(hd0 g).2]
  have pay : Pay (d k) (fun p : S.Operator =>
      ((r.back k).act ((K P f).π.act (p • z))).Bd 1) := by
    simp only [← op_act _ _ z]
    by_cases g : D
    · exact Pay.of_forall (by simp [hz0 g])
    refine (((hz.contract (Space.ocost_π _)).pay (r.back k) (-1)).mono (hd g k)).map
      fun _ h => h.mono ?_
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp 1]
  refine pay.bind fun p hp => (hb _ (hz.op p) hp).map ?_
  rintro a ⟨q,w,hq,hw,eq⟩
  have hw0 (g : D) : (K P f).π.act w = 0 :=
    r.residual_in u _ _ _ k (by rw [← mul_smul,← op_act,hz0 g,smul_zero]) eq
  refine ⟨q,_,hq, ⟨_,_,(hx.op (a*p)).contract (ocost_drop k _),
    (hw.smul_nonneg (pow_nonneg ha.le k)).mono ?_,
    fun g => by simp [(hd0 g).1,hw0 g],rfl⟩,?_⟩
  · linarith only [hk]
  rw [e,smul_add,op_act,op_act,op_act,mul_smul _ _ z,eq,map_add,map_add,
    ← comp_act u.map, u.map_move v r.guard h.into,comp_act,
    ← comp_act (shift k _) (move P Q _), h.shift_move,smul_real_act,comp_act]
  simp
  rw [add_left_comm]

def purse (H a : ℝ) (j : ℕ) := ∑ i ∈ Finset.range (j+1), a^i * H

lemma purse_step (h : Con P Q)
    {H : ℝ} (hH : 0 ≤ H) {k : ℕ} (hk : 0 < k) {x y : (box X).E}
    (hx : x.Bd H) (hy : ∀ j, ((coeff X j).act y).Bd (purse H (P.relR Q) j)) (j : ℕ) :
    ((coeff X j).act ((move P Q X).act x + (shift k X).act y)).Bd (purse H (P.relR Q) j) := by
  have ha := P.relR_pos Q
  rw [map_add,← comp_act,h.move_coeff,smul_real_act,← comp_act,shift_coeff,purse,
    Finset.sum_range_succ,add_comm (∑ _ ∈ _, _)]
  refine ((hx.contract (ocost_coeff ..)).smul_nonneg (by positivity)).add ?_
  split
  · refine (hy _).mono (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (by intros; positivity))
  · rw [zero_act]
    exact .zero (Finset.sum_nonneg (by intros; positivity))

/-- With k fixed, bounds independent of the total length. -/
lemma mixed_repeat (h : Con P Q) (hL : P.relR Q < 1)
    (u : Mult P f) (v : Mult Q f) (hj : r.At J)
    (D : Prop) (d : ℕ → ℝ≥0∞) (hd : ¬D → ∀ k, ocost (r.back k) (-1) ≤ d k) :
    ∀ᶠ k in atTop, ∃ H, 0 < H ∧ ∀ l n : ℕ, n ≤ l*k → ∀ z, Mixed f P Q k D z →
      Pay (l * (d k + 2)) (fun p : S.Operator => ((s.p n).act (p • z)).Bd H) := by
  have ha := P.relR_pos Q
  filter_upwards [eventually_gt_atTop 0,r.mixed_step h hL u v hj D d hd]
    with k hk ⟨H,hH,step⟩
  have main (l : ℕ) : ∀ z, Mixed f P Q k D z →
      Pay (l * (d k + 2)) (fun p : S.Operator =>
        ∃ q : (box A.base).E, (∀ j, ((coeff _ j).act q).Bd (purse H (P.relR Q) j)) ∧
        ∃ w, p • z = v.map.act q + (shift (l*k) _).act w) := by
    induction l with
    | zero =>
      exact fun z _ => Pay.of_forall fun p =>
        ⟨0,fun j => by
          rw [map_zero,purse]
          exact .zero (Finset.sum_nonneg (by intros; positivity)),p • z,by simp⟩
    | succ l ih =>
      intro z hz
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      refine (step z hz).bind ?_
      rintro p ⟨q,w,hq,hw,e⟩
      refine (ih w hw).map ?_
      rintro a ⟨q',hq',w',e'⟩
      refine ⟨_,purse_step h hH hk (hq.op a) hq',w',?_⟩
      rw [mul_smul,e,smul_add,op_act,op_act,op_act,e',map_add,map_add]
      rw [← add_assoc,← comp_act (shift k _) v.map,v.shift_map,comp_act,
        ← comp_act (shift (l*k) _),shift_shift,add_mul,one_mul]
  let G := (1-P.relR Q)⁻¹ * H + 1
  have g0 : 0 < G := by unfold G; have := sub_pos.mpr hL; positivity
  refine ⟨G,g0,fun l n hn z hz => (main l z hz).map ?_⟩
  rintro p ⟨q,hq,w,e⟩
  have hs : shift (l*k) _ ≫ s.p n = 0 := by rw [Reg.p,shift_cut_assoc hn,Limits.zero_comp]
  rw [e,map_add,← comp_act,← comp_act,hs,zero_act,add_zero,s.map_p]
  refine (E.bd_pi g0.le).mpr fun i => ?_
  rw [← comp_act,cut_π]
  refine (hq _).mono (le_trans ?_ (le_add_of_nonneg_right zero_le_one))
  have geo := hasSum_geometric_of_lt_one ha.le hL
  rw [purse,← Finset.sum_mul,← geo.tsum_eq]
  exact mul_le_mul_of_nonneg_right (geo.summable.sum_le_tsum _ (by intros; positivity)) hH

lemma lower (h : Con P Q) (hL : P.relR Q < 1) (u : Mult P f) (v : Mult Q f)
    (hj : r.At J) (hj' : s.At J') (hfin : (M P f).Finite) :
    J' ≤ r.G 1 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ r.G 1 from rate_nonneg hfin _)]
  have g := (r.asym_G_one hfin (-1)).add (asym_const (by simp : (2 : ℝ≥0∞) ≠ ∞))
  rw [add_zero] at g
  refine ge_of_tendsto g ?_
  filter_upwards [eventually_gt_atTop 0, r.mixed_repeat s h hL u v hj False
    (fun k => ocost (r.back k) (-1)) (fun _ _ => le_rfl)] with k hk ⟨H,hH,b⟩
  have ha := pow_pos (P.relR_pos Q) k
  let t := log (H/P.relR Q ^ k)
  refine (hj'.lower t).trans (liminf_le_of_frequently_le ?_)
  rw [frequently_atTop]
  intro l
  refine ⟨(l+1)*k, by nlinarith, ?_⟩
  rw [Nat.cast_mul,ENNReal.div_le_iff (by positivity) (by finiteness),← mul_assoc,
    mul_right_comm, ENNReal.div_mul_cancel (by positivity) (by simp), mul_comm _ (Nat.cast (l+1))]
  refine (ocost_le_iff_pay_scaled ha).mpr fun x hx => ?_
  refine (b _ _ le_rfl _ ⟨_,0,hx.contract (ocost_enter ..),.zero zero_le_one,
    False.elim,rfl⟩).map fun p hb => ?_
  rw [show exp t = H/_ from exp_log (by positivity),
    div_mul_cancel₀ _ ha.ne']
  simpa [Reg.p, ← comp_act] using hb

/-! ## Lifting at precision -- class zero -/

open Precision

def restore (r : Reg f P) (n : ℕ) : (K P f).obj ⟶ JetObj n A.base :=
  (K P f).ι ≫ r.p n

lemma subset (r : Reg f P) : P.disk.set ⊆ U := r.guard.local_disk

lemma smaller (r : Reg f P) (h : Con P Q) : Reg f Q :=
  r.transfer h.center (h.into.subset.trans r.subset)

/-- The same iteration, with the zero-class flag. In the final
coefficient bound we can afford to widen back to the original disk,
choosing the smaller radius sufficiently close. -/
lemma good_restore (g : Ready f) (hj : r.At J) (N : ℕ)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in atTop, m n ≤ N*n) :
    IsGood (fun n => r.restore (m n)) := by
  intro t ht
  obtain ⟨c,hc,hc'⟩ : ∃ c : ℝ, 0 < c ∧ N*c < t :=
    ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from eventually_mem_nhdsWithin).and
      (((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa)))).exists
  have hp := P.pos
  let Q := resize P (P.disk.r * exp (-c)) (by positivity)
  have a : P.relR Q = exp (-c) := by simp [Idx.relR,Q,resize,hp.ne']
  obtain ⟨h,hL⟩ := bigger (show P.disk.c = Q.disk.c from rfl)
    (mul_lt_of_lt_one_right hp (exp_lt_one_iff.mpr (by linarith)))
  let s := r.smaller h
  have b := r.mixed_repeat s h hL (g.mult r.guard) (g.mult s.guard) hj True
    (fun _ => 0) (by simp)

  refine tendsto_of_le_liminf_of_limsup_le zero_le ?_
  refine ge_of_tendsto (Negl.const (show (4:ℝ≥0∞)*N ≠ ∞ by finiteness)) ?_
  filter_upwards [eventually_gt_atTop 0,b] with k hk ⟨H,hH,step⟩
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_ge_atTop k,hm,eventually_exp_gain hc' H] with n hn hm he
  have hn0 := hk.trans_le hn
  let l := N*(n/k+1)
  have lk : m n ≤ l*k := by
    unfold l
    rw [mul_assoc]
    exact hm.trans (Nat.mul_le_mul_left _ ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)).le)
  rw [ENNReal.div_le_iff (by positivity) (by simp), div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by simp))]
  refine (mul_le_mul_left ?_ (k : ℝ≥0∞)).trans
    (show (l : ℝ≥0∞)*(0+2)*k ≤ 4*N*n from ?_)
  · refine ocost_le_iff_pay.mpr fun x hx => ?_
    refine (step l _ lk _ ⟨0,_,.zero (pow_nonneg (P.relR_pos Q).le _),
      hx.contract (Space.ocost_ι _), by simp [← comp_act],rfl⟩).map fun p b => ?_
    rw [zero_add,op_act,op_act,← comp_act, r.move_p s h] at b
    have v := h.widen b
    rw [← comp_act,Category.assoc,jump_trans _ _ _ le_rfl] at v
    simp only [jump_self,Category.comp_id] at v
    rw [restore,comp_act]
    refine v.mono (le_trans ?_ he)
    rw [mul_comm _ H,← Con.rel_inv,a,exp_neg,inv_inv,← exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hH.le
    rw [mul_right_comm (N : ℝ)]
    gcongr
    exact_mod_cast hm
  · rw [zero_add]
    have v : l*k ≤ N*(n+n) := by
      rw [show l = N*(n/k+1) from rfl,mul_assoc,add_mul,one_mul]
      gcongr
      exact Nat.div_mul_le_self ..
    exact_mod_cast (show l*2*k ≤ 4*N*n by linarith only [v])


end Reg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl
