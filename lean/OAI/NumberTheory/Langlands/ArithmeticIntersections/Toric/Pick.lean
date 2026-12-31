module

public import OAI.NumberTheory.Langlands.WeightSum
public import OAI.NumberTheory.Langlands.FinPlace.Absolute
import OAI.NumberTheory.Langlands.LogProductFormula
import OAI.NumberTheory.Langlands.PlacesBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Apple

/-!
# Picking high contact-cost markers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

open Langlands
open _root_.NumberField Filter Topology
variable {F : GField} {p q : Apple}

private def d (n : ℕ) := n.factorial + 1
private def u (z n : ℕ) := z * d n + 1
private def t (z n : ℕ) : ℚ :=
  ⟨u z n,d n,Nat.succ_ne_zero _, by rw [Int.natAbs_natCast,u]; simp⟩

private def num (z : ℕ) := (Site.ofRat z).apple
private def pick (z n : ℕ) := (Site.ofRat (t z n)).apple

private lemma height (z n) : (pick z n).height =
    Real.log (max (u z n : ℝ) (d n)) := by
  simp [pick, Site.height_ofRat,t]

private lemma over_pick (z n) : (pick z n).Over F := by simp [pick]

private lemma over_num (z) : (num z).Over F := by simp [num]

private lemma d_high : Tendsto (fun n => (d n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n =>
    (Nat.self_le_factorial n).trans (Nat.le_succ _)) tendsto_id)

private lemma high (z) : Tendsto (fun n => (pick z n).height) atTop atTop := by
  simp_rw [height]
  refine Real.tendsto_log_atTop.comp ?_
  exact tendsto_atTop_mono (fun n => le_max_right ..)
    d_high

private lemma pick_det (z n) :
    p.det' F (pick z n) = d n * p.det' F (num z) - p.den' F := by
  simp [Apple.det',num,pick,t,u]
  ring

private lemma pick_difference (z n) :
    p.det' F (pick z n) - p.det' F (num (z+1)) =
      n.factorial * p.det' F (num z) := by
  rw [pick_det]
  have e (w) : p.det' F (num w) = p.num' F - w * p.den' F := by simp [Apple.det',num]
  rw [e,e,d]
  push_cast
  ring


private lemma factorial_small (v : FinPlace F) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, v.toPlace.abv n.factorial < ε := by
  have P : (1 : ℝ) < v.p.val := by exact_mod_cast v.p.property.one_lt
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one e (inv_lt_one_of_one_lt₀ P)
  filter_upwards [eventually_ge_atTop (v.p.val ^ k)] with n hn
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (pow_pos v.p.property.pos _) hn
  rw [hm,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,v.abv_p]
  have h : v.toPlace.abv m ≤ 1 := by simpa using v.abv_int_le_one m
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) h) hk

private abbrev det (F : GField) (p q : Apple) : F := p.det' F q
variable {z : ℕ}

private lemma nz (hp : p.Over F) (ne : p ≠ num z) : det F p (num z) ≠ 0 := by
  simpa [det] using mt (hp.det'_eq_zero (over_num z)).mp ne

private lemma small (hp : p.Over F) (ne : p ≠ num (z+1)) (v : FinPlace F) :
    ∃ C, ∀ᶠ n in atTop, C ≤ Real.log (v.toPlace.abv (det F p (pick z n))) := by
  let y := det F p (num (z+1))
  let a := v.toPlace.abv
  have pos := half_pos (a.pos (nz hp ne))
  refine ⟨Real.log (a y / 2),?_⟩
  filter_upwards [factorial_small v pos] with n h
  let x := det F p (pick z n)
  have e : x-y = (n.factorial : F) * det F p (num z) := by
    simpa using congrArg (algebraMap (𝓞 F) F) (pick_difference (F := F) (p := p) z n)
  have t := a.sub_le 0 x y
  rw [zero_sub,zero_sub,a.map_neg,a.map_neg,e,map_mul] at t
  have m : a (det F p (num z)) ≤ 1 := v.abv_int_le_one _
  change a n.factorial < a y / 2 at h
  exact Real.log_le_log pos (show a y / 2 ≤ a x by nlinarith [a.nonneg n.factorial])

private lemma big (hp : p.Over F) (ne : p ≠ num z) (v : InfinitePlace F) :
    ∃ C, ∀ᶠ n in atTop,
      (pick z n).height + C ≤ Real.log (v.toPlace.abv (det F p (pick z n))) := by
  let y := det F p (num z)
  let b : F := p.den' F
  let a := v.toPlace.abv
  have pos : 0 < a y / 2 := half_pos (a.pos (nz hp ne))
  refine ⟨Real.log (a y / 2) - Real.log (z+1),?_⟩
  filter_upwards [d_high.eventually (eventually_ge_atTop (a b / (a y / 2)))] with n h
  let x := det F p (pick z n)
  have e : x + b = (d n : F) * y := by
    simpa using congrArg (algebraMap (𝓞 F) F)
      (eq_sub_iff_add_eq.mp (pick_det (F := F) (p := p) z n))
  have dn : (1 : ℝ) ≤ d n := by simp [d]
  have dp : (0 : ℝ) < d n := by linarith
  have ht : (pick z n).height ≤ Real.log (z+1) + Real.log (d n) := by
    rw [← Real.log_mul (by positivity) dp.ne',height]
    apply Real.log_le_log (lt_max_of_lt_right dp)
    simp only [u,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    apply max_le <;> nlinarith [Nat.cast_nonneg (α := ℝ) z]
  refine le_trans ?_ (Real.log_le_log (mul_pos dp pos) ?_)
  · rw [Real.log_mul dp.ne' pos.ne']
    linarith
  · have t := a.add_le x b
    rw [e,map_mul,show a (d n) = d n from v.map_natCast _] at t
    change _ ≤ a x
    linarith [(div_le_iff₀ pos).mp h]

private lemma num_inj : Function.Injective num := by
  intro n m h
  simpa [num,Site.apple] using congrArg Apple.value h

private lemma avoid (ps : Set Apple) (h : ps.Finite) :
    ∃ z, ∀ p ∈ ps, p ≠ num z ∧ p ≠ num (z+1) := by
  have h₁ : (num ⁻¹' ps).Finite := h.preimage num_inj.injOn
  obtain ⟨z,hz⟩ := h₁.bddAbove
  refine ⟨z+1,fun p hp => ⟨?_,?_⟩⟩
  · rintro rfl
    exact (Nat.not_succ_le_self _) (hz (a := z+1) hp)
  · rintro rfl
    exact (Nat.not_succ_le_self _) ((Nat.le_succ _).trans (hz (a := z+2) hp))

private def lp (v : Place F) (x : F) := v.weight * Real.log (v.abv x)
private def bill (s : Finset (FinPlace F)) (x : F) :=
  (∑ v : InfinitePlace F, lp v x) + ∑ v ∈ s, lp v.toPlace x

private lemma small_sum (hp : p.Over F) (ne : p ≠ num (z+1)) (s : Finset (FinPlace F)) :
    ∃ C, ∀ᶠ n in atTop, C ≤ ∑ v ∈ s, lp v.toPlace (det F p (pick z n)) := by
  choose c hc using small hp ne
  refine ⟨∑ v ∈ s, v.toPlace.weight * c v, ?_⟩
  filter_upwards [(eventually_all_finset s).mpr (fun v _ => hc v)] with n h
  exact Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (h v hv) v.toPlace.weight_pos.le

private lemma cover (hp : p.Over F) (ne : p ≠ num z) (ne' : p ≠ num (z+1))
    (s : Finset (FinPlace F)) :
    ∃ C, ∀ᶠ n in atTop, (pick z n).height + C ≤ bill s (det F p (pick z n)) := by
  choose c hc using big hp ne
  obtain ⟨C,hC⟩ := small_sum hp ne' s
  refine ⟨(∑ v, v.toPlace.weight * c v) + C,?_⟩
  filter_upwards [hC, eventually_all.mpr hc] with n h k
  rw [← add_assoc]
  refine add_le_add ?_ h
  have t := Finset.sum_le_sum (s := Finset.univ)
    (fun v _ => mul_le_mul_of_nonneg_left (k v) v.toPlace.weight_pos.le)
  simpa [lp,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,Place.sum_weight_infinite] using t

def Shower (good : FinPlace F → Prop) (p q : Apple) (R : ℝ) : Prop :=
  ∃ s : Finset (FinPlace F), (∀ v ∈ s, good v ∧ 0 < Apple.contact v p q) ∧
    R ≤ ∑ v ∈ s, v.toPlace.weight * Apple.contact v p q

private lemma shower_of {s t : Finset (FinPlace F)} {good : FinPlace F → Prop} {R}
    (gs : ∀ v, v ∉ s → good v) (h : R ≤ bill s (det F p q))
    (sub : s ⊆ t) (e : bill t (det F p q) = 0) :
    Shower good p q R := by
  classical
  let f v := (v : FinPlace F).toPlace.weight * Apple.contact v p q
  let r := (t \ s).filter (fun v => 0 < Apple.contact v p q)
  refine ⟨r,?_,?_⟩
  · intro v hv
    have hv' := Finset.mem_filter.mp hv
    exact ⟨gs _ (Finset.mem_sdiff.mp hv'.1).2,hv'.2⟩
  change R ≤ ∑ v ∈ r, f v
  have le : (∑ v ∈ t \ s, f v) ≤ ∑ v ∈ r, f v := by
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum fun v _ => by
      split
      · exact le_rfl
      next ne => exact mul_nonpos_of_nonneg_of_nonpos v.toPlace.weight_pos.le (not_lt.mp ne)
  apply le_trans _ le
  have neg v : f v = -lp v.toPlace (det F p q) := mul_neg ..
  simp_rw [neg,Finset.sum_neg_distrib,Finset.sum_sdiff_eq_sub sub]
  unfold bill at *
  linarith

private lemma pf (s : Finset (FinPlace F)) (x : F) (hx : x ≠ 0) :
    ∃ t, s ⊆ t ∧ bill t x = 0 := by
  classical
  have h : Set.Finite {v : FinPlace F | v.toPlace.abv x ≠ 1} :=
    Set.Finite.preimage (f := Place.finite) (fun _ _ _ _ h => Place.finite.inj h)
      (Place.eventually_abv_eq_one hx)
  refine ⟨s ∪ h.toFinset,Finset.subset_union_left,?_⟩
  rw [bill,add_comm]
  exact Place.sum_weight_log_split hx _ (by simp)

lemma potential
    {good : FinPlace F → Prop} (hg : ∀ᶠ v in cofinite, good v)
    {ps : Set Apple} (hs : ps.Finite) (ho : ∀ p ∈ ps, p.Over F) :
    ∃ q : ℕ → Apple, (∀ n (K : GField), (q n).Over K) ∧
      Tendsto (fun n => (q n).height) atTop atTop ∧
      ∀ p ∈ ps, ∃ C, ∀ᶠ n in atTop, Shower good p (q n) ((q n).height + C) := by
  obtain ⟨z,hz⟩ := avoid ps hs
  refine ⟨pick z,fun _ _ => over_pick _ _,high z, fun p hp => ?_⟩
  have hf : Set.Finite {v | ¬ good v} := hg
  let s := hf.toFinset
  obtain ⟨C,hC⟩ := cover (ho p hp) (hz p hp).1 (hz p hp).2 s
  refine ⟨C, ?_⟩
  filter_upwards [hC,(high z).eventually (eventually_gt_atTop p.height)] with n h l
  obtain ⟨t,sub,e⟩ := pf s (det F p (pick z n)) (by
    simp [det,(ho p hp).det'_eq_zero (over_pick _ _)]
    exact ne_of_apply_ne _ l.ne)
  exact shower_of (by simp [s]) h sub e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Apple
open _root_.NumberField

variable {F E : LField} {P Q : Apple}

lemma Over.det_incl (hp : P.Over F) (hq : Q.Over F) (e : F ≤ E) :
    φ e (P.det' F Q) = P.det' E Q := by
  simp [det',den',num',← hp.incl e,← hq.incl e]

lemma Over.contact_incl (hp : P.Over F) (hq : Q.Over F) (e : F ≤ E) (v : FinPlace E) :
    contact (v.restrict (LField.incl e)) P Q = contact v P Q := by
  rw [contact, contact,dist,dist,FinPlace.abv_restrict,← hp.det_incl hq e]
  rfl

open WithZero WithZeroMulInt in
lemma contact_discrete {v : FinPlace F} (e : v.ramIdx ℚ = 1) (h : 0 < contact v P Q) :
    ∃ n : ℤ, 1 ≤ n ∧ contact v P Q = n * Real.log v.p.val := by
  let x : F := P.det' F Q
  have nz : x ≠ 0 := by
    intro eq
    change 0 < -Real.log (v.toPlace.abv x) at h
    simp [eq] at h
  let i := log (v.valuation F x)
  have d : dist v P Q = (v.scale : ℝ)^i := by
    have z : exp i = v.valuation F x := exp_log ((map_ne_zero _).mpr nz)
    change v.toPlace.abv x = _
    rw [FinPlace.abv_eq,← z,toNNReal_neg_apply _ exp_ne_zero]
    exact NNReal.coe_zpow _ _
  have eq : contact v P Q = (-i : ℤ) * Real.log v.p.val := by
    rw [contact,d,Real.log_zpow]
    rw [FinPlace.ramIdx_rat] at e
    simp [FinPlace.scale,e]
  refine ⟨-i,?_,eq⟩
  rw [eq] at h
  have p : (1:ℝ) < v.p.val := by exact_mod_cast v.p.property.one_lt
  have : 0 < -i := by exact_mod_cast pos_of_mul_pos_left h (Real.log_pos p).le
  omega

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Apple
