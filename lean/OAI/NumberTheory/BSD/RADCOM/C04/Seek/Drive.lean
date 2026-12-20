module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Road
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Pay
import OAI.NumberTheory.BSD.RADCOM.EC.Local.High

/-!
# Navigating the positive axes

For an axis remaining, switch to a fixed label of sufficiently high height
on this axis. Positive contacts give a payment for each needed move. The
old labels and prime exclusions can be fixed before taking the high label;
the cofinite-prime clause of `Prices.contact` is used with exactly this
uniformity.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Filter Real

/-! ## Contact weights -/

private lemma bill_fin {K : NF} {a : Bill} (ha : a.Over K) (nn : 0 ≤ a)
    (arch : a.localDeg none = 0) :
    ∃ S : Finset (FinPlace K),
      ∑ v ∈ S, placeWeight K v * a (placeAbs v.2) = a.deg ∧
      ∀ v ∈ S, 0 < a (placeAbs v.2) := by
  have local_sum (p) :
      ∑ v : FinEmb K p, placeWeight K ⟨p,v⟩ * a (placeAbs v) = a.localDeg (some p) := by
    rw [ha.localDeg_eq,
      AV.sum_weight_mul (fun s : Sector K (some p) => a s.lift),
      Finset.expect_eq_sum_div_card, Finset.card_univ,
      show Fintype.card (Emb K (some p)) = _ from NumberField.Embeddings.card _ _,
      div_eq_inv_mul, Finset.mul_sum]
    rfl
  have support : {p | a.localDeg (some p) ≠ 0}.Finite :=
    (eventually_cofinite.mp a.localDeg_cofinite).preimage (Option.some_injective _).injOn
  let S := support.toFinset.sigma (fun p => (Finset.univ : Finset (FinEmb K p)))
  have sum : ∑ v ∈ S, placeWeight K v * a (placeAbs v.2) = a.deg := by
    rw [Finset.sum_sigma]
    simp_rw [local_sum]
    rw [Bill.deg, ← (Option.some_injective _).tsum_eq, tsum_eq_sum (s := support.toFinset)]
    · simp
    · rintro (_|p) hp
      · exact False.elim (hp arch)
      · exact ⟨_,rfl⟩
  refine ⟨S.filter (fun v => 0 < a (placeAbs v.2)),
    (Finset.sum_subset (Finset.filter_subset ..) ?_).trans sum,
    fun _ h => (Finset.mem_filter.mp h).2⟩
  intro v hv ne
  have nonpos : a (placeAbs v.2) ≤ 0 :=
    not_lt.mp (fun p => ne (Finset.mem_filter.mpr ⟨hv,p⟩))
  rw [nonpos.antisymm (nn _),mul_zero]

namespace Play

variable {E : Curve} {g : ℕ} {s : Play E g}

private def tall (E : Curve) (m : ℕ) := -(m • E.seed)

private lemma high (E : Curve) :
    Tendsto (fun m => E.height (tall E m)) highFilter atTop := by
  simp_rw [tall, E.height_neg, E.height_nsmul]
  exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.mono_left highFilter.le_atTop)).atTop_mul_const E.seed_pos

private lemma tall_ne (P : E.Point KB) : ∀ᶠ m in highFilter, tall E m ≠ P := by
  refine ((high E).eventually (eventually_gt_atTop (E.height P))).mono ?_
  intro m h eq
  rw [eq] at h
  exact lt_irrefl _ h

private lemma contact (P : E.Point KB) {U : Set RP} (cof : U ∈ cofinite)
    {d : ℝ} (lt : d < 1) :
    ∀ᶠ m in highFilter,
      d * E.height (tall E m) ≤ (E.contactBill (P - tall E m) U).deg := by
  have below : d * E.height E.seed < (1:ℝ)^2 * E.height E.seed := by
    simpa using mul_lt_mul_of_pos_right lt E.seed_pos
  have h := E.high_contact cof E.seed P 1
  rw [Rat.cast_one] at h
  filter_upwards [h.eventually (le_mem_nhds below),
    (eventually_gt_atTop (0:ℕ)).filter_mono highFilter.le_atTop] with m hm pos
  rw [le_div_iff₀' (by positivity), E.shift_one] at hm
  rw [tall, E.height_neg, E.height_nsmul, sub_neg_eq_add, mul_left_comm]
  exact hm

private lemma cof_lift {P : Nat.Primes → Prop} (e : ∀ᶠ p in cofinite, P p) :
    ∃ U : Set RP, U ∈ cofinite ∧ none ∉ U ∧ (∀ p, some p ∈ U → P p) := by
  refine ⟨some '' {p | P p}, ?_, by simp, by simp⟩
  exact (((eventually_cofinite.mp e).image some).insert none).subset
    (by rintro (_|p) <;> simp)

private def pay (s : Play E g) (x : ℝ) (m : ℕ) :=
  exp x * (s.R * E.height (tall E m))

namespace Ready

variable (h : s.Ready)
include h

private lemma growth (x) : Tendsto (pay s x) highFilter atTop :=
  ((high E).const_mul_atTop h.Rp).const_mul_atTop (exp_pos _)

private lemma tall_rat (m) : tall E m ∈ s.rational :=
  s.rational.neg_mem (s.rational.nsmul_mem h.seed m)

private lemma send {f : Sim E g} (vf : f.Valid s.W s.k)
    {i} (pos : 0 < f.c i) (thin : f.box.h ≤ s.R / f.c i)
    {x} (start : x ≤ f.box.lo) {fee : ℝ} (lt : fee < (f.c i)⁻¹) :
    ∀ᶠ m in highFilter, ∀ target, s.S.sim (f.changePoint i (tall E m)) ∈ target →
      s.Sends (pay s x m) fee (s.S.sim f) target := by
  classical
  obtain ⟨U,cof,arch,ok⟩ := cof_lift
    (h.prices.contact f vf i pos thin _ (pow_pos h.qp 3))
  have lim : fee * f.c i < 1 := (lt_div_iff₀ pos).mp (by simpa)
  filter_upwards [contact (f.P i) cof lim,tall_ne (f.P i)] with m cost ne target mem
  let a := E.contactBill (f.P i - tall E m) U
  have rat := E.rational_mono h.sub (s.rational.sub_mem (vf.rational i) (h.tall_rat m))
  have zero : a.localDeg none = 0 :=
    Bill.localDeg_const (fun _ => by rw [Curve.contactBill_apply,ite_eq_right arch])
  have nn : 0 ≤ a := E.contactBill_nonneg ..
  obtain ⟨S,sum,p⟩ := bill_fin (E.contactBill_over rat U) nn zero
  let base := s.R / f.c i * f.box.nuLo
  have bp : 0 < base := mul_pos (div_pos h.Rp pos) f.box.nuLo_pos
  refine ⟨S,fun v => base * a (placeAbs v.2), ?_, ?_⟩
  · dsimp only
    simp_rw [mul_left_comm (placeWeight _ _) base]
    rw [← Finset.mul_sum, sum]
    have pos' := div_pos h.Rp pos
    calc
      _ = s.R / f.c i * exp x * (fee * f.c i * E.height (tall E m)) := by
        unfold pay; field_simp
      _ ≤ s.R / f.c i * exp x * a.deg :=
        mul_le_mul_of_nonneg_left cost (mul_pos pos' (exp_pos _)).le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr start) pos'.le) (Bill.deg_nonneg nn)
  · intro v hv
    have pv := p v hv
    refine ⟨mul_pos bp pv,_,mem,?_⟩
    change Close _ _ _ _ (base * a (placeAbs v.2)) _
    rw [Curve.contactBill_apply] at pv ⊢
    split at pv
    next hU =>
      rw [ite_eq_left hU]
      exact ok _ hU _ _ (h.tall_rat _) ne.symm pv
    · exact (lt_irrefl _ pv).elim

end Ready


/-! ## Updating the deck -/

private def swap (c : Cluster E g) (i : Fin g) (m : ℕ) : Cluster E g :=
  { c with P := Function.update c.P i (tall E m) }

variable {c b : Cluster E g} {todo : Finset (Axis g)} {i : Fin g} {m : ℕ} {β : Axis g → ℝ}

private lemma swap_member (mbr : s.Member c todo b) :
    s.Member (swap c i m) (todo.erase i.succ) (swap b i m) := by
  refine ⟨mbr.1, fun j => ?_⟩
  by_cases h : j = i
  · simp [swap,h]
  · simpa [swap,h] using mbr.2 j

private lemma swapped_i (mbr : s.Member (swap c i m) (todo.erase i.succ) b) :
    b.P i = tall E m := by simpa [swap] using mbr.2 i

namespace Ready
variable (h : s.Ready)
include h

private lemma swap_legal (hc : s.Legal c) (i m) :
    s.Legal (swap c i m) := by
  intro j
  by_cases e : j = i
  · simpa [swap,e] using h.tall_rat m
  · simpa [swap,e] using hc j

private lemma principal_le (mbr : s.Member (swap c i m) (todo.erase i.succ) b) :
    s.principal b ≤ s.R * E.height (tall E m) + s.principal c := by
  have le (j : Fin g) (ne : j ≠ i) : E.height (b.P j) ≤ E.height (c.P j) := by
    have t := mbr.2 j
    split at t
    · rw [s.height_tor t]
      exact E.height_nonneg _
    · rw [t]
      simp [swap,ne]
  rw [principal, principal, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), swapped_i mbr,
      mul_add,add_left_comm]
  refine add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ h.Rp.le))
  exact (Finset.sum_le_sum (fun j hj => le j (Finset.ne_of_mem_erase hj))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..)
      (fun _ _ _ => E.height_nonneg _))

private lemma new_cost (hc : s.Legal c) (todo : Finset (Axis g)) (i : Fin g) :
    ∀ᶠ m in highFilter, ∀ a ∈ s.pool (s.roadDeck (swap c i m) (todo.erase i.succ)),
      s.A.h a ≤ ↑(s.m * pay s c.x m * (1 + slack s.n) : ℝ) := by
  have big := (high E).const_mul_atTop h.Rp
  have bigger := big.atTop_mul_const (div_pos h.slack_pos (by norm_num : (0:ℝ)<8))
  filter_upwards [big.eventually (eventually_ge_atTop 1),
    bigger.eventually (eventually_ge_atTop (s.principal c))] with m hm enough a ha
  obtain ⟨b,hb,_,_,hr,_,rfl⟩ := pool_mem_small h ha
  have mbr := road_member.mp hb
  rw [pay,← show b.x = c.x from mbr.1]
  apply h.height (mbr.legal (h.swap_legal hc _ _)) hm _ hr.2
  rw [mul_add,mul_one]
  exact (h.principal_le mbr).trans (add_le_add le_rfl enough)

/-! ## Send all needed labels -/

private lemma cover (hc : s.Legal c) (todo : Finset (Axis g)) (i : Fin g) :
    ∀ᶠ m in highFilter, ∀ a ∈ s.pool (s.roadDeck c todo),
      s.Sends (pay s c.x m) ((1 - 4 / s.n) * v s.n s.j i.succ) a
        (s.extra (s.roadDeck (swap c i m) (todo.erase i.succ))) := by
  rw [eventually_all_finset]
  intro a ha
  obtain ⟨b,hb,k,r,hr,bin,rfl⟩ := pool_mem_small h ha
  have mbr := road_member.mp hb
  apply (h.send (h.valid (mbr.legal hc) r) (i := i) (inv_pos.mpr (h.vp _)) _ _ _).mono
  · intro m sent
    exact sent _ ⟨swap b i m,road_member.mpr (swap_member mbr),k,r,bin,rfl⟩
  · rw [(h.shape ..).height, aperture]; pmoney h only
  · rw [(h.shape ..).lo,mbr.1]
    exact le_add_of_nonneg_right (mul_nonneg hr.1 h.radp.le)
  · change _ < ((v s.n s.j i.succ)⁻¹)⁻¹
    rw [inv_inv]
    exact mul_lt_of_lt_one_left (h.vp _) (sub_lt_self _ (div_pos (by norm_num) h.np))

private lemma road_send (hc : s.Legal c) {a : Fin g → ℝ} (ha : ∀ j, 0 ≤ a j)
    (ci : a i ∈ Set.Ioc (0:ℝ) (2*s.n)) {fee} (low : fee < (a i)⁻¹) :
    ∀ᶠ m in highFilter, ∀ target,
      (InCap 0 1 (s.S.sim (s.roadTest (swap c i m) a)) →
        s.S.sim (s.roadTest (swap c i m) a) ∈ target) →
      s.Sends (pay s c.x m) fee (s.S.sim (s.roadTest c a)) target := by
  apply (h.send (h.road_valid hc ha) (i := i) ci.1 _ (h.road_dims ..).lo.ge low).mono
  · intro m sent target mem
    exact sent _ (mem (h.prices.sim_cap _ (h.road_valid (h.swap_legal hc i m) ha)))
  · rw [(h.road_dims ..).height]
    change _ ≤ s.R / a i
    pmoney h only [ci]

private lemma budget_low (hb : s.Fares β) (i : Fin g) :
    (β i.succ)⁻¹ < (s.via β i)⁻¹ := by
  rw [← one_div,← one_div]
  apply one_div_lt_one_div_of_lt (h.via_ok hb i).1
  rw [via]; pmoney h only

/-! ## Edge construction and route -/

variable [AngleAPI.{1,0}]

private lemma drive_edge (hc : s.Legal c) (hb : s.Fares β) (hi : i.succ ∈ todo) :
    ∃ d M y, s.Legal d ∧
      s.Edge (s.road β c todo) (s.road β d (todo.erase i.succ)) i.succ (β i.succ) M y := by
  let a (j : Fin g) := if j = i then (1 - v s.n s.j i.succ)⁻¹ else 0
  have ci : a i ∈ Set.Ioc (0:ℝ) (2*s.n) := by
    simp only [a,ite_eq_left rfl]
    pmoney h only
  have bound (j) : a j ∈ Set.Icc (0:ℝ) (2*s.n) := by
    by_cases hj : j = i
    · rw [hj]; exact Set.Ioc_subset_Icc_self ci
    rw [show a j = 0 from ite_eq_right hj]
    exact ⟨le_rfl,by positivity⟩
  have nn (j) := (bound j).1
  have low : 1 - slack s.n < (a i)⁻¹ := by
    simp only [a, ite_eq_left rfl, inv_inv, sub_lt_sub_iff_left]
    pmoney h only
  have send_aux := h.road_send hc nn ci low
  have send_test := h.road_send hc (fun j => (h.via_ok hb j).1.le) (h.via_ok hb i)
    (h.budget_low hb i)
  have aux := h.road_valid hc nn
  suffices ev : ∀ᶠ m in highFilter,
      s.Edge (s.road β c todo) (s.road β (swap c i m) (todo.erase i.succ))
        i.succ (β i.succ) (pay s c.x m) (s.S.sim (s.roadTest c a)) by
    obtain ⟨m,e⟩ := ev.exists
    exact ⟨_,_,_,h.swap_legal hc _ _,e⟩
  have lim := h.growth c.x
  filter_upwards [send_test, send_aux, h.new_cost hc todo i, h.cover hc todo i,
    lim.eventually (h.pool_cheap (road_usable hc todo)),
    lim.eventually (h.sim_cheap aux), lim.eventually (h.sim_cheap (h.via_valid hc hb)),
    lim.eventually (eventually_gt_atTop 0), tall_ne (c.P i)]
    with m send lift cost cov old cheap test pos ne
  have legal := h.swap_legal hc i m
  refine ⟨hi,rfl,pos,cost,old,cov,test,send _ (fun cap => ⟨cap,le_rfl⟩),cheap,
    h.prices.sim_cap _ aux,?_,lift _ (fun cap => ⟨cap,?_⟩)⟩
  · intro z hz
    change z ∈ s.pool (s.roadDeck (swap c i m) (todo.erase i.succ)) at hz
    obtain ⟨b,hb,_,r,hr,_,rfl⟩ := pool_mem_small h hz
    have mbr := road_member.mp hb
    refine h.zero_opposite (i := i) aux (h.valid (mbr.legal legal) r)
      ?_ rfl ci.1 (inv_pos.mpr (h.vp _)) ((swapped_i mbr).trans_ne ne) ?_
    · exact (h.le_span b hr).trans (by rw [mbr.1]; exact h.span_road c a)
    · change (a i)⁻¹ + ((v s.n s.j i.succ)⁻¹)⁻¹ ≤ 1
      simp [a]
  · refine h.road_high legal (todo.erase i.succ) (h.road_valid legal nn)
      (h.span_road ..) (h.road_dims ..).height.ge (fun _ hs => hs) ?_ (fun j => (bound j).2)
    intro j aj
    have : j = i := by
      by_contra hj
      exact aj.ne' (show a j = 0 from ite_eq_right hj)
    exact ⟨rfl,by simp [this]⟩

/-- Positive-axis navigation. -/
public lemma drive (hc : s.Legal c) (hb : s.Fares β) (out : 0 ∉ todo) :
    s.Route β (s.road β c todo) := by
  induction todo using Finset.induction_on generalizing c with
  | empty => exact h.finish hc hb
  | @insert i t ni ih =>
    cases i using Fin.cases with
    | zero => exact (out (Finset.mem_insert_self ..)).elim
    | succ i =>
      obtain ⟨d,M,y,legal,e⟩ := h.drive_edge hc hb (Finset.mem_insert_self i.succ t)
      rw [Finset.erase_insert ni] at e
      exact .step (h.road_sound hc hb _) e
        (ih legal (fun hi => out (Finset.mem_insert_of_mem hi)))

end Ready
end Play
end OAI.NumberTheory.BSD.RADCOM.Find
