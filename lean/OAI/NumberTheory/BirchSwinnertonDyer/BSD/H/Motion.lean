module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.ImplBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tariff

/-!
# Motion and secants
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H
open Filter Flat Meter Topology
open scoped NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
    {Λ A : Type}

section Dilation

private lemma pose_zero (u : Pose) : u.dilate 0 = ⟨0,0⟩ := by
  obtain ⟨P,⟨x,h⟩,_⟩ := Pages.two u.center u.center
  simp [Pose.dilate, ← h, P.dilate_place (le_refl (0:ℝ))]

private lemma atBase (u : Pose) (a : ℝ≥0) (d : Base) :
    (u.dilate a).atBase d = Space.dilate a (u.atBase d) := by
  refine Space.ext ?_ rfl
  simp [Pose.dilate,Pose.atBase,mul_smul]

omit [NumberField F] [Places F] in
private lemma band_factor (b : Band) (e : Axis) (z : Λ → F) (u : Pose) (t : Temp) (a : ℝ≥0) :
    b.factor e z (u.dilate a) t =
      Factor.map (Space.dilate a) (Factor.scale a (b.factor e z u t)) := by
  simp [Band.factor,Band.layout,atBase]
  congr 2
  · refine Layout.ext ?_ ?_
    · simp
    funext
    simp [Pose.dilate]
    ring
  · simp [Pose.dilate,mul_assoc]

private lemma obs_factor (o : Obs F Λ) (t : Temp) (a : ℝ≥0) :
    (o.dilate a).factor t = Factor.map (Space.dilate a) (Factor.scale a (o.factor t)) := by
  rcases o with ⟨⟨A,f,s|d⟩,u⟩ <;> simp only [Obs.dilate,Obs.factor,Scheme.factor]
  · simp [Sensor.factor, band_factor]; rfl
  · simp [Table.Device.factor,Table.Device.layout,atBase]
    congr 2
    · refine Layout.ext ?_ ?_
      · simp [Pose.dilate]
      funext
      simp [Pose.dilate]
      ring
    · simp [Pose.dilate,mul_assoc]

lemma price_dilate_impl [Finite Λ] [Nonempty Λ] (W : Config F Λ) (a : ℝ≥0) :
    price none (W.dilate a) = a * price none W := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [NNReal.coe_zero,zero_mul]
    apply price_void
    · simp [Config.spread,Config.dilate,Obs.dilate,pose_zero]
    · simp [Config.receipt,Config.dilate,Obs.fee,Obs.dilate,pose_zero]
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_price_impl _ _)
    ((tendsto_price_impl _ _).const_mul _)
  refine Eventually.of_forall fun t => ?_
  have e : (W.dilate a).factor t =
      Factor.map (Space.dilate a) (Factor.scale a (W.factor t)) := by
    unfold Config.dilate
    induction W using Multiset.induction_on <;> simp [*,obs_factor]
  change (W.dilate a).global t = (a:ℝ)*W.global t
  rw [← EReal.coe_eq_coe_iff,EReal.coe_mul, ← Config.geo_eq, ← Config.geo_eq,e]
  exact Factor.price_homogeneous (supply F).geo_homogeneous (by positivity) _

end Dilation

lemma Obs.Interp.factor {r : ℝ} {o p q : Obs F Λ} (h : Interp r o p q)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (t : Temp) :
    Factor.Interp r (o.factor t) (p.factor t) (q.factor t) := by
  rw [Obs.factor,Obs.factor,Obs.factor,h.1,h.2.1]
  rcases q with ⟨⟨A,f,s|d⟩,_⟩
  · exact s.interp f t hr h.2.2
  · exact (d.data t).interpFactor f d.side hr h.2.2

variable [Finite Λ] [Nonempty Λ] (c : Channel F)

lemma price_interp_impl {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {ι : Type*} (s : Multiset ι) {x y z : ι → Obs F Λ}
    (h : ∀ i ∈ s, Obs.Interp t (x i) (y i) (z i)) :
    price c (s.map z) ≤ (1-t)*price c (s.map x) + t*price c (s.map y) := by
  apply price_linear _ ht
  intro _
  induction s using Multiset.induction_on with
  | empty => exact .refl ..
  | cons i s ih =>
    simp only [Multiset.map_cons,Config.factor_cons]
    exact .mul ((h i (by simp)).factor ht _) (ih fun i hi => h i (by simp [hi]))

/-- Extrapolate a chord to bound the slope by limiting growth. -/
private lemma extrap {x y a b : ℝ}
    (h : ∀ u : ℝ, 1 ≤ u → ∃ w : ℝ,
      y ≤ (1-1/u)*x + (1/u)*w ∧ w ≤ a + u*b) :
    y - x ≤ b := by
  suffices y - x ≤ b + 0 by simpa
  refine ge_of_tendsto (tendsto_const_nhds.add
    ((tendsto_const_nhds (x:=a-x)).div_atTop tendsto_id)) ?_
  filter_upwards [eventually_ge_atTop 1] with u hu
  obtain ⟨w,hw,hg⟩ := h u hu
  rw [sub_le_iff_le_add]
  apply hw.trans
  have : 0 < u := zero_lt_one.trans_le hu
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by positivity))).trans_eq ?_
  rw [id_eq]; field_simp; ring

private lemma fraction {u : ℝ} (hu : 1 ≤ u) : 1/u ∈ Set.Icc (0:ℝ) 1 :=
  have h := zero_lt_one.trans_le hu
  ⟨by positivity, (div_le_one h).mpr hu⟩

/-- Deficits do not decrease upon dilation. -/
lemma deficit_grows (v : Submean F) (W : Config F Λ)
    (a : ℝ≥0) (ha : 1 ≤ a) :
    deficit v W ≤ deficit v (W.dilate a) := by
  apply neg_le_neg_iff.mp
  rw [← sub_nonpos]
  refine extrap (a:=0) fun u hu => ?_
  have hpos := zero_lt_one.trans_le hu
  let b : ℝ≥0 := ⟨1+u*((a:ℝ)-1),
    add_nonneg zero_le_one (mul_nonneg hpos.le (sub_nonneg.mpr ha))⟩
  have e : (a:ℝ) = (1-1/u) + 1/u*b := by rw [show (b:ℝ) = 1+u*((a:ℝ)-1) from rfl]; field_simp; ring
  refine ⟨-deficit v (W.dilate b), ?_, by simpa [deficit] using price_le_global_impl (some v) (W.dilate b)⟩
  unfold deficit
  rw [price_dilate_impl, price_dilate_impl]
  have h : price (some v) (W.dilate a) ≤
      (1-1/u)*price (some v) W + (1/u)*price (some v) (W.dilate b) := by
    conv_rhs => lhs; rhs; rw [← Multiset.map_id W]
    apply price_interp_impl _ (fraction hu)
    intro o _
    refine ⟨rfl,rfl,?_⟩
    change Pose.Interp _ o.2 (o.2.dilate b) (o.2.dilate a)
    obtain ⟨P,⟨x,h⟩,_⟩ := Pages.two o.2.center o.2.center
    simp only [Pose.Interp, Pose.dilate, ← h, NNReal.coe_mul,
      P.dilate_place (NNReal.coe_nonneg _)]
    rw [e]
    exact ⟨⟨P,x,_,rfl,rfl, by rw [add_smul,mul_smul]⟩, by ring⟩
  rw [e]
  linarith only [h]

variable (W : Config F Λ) (k : Look F Λ)

private def g (p : Pose) := price c ((k,p) ::ₘ W)
private def recVal (x : Point) := price c (.record x k.sym ::ₘ W)

private lemma convex {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) {p q u : Pose} (h : Pose.Interp r p q u) :
    g c W k u ≤ (1-r)*g c W k p + r*g c W k q := by
  apply price_linear _ hr
  intro t
  simp only [Config.factor_cons]
  exact .mul (Obs.Interp.factor (o:=(k,p)) (p:=(k,q)) (q:=(k,u)) ⟨rfl,rfl,h⟩ hr _) (.refl ..)

private lemma gap (p : Pose) : |g c W k p - recVal c W k p.center| ≤ p.size*k.kind.rate := by
  have e : ∀ᶠ t in (uTemp : Filter Temp), Obs.fee (k,p) t = p.size*k.kind.rate :=
    k.kind.eventually_rate.mono fun _ h => congrArg ((p.size:ℝ)*·) h
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add'] <;> apply price_add_bound <;>
    filter_upwards [e] with t h m <;>
    rw [scan_cons,scan_cons,Obs.factor_record,Factor.mapCoeff_record, ← h]
  · exact (Obs.sandwich m.read (k,p)).1 _
  · exact (Obs.sandwich m.read (k,p)).2 _

private lemma upper (x : Point) (s : ℝ≥0) :
    g c W k ⟨x,s⟩ ≤ recVal c W k x + s*k.kind.rate :=
  sub_le_iff_le_add'.mp (abs_le.mp (gap c W k _)).2

private lemma size_aux (x : Point) (s t : ℝ≥0) (hst : s < t) :
    |g c W k ⟨x,t⟩ - g c W k ⟨x,s⟩| ≤ ((t:ℝ) - s) * k.kind.rate := by
  rw [abs_sub_le_iff]
  constructor
  · refine extrap (a:=recVal c W k x + s*k.kind.rate) fun u hu => ?_
    have hpos := zero_lt_one.trans_le hu
    let v : ℝ≥0 := ⟨s + u*((t:ℝ)-s),
      add_nonneg s.coe_nonneg (mul_nonneg hpos.le (sub_nonneg.mpr hst.le))⟩
    have e : (v:ℝ) = s + u*((t:ℝ)-s) := rfl
    refine ⟨g c W k ⟨x,v⟩, convex _ _ _ (fraction hu) (Pose.interpSize _ ?_),
      (upper ..).trans_eq (by rw [e]; ring)⟩
    rw [e]; field_simp; ring
  · have ht : (0:ℝ) < t := NNReal.coe_pos.mpr (zero_le.trans_lt hst)
    let r : ℝ := s/t
    have hr : r ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold r; positivity,(div_le_one ht).mpr hst.le⟩
    have e : r*t = (s:ℝ) := div_mul_cancel₀ _ ht.ne'
    have h := convex c W k hr (p:=⟨x,0⟩) (q:=⟨x,t⟩) (u:=⟨x,s⟩) (Pose.interpSize x (by simp [e]))
    have g₀ : g c W k ⟨x,0⟩ ≤ recVal c W k x := by simpa using upper c W k x 0
    have g₁ : recVal c W k x - g c W k ⟨x,t⟩ ≤ t*k.kind.rate :=
      (abs_sub_le_iff.mp (gap c W k ⟨x,t⟩)).2
    rw [← e]
    linarith only [h, mul_le_mul_of_nonneg_left (sub_le_sub_right g₀ _ |>.trans g₁)
      (sub_nonneg.mpr hr.2)]

private lemma center (x y : Point) (s : ℝ≥0) :
    g c W k ⟨y,s⟩ - g c W k ⟨x,s⟩ ≤ dist x y * Real.log (Nat.card (Set.range k.sym)) := by
  obtain ⟨P,⟨x,rfl⟩,y,rfl⟩ := Pages.two x y
  refine extrap (a:=recVal c W k (P.place x) + s*k.kind.rate) fun u hu => ?_
  have hpos := zero_lt_one.trans_le hu
  let z := x + u • (y-x)
  refine ⟨g c W k ⟨P.place z,s⟩, convex _ _ _ (fraction hu) ?_, (upper ..).trans ?_⟩
  · refine ⟨⟨P,x,z,rfl,rfl,?_⟩,by dsimp; ring⟩
    dsimp [z]
    rw [smul_add, smul_smul,div_mul_cancel₀ _ hpos.ne',one_smul,
      ← add_assoc, ← add_smul,sub_add_cancel,one_smul,add_sub_cancel]
  · have ed : dist (P.place x) (P.place z) = u * dist (P.place x) (P.place y) := by
      rw [P.dist_place,P.dist_place,dist_comm x z,dist_comm x y,
        dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hpos.le]
    rw [add_right_comm (recVal _ _ _ (P.place x)), ← mul_assoc, ← ed]
    apply add_le_add_left
    refine price_add_bound c (Eventually.of_forall fun t m => ?_)
    simp only [scan_cons,Obs.factor_record,Factor.mapCoeff_record]
    exact Factor.price_move m.read.realizes m.read.large ..

lemma price_move_impl (p q : Pose) :
    |price c ((k,p) ::ₘ W) - price c ((k,q) ::ₘ W)| ≤ k.moveFee p q := by
  rcases p with ⟨x,s⟩
  rcases q with ⟨y,t⟩
  apply (abs_sub_le _ (g c W k ⟨y,s⟩) _).trans
  apply add_le_add
  · rw [abs_sub_le_iff]
    exact ⟨by rw [dist_comm]; exact center .., center ..⟩
  · dsimp only
    rcases lt_trichotomy t s with h | rfl | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h.le))]
      exact size_aux c W k y t s h
    · simp [g]
    · rw [abs_sub_comm, abs_sub_comm (s:ℝ), abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h.le))]
      exact size_aux c W k y s t h

lemma price_moves_impl {ι : Type*} (s : Multiset ι) {x y : ι → Obs F Λ}
    (h : ∀ i ∈ s, (x i).1 = (y i).1) :
    |price c (s.map x) - price c (s.map y)| ≤
      (s.map (fun i => (x i).1.moveFee (x i).2 (y i).2)).sum := by
  suffices ∀ B, |price c (B + s.map x) - price c (B + s.map y)| ≤
      (s.map (fun i => (x i).1.moveFee (x i).2 (y i).2)).sum by simpa using this 0
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    intro B
    simp only [Multiset.map_cons, Multiset.add_cons, Multiset.sum_cons]
    apply (abs_sub_le _ (price c (y i ::ₘ (B + s.map x))) _).trans
    refine add_le_add ?_ (by simpa using ih (fun i hi => h i (by simp [hi])) (y i ::ₘ B))
    have e := h i (by simp)
    rw [show y i = ((x i).1, (y i).2) by rw [e]]
    exact price_move_impl _ _ (x i).1 (x i).2 _

namespace Obs

variable (o : Obs F Λ)

def current (W : Config F Λ) (t : Temp) (k : Scheme F o.1.A) : ℝ :=
  (prePrice none (o.change k ::ₘ W) t - prePrice none (o ::ₘ W) t) / o.2.size

lemma tendsto_current (k : Scheme F o.1.A) :
    Tendsto (fun t => o.current W t k) uTemp (𝓝 (o.tariff W k)) :=
  ((tendsto_price_impl _ _).sub (tendsto_price_impl _ _)).div_const _

lemma current_ok (t : Temp) : IsTariff (o.current W t) := by
  rcases eq_or_ne o.2.size 0 with e | h
  · convert isTariff_const 0
    simp [current,e]
  have hp : 0 < (o.2.size:ℝ) := by positivity
  intro s i
  let cfg x := o.change (.ink (s.grow i x)) ::ₘ W
  let P x := prePrice none (cfg x) t
  let b := s.band i
  refine ⟨⟨convex_Ioo ..,?_⟩,?_⟩
  · intro x hx y hy a r ha hr e
    obtain rfl : a = 1-r := eq_sub_of_add_eq e
    have ht : r ∈ Set.Icc (0:ℝ) 1 := ⟨hr,sub_nonneg.mp ha⟩
    have h : P ((1-r)*x+r*y) ≤ (1-r)*P x + r*P y := by
      apply pre_interp _ ht
      simp only [cfg, Config.factor_cons]
      exact .mul (s.interp_grow _ t ht i hx hy rfl _) (.refl ..)
    simp only [Sensor.resp,current,smul_eq_mul, ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ hp.le
    refine (sub_le_sub_right h _).trans_eq ?_
    dsimp only [P,cfg]; ring
  · have hh {x y δ} (hx : x ∈ b.interval) (hy : y ∈ b.interval) (hn : 0 ≤ δ)
        (hd : y-x ≤ δ) :
        P y ≤ P x + o.2.size*(δ*(b.grow y).mass) := by
      apply pre_add_bound
      intro m
      simp only [cfg,scan_cons]
      exact s.allow_grow m.read o.1.sym o.2 i hx hy hn hd _
    intro x hx y hy xy
    unfold Sensor.resp current
    rw [← sub_div, sub_sub_sub_cancel_right]
    constructor
    · apply div_nonneg (sub_nonneg.mpr _) hp.le
      simpa [P,cfg] using hh hy hx le_rfl (sub_nonpos.mpr xy)
    · rw [div_le_iff₀' hp,sub_le_iff_le_add']
      exact hh hx hy (sub_nonneg.mpr xy) le_rfl

lemma isTariff_impl (o : Obs F Λ) (W : Config F Λ) : IsTariff (o.tariff W) :=
  IsTariff.limit (Eventually.of_forall (o.current_ok W)) fun _ => o.tendsto_current W _

lemma charge_upper :
    UpperLim (fun t => o.1.kind.charge (o.current W t))
      uTemp (o.1.kind.charge (o.tariff W)) :=
  o.1.kind.charge_usc (Eventually.of_forall (o.current_ok W)) fun _ => o.tendsto_current W _

lemma tariff_dilate {a : ℝ≥0} (ha : 0 < a) :
    (o.dilate a).tariff (W.dilate a) = o.tariff W := by
  funext k
  have e (i : Obs F Λ) :
      price none (i.dilate a ::ₘ W.dilate a) = a * price none (i ::ₘ W) := by
    simpa [Config.dilate] using price_dilate_impl (i ::ₘ W) a
  rw [tariff,tariff,show (o.dilate a).change k = (o.change k).dilate a from rfl, e, e]
  dsimp only [dilate,Pose.dilate]
  rw [NNReal.coe_mul, ← mul_sub, mul_div_mul_left _ _ (by positivity)]

lemma charge_dilate_aux {a : ℝ≥0} (ha : 0 < a) :
    (o.dilate a).charge (W.dilate a) = o.charge W := by
  unfold charge
  rw [tariff_dilate _ _ ha]
  simp [dilate,Pose.dilate,ha.ne']

end Obs

lemma Config.charge_dilate_aux {a : ℝ≥0} (ha : 0 < a) :
    (W.dilate a).charge = W.charge := by
  rw [charge,dilate,markSum_map]
  exact markSum_congr W (fun o B _ => o.charge_dilate_aux B ha)

end BSD.H

/-!
# Closure argument for the price cap

Reduce to funding a single observation at sufficiently large size.
We can also approximate observations one at a time by more fundable ones.
-/

namespace BSD.H
open Filter PF Topology
open scoped NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
    {Λ : Type} [Finite Λ]

def Config.Capped (W : Config F Λ) : Prop :=
  ∀ s : Finset (FPlace F), ∑ v ∈ s, wf v * deficit (.full v) W ≤ W.charge

namespace Obs

def Ready (o : Obs F Λ) : Prop :=
  ∀ (W : Config F Λ) (ε : ℝ), 0 < ε → ∀ᶠ t in (uTemp : Filter Temp),
    Funded t (o.factor t) (W.factor t) (prePrice none (o ::ₘ W) t) (o.charge W + ε)

def Eligible (o : Obs F Λ) : Prop := ∀ᶠ r : ℝ≥0 in atTop, (o.dilate r).Ready

/-- Can reduce to the eligible case, even if not eligible. -/
def Valid (o : Obs F Λ) : Prop :=
  ∀ W : Config F Λ, (∀ o' : Obs F Λ, o'.Eligible → Config.Capped (o' ::ₘ W)) →
    Config.Capped (o ::ₘ W)

lemma Eligible.valid {o : Obs F Λ} (h : o.Eligible) : o.Valid :=
  fun _ g => g o h

end Obs

variable [Nonempty Λ]

namespace Obs

lemma geo_eq (o : Obs F Λ) (W : Config F Λ) (t : Temp) :
    (W.factor t * o.factor t).price (supply F).geo = prePrice none (o ::ₘ W) t := by
  rw [mul_comm, ← Config.factor_cons, Config.geo_eq]; rfl

lemma ready_zero {o : Obs F Λ} (h : o.2.size = 0) : o.Ready := by
  intro W ε he
  refine Eventually.of_forall fun t => ?_
  rw [charge, _root_.ite_eq_left h,zero_add]
  refine Funded.subst (o.equivalent h t) ((Funded.record _ _ ?_).mono he.le)
  rw [← Equivalent.geo (o.equivalent h t),geo_eq]

lemma eligible {k : Look F Λ} (K : ℝ)
    (h : ∀ p : Pose, 0 < (p.size : ℝ) → K ≤ p.size → Ready (k,p))
    (q : Pose) : Eligible (k,q) := by
  rcases eq_or_ne q.size 0 with e | e
  · exact Eventually.of_forall fun _ => ready_zero (by simp [dilate,Pose.dilate,e])
  have hp : 0 < (q.size:ℝ) := by positivity
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (K / (q.size:ℝ)).toNNReal]
    with r hr hk
  refine h (q.dilate r) ?_ ?_ <;> simp only [Pose.dilate,NNReal.coe_mul]
  · positivity
  · exact (div_le_iff₀ hp).mp ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr hk))

end Obs

namespace Config

omit [Nonempty Λ] in
private lemma plus (W : Config F Λ) (b : ℝ) :
    markSum W (fun i u => i.charge u + b) = W.charge + Multiset.card W * b := by
  classical
  rw [charge,markSum_eq,markSum_eq]
  simp

lemma capped_ready (W : Config F Λ) (h : ∀ o ∈ W, o.Ready) : W.Capped := by
  classical
  intro s
  have lim : Tendsto (fun ε : ℝ => W.charge + Multiset.card W * ε) (𝓝[>] 0) (𝓝 W.charge) := by
    have ct : Continuous (fun ε : ℝ => W.charge + Multiset.card W * ε) := by fun_prop
    simpa [ContinuousWithinAt] using ct.continuousWithinAt (x:=0) (s:=Set.Ioi 0)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε he
  have ready : ∀ᶠ t in (uTemp : Filter Temp),
      Funded t (W.factor t) 1 (W.global t) (W.charge + Multiset.card W * ε) := by
    have ho := (eventually_all_finset W.toFinset).mpr
      (fun i hi => h i (Multiset.mem_toFinset.mp hi) (W.erase i) ε he)
    filter_upwards [ho] with t ht
    rw [← plus]
    refine Funded.multiset _ W _ (by rw [one_mul]; exact (W.geo_eq t).le) ?_
    rintro i u rfl
    rw [one_mul]
    simpa using! ht i (by simp)
  rw [← add_zero (W.charge + _)]
  apply le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun _ _ => (tendsto_deficit _ W).const_mul _)
    (tendsto_const_nhds.add ((tendsto_const_nhds (x:=Real.log (Nat.card Λ))).div_atTop uTemp_real))
  filter_upwards [ready] with t ht
  refine ht.cap s (fun v => W.dom_localCost_impl v t)
    (fun v => pre_le_global (some (.full v)) _ _) (W.geo_eq t).ge ?_
  intro v i
  rw [here, ← Factor.price_mapCoeff]
  exact (W.bdd_loc_impl v t i).price_eq.le

lemma capped_eligible (W : Config F Λ) (h : ∀ o ∈ W, o.Eligible) : W.Capped := by
  classical
  obtain ⟨r,hr,hok⟩ := ((eventually_ge_atTop (1:ℝ≥0)).and
    ((eventually_all_finset W.toFinset).mpr fun i hi =>
      h i (Multiset.mem_toFinset.mp hi))).exists
  intro s
  rw [← W.charge_dilate_aux (zero_lt_one.trans_le hr)]
  refine le_trans ?_ (capped_ready (W.dilate r) ?_ s)
  · exact Finset.sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_left (deficit_grows _ _ _ hr) (wf_pos _).le
  · intro o ho
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ho
    exact hok i (Multiset.mem_toFinset.mpr hi)

lemma capped_valid (W : Config F Λ) (h : ∀ o ∈ W, o.Valid) : W.Capped := by
  suffices ∀ V, (∀ o ∈ V, o.Eligible) → Capped (W + V) by simpa using this 0 (by simp)
  induction W using Multiset.induction_on with
  | empty => simpa using capped_eligible
  | cons o W ih =>
    intro V hv
    rw [Multiset.cons_add]
    refine h o (by simp) (W+V) fun p hp => ?_
    rw [← Multiset.add_cons]
    apply ih (fun i hi => h i (by simp [hi]))
    simpa [hp] using hv

end Config

lemma Obs.valid_approx {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Obs F Λ} {o : Obs F Λ}
    (h : ∀ᶠ i in l, (f i).Eligible)
    (ct : ∀ (c : Channel F) W,
      Tendsto (fun i => price c (f i ::ₘ W)) l (𝓝 (price c (o ::ₘ W))))
    (hc : ∀ W, UpperLim (fun i => (f i).charge W) l (o.charge W)) :
    o.Valid := by
  intro W hw s
  have lim : UpperLim (fun i => Config.charge (f i ::ₘ W)) l (Config.charge (o ::ₘ W)) := by
    simp only [Config.charge,markSum_cons]
    refine (hc W).add (UpperLim.mark_sum _ fun r V _ => ?_)
    unfold Obs.charge
    split
    · exact UpperLim.const _
    apply Scheme.charge_usc _ (Eventually.of_forall fun _ => Obs.isTariff_impl _ _)
    intro _
    unfold Obs.tariff
    simp only [Multiset.cons_swap _ (f _), Multiset.cons_swap _ o]
    exact ((ct _ _).sub (ct _ _)).div_const _
  exact lim.le (tendsto_finsetSum _ fun _ _ => ((ct none W).sub (ct _ W)).const_mul _)
    (h.mono fun i hi => hw _ hi s)

end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
