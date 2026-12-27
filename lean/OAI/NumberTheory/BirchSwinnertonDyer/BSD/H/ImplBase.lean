module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.ImplBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.PF.Fund
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RecordPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Diagonal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct

/-!
# Passing to means and limits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter Flat Topology

variable {F : Type} [Field F] [NumberField F] [Places F]
    {Λ A : Type}

lemma cofinite_abs (x : F) : ∀ᶠ v : FPlace F in cofinite, v.abs x ≤ 1 := by
  simpa [FPlace.abs_apply] using FPlace.eventually_norm_le_one x

lemma abs_bound (x : F) : ∃ c : ℝ, 0 ≤ c ∧ ∀ v : FPlace F, v.abs x ≤ Real.exp c := by
  obtain ⟨b,h⟩ := ((eventually_cofinite.mp (cofinite_abs x)).image (fun v => v.abs x)).bddAbove
  refine ⟨max 0 b, le_max_left .., fun v => le_trans ?_ (Real.add_one_le_exp _)⟩
  by_cases e : v.abs x ≤ 1
  · exact e.trans (le_add_of_nonneg_left (le_max_left ..))
  · exact ((h ⟨v,e,rfl⟩).trans (le_max_right ..)).trans (le_add_of_nonneg_right zero_le_one)

variable [Finite Λ]

lemma tiny_lower [Nonempty Λ] (F : Type) [Field F] [NumberField F] [Places F] :
    ∃ c : ℝ, ∀ {K : Type} [Field K] {t : Temp} {p : TF Point K} {ι : F →+* K}, Reader t p ι →
      ((-(c/t):ℝ):EReal) ≤ (1 : Factor Point K Λ).price p := by
  obtain ⟨c,hc,h⟩ := abs_bound ((Nat.card Λ : F)⁻¹)
  have hn : (Nat.card Λ : F) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨c, fun {_} _ t p ι hr => ?_⟩
  have ht : (t:ℝ) ≠ 0 := by positivity
  have hx := hr.scalar ((Nat.card Λ : F)⁻¹) (c/t) (by positivity)
    (by rw [div_mul_cancel₀ _ ht]; exact h)
  rw [Factor.price_one, coe_le_wbIncl]
  have e := add_le_add_right hx (p.logVal (ι (Nat.card Λ : F)))
  rw [← p.logVal.map_mul, ← map_mul, mul_inv_cancel₀ hn, map_one, p.logVal.map_one,
      map_natCast] at e
  simpa [add_assoc, ← WithBot.coe_add] using
    add_le_add_left e ((↑(-(c/t):ℝ)):WithBot ℝ)

section

/- Temperature-dependent rate agreeing eventually. -/
open Classical in
def DeviceRate (d : Table F A) (t : Temp) : ℝ :=
  if ∀ i, |(d.data t).m i| ≤ (Scheme.tab d).rate then (Scheme.tab d).rate
  else (Set.finite_range fun i => |(d.data t).m i|).bddAbove.choose

lemma deviceRate_bound (d : Table F A) (t : Temp) (i : (d.data t).Row) :
    |(d.data t).m i| ≤ DeviceRate d t := by
  rw [DeviceRate]
  split
  · rename_i h; exact h i
  · exact (Set.finite_range fun i => |(d.data t).m i|).bddAbove.choose_spec ⟨i,rfl⟩

def Scheme.current (k : Scheme F A) (t : Temp) : ℝ := match k with
  | .ink _ => k.rate
  | .tab d => DeviceRate d t

lemma Scheme.eventually_rate (k : Scheme F A) :
    ∀ᶠ t in (uTemp : Filter Temp), k.current t = k.rate := by
  cases k with
  | ink _ => exact Eventually.of_forall fun _ => rfl
  | tab d =>
    filter_upwards [d.bounded.choose_spec] with t h
    exact _root_.ite_eq_left (fun i => (h i).trans (le_abs_self _))

lemma Scheme.rate_nonneg_aux (k : Scheme F A) : 0 ≤ k.rate := by
  cases k with
  | ink _ =>
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Band.mass_pos _).le (Band.pos_b _).le
  | tab _ => exact abs_nonneg _

def Obs.fee (o : Obs F Λ) (t : Temp) := o.2.size * o.1.kind.current t

variable {K : Type} [Field K] {ι : F →+* K} {t : Temp} {p : TF Point K}
    (hr : Reader t p ι)
include hr

lemma Obs.sandwich (o : Obs F Λ) :
    Factor.Allow p (Factor.mapCoeff ι (o.factor t)) (Factor.record o.2.center o.1.sym) (o.fee t) ∧
    Factor.Allow p (Factor.record o.2.center o.1.sym) (Factor.mapCoeff ι (o.factor t)) (o.fee t) := by
  rcases o with ⟨⟨A,f,s|d⟩,u⟩
  · exact ⟨s.allow_self hr _ _, (s.allow_record hr _ _).mono
      (mul_nonneg u.size.coe_nonneg (Scheme.ink s).rate_nonneg_aux)⟩
  · let c := (u.size:ℝ) * DeviceRate d t
    have e (j) : |(u.size:ℝ) * (d.data t).m j| ≤ c := by
      rw [abs_mul, abs_of_nonneg u.size.coe_nonneg]
      exact mul_le_mul_of_nonneg_left (deviceRate_bound ..) u.size.coe_nonneg
    have h (C : Factor Point K Λ) :=
      (d.data t).price_atTest_impl hr d.pos C f u.center u.size
        (fun j => (abs_le.mp (e j)).1) (fun j => (abs_le.mp (e j)).2)
    refine ⟨fun C => (h C).2, fun C => ?_⟩
    rw [← EReal.sub_le_iff_le_add (by simp) (by simp), sub_eq_add_neg, ← EReal.coe_neg]
    exact (h C).1

omit hr in
-- replacement by record; collapse free
lemma Obs.equivalent (o : Obs F Λ) (h : o.2.size = 0) (t : Temp) :
    PF.Equivalent t (o.factor t) (Factor.record o.2.center o.1.sym) := by
  intro _ _ _ _ hr C
  rw [Factor.mapCoeff_record]
  exact le_antisymm (by simpa [fee,h] using (o.sandwich hr).1 C)
    (by simpa [fee,h] using (o.sandwich hr).2 C)

namespace Config

def receipt (W : Config F Λ) (t : Temp) := (W.map fun o => o.fee t).sum

def spread (W : Config F Λ) :=
  (W.map fun o => dist 0 o.2.center * Real.log (Nat.card (Set.range o.1.sym))).sum

omit hr [Finite Λ] in
lemma stable (W : Config F Λ) :
    ∃ c, ∀ᶠ t in (uTemp : Filter Temp), W.receipt t = c := by
  unfold receipt
  induction W using Multiset.induction_on with
  | empty => simp
  | cons o W ih =>
    obtain ⟨c,eq⟩ := ih
    use o.2.size * o.1.kind.rate + c
    filter_upwards [o.1.kind.eventually_rate,eq] with t h e
    rw [Multiset.map_cons,Multiset.sum_cons,e,Obs.fee,h]

lemma receipt_le (W : Config F Λ) :
    Factor.Allow p 1 (Factor.mapCoeff ι (W.factor t)) (W.receipt t) := by
  unfold receipt
  induction W using Multiset.induction_on with
  | empty => simpa using Factor.Allow.refl p (1 : Factor Point K Λ)
  | cons o W ih =>
    have free : Factor.Allow p 1 (Factor.record o.2.center o.1.sym) 0 := by
      intro _; rw [mul_one, EReal.coe_zero, add_zero]
      apply Factor.le_price_record
    simpa using (free.trans (o.sandwich hr).2).mul ih

variable [Nonempty Λ]

private lemma rooted (W : Config F Λ) :
    (Factor.record 0 id * Factor.mapCoeff ι (W.factor t)).price p ≤
      ↑(W.spread + W.receipt t) := by
  unfold spread receipt
  induction W using Multiset.induction_on with
  | empty => simp
  | cons o W ih =>
    rw [factor_cons,map_mul,mul_left_comm,mul_comm (Factor.mapCoeff _ (o.factor t))]
    have held : (Factor.record 0 id : Factor Point K Λ).Holds 0 o.1.sym :=
      fun _ _ e => congrArg o.1.sym (Factor.holds_record 0 id e)
    apply ((o.sandwich hr).1 _).trans
    refine (add_le_add (((held.mul _).price_copy hr.realizes hr.large _).trans
      (add_le_add ih le_rfl)) le_rfl).trans_eq ?_
    simp only [← EReal.coe_add, Multiset.map_cons, Multiset.sum_cons]
    congr 1; abel

def tiny (F : Type) [Field F] [NumberField F] [Places F] (Λ : Type) [Finite Λ] [Nonempty Λ] :=
  (tiny_lower (Λ:=Λ) F).choose

lemma sandwich (W : Config F Λ) :
    let A := Factor.mapCoeff ι (W.factor t)
    A.Bdd p ∧ A.cost p ∈ Set.Icc (-(tiny F Λ / t) - W.receipt t) (W.spread + W.receipt t) := by
  intro A
  have lo : ↑(-(tiny F Λ / t) - W.receipt t) ≤ A.price p := by
    rw [EReal.coe_sub,EReal.sub_le_iff_le_add (by simp) (by simp)]
    exact ((tiny_lower F).choose_spec hr).trans (W.receipt_le hr).here
  have hi : A.price p ≤ ↑(W.spread + W.receipt t) := by
    apply (Factor.le_price_record p _ 0 id).trans
    rw [mul_comm]
    exact W.rooted hr
  have h : A.Bdd p := ⟨((EReal.bot_lt_coe _).trans_le lo).ne',
      (hi.trans_lt (EReal.coe_lt_top _)).ne⟩
  exact ⟨h,h.ge_iff.mp lo,h.le_iff.mp hi⟩

end Config
end

variable [Nonempty Λ]

namespace Config

lemma bdd_geo_impl (W : Config F Λ) (t : Temp) : (W.factor t).Bdd (supply F).geo := by
  simpa [PF.map_id] using (W.sandwich (Reader.geo t)).1

lemma bdd_loc_impl (W : Config F Λ) (v : FPlace F) (t : Temp) (i : (supply F).Ω v t) :
    (W.loc v t).Bdd ((supply F).loc v t i) := (W.sandwich (Reader.loc v t i)).1

lemma dom_localCost_impl (W : Config F Λ) (v : FPlace F) (t : Temp) :
    Dom (W.localCost v t) :=
  Dom.sandwich (Dom.const _) (Dom.const _) (fun i => (W.sandwich (.loc v t i)).2.1)
    (fun i => (W.sandwich (.loc v t i)).2.2)

lemma geo_eq (W : Config F Λ) (t : Temp) :
    (W.factor t).price (supply F).geo = W.global t := (W.bdd_geo_impl t).price_eq

lemma localCost_le_impl (W : Config F Λ) (v : FPlace F) (t : Temp)
    (i : (supply F).Ω v t) : W.localCost v t i ≤ W.global t := by
  unfold localCost
  rw [← (W.bdd_loc_impl v t i).le_iff, ← geo_eq]
  exact (W.integral v t).le_geo t i

end Config

structure Meter (F : Type) [Field F] [NumberField F] [Places F] (t : Temp) where
  K : Type
  [field : Field K]
  ι : F →+* K
  p : TF Point K
  read : Reader t p ι
  invariant (g : Base → Base) (hg : Isometry g) : p.Invariant (Space.map g)

attribute [instance] Meter.field

namespace Meter

def geo (t : Temp) : Meter F t :=
  ⟨_, _, _, .geo t, (supply F).geo_invariant⟩

def loc (v : FPlace F) (t : Temp) (i : (supply F).Ω v t) : Meter F t :=
  ⟨_, _, _, .loc v t i, (supply F).loc_invariant v t i⟩

def pool (c : Channel F) (t : Temp) : Mean (Meter F t) := match c with
  | none => .eval (geo t)
  | some u => (u.mean t).map (loc u.place t)

def signal (W : Config F Λ) {t : Temp} (m : Meter F t) : ℝ :=
  (Factor.mapCoeff m.ι (W.factor t)).cost m.p

lemma signal_eq {t : Temp} (m : Meter F t) (W : Config F Λ) :
    (Factor.mapCoeff m.ι (W.factor t)).price m.p = m.signal W :=
  (W.sandwich m.read).1.price_eq

lemma dom (t : Temp) (W : Config F Λ) : Dom (signal (t:=t) W) :=
  Dom.sandwich (Dom.const _) (Dom.const _) (fun m => (W.sandwich m.read).2.1)
    (fun m => (W.sandwich m.read).2.2)

omit [Nonempty Λ] in
lemma pre_eq (c : Channel F) (W : Config F Λ) (t : Temp) :
    prePrice c W t = pool c t (signal W) := by
  cases c with
  | none =>
    change _ = (Factor.mapCoeff (RingHom.id F) (W.factor t)).cost _
    rw [PF.map_id]; rfl
  | some => rfl

end Meter
open Meter

variable (c : Channel F)

lemma pre_sandwich (W : Config F Λ) (t : Temp) :
    prePrice c W t ∈ Set.Icc (-(Config.tiny F Λ / t) - W.receipt t) (W.spread + W.receipt t) := by
  rw [pre_eq]
  exact ⟨(pool c t).ge (dom _ W) (fun m => (W.sandwich m.read).2.1),
    (pool c t).le (dom _ W) (fun m => (W.sandwich m.read).2.2)⟩

lemma tendsto_price_impl (W : Config F Λ) :
    Tendsto (prePrice c W) uTemp (𝓝 (price c W)) := by
  obtain ⟨b,h⟩ := W.stable
  have h' : Set.Icc (-1-b) (W.spread+b) ∈ uTemp.map (prePrice c W) := by
    have ht : Tendsto (fun t : Temp => Config.tiny F Λ / t) uTemp (𝓝 0) :=
      tendsto_const_nhds.div_atTop uTemp_real
    refine (h.and (ht.eventually (gt_mem_nhds zero_lt_one))).mono (fun t ⟨e,l⟩ => ?_)
    have hh := pre_sandwich c W t
    rw [e] at hh
    exact ⟨(sub_le_sub_right (neg_le_neg l.le) _).trans hh.1, hh.2⟩
  obtain ⟨x,_,lim⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h'
  change Tendsto _ _ _ at lim
  rwa [price, lim.limUnder_eq]

lemma price_void (W : Config F Λ) (hs : W.spread = 0) (hr : ∀ t, W.receipt t = 0) :
    price c W = 0 := by
  refine tendsto_nhds_unique (tendsto_price_impl c W) ?_
  have ht : Tendsto (fun t : Temp => -(Config.tiny F Λ / t)) uTemp (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=Config.tiny F Λ)).div_atTop uTemp_real).neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun t => by simpa [hr] using (pre_sandwich c W t).1)
    (fun t => by simpa [hs,hr] using (pre_sandwich c W t).2)

lemma price_zero_impl : price c (0 : Config F Λ) = 0 :=
  price_void c 0 rfl (fun _ => rfl)

lemma pre_le_global (W : Config F Λ) (t : Temp) :
    prePrice c W t ≤ prePrice none W t := by
  cases c with
  | none => exact le_rfl
  | some u => exact (u.mean t).le (W.dom_localCost_impl _ _) (W.localCost_le_impl _ _)

lemma price_le_global_impl (W : Config F Λ) : price c W ≤ price none W :=
  le_of_tendsto_of_tendsto' (tendsto_price_impl c W) (tendsto_price_impl none W) (pre_le_global c W)

lemma tendsto_deficit (u : Submean F) (W : Config F Λ) :
    Tendsto (fun t => W.global t - prePrice (some u) W t) uTemp (𝓝 (deficit u W)) :=
  (tendsto_price_impl none W).sub (tendsto_price_impl _ _)

lemma deficit_le_impl (u : Submean F) (W : Config F Λ) :
    deficit u W ≤ u.bound * deficit (.full u.place) W := by
  refine le_of_tendsto_of_tendsto' (tendsto_deficit u W)
    ((tendsto_deficit _ W).const_mul _) fun t => ?_
  have := u.dom t _ ((Dom.const (W.global t)).sub (W.dom_localCost_impl _ _))
    (fun _ => sub_nonneg.mpr (W.localCost_le_impl ..))
  rw [map_sub,map_sub,Mean.const,Mean.const] at this
  exact this

/-! ### Passing linear inequalities -/

def Meter.scan {t : Temp} (m : Meter F t) (W : Config F Λ) :=
  (Factor.mapCoeff m.ι (W.factor t)).price m.p

variable {W V U : Config F Λ} {t : Temp} {r : ℝ}

lemma pre_add_bound (h : ∀ m : Meter F t, m.scan W ≤ m.scan V + r) :
    prePrice c W t ≤ prePrice c V t + r := by
  rw [pre_eq, pre_eq, ← (pool c t).const r, ← map_add]
  refine (pool c t).mono (dom _ W) ((dom _ V).add (Dom.const r)) fun m => ?_
  simpa [scan,signal_eq,← EReal.coe_add] using h m

lemma price_add_bound
    (h : ∀ᶠ t in (uTemp : Filter Temp), ∀ m : Meter F t, m.scan W ≤ m.scan V + r) :
    price c W ≤ price c V + r :=
  le_of_tendsto_of_tendsto (tendsto_price_impl c W)
    ((tendsto_price_impl c V).add_const _) (h.mono fun _ => pre_add_bound c)

lemma price_le_bound (h : ∀ t (m : Meter F t), m.scan W ≤ m.scan V) :
    price c W ≤ price c V := by
  rw [← add_zero (price c V)]
  exact price_add_bound c (Eventually.of_forall fun _ _ => by simpa using h ..)

lemma price_eq_bound (h : ∀ t (m : Meter F t), m.scan W = m.scan V) :
    price c W = price c V :=
  le_antisymm (price_le_bound c fun _ _ => (h ..).le) (price_le_bound c fun _ _ => (h ..).ge)

lemma pre_interp (hr : r ∈ Set.Icc (0:ℝ) 1)
    (h : Factor.Interp r (V.factor t) (W.factor t) (U.factor t)) :
    prePrice c U t ≤ (1-r)*prePrice c V t + r*prePrice c W t := by
  simp only [pre_eq]
  have := (pool c t).mono (dom _ U) (((dom _ V).smul (1-r)).add ((dom _ W).smul r))
    (fun m => ((h.mapCoeff m.ι).cost_le m.read.realizes hr
      (V.sandwich m.read).1 (W.sandwich m.read).1).2)
  rwa [map_add,map_smul,map_smul] at this

lemma price_linear (hr : r ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ t, Factor.Interp r (V.factor t) (W.factor t) (U.factor t)) :
    price c U ≤ (1-r)*price c V + r*price c W :=
  le_of_tendsto_of_tendsto' (tendsto_price_impl c U)
    (((tendsto_price_impl c V).const_mul _).add ((tendsto_price_impl c W).const_mul _))
    (fun _ => pre_interp c hr (h _))

/-! ### Label operations -/

variable {Λ' : Type} [Finite Λ']

lemma price_equiv_impl (W : Config F Λ) (e : Λ' ≃ Λ) :
    price c (W.pull e) = price c W := by
  have : Nonempty Λ' := Nonempty.map e.symm inferInstance
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_price_impl c _) (tendsto_price_impl c _)
  refine Eventually.of_forall fun t => ?_
  rw [pre_eq, pre_eq]
  congr 1
  funext m
  rw [← EReal.coe_eq_coe_iff, ← signal_eq, ← signal_eq, Config.factor_pull,
    Factor.mapCoeff_pull, Factor.price_pull_equiv]

lemma price_prod_impl [Nonempty Λ'] (W : Config F Λ) (V : Config F Λ') :
    price c (W.pull Prod.fst + V.pull Prod.snd) = price c W + price c V := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_price_impl c _)
    ((tendsto_price_impl c W).add (tendsto_price_impl c V))
  refine Eventually.of_forall fun t => ?_
  simp only [pre_eq, ← map_add]
  congr 1
  funext m
  rw [Pi.add_apply, ← EReal.coe_eq_coe_iff,EReal.coe_add,
    ← signal_eq, ← signal_eq, ← signal_eq]
  simp only [Config.factor_add,Config.factor_pull,map_mul,Factor.mapCoeff_pull,Factor.price_prod]

omit [Finite Λ] [Nonempty Λ] in
private lemma Config.factor_sum_aux {ι : Type} (s : Finset ι) (f : ι → Config F Λ) (t : Temp) :
    factor (∑ i ∈ s, f i) t = ∏ i ∈ s, (f i).factor t := by
  classical
  induction s using Finset.induction_on <;> simp [*]

lemma price_pi_impl {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (W : ∀ i, Config F (A i)) :
    price c (∑ i, (W i).pull (fun l : ∀ i, A i => l i)) = ∑ i, price c (W i) := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_price_impl c _)
    (tendsto_finsetSum _ fun i _ => tendsto_price_impl c (W i))
  refine Eventually.of_forall fun t => ?_
  simp only [pre_eq, ← map_sum]
  congr 1
  funext m
  have coe (s : Finset ι) (f : ι → ℝ) : ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i:EReal) := by
    classical
    induction s using Finset.induction_on <;> simp [*]
  rw [Finset.sum_apply, ← EReal.coe_eq_coe_iff,coe]
  simp only [← signal_eq,Config.factor_sum_aux,Config.factor_pull,
    map_prod, Factor.mapCoeff_pull, Factor.price_pi]

lemma price_shift_impl (W : Config F Λ) (x : Base) :
    price c (W.shift x) = price c W := by
  apply price_eq_bound
  intro _ m
  unfold scan
  rw [Config.factor_shift, Factor.mapCoeff_map,
    Factor.price_invariant (m.invariant _ (isometry_add_right x))]

omit [Nonempty Λ] in
lemma scan_cons (m : Meter F t) (W : Config F Λ) (o : Obs F Λ) :
    m.scan (o ::ₘ W) =
      (Factor.mapCoeff m.ι (W.factor t) * Factor.mapCoeff m.ι (o.factor t)).price m.p := by
  rw [scan, Config.factor_cons,map_mul,mul_comm]

lemma price_collapse_impl (W : Config F Λ) (o : Obs F Λ) (h : o.2.size = 0) :
    price c (o ::ₘ W) = price c (.record o.2.center o.1.sym ::ₘ W) := by
  apply price_eq_bound
  intro t m
  rw [scan_cons, scan_cons, Obs.factor_record, o.equivalent h t m.read]

lemma price_bare_impl (W : Config F Λ) (f : Λ → A) (p : Pose) :
    price c ((.record f,p) ::ₘ W) = price c (.record p.center f ::ₘ W) := by
  apply price_eq_bound
  intro _ _
  rw [scan_cons, scan_cons, Obs.factor_bare, Obs.factor_record]

lemma price_le_ink_impl (W : Config F Λ) (f : Λ → A) (s : Sensor F A) (p : Pose) :
    price c (.record p.center f ::ₘ W) ≤ price c ((⟨_, f, .ink s⟩, p) ::ₘ W) := by
  apply price_le_bound
  intro t m
  rw [scan_cons, scan_cons, Obs.factor_record, Factor.mapCoeff_record]
  simpa only [EReal.coe_zero,add_zero] using! s.allow_record m.read f p (Factor.mapCoeff m.ι (W.factor t))

lemma price_le_record_impl (W : Config F Λ) (x : Point) (f : Λ → A) :
    price c W ≤ price c (.record x f ::ₘ W) := by
  apply price_le_bound
  intro _ _
  rw [scan_cons, Obs.factor_record, Factor.mapCoeff_record]
  exact Factor.le_price_record ..

lemma Config.Holds.price_record_impl {W : Config F Λ} {x : Point} {f : Λ → A}
    (h : W.Holds x f) : price c (.record x f ::ₘ W) = price c W := by
  apply price_eq_bound
  intro t m
  rw [scan_cons, Obs.factor_record, Factor.mapCoeff_record,
    ((h.factor t).mapCoeff m.ι).mul_record]
  rfl

lemma Config.Holds.price_copy_impl {W : Config F Λ} {x : Point} {f : Λ → A}
    (h : W.Holds x f) (y : Point) :
    price c (.record y f ::ₘ W) - price c W ≤
      dist x y * Real.log (Nat.card (Set.range f)) := by
  rw [sub_le_iff_le_add']
  refine price_add_bound c (Eventually.of_forall fun t m => ?_)
  rw [scan_cons, Obs.factor_record, Factor.mapCoeff_record]
  exact ((h.factor t).mapCoeff m.ι).price_copy m.read.realizes m.read.large y

lemma price_triangle_impl {f : Λ → A} {P : Page} {x y : Plane}
    (hx : W.Holds (P.place x) f) (hy : W.Holds (P.place y) f) (z : Plane) :
    price c (.record (P.place z) f ::ₘ W) - price c W ≤
      (dist x z + dist y z - dist x y) / 2 * Real.log (Nat.card (Set.range f)) := by
  rw [sub_le_iff_le_add']
  refine price_add_bound c (Eventually.of_forall fun t m => ?_)
  rw [scan_cons, Obs.factor_record, Factor.mapCoeff_record]
  exact Factor.price_triangle m.read.realizes m.read.large
    (isometry_iff_dist_eq.mpr P.dist_place)
    ((hx.factor t).mapCoeff m.ι) ((hy.factor t).mapCoeff m.ι) z

lemma price_wire_impl (x y : Point) :
    price c (.record x id ::ₘ {Obs.record y (id : Λ → Λ)}) =
      dist x y * Real.log (Nat.card Λ) := by
  classical
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_price_impl c _) tendsto_const_nhds
    (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [pre_eq, ← (pool c t).const (_ * _)]
  congr 1
  funext m
  rw [← EReal.coe_eq_coe_iff, ← signal_eq, Config.factor_cons,Config.factor_singleton,
    Obs.factor_record, Obs.factor_record, map_mul, Factor.mapCoeff_record, Factor.mapCoeff_record]
  rcases eq_or_ne x y with rfl | h
  · rw [(Factor.holds_record ..).mul_record]
    simp
  · simpa [h, m.p.width_pair,m.read.realizes x y] using
      (Factor.price_diag (Λ:=Λ) m.p {x,y} (by simp))

lemma price_sensor_move_impl (c : Channel F) (W : Config F Λ) (f : Λ → A)
    (s : Sensor F A) (z : s.I → ℝ) (r : NNReal) (hr : 0 < r) (hz : ∀ i, 0 ≤ z i)
    (hx : ∀ i, -(z i) / (r : ℝ) ∈ (s.band i).interval) :
    let y := Base.place s.axis.val
    let s' := {s with band := fun i => (s.band i).grow (-(z i) / r)}
    price c ((⟨_, f, .ink s'⟩, ⟨y,r⟩) ::ₘ W) ≤
      price c (.record y f ::ₘ (⟨_, f, .ink s⟩, ⟨0,r⟩) ::ₘ W) +
        ∑ i, (s.band i).spread (z i) := by
  intro _ _
  refine price_add_bound c (Eventually.of_forall fun t m => ?_)
  rw [scan_cons, scan_cons, Obs.factor_record, Factor.mapCoeff_record,
    Config.factor_cons,map_mul]
  rw [mul_comm _ (Factor.mapCoeff m.ι (W.factor t)), mul_assoc, mul_comm _ (Factor.record _ _)]
  exact s.allow_move m.read f z r hr hz hx _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
