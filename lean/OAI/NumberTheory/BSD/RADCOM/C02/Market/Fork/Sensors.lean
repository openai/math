module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Probing
public import OAI.NumberTheory.RankCircuits.DeskTheory.Sensors

@[expose] public section
noncomputable section

/-! ## Source: RC DeskTheory.Tax -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)

variable [Finite Ω] [Nonempty Ω] {x : XReel C Ω α}

namespace XReel

variable (A : XArena C v.2)
include A

lemma mask_tax_cost {y : XCfg S K Ω} (hy : y.Valid) (b : Band) (f : Ω → 𝓞 K)
    (hf : y.Holds 0 f) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    C.cost (.fin v) (y + mask b f (r*t) r) ≤
      C.cost (.fin v) (y + mask b f 0 r) + r*t*span b t := by
  let z : Sensor K Ω := ⟨b,f,0,r⟩
  let z' := { z with center := r*t }
  have ht1 := mul_pos hr ht
  have ht2 := (mul_lt_of_lt_one_right hr ht')
  have old : 0 ∈ Set.Ioo z.minus z.plus := by simp [z, Sensor.minus, Sensor.plus,hr]
  have new : 0 ∈ Set.Ioo z'.minus z'.plus := ⟨sub_neg.mpr ht2,add_pos ht1 hr⟩
  have g (u : ℝ) : (mask (S := S) b f u r).Good := good_mask.mpr hr.le
  have h := A.add_shift_sensor (ts := 0) (z := z)
    ⟨hy.add (g 0),by simp⟩ (by simp [mask,z]) old (by simpa using hf.add) ht1.le
  dsimp only at h
  rw [show { z with center := z.center + r*t } = z' from by simp [z,z']] at h
  have hi : z'.hi 0 = b.b / (1-t) := by
    simp [z',z,Sensor.hi,Sensor.minus, show r - r*t = (1-t)*r by ring]
    exact mul_div_mul_right _ _ hr.ne'
  have lo : z'.lo 0 = b.a / (1+t) := by
    simp [z',z,Sensor.lo,Sensor.plus, show r*t+r = (1+t)*r by ring]
    exact mul_div_mul_right _ _ hr.ne'
  specialize h new
  rw [A.base ((hy.add (g 0)).add (g (r*t))), A.base (hy.add (g 0)), hi, lo] at h
  refine le_trans ?_ h
  rw [add_right_comm]
  exact C.mono _ (hy.add (g (r*t))) (g 0)

lemma Stock.mask_tax (hx : x.Stock) {T : XCfg S K α} (hT : T.Good)
    (b : Band) (f : α → 𝓞 K) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    x.price .cold (T + mask b f t 1) ≤ x.price .cold (T + mask b f 0 1) + t * span b t := by
  have g (u) : (T + mask b f u 1).Good := hT.add (by simp)
  apply le_of_tendsto_of_tendsto (hx.cold_limit (.fin v) (g t))
    ((hx.cold_limit (.fin v) (g 0)).add_const _)
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [← show r*t*span b t / r = t * span b t by field_simp, ← add_div,
    div_le_div_iff_of_pos_right hr]
  apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ ((g _).scale hr.le))
    ((hx.roll.tendsto _ ((g _).scale hr.le)).add_const _)
  filter_upwards [Clock.eventually_ge 0] with s hs
  simp only [XShot.bill,trial_q,sub_add_eq_add_sub,sub_le_sub_iff_right,trial_cfg,
    map_add,scale_mask,mul_zero,mul_one,pull_mask,← add_assoc]
  exact mask_tax_cost A (hx.roll.trial_valid (hT.scale hr.le) hs) b (f ∘ x.port)
    ((hx.ported hs).comp f).add hr ht ht'

lemma Stock.family_tax (hx : x.Stock) {I : Type} (b : I → Band) (f : I → α → 𝓞 K)
    (s : Finset I) {T : XCfg S K α} (hT : T.Good)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    x.price .cold (T + ∑ i ∈ s, mask (b i) (f i) t 1) ≤
      x.price .cold (T + ∑ i ∈ s, mask (b i) (f i) 0 1) + t * ∑ i ∈ s, span (b i) t := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty => simp
  | @insert i s hi ih =>
    have m := hx.mask_tax A
      (T := T + ∑ j ∈ s, mask (b j) (f j) 0 1)
      (hT.add (by simp)) (b i) (f i) ht ht'
    rw [add_right_comm T _ (mask _ _ t _), add_right_comm T _ (mask _ _ 0 _)] at m
    simp only [Finset.sum_insert hi, ← add_assoc]
    rw [mul_add, ← add_assoc]
    exact (ih (hT.add (by simp))).trans (add_le_add_left m _)

lemma Ready.array_loss (hx : x.Ready) {I : Type} [Fintype I]
    (b : I → Band) (f : I → α → 𝓞 K) :
    x.loss (array S b f) ≤ ∑ i, (b i).ell := by
  apply ge_of_tendsto (tendsto_finsetSum _ fun i _ => span_limit (b i))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  apply le_of_mul_le_mul_left _ ht.1
  refine le_of_add_le_add_left ((hx.slope good_array t).trans ?_)
  simpa [array] using hx.family_tax A b f Finset.univ good_zero ht.1 ht.2

lemma Ready.mask_loss (hx : x.Ready) (b : Band) (f : α → 𝓞 K) :
    x.loss (mask b f 0 1) ≤ b.ell := by
  simpa [array] using hx.array_loss A (fun _ : Unit => b) (fun _ => f)

end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Plant -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)

variable [Finite Ω] [Nonempty Ω] {x : XReel C Ω α}

variable {T : XCfg S K α} {b : Band} {f : α → 𝓞 K} {t : ℝ}

lemma plantedX {A : XArena C v.2} {w : World S v.1 α} (h : (x.attach T).Watches A w)
    (mem : ⟨b,f,t,1⟩ ∈ T.sensors)
    {e : Band} (he : Shutter b t e) (F : Frame S) (j : Band) (hj : j.Inside e) :
    w.Tag F (F.slab j) v.2 1 f := by
  apply (w.tag_one F (F.slab_cell j) _ _).mpr
  rw [← norm_eq_zero]
  let word := (Word.leaf (fun i => v.2 (f i))).cut F _ (F.slab_cell j)
  suffices w.N word ≤ 0 by
    simpa [World.N, word, Model.Symbol.eval] using this
  rcases he with ⟨ht, ht', ea, eb⟩
  have hp := neg_lt_iff_pos_add'.mp ht
  have hm := sub_pos.mpr ht'
  let δ := min (j.a * (1+t) - b.a) (b.b - j.b * (1-t))
  have pos : 0 < δ :=
    lt_min (sub_pos.mpr ((div_lt_iff₀ hp).mp (ea ▸ hj.1)))
      (sub_pos.mpr ((lt_div_iff₀ hm).mp (eb ▸ hj.2)))
  have tn : Tendsto Clock.now horizon atTop :=
    tendsto_atTop.2 Clock.eventually_now
  apply le_of_tendsto_of_tendsto (h.atWord word)
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tn.atTop_mul_const pos))
  filter_upwards [h.exposed, tn.eventually (eventually_gt_atTop 0)] with s hs hn
  let z : Sensor K Ω := ⟨b,f ∘ x.port,s.now*t,s.now⟩
  dsimp [XSession.signal, word]
  rw [Word.map,Word.map]
  refine A.sensor hs.valid (z := z) ?_ ?_ (hs.held.comp f) F j (s.now * δ) ?_
  · dsimp only [XReel.bare]
    rw [XReel.attach_cfg,sensors_add]
    apply Multiset.mem_add.mpr
    right
    rw [pull,sensors_map,scale,sensors_map]
    refine Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr ⟨_,mem,rfl⟩,?_⟩
    simp [z]
  · exact ⟨sub_neg.mpr (mul_lt_of_lt_one_right hn ht'), by
      simpa [add_comm, z, Sensor.plus, mul_add] using mul_pos hn hp⟩
  · intro r hr
    dsimp [z, Sensor.tent, Sensor.plus, Sensor.minus]
    have d₁ : δ ≤ r * (1+t) - b.a :=
      (min_le_left _ _).trans (by gcongr; exact hr.1.le)
    have d₂ : δ ≤ b.b - r * (1-t) :=
      (min_le_right _ _).trans (by gcongr; exact hr.2.le)
    exact le_min (by linarith [mul_le_mul_of_nonneg_left d₁ hn.le])
      (by linarith [mul_le_mul_of_nonneg_left d₂ hn.le])

lemma XEstate.plant [WAPI] [IsGalois ℚ K] {k : XKit C} (E : XEstate k) (hx : x.Stock)
    (hT : T.Good) (mem : ⟨b,f,t,1⟩ ∈ T.sensors)
    {e : Band} (he : Shutter b t e) :
    (k.desk (hx.upgrade hT)).Tag e f := by
  intro v F j hj
  exact World.TagRules.carries_tag ((E.intermediate hx hT v).comp f) (F.slab_cell j)
    ⟨j.a,j.b,subset_rfl⟩ (plantedX ((hx.attach hT).watches _) mem he F j hj)

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Prize -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)

variable [Finite Ω] [Nonempty Ω] {x : XReel C Ω α}

namespace XReel

variable {A : XArena C v.2} {w : World S v.1 α} {f : α → 𝓞 K}

lemma Stock.swap (hx : x.Stock) (hw : x.Watches A w)
    {b : Band} {k r : ℝ} (hk : 1 < k) (hr : 0 < r)
    (F : Frame S)
    (pay : w.N (zone (.leaf fun i => v.2 (f i)) F (expand b k hk)) <
      Real.exp (-(factor b k*r))) :
    ∃ s > 0, x.price (.fin v) (mask b f r s) ≤ x.price (.fin v) 0 := by
  obtain ⟨s,sp,mid,lo,hi,tent⟩ := prize_shape b (f ∘ x.port) hk hr
  let z : Sensor K Ω := ⟨b,f ∘ x.port,r,s⟩
  refine ⟨s,sp, hx.roll.compare_raw _ (good_mask.mpr sp.le) good_zero ?_⟩
  filter_upwards [hw.exposed,(hw.atWord _).eventually (gt_mem_nhds pay)]
    with t ht lim
  rw [trial_cfg,trial_cfg,pull_mask,map_zero,add_zero]
  have val : (x.shot t).cfg.Valid := ht.valid.1
  rw [← A.base (val.add (good_mask.mpr sp.le)), ← A.base val]
  refine (A.add_sensor ht.valid z mid (ht.held.comp f) F ?_).le
  intro i l h a bound
  have sub : i ⊆ expand b k hk := Band.subset_iff.mpr ⟨lo.trans l,h.trans hi⟩
  obtain ⟨q,hq⟩ := Set.nonempty_Ioo.mpr i.lt
  have lower := (bound q hq).trans (tent q)
  have save := (zone_mono (ht.realizable A) _ _ sub).trans
    (lim.le.trans (Real.exp_le_exp.mpr (neg_le_neg lower)))
  rw [XSession.signal,Function.comp_apply,zone,Word.map,Word.map] at save
  exact save

variable (b : Band) (f : α → 𝓞 K)

lemma Ready.mask_pay (hx : x.Ready) (v : Flavor K) {s : ℝ} (hs : 0 ≤ s) (r : ℝ) :
    (x.upgrade (mask b f 0 1)).price v 0 + r * x.loss (mask b f 0 1) ≤
      x.price v (mask b f r s) := by
  have g : (mask (S := S) b f 0 1).Good := good_mask.mpr zero_le_one
  have h := hx.support v g good_zero hs r
  rw [add_zero, scale_mask,mul_one,mul_zero,shift_mask,zero_add] at h
  exact (le_sub_iff_add_le.mp h).trans (sub_le_self _ (mul_nonneg hs (hx.roll.nonneg g)))

lemma Ready.reward_pos (hx : x.Ready) (hw : x.Watches A w)
    {k r : ℝ} (hk : 1 < k) (hr : 0 < r) (F : Frame S)
    (pay : w.N (zone (.leaf fun i => v.2 (f i)) F (expand b k hk)) ≤
      Real.exp (-(factor b k*r))) :
    (x.upgrade (mask b f 0 1)).price (.fin v) 0 + r * x.loss (mask b f 0 1) ≤
      x.price (.fin v) 0 := by
  have lim : Tendsto (fun r => r) (𝓝[<] r) (𝓝 r) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  apply le_of_tendsto ((lim.mul_const _).const_add _)
  filter_upwards [Ioo_mem_nhdsLT hr] with u hu
  obtain ⟨s,hs,g⟩ := hx.swap hw hk hu.1 F (pay.trans_lt (Real.exp_lt_exp.mpr
    (neg_lt_neg (mul_lt_mul_of_pos_left hu.2 (factor_pos b hk)) )))
  exact (hx.mask_pay b f _ hs.le u).trans g

lemma Ready.arch_discount (hx : x.Ready) (σ : Arch K)
    {h d : ℝ} (hh : 0 ≤ h) (hw : Width f h) (hd : 1 ≤ d) :
    (x.upgrade (mask b f 0 1)).price (.arch σ) 0 +
      (-((h+d)/b.a) * x.loss (mask b f 0 1) - 100 * Real.exp (-d) / b.a) ≤
      x.price (.arch σ) 0 := by
  let s := (h+d)/b.a
  have s0 : 0 ≤ s := div_nonneg (add_nonneg hh (zero_le_one.trans hd)) b.pos.le
  rw [← add_sub_assoc,sub_le_iff_le_add]
  refine (hx.mask_pay b f _ s0 (-s)).trans ?_
  apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ (good_mask.mpr s0))
    ((hx.roll.tendsto_base _).add_const _)
  filter_upwards [Clock.eventually_ge 0] with t ht
  rw [XShot.bill,trial_cfg,trial_q,pull_mask,XShot.bill,sub_add_eq_add_sub,
    sub_le_sub_iff_right]
  refine C.arch_held (hx.valid ht) (z := ⟨b, f ∘ x.port,-s,s⟩) s0
    (by simpa [Sensor.plus] using (hx.ported ht).comp f) hd ?_
  intro i
  change d + Real.log (max 1 ‖σ (f (x.port i))‖) ≤ (h+d)/b.a * b.a
  rw [div_mul_cancel₀ _ b.pos.ne', add_comm h, add_le_add_iff_left,
    Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp_iff.mpr hh) (hw _ _)

end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Ink -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)
open XKit
variable [WAPI] {k : XKit C}

open XReel

variable {I : Type} [Fintype I] {b : I → Band} {f : I → α → 𝓞 K}

omit [WAPI] [NumberField K] in
lemma mem_arrayX (t : ℝ) (i : I) :
    ⟨b i,f i,t,1⟩ ∈ (XCfg.shift t (array S b f)).sensors := by
  rw [array, map_sum,sensors_sum]
  exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, by rw [shift_mask]; simp [mask]⟩

namespace XEstate

variable [IsGalois ℚ K] (E : XEstate k) [Finite α] [Nonempty α]
include E

lemma span_lower (hb : ∀ i, (b i).b ≤ (b i).a * (v.1.val:ℝ)) (hs : Spread v f)
    {t : ℝ} (ht : -1 < t) (ht' : t ≤ 0) :
    (∑ i, span (b i) t) ≤ (fresh C α).loss (XCfg.shift t (array S b f)) := by
  have g : (XCfg.shift t (array S b f)).Good := by simp [good_array]
  rw [loss, fresh_e, ← k.desk_e (fresh_ready.upgrade g), le_sub_comm]
  have := E.grading
  have := E.probing
  apply SpreadCap.bound _ hs
  intro i
  rcases span_cases (b i) ht ht' with le | ⟨e,h,eqn,sub⟩
  · exact .inl le
  · refine .inr ⟨e, ?_, E.plant fresh_ready.toStock g (mem_arrayX t i) h, eqn.le⟩
    obtain ⟨l,r⟩ := Band.subset_iff.mp sub
    exact r.trans ((hb i).trans (mul_le_mul_of_nonneg_right l (by positivity)))

lemma rate_lower (hb : ∀ i, (b i).b ≤ (b i).a * (v.1.val:ℝ)) (hs : Spread v f) :
    (∑ i, (b i).rate) ≤ (fresh C α).price .cold (array S b f) := by
  have g (t) : (XCfg.shift t (array S b f)).Good := by simp [good_array]
  rw [← XCfg.shift_zero (x := array S b f)]
  refine Eddy.integrate b (fun t => (fresh C α).price .cold (XCfg.shift t _))
    (fun t => fresh_ready.roll.nonneg (g t)) ?_
  intro s t h st t0
  have sl := fresh_ready.slope (C := C) (g s) (t-s)
  rw [XCfg.shift_shift,add_sub_cancel] at sl
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (E.span_lower hb hs h (st.trans t0)) (sub_nonneg.mpr st)) _) sl

lemma marker (hb : ∀ i, (b i).b ≤ (b i).a * (v.1.val:ℝ)) (hs : Spread v f) :
    ∃ x : Desk k.setup α, Marker x b f := by
  refine ⟨k.desk (mark_ready (b := b) (f := f)), ?_, ?_, ?_⟩
  · intro i
    exact E.plant fresh_ready.toStock good_array
      (by simpa using mem_arrayX (S := S) (b := b) (f := f) 0 i) (shutter_zero _)
  · rw [k.desk_e,mark, ← fresh_e (C := C), eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
    apply le_antisymm _ (fresh_ready.array_loss (E.arena v) b f)
    simpa [span_zero] using E.span_lower hb hs (by norm_num) le_rfl
  · intro U r d hd c
    rw [k.desk_liquid]
    simpa using mark_ticket (E.rate_lower hb hs) r d hd c

end XEstate

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Sensors -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)
open XKit
variable [WAPI] {k : XKit C}

namespace XEstate

variable (E : XEstate k) [Finite Ω] [Nonempty Ω] {x : XReel C Ω α}
include E

lemma reward (hx : x.Ready) (b : Band) (f : α → 𝓞 K) (r : ℝ)
    (h : Reward (k.desk hx) b f v r) :
    (x.upgrade (mask b f 0 1)).price (.fin v) 0 + r * x.loss (mask b f 0 1) ≤
      x.price (.fin v) 0 := by
  rcases h with rfl|⟨pos,j,hj,F,h⟩
  · rw [zero_mul,add_zero]
    exact hx.upgrade_na .fin (by simp) good_zero
  exact hx.reward_pos b f (E.watch hx v) hj pos F (by
    simpa [radialNorm, World.N,zone,Model.Symbol.eval] using h)

variable [IsGalois ℚ K]

lemma step_reel (hx : x.Ready) (b : Band) (f : α → 𝓞 K) :
    ∃ y, SensorStep (k.desk hx) b f y := by
  have hT : (mask (S := S) b f 0 1).Good := by simp
  refine ⟨k.desk (hx.upgrade hT), ?_⟩
  constructor
  · exact k.dom_of_extension _ _ (hx.upgrade_ext hT)
  · exact E.upgrade hx hT
  · exact E.plant hx.toStock hT (by simp [mask]) (shutter_zero b)
  · rw [desk_e,desk_e]
    exact hx.mask_loss (E.arena Classical.ofNonempty) b f
  · intro h d hh hw hd s r hr
    rw [desk_e,desk_e,desk_ht,desk_ht]
    have pay := hx.liquid_rebate (hx.upgrade hT) (t := 0) (u := 0)
      (fun _ => hx.upgrade_na .fin hT good_zero) s (fun v => r v * x.loss (mask b f 0 1))
      (fun _ => _)
      (fun v m => E.reward hx b f _ (hr v m))
      (fun σ => hx.arch_discount b f σ hh hw hd)
    rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,
      ← mul_assoc (wt K) (Fintype.card (Arch K):ℝ), arch_count,
      ← Finset.sum_mul, XReel.Ready.liquid_zero, XReel.Ready.liquid_zero] at pay
    unfold XReel.loss at pay
    linarith only [pay, hx.upgrade_cap hT]

theorem sensors : Sensors k.setup where
  cap x v b f := by
    have := E.grading
    have := E.probing
    exact SpreadCap.ceiling x v b f
  marker _ _ _ := E.marker
  sensor x := E.step_reel (st x).ready

end XEstate

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
