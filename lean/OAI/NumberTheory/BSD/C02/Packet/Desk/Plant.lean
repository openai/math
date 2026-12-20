module

public import OAI.NumberTheory.BSD.C02.Packet.Desk.Sees
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Traffic
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Factory
public import OAI.NumberTheory.BSD.C02.Packet.Arena
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Panel
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Ray

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mill.BuildDesk

open RankCircuits hiding Config
open DeskTheory
open DeskTheory.Proof

variable {O : Objects}

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}

variable {T : Config O S K α} {b : Band} {f : α → 𝓞 K} {t : ℝ}

def Shutter (b : Band) (t : ℝ) (e : Band) : Prop :=
  -1 < t ∧ t < 1 ∧ e.a = b.a/(1+t) ∧ e.b = b.b/(1-t)

lemma shutter_zero (b : Band) : Shutter b 0 b := by simp [Shutter]

lemma planted {A : Arena C v.2} {w : World S v.1 α} (h : (x.attach T).Watches A w)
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
  dsimp [Session.signal, word]
  rw [Word.map,Word.map]
  refine A.sensor hs.valid (z := z) ?_ ?_ (hs.held.comp f) F j (s.now * δ) ?_
  · dsimp only [Reel.bare]
    rw [Reel.attach_cfg,sensors_add]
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

lemma Estate.plant [WAPI] [IsGalois ℚ K] {k : Kit C} (E : Estate k) (hx : x.Stock)
    (hT : T.Good) (mem : ⟨b,f,t,1⟩ ∈ T.sensors)
    {e : Band} (he : Shutter b t e) :
    (k.desk (hx.upgrade hT)).Tag e f := by
  intro v F j hj
  exact World.TagRules.carries_tag ((E.intermediate hx hT v).comp f) (F.slab_cell j)
    ⟨j.a,j.b,subset_rfl⟩ (planted ((hx.attach hT).watches _) mem he F j hj)


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}

lemma factor_pos (b : Band) {k : ℝ} (hk : 1 < k) : 0 < factor b k :=
  add_pos b.pos' (div_pos (half_pos (sub_pos.mpr b.lt)) (sub_pos.mpr hk))

omit [NumberField K] in
lemma prize_shape (b : Band) (f : α → 𝓞 K) {k r : ℝ} (hk : 1 < k) (hr : 0 < r) :
    ∃ s > 0,
      let z : Sensor K α := ⟨b,f,r,s⟩
      0 ∈ Set.Ioo z.minus z.plus ∧
      (expand b k hk).a ≤ z.lo 0 ∧ z.hi 0 ≤ (expand b k hk).b ∧
      ∀ t, z.tent 0 t ≤ factor b k * r := by
  let u := r/(k-1)
  have up := div_pos hr (sub_pos.mpr hk)
  have kp := zero_lt_one.trans hk
  let s := r+u
  have sk : s = k*u := by
    dsimp [s,u]
    field_simp [(sub_pos.mpr hk).ne']
    ring
  have sp : 0 < s := add_pos hr up
  have plus := add_pos hr sp
  have minus : r-s = -u := by unfold s; ring
  refine ⟨s,sp,?_⟩
  dsimp [Sensor.minus,Sensor.plus, Sensor.lo,Sensor.hi,expand,Sensor.tent]
  rw [minus]
  simp only [sub_zero,zero_sub,neg_neg]
  refine ⟨⟨neg_lt_zero.mpr up, plus⟩, (div_le_div_iff₀ kp plus).mpr ?_,
    (div_le_iff₀ up).mpr ?_, ?_⟩
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ b.pos.le
    linarith [mul_lt_mul_of_pos_left hk hr]
  · rw [sk,mul_assoc]
  · intro t
    rw [show factor b k * r = b.b*r + (b.b-b.a)/2 * u by unfold factor u; ring]
    rw [min_le_iff]
    rcases le_total t ((b.a+b.b)/2) with h|h
    · left
      have := mul_le_mul_of_nonneg_left h plus.le
      dsimp [s] at *
      linarith
    · right
      have := mul_le_mul_of_nonneg_left h up.le
      dsimp [s,u] at *
      linarith

def zone {L : Type} (w : Word S L α) (F : Frame S) (b : Band) :=
  w.cut F (F.slab b) (F.slab_cell b)

lemma zone_mono {L : Type} [NormedField L] {N : Word S L α → ℝ}
    (h : Realizable.{1} N) (w : Word S L α) (F : Frame S)
    {i j : Band} (sub : i ⊆ j) :
    N (zone w F i) ≤ N (zone w F j) := by
  obtain ⟨M,x,hx⟩ := h
  have sub' : F.slab i ⊆ F.slab j := fun _ m => sub m
  rw [← hx, ← hx,zone,zone,Model.Symbol.eval, Model.Symbol.eval]
  simpa [M.act.inter F (F.slab_cell i) (F.slab_cell j), Set.inter_eq_left.mpr sub'] using
    M.contraction F (F.slab_cell i) (M.act.e F (F.slab j) (x.eval w))

namespace Reel

variable {A : Arena C v.2} {w : World S v.1 α} {f : α → 𝓞 K}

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
  rw [Session.signal,Function.comp_apply,zone,Word.map,Word.map] at save
  exact save

variable (b : Band) (f : α → 𝓞 K)

lemma Ready.mask_pay (hx : x.Ready) (v : Flavor K) {s : ℝ} (hs : 0 ≤ s) (r : ℝ) :
    (x.upgrade (mask b f 0 1)).price v 0 + r * x.loss (mask b f 0 1) ≤
      x.price v (mask b f r s) := by
  have g : (mask (O := O) (S := S) b f 0 1).Good := good_mask.mpr zero_le_one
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
  rw [Shot.bill,trial_cfg,trial_q,pull_mask,Shot.bill,sub_add_eq_add_sub,
    sub_le_sub_iff_right]
  refine C.arch_held (hx.valid ht) (z := ⟨b, f ∘ x.port,-s,s⟩) s0
    (by simpa [Sensor.plus] using (hx.ported ht).comp f) hd ?_
  intro i
  change d + Real.log (max 1 ‖σ (f (x.port i))‖) ≤ (h+d)/b.a * b.a
  rw [div_mul_cancel₀ _ b.pos.ne', add_comm h, add_le_add_iff_left,
    Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp_iff.mpr hh) (hw _ _)

end Reel


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}

def span (b : Band) (t : ℝ) :=
  max 0 (Real.log ((b.b / (1-t)) / (b.a / (1+t))))

lemma span_zero (b : Band) : span b 0 = b.ell := by
  simpa [span,Band.ell] using max_eq_right b.ell_pos.le

lemma span_limit (b : Band) : Tendsto (span b) (𝓝[>] 0) (𝓝 b.ell) := by
  rw [← span_zero]
  apply tendsto_nhdsWithin_of_tendsto_nhds
  change ContinuousAt (span b) 0
  have := b.pos
  have := b.pos'
  unfold span
  fun_prop (disch := positivity)

namespace Reel

variable (A : Arena C v.2)
include A

lemma mask_tax_cost {y : Config O S K Ω} (hy : y.Valid) (b : Band) (f : Ω → 𝓞 K)
    (hf : y.Holds 0 f) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    C.cost (.fin v) (y + mask b f (r*t) r) ≤
      C.cost (.fin v) (y + mask b f 0 r) + r*t*span b t := by
  let z : Sensor K Ω := ⟨b,f,0,r⟩
  let z' := { z with center := r*t }
  have ht1 := mul_pos hr ht
  have ht2 := (mul_lt_of_lt_one_right hr ht')
  have old : 0 ∈ Set.Ioo z.minus z.plus := by simp [z, Sensor.minus, Sensor.plus,hr]
  have new : 0 ∈ Set.Ioo z'.minus z'.plus := ⟨sub_neg.mpr ht2,add_pos ht1 hr⟩
  have g (u : ℝ) : (mask (O := O) (S := S) b f u r).Good := good_mask.mpr hr.le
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

lemma Stock.mask_tax (hx : x.Stock) {T : Config O S K α} (hT : T.Good)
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
  simp only [Shot.bill,trial_q,sub_add_eq_add_sub,sub_le_sub_iff_right,trial_cfg,
    map_add,scale_mask,mul_zero,mul_one,pull_mask,← add_assoc]
  exact mask_tax_cost A (hx.roll.trial_valid (hT.scale hr.le) hs) b (f ∘ x.port)
    ((hx.ported hs).comp f).add hr ht ht'

lemma Stock.family_tax (hx : x.Stock) {I : Type} (b : I → Band) (f : I → α → 𝓞 K)
    (s : Finset I) {T : Config O S K α} (hT : T.Good)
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

end Reel


end

section


open Real Filter

namespace Eddy

/-- Binary entropy potential, stopped at its minimum. -/
def stop (b : Band) := (b.a - b.b)/(b.a+b.b)

def L (b : Band) (t : ℝ) := (1+t)/(1 + stop b)
def R (b : Band) (t : ℝ) := (1-t)/(1 - stop b)

def energy (b : Band) (t : ℝ) := (1+t)*log (L b t) + (1-t)*log (R b t)

def pot (b : Band) (t : ℝ) := energy b (max (stop b) t)

variable (b : Band)

lemma stop_mem : stop b ∈ Set.Ioo (-1) 0 := by
  have h := add_pos b.pos b.pos'
  exact ⟨(lt_div_iff₀ h).mpr (by linarith [b.pos]),
    div_neg_of_neg_of_pos (sub_neg.mpr b.lt) h⟩

lemma posL : 0 < 1 + stop b := neg_lt_iff_pos_add'.mp (stop_mem b).1

lemma posR : 0 < 1 - stop b := sub_pos.mpr ((stop_mem b).2.trans zero_lt_one)

lemma pot_bot : pot b (-1) = 0 := by
  rw [pot,max_eq_left (stop_mem b).1.le]
  simp [energy,L,R,(posL b).ne',(posR b).ne']

lemma L_eq (t : ℝ) : L b t = (1+t)*(b.a+b.b)/(2*b.a) := by
  have h : 1 + stop b = 2*b.a/(b.a+b.b) := by
    unfold stop
    field_simp [(add_pos b.pos b.pos').ne']
    ring
  rw [L,h,div_div_eq_mul_div]

lemma R_eq (t : ℝ) : R b t = (1-t)*(b.a+b.b)/(2*b.b) := by
  have h : 1 - stop b = 2*b.b/(b.a+b.b) := by
    unfold stop
    field_simp [(add_pos b.pos b.pos').ne']
    ring
  rw [R,h,div_div_eq_mul_div]

lemma pot_top : pot b 0 = b.rate := by
  rw [pot,max_eq_right (stop_mem b).2.le,energy,L_eq,R_eq]
  simp only [add_zero,sub_zero,one_mul]
  have := b.pos
  have := b.pos'
  rw [← log_mul (by positivity) (by positivity),div_mul_div_comm,Band.rate]
  ring_nf

lemma slope {t : ℝ} (tp : 0 < 1+t) (tm : 0 < 1-t) :
    log (L b t) - log (R b t) ≤ span b t := by
  have pl : 0 < L b t := div_pos tp (posL b)
  have pr : 0 < R b t := div_pos tm (posR b)
  have e : L b t / R b t = b.b/(1-t)/(b.a/(1+t)) := by
    rw [L_eq,R_eq]
    have := b.pos
    have := b.pos'
    field_simp
  rw [← log_div pl.ne' pr.ne', e]
  exact le_max_right _ _

lemma bregman {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    x * (log (y/c) - log (x/c)) ≤ y - x := by
  rw [← log_div (by positivity) (by positivity), div_div_div_cancel_right₀ hc.ne']
  exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le).trans
    (by rw [mul_sub, mul_div_cancel₀ _ hx.ne',mul_one])

lemma energy_le {s t : ℝ} (hs : -1 < s) (st : s ≤ t) (ht : t < 1) :
    energy b t ≤ energy b s + (t-s)*span b t := by
  have sl := neg_lt_iff_pos_add'.mp hs
  have tl := neg_lt_iff_pos_add'.mp (hs.trans_le st)
  have tr := sub_pos.mpr ht
  have sr := sub_pos.mpr (st.trans_lt ht)
  have e := mul_le_mul_of_nonneg_left (slope b tl tr) (sub_nonneg.mpr st)
  unfold energy
  unfold L R at *
  linarith [bregman sl tl (posL b),bregman sr tr (posR b)]

lemma pot_le {s t : ℝ} (st : s ≤ t) (ht : t < 1) :
    pot b t ≤ pot b s + (t-s)*span b t := by
  have p : 0 ≤ span b t := le_max_left _ _
  unfold pot
  rcases le_total t (stop b) with h|h
  · rw [max_eq_left h,max_eq_left (st.trans h)]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr st) p)
  · rw [max_eq_right h]
    exact (energy_le b ((stop_mem b).1.trans_le (le_max_left _ _))
      (max_le h st) ht).trans
        (add_le_add_right (mul_le_mul_of_nonneg_right
          (by gcongr; exact le_max_right _ _) p) _)

theorem integrate {I : Type} [Fintype I] (b : I → Band) (p : ℝ → ℝ)
    (nonneg : ∀ t, 0 ≤ p t)
    (support : ∀ s t, -1 < s → s ≤ t → t ≤ 0 →
      p s + (t-s)*(∑ i, span (b i) s) ≤ p t) :
    ∑ i, (b i).rate ≤ p 0 := by
  have tend : Tendsto (fun n : ℕ => p 0 + (n:ℝ)⁻¹ * (∑ i, span (b i) 0)) atTop
      (nhds (p 0)) := by
    simpa using (((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.mul_const
      (∑ i, span (b i) 0)).const_add (p 0))
  apply ge_of_tendsto tend
  filter_upwards [eventually_gt_atTop 0] with n hn
  let h := (n:ℝ)⁻¹
  have hp : 0 < h := by unfold h; positivity
  let t (i : ℕ) := -1 + i * h
  have mono : StrictMono t := fun i j hij => add_lt_add_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast hij) hp) _
  have bot : t 0 = -1 := by simp [t]
  have top : t n = 0 := by
    have : (n:ℝ) ≠ 0 := by positivity
    simp [t,h,this]
  have step : ∀ m, 0 < m → m ≤ n →
      ∑ i, pot (b i) (t m) ≤ p (t m) + h * ∑ i, span (b i) (t m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro _ le
      have st := (mono (Nat.lt_succ_self m)).le
      have tm := (mono.monotone le).trans top.le
      have gap : t (m+1)-t m = h := by simp only [t,Nat.cast_add,Nat.cast_one]; ring
      refine (Finset.sum_le_sum (fun i _ => pot_le (b i) st (tm.trans_lt zero_lt_one))).trans ?_
      rw [Finset.sum_add_distrib,gap,← Finset.mul_sum]
      apply add_le_add_left
      rcases Nat.eq_zero_or_pos m with rfl|hm
      · simpa [bot,pot_bot] using nonneg (t (0+1))
      · exact (ih hm (by omega)).trans
          (by rw [← gap]; exact support _ _ (bot.ge.trans_lt (mono hm)) st tm)
  simpa only [top,pot_top] using step n hn le_rfl

end Eddy


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k : Kit C}

omit [WAPI] in
lemma span_cases (b : Band) {t : ℝ} (ht : -1 < t) (ht' : t ≤ 0) :
    span b t ≤ 0 ∨ ∃ e : Band, Shutter b t e ∧ span b t = e.ell ∧ e ⊆ b := by
  have ht1 := ht'.trans_lt zero_lt_one
  have ha := neg_lt_iff_pos_add'.mp ht
  have hb := sub_pos.mpr ht1
  have pa := div_pos b.pos ha
  have pb := div_pos b.pos' hb
  rcases le_or_gt (b.b/(1-t)) (b.a/(1+t)) with g|g
  · exact .inl (max_le le_rfl (Real.log_nonpos (div_pos pb pa).le
      ((div_le_one pa).mpr g)))
  · let e : Band := ⟨_,_,pa,g⟩
    refine .inr ⟨e, ⟨ht,ht1,rfl,rfl⟩, max_eq_right e.ell_pos.le, Band.subset_iff.mpr ⟨?_,?_⟩⟩
    · exact (le_div_iff₀ ha).mpr (mul_le_of_le_one_right b.pos.le (by linarith))
    · exact (div_le_iff₀ hb).mpr (le_mul_of_one_le_right b.pos'.le (by linarith))

open Reel

variable {I : Type} [Fintype I] {b : I → Band} {f : I → α → 𝓞 K}

omit [WAPI] [NumberField K] in
lemma mem_array (t : ℝ) (i : I) :
    ⟨b i,f i,t,1⟩ ∈ (Mill.Config.shift t (array (O := O) S b f)).sensors := by
  rw [array, map_sum,sensors_sum]
  exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, by rw [shift_mask]; simp [mask]⟩

namespace Estate

variable [IsGalois ℚ K] (E : Estate k) [Finite α] [Nonempty α]
include E

lemma span_lower (hb : ∀ i, (b i).b ≤ (b i).a * (v.1.val:ℝ)) (hs : Spread v f)
    {t : ℝ} (ht : -1 < t) (ht' : t ≤ 0) :
    (∑ i, span (b i) t) ≤ (fresh C α).loss (Mill.Config.shift t (array S b f)) := by
  have g : (Mill.Config.shift t (array (O := O) S b f)).Good := by simp [good_array]
  rw [loss, fresh_e, ← k.desk_e (fresh_ready.upgrade g), le_sub_comm]
  have := E.grading
  have := E.probing
  apply SpreadCap.bound _ hs
  intro i
  rcases span_cases (b i) ht ht' with le | ⟨e,h,eqn,sub⟩
  · exact .inl le
  · refine .inr ⟨e, ?_, E.plant fresh_ready.toStock g (mem_array t i) h, eqn.le⟩
    obtain ⟨l,r⟩ := Band.subset_iff.mp sub
    exact r.trans ((hb i).trans (mul_le_mul_of_nonneg_right l (by positivity)))

lemma rate_lower (hb : ∀ i, (b i).b ≤ (b i).a * (v.1.val:ℝ)) (hs : Spread v f) :
    (∑ i, (b i).rate) ≤ (fresh C α).price .cold (array S b f) := by
  have g (t) : (Mill.Config.shift t (array (O := O) S b f)).Good := by simp [good_array]
  rw [← Mill.Config.shift_zero (x := array S b f)]
  refine Eddy.integrate b (fun t => (fresh C α).price .cold (Mill.Config.shift t _))
    (fun t => fresh_ready.roll.nonneg (g t)) ?_
  intro s t h st t0
  have sl := fresh_ready.slope (C := C) (g s) (t-s)
  rw [Mill.Config.shift_shift,add_sub_cancel] at sl
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (E.span_lower hb hs h (st.trans t0)) (sub_nonneg.mpr st)) _) sl

lemma marker (hb : ∀ i, (b i).b ≤ (b i).a * (v.1.val:ℝ)) (hs : Spread v f) :
    ∃ x : Desk k.setup α, Marker x b f := by
  refine ⟨k.desk (mark_ready (b := b) (f := f)), ?_, ?_, ?_⟩
  · intro i
    exact E.plant fresh_ready.toStock good_array
      (by simpa using mem_array (O := O) (S := S) (b := b) (f := f) 0 i) (shutter_zero _)
  · rw [k.desk_e,mark, ← fresh_e (C := C), eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
    apply le_antisymm _ (fresh_ready.array_loss (E.arena v) b f)
    simpa [span_zero] using E.span_lower hb hs (by norm_num) le_rfl
  · intro U r d hd c
    rw [k.desk_liquid]
    simpa using mark_ticket (E.rate_lower hb hs) r d hd c

end Estate


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k : Kit C}

omit [WAPI] in
lemma arch_count : wt K * Fintype.card (Arch K) = 1 := by
  simp [wt, Arch, NumberField.Embeddings.card, Module.finrank_pos.ne']

namespace Estate

variable (E : Estate k) [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}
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
  have hT : (mask (O := O) (S := S) b f 0 1).Good := by simp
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
      ← Finset.sum_mul, Reel.Ready.liquid_zero, Reel.Ready.liquid_zero] at pay
    unfold Reel.loss at pay
    linarith only [pay, hx.upgrade_cap hT]

theorem sensors : Sensors k.setup where
  cap x v b f := by
    have := E.grading
    have := E.probing
    exact SpreadCap.ceiling x v b f
  marker _ _ _ := E.marker
  sensor x := E.step_reel (st x).ready

end Estate


end

section


open Spectrum hiding Arena Arenas

/-- Conditional on arena costs and local W rules. -/
theorem exists_laws [WAPI] {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {C : Mill.Config.Costs O S K} (A : Arenas C) :
    ∃ P : Setup K S, Laws P := by
  obtain ⟨k, ⟨E⟩⟩ := exists_estate A
  exact ⟨k.setup, @Laws.mk _ _ _ _ _ E.probing E.grading E.angular E.sensors⟩


end

end OAI.NumberTheory.BSD.C02.Mill.BuildDesk
