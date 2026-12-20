module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Local
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Sample
public import OAI.NumberTheory.RankCircuits.Aero.Fare
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Arsenal

/-!
# Chip engine at a solid rep

Adapted from RC Aero Board, Flex, Gratis, Spin, Fare, Chipped,
with rawX in place of raw. Uses the Trade comparisons through the
double limit, and solid rep convoy.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero
open Filter Topology

namespace EngineCell

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device Chip Spectrum Set Spool Aero.Inner
open scoped Classical

variable {D : Deck} {K L : Type} [Field K] [NormedField L]
variable (d : Aero.Inner K L) (i : d.State D.S)
variable {R α β : Type} (n : ℕ)

section

/-- XCfguration board with extras. -/
def board (c : XCfg D.S K α) (t : Extras D.S R L α) :=
  plant (rawX d i c) + d.solders i n t

variable (c : XCfg D.S K α) (t : Extras D.S R L α)

lemma board_empty : board d (R:=R) i n c 0 = plant (rawX d i c) := by simp [board]

lemma board_add (x : XCfg D.S K α) (w : Extras D.S R L α) :
    board d i n (c+x) (t+w) = board d i n c t + board d i n x w := by
  simp [board]
  exact add_add_add_comm ..

lemma board_more (x : XCfg D.S K α) :
    board d i n (c+x) t = board d i n c t + plant (rawX d i x) := by
  rw [board,map_add,map_add,board,add_right_comm]

lemma board_tap (z p) :
    board d i n c (t + {.tap z p}) = board d i n c t + d.prong i (p n) z := by
  rw [board,map_add,solders_one,← add_assoc]
  rfl

lemma board_split (r z s) :
    board d i n c (t + {.split r z s}) = board d i n c t + d.fork i r (s n) z := by
  rw [board,map_add,solders_one,← add_assoc]
  rfl

lemma board_pull [Finite α] [Nonempty α] [Finite β] [Nonempty β] (f : β → α) :
    board d i n (XCfg.pull f c) (t.map (Extra.pull f)) = issue (link f) (board d i n c t) := by
  simp [board,plant_pre,solders,map_multiset_sum,solder_pull]

variable {t}

lemma board_wound {a} (h : used t ⊆ a) : Wound a (board d i n c t) := by
  refine (wound_plant ..).add ?_
  induction t using Multiset.induction_on with
  | empty => rw [map_zero]; exact wound_zero _
  | cons e t ih =>
    simp [used] at h
    rw [← Multiset.singleton_add,map_add,solders_one]
    exact (d.solder_wound i n h.1).add (ih (by simpa [used] using h.2))

lemma board_fresh [Finite α] {z : Signal R L α} {r} (hr : r ∉ used t) (hz : r ∉ vars z)
    (s) :
    play (board d i n c (t + {.split r z s})) =
      play (board d i n c t + d.fold i (s n) (route z)) := by
  rw [board_split,fork,fold,← add_assoc,← add_assoc,play_coin,play_coin,
    play_packet _ _ _ _ (board_wound d i n c subset_union_left) (uses_route subset_union_right)
      (by simp [hr,hz])]

variable {z : Signal R L α} {p : Pair D.S.Site}

lemma board_has (h : Has t n z p) : Hand (board d i n c t) (d.prong i p z) := by
  obtain ⟨e,he,h⟩ := h
  obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem he
  rw [board, ← Multiset.singleton_add,map_add,solders_one]
  exact (d.solder_has i n h).more.before

lemma board_has_book {A : Book D.S.Site} (h : HasBook t n z A) :
    Hand (board d i n c t) (bank (d.price i) (d.web i A) (route z)) := by
  rw [bank_sum]
  refine hand_sum fun p _ => ?_
  rcases p with ⟨p,hp⟩
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  exact board_has d i n c (h q hq)

variable {m : Sensor K α}

lemma board_sensor :
    board d i n (c + XCfg.sensor m) t =
      board d i n c t +
      (scope (d.price i) (front D.S i.t m) (rear D.S i.t m) (route (reading d.σ m)) +
        coin (-d.trim i m)) := by
  rw [board_more,rawX_sensor,lens,openSensor,map_add,plant_coin,plant,issue_scope,reading,route_ofFun]
  rfl

lemma board_free_sensor (hm : 0 < m.size) (h : Has t n z (minus D.S m))
    (g : Has t n (reading d.σ m - z) (plus D.S m)) :
    board d i n (c + XCfg.sensor m) t = board d i n c t := by
  apply le_antisymm
  · rw [board_sensor]
    refine ((board_has d i n c h).add (board_has d i n c g)).take ?_
    rw [coin_move,neg_neg,prong,prong,heat_minus,heat_plus]
    convert! scope_supply (d.price i) (d.low i hm.le) (route z) (route (reading d.σ m - z)) using 2
    rw [map_sub,add_sub_cancel]
  · rw [board_more,rawX_sensor]
    have hn : 0 ≤ plant (R:=R) (d.lens i m) := by simpa using plant_le_plant (R:=R) (d.lens_nn i hm.le)
    exact le_add_of_nonneg_right hn

end

section

variable {u : ℝ} (hu : u ∈ Icc 0 1)
  {t w j : Extras D.S R L α}

variable (r : Frost D d)

variable [Finite α] [Nonempty α] {c a b : XCfg D.S K α}

lemma board_convoy (hs : r.Solid) (ha : a.Good) (hb : b.Good) (h : XCfg.Mix u a b c) (g : Mix u t w j) :
    ∃ fee, Tendsto fee r.f (𝓝 0) ∧
      ∀ n, ∀ᶠ i in r.f, Convoy (d.window hu i)
        (board d i n a t) (board d i n b w) (board d i n c j) (fee i) := by
  obtain ⟨fee,hf,hp⟩ := coupleX hu hs ha hb h
  refine ⟨fee,hf,fun n => ?_⟩
  filter_upwards [hp,d.solders_convoy n hu r.toRep g] with i h₁ h₂
  simpa only [add_zero] using! (h₁.issue feed).add h₂

lemma board_stasis (c : XCfg D.S K α) (t : Extras D.S R L α) :
    Convoy (d.window hu i) (board d i n c t) (board d i n c t) (board d i n c t) 0 :=
  ((stasisX d hu i c).issue feed).plus (d.solders_stasis i n hu t)

include hu in
lemma board_bridge (c : XCfg D.S K α) {z : Signal R L α} {x y a b e : ℝ}
    (hx : Has t n z ⟨D.S.core x,a⟩)
    (hy : Has t n z ⟨D.S.core y,b⟩)
    (h : e ≤ (1-u)*a + u*b) :
    ∀ᶠ i in r.f,
      play (board d i n c t + d.prong i ⟨D.S.core ((1-u)*x+u*y),e⟩ z) ≤
        play (board d i n c t) := by
  filter_upwards [d.prong_convoy hu r.toRep z x y h] with i hi
  have g := (board_stasis d i n hu c t).plus hi
  rw [(board_has d i n c hx).eq, (board_has d i n c hy).eq] at g
  by_contra! bad
  obtain ⟨w,h₁,h₂⟩ := EReal.exists_between_coe_real bad
  apply h₂.not_ge
  exact (g.le echo h₁.le h₁.le).trans_eq (congrArg _ (by ring))

end

section

variable {z w : Signal R L α} {p : Pair D.S.Site}

variable [Finite α] [Nonempty α]

lemma gratis (hd : d.Nominal) {t : Extras D.S R L α} {c : XCfg D.S K α}
    (h : Free c.base t n z p) (r : Frost D d) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in r.f,
      play (board d i n c t + d.prong i p z) ≤ play (board d i n c t) + e := by
  have pad i : play (board d i n c t) ≤ play (board d i n c t) + e :=
    le_add_of_nonneg_right (EReal.coe_nonneg.mpr he.le)
  cases h with
  | weaken g => exact .of_forall fun i => by rw [(board_has d i n c g).eq]; exact pad i
  | held hf hb =>
    exact .of_forall fun i => (play_mono
      (((rawX_hand d i (x:=c) hf).map plant).more.take (d.prong_held i hd hb))).trans (pad i)
  | sub h g =>
    exact .of_forall fun i => (play_mono
      (((board_has d i n c h).add (board_has d i n c g)).take (d.prong_sub i))).trans (pad i)
  | mul h g =>
    exact .of_forall fun i => (play_mono
      (((board_has d i n c h).add (board_has d i n c g)).take (d.prong_mul i))).trans (pad i)
  | bridge h g hu hl =>
    exact (board_bridge d n (Ioo_subset_Icc_self hu) r c h g hl.le).mono fun i hi => hi.trans (pad i)
  | @root z x a b k hk low high' =>
    filter_upwards [((high r.toRep).const_div_atTop (|a-b| * k)).eventually_lt_const he] with i hi
    exact (play_pay (((board_has d i n c high').add (board_has d i n c low)).pay
      (d.prong_root i hk))).trans (add_le_add le_rfl (EReal.coe_le_coe hi.le))

end

section

variable (r : Frost D d) [Finite α] [Finite β]
  {a b c : XCfg D.S K α} {t w j : Extras D.S R L α}

def fare (c : XCfg D.S K α) (t : Extras D.S R L α) :=
  limUnder (d.spin r.toRep).toFilter fun x => play (board d x.2 x.1 c t)

private lemma settle {ι : Type*} (l : Ultrafilter ι) (x : ι → EReal) :
    Tendsto x l (𝓝 (limUnder l x)) :=
  tendsto_nhds_limUnder ⟨_, (l.map x).le_nhds_lim⟩

lemma tendsto_fare (c : XCfg D.S K α) (t : Extras D.S R L α) :
    Tendsto (fun x => play (board d x.2 x.1 c t)) (d.spin r.toRep).toFilter (𝓝 (fare d r c t)) :=
  settle (d.spin r.toRep) (fun x => play (board d x.2 x.1 c t))

lemma fare_eq {x : XCfg D.S K β} {y : Extras D.S R L β}
    (h : ∀ᶠ n in atTop, ∀ i, play (board d i n a t) = play (board d i n x y)) :
    fare d r a t = fare d r x y :=
  tendsto_nhds_unique ((tendsto_fare d r a t).congr'
    (d.eventually_spin r.toRep (h.mono fun _ hn => .of_forall hn))) (tendsto_fare d r x y)

lemma fare_le (h : ∀ n i, play (board d i n a t) ≤ play (board d i n b w)) :
    fare d r a t ≤ fare d r b w :=
  le_of_tendsto_of_tendsto' (tendsto_fare d r a t) (tendsto_fare d r b w) (fun _ => h _ _)

private lemma plus_fee {ι : Type*} {l : Filter ι} {x y : ι → EReal} {a : EReal} {b : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 (b:EReal))) :
    Tendsto (fun i => x i + y i) l (𝓝 (a+b)) :=
  (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).tendsto.comp
    (hx.prodMk_nhds hy)

lemma fare_charge {p : ℝ}
    (h : ∀ e : ℝ, p < e → ∀ᶠ n in atTop, ∀ᶠ i in r.f,
      play (board d i n a t) ≤ play (board d i n b w) + e) :
    fare d r a t ≤ fare d r b w + p := by
  refine ge_of_tendsto (plus_fee tendsto_const_nhds
    (EReal.tendsto_coe.mpr (tendsto_id'.mpr (nhdsWithin_le_nhds (s:=Ioi p))))) ?_
  refine (eventually_mem_nhdsWithin).mono fun e he => ?_
  exact le_of_tendsto_of_tendsto (tendsto_fare d r a t)
    (plus_fee (tendsto_fare d r b w) (tendsto_const_nhds (x:=(e:EReal)))) (d.eventually_spin r.toRep (h e he))

lemma fare_charge_zero
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ᶠ i in r.f,
      play (board d i n a t) ≤ play (board d i n b w) + e) :
    fare d r a t ≤ fare d r b w := by simpa using fare_charge d r h

variable [Nonempty α] [Nonempty β]

lemma fare_prod {x : XCfg D.S K β} {y : Extras D.S R L β}
    (h : Disjoint (used t) (used y))
    {f g : ℝ} (hf : fare d r a t = f) (hg : fare d r x y = g) :
    fare d r (a.prod x) (t.map (Extra.pull Prod.fst) + y.map (Extra.pull Prod.snd)) = ↑(f+g) := by
  rw [EReal.coe_add,← hf]
  refine tendsto_nhds_unique (tendsto_fare d r _ _)
    ((plus_fee (tendsto_fare d r a t) (hg ▸ tendsto_fare d r x y)).congr fun _ => ?_)
  rw [XCfg.prod,board_add,board_pull,board_pull,
    play_prod (board_wound d _ _ _ Subset.rfl) (board_wound d _ _ _ Subset.rfl) h]

lemma fare_convex (hs : r.Solid) {u : ℝ} (hu : u ∈ Icc 0 1)
    (ha : a.Good) (hb : b.Good) (h : XCfg.Mix u a b c) (h' : Mix u t w j)
    {f g : ℝ} (hf : fare d r a t = f) (hg : fare d r b w = g) :
    fare d r c j ≤ ↑((1-u)*f+u*g) := by
  obtain ⟨fee,hl,hh⟩ := board_convoy d hu r hs ha hb h h'
  by_contra! bad
  obtain ⟨v,hv,hv'⟩ := EReal.exists_between_coe_real bad
  let e := (v-((1-u)*f+u*g))/2
  have he : 0 < e := half_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hv))
  apply hv'.not_ge
  refine le_of_tendsto (tendsto_fare d r c j) ?_
  have hfee : Tendsto (fun x => fee x.2) (d.spin r.toRep).toFilter (𝓝 0) := hl.comp (d.tendsto_snd_spin r.toRep)
  filter_upwards [
    (tendsto_fare d r a t).eventually_le_const (show _ < ↑(f+e) by rw [hf,EReal.coe_lt_coe_iff]; simpa),
    (tendsto_fare d r b w).eventually_le_const (show _ < ↑(g+e) by rw [hg,EReal.coe_lt_coe_iff]; simpa),
    hfee.eventually_le_const he,
    d.eventually_spin r.toRep (P:=fun x => Convoy (d.window hu x.2)
      (board d x.2 x.1 a t) (board d x.2 x.1 b w) (board d x.2 x.1 c j) (fee x.2)) (.of_forall hh)] with x h₁ h₂ h₃ h₄
  exact (h₄.le echo h₁ h₂).trans (EReal.coe_le_coe (by unfold e at *; linarith))

end

section

variable (r : Frost D d) [Finite α] [Finite β]
  {a b c : XCfg D.S K α} {t w j : Extras D.S R L α}

lemma fare_tap_mono (c : XCfg D.S K α) (z p) :
    fare d r c t ≤ fare d r c (t + {.tap z p}) :=
  fare_le d r fun n i => by
    rw [board_tap]
    exact play_mono (le_add_of_nonneg_right (d.stock_prong i).pos)

variable {z : Signal R L α} {u : R}

lemma fare_split_mono (c : XCfg D.S K α) (hu : u ∉ used t) (hz : u ∉ vars z) (s) :
    fare d r c t ≤ fare d r c (t + {.split u z s}) :=
  fare_le d r fun n i => by
    rw [board_fresh d i n c hu hz s]
    exact play_mono (le_add_of_nonneg_right (d.fold_nonneg i _ _))

lemma fare_sensor (c : XCfg D.S K α) {m : Sensor K α} (hm : 0 < m.size) (hu : u ∉ used t) :
    fare d r (c + XCfg.sensor m) t =
      fare d r c (t + {.split u (reading d.σ m) (fun _ => sensorSplit D.S hm)}) :=
  fare_eq d r (.of_forall fun n i => by
    rw [board_fresh d i n c hu (by simp [vars,reading,ofFun]),fold_sensor,board_sensor])

private lemma margin {x : ℕ → ℝ} {b e : ℝ} (h : AtMost x b) (he : b < e) :
    ∀ᶠ n in atTop, x n < e := by
  filter_upwards [h _ (half_pos (sub_pos.mpr he))] with _ hx
  linarith

variable (c : XCfg D.S K α) {F : Frame D.S} {A : ℕ → Book F.M}

lemma fare_tap {p : ℕ → Pair F.M}
    (h : ∀ᶠ n in atTop, TapGood F (A n) (p n) ∧ HasBook t n z ((A n).map F.site))
    {v} (hb : AtMost (fun n => tapBill F (A n) (p n)) v) :
    fare d r c (t + {.tap z (fun n => (p n).map F.site)}) ≤ fare d r c t + v := by
  refine fare_charge d r fun e he => ?_
  filter_upwards [h, margin hb he] with n hn hbill
  filter_upwards [(d.rise_limit r.toRep F hn.1).eventually_le_const hbill] with i hi
  rw [board_tap]
  exact (play_pay ((board_has_book d i n c hn.2).pay
    (d.rise_pay i hn.1.low _))).trans (add_le_add le_rfl (EReal.coe_le_coe hi))

lemma fare_split (hu : u ∉ used t) (hz : u ∉ vars z) {s : ℕ → Split F.M}
    (h : ∀ᶠ n in atTop, SplitGood F (A n) (s n) ∧ HasBook t n z ((A n).map F.site))
    (hb : AtMost (fun n => splitBill F (A n) (s n)) 0) :
    fare d r c (t + {.split u z (fun n => (s n).map F.site)}) = fare d r c t := by
  refine le_antisymm (fare_charge_zero d r fun e he => ?_) (fare_split_mono d r c hu hz _)
  filter_upwards [h, margin hb he] with n hn hbill
  filter_upwards [(d.rise_split_limit r.toRep F hn.1).eventually_le_const hbill] with i hi
  rw [board_fresh d i n c hu hz]
  exact (play_pay ((board_has_book d i n c hn.2).pay
    (d.fold_pay i _ (fits_map hn.1.fits _) hn.1.low _))).trans (add_le_add le_rfl (EReal.coe_le_coe hi))

variable [Nonempty α]

lemma fare_free_tap (hd : d.Nominal) {p : ℕ → Pair D.S.Site}
    (h : ∀ᶠ n in atTop, Free c.base t n z (p n)) :
    fare d r c (t + {.tap z p}) = fare d r c t := by
  refine le_antisymm (fare_charge_zero d r fun e he => ?_) (fare_tap_mono d r c _ _)
  filter_upwards [h] with n hn
  simp_rw [board_tap]
  exact gratis d n hd hn r he

end

variable (r : Frost D d)
open XCfg (mask record)

section

variable [Finite α] {x y : XCfg D.S K α} (t : Extras D.S R L α)

lemma transfer {a}
    (h : r.Trade a (fun i => rawX d i x) (fun i => rawX d i y)) :
    fare d r x t ≤ fare d r y t + a := by
  refine fare_charge d r fun e he => .of_forall fun n => ?_
  filter_upwards [h.event he] with i hi
  refine play_pay ?_
  rw [board,board,add_right_comm _ _ (coin e),← plant_coin,← map_add]
  exact add_le_add (plant_le_plant hi) le_rfl

lemma transfer_zero
    (h : r.Trade 0 (fun i => rawX d i x) (fun i => rawX d i y)) :
    fare d r x t ≤ fare d r y t := by simpa using transfer d r t h

variable [Nonempty α] (x)

lemma bit (f : α → Bool) (b : Band) (c s : ℝ) (hs : 0 < s) :
    fare d r (x + record (D.S.core (c+s)) f) t ≤
      fare d r (x + XCfg.mask b (fun i => if f i then 1 else 0) c s) t +
        ↑(2*s * Real.log ((2*b.a+b.b)/(b.a+b.b))) := by
  let m : Sensor K α := ⟨b,(fun i => if f i then 1 else 0),c,s⟩
  rw [← loss_unit]
  refine transfer d r t (r.context ⟨_, d.leakage_tendsto (z:=m) hs.le zero_le_two le_rfl r.toRep,
    .of_forall fun i => ?_⟩ x)
  simp only [rawX_record, XCfg.mask, rawX_sensor]
  exact d.decode_bit i (z:=m) hs.le f rfl

end

def engine (solid : r.Solid) (hd : d.Nominal) (R : Type) : XEngine D.S R d.σ where
  cost := fare d r
  prod _ _ _ _ _ _ _ _ h _ _ := fare_prod d r h
  pull _ _ _ _ _ e := fare_eq d r (.of_forall fun _ _ => by rw [board_pull,play_link])
  mono _ _ _ h := transfer_zero d r _ (r.rawX_more h)
  mono_tap _ _ z p := fare_tap_mono d r _ z p
  mono_split _ _ _ _ s hr hz := fare_split_mono d r _ hr hz s
  free _ _ _ _ _ h := fare_eq d r (.of_forall fun _ i => by
    rw [board,map_add (rawX d i),rawX_record,(rawX_hand d i h).eq,board])
  convex ha _ _ _ hb _ _ _ _ hu h h' _ _ := fare_convex d r solid hu ha hb h h'
  move _ _ _ _ _ h _ f := transfer d r _ (r.context (r.record_trade h f) _)
  copy _ _ F _ _ hs hr _ _ h := transfer d r _ (r.copy_trade F.apt hs hr h)
  mask_zero _ _ b f c :=
    le_antisymm (transfer_zero d r _ (r.context (r.zero_sensor_trade b f c).1 _))
      (transfer_zero d r _ (r.context (r.zero_sensor_trade b f c).2 _))
  bit _ _ z := bit d r _ _ z
  sensor _ _ _ hm _ hr := fare_sensor d r _ hm hr
  free_sensor _ _ _ hm _ h := fare_eq d r (h.mono fun n hn i => by rw [board_free_sensor d i n _ hm hn.1 hn.2])
  free_tap _ _ _ _ h := fare_free_tap d r _ hd h
  tap _ _ _ _ _ _ h _ := fare_tap d r _ h
  split _ _ _ _ hr hz _ _ _ h := fare_split d r _ hr hz h

lemma engine_empty (solid : r.Solid) (hd : d.Nominal) (R : Type) [Finite α] [Nonempty α]
    {x : XCfg D.S K α} (hx : x.Valid) :
    (engine d r solid hd R).cost x 0 = r.price x := by
  refine tendsto_nhds_unique (tendsto_fare d (R:=R) r x 0)
    (((r.tendsto hx).comp (d.tendsto_snd_spin r.toRep)).congr ?_)
  intro
  rw [board_empty, play_plant]
  rfl

theorem agree [NumberField K] (C : XCfg.Costs D.S K) {B : TPM.Board D K} {u : Ultrafilter ℕ+}
    (v : FinPlace K) (m : Mean (TPM.Sample B u (.fin v)))
    (h : ∀ {α} [Finite α] [Nonempty α] (x : XCfg D.S K α), x.Valid →
      C.cost (.fin v) x = m.avg fun s => (hotRep s).price x) :
    XAgree C v.2 := by
  have hd : (fin v.2).Nominal := ⟨rfl,fun _ => rfl⟩
  intro R _
  exact ⟨_, (fun s => engine _ _ (hotSolid s) hd R), m,
    fun x hx => ⟨_, fun s => engine_empty _ _ (hotSolid s) hd R hx,
      (Frost.bounded _ hx).comp hotRep, h x hx⟩⟩

end EngineCell

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
