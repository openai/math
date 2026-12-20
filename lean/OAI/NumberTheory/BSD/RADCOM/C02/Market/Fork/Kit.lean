module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Mount
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Support
public import OAI.NumberTheory.RankCircuits.DeskTheory.Kit

@[expose] public section
noncomputable section

/-! ## Source: RC DeskTheory.Fresh -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace XReel

/-- Fresh raw stock. -/
def germ (C : Costs S K) (α : Type) : XReel C α α :=
  ⟨fun _ => ⟨sendX 0 id, 0⟩, id⟩

@[simp] lemma germ_cfg (s) : ((germ C α).shot s).cfg = sendX 0 id := rfl
@[simp] lemma germ_q (s) : ((germ C α).shot s).q = 0 := rfl
@[simp] lemma germ_port : (germ C α).port = id := rfl

variable [Finite α] [Nonempty α]

lemma cost_full (C : Costs S K) (v : Flavor K) (p : S.Site) :
    C.cost v (record p (@id α)) = 0 := by
  have h := C.pair v α (Scene.Step.refl p)
  rwa [C.free v valid_id holds_record, zero_mul] at h

lemma germ_bill (s) (v : Flavor K) : ((germ C α).shot s).bill v = 0 := by
  rw [XShot.bill, germ_cfg, germ_q, sub_zero]
  exact cost_full ..

lemma germ_stock : (germ C α).Stock where
  light := Light.const _
  valid _ := valid_id
  capture _ := by simp [germ_bill]
  onto := Function.surjective_id
  ported := fun _ _ => holds_record
  joined := ⟨rfl,rfl,fun _ _ => ⟨by
    simp only [germ_cfg]
    simpa only [add_zero] using XPush.core (S := S) (K := K) (@id α) 0 0, by simp⟩⟩
  hom := by
    intro r hr s hs
    ext1
    · rw [germ_cfg, XShot.cfg_scale, germ_cfg, scale_sendX hr, mul_zero]
    · simp

lemma germ_price (v : Flavor K) {T : XCfg S K α} (hT : T.Good) :
    (germ C α).price v T = C.cost v (sendX 0 id + T) := by
  refine tendsto_nhds_unique (germ_stock.roll.tendsto v hT) ?_
  simp [XShot.bill]

lemma germ_base (v : Flavor K) : (germ C α).price v 0 = 0 := by
  rw [germ_price v good_zero,add_zero]
  exact cost_full ..

lemma germ_e : (germ C α).e = Real.log (Nat.card α) := by
  have step : Scene.Step (S.core 0) (S.core 1) 1 := by
    simpa using Scene.Step.core (S := S) 0 1
  rw [e,H,germ_price _ good_sendX,C.pair _ α step,one_mul]

def fresh (C : Costs S K) (α : Type) [Finite α] [Nonempty α] := (germ C α).promote

lemma fresh_ready : (fresh C α).Ready := germ_stock.promote

lemma fresh_e : (fresh C α).e = Real.log (Nat.card α) :=
  germ_stock.promote_e.trans germ_e

lemma fresh_ht : (fresh_ready (C := C) (α := α)).ht = 0 := by
  refine le_antisymm (sub_nonpos.mpr ?_) fresh_ready.ht_nonneg
  apply germ_stock.promote_pot.trans
  apply le_trans _ fresh_ready.cap_nonneg
  simp [pot,flux,profile,germ_base]

lemma fresh_bound (v : Flavor K) {T : XCfg S K α} (hT : T.Good)
    {s : ℝ} (hs : 0 ≤ s) :
    (fresh C α).price v T ≤ C.cost v (sendX 0 id + sendX (-s) id + T)
      - s * Real.log (Nat.card α) := by
  apply (germ_stock.promote_bound v hT hs).trans
  rw [germ_price v (good_sendX.add ((good_shift s).mpr hT)), germ_e]
  have g : (sendX 0 id + sendX (-s) id + T).Valid :=
    (valid_id.add good_sendX).add hT
  rw [← C.shift v g s, map_add, map_add, shift_sendX, shift_sendX, neg_add_cancel,
    zero_add, add_comm (sendX s id) (sendX 0 id), add_assoc]

variable {I : Type} [Fintype I]

def array (S : Scene) (b : I → Band) (f : I → α → 𝓞 K) : XCfg S K α :=
  ∑ i, mask (b i) (f i) 0 1

variable {b : I → Band} {f : I → α → 𝓞 K}

omit [NumberField K] [Finite α] [Nonempty α] in
lemma good_array : (array S b f).Good := by simp [array]

def mark (C : Costs S K) (b : I → Band) (f : I → α → 𝓞 K) :=
  (fresh C α).upgrade (array S b f)

lemma mark_ready : (mark C b f).Ready := fresh_ready.upgrade good_array

lemma mark_bound (v : Flavor K) {T : XCfg S K α} (hT : T.Good)
    {s : ℝ} (hs : 0 ≤ s) :
    (mark C b f).price v T ≤ C.cost v (cluster S b f s + T)
      - s * (Real.log (Nat.card α) + (fresh C α).price .cold (array S b f)) := by
  apply (fresh_ready.upgrade_base v good_array hT hs).trans
  rw [mul_add, sub_add_eq_sub_sub]
  apply sub_le_sub _ le_rfl
  apply (fresh_bound v ((good_array.scale hs).add hT) hs).trans
  simp [array, cluster, sendX, add_assoc]

lemma mark_cert
    (rate : (∑ i, (b i).rate) ≤ (fresh C α).price .cold (array S b f))
    {w : Arch K} {d : ℝ} (hd : 0 < d) {g : α → β} (c : Cert b f g w d) :
    (mark C b f).price (.arch w) (sendX d g) ≤ d * rangeLog g + c.bound := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨s,h,hs⟩ := ((C.cert hd c hε).and (eventually_ge_atTop 0)).exists
  apply (mark_bound _ good_sendX hs).trans
  rw [sub_le_iff_le_add, add_comm _ (s*_)]
  apply h.trans
  rw [add_assoc, add_assoc, add_assoc (d*_)]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl rate) hs) le_rfl

lemma mark_ticket
    (rate : (∑ i, (b i).rate) ≤ (fresh C α).price .cold (array S b f))
    {U : Arch K → Type} (r : ∀ w, α → U w) (d : Arch K → ℝ) (hd : ∀ w, 0 < d w)
    (c : ∀ w, Cert b f (r w) w (d w)) :
    (mark_ready (C := C) (b := b) (f := f)).liquid (fun w => sendX (d w) (r w)) ≤
      wt K * ∑ w, (d w * rangeLog (r w) + (c w).bound) :=
  mark_ready.liquid_bound _ (fun w => mark_cert rate (hd w) (c w))

end XReel

lemma XReel.Stock.size [Finite Ω] [Nonempty Ω] {x : XReel C Ω α} (hx : x.Stock) (f : α → β) :
    x.H f ≤ rangeLog f := by
  rw [H, ← zero_add (rangeLog f), ← hx.roll.cold_zero]
  apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ good_sendX)
    ((hx.roll.tendsto_base _).add_const _)
  filter_upwards [Clock.eventually_ge 0] with s hs
  have p := C.move .cold (Scene.Step.core 0 1)
    ((hx.valid hs).record (f := f ∘ x.port))
  rw [rangeLog_comp f hx.onto, Scene.core_zero, C.free _ (hx.valid hs) ((hx.ported hs).comp f)] at p
  rw [XShot.bill, trial_cfg, pull_sendX, trial_q, XShot.bill, sub_add_eq_add_sub]
  exact sub_le_sub (by simpa using p) le_rfl

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Blend -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Ports Test Read)
variable {P : Ports} {v : Flavor K}

namespace XReel

structure Blend (s : ℝ) (x y z : XReel C Ω α) : Prop where
  left : x.port = z.port
  right : y.port = z.port
  mix {t : Clock} (ht : 0 ≤ t) :
    Mix s (x.shot t).cfg (y.shot t).cfg (z.shot t).cfg
  q {t : Clock} (ht : 0 ≤ t) :
    (z.shot t).q = (1-s)*(x.shot t).q + s*(y.shot t).q

variable {s : ℝ}

lemma Blend.refl (x : XReel C Ω α) (s : ℝ) : Blend s x x x :=
  ⟨rfl, rfl, fun _ => .refl _, fun _ => by ring⟩

lemma Blend.placeAt {x y z : XReel C Ω α} (h : Blend s x y z) (a b : ℝ) :
    Blend s (x.placeAt a) (y.placeAt b) (z.placeAt ((1-s)*a+s*b)) :=
  ⟨h.left,h.right,fun ht => mix_shiftX (h.mix ht) a b, fun ht => h.q ht⟩

lemma Blend.place {x y z : XReel C Ω α} (h : Blend s x y z) (a : ℝ) :
    Blend s (x.placeAt a) (y.placeAt a) (z.placeAt a) := by
  simpa only [show (1-s)*a+s*a = a by ring] using h.placeAt a a

lemma Blend.rename {x y z : XReel C Ω α} (h : Blend s x y z)
    (e : β ≃ α) (E : Ω' ≃ Ω) :
    Blend s (x.rename e E) (y.rename e E) (z.rename e E) :=
  ⟨by simp [XReel.rename,h.left], by simp [XReel.rename,h.right],
    fun t => (h.mix t).pull E, fun t => h.q t⟩

lemma Blend.pi {I : Type} [Fintype I] {Ω α : I → Type}
    {x y z : ∀ i, XReel C (Ω i) (α i)} (h : ∀ i, Blend s (x i) (y i) (z i)) :
    Blend s (pi x) (pi y) (pi z) where
  left := pi_port_congr (fun i => (h i).left)
  right := pi_port_congr (fun i => (h i).right)
  mix ht := by
    simp only [pi_cfg]
    exact Mix.sum (fun i _ => ((h i).mix ht).pull _)
  q ht := by
    simp only [pi_q, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (h i).q ht)

lemma Rail.blend [Finite Ω] [Nonempty Ω] {x : XReel C Ω α} {M : ℝ → XReel C Ω α} {r}
    (h : Rail x M r) (hs : s ∈ Set.Ioo 0 1) (a b : ℝ) :
    Blend s (M a) (M b) (M ((1-s)*a+s*b)) := by
  have p := hs.1.le
  have q := sub_nonneg.mpr hs.2.le
  refine ⟨by rw [h.port,h.port], by rw [h.port,h.port], ?_, fun ht => ?_⟩
  · intro t ht
    have u := (h.joined ((1-s)*a) (s*b)).adv (smul_nonneg q ht) (smul_nonneg p ht)
    rw [(h.scaled q a).eq ht, (h.scaled p b).eq ht, ← add_smul, sub_add_cancel, one_smul] at u
    exact XPush.mix hs u.push
  · rw [h.q,h.q,h.q]
    ring

end XReel

namespace XLab
variable [Finite Ω] [Nonempty Ω] (L : XLab C v P)

lemma mount_convex {x y z : XReel C Ω α} (hx : x.Roll) (hy : y.Roll) (hz : z.Roll)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (w : XReel.Blend s x y z)
    (h : ℝ) (t u : Test P α) (a b : ℝ) :
    L.mount z h (t + u.shift ((1-s)*a+s*b)) ≤
      (1-s)*L.mount x h (t + u.shift a) + s*L.mount y h (t + u.shift b) := by
  apply le_of_tendsto_of_tendsto (L.tendsto_mount hz h _)
    (((L.tendsto_mount hx h _).const_mul _).add ((L.tendsto_mount hy h _).const_mul _))
  filter_upwards [Clock.eventually_ge 0] with d hd
  unfold raw
  rw [w.left,w.right,w.q hd, mul_sub, mul_sub, ← add_sub_add_comm]
  exact sub_le_sub (L.meter_convex
    (mount_plug (hx.valid hd) h _) (mount_plug (hy.valid hd) h _) (mount_plug (hz.valid hd) h _)
    hs ((w.mix hd).add (.refl _)) t u a b) le_rfl

private lemma bounded_flat (f : ℝ → ℝ) (B : ℝ) (bd : ∀ b, f b ≤ B)
    (cv : ∀ (a b s : ℝ), s ∈ Set.Ioo 0 1 → f ((1-s)*a+s*b) ≤ (1-s)*f a+s*f b)
    (x y : ℝ) : f x = f y := by
  suffices w : ∀ x y, f x ≤ f y from le_antisymm (w _ _) (w _ _)
  intro x y
  have t : Tendsto (fun s => (1-s)*f y + s*B) (𝓝[>] 0) (𝓝 (f y)) := by
    have h : Continuous (fun s => (1-s)*f y+s*B) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi _))
  apply ge_of_tendsto t
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with s hs
  have h := cv y ((x-(1-s)*y)/s) s hs
  rw [mul_div_cancel₀ _ hs.1.ne', add_sub_cancel] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bd _) hs.1.le))

lemma mount_flat (M : ℝ → XReel C Ω α) (hr : ∀ a, (M a).Roll)
    (reach : ∀ a, (M 0).Reaches (M a))
    (step : ∀ a b (s : ℝ), s ∈ Set.Ioo 0 1 →
      XReel.Blend s (M a) (M b) (M ((1-s)*a+s*b)))
    (h : ℝ) (t : Test P α) (a : ℝ) :
    L.mount (M a) h t = L.mount (M 0) h t := by
  obtain ⟨B,u⟩ := L.mount_bound (M 0) (hr 0) h t
  refine bounded_flat (fun r => L.mount (M r) h t) B
    (fun r => u _ (hr r) (reach r)) ?_ a 0
  intro x y s hs
  simpa only [Test.zero_shift, add_zero] using L.mount_convex (hr x) (hr y) (hr _)
    ⟨hs.1.le,hs.2.le⟩ (step x y s hs) h t 0 0 0

end XLab

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Run -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Ports Test Read)
variable {P : Ports} {v : Flavor K}

namespace XReel

variable {x : XReel C Ω α} {y : XReel C Ω' β} {h : ℝ}

lemma Anchor.prod (hx : x.Anchor h) (hy : y.Anchor h) : (x.prod y).Anchor h := by
  filter_upwards [hx,hy] with s a b
  exact (a.pull Prod.fst).add.pair (b.pull Prod.snd).add_left

lemma Iso.anchor {e E} (i : x.Iso y e E) (hy : y.Anchor h) : x.Anchor h := by
  filter_upwards [hy] with s b
  rw [i.shot]
  apply (b.pull E).mono
  rw [← i.port]
  exact fun _ _ a => e.injective a

lemma Anchor.pi {I : Type} [Fintype I] {Ω α : I → Type} {x : ∀ i, XReel C (Ω i) (α i)}
    (hx : ∀ i, (x i).Anchor h) : (pi x).Anchor h := by
  filter_upwards [eventually_all.mpr hx] with s a
  rw [pi_cfg]
  exact XRD.tuple (fun i => XRD.of_sum (Finset.mem_univ i) ((a i).pull (proj i)))

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

lemma Ready.anchor (hx : x.Ready) (a : h ≤ 0) : x.Anchor h :=
  hx.behind.recover hx.ported a

lemma Ready.anchor_start (hx : x.Ready) {s : ℝ} (a : h ≤ s) :
    (x.placeAt s).Anchor h := by
  filter_upwards [hx.anchor (sub_nonpos.mpr a)] with d b
  have g := b.shift s
  rw [Scene.shift_core,sub_add_cancel] at g
  exact g

lemma Anchor.free (a : x.Anchor h) (hx : x.Roll)
    (v : Flavor K) {T : XCfg S K α} (hT : T.Good) :
    x.price v (sendX h id + T) = x.price v T := by
  rw [add_comm]
  exact hx.record_free v hT (a.mono fun _ g => g.add)

/-- Mounted at any sufficiently low anchor. -/
structure Run (x : XReel C Ω α) : Prop extends Roll x where
  anchors : ∀ᶠ h in atBot, x.Anchor h

lemma Ready.run (hx : x.Ready) : x.Run :=
  ⟨hx.roll,(eventually_le_atBot 0).mono fun _ => hx.anchor⟩

lemma Ready.run_start (hx : x.Ready) (s : ℝ) : (x.placeAt s).Run :=
  ⟨hx.roll.placeAt s,(eventually_le_atBot s).mono fun _ => hx.anchor_start⟩

lemma Iso.run {e E} (i : x.Iso y e E) (hy : y.Run) : x.Run :=
  ⟨i.roll hy.toRoll, hy.anchors.mono fun _ => i.anchor⟩

lemma Run.prod (hx : x.Run) (hy : y.Run) : (x.prod y).Run :=
  ⟨hx.toRoll.prod hy.toRoll,(hx.anchors.and hy.anchors).mono fun _ g => g.1.prod g.2⟩

lemma Run.pi {I : Type} [Fintype I] {Ω α : I → Type}
    [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {x : ∀ i, XReel C (Ω i) (α i)}
    (hx : ∀ i, (x i).Run) : (pi x).Run :=
  ⟨Roll.pi (fun i => (hx i).toRoll),
    (eventually_all.mpr (fun i => (hx i).anchors)).mono fun _ => Anchor.pi⟩

end XReel

namespace XLab

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable (L : XLab C v P) {x : XReel C Ω α} {y : XReel C Ω' β}

def pay (x : XReel C Ω α) (t : Test P α) :=
  limUnder atBot (fun h => L.mount x h t) - x.price v 0

lemma pay_eq (hx : x.Run) {h} (a : x.Anchor h) (t : Test P α) :
    L.pay x t = L.mount x h t - x.price v 0 := by
  have k : Tendsto (fun d => L.mount x d t) atBot (𝓝 (L.mount x h t)) :=
    tendsto_const_nhds.congr'
      (hx.anchors.mono fun _ b => L.mount_anchor hx.toRoll a b t)
  rw [pay,k.limUnder_eq]

lemma pay_plain (hx : x.Run) {t : Test P α} (ht : tape t = 0) :
    L.pay x t = x.up v (manifestX S K t) := by
  obtain ⟨h,a⟩ := hx.anchors.exists
  rw [L.pay_eq hx a,L.mount_plain hx.toRoll h ht,a.free hx.toRoll v (good_manifestX _ _ _)]
  rfl

lemma pay_exact (hx : x.Run) (d : ℝ) (f : α → β) :
    L.pay x (.exact d f) = x.up v (sendX d f) := by
  rw [L.pay_plain hx (tape_exact ..),manifest_exactX]

lemma pay_zero (hx : x.Run) : L.pay x 0 = 0 := by
  rw [L.pay_plain hx (map_zero _),map_zero,XReel.up_zero]

private lemma low (t : Test P α) :
    ∀ᶠ h : ℝ in atBot, ∀ r ∈ t, h ≤ r.depth := by
  induction t using Test.induction with
  | zero => simp
  | step r t ih =>
    filter_upwards [eventually_le_atBot r.depth,ih] with h a b
    intro z hz
    rcases Test.mem_add.mp hz with g|g
    · rwa [Test.mem_singleton.mp g]
    · exact b z g

lemma pay_mono (hx : x.Run) {t u : Test P α} (g : t ≤ u) :
    L.pay x t ≤ L.pay x u := by
  obtain ⟨h,a,b⟩ := (hx.anchors.and (low t)).exists
  rw [L.pay_eq hx a,L.pay_eq hx a]
  exact sub_le_sub (L.mount_mono hx.toRoll g b) le_rfl

lemma pay_iso {e E} (i : x.Iso y e E) (hy : y.Run) (t : Test P β) :
    L.pay x (t.pull e) = L.pay y t := by
  obtain ⟨h,b⟩ := hy.anchors.exists
  rw [L.pay_eq (i.run hy) (i.anchor b),L.pay_eq hy b,L.mount_iso i hy.toRoll]
  have h := i.price hy.toRoll v good_zero
  rw [map_zero] at h
  rw [h]

lemma pay_iso_same {y : XReel C Ω' α} {E} (i : x.Iso y (.refl _) E)
    (hy : y.Run) (t : Test P α) : L.pay x t = L.pay y t := by
  simpa using L.pay_iso i hy t

lemma pay_prod (hx : x.Run) (hy : y.Run) (t : Test P α) (u : Test P β) :
    L.pay (x.prod y) (t.pull Prod.fst + u.pull Prod.snd) = L.pay x t + L.pay y u := by
  obtain ⟨h,a,b⟩ := (hx.anchors.and hy.anchors).exists
  rw [L.pay_eq (hx.prod hy) (a.prod b), L.pay_eq hx a, L.pay_eq hy b,
    L.mount_prod hx.toRoll hy.toRoll, hx.toRoll.base_prod hy.toRoll, add_sub_add_comm]

lemma pay_convex {y z : XReel C Ω α} (hx : x.Run) (hy : y.Run) (hz : z.Run)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (w : XReel.Blend s x y z)
    (p : x.price v 0 = z.price v 0) (q : y.price v 0 = z.price v 0)
    (t u : Test P α) (a b : ℝ) :
    L.pay z (t + u.shift ((1-s)*a+s*b)) ≤
      (1-s)*L.pay x (t + u.shift a) + s*L.pay y (t + u.shift b) := by
  obtain ⟨h,i,j,k⟩ := (hx.anchors.and (hy.anchors.and hz.anchors)).exists
  rw [L.pay_eq hx i, L.pay_eq hy j, L.pay_eq hz k,p,q,mul_sub,mul_sub,
    ← add_sub_add_comm, ← add_mul, sub_add_cancel, one_mul]
  exact sub_le_sub (L.mount_convex hx.toRoll hy.toRoll hz.toRoll hs w h t u a b) le_rfl

lemma pay_move {y : XReel C Ω α} (hx : x.Run) (hy : y.Run)
    (p : x.price v 0 = y.price v 0)
    {t : Test P α} (ht : tape t = 0)
    (M : ℝ → XReel C Ω α)
    (zero : M 0 = y)
    (hr : ∀ a, (M a).Roll)
    (reach : ∀ a, (M 0).Reaches (M a))
    (step : ∀ a b (s : ℝ), s ∈ Set.Ioo 0 1 →
      XReel.Blend s (M a) (M b) (M ((1-s)*a+s*b)))
    {d : ℝ} (c : XReel.Chase x (M 1) (manifestX S K t) d)
    (u : Test P α) :
    L.pay x (u+t) = L.pay y u + d := by
  obtain ⟨h,a,b⟩ := (hx.anchors.and hy.anchors).exists
  rw [L.pay_eq hx a, L.pay_eq hy b, p, add_comm u,
    L.mount_chase hx.toRoll (hr 1) c ht, L.mount_flat M hr reach step, zero,
    add_sub_right_comm]

end XLab

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Kit -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Test Read Ctx Request)

/-- Free copies at cold. -/
def XReel.ray [Finite Ω] [Nonempty Ω] (x : XReel C Ω α) (p : S.Site) : Prop :=
  x.price .cold (record p id) = 0

/-- Data we will need to choose for probes. -/
structure XKit (C : Costs S K) where
  lab (v : Option (FinPlace K)) : XLab C (flavor v) (ports S v)
  world {α : Type} (x : XStation C α) (v : FinPlace K) : Spectrum.World S v.1 α

namespace XKit

def setup (k : XKit C) : Setup K S where
  carrier := XStation C
  finite := XStation.finite
  nonempty := XStation.nonempty
  liquid x t := x.ready.liquid (fun w => manifestX S K (t w))
  cost v _ _ _ x _ e s t := (k.lab v).pay
    ((XReel.pi fun i => (x i).reel.placeAt (s i)).rename e (.refl _)) t
  ray x := x.reel.ray
  world := k.world

abbrev flow (k : XKit C) := k.setup.flow

variable {k : XKit C}

abbrev st (x : Desk k.setup α) : XStation C α := x
abbrev box (k : XKit C) (x : XStation C α) : Desk k.setup α := x

lemma liquid_eq (x : Desk k.setup α) (t : Ticket K α) :
    x.liquid t = (st x).ready.liquid (fun w => manifestX S K (t w)) := rfl

lemma ht_eq (x : Desk k.setup α) : x.ht = (st x).ready.ht := by
  rw [Desk.ht,liquid_eq]
  simp only [Pi.zero_apply, map_zero]
  exact (st x).ready.liquid_zero

variable (c : Ctx k.flow)

abbrev item (i : c.I) := st (c.desk i).2
abbrev labels := ∀ i, (item c i).Ω

def part (s : c.I → ℝ) (i : c.I) := (item c i).reel.placeAt (s i)

/-- Rigging a context. -/
def rig (s : c.I → ℝ) : XReel C (labels c) c.Ω :=
  (XReel.pi (part c s)).rename c.symbols (.refl _)

lemma Q_eq (v) (s) (t) : c.Q v s t = (k.lab v).pay (rig c s) t := rfl

lemma parts_run (s) (i) : (part c s i).Run :=
  (item c i).ready.run_start (s i)

lemma rig_iso (s) : (rig c s).Iso (XReel.pi (part c s)) c.symbols (.refl _) :=
  XReel.rename_iso ..

lemma rig_run (s) : (rig c s).Run :=
  (rig_iso c s).run (XReel.Run.pi (parts_run c s))

lemma rig_anchor {s} {h} (hh : ∀ i, h ≤ s i) : (rig c s).Anchor h :=
  (rig_iso c s).anchor (XReel.Anchor.pi (fun i => (item c i).ready.anchor_start (hh i)))

lemma rig_behind (s) : (rig c s).Behind :=
  (rig_iso c s).behind (XReel.Behind.pi (fun i => (item c i).ready.behind.placeAt _))

lemma rig_zero_iso :
    (rig c 0).Iso (XReel.pi (fun i => (item c i).reel)) c.symbols (.refl _) := by
  have eq : part c 0 = fun i => (item c i).reel := by funext i; simp [part]
  rw [← eq]
  exact rig_iso c _

lemma rig_ready : (rig c 0).Ready :=
  (rig_zero_iso c).ready (XReel.Ready.pi (fun i => (item c i).ready))

lemma rig_sym (s) (a) (i) :
    c.sym i ((rig c s).port a) = (item c i).reel.port (a i) :=
  congrFun ((rig_iso c s).comm a) i

lemma rig_port (s) (a) :
    c.symbols ((rig c s).port a) = fun i => (item c i).reel.port (a i) :=
  (rig_iso c s).comm a

lemma rig_shot (s) (t) :
    (rig c s).shot t =
      ∑ i, XShot.pull (proj i) (XShot.shift (s i) ((item c i).reel.shot t)) := by
  rw [(rig_iso c s).shot]
  change XShot.pull id _ = _
  rw [XShot.pull_id]
  rfl

lemma rig_cfg (s) (t) :
    ((rig c s).shot t).cfg = ∑ i,
      pull (proj i) (shift (s i) ((item c i).reel.shot t).cfg) := by
  simp [rig_shot, XShot.cfg_sum]

lemma rig_start (s) (i) {t : Clock} (ht : 0 ≤ t) :
    ((rig c s).shot t).cfg.Holds (S.core (s i)) (c.sym i ∘ (rig c s).port) := by
  rw [rig_cfg]
  apply holds_sum (Finset.mem_univ i)
  have eq : c.sym i ∘ (rig c s).port = (item c i).reel.port ∘ proj i :=
    funext (fun a => rig_sym c s a i)
  rw [eq]
  apply Holds.pull
  rw [← zero_add (s i), ← Scene.shift_core]
  simpa using ((item c i).ready.ported ht).shift (s i)

lemma rig_base (s) (v : Flavor K) :
    (rig c s).price v 0 = ∑ i, (item c i).reel.price v 0 := by
  have r := fun i => (parts_run c s i).toRoll
  have h := (rig_iso c s).price (XReel.Roll.pi r) v good_zero
  rw [map_zero] at h
  rw [h,XReel.base_pi r]
  exact Finset.sum_congr rfl (fun i _ => (item c i).ready.roll.placeAt_base _ v)

lemma Q_exact (v) (s) (d : ℝ) (f : c.Ω → α) :
    c.Q v s (.exact d f) = (rig c s).up (flavor v) (sendX d f) := by
  rw [Q_eq,XLab.pay_exact _ (rig_run c s)]

lemma Q_cold (s) (t : Exact c.Ω) :
    c.Q none s t = (rig c s).price .cold (manifestX S K t) := by
  rw [Q_eq, (k.lab none).pay_plain (rig_run c s) (plain_tape t)]
  exact (rig_run c s).toRoll.up_cold _

lemma Q_widen (v) (s) (t : Exact c.Ω) :
    c.Q v s (widen t) = (rig c s).up (flavor v) (manifestX S K t) := by
  rw [Q_eq, (k.lab v).pay_plain (rig_run c s) (widen_tape t),widen_manifestX]

lemma ent_eq (f : c.Ω → α) : c.ent f = (rig c 0).H f := by
  rw [Flow.Ctx.ent,Q_exact]
  exact (rig_run c 0).toRoll.up_cold _

variable (x : Desk k.setup α)

def oneLabel : labels x.ctx ≃ (st x).Ω where
  toFun a := a ()
  invFun b _ := b
  left_inv _ := rfl
  right_inv _ := rfl

lemma single_iso_start (s) :
    (rig x.ctx s).Iso ((st x).reel.placeAt (s ())) (.refl _) (oneLabel x) where
  shot t := by
    rw [rig_shot]
    change ∑ i : Unit, _ = _
    rw [Fintype.sum_unique]
    rfl
  port := funext (fun a => rig_sym x.ctx s a ())

lemma single_iso :
    (rig x.ctx 0).Iso (st x).reel (.refl _) (oneLabel x) := by
  simpa using single_iso_start x 0

lemma Q_single (v) (t) :
    x.ctx.Q v 0 t = (k.lab v).pay (st x).reel t := by
  rw [Q_eq]
  exact XLab.pay_iso_same _ (single_iso x) (st x).ready.run _

lemma Q_single_exact (v) (d : ℝ) (f : α → β) :
    x.ctx.Q v 0 (.exact d f) = (st x).reel.up (flavor v) (sendX d f) := by
  rw [Q_single]
  exact XLab.pay_exact _ (st x).ready.run _ _

lemma Q_single_cold (t : Exact α) :
    x.ctx.Q none 0 t = (st x).reel.price .cold (manifestX S K t) := by
  rw [Q_single, (k.lab none).pay_plain (st x).ready.run (plain_tape t)]
  exact (st x).ready.roll.up_cold _

lemma H_eq (f : α → β) : x.H f = (st x).reel.H f := by
  rw [Desk.H,Flow.Ctx.ent,Q_single_exact]
  exact (st x).ready.roll.up_cold _

lemma e_eq : x.e = (st x).reel.e := H_eq x id

lemma flow_e (i : c.I) :
    k.flow.e (c.desk i) = (item c i).reel.e :=
  e_eq (c.desk i).2

end XKit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
