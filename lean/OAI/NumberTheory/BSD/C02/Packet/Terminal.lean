module

public import OAI.NumberTheory.BSD.C02.Packet.ScoreCost
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Pi

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Packet

open RankCircuits hiding Config
open Filter Topology Mill Mill.Config Mill.BuildDesk

variable {K : NF} {C : LowCost K}

/-! ## Realization as a ready desk -/

structure Realization (C : LowCost K) (a : Slip K) where
  desk : Station (liftCost C) a.X
  ht : desk.ready.ht ≤ a.h
  entropy : desk.reel.e = a.e
  expand (t : Tick) : ∃ f, Expand (desk.reel.shot t).cfg f (a.cfg t) ∧
    desk.reel.port ∘ f = a.port t

def Funded (C : LowCost K) (a : Slip K) := Nonempty (Realization C a)

section
variable {α : Type} (d : Station (liftCost C) α)

/-- Expand a desk to a slip. -/
abbrev issue : Slip K where
  X := @Slot.mk α (@Fintype.ofFinite _ d.finite) d.nonempty
  Ω t := (script (d.reel.shot t).cfg).Ω
  port t := d.reel.port ∘ (script (d.reel.shot t).cfg).port
  cfg t := (script (d.reel.shot t).cfg).plan
  surj _ := d.ready.onto.comp (expanded _).surj
  valid t := (expanded _).valid (d.ready.valid t.2)
  holds t := (expanded _).holds (d.ready.valid t.2) (d.ready.ported t.2)
  h := d.ready.ht
  h_nonneg := d.ready.ht_nonneg
  e := d.reel.e
  e_nonneg := d.ready.roll.H_nonneg id

lemma issue_funded : Funded C (issue d) :=
  ⟨d, le_rfl, rfl, fun _ => ⟨_, expanded _, rfl⟩⟩

end

lemma funded_stack {I : Type} [Fintype I] {a : I → Slip K} (h : ∀ i, Funded C (a i)) :
    Funded C (Slip.stack a) := by
  let r (i : I) := (h i).some
  refine ⟨(Reel.Ready.pi (fun i => (r i).desk.ready)).box,
    (Reel.ht_pi _).trans (Finset.sum_le_sum fun i _ => (r i).ht),
    (Reel.H_tuple (fun i => (r i).desk.ready.roll) (fun _ => id)).trans
      (Finset.sum_congr rfl fun i _ => (r i).entropy),
    ?_⟩
  intro t
  choose f hf ep using fun i => (r i).expand t
  refine ⟨fun z i => f i (z i), ?_, funext fun z => funext fun i => congrFun (ep i) (z i)⟩
  change Expand ((Reel.pi _).shot t).cfg _ _
  rw [Reel.pi_cfg]
  exact Expand.pi hf


/-! ## Incidence in score language -/

namespace Realization

variable {a : Slip K} (r : Realization C a) (v : Flavor K) (T : Test K a.X)

abbrev probe (s : ℝ) : Score K a.X :=
  matrix ⟨a.X, T⟩ id 0 s

lemma good {s : ℝ} (hs : 0 ≤ s) : (probe T s).Good := good_matrix.mpr hs

lemma scale_probe (s : ℝ) : scale s (probe T 1) = probe T s := by
  rw [probe, scale_matrix, mul_zero, mul_one]

abbrev baseline (t : Tick) := (r.desk.reel.shot t).q

include r

lemma base_limit :
    Tendsto (fun t => C.cost v (a.cfg t) - r.baseline t)
      endF (𝓝 (r.desk.reel.price v 0)) := by
  refine ((r.desk.ready.roll.tendsto_base v).comp tendsto_clock).congr (fun t => ?_)
  obtain ⟨_, h, _⟩ := r.expand t
  rw [← h.cost C (r.desk.ready.valid t.2)]
  rfl

lemma mean_gap (v : K.Pl) : ∃ g, Tendsto
    (fun t => C.coldQuote.cost (a.cfg t) - (C.finQuote v).cost (a.cfg t)) endF (𝓝 g) := by
  refine ⟨_, ((r.base_limit .cold).sub (r.base_limit (.fin v))).congr (fun t => ?_)⟩
  exact sub_sub_sub_cancel_right ..

lemma trial_limit {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun t => C.cost v (a.trial T s t) - r.baseline t)
      endF (𝓝 (r.desk.reel.price v (probe T s))) := by
  refine ((r.desk.ready.roll.tendsto v (good T hs)).comp tendsto_clock).congr (fun t => ?_)
  obtain ⟨f, h, eq⟩ := r.expand t
  have k : Expand (r.desk.reel.trial (probe T s) t).cfg (f ∘ Prod.fst) (a.trial T s t) := by
    rw [Reel.trial_cfg, probe, pull_matrix, Function.id_comp, Slip.trial, ← eq]
    exact h.add_capsule ..
  rw [← k.cost C (r.desk.ready.trial_valid (good T hs) t.2)]
  rfl

lemma inc_limit {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (a.inc (C.toQuote v) T s) endF
      (𝓝 (r.desk.reel.price v (probe T s) - r.desk.reel.price v 0)) :=
  ((r.trial_limit v T hs).sub (r.base_limit v)).congr fun _ => sub_sub_sub_cancel_right ..

lemma price {s : ℝ} (hs : 0 ≤ s) :
    a.price (C.toQuote v) T s =
      r.desk.reel.price v (probe T s) - r.desk.reel.price v 0 :=
  (r.inc_limit v T hs).limUnder_eq

lemma priced : a.Priced (C.toQuote v) where
  limit T _ hs := by rw [r.price v T hs]; exact r.inc_limit v T hs
  copy {s} hs := by
    have val : s * a.e = r.desk.reel.price v (send s id) - r.desk.reel.price v 0 := by
      have m := r.desk.ready.move hs v good_zero
      rw [map_zero, add_zero, r.entropy] at m
      rw [m, add_sub_cancel_left]
    rw [val]
    refine (((r.desk.ready.roll.tendsto v good_send).sub
      (r.desk.ready.roll.tendsto_base v)).comp tendsto_clock).congr (fun t => ?_)
    obtain ⟨_, h, eq⟩ := r.expand t
    have hv := r.desk.ready.valid t.2
    simp only [Function.comp_apply, Shot.bill, Reel.trial_cfg, Reel.trial_q, pull_full,
      sub_sub_sub_cancel_right]
    rw [(h.add_record _ _).cost C hv.record, h.cost C hv, eq]
    rfl

lemma cold_price {s : ℝ} (hs : 0 ≤ s) :
    a.price (C.toQuote .cold) T s =
      s * r.desk.reel.price .cold (probe T 1) := by
  rw [r.price _ _ hs, r.desk.ready.roll.cold_zero, sub_zero, ← scale_probe T s]
  exact r.desk.ready.scale (good T zero_le_one) hs

lemma linear {s : ℝ} (hs : 0 ≤ s) :
    a.price (C.toQuote .cold) T s = s * a.price (C.toQuote .cold) T 1 := by
  rw [r.cold_price T hs, r.cold_price T zero_le_one, one_mul]

/-- At larger scales the excess over cold only decreases. -/
lemma excess {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    a.price (C.toQuote v) T t - a.price (C.toQuote .cold) T t ≤
      a.price (C.toQuote v) T s - a.price (C.toQuote .cold) T s := by
  rw [r.price v T hs, r.price v T (hs.trans ht), r.cold_price T hs, r.cold_price T (hs.trans ht)]
  have m := r.desk.ready.expansion v hs ht (good T zero_le_one)
  rw [scale_probe, scale_probe] at m
  linarith

omit r in
lemma for_all_ratios {x y a : ℝ} (h : ∀ u : ℝ, 1 ≤ u → (x-y)*u ≤ a) : x ≤ y := by
  by_contra! lt
  obtain ⟨u, hu⟩ := exists_gt (max 1 (a/(x-y)))
  rw [max_lt_iff, div_lt_iff₀' (sub_pos.mpr lt)] at hu
  exact hu.2.not_ge (h u hu.1.le)

/-! ## Archimedean charge -/

lemma arch (ex : C.Exact) (σ : Arch K) :
    ∀ᶠ s in atTop, a.price (C.toQuote (.arch σ)) T s - a.price (C.toQuote .cold) T s ≤
      charge σ T.total := by
  obtain ⟨B, ev⟩ := ex σ T.total T.final
  filter_upwards [ev, eventually_ge_atTop 0] with s sharp hs
  let A := a.price (C.toQuote (.arch σ)) T
  let Q := a.price (C.toQuote .cold) T
  change A s - Q s ≤ _
  refine for_all_ratios (a := A s - Q s + B) ?_
  intro u hu
  have up : 0 < u := one_pos.trans_le hu
  have hu' : s ≤ u * s := le_mul_of_one_le_left hs hu
  have est : A s ≤ (A (u*s) + B)/u + charge σ T.total := by
    have pri := r.priced (.arch σ)
    apply le_of_tendsto_of_tendsto' (pri.limit T hs)
      ((((pri.limit T (hs.trans hu')).add_const B).div_const u).add_const _)
    intro t
    apply sharp u hu (a.cfg t) (a.port t) (a.valid t) (a.holds t)
    simpa only [Slip.trial, Test.install, scale_one] using a.valid_trial T zero_le_one t
  rw [← sub_le_iff_le_add, le_div_iff₀ up] at est
  have eq : Q (u*s) = u * Q s := by
    unfold Q
    rw [r.linear T (hs.trans hu'), r.linear T hs, mul_assoc]
  have e : A (u*s) - Q (u*s) ≤ A s - Q s := r.excess _ T hs hu'
  rw [eq] at e
  linarith only [est, e]


/-! ## Flux -/

lemma na_zero {v} (hv : Flavor.NA v) :
    a.price (C.toQuote v) T 0 = 0 :=
  tendsto_nhds_unique ((r.priced v).limit T le_rfl)
    (tendsto_const_nhds.congr fun _ =>
      (sub_eq_zero.mpr (T.collapse C hv (a.valid _) (a.holds _))).symm)

lemma fin_nonpos (v : K.Pl) {s : ℝ} (hs : 0 ≤ s) :
    a.price (C.toQuote (.fin v)) T s - a.price (C.toQuote .cold) T s ≤ 0 := by
  refine (r.excess _ T le_rfl hs).trans ?_
  rw [r.na_zero T .fin, r.na_zero T .cold, sub_zero]

lemma flux_floor {s : ℝ} (hs : 0 ≤ s) (S : Finset K.Pl) :
    -a.h ≤ flux (fun v => a.price (C.toQuote v) T s) S := by
  let P := fun v => a.price (C.toQuote v) T s
  have k := (r.desk.ready.cap_le.trans (r.desk.ready.roll.budget_le (good T hs)))
  have floor : -a.h ≤ r.desk.reel.pot (probe T s) - r.desk.reel.pot 0 := by
    refine (neg_le_neg r.ht).trans ?_
    rw [Reel.Ready.ht, neg_sub]
    exact sub_le_sub_right k _
  have L := r.desk.ready.roll
  refine floor.trans (le_of_tendsto
    ((L.tendsto_pot (good T hs)).sub (L.tendsto_pot good_zero)) ?_)
  filter_upwards [eventually_ge_atTop S] with S' hS
  have eq : r.desk.reel.profile (probe T s) = P + r.desk.reel.profile 0 := by
    ext v
    dsimp only [Reel.profile, P, Pi.add_apply]
    rw [r.price v T hs, sub_add_cancel]
  rw [eq, flux_add, add_sub_cancel_right]
  apply mul_le_mul_of_nonneg_left _ weight_nonneg
  refine add_le_add le_rfl ?_
  rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum_of_subset_of_nonneg hS
    fun v _ _ => neg_nonneg.mpr (r.fin_nonpos T v hs)

open DeskTheory (wt)

lemma pf (ex : C.Exact) (S : Finset K.Pl) {s : ℝ} (hs : 0 ≤ s) :
    ∑ v ∈ S, K.wt v * (a.price C.coldQuote T s - a.price (C.finQuote v) T s) ≤
      a.h + T.charge := by
  obtain ⟨u, su, ha⟩ := ((eventually_ge_atTop s).and
    (eventually_all.mpr (r.arch T ex))).exists
  have lower := r.flux_floor T (hs.trans su) S
  let diff (v) := a.price (C.toQuote v) T s - a.price C.coldQuote T s
  have m : -a.h ≤ wt K * ((∑ σ, charge σ T.total) + ∑ v ∈ S, diff (.fin v)) := by
    refine lower.trans (mul_le_mul_of_nonneg_left ?_ weight_nonneg)
    exact add_le_add (Finset.sum_le_sum fun σ _ => ha σ)
      (Finset.sum_le_sum fun v _ => r.excess (.fin v) T hs su)
  rw [mul_add, Finset.mul_sum (a := wt K) (s := S)] at m
  have fee : T.charge = wt K * ∑ σ, charge σ T.total := by
    rw [Test.charge, div_eq_inv_mul]; rfl
  rw [← fee] at m
  calc
    _ = -(∑ v ∈ S, wt K * diff (.fin v)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [diff]
      rw [← mul_neg, neg_sub]
      rfl
    _ ≤ _ := by linarith only [m]

end Realization

/-! ## Parts -/

namespace Realization

variable {a : Slip K} (r : Realization C a) {q : Quote K} (T : Test K a.X) {s : ℝ}

lemma inc_nonneg (hq : q.Laws) (hs : 0 ≤ s) (t) : 0 ≤ a.inc q T s t := by
  rw [Slip.inc, sub_nonneg, Slip.trial_eq]
  have hb := T.valid.scale hs
  refine le_trans ?_ (hq.mono ((a.valid t).prod hb)
    ((good_pull _).mpr (T.finalExtra.good.scale hs)))
  rw [hq.prod (a.valid t) hb]
  exact le_add_of_nonneg_right (hq.nonneg hb)

lemma inc_convex (hq : q.Laws) (hs : 0 ≤ s) {u : ℝ} (hu : 1 ≤ u) (t) :
    a.inc q T s t ≤
      (1-u⁻¹) * a.inc q T 0 t + u⁻¹ * a.inc q T (u*s) t := by
  have up : 0 < u := one_pos.trans_le hu
  have hi : u⁻¹ ∈ Set.Icc 0 1 := ⟨by positivity, inv_le_one_of_one_le₀ hu⟩
  have hn := mul_nonneg up.le hs
  have m := mix_scale T.total hi le_rfl hn
  rw [mul_zero, zero_add, inv_mul_cancel_left₀ up.ne'] at m
  have k := hq.convex (a.valid_trial T le_rfl t) (a.valid_trial T hn t) hi
    (z := a.trial T s t) ((Mix.refl _).add (m.pull _))
  unfold Slip.inc
  linarith only [k]

structure Split (C : LowCost K) (v : K.Pl) (q q' : Quote K) (c d : ℝ) : Prop where
  lc : q.Laws
  ld : q'.Laws
  domc : q.Dom C.coldQuote
  domd : q'.Dom C.coldQuote
  hc : 0 ≤ c
  hd : 0 ≤ d
  one : c + d = 1
  cost {α : Type} [Finite α] [Nonempty α] {x : Plan K α} (hx : x.Valid) :
    (C.finQuote v).cost x = c * q.cost x + d * q'.cost x

variable {v : K.Pl} {q' : Quote K} {c d : ℝ}

lemma split_of_part (hp : Quote.Part C.coldQuote (C.finQuote v) q) :
    ∃ q' c d, 0 < c ∧ Split C v q q' c d := by
  obtain ⟨_, _, p, k, l, i, e⟩ := hp.cover
  exact ⟨_, _, _, p, hp.laws, l, hp.dom, i, p.le, sub_nonneg.mpr k, add_sub_cancel .., e⟩

variable (g : Split C v q q' c d)
include g

lemma Split.swap : Split C v q' q d c :=
  ⟨g.ld, g.lc, g.domd, g.domc, g.hd, g.hc, (add_comm ..).trans g.one,
    fun h => (g.cost h).trans (add_comm ..)⟩

lemma Split.inc (hs : 0 ≤ s) (t) :
    a.inc (C.finQuote v) T s t = c * a.inc q T s t + d * a.inc q' T s t := by
  unfold Slip.inc
  rw [g.cost (a.valid_trial T hs t), g.cost (a.valid t)]
  ring

lemma Split.at_zero (t) : c * a.inc q T 0 t = 0 := by
  have z : a.inc (C.finQuote v) T 0 t = 0 :=
    sub_eq_zero.mpr (T.collapse C .fin (a.valid t) (a.holds t))
  rw [g.inc T le_rfl] at z
  exact ((add_eq_zero_iff_of_nonneg
    (mul_nonneg g.hc (inc_nonneg T g.lc le_rfl t))
    (mul_nonneg g.hd (inc_nonneg T g.ld le_rfl t))).mp z).1

lemma Split.coarse (hs : 0 ≤ s) (t) :
    c * a.inc q T s t ≤ c * a.inc C.coldQuote T s t +
      (C.coldQuote.cost (a.cfg t) - (C.finQuote v).cost (a.cfg t)) := by
  have k := add_le_add
    (mul_le_mul_of_nonneg_left (g.domc (a.valid_trial T hs t)) g.hc)
    (mul_le_mul_of_nonneg_left (g.domd (a.valid t)) g.hd)
  unfold Slip.inc
  rw [g.cost (a.valid t)]
  linarith only [k, congrArg (· * C.coldQuote.cost (a.cfg t)) g.one]

include r

lemma split_limit (hc : 0 < c) (hs : 0 ≤ s) :
    Tendsto (a.inc q T s) endF (𝓝 (a.price q T s)) := by
  have L : Tendsto (a.inc (C.finQuote v) T s) endF (𝓝 _) := (r.priced (.fin v)).limit T hs
  obtain ⟨b, hb⟩ := exists_gt (a.price (C.finQuote v) T s)
  have k : Set.Icc 0 (b/c) ∈ endUF.map (a.inc q T s) := by
    change ∀ᶠ t in endF, a.inc q T s t ∈ Set.Icc 0 (b/c)
    filter_upwards [L.eventually (gt_mem_nhds hb)] with t ht
    change _ < b at ht
    rw [g.inc T hs] at ht
    exact ⟨inc_nonneg T g.lc hs t, (le_div_iff₀' hc).mpr
      ((le_add_of_nonneg_right (mul_nonneg g.hd (inc_nonneg T g.ld hs t))).trans ht.le)⟩
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ k
  change Tendsto (a.inc q T s) endF (𝓝 x) at hx
  rw [Slip.price, hx.limUnder_eq]
  exact hx

lemma split_scaled (hs : 0 ≤ s) :
    Tendsto (fun t => c * a.inc q T s t) endF (𝓝 (c * a.price q T s)) := by
  rcases g.hc.eq_or_lt with z|p
  · rw [← z]; simp only [zero_mul]; exact tendsto_const_nhds
  · exact (r.split_limit T g p hs).const_mul _

lemma split_price (hs : 0 ≤ s) :
    a.price (C.finQuote v) T s = c * a.price q T s + d * a.price q' T s :=
  tendsto_nhds_unique (((r.priced (.fin v)).limit T hs).congr (g.inc T hs))
    ((r.split_scaled T g hs).add (r.split_scaled T g.swap hs))

lemma split_le (hs : 0 ≤ s) :
    c * a.price q T s ≤ c * a.price (C.toQuote .cold) T s := by
  obtain ⟨B, hB⟩ := r.mean_gap v
  refine for_all_ratios (a := B) ?_
  intro u hu
  have up : 0 < u := one_pos.trans_le hu
  have hun := mul_nonneg up.le hs
  have est :
      c * a.price q T s * u ≤ c * a.price (C.toQuote .cold) T (u*s) + B := by
    refine le_of_tendsto_of_tendsto' ((r.split_scaled T g hs).mul_const u)
      ((((r.priced .cold).limit T hun).const_mul c).add hB) ?_
    intro t
    refine le_trans ?_ (g.coarse T hun t)
    rw [← le_div_iff₀ up, div_eq_inv_mul]
    refine (mul_le_mul_of_nonneg_left (inc_convex T g.lc hs hu t) g.hc).trans ?_
    linarith only [congrArg ((1-u⁻¹) * ·) (g.at_zero T t)]
  rw [r.linear T hun] at est
  rw [r.linear T hs]
  linarith only [est]

lemma split_exact (hs : 0 ≤ s) (hc : 0 < c)
    (h : a.price (C.finQuote v) T s = a.price (C.toQuote .cold) T s) :
    a.price q T s = a.price (C.toQuote .cold) T s := by
  rw [r.split_price T g hs] at h
  refine mul_left_cancel₀ hc.ne' (le_antisymm (r.split_le T g hs) ?_)
  linarith only [h, congrArg (· * a.price (C.toQuote .cold) T s) g.one,
    r.split_le T g.swap hs]

omit r g

def wire (a : Slip K) : Test K a.X where
  Y := Slot.of Unit
  base := 0
  extra := send 1 Prod.fst
  valid := valid_zero
  finalBase := final_zero
  finalExtra := final_record

lemma wire_inc (hq : q.Laws) (hs : 0 ≤ s) (t) :
    a.inc q (wire a) s t =
      q.cost (a.cfg t + record (scene.core s) (a.port t)) - q.cost (a.cfg t) := by
  rw [Slip.inc, ← hq.pull ((a.valid t).record) (Equiv.prodPUnit _)]
  have total : (wire a).total = send 1 Prod.fst := by
    change pull Prod.snd 0 + send 1 Prod.fst = _
    rw [map_zero, zero_add]
  rw [Slip.trial, Test.install, total, scale_send hs, mul_one, pull_send, map_add, pull_record]
  rfl

lemma wire_price (hq : q.Laws) (hq' : a.Priced q) (hs : 0 ≤ s) :
    a.price q (wire a) s = s * a.e :=
  tendsto_nhds_unique ((hq'.limit (wire a) hs).congr (wire_inc hq hs)) (hq'.copy hs)

include r

lemma part (hp : Quote.Part C.coldQuote (C.finQuote v) q) :
    a.Priced q := by
  obtain ⟨_, _, _, hc, g⟩ := split_of_part hp
  refine ⟨fun T _ hs => r.split_limit T g hc hs, ?_⟩
  intro s hs
  have cold : a.price (C.toQuote .cold) (wire a) s = s * a.e :=
    wire_price C.coldLaws (r.priced .cold) hs
  have fin := wire_price (C.finLaws v) (r.priced (.fin v)) hs
  rw [← cold, ← r.split_exact (wire a) g hs hc (fin.trans cold.symm)]
  exact (r.split_limit (wire a) g hc hs).congr (wire_inc hp.laws hs)

end Realization


/-- Terminal expense theorem. -/
theorem Funded.certificate {a : Slip K} (h : Funded C a) (ex : C.Exact) :
    a.Certificate C.coldQuote C.finQuote := by
  obtain ⟨r⟩ := h
  exact {
    coldPriced := r.priced .cold
    finPriced := fun v => r.priced (.fin v)
    partPriced := fun _ hp => r.part hp
    scale := r.linear
    fin_le := fun v T _ hs => sub_nonpos.mp (r.fin_nonpos T v hs)
    part_le := by
      intro q v hp T s hs
      obtain ⟨_, _, _, hc, g⟩ := Realization.split_of_part hp
      exact (mul_le_mul_iff_right₀ hc).mp (r.split_le T g hs)
    pf := fun S T _ hs => r.pf T ex S hs }

end OAI.NumberTheory.BSD.C02.Packet
