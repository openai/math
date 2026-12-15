module

public import OAI.NumberTheory.Beal.Bose.WeightedPowers
public import OAI.NumberTheory.Beal.Degree.PowerBody
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Identities

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {L : LocalModel B p} {i : ι B} {u : B} {s : ℝ}
variable {a c : Plane} {S : Shape} {I : Sector}

theorem int_scl (L : LocalModel B p) (hs : 0 ≤ s) : L.av (L.lab.scl s) ≤ 1 :=
  L.lab.scl_mem_int.mpr hs

theorem av_scl (L : LocalModel B p) (s : ℝ) : L.av (L.lab.scl s) = Real.exp (-s) :=
  L.lab.av_scl s

section

open Real Filter Topology
variable {E F : Type} [Finite E]

private def fee (L : LocalModel B p) (S : Shape) (a c : Plane) (i : ι B) : ℝ :=
  Nat.card S.D * boseCost (dist a c) (-log (L.threshold i))

private theorem tends_fee (L : LocalModel B p) (S : Shape) (a c : Plane) :
    Tendsto (fee L S a c) (U B) (𝓝 0) := by
  have h : Tendsto L.threshold (U B) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨L.tendsto_threshold, .of_forall L.threshold_pos⟩
  unfold fee
  simpa only [mul_zero, Function.comp_apply] using ((boseCost_tendsto_atTop (dist a c)).comp
    (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp h))).const_mul (Nat.card S.D : ℝ)

private theorem cheap_of_zero [Costs] (hu : L.av u ≤ 1)
    {x : E → S.X (L.S i)} (h : ∀ e, S.map (L.π i) (x e) = 0)
    {v : E → F} (hx : ∀ e e', v e = v e' → x e = x e') (a c : Plane) :
    (Body.tap L.lab a v + (weighted S u x).atSite c).FrameLE
      (Body.tap L.lab a v) (fee L S a c i) := by
  let := Fintype.ofFinite S.D
  have hs : 0 < -log (L.threshold i) :=
    neg_pos.mpr (log_neg (L.threshold_pos i) (L.threshold_lt i))
  rw [weighted_eq, atSite_sum, fee, Nat.card_eq_fintype_card,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Body.frameLE_pay_sum _ _ (fun d _ =>
    Body.wire_power (fun e e' he => by rw [hx e e' he]) hs (fun e => ?_) _ _)
  rw [neg_neg, exp_log (L.threshold_pos i)]
  have hd : L.av (S.coord (x e) d).val ≤ L.threshold i :=
    (L.π_eq_zero _).mp (by rw [← S.coord_map, h e, S.coord_zero])
  change L.av (obs S u (x e) d) ≤ _
  rw [obs, map_mul]
  exact (mul_le_of_le_one_left (L.av.nonneg _) (L.int.pow_mem hu _)).trans hd

private theorem change_lift [Costs] (hu : L.av u ≤ 1)
    {x y : E → S.X (L.S i)} (h : ∀ e, S.map (L.π i) (x e) = S.map (L.π i) (y e))
    {v : E → F} (hx : ∀ e e', v e = v e' → x e = x e')
    (hy : ∀ e e', v e = v e' → y e = y e') (a c : Plane) :
    (Body.tap L.lab a v + (weighted S u x).atSite c).FrameLE
      (Body.tap L.lab a v + (weighted S u y).atSite c) (fee L S a c i) := by
  have h' : ∀ e, S.map (L.π i) (x e - y e) = 0 :=
    fun e => by rw [map_sub, h e, sub_self]
  have hp := cheap_of_zero hu h' (v := v)
    (fun e e' he => by rw [hx e e' he, hy e e' he]) a c
  refine (hp.add_right _).sandwich ?_ le_rfl
  rw [add_assoc, ← Leg.atSite_add]
  refine add_le_add le_rfl (Leg.atSite_mono ?_ _)
  simpa only [sub_add_cancel] using weighted_add_le S hu (fun e => x e - y e) y

theorem comap_queryBody (hs : 0 ≤ s) (f : E → S.X (L.R i)) :
    (L.queryBody S a c s i).comap f =
      Body.tap L.lab a f + (weighted S (L.lab.scl s) (select S ∘ f)).atSite c := by
  rw [queryBody, queryLeg_eq, Body.comap_add, Body.comap_tap, Leg.comap_atSite,
    comap_weighted S (int_scl L hs), Function.id_comp]

theorem queryBody_le_taps :
    L.queryBody S a c s i ≤ Body.tap L.lab a id + Body.tap L.lab c id := by
  rw [queryBody, queryLeg_eq, ← Leg.tap_atSite c]
  exact add_le_add le_rfl (Leg.atSite_mono (le_tap ..) _)

private theorem good [Costs] (hs : 0 ≤ s) {ε : ℝ} (he : fee L S a c i ≤ ε) :
    Good (L.queryBody S a c s i) ε where
  sep := (Body.sep_tap a).add_right _
  taps := by
    classical
    refine ⟨{a} ∪ {c}, ?_⟩
    rw [Body.taps_union, Body.taps_singleton, Body.taps_singleton]
    exact queryBody_le_taps
  neg := by
    rw [comap_queryBody hs, queryBody, queryLeg_eq]
    have h : ∀ e : S.X (L.R i),
        S.map (L.π i) (select S (-e)) = S.map (L.π i) (-(select S e)) := by simp
    refine ((change_lift (int_scl L hs) h (v := id)
      (by simp) (by simp) a c).mono he).sandwich ?_ ?_
    · exact add_le_add (Body.tap_mono _ _ (by simp)) le_rfl
    · exact add_le_add le_rfl (Leg.atSite_mono (weighted_neg_le S (int_scl L hs) _) _)
  shear := by
    rw [comap_queryBody hs, comap_queryBody hs, comap_queryBody hs]
    have h : ∀ e : S.X (L.R i) × S.X (L.R i),
        S.map (L.π i) (select S (e.1 + e.2)) =
          S.map (L.π i) (select S e.1 + select S e.2) := by simp
    let old : Leg L.lab (S.X (L.R i) × S.X (L.R i)) :=
      weighted S (L.lab.scl s) (select S ∘ Prod.fst)
    refine (((change_lift (int_scl L hs) h (v := id)
      (fun x y (e : x = y) => by rw [e]) (fun x y (e : x = y) => by rw [e]) a c).mono he).add_left
        (old.atSite c)).sandwich ?_ ?_
    · rw [add_add_add_comm, ← Body.tap_pair, add_left_comm (old.atSite c)]
      exact add_le_add (Body.tap_mono _ _ (fun x y (h : x = y) => by rw [h])) le_rfl
    · rw [add_add_add_comm (Body.tap L.lab a Prod.fst), ← Body.tap_pair,
        add_left_comm (old.atSite c), ← Leg.atSite_add, ← Leg.atSite_add]
      refine add_le_add le_rfl (Leg.atSite_mono ?_ _)
      exact ((closed_weighted ..).add (closed_weighted ..)).add_le
        (Leg.le_add_left ..) (weighted_add_le S (int_scl L hs) _ _)

end

variable [Costs]

theorem valid_query (hs : 0 ≤ s) : Valid L.series (L.queryBody S a c s) := by
  intro ε he
  filter_upwards [(tends_fee L S a c).eventually (gt_mem_nhds he)] with i hi using good hs hi.le

theorem shift_query (hs : 0 ≤ s) (d : Plane) :
    (L.query I S a c s).shift d = L.query I S (a+d) (c+d) s := by
  rw [query_def, Probe.shift, Probe.shiftSeq_ofBody _ (valid_query hs), query_def]
  congr 1
  funext i
  rw [queryBody, queryBody, Body.add_shift, Body.shift_tap, Leg.shift_atSite]

theorem res_query {J : Sector} (hs : 0 ≤ s) (h : J ≤ I) :
    (L.query I S a c s).res J = L.query J S a c s := by
  rw [query_def, query_def]
  exact Probe.res_ofBody (valid_query hs) h

variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Env (X i)} {f : ∀ i, X i → S.X (L.R i)}

theorem realizes_query_body (hs : 0 ≤ s)
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.query I S a c s).read f : Read L.series A).Realizes
      (fun i => (L.queryBody S a c s i).comap (f i)) := by
  rw [query_def]
  exact Probe.realizes_read_ofBody (valid_query hs) hf

variable {x : ∀ i, X i → S.X (L.S i)}

theorem realizes_tap_query (hs : 0 ≤ s) (hu : L.av u = Real.exp (-s))
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    (hx : ∀ᶠ i in U B, ∀ z, S.map (L.π i) (x i z) = f i z)
    {Y : ι B → Type} {v : ∀ i, X i → Y i}
    (hv : ∀ᶠ i in U B, ∀ z w, v i z = v i w → x i z = x i w) :
    (Read.tap a v ⊔ (L.query I S a c s).read f : Read L.series A).Realizes
      (fun i => Body.tap L.lab a (v i) + (weighted S u (x i)).atSite c) := by
  refine ((Read.realizes_tap ..).sup (realizes_query_body hs hf)).of_frame ?_
  intro ε he
  filter_upwards [hx, hv, (tends_fee L S a c).eventually (gt_mem_nhds he)]
    with i hi hvi hfee
  have hvf (z w) (h : v i z = v i w) : f i z = f i w := by
    rw [← hi, ← hi, hvi _ _ h]
  have ha : Body.tap L.lab a (v i) + Body.tap L.lab a (f i) = Body.tap L.lab a (v i) :=
    le_antisymm ((add_le_add le_rfl (Body.tap_mono _ _ hvf)).trans_eq (Body.tap_add_self ..))
      (le_add_of_nonneg_right (Body.nonneg _))
  have eq := weighted_congr S (int_scl L hs) ((av_scl L s).trans hu.symm) (x i)
  rw [comap_queryBody hs, ← add_assoc, ha, ← eq]
  have hs' (z w) (h : v i z = v i w) :
      (select S ∘ f i) z = (select S ∘ f i) w := congrArg (select S) (hvf _ _ h)
  have heq (z) : S.map (L.π i) ((select S ∘ f i) z) = S.map (L.π i) (x i z) :=
    (π_select ..).trans (hi _).symm
  exact ⟨(change_lift (int_scl L hs) heq hs' hvi a c).mono hfee.le,
    (change_lift (int_scl L hs) (fun z => (heq z).symm) hvi hs' a c).mono hfee.le⟩

/-- Realize a reading (floor 0) using weights on any stage lifts. -/
theorem realizes_weighted (hs : 0 ≤ s) (hu : L.av u = Real.exp (-s))
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    (hx : ∀ᶠ i in U B, ∀ z, S.map (L.π i) (x i z) = f i z) :
    ((L.query I S 0 c s).read f : Read L.series A).Realizes
      (fun i => (weighted S u (x i)).atSite c) := by
  rw [← Read.realizes_add_tap_zero_iff x, ← bot_sup_eq ((L.query I S 0 c s).read f),
    ← Read.tap_zero x]
  exact realizes_tap_query hs hu hf hx (.of_forall fun _ _ _ => id)

/-- Pick a stage element matching `x` if available. -/
noncomputable def approxStage (L : LocalModel B p) (i : ι B) (x : B) : L.S i := by
  classical
  exact if h : x ∈ L.S i then ⟨x, h⟩ else 0

omit [Costs] in
theorem approxStage_val {y : B} (hy : y ∈ L.S i) :
    (approxStage L i y).val = y := by
  unfold approxStage
  rw [dite_eq_left hy]

omit [Costs] in
theorem π_approxStage {y : B} (hy : y ∈ L.S i) :
    L.π i (approxStage L i y) = L.red i y := by
  rw [← red_coe, approxStage_val hy]

theorem realizes_tap_sup_read_ask {x : ∀ i, X i → B}
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
    (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    (Read.tap a x ⊔ (L.ask I a c s).read (fun i z => L.red i (x i z)) :
      Read L.series A).Realizes
        (fun i => Body.tap L.lab a (x i) + (Leg.power L.lab (fun z => u * x i z)).atSite c) := by
  refine (realizes_tap_query (S := Shape.id) hs hu ?_
    (x := fun i z => approxStage L i (x i z)) ?_ ?_).congr ?_
  · exact hx.mono fun i hi => hi.1.post (L.red i)
  · exact hx.mono fun _ hi z => π_approxStage (hi.2 z)
  · exact .of_forall fun _ _ _ => congrArg _
  · filter_upwards [hx] with i hi
    rw [weighted_id]
    simp_rw [approxStage_val (hi.2 _)]

theorem realizes_read_ask {x : ∀ i, X i → B}
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
    (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    ((L.ask I 0 c s).read (fun i z => L.red i (x i z)) : Read L.series A).Realizes
      (fun i => (Leg.power L.lab (fun z => u * x i z)).atSite c) := by
  rw [← Read.realizes_add_tap_zero_iff x, ← bot_sup_eq ((L.ask I 0 c s).read _),
    ← Read.tap_zero x]
  exact realizes_tap_sup_read_ask hx hu hs

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
