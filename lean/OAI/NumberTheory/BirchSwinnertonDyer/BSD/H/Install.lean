module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tariff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Lam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Envelope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Facts


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
  {A B : Type}

@[expose] def Sensor.here (s : Sensor F B) (f : A → B) (r : ℝ≥0) : Obs F A :=
  (⟨_, f, .ink s⟩, ⟨0, r⟩)

lemma Sensor.here_dilate (s : Sensor F B) (f : A → B) (r : ℝ≥0) :
    Config.dilate r {s.here f 1} = {s.here f r} := by
  simp [Config.dilate, Obs.dilate, Pose.dilate, Sensor.here]
  ext <;> simp

namespace Stock

variable (X : Stock F A) (f : A → B) (s : Sensor F B)

/-- Install sensor and move to ready port. -/
@[expose] def install : Stock F A :=
  (X.adjoin {s.here f 1}).promote s.axis

lemma ready_install : (X.install f s).Ready s.axis :=
  ready_promote ..

lemma continues_install : X.Continues s.axis (X.install f s) :=
  (X.continues_adjoin _ _).trans (continues_promote ..)

/-- Tariff at the installation. -/
@[expose] def installTariff : Scheme F B → ℝ :=
  X.tariff (s.here f 1) 0

lemma isTariff_install : IsTariff (X.installTariff f s) :=
  X.isTariff _ _

lemma install_adm : s.Admissible (X.installTariff f s) :=
  X.isTariff_install f s _

lemma bill_here : X.bill {s.here f 1} = s.charge (X.installTariff f s) := by
  rw [bill_singleton, chargeObs, _root_.ite_eq_right (by simp [Sensor.here])]
  rfl

lemma installTariff_ink (s' : Sensor F B) :
    X.installTariff f s (.ink s') =
      X.through none {s'.here f 1} - X.through none {s.here f 1} := by
  simp [installTariff, tariff, Sensor.here, Obs.change]

lemma mul_installTariff (r : ℝ≥0) (s' : Sensor F B) :
    (r:ℝ) * X.installTariff f s (.ink s') =
      X.through none {s'.here f r} - X.through none {s.here f r} := by
  rw [installTariff_ink, mul_sub, ← through_dilate, ← through_dilate,
    Sensor.here_dilate, Sensor.here_dilate]

lemma height_install :
    (X.install f s).height ≤ X.height + s.charge (X.installTariff f s) := by
  rw [← bill_here]
  exact (height_promote ..).trans (X.height_adjoin _)

/-- Local deficit gain. Can be recovered from through-price gap bounds. -/
@[expose] def installGain (v : FPlace F) : ℝ :=
  (X.adjoin {s.here f 1}).state.gap (.full v) - X.state.gap (.full v)

lemma le_installGain (v : FPlace F) (r : ℝ≥0) :
    X.through none {s.here f r} - X.through (some (.full v)) {s.here f r} ≤
      X.installGain f s v := by
  rw [← Sensor.here_dilate]
  exact X.le_gap_adjoin _ _ _

lemma installGain_nonneg (v : FPlace F) : 0 ≤ X.installGain f s v :=
  (sub_nonneg.mpr (X.through_le_global ..)).trans (X.le_installGain f s v 1)

lemma height_install_le (V : Finset (FPlace F)) :
    (X.install f s).height ≤ X.height + s.charge (X.installTariff f s) -
      ∑ v ∈ V, wf v * X.installGain f s v := by
  rw [← bill_here]
  exact (height_promote ..).trans (X.height_bill ..)

/-- Duplicate fee at sensor size r. -/
private def copyAt (r : ℝ≥0) : ℝ :=
  X.through none (Obs.record (Base.place s.axis.val) id ::ₘ {s.here f r}) -
  X.through none {s.here f r}

/-- Through movement limit. -/
private lemma tendsto_copyAt :
    Tendsto (X.copyAt f s) Scales.high
      (𝓝 ((X.install f s).entropy s.axis.val)) := by
  rw [install, entropy_promote, entropy]
  refine (X.tendsto_through_adjoin {s.here f 1} _ none).congr (fun r => ?_)
  rw [Sensor.here_dilate, add_comm]
  rfl

/-- Move one unit, shave each band. -/
private lemma move (r : ℝ≥0) (hr : 0 < r) (z : s.I → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hx : ∀ i, -(z i) / (r : ℝ) ∈ (s.band i).interval) :
    let e := s.axis.val
    let s' := {s with band := fun i => (s.band i).grow (-(z i) / r)}
    let rec0 : Obs F A := Obs.record (Base.place e) id
    X.through none (rec0 ::ₘ Config.shift e {s'.here f r}) ≤
      X.through none (rec0 ::ₘ {s.here f r}) + ∑ i, (s.band i).spread (z i) := by
  intro e s' rec0
  apply le_of_tendsto_of_tendsto (X.tendsto_through ..)
    ((X.tendsto_through ..).add_const _)
  filter_upwards with scales
  let y := Base.place e
  let f' := f ∘ X.sym
  let rec1 : Obs F X.Label := rec0.pull X.sym
  let V := X.state.eval scales
  let o' : Obs F X.Label := (⟨_, f', .ink s'⟩, ⟨y, r⟩)
  have mul := price_sensor_move none (rec1 ::ₘ V) f' s z r hr hz hx
  change price none (o' ::ₘ rec1 ::ₘ V) ≤
    price none (Obs.record y f' ::ₘ s.here f' r ::ₘ rec1 ::ₘ V) + _ at mul
  have hy : Config.Holds (rec1 ::ₘ V) y X.sym :=
    Config.holds_record (Multiset.mem_cons_self rec1 V)
  have hy' : Config.Holds (rec1 ::ₘ V) y f' := fun _ _ a => congrArg f (hy _ _ a)
  rw [(hy'.cons _).price_record] at mul
  have eo : ((s'.here f r).shift e).pull X.sym = o' := by
    have : Space.map (· + e) (0 : Point) = y := by ext <;> simp [y]
    simp [Obs.shift, Pose.shift, Sensor.here, this, o', Obs.pull, Look.pull, f']
  rw [Config.shift_singleton, Config.pull_cons, Config.pull_cons,
    Config.pull_singleton, Config.pull_singleton, eo]
  have perm (o : Obs F X.Label) : V + (rec1 ::ₘ {o}) = o ::ₘ rec1 ::ₘ V := by
    rw [add_comm, Multiset.cons_add, Multiset.singleton_add, Multiset.cons_swap]
  rw [perm, perm, sub_add_eq_add_sub, sub_le_sub_iff_right]
  exact mul

private lemma move' (h : X.Ready s.axis)
    (r : ℝ≥0) (hr : 0 < r) (z : s.I → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hx : ∀ i, -(z i) / (r : ℝ) ∈ (s.band i).interval) :
    let s' := {s with band := fun i => (s.band i).grow (-(z i) / r)}
    X.entropy s.axis.val - X.copyAt f s r ≤
      ∑ i, (s.band i).spread (z i) - (r:ℝ) * X.installTariff f s (.ink s') := by
  intro s'
  have a := X.move f s r hr z hz hx
  have b := h.free_shift none {s'.here f r} zero_le_one
  rw [one_smul, one_mul] at b
  dsimp only at a
  rw [b] at a
  rw [X.mul_installTariff, copyAt]
  linarith only [a]

/-- Bound the entropy loss by the sum of the log widths. -/
lemma entropy_install (h : X.Ready s.axis) :
    X.entropy s.axis.val - (X.install f s).entropy s.axis.val ≤
      ∑ i, (s.band i).len := by
  apply le_of_tendsto (tendsto_const_nhds.sub (X.tendsto_copyAt f s))
  filter_upwards [Scales.high_le (eventually_gt_atTop 0)] with r hr
  simpa [installTariff_ink] using
    X.move' f s h r hr (fun _ => 0) (fun _ => le_rfl) (by simp [Band.zero_mem])

/-- Sharper bound using the activation of a chosen band. The shave parameter
is in the actual pressure units, not rescaled. -/
lemma entropy_install_band (h : X.Ready s.axis)
    (i : s.I) {z : ℝ} (hz : 0 ≤ z) :
    X.entropy s.axis.val - (X.install f s).entropy s.axis.val ≤
      (∑ j, (s.band j).len) +
      ((s.band i).spread z - (s.band i).len) +
      z * s.actMinus (X.installTariff f s) i := by
  classical
  let zs (j : s.I) := if j = i then z else 0
  have zs_nonneg (j) : 0 ≤ zs j := by unfold zs; split <;> positivity
  have sum : (∑ j, (s.band j).spread (zs j)) =
      (∑ j, (s.band j).len) + ((s.band i).spread z - (s.band i).len) := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [zs]
    · intro j _ e; simp [zs,e]
    · simp
  rw [← sum]
  have tend : Tendsto (fun r : ℝ≥0 => -z / (r:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  apply le_of_tendsto (tendsto_const_nhds.sub (X.tendsto_copyAt f s))
  apply Scales.high_le
  filter_upwards [eventually_gt_atTop 0, tend.eventually (s.band i).interval_mem]
    with r hr hx
  have shave : {s with band := fun j => (s.band j).grow (-(zs j) / r)} =
      s.grow i (-z / (r:ℝ)) := by
    unfold Sensor.grow
    congr 1
    funext j; by_cases e : j = i <;> simp [zs,e]
  refine (X.move' f s h r hr zs zs_nonneg (fun j => ?_)).trans ?_
  · by_cases e : j = i <;> simp [zs,e,Band.zero_mem]
    exact hx
  rw [shave]
  have a := (X.install_adm f s).support i hx
  rw [X.installTariff_ink f s s, sub_self, sub_zero, Sensor.resp, div_mul_eq_mul_div,
    div_le_iff₀' (NNReal.coe_pos.mpr hr), neg_mul] at a
  linarith only [a]

lemma entropy_install_a (h : X.Ready s.axis) (i : s.I) :
    X.entropy s.axis.val - (X.install f s).entropy s.axis.val ≤
      (∑ j, (s.band j).len) -
        (s.band i).a * ((s.band i).mass - s.actMinus (X.installTariff f s) i) := by
  have k := X.entropy_install_band f s h i (s.band i).pos.le
  rw [Band.spread_a] at k
  linarith only [k]

lemma entropy_install_single (h : X.Ready s.axis) [Subsingleton s.I] (i : s.I) :
    X.entropy s.axis.val - (X.install f s).entropy s.axis.val ≤
      (s.band i).b * s.actMinus (X.installTariff f s) i := by
  have k := X.entropy_install_band f s h i (s.band i).pos_b.le
  rw [Band.spread_b, Fintype.sum_subsingleton _ i] at k
  linarith only [k]

/-- Exact limit underpinning probe gain. Compare through-prices with
and without shaving. Thus, if the local through-price at the unshaven
sensor is at most the global through-price at the shaven one, we can
claim a deficit gain by this amount. -/
lemma tendsto_shave (i : s.I) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun r : ℝ≥0 =>
      X.through none {s.here f r} -
      X.through none {(s.grow i (-z/(r:ℝ))).here f r})
      atTop (𝓝 (z * s.actMinus (X.installTariff f s) i)) := by
  have tend : Tendsto (fun r : ℝ≥0 => -z / (r:ℝ)) atTop (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with r hr using
      div_neg_of_neg_of_pos (neg_lt_zero.mpr hz) (NNReal.coe_pos.mpr hr)
  refine ((((X.install_adm f s).tendsto_actMinus i).comp tend).const_mul z).congr ?_
  intro r
  dsimp only [Function.comp_apply, Sensor.resp]
  rw [X.installTariff_ink f s s, sub_self, sub_zero,
    div_div_eq_mul_div, div_neg, mul_neg, mul_div_cancel₀ _ hz.ne',
    mul_comm _ (r:ℝ), X.mul_installTariff, neg_sub]

lemma le_installGain_of_compare (v : FPlace F) (i : s.I)
    (δ : ℝ≥0) {z : ℝ} (hz : 0 < z)
    (h : ∀ᶠ r : ℝ≥0 in atTop,
      X.through (some (.full v)) {s.here f (δ*r)} ≤
        δ * X.through (some (.full v)) {(s.grow i (-z/(r:ℝ))).here f r}) :
    (δ:ℝ) * z * s.actMinus (X.installTariff f s) i ≤ X.installGain f s v := by
  rw [mul_assoc]
  apply le_of_tendsto ((X.tendsto_shave f s i hz).const_mul _)
  filter_upwards [h] with r hr
  refine le_trans ?_ (X.le_installGain f s v (δ*r))
  rw [mul_sub]
  apply sub_le_sub _ (hr.trans (mul_le_mul_of_nonneg_left
    (X.through_le_global ..) δ.coe_nonneg))
  rw [← Sensor.here_dilate s f r, ← Sensor.here_dilate s f (δ*r),
    through_dilate, through_dilate, NNReal.coe_mul, mul_assoc]

lemma le_installGain_of_compare_all (v : FPlace F) (i : s.I)
    {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ δ : ℝ≥0, 0 < (δ:ℝ) → (δ:ℝ) < 1 → ∀ z : ℝ, 0 < z →
      (δ:ℝ) * z = (1-(δ:ℝ)) * d →
      ∀ᶠ r : ℝ≥0 in atTop,
        X.through (some (.full v)) {s.here f (δ*r)} ≤
          δ * X.through (some (.full v)) {(s.grow i (-z/(r:ℝ))).here f r}) :
    d * s.actMinus (X.installTariff f s) i ≤ X.installGain f s v := by
  obtain rfl | hd := hd.eq_or_lt
  · simpa using X.installGain_nonneg f s v
  have tend : Tendsto (fun t : ℝ => (1-t) * d) (𝓝[>] 0) (𝓝 d) := by
    have t0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub t0).mul_const d
  apply le_of_tendsto (tend.mul_const _)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds zero_lt_one)] with t ht ht'
  let δ : ℝ≥0 := ⟨t, (show 0 < t from ht).le⟩
  let z := (1-t)*d/t
  have hz : 0 < z := div_pos (mul_pos (sub_pos.mpr ht') hd) ht
  have e : (δ:ℝ) * z = (1-t)*d := mul_div_cancel₀ _ (show 0 < t from ht).ne'
  rw [← e]
  exact X.le_installGain_of_compare f s v i δ hz (h δ ht ht' z hz e)

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
