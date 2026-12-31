module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate.ScreenCoating
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsExpose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootRunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI

/-!
# Demodulating a screen reading

Following ADS Y: source seen at low frequencies.
We use a sensor (a Lipschitz function of time and angle, supported
on the strip); `foil` is its physical-space multiplier. We go from
the spacetime L² pairing to a sum of frame densities, still with the actual
symbol including matrix factors.

* Approximate by the hard dyads of the injected wave.
* For adjacent pairs read the two sides in a common frame.
* For separated pairs apply the gap estimate.
* Result is an integrated sum over the hard pairs.
* Apply the matrix comparison label by label (including near-TT).
* Obtain `Prism`, an error bound involving only Lipschitz density tests.
* Apply the ray law. It too sums over all hard pairs.
* Result is `Measured`, a comparison in time and angle for sensors.
* This completes the proof of `Protocol`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open scoped Extensions.Matrix Ultra.Auction

open Ultra Years RM Action Micro Null Matrix MeasureTheory Set Filter
open scoped Real Years.TimePrice FastInstances
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise ComplexConjugate
sb_fix_matrix

section Spec

/-! ## Spectral reduction -/

abbrev slot := dTime 1 0

theorem slot_fold [Period] {t : ℝ} (ht : t ∈ slot) : fold t = t := by
  change |t - 0| ≤ _ at ht
  apply fold_self
  rw [Period.len]
  rw [sub_zero] at ht
  linarith only [ht, Period.valid, mul_le_mul_of_nonneg_right Real.two_le_pi Period.rad_pos.le]

section
variable [Request] [Design] [Scene]

theorem Short.slot [UIdx] (sh : Short) : strip ⊆ slot := by
  intro t ht
  change |t - 0| ≤ _
  rw [sub_zero, abs_of_pos (sh.pos ht)]
  exact (sh.lt ht).le.trans (by norm_num)

def topFreq [UIdx] := N ^ b * m⁻¹

abbrev hardSet [UIdx] := hardDyads topFreq

attribute [local price_def] topFreq

lemma full_top [Pace] [Timing] [Span] (h : Ev (tT = fullT)) :
    Ev (P (mark 0) = topFreq) := by
  filter_upwards [Timing.full_P, h] with _ e ht
  simpa [topFreq, mark_zero, slow, slowLine, show foldTime 0 = 0 from fold_zero] using e ht 0

structure Hard (p : Hy ℝ) : Prop where
  mem : Ev (p ∈ hardSet)
  one : Ev (1 ≤ p)
  lower : Ev (topFreq * N ^ (-0.04 : ℝ) ≤ p)
  upper : Ev (p ≤ topFreq)

theorem hard [CutAPI] {p : Hy ℝ} (h : Ev (p ∈ hardSet)) : Hard p := by
  refine ⟨h, ?_, ?_, ?_⟩
  · exact h.mono fun v => (dyads_size (Finset.mem_filter.mp v).1).1
  · exact h.mono fun v => (Finset.mem_filter.mp v).2.1
  · exact h.mono fun v => (Finset.mem_filter.mp v).2.2

theorem Hard.scale [Sparse] {p : Hy ℝ} (hp : Hard p) : RakeScale p 1 := by
  constructor
  · exact hp.one.mono fun v => one_pos.trans_le v
  · exact .of_forall one_pos
  · exact .of_forall le_rfl
  · price [hp.lower, swallowed]
  · price [hp.upper, hp.one, huge_m.same_poly]

theorem hard_few [DyadAPI] : (↑hardSet.card) ≲[faint] 1 := by
  refine (Budget.Bound.trans ?_ dyads_card)
  exact .of_le (.of_forall (by intro; positivity)) (.of_forall (by
    intro; norm_cast; exact Finset.card_filter_le ..))

abbrev pairs [UIdx] := hardPairs topFreq

theorem hard_product_few [DyadAPI] : (↑(hardSet ×ˢ hardSet).card) ≲[faint] 1 := by
  simp only [Finset.card_product, Nat.cast_mul]
  price [hard_few]

theorem pairs_few [DyadAPI] : (↑pairs.card) ≲[faint] 1 :=
  .trans (.of_le (.of_forall (by intro; positivity)) (.of_forall (by
    intro; norm_cast; exact Finset.card_filter_le ..))) hard_product_few

/-! ### Truncating to hard bands

`a` is the normalizing scalar; we put it back into both the injected pair
field `stage` and the wave component ψ. `crystal` is the hard sum.

On bands below `topFreq`, a dyadic L² bound with the half-order power;
above it, the breach bound (including all of the overflow).
-/

structure Forward [Pace] [Span] [Kit] (a : Hy ℝ) (x : Hy RunField) : Prop where
  test : Tested 0 x
  price : a ≲[faint] m * N ^ (100 * Years.eta)
  long : Ev (P (mark 0) = topFreq)

abbrev stage [Kit] [UIdx] (a : ℝ) (x : RunField) := a • Turn.plain.field x

abbrev shard [Kit] [UIdx] (a : ℝ) (x : RunField) (p : ℝ) := cut p (stage a x)

def crystal [Kit] [UIdx] (a : ℝ) (x : RunField) := ∑ p ∈ hardSet, shard a x p

theorem hard_sub [UIdx] : hardSet ⊆ allBands :=
  fun _ h => Finset.mem_insert_of_mem ((Finset.mem_filter.mp h).1)

theorem crystal_err [CutAPI] [Kit] [UIdx] (a : ℝ) (x : RunField) :
    stage a x - crystal a x = ∑ p ∈ allBands \ hardSet, cutTop p (stage a x) := by
  rw [Finset.sum_sdiff_eq_sub hard_sub, ← MatOp.sum_ap, cutTop_sum, MatOp.one_ap]
  unfold crystal shard
  congr 1
  exact Finset.sum_congr rfl fun p h => by rw [cutTop_eq (Finset.mem_filter.mp h).1]

def revenue [UIdx] := √m * N ^ (0.01 * eps)

def tintLoss [UIdx] := √m * N ^ (-1.3 * eps)

attribute [local price_def] revenue tintLoss

section Extraction
variable [Kit] [Pace] [Span] [sp : Sparse]
  [Stage] [KitSym] [bill : BandsAPI] [amt : SlotAPI]
  {a : Hy ℝ} {x : Hy RunField} (d : Forward a x)
include d sp bill amt

omit sp in
theorem chip_price {p : Hy ℝ} (hp : Ev (1 ≤ p)) (poly : p ≲[coarse] 1) :
    OBall faint 1 (shard a x p)
      (m * N ^ (100 * Years.eta) * p ^ (0.5 : ℝ)) := by
  have s := d.test.modest.price (BandsAPI.cut hp) poly Turn.plain
  unfold shard stage
  simp only [LinearMap.map_smul_of_tower]
  apply RBall.rsmul _ d.price
  exact RBall.iff.mpr ⟨s.lit.mono fun v => v.fits, s.l2⟩

theorem crystal_price [DyadAPI] [CutAPI] :
    OBall faint 1 (crystal a x) revenue := by
  refine (RBall.hsum_const (r := revenue) ?_).trans (by price [hard_few])
  intro p h
  have j := hard h
  exact (chip_price d j.one j.scale.p_poly).trans (by price [j.upper, j.one])

theorem crystal_loss [DyadAPI] [CutAPI] [BreachAPI] [GoodSpan] :
    OBall faint 1 (stage a x - crystal a x) tintLoss := by
  have few : (↑(allBands \ hardSet).card) ≲[faint] 1 :=
    .trans (.of_le (.of_forall (by intro; positivity)) (.of_forall (by
      intro; norm_cast; exact Finset.card_le_card Finset.sdiff_subset))) allBands_card
  simp only [crystal_err]
  refine (RBall.hsum_const (r := tintLoss) ?_).trans (by price [few])
  intro p h
  have hp : Ev (1 ≤ p) := h.mono fun v => (allBands_size (Finset.mem_sdiff.mp v).1).1
  by_cases hi : Ev (topFreq ≤ p)
  · have e := (d.test.breach Turn.plain).price (BandsAPI.top hp)
      (by price [d.long, hi, hp])
    unfold stage
    simp only [LinearMap.map_smul_of_tower]
    exact (e.l2.rsmul d.price).trans (by price [])
  have gt := (ev_not.mpr hi).mono fun v => lt_of_not_ge v
  have far : Ev (topFreq ≤ overflow) := by price [Ev.of_forall overflow_size, swallowed]
  have dy : Ev (p ∈ dyads) := by
    filter_upwards [h, gt, far] with _ hp v f
    exact (Finset.mem_insert.mp (Finset.mem_sdiff.mp hp).1).resolve_left (v.trans_le f).ne
  have lt : Ev (p < topFreq * N ^ (-0.04 : ℝ)) := by
    filter_upwards [h, dy, gt] with _ hp v f
    exact lt_of_not_ge fun ge => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨v, ge, f.le⟩)
  refine ((chip_price d hp (by price [hp, gt, huge_m.same_poly])).trans
    (by price [hp, lt])).congr ?_
  filter_upwards [dy] with _ v
  rw [cutTop_eq v]

end Extraction

abbrev Lens := ESU → Film

abbrev rim [UIdx] := N ^ (1.01 * eps)

abbrev sheen [UIdx] := N ^ (0.001:ℝ)

abbrev edge [UIdx] := m * N ^ (-0.2 * eps)
attribute [local price_def] rim sheen edge

structure ClearGlass [UIdx] (B : Lens) : Prop where
  cont : Continuous B
  per : Per B
  bound (z) : ‖B z‖ ≤ rim
  supp (z) : B z ≠ 0 → arc z.1 0 ≤ 0.001 * 1

structure PaneOK (B : Hy Lens) : Prop where
  glass : Ev (ClearGlass B)
  patch : PatchLip 1 sheen B

theorem pane_ok [Stage] [Sparse] [StageCost] [Screen.API] [ReflectionAPI]
    (a : Bool) {F : Hy Test} (s : Ev (Sensor F)) :
    PaneOK (foil a F) := by
  constructor
  · have bound : Ev (∀ z, ‖foil a F z‖ ≤ rim) := by
      apply ev_forall.mpr
      intro z
      price [foil_bound a s z, swallowed]
    filter_upwards [s, short, bound, foil_cts a s] with _ v sh w c
    refine ⟨c, foil_per, w, fun z k => ?_⟩
    have h := sh.slot (foil_supp v k).1
    simpa [arc, slot, dTime] using h
  · exact ⟨.of_forall foil_per, fun z => (foil_bound a s z).trans (by price []), by
      intro y z
      simp only [← dist_eq_norm, div_one]
      refine (foil_lip a s y z).trans ?_
      price []⟩

theorem ClearGlass.dsupp [BaseAPI] [UIdx] {B : Lens} (g : ClearGlass B)
    {x : RawField} (h : Null.Lit x) : DSupp 1 0 (matrixOp B x) := by
  have bp : MemLp B ⊤ cylVol :=
    MemLp.of_bound g.cont.aestronglyMeasurable _ (.of_forall g.bound)
  have e := (h.rep.mat g.per bp).toFn_eq (g.cont.matrix_mulVec h.cont)
  intro z nz
  rw [e] at nz
  exact g.supp z fun h => nz (by simp only [h, zero_mulVec])

theorem PaneOK.omb [BaseAPI] {B : Hy Lens} (g : PaneOK B) :
    OMB faint 1 1 (matrixOp B) rim :=
  ⟨_, g.glass.mono fun h =>
      (mbd_matrixOp h.cont.aestronglyMeasurable (.of_forall h.bound)).bd, by price []⟩

def snap [UIdx] (B : Lens) (x y : RawField) : ℂ := pair x (matrixOp B y)

theorem PaneOK.coat [BaseAPI] [Sparse] {B : Hy Lens} (g : PaneOK B)
    {x y : Hy RawField} (hy : OBall faint 1 y revenue)
    (err : OBall faint 1 (x-y) tintLoss) :
    Toll edge (snap B x x) (snap B y y) := by
  have hx := ((err.trans (by price [])).add hy).congr (.of_forall (sub_add_cancel x y))
  refine Toll.trans (y := snap B y x) ?_ ?_
  · unfold Toll snap
    simp only [← pair_sub_left]
    exact (err.pair_one (g.omb.ap hx)).trans (by price [])
  · unfold Toll snap
    simp only [← pair_sub_right, ← map_sub]
    exact (hy.pair_one (g.omb.ap err)).trans (by price [])

/-! ### From pairing to packet sum

Here `dapple` measures the frame pairing for bands p, q (always in the
frame at p), including both signs but no cross signs. `hueSum` keeps the
pairs within factor eight. `display` passes from pairing the original
with itself via a multiplier B to this packet sum.
-/

section
variable [RakeData] [Stage] [KitSym]

section
variable [UIdx]

/-- Predicted amplitudes at band q through the frame at p. -/
def plank (ψ : Wave) (p q : ℝ) : Mail p 1 0 Ix.State :=
  carry (Turn.plain.waveSym (cutSym q)) (rawMail p 1 0 ψ)

def stripe (B : Lens) (ψ : Wave) (p q : ℝ) : Mail p 1 0 Ix.State :=
  carry (fun z _ => B z) (plank ψ p q)

omit [Stage] [KitSym] in
theorem raw_smul (p : ℝ) (ψ : Wave) (a : ℝ) :
    rawMail p 1 0 (a • ψ) = a • rawMail p 1 0 ψ := by
  funext t s j i
  simp only [Pi.smul_apply, rawMail, LinearMap.map_smul_of_tower]
  split
  · rfl
  · exact (smul_zero _).symm

theorem plank_smul (x : RunField) (p q a : ℝ) :
    plank (a • wavePart x) p q = (a : ℂ) • Turn.plain.send p 1 0 (cutSym q) x := by
  funext t s j
  simp only [plank, raw_smul, Turn.send, carry, Pi.smul_apply, mulVec_smul, Complex.coe_smul]

def dapple (B : Lens) (ψ : Wave) (p q t : ℝ) :=
  ∑ s, ∑ j, star (plank ψ p p t s j) ⬝ᵥ stripe B ψ p q t s j

def hueSum (B : Lens) (ψ : Wave) (t : ℝ) :=
  ∑ pq ∈ pairs, dapple B ψ pq.1 pq.2 t

end

section
variable [Kit] [Pace] [Span]

structure Beam (ψ : Hy Wave) (x : Hy RunField) (a : Hy ℝ) : Prop extends Forward a x where
  link : Ev (ψ = a • wavePart x)

end

def sideBy (p q : ℝ) := p ≤ 8*q ∧ q ≤ 8*p

omit [Stage] [RakeData] [KitSym] in
theorem Hard.sideBy_self {p : Hy ℝ} (hp : Hard p) : Ev (sideBy p p) :=
  hp.one.mono fun h => by constructor <;> linarith only [h]

section
variable [Kit] [Pace] [Span] [sp : Sparse] [bo : BandsAPI] [exp : ExposeAPI]
  [de : DemodAPI] {a : Hy ℝ} {x : Hy RunField} {ψ : Hy Wave} (d : Beam ψ x a)
include sp bo exp de d

theorem display_plank {p q : Hy ℝ} (hp : Hard p) (hq : Hard q) (h : Ev (sideBy p q)) :
    Demod p 1 0 revenue (shard a x q) (plank ψ p q) := by
  have c := d.test.modest.demod hp.scale 0
    (h.mono fun v => ⟨(div_le_iff₀' (by norm_num : (0:ℝ) < 8)).mpr v.1, v.2⟩)
    (BandsAPI.cut hq.one) Turn.plain
  have e := (c.smul (fun [UIdx] => (a : ℂ))).mono (A' := revenue) (by
    simp only [Complex.norm_real, Real.norm_eq_abs]
    price [d.price, hp.upper, hp.one])
  refine e.congr (.of_forall ?_) ?_
  · intro
    simp only [shard, stage, LinearMap.map_smul_of_tower, Complex.coe_smul]
  · filter_upwards [d.link] with _ l
    rw [l, plank_smul]
    exact fun _ _ => rfl

variable {B : Hy Lens} (g : PaneOK B)
include g

theorem display_stripe {p q : Hy ℝ} (hp : Hard p) (hq : Hard q) (h : Ev (sideBy p q)) :
    Demod p 1 0 (sheen*revenue) (matrixOp B (shard a x q)) (stripe B ψ p q) :=
  (display_plank d hp hq h).multiplier g.patch

theorem dapple_int {p q : Hy ℝ} (hp : Hard p) (hq : Hard q) (h : Ev (sideBy p q)) :
    Ev (IntegrableOn (dapple B ψ p q) slot) := by
  filter_upwards [(display_plank d hp hp hp.sideBy_self).cont,
    (display_stripe d g hp hq h).cont] with _ u v
  refine ContinuousOn.integrableOn_compact (isCompact_dTime ..) ?_
  unfold dapple
  refine continuousOn_finsetSum _ fun s _ => continuousOn_finsetSum _ fun j _ => ?_
  have wu := (continuousOn_pi.mp (continuousOn_pi.mp u s) j).star
  have wv := continuousOn_pi.mp (continuousOn_pi.mp v s) j
  have wc : Continuous (fun z : Arr Ix.State × Arr Ix.State => z.1 ⬝ᵥ z.2) :=
    continuous_fst.dotProduct continuous_snd
  have hh := wc.comp_continuousOn (wu.prodMk wv)
  exact hh

omit g sp de exp in
theorem plank_band {p : Hy ℝ} (hp : Hard p) : Ev ((plank ψ p p).OnBand p) := by
  have b := (BandsAPI.cut hp.one).send_onBand Turn.plain p 1 0 x
  filter_upwards [b, d.link] with _ b h
  rw [h, plank_smul]
  exact fun t ht s j n => b t ht s j (fun z => n (by simp only [Pi.smul_apply, z, smul_zero]))

variable [BaseAPI] [TimeAPI]

def spot [UIdx] (B : Lens) (a : ℝ) (x : RunField) (p q : ℝ) :=
  snap B (shard a x p) (shard a x q)

theorem spot_eq {p q : Hy ℝ} (hp : Hard p) (hq : Hard q) :
    Ev (spot B a x p q = dPair 1 0 (shard a x p) (matrixOp B (shard a x q))) := by
  filter_upwards [(display_plank d hp hp hp.sideBy_self).lit, g.glass,
    (display_plank d hq hq hq.sideBy_self).lit,
    (display_stripe d g hq hq hq.sideBy_self).lit] with _ u c v w
  exact (u.dPair_eq w le_rfl (.inr (c.dsupp v))).symm

theorem spot_near {p q : Hy ℝ} (hp : Hard p) (hq : Hard q) (h : Ev (sideBy p q)) :
    Toll edge (spot B a x p q) (∫ t in slot, dapple B ψ p q t) := by
  apply (Toll.eq (spot_eq d g hp hq)).trans
  exact ((display_plank d hp hp hp.sideBy_self).pair_est
    (display_stripe d g hp hq h)).trans (by price [hp.lower])

theorem spot_far {p q : Hy ℝ} (hp : Hard p) (hq : Hard q) (h : Ev (¬sideBy p q)) :
    Toll edge (spot B a x p q) 0 := by
  apply (Toll.eq (spot_eq d g hp hq)).trans
  have gap := h.mono fun v => (not_and_or.mp v).symm.imp le_of_not_ge le_of_not_ge
  unfold Toll
  simp only [sub_zero]
  refine ((display_plank d hp hp hp.sideBy_self).pair_gap (display_stripe d g hq hq hq.sideBy_self)
    (plank_band d hp) ((plank_band d hq).mono fun v => v.carry _) gap).1.trans ?_
  price [hp.lower, hq.lower]

variable [CutAPI]

omit d g sp bo exp de [Kit] [RakeData] [Stage] [Pace] [Span] [KitSym] [BaseAPI] [TimeAPI] in
theorem hard_pair {pq : Hy (ℝ × ℝ)} (h : Ev (pq ∈ pairs)) :
    Hard pq.1 ∧ Hard pq.2 ∧ Ev (sideBy pq.1 pq.2) := by
  have j := h.mono fun v => Finset.mem_product.mp (Finset.mem_filter.mp v).1
  exact ⟨hard (j.mono And.left), hard (j.mono And.right), h.mono fun v =>
    (Finset.mem_filter.mp v).2⟩

omit [BaseAPI] [TimeAPI] in
theorem integrate_roll :
    Ev (IntegrableOn (hueSum B ψ) slot ∧
      (∫ t in slot, hueSum B ψ t) = ∑ pq ∈ pairs, ∫ t in slot, dapple B ψ pq.1 pq.2 t) := by
  have e : Ev (∀ pq ∈ pairs, IntegrableOn (dapple B ψ pq.1 pq.2) slot) := by
    apply ev_forall.mpr; intro pq; apply ev_imp.mpr; intro hp
    obtain ⟨u, v, w⟩ := hard_pair hp
    exact dapple_int d g u v w
  exact e.mono fun hp => ⟨integrable_finsetSum _ hp, integral_finsetSum _ hp⟩

theorem display_crystal [DyadAPI] :
    Toll edge (snap B (crystal a x) (crystal a x)) (∫ t in slot, hueSum B ψ t) := by
  apply Toll.trans _ (Toll.eq ((integrate_roll d g).mono And.right)).symm
  simp only [crystal, snap, map_sum, pair_sum_left]
  simp only [pair_sum_right]
  simp only [← Finset.sum_product', pairs, hardPairs, Finset.sum_filter]
  apply Toll.sum hard_product_few
  intro pq h
  have k := h.mono fun v => Finset.mem_product.mp v
  have u := hard (k.mono And.left)
  have v := hard (k.mono And.right)
  by_cases h : Ev (sideBy pq.1 pq.2)
  · apply (spot_near d g u v h).trans
    exact .eq (h.mono fun e => by unfold sideBy at e; rw [ite_eq_left e])
  · have h := ev_not.mpr h
    apply (spot_far d g u v h).trans
    exact .eq (h.mono fun e => by unfold sideBy at e; rw [ite_eq_right e])

theorem display [DyadAPI] [SlotAPI] [BreachAPI] [GoodSpan] {v : Hy RawField}
    (err : OBall faint 1 (v - stage a x) tintLoss) :
    Ev (IntegrableOn (hueSum B ψ) slot) ∧
    Toll edge (snap B v v) (∫ t in slot, hueSum B ψ t) := by
  refine ⟨(integrate_roll d g).mono And.left, (g.coat (crystal_price d.toForward) ?_).trans
    (display_crystal d g)⟩
  exact (err.add (crystal_loss d.toForward)).congr (.of_forall (sub_add_sub_cancel ..))

end
end

end

/-! ### Frame energy

The density for a real input measures a sum of squared norms; to see this,
one must use conjugation also on the frame side. -/

section
variable [Period] [BaseAPI] [TimeAPI]

theorem conjugate_label {p R tc : ℝ} {r : Rake} (h : r.Structured p R tc)
    {ψ : Wave} (hs : Sliceable ψ) (he : cbar ψ = ψ)
    (t : ℝ) (j) (s) (i) :
    r.coeff ψ t (j, -s, i) = conj (r.coeff ψ t (j, s, i)) := by
  rw [Rake.coeff_apply]
  refine h.conj_readFiber (a := (-s, i)) (b := (s, i)) t rfl ?_ j
  intro k
  rw [← atTime_barOp hs, atTime_apply, atTime_apply]
  have w (v : ℤ) : fiber v ψ (k, -s, i) = fiber v (barOp ψ) (k, s, i) := by
    rw [fiber_apply, fiber_apply]
    nth_rw 1 [← he]
    rw [cbar_apply]
    change barOp ψ ((v, k), - -s, i) = _
    rw [Sense.neg_neg]
  simp only [w]

end

def chargeSq {I : Type} [Fintype I] (b : Arr I) := ∑ i, ‖b i‖^2

section
variable [Period] [StagePt] [RakePt]

abbrev xAt (p t : ℝ) (s) (j) := (rake p 1 0).pos t s j

abbrev xiAt (p t : ℝ) (s) (j) := (rake p 1 0).freq t s j

abbrev packet (ψ : Wave) (p t : ℝ) (s) (j) := rawMail p 1 0 ψ t s j

abbrev vector (s : Sense) (t : ℝ) (x : S3) (ξ : V 3) :=
  tone (bothSolder pump (t, x)) s ξ

abbrev Probe := Directions → ℂ

omit [StagePt] in
theorem charge_packet (ψ : Wave) (p t : ℝ) (s) (j) :
    chargeSq (packet ψ p t s j) = ∑ i, ‖(rake p 1 0).coeff ψ t (j, s, i)‖^2 := by
  rw [chargeSq, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · simp only [packet, rawMail, ↓reduceIte]
  · intro u _ h
    simp [packet, rawMail, h]
  · exact fun h => (h (Finset.mem_univ _)).elim

def cash (p q t : ℝ) (s : Sense) (x : S3) (ξ : V 3)
    (b : Arr WaveIx) (A : Probe) : ℂ :=
  (bandWeight p q s t x ξ * chargeSq b) • A (x, direction s ξ)

theorem cash_density [BaseAPI] [TimeAPI] {ψ : Wave} (hs : Sliceable ψ) (he : cbar ψ = ψ)
    {p : ℝ} (h : (rake p 1 0).Structured p 1 0) (q t : ℝ) (A : Probe) :
    densityPair (rake p 1 0) p q ψ ψ t A =
      ∑ s, ∑ j, cash p q t s (xAt p t s j) (xiAt p t s j) (packet ψ p t s j) A := by
  rw [densityPair, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cash, charge_packet, Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [conjugate_label h hs he, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_smul,
      Complex.real_smul]

end

/-! ### Matrix error on a packet

We work with the entrywise sup norm; dimension factors here are
fixed. -/

section
variable {I : Type} [Fintype I]

theorem charge_le (b : Arr I) : ‖b‖^2 ≤ chargeSq b := by
  have : ‖b‖ ≤ √(chargeSq b) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    exact fun i => Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (fun j _ => sq_nonneg ‖b j‖) (Finset.mem_univ _))
  exact (Real.le_sqrt (norm_nonneg _) (by unfold chargeSq; positivity)).mp this

theorem charge_dot (b : Arr I) : star b ⬝ᵥ b = (chargeSq b : ℂ) := by
  rw [chargeSq, Complex.ofReal_sum, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.star_apply, ← starRingEnd_apply, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]

local notation "size" => (Fintype.card I : ℝ)

theorem dot_cost (b c : Arr I) : ‖star b ⬝ᵥ c‖ ≤ size * ‖b‖ * ‖c‖ := by
  rw [mul_assoc, dotProduct]
  calc _ ≤ ∑ i, ‖(star b) i * c i‖ := norm_sum_le _ _
       _ ≤ ∑ _ : I, ‖b‖ * ‖c‖ := Finset.sum_le_sum fun i _ => by
        simp only [norm_mul, Pi.star_apply, norm_star]
        exact mul_le_mul (norm_le_pi_norm b i) (norm_le_pi_norm c i) (norm_nonneg _) (norm_nonneg _)
       _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

theorem sandwich_cost (b : Arr I) (A : Matrix I I ℂ) :
    ‖star b ⬝ᵥ (A *ᵥ b)‖ ≤ size ^2 * ‖A‖ * chargeSq b := by
  have m : ‖A *ᵥ b‖ ≤ size * ‖A‖ * ‖b‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h := dot_cost (star (A i)) b
    rw [star_star, norm_star] at h
    exact h.trans (by gcongr; exact norm_le_pi_norm A i)
  calc _ ≤ _ := dot_cost _ _
       _ ≤ size * ‖b‖ * (size * ‖A‖ * ‖b‖) := by gcongr
       _ = size ^2 * ‖A‖ * ‖b‖^2 := by ring
       _ ≤ _ := by gcongr; exact charge_le b

theorem charge_nonneg (b : Arr I) : 0 ≤ chargeSq b :=
  (sq_nonneg _).trans (charge_le b)

theorem gap_cost {b c : Arr I} {z : ℂ} {A δ : ℝ} (hz : ‖z‖ ≤ A) (d : 0 < δ) :
    ‖z • (star b ⬝ᵥ c)‖ ≤ δ * chargeSq b + (size * A)^2 / δ * ‖c‖^2 := by
  have ha : 0 ≤ A := (norm_nonneg _).trans hz
  calc
    _ = ‖z‖ * _ := norm_smul ..
    _ ≤ A * (size * ‖b‖ * ‖c‖) := mul_le_mul hz (dot_cost ..) (norm_nonneg _) ha
    _ ≤ δ * ‖b‖ ^ 2 + (size*A)^2 / δ * ‖c‖^2 := by
      apply le_of_mul_le_mul_left _ d
      rw [mul_add, ← mul_assoc δ (_ / δ), mul_div_cancel₀ _ d.ne']
      nlinarith only [sq_nonneg (δ * ‖b‖ - size * A * ‖c‖),
        sq_nonneg (δ * ‖b‖), sq_nonneg (size * A * ‖c‖)]
    _ ≤ _ := by gcongr; exact charge_le b

theorem error_cost {z : ℂ} {A δ r L : ℝ} {X T : Matrix I I ℂ}
    (hz : ‖z‖ ≤ A) (d : 0 < δ) (p : 0 ≤ r) (e : ‖X - r • z • T‖ ≤ L * r)
    (b : Arr I) :
    ‖star b ⬝ᵥ (X *ᵥ b) - r • z • (chargeSq b : ℂ)‖ ≤
      r * (size ^2 * L + δ) * chargeSq b + r * ((size * A)^2 / δ) * ‖T *ᵥ b - b‖^2 := by
  rw [← charge_dot]
  let c := T *ᵥ b - b
  have eq : star b ⬝ᵥ (X *ᵥ b) - r • z • (star b ⬝ᵥ b) =
      star b ⬝ᵥ ((X - r • z • T) *ᵥ b) + r • z • (star b ⬝ᵥ c) := by
    simp only [c, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_sub,
      sub_add_sub_cancel]
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_of_nonneg p]
  calc _ ≤ size ^2 * (L * r) * chargeSq b +
            r * (δ * chargeSq b + (size * A)^2 / δ * ‖c‖^2) :=
            add_le_add ((sandwich_cost ..).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (sq_nonneg _))
                (charge_nonneg _))) (mul_le_mul_of_nonneg_left (gap_cost hz d) p)
       _ = _ := by dsimp [c]; ring

end

/-! ### Packet bound

Now use a fixed sensor. Here `a` is the choice of pole. From a single
pairing summand (`fleck`) we want to extract a scalar density summand
(`cash`) testing the sensor at the direction label. The test is localized
to the pole in question by `shadow`.
-/

def islet (a : Bool) := side a 1

def shadow (a : Bool) (x : S3) : ℝ :=
  max 0 (min 1 (2 - 2000 * dist x (islet a)))

theorem shadow_nonneg (a : Bool) (x : S3) : 0 ≤ shadow a x := le_max_left _ _

theorem shadow_one (a : Bool) (x : S3) : shadow a x ≤ 1 := max_le zero_le_one (min_le_left ..)

def sample (a : Bool) (F : Test) (t : ℝ) : Probe :=
  fun z => shadow a z.1 • F t (tilt a z.2)

abbrev count := (Fintype.card WaveIx : ℝ)

variable [Request] [Design] [Scene]

section
variable [UIdx]

abbrev glassSize := N ^ eps

abbrev climb := N ^ (1/(c 5.53:ℝ))

def slope (a : Bool) (t : ℝ) (x : S3) (n : S2) :=
  count ^ 2 * (climb * dist x (seat a t n)) + N⁻¹

def penalty (a : Bool) (t : ℝ) : Probe :=
  fun z => ↑(shadow a z.1 * slope a t z.1 z.2)

def excess := (count * glassSize)^2 / N⁻¹

variable [Stage] [KitSym]

structure Focused (a : Bool) (F : Test) : Prop where
  sensor : Sensor F
  aligned (s) : Resolves a F s
  support (t : ℝ) (x : S3) : foil a F (t, x) ≠ 0 → shadow a x = 1

abbrev coat (p t : ℝ) (s : Sense) (x : S3) (ξ : V 3) :=
  cutMask p (vector s t x ξ)

abbrev pushed (p t : ℝ) (s) (x) (ξ) := coat p t s x ξ • actual t s ξ x

def fleck (B : Lens) (p q t : ℝ) (s) (x) (ξ) (v : Arr WaveIx) :=
  star (pushed p t s x ξ *ᵥ v) ⬝ᵥ (B (t, x) *ᵥ (pushed q t s x ξ *ᵥ v))

theorem fleck_eq (a : Bool) (F : Test) (p q t : ℝ) (s) (x) (ξ) (v : Arr WaveIx) :
    fleck (foil a F) p q t s x ξ v =
      (coat p t s x ξ * coat q t s x ξ) •
      (star v ⬝ᵥ (paint a F t s ξ x *ᵥ v)) := by
  unfold fleck pushed paint
  rw [smul_mulVec, smul_mulVec, star_smul, star_trivial, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_smul, ← mulVec_mulVec, ← mulVec_mulVec,
    star_mulVec, ← dotProduct_mulVec]

theorem dapple_fleck [RakeData] (B : Lens) (ψ : Wave) (p q t : ℝ) :
    dapple B ψ p q t =
      ∑ s, ∑ j, fleck B p q t s (xAt p t s j) (xiAt p t s j) (packet ψ p t s j) := by
  unfold dapple stripe plank Turn.waveSym Turn.baseSym carry cutSym
  simp only [smul_mul, Matrix.one_mul]
  rfl

def loss (s : Sense) (ξ : V 3) (v : Arr WaveIx) := ‖singleTT s ξ *ᵥ v - v‖ ^ 2
variable {a : Bool} {F : Test} (h : Focused a F)
include h

theorem fleck_scale (p q t : ℝ) (s) (x) (ξ) (v : Arr WaveIx) :
    fleck (foil a F) p q t s x ξ v - cash p q t s x ξ v (sample a F t) =
      (shadow a x * (coat p t s x ξ * coat q t s x ξ)) •
        (star v ⬝ᵥ (paint a F t s ξ x *ᵥ v) -
          (rad ξ / 2) • F t (tilt a (direction s ξ)) • (chargeSq v : ℂ)) := by
  rw [fleck_eq, smul_sub]
  congr 1
  · by_cases e : foil a F (t, x) = 0
    · simp [paint, e]
    rw [h.support _ _ e, one_mul]
  · unfold cash sample
    rw [show bandWeight p q s t x ξ = rad ξ / 2 * coat p t s x ξ * coat q t s x ξ from rfl]
    simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
    ring

/-- One packet. The penalty component involving the distance to the sheet
pays for replacing the matrix by a multiple of the projector. The constant
offset and the TT remainder are from Young's inequality. -/
theorem fleck_bound [CutAPI] (p q : ℝ) {t : ℝ} (ht : t ∈ strip) (s) (x) {ξ : V 3}
    (hne : ξ ≠ 0) (v : Arr WaveIx) :
    ‖fleck (foil a F) p q t s x ξ v - cash p q t s x ξ v (sample a F t)‖ ≤
      (cash p q t s x ξ v (penalty a t)).re +
        rad ξ / 2 * excess * loss s ξ v := by
  let n := direction s ξ
  let r := rad ξ / 2
  have r0 : 0 ≤ r := div_nonneg (rad_nonneg _) (by norm_num)
  have base := error_cost (L := climb * dist x (seat a t n)) (X := paint a F t s ξ x)
    (T := singleTT s ξ) (h.sensor.val t (tilt a n)) (inv_pos.mpr N_pos) r0
    ((h.aligned s t ht x ξ hne).trans_eq (mul_right_comm ..)) v
  let m (p : ℝ) := coat p t s x ξ
  let b := shadow a x * (m p * m q)
  have band (p) : m p ∈ Icc (0:ℝ) 1 := bumpBand_mem _
  have e := (band p).1
  have g := (band q).1
  have pos : 0 ≤ b := mul_nonneg (shadow_nonneg ..) (mul_nonneg e g)
  have bd : b ≤ 1 :=
    (mul_le_of_le_one_left (mul_nonneg e g) (shadow_one ..)).trans ((mul_le_of_le_one_left g (band p).2).trans (band q).2)
  rw [fleck_scale h, norm_smul, Real.norm_of_nonneg pos]
  apply (mul_le_mul_of_nonneg_left base pos).trans
  rw [mul_add]
  change b * (r * slope a t x n * chargeSq v) + b * (r * excess * loss s ξ v) ≤ _
  refine add_le_add ?_ (mul_le_of_le_one_left ?_ bd)
  · simp only [cash, penalty, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
    change (shadow a x * (m p * m q)) * _ ≤
      r * m p * m q * chargeSq v * (shadow a x * slope a t x n)
    exact le_of_eq (by ring)
  · have := N_pos
    unfold excess loss
    positivity

end

omit [Request] [Design] [Scene] in
theorem add_fees {I : Type} (s : Finset I) {x y z : I → ℂ} {e : I → ℝ}
    (h : ∀ i ∈ s, ‖x i - y i‖ ≤ (z i).re + e i) :
    ‖(∑ i ∈ s, x i) - ∑ i ∈ s, y i‖ ≤ (∑ i ∈ s, z i).re + ∑ i ∈ s, e i := by
  rw [← Finset.sum_sub_distrib, Complex.re_sum, ← Finset.sum_add_distrib]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum h)

abbrev yard (a : Bool) : LocalScale := ⟨(0, islet a), 1⟩

variable [RakeData]

section
variable [UIdx]

def specks (ψ : Wave) (p t : ℝ) (s : Sense) :=
  ∑ j, loss s (xiAt p t s j) (packet ψ p t s j)

def noise (ψ : Wave) (p t : ℝ) :=
  2^46 * p * excess * ∑ s, specks ψ p t s

def crackle (ψ : Wave) (t : ℝ) :=
  ∑ pq ∈ pairs, noise ψ pq.1 t

variable [Stage] [KitSym] [CutAPI] [BaseAPI] [TimeAPI]

theorem hue_gap {a : Bool} {F : Test} (h : Focused a F) {ψ : Wave}
    (hs : Sliceable ψ) (he : cbar ψ = ψ)
    (labels : ∀ p ∈ hardSet, GoodLabels p 1 0 (rake p 1 0))
    (sh : Short) {t : ℝ} (ht : t ∈ strip) :
    ‖hueSum (foil a F) ψ t - density (yard a) topFreq ψ ψ t (sample a F t)‖ ≤
      (density (yard a) topFreq ψ ψ t (penalty a t)).re + crackle ψ t := by
  unfold hueSum Null.density crackle LocalScale.frame yard
  refine add_fees _ fun pq hp => ?_
  have l := labels pq.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  simp only [dapple_fleck, cash_density hs he l.toStructured, noise, specks, Finset.mul_sum]
  refine add_fees _ fun s _ => add_fees _ fun j _ => ?_
  apply (fleck_bound h _ _ ht _ _ (l.freq_ne _ _ _) _).trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ?_)
    (sq_nonneg _))
  · have hi := (l.cov_band (dTime_sub (sh.slot ht)) s j).2
    exact (half_le_self (rad_nonneg _)).trans ((l.cov_cmp t s j).1.trans hi)
  · have := N_pos; unfold excess; positivity

end

section
variable [Kit] [Pace] [Span] [Stage] [KitSym] [exp : ExposeAPI] [sp : Sparse]
  {a : Hy ℝ} {x : Hy RunField} {ψ : Hy Wave} (d : Beam ψ x a)
include d sp exp

theorem specks_bound {p : Hy ℝ} (hp : Hard p) {t : Hy ℝ} (ht : Ev (t ∈ slot)) (s) :
    specks ψ p t s ≲[faint] a ^ 2 / p := by
  have ss : √(specks (wavePart x) p t s) ≲[faint] 1 / √(p * 1) :=
    ExposeAPI.tt_err d.test.modest hp.scale (ht.mono fun v => dTime_sub v) s
  have nn : Ev (0 ≤ specks (wavePart x) p t s) :=
    .of_forall (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have eq : Ev (specks ψ p t s = a ^ 2 * specks (wavePart x) p t s) := by
    filter_upwards [d.link] with _ h
    simp only [h, specks, loss, packet, raw_smul, Pi.smul_apply, mulVec_smul, ← smul_sub, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  price [eq, ss, nn, hp.one]

theorem noise_bound {p : Hy ℝ} (hp : Hard p) {t : Hy ℝ} (ht : Ev (t ∈ slot)) :
    noise ψ p t ≲[faint] edge := by
  have s : (∑ i, specks ψ p t i) ≲[faint] a ^ 2 / p := by
    simp only [show (Finset.univ : Finset Sense) = {.pos, .neg} by decide,
      Finset.sum_pair (by decide : Sense.pos ≠ .neg)]
    exact .add (specks_bound d hp ht _) (specks_bound d hp ht _)
  unfold noise excess glassSize
  price [s, d.price, hp.one]

theorem crackle_bound [DyadAPI] [CutAPI] {t : Hy ℝ} (ht : Ev (t ∈ slot)) :
    crackle ψ t ≲[faint] edge := by
  unfold crackle
  exact .trans (GRel.hsum_const (r := edge) (fun _ hp => noise_bound d (hard_pair hp).1 ht))
    (by price [pairs_few])

end

section

omit [RakeData]
variable [Stage]

theorem focused [Sparse] [KitSym] [StageCost] [KitSymOK] [Screen.API]
    [MirrorOK] [ReflectionAPI] (b : Ev HueBoard)
    (a : Bool) {F : Hy Test} (s : Ev (Sensor F)) :
    Ev (Focused a F) := by
  have k : Ev (∀ (y : S3), S3.chi y ∈ band → dist y 1 < 0.0004) := by
    apply ev_forall.mpr; intro y; apply ev_imp.mpr; intro hy
    exact band_north hy (Metric.ball_mem_nhds _ (by norm_num))
  filter_upwards [s, resolves b a s, k] with _ v l k
  refine ⟨v, l, fun t x h => ?_⟩
  have w : dist x (islet a) < 0.0004 := by
    rw [islet, ← side_side a x, side_dist]
    exact k _ (foil_supp v h).2
  refine (shadow_one ..).antisymm (le_max_of_le_right (le_min le_rfl ?_))
  linarith only [w]

end

variable [Stage] [KitSym] [Dial] [Fleet] [Strip.Seed] [Voyage] [Shot]

/-- Information needed from the demodulation step, for a single reading. -/
structure Prism (a : Bool) (F : Hy Test) (ψ : Hy Wave) : Prop where
  sensor : Ev (Sensor F)
  int : Ev (IntegrableOn (hueSum (foil a F) ψ) slot)
  read : Toll edge (m • dial F) (∫ t in slot, hueSum (foil a F) ψ t)
  gap : Ev (∀ t ∈ strip,
    ‖hueSum (foil a F) ψ t -
      density (yard a) topFreq ψ ψ t (sample a F t)‖ ≤
      (density (yard a) topFreq ψ ψ t (penalty a t)).re + crackle ψ t)
  cost (t : Hy ℝ) (ht : Ev (t ∈ slot)) : crackle ψ t ≲[faint] edge

section

omit [Stage] [KitSym] [Dial] [Fleet] [Strip.Seed] [Voyage] [Shot]

theorem labels_ev [Stage] [Sparse] [CutAPI] [LabelAPI] :
    Ev (∀ p ∈ hardSet, GoodLabels p 1 0 (rake p 1 0)) := by
  apply ev_forall.mpr; intro p; apply ev_imp.mpr; intro hp
  exact LabelAPI.labels (hard hp).scale _

omit [RakeData]
variable [Kit] [Pace] [Span]

abbrev fromWave (A : ℝ) (ψ : Wave) := A⁻¹ • wavePart† ψ

theorem Beam.sliceable [TimeAPI] {A : Hy ℝ} {ψ : Hy Wave} {x : Hy RunField}
    (d : Beam ψ x A) : Ev (Sliceable ψ) := by
  filter_upwards [d.link, d.test.drawable] with _ e h
  rw [e]
  exact sliceable_of_one (full.zero ▸ (h.1.wmono (full.mono zero_le_one)).rsmul _)

theorem from_wave [RunAPI] {A : Hy ℝ} {ψ : Hy Wave}
    (d : Forward A (fromWave A ψ)) (pos : Ev (0 < A)) :
    Beam ψ (fromWave A ψ) A ∧ Ev (injectU ψ = stage A (fromWave A ψ)) := by
  have r : Ev (ψ = A • wavePart (fromWave A ψ)) := by
    filter_upwards [pos] with _ hp
    rw [fromWave, LinearMap.map_smul_of_tower, smul_inv_smul₀ hp.ne', wavePart,
      sumLeft_sumLeft]
  refine ⟨⟨d, r⟩, ?_⟩
  filter_upwards [r, inject_formula d.test.motif.conorm] with _ e q
  have z : ellPart (fromWave A ψ) = 0 := by
    rw [fromWave, LinearMap.map_smul_of_tower, ellPart, wavePart, sumRight_sumLeft, smul_zero]
  change _ = A • injectPair _
  rw [q, z, map_zero, add_zero, ← LinearMap.map_smul_of_tower, ← e]

end

theorem prism [Kit] [Pace] [Span] [GoodSpan] [Sparse] [BaseAPI] [TimeAPI] [RunAPI]
    [LabelAPI] [CutAPI] [BandsAPI] [DyadAPI] [BreachAPI] [SlotAPI] [ExposeAPI] [DemodAPI]
    [StageCost] [KitSymOK] [Screen.API] [ReflectionAPI] [MirrorOK]
    (g : Gloss) (b : Ev HueBoard) {A : Hy ℝ} {ψ : Hy Wave}
    (d : Forward A (fromWave A ψ)) (pos : Ev (0 < A)) (clear : Clear ψ)
    (real : Ev (cbar ψ = ψ)) (a : Bool) {F : Hy Test} (s : Ev (Sensor F)) :
    Prism a F ψ := by
  obtain ⟨c, h⟩ := from_wave d pos
  obtain ⟨v, on, err⟩ := clear
  obtain ⟨i, r⟩ := display c (pane_ok a s) (v := v)
    (err.congr (h.mono fun e => by rw [e]))
  refine ⟨s, i, (Toll.eq (physical g a s on)).symm.trans r, ?_, fun _ ht => crackle_bound c ht⟩
  filter_upwards [focused b a s, c.sliceable, real, labels_ev, short] with _ f w e l sh
  exact fun _ ht => hue_gap f w e l sh ht

end Spec

/-!
## Comparing the packet reading to the ray model

This is the rest of the measured comparison.

* Test the ray law with the intended scalar sample.
* Test it also with a penalty, a multiple of distance to the marked sheet
  (plus a constant offset). The packet error from `Prism` is bounded by
  the density against the penalty plus a small remainder.
* The tests are accurate right down to individual rays on the strip.
* Integrate in time.

With the low-frequency comparisons and the calibration this supplies the
protocol of ADS Y on full durations.
-/

open WGeo

theorem polar_lip (t : ℝ) (n m : S2) :
    dist (S3.polar t n) (S3.polar t m) ≤ dist n m := by
  have b : ‖Real.sin t • n.1 - Real.sin t • m.1‖ ≤ dist n m := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  rw [pi_norm_le_iff_of_nonneg dist_nonneg] at b
  rw [Subtype.dist_eq, dist_eq_norm, pi_norm_le_iff_of_nonneg dist_nonneg]
  intro i
  fin_cases i
  · exact b 0
  · exact b 1
  · exact b 2
  · change ‖Real.cos t - Real.cos t‖ ≤ _
    rw [sub_self, norm_zero]; exact dist_nonneg

theorem seat_lip (a : Bool) (t : ℝ) (n m : S2) :
    dist (seat a t n) (seat a t m) ≤ dist n m := by
  rw [seat, seat, side_dist]
  exact (polar_lip ..).trans_eq (tilt_dist ..)

theorem seat_close (a : Bool) (t : ℝ) (n : S2) : dist (seat a t n) (islet a) ≤ |t| := by
  rw [seat, islet, side_dist, S3.polar_exp]
  simpa only [S3.stepQ, mul_one, phase_unit] using
    S3.dist_stepQ_base 1 (tilt a n).1 t

theorem shadow_lip (a : Bool) (x y : S3) :
    |shadow a x - shadow a y| ≤ 2000 * dist x y := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]; positivity
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]; positivity
  rw [sub_sub_sub_cancel_left, abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2000)]
  gcongr
  exact abs_dist_sub_le ..

theorem shadow_support {a : Bool} {x : S3} (h : shadow a x ≠ 0) :
    dist x (islet a) ≤ 0.001 := by
  have u := lt_of_le_of_ne (shadow_nonneg ..) (Ne.symm h)
  have pos := (lt_max_iff.mp u).resolve_left (lt_irrefl _)
  have w := (lt_min_iff.mp pos).2
  linarith only [w]

theorem islet_south : islet true = -1 := by simp [islet, side, S3.mirror]

theorem at_seat (a : Bool) (t : ℝ) (n : S2) :
    S3.polar t n * Optic.pole a = seat a t n := by
  cases a with
  | false => exact mul_one _
  | true =>
    rw [seat_south]
    calc
      _ = -(S3.polar t n * 1) := Subtype.ext (mulQ_neg ..)
      _ = _ := by rw [mul_one]

theorem across {a b : Bool} (h : a ≠ b) : 1 ≤ dist (islet a) (islet b) := by
  have d : 1 ≤ dist (islet false) (islet true) := by
    rw [islet_south, Subtype.dist_eq, dist_eq_norm]
    apply le_trans _ (norm_le_pi_norm _ 3)
    change 1 ≤ ‖(1:ℝ) - -1‖
    norm_num
  cases a <;> cases b
  · exact (h rfl).elim
  · exact d
  · exact d.trans_eq (dist_comm ..)
  · exact (h rfl).elim

theorem yard_width (a : Bool) : Leak.width (yard a).c = 0 := by
  cases a
  · simp [Leak.width, islet, side, S3.xyz_one]
  · simp [Leak.width, islet_south]
    funext i; fin_cases i <;> exact neg_zero

theorem dist_two (x y : S3) : dist x y ≤ 2 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  have unit (x : S3) : ‖x.1‖ ≤ 1 :=
    (norm_le_rad _).trans_eq (rad_eq_one.mpr x.2)
  exact (norm_sub_le ..).trans ((add_le_add (unit _) (unit _)).trans (by norm_num))

/-! ### Normalized tests -/

structure Sight (a : Bool) (A : Probe) (L : ℝ) : Prop where
  support (z : Directions) : A z ≠ 0 → dist z.1 (islet a) ≤ 0.001
  size (z) : ‖A z‖ ≤ L
  lip (z w) : ‖A z - A w‖ ≤ L * (dist z.1 w.1 + dist z.2 w.2)

theorem Sight.test {a : Bool} {A : Probe} {L : ℝ} (h : Sight a A L) (p : 0 < L) :
    Null.Test (yard a) (L⁻¹ • A) where
  supp z hz := by
    simp only [mul_one]
    exact h.support z fun e => hz (by rw [Pi.smul_apply, e, smul_zero])
  bound z := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ p, mul_one]
    exact h.size z
  lip z w := by
    rw [Pi.smul_apply, Pi.smul_apply, ←smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ p, yard, div_one]
    exact h.lip z w

theorem Sight.of_shadow (a : Bool) (f : Probe) {k L : ℝ}
    (grow : 2001 * k ≤ L) (size : ∀ z, ‖f z‖ ≤ k)
    (lip : ∀ z w, ‖f z - f w‖ ≤ k * (dist z.1 w.1 + dist z.2 w.2)) :
    Sight a (fun z => shadow a z.1 • f z) L where
  support z hz := shadow_support fun h => hz (by rw [h, zero_smul])
  size z := by
    rw [norm_smul, Real.norm_of_nonneg (shadow_nonneg ..)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (shadow_one ..)).trans
      ((size z).trans (by linarith only [grow, size z, norm_nonneg (f z)]))
  lip z w := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (shadow a z.1 • f w) _).trans ?_
    rw [←smul_sub, ← sub_smul, norm_smul, norm_smul, Real.norm_of_nonneg (shadow_nonneg ..),
      Real.norm_eq_abs]
    let d := dist z.1 w.1 + dist z.2 w.2
    have dd : 0 ≤ d := by unfold d; positivity
    calc
      _ ≤ k * d + (2000 * d) * k := add_le_add
        ((mul_le_of_le_one_left (norm_nonneg _) (shadow_one ..)).trans (lip z w))
        (mul_le_mul ((shadow_lip ..).trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right dist_nonneg) (by norm_num))) (size w)
          (norm_nonneg _) (by positivity))
      _ = (2001*k) * d := by ring
      _ ≤ L * d := mul_le_mul_of_nonneg_right grow dd

variable [Request] [Design] [Scene]

abbrev ceiling [UIdx] := N ^ (1/(c 5.52 : ℝ))
attribute [local price_def] ceiling climb glassSize edge topFreq

theorem sample_sight [Sparse] (a : Bool) {F : Hy Test} (s : Ev (Sensor F)) (t : Hy ℝ) :
    Ev (Sight a (sample a F t) ceiling) := by
  let k : Hy ℝ := N ^ (1/(c 5.55 : ℝ))
  have b : Ev (N^eps ≤ k ∧ 2001 * k ≤ ceiling) := by
    exact ev_and.mpr ⟨by unfold k; price [], by unfold k; price []⟩
  filter_upwards [s, b] with _ s b
  refine Sight.of_shadow a (fun z => F t (tilt a z.2)) b.2
    (fun z => (s.val ..).trans b.1) ?_
  intro z w
  apply (s.lip ..).trans
  rw [Prod.dist_eq, dist_self, tilt_dist, max_eq_right dist_nonneg]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dist_nonneg)
    (Real.rpow_nonneg N_pos.le _)

theorem penalty_sight [Sparse] (a : Bool) (t : Hy ℝ) :
    Ev (Sight a (penalty a t) ceiling) := by
  have b : Ev (2001 * (count ^ 2 * (climb * 2) + N⁻¹) ≤ ceiling) := by price []
  filter_upwards [b] with _ b
  have n := N_pos
  have c : 0 ≤ climb := by unfold climb; positivity
  have k := Sight.of_shadow a (fun z => ↑(slope a t z.1 z.2)) b
  rw [show penalty a t =
      fun z => shadow a z.1 • (slope a t z.1 z.2 : ℂ) by
    funext z
    rw [penalty, Complex.ofReal_mul, Complex.real_smul]]
  apply k
  · intro z
    rw [Complex.norm_real, slope, Real.norm_of_nonneg (by positivity)]
    gcongr; exact dist_two ..
  · intro z w
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, slope, slope,
      add_sub_add_right_eq_sub, ← mul_sub, ← mul_sub, ← mul_assoc, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ count ^ 2 * climb)]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · apply le_add_of_le_of_nonneg _ (by positivity)
      gcongr
      exact le_mul_of_one_le_right c (by norm_num)
    · let x := seat a t z.2
      let y := seat a t w.2
      refine (abs_sub_le _ (dist w.1 x) _).trans (add_le_add (abs_dist_sub_le ..) ?_)
      change |dist w.1 x - dist w.1 y| ≤ _
      rw [dist_comm _ x, dist_comm _ y]
      exact (abs_dist_sub_le ..).trans (seat_lip ..)

def chair (a : Bool) (t : ℝ) (n : S2) : Directions := (seat a t n, n)

theorem Short.at_shadow [UIdx] (sh : Short) (a b : Bool) {t : ℝ} (ht : t ∈ strip) (n : S2) :
    shadow a (seat b t n) = if b = a then 1 else 0 := by
  have h := (seat_close b t n).trans_lt
    ((abs_of_pos (sh.pos ht)).trans_lt (sh.lt ht))
  split
  · subst b
    refine (shadow_one ..).antisymm (le_max_of_le_right (le_min le_rfl ?_))
    linarith only [h]
  · rename_i e
    by_contra ne
    have u := (across e).trans (dist_triangle _ (seat b t n) _)
    rw [dist_comm (islet b)] at u
    linarith only [shadow_support ne, u, h]

abbrev Note := Bool → S2 → ℂ

structure Intakes [UIdx] (a : Bool) (t : ℝ) (A : Probe) (f : Note) : Prop where
  sight : Sight a A ceiling
  touch (b : Bool) (n : S2) : ‖A (chair b t n) - f b n‖ ≤ N⁻¹

def lineNote (a : Bool) (F : Test) (t : ℝ) : Note :=
  fun b n => if b = a then F t (tilt a n) else 0

theorem sample_intakes [Sparse] (a : Bool) {F : Hy Test} (s : Ev (Sensor F)) {t : Hy ℝ}
    (ht : Ev (t ∈ strip)) :
    Ev (Intakes a t (sample a F t) (lineNote a F t)) := by
  filter_upwards [sample_sight a s t, short, ht] with _ w sh ht
  refine ⟨w, fun b n => ?_⟩
  simp only [sample, chair, lineNote, sh.at_shadow a b ht]
  split
  · rw [one_smul, sub_self, norm_zero]; exact (inv_nonneg.mpr N_pos.le)
  · rw [zero_smul, sub_self, norm_zero]; exact (inv_nonneg.mpr N_pos.le)

theorem penalty_intakes [Sparse] (a : Bool) {t : Hy ℝ} (ht : Ev (t ∈ strip)) :
    Ev (Intakes a t (penalty a t) 0) := by
  filter_upwards [penalty_sight a t, short, ht] with _ w sh ht
  refine ⟨w, fun b n => ?_⟩
  simp only [penalty, chair, sh.at_shadow a b ht, Pi.zero_apply, sub_zero, Complex.norm_real]
  split
  · subst b
    rw [one_mul, slope, dist_self, mul_zero, mul_zero, zero_add, Real.norm_of_nonneg (inv_nonneg.mpr N_pos.le)]
  · rw [zero_mul, norm_zero]; exact (inv_nonneg.mpr N_pos.le)

/-! ### Testing the ray law -/

section
variable [Stage] [RakeData]

theorem density_rescale [UIdx] (a : Bool) (ψ : Wave) (t : ℝ) (r : ℝ) (A : Probe) :
    density (yard a) topFreq ψ ψ t (r • A) = r • density (yard a) topFreq ψ ψ t A := by
  simp only [Null.density, densityPair, Finset.smul_sum, Pi.smul_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    simp only [Complex.real_smul]; ring

omit [Stage] [RakeData] [Request] [Design] [Scene] in
theorem scale_cast (r : ℝ) (e : Era) (f : Flash → ℂ) :
    r • castList e f = castList e (fun z => r • f z) := by
  induction e with
  | nil => simp [castList]
  | cons z e ih =>
    rw [castList, List.map_cons, List.sum_cons, smul_add]
    exact congrArg _ ih

omit [Stage] [RakeData] in
theorem model_rescale [UIdx] (e : Era) (t : ℝ) (r : ℝ) (A : Probe) :
    Era.model e 0 t (r • A) = r • Era.model e 0 t A := by
  unfold Era.model
  rw [smul_comm r]
  congr 1
  change castList e (fun _ => _) = r • castList e (fun _ => _)
  rw [scale_cast]
  exact cast_congr fun _ _ => by rw [Pi.smul_apply, smul_comm]

variable [Pace] [Span] [sp : Sparse] (p : Ev (P (mark 0) = topFreq))
include sp p

omit [Stage] [RakeData] in
theorem yard_visit (a : Bool) : Visit 0 (yard a) where
  radius := .of_forall ⟨one_pos, le_rfl⟩
  halo := by
    simp only [mark_zero, arc_self]
    price []
  low := by
    simp only [one_mul]
    price [p]
  place := .of_forall (by intro; rw [yard_width]; norm_num [yard])

theorem ray_law {era : Hy Era} {ψ : Hy Wave} (law : EraLaw 0 ψ era) (a : Bool)
    {t : Hy ℝ} (ht : Ev (t ∈ slot))
    {A : Hy Probe} (sight : Ev (Sight a A ceiling)) :
    Toll edge (density (yard a) topFreq ψ ψ t A) (Era.model era 0 t A) := by
  have cp : Ev (0 < ceiling) := by price []
  have k := law (yard a) (yard_visit p a) topFreq (by price []) (by price [p]) t ht
    (ceiling⁻¹ • A) ((sight.and cp).mono fun v => v.1.test v.2)
  simp only [density_rescale, model_rescale, ← smul_sub, norm_smul, Real.norm_eq_abs] at k
  unfold Toll
  price [k]

end

/-- Wide is essentially one near zero. -/
theorem wide_center [Sparse] [GalaxyAPI] [BrightSky] {t : Hy ℝ} (ht : Ev (t ∈ slot)) :
    WideFn 0 t ^ 2 - 1 ≲[faint] N ^ (-2 : ℝ) := by
  have e : Ev (arc t (mark 0) ≤ d⁻¹ / 2) := by
    have k : Ev (0.001 * 1 ≤ d⁻¹ / 2) := by price []
    filter_upwards [ht, k] with _ h k
    change |t-0| ≤ _ at h
    simpa [mark_zero, arc, slot_fold (by exact h : t ∈ slot)] using h.trans k
  have u := WideFn_center 0 e
  simp only [iteratedDeriv_zero, Pi.sub_apply, Pi.one_apply] at u
  have l : 1 - WideFn 0 t ≲[faint] N ^ (-2 : ℝ) := by price [u, huge_m.same_poly]
  have z : WideFn 0 t ≲[faint] 1 := by
    have : 1 - (1 - WideFn 0 t) ≲[faint] 1 := .sub (by price []) (l.trans (by price []))
    simpa only [sub_sub_cancel] using this
  have w : 1 + WideFn 0 t ≲[faint] 1 := .add (by price []) z
  have e : Ev (WideFn 0 t ^ 2 - 1 = -(1 - WideFn 0 t)*(1 + WideFn 0 t)) :=
    .of_forall (by intro; ring)
  price [e, l, w]

variable [Yard] [Pace]

theorem ray_seat [Sparse] [YardOptics] :
    Ev (∀ (a : Bool) (n : S2), ∀ t ∈ strip, Optic.mark a n t = (seat a t n, n.1)) := by
  have j : Ev (|Yard.time 0| ≤ Yard.span) := by
    simp only [Yard.time, Int.cast_zero, zero_mul, abs_zero, Yard.span]
    price []
  filter_upwards [j, short, YardOptics.circ.returns] with _ j sh r
  intro a n t ht
  have w : |t| ≤ 1 / 5 := by
    rw [abs_of_pos (sh.pos ht)]
    exact (sh.lt ht).le.trans (by norm_num)
  have k := r.gauss j (Optic.pole a) (by cases a <;> simp [Optic.pole]) t w n
  rw [← at_seat]
  simpa [Yard.time, Optic.mark] using k

theorem beacon [Sparse] [YardOptics] : Beacon := by
  filter_upwards [YardOptics.circ.close.good, ray_seat] with _ g s
  exact ⟨g, fun _ _ _ h => by rw [s _ _ _ h]; exact phase_unit _⟩

/-- Scripted instantaneous model output. -/
def now (s : Script) (era : Era) (t : ℝ) (f : Note) :=
  castList era fun z => z.energy t • f (s.pole z) (s.dir z)

namespace Plays

variable [sp : Sparse] [tim : Timing] [opt : Optic.Geometry] [yardG : YardOptics]
  {era : Hy Era} {s : Hy Script} (p : Plays era s) {t : Hy ℝ} (ht : Ev (t ∈ strip))
include sp tim opt yardG p ht

attribute [local price_def] Optic.A Optic.nu Optic.tau

theorem place {z : Hy Flash} (hz : Ev (z ∈ era)) :
    Ev (dist (z.path t).1 (seat (s.pole z) t (s.dir z)) +
      dist (z.path t).2 (s.dir z) ≤ N ^ (-2 : ℝ)) := by
  have e : Ev (Optic.nu * Optic.A + 2 * (Optic.nu * Optic.A) ≤ N ^ (-2 : ℝ)) := by price []
  filter_upwards [p.tag, hz, Optic.Geometry.bounds, ray_seat, season, ht, e] with _ k hz g b sh ht e
  rw [(k z hz).path]
  have j := g.off_mark (s.pole z) (phase_unit (s.dir z)) (sh.day (sh.strip_sun ht))
  rw [b _ _ _ ht] at j
  apply le_trans (add_le_add _ _) e
  · exact (norm_le_rad _).trans j.1
  · have r := angle_chord (s.dir z).1 (Optic.off (s.pole z) (s.dir z) t).2
    have w : sph.toSph (s.dir z).1 = s.dir z := sph.toSph_incl _
    rw [w, phase_unit, one_mul, dist_comm, ← rad_neg, neg_sub] at r
    exact r.trans (mul_le_mul_of_nonneg_left j.2 (by norm_num))

variable [g : GalaxyAPI] [sky : BrightSky] {a : Bool} {f : Hy Note} {A : Hy Probe}
  (w : Ev (Intakes a t A f))
include g sky w

theorem valued {z : Hy Flash} (hz : Ev (z ∈ era)) :
    Toll N⁻¹ (WideFn 0 t ^ 2 • A (z.path t)) (f (s.pole z) (s.dir z)) := by
  have slot : Ev (t ∈ slot) := (short.and ht).mono fun v => v.1.slot v.2
  refine Toll.trans (y := A (z.path t)) ?_ ?_
  · have h := w.mono fun v => v.sight.size (z.path t)
    have u := Toll.smult (A (z.path t)) (WideFn 0 t ^ 2) 1
    simp only [one_smul] at u
    exact u.mono (by price [wide_center slot, h])
  · refine Toll.trans (y := A (chair (s.pole z) t (s.dir z))) ?_ ?_
    · have e : Ev (ceiling * N ^ (-2 : ℝ) ≤ N⁻¹) := by price []
      unfold Toll
      refine .of_le (.of_forall (norm_nonneg _)) ?_
      filter_upwards [w, p.place ht hz, e] with _ w k e
      exact (w.sight.lip ..).trans ((mul_le_mul_of_nonneg_left k
        (Real.rpow_nonneg N_pos.le _)).trans e)
    · exact Budget.Bound.of_le (.of_forall (norm_nonneg _)) (w.mono fun v => v.touch ..)

theorem act :
    Toll edge (Era.model era 0 t A) (m • now s era t f) := by
  let y : Hy (Flash → ℂ) := fun z => z.energy t • (WideFn 0 t ^ 2 • A (z.path t))
  have k : Ev (Era.model era 0 t A = m • castList era y) := by
    filter_upwards [short, ht] with _ sh h
    rw [Era.model, slot_fold (sh.slot h), mul_smul]
    change _ • (_ • castList era _) = _
    rw [scale_cast]
    exact congrArg _ (cast_congr (fun _ _ => smul_comm ..))
  apply (Toll.eq k).trans
  have c : Toll (N⁻¹ * era.cost) (castList era y) (now s era t f) := by
    apply Toll.castList_bound
    intro z hz
    have e : z.energy t ≲[faint] z.cost :=
      Tone.sun_val (p.tone hz) _ ((season.and ht).mono fun v => v.1.strip_sun v.2)
    exact ((p.valued ht w hz).smul (z.energy t)).mono (by price [e])
  exact (c.smul m).mono (by price [p.cheap.cost])

theorem test [Stage] [Span] [RakeData] (top : Ev (P (mark 0) = topFreq)) {ψ : Hy Wave}
    (law : EraLaw 0 ψ era) :
    Toll edge (density (yard a) topFreq ψ ψ t A) (m • now s era t f) :=
  (ray_law top law a ((short.and ht).mono fun v => v.1.slot v.2)
    (w.mono fun v => v.sight)).trans (p.act ht w)

end Plays

/-! ### Integrating -/

section

omit [Request] [Design] [Scene] [Yard] [Pace]

theorem now_zero (s : Script) (era : Era) (t : ℝ) : now s era t 0 = 0 := by
  simp only [now, Pi.zero_apply, smul_zero, cast_zero]

def heard (s : Script) (a : Bool) (F : Test) (t : ℝ) (z : Flash) :=
  if s.pole z = a then z.energy t • F t (s.angle z) else 0

theorem line_now (s : Script) (era : Era) (a : Bool) (F : Test) (t : ℝ) :
    now s era t (lineNote a F t) = castList era (heard s a F t) := by
  refine cast_congr fun z _ => ?_
  rw [heard, lineNote, Script.dir]
  split
  · subst a; rw [tilt_tilt]
  · rw [smul_zero]

theorem cast_integral (e : Era) (h : ℝ → Flash → ℂ)
    (hi : ∀ z ∈ e, Integrable (fun t => h t z) volume) :
    Integrable (fun t => castList e (h t)) volume ∧
    (∫ t, castList e (h t)) = castList e (fun z => ∫ t, h t z) := by
  induction e with
  | nil => simp [castList]
  | cons z e ih =>
    have g := hi z List.mem_cons_self
    have f := ih (fun y hy => hi y (List.mem_cons_of_mem z hy))
    rw [show (fun t => castList (z :: e) (h t)) =
        fun t => h t z + castList e (h t) by simp only [castList, List.map_cons, List.sum_cons]]
    exact ⟨g.add f.1, by rw [integral_add g f.1, f.2]; simp [castList]⟩

end

section
variable [UIdx]

omit [Pace]

def targetLine (s : Script) (era : Era) (a : Bool) (F : Test) (t : ℝ) :=
  m • now s era t (lineNote a F t)

omit [Yard] in
theorem target_out (s : Script) (era : Era) (a : Bool) {F : Test} (f : Sensor F)
    {t : ℝ} (ht : t ∉ strip) : targetLine s era a F t = 0 := by
  have : lineNote a F t = 0 := by
    funext b n
    rw [lineNote, Pi.zero_apply, Pi.zero_apply]
    split
    · exact not_ne_iff.mp fun h => ht (f.supp _ _ h)
    · rfl
  rw [targetLine, this, now_zero, smul_zero]

theorem target_integral (sh : Short) (s : Script) (era : Era)
    (g : ∀ z ∈ era, Flash.Good z (Ray.flow Yard.dome)) (a : Bool) {F : Test} (f : Sensor F) :
    IntegrableOn (targetLine s era a F) slot ∧
    ∫ t in slot, targetLine s era a F t = m • s.sum era a F := by
  have i (z) (hz : z ∈ era) : Integrable (fun t => heard s a F t z) volume := by
    by_cases e : s.pole z = a
    · simp only [heard, ite_eq_left e]
      have c : Continuous (fun t => F t (s.angle z)) :=
        f.cont.comp (continuous_id.prodMk continuous_const)
      apply ((g z hz).smooth.continuous.smul c).integrable_of_hasCompactSupport
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_dTime 1 0)
      exact fun t h => sh.slot (f.supp t (s.angle z) fun k => h (by simp [k]))
    · simp [heard, e]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ ht =>
    target_out s era a f (fun k => ht (sh.slot k)))]
  unfold targetLine
  simp only [line_now]
  have j := cast_integral era _ i
  refine ⟨(j.1.smul m).integrableOn, ?_⟩
  rw [integral_smul, j.2]
  refine congrArg _ (cast_congr fun z _ => ?_)
  by_cases e : s.pole z = a <;> simp [e, heard, hear]

omit [Yard] in
theorem hue_out [Stage] [KitSym] [RakeData] (a : Bool) {F : Test} (f : Sensor F) (ψ : Wave)
    {t : ℝ} (ht : t ∈ slot) (hne : t ∉ strip) :
    hueSum (foil a F) ψ t = 0 := by
  have e (x) : foil a F (t, x) = 0 := not_ne_iff.mp fun k => hne
    (by simpa [slot_fold ht] using (foil_supp f k).1)
  simp only [hueSum, dapple_fleck, fleck, e, zero_mulVec, dotProduct_zero, Finset.sum_const_zero]

end

variable [Stage] [KitSym] [RakeData] [Dial] [Fleet] [Strip.Seed] [Voyage] [Shot]

namespace Prism

variable [sp : Sparse] [Span] [tim : Timing] [opt : Optic.Geometry] [yardG : YardOptics]
  [g : GalaxyAPI] [sky : BrightSky] {era : Hy Era} {s : Hy Script} (p : Plays era s)
  (top : Ev (P (mark 0) = topFreq)) {ψ : Hy Wave} (law : EraLaw 0 ψ era)
  {a : Bool} {F : Hy Test} (v : Prism a F ψ)
include sp tim opt yardG g sky p top law v

theorem per_time (t : Hy ℝ) (ht : Ev (t ∈ slot)) :
    Toll edge (hueSum (foil a F) ψ t) (targetLine s era a F t) := by
  by_cases h : Ev (t ∈ strip)
  · refine Toll.trans ?_ (p.test h (sample_intakes a v.sensor h) top law)
    have c := (p.test h (penalty_intakes a h) top law).bound
    simp only [now_zero, smul_zero, sub_zero] at c
    refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
      (c.add (v.cost t ht))
    exact (v.gap.and h).mono fun k => (k.1 t k.2).trans
      (add_le_add (Complex.re_le_norm _) le_rfl)
  · apply Toll.eq
    filter_upwards [ht, ev_not.mpr h, v.sensor] with _ ht h s
    rw [target_out _ _ _ s h, hue_out _ s _ ht h]

theorem compare : Toll (N ^ (-0.2 * eps)) (dial F) (s.sum era a F) := by
  have j := (short.and (p.cheap.good.and v.sensor)).mono fun k =>
    target_integral k.1 s era k.2.1 a k.2.2
  have read : Toll edge (m • dial F) (m • s.sum era a F) := by
    refine v.read.trans (Toll.trans ?_ (.eq (j.mono And.right)))
    refine Budget.Bound.trans (.of_ev_eq ((v.int.and j).mono fun k =>
      congrArg norm (integral_sub k.1 k.2.1).symm)) ?_
    exact .norm_setIntegral (.of_forall (isCompact_dTime ..).measure_lt_top) fun t ht =>
      (Budget.Bound.const _).mul_left (per_time p top law v t ht).bound
  have k := read.bound
  simp only [← smul_sub, norm_smul, Real.norm_eq_abs] at k
  unfold Toll
  price [k]

end Prism

/-! ## Protocol -/

omit [Voyage] [Shot]

attribute [local instance] indicator

theorem protocol
    [Sparse] [Primitive] [Wave.WStable.Paint] [Align.Arenas] [Launch.Flotilla]
    [Launch.Decks] [Seed.Soap] [Kit] [Mosaic] [Potentials] [RawKit] [TieSym]
    [StageCost] [StageOK] [Strip.Basic] [Strip.Ribbon] [LocalGeoAPI] [Screen.API]
    [Calibration] [Launch.DeckRef] [Seed.Foam] [ImageOK] [Ray.FlowTheory]
    [YardOK] [YardOptics] [Optic.Geometry] [Timing] [KitFlux] [KitSymOK]
    [ReflectionAPI] [MirrorOK] [Soft.Geo.Match] [BaseAPI] [TimeAPI] [GalaxyAPI]
    [BrightSky] [RunAPI] [LabelAPI] [CutAPI] [DyadAPI] [BandsAPI]
    [SlotAPI] [BreachAPI] [ExposeAPI] [DemodAPI] : Protocol where
  predict long _ _ _ pos ha test real law cheap frozen clear := by
    have h := GoodShot.course.mono And.left
    have g := Slice.gloss (source h)
    obtain ⟨s, p⟩ := play cheap frozen
    have e := full_top long
    have cmp := prism g hue_board ⟨test, ha.1, e⟩ pos clear real
    refine ⟨_, _, g.drip, g.spray, probe h g.lerp_int, ?_⟩
    exact fun hx => matches_low hx beacon g p (fun a _ v => Prism.compare p e law (cmp a v))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Plate.protocol

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate
