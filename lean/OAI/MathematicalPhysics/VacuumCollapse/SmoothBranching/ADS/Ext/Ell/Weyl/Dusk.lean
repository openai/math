module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Vane.Top
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Morn.EllWeylRawLit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Dawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.WeylBright
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllAFTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBEEZoom

/-!
# Completing the stationary end

Read the actual size of the perturbation (few derivatives) on a belt,
feed to `FarTheory` to propagate into the tail with conormal decay. This
also pays width zero on the overlap. Combine the real end normalization
and zoom circularization to supply the full `Iris` interface.

Compare ADS rattach, “Stationary coordinates and normalization”.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Dusk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra
open scoped ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter Topology
open scoped FastInstances.Normed

section
open scoped ZoomCalc.KGrow KArith

open ZoomCalc Harbor
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast Harbor.Gear

variable [Request] [Design] [ADS.Block]

lemma spin_reads : Reads spinRef holeSpin :=
  ((Reads.ofNat 3).sqrt.mul T.sZ_reads).div (.ofNat 2) two_ne_zero

lemma h_square : h ^ 2 ≐[thin] stepR (2*T.hVal) :=
  (T.hZ_reads.pow 2).exactPrice_iff.mp (by kgrow [])

lemma price_small {x : Hy ℝ} {p : ℝ} (d : 0 < p) (b : x ≲[thin] stepR p) :
    x ≺ 1 := by
  have s : x ≺[thin] stepR 0 := fun e =>
    stepR_thin_strict_iff.mpr d (e.trans b)
  simpa only [stepR_zero] using s.strict

lemma h_tiny : h ≺ 1 :=
  price_small (by eprice []) (T.hZ_reads.price_iff.mp (.mon _))

lemma spin_slice {f : K → Pot} {g : Hy (ℝ → FieldM)} {U S}
    (hf : ModelsOn (Function.uncurry f) (Function.uncurry g) S)
    (ht : TameZ (Function.uncurry g) S)
    (i : ∀ x ∈ U, (spinRef, x) ∈ S) :
    ModelsOn (f spinRef) (g holeSpin) U ∧ TameZ (g holeSpin) U := by
  have d : ∀ x ∈ U, DrawsAt (fun y => (spinRef, y)) (fun y => (holeSpin, y)) x :=
    fun _ _ => (DrawsAt.const spin_reads).pair .id
  have m := modelsOn_of_drawsAt d
  exact ⟨hf.comp m (fun _ => i _), ht.comp (tameZ_of_drawsAt d) m (fun _ => i _)⟩

def test (x : V 4) := Ax.srad x ∈ Set.Icc 3.65 4.4
def pin (x : V 4) := Ax.shiftT (-x 0) x

omit [Request] [Design] [ADS.Block] in
lemma test_pin {x} (hx : test x) : test (pin x) ∧ ‖pin x‖ ≤ 4.4 :=
  ⟨hx, by
    rw [pin, Ax.shiftT, norm_tx]
    exact max_le (by rw [add_neg_cancel, norm_zero]; norm_num)
      ((norm_le_rad _).trans hx.2)⟩

omit [Request] [Design] [ADS.Block] in
lemma pinned {f : FieldM} {x} (hx : test x)
    (hf : ∀ y ∈ belt, Ax.StationaryAt f y) (k : ℕ) :
    (ContDiffAt ℝ k f (pin x) → ContDiffAt ℝ k f x) ∧
    iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k f (pin x) := by
  have h : Ax.srad x ∈ Set.Ioo 2.35 5.05 :=
    ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans_lt (by norm_num)⟩
  have e : f =ᶠ[𝓝 x] (fun y => f (Ax.shiftT (-x 0) y)) :=
    (Ax.continuous_srad.continuousAt.eventually (isOpen_Ioo.mem_nhds h)).mono
      fun _ hy => (hf _ ⟨hy.1.le, hy.2.le⟩ _).symm
  refine ⟨fun d => (d.comp (f := Ax.shiftT (-x 0)) x (Ax.contDiff_shiftT _).contDiffAt).congr_of_eventuallyEq e,
    (e.iteratedFDeriv ℝ k).self_of_nhds.trans ?_⟩
  simp [pin, Ax.shiftT_eq_add_smul, iteratedFDeriv_comp_add_right]

variable [Morn]

abbrev band := outer 4.5

structure Morning (g : Hy FieldM) : Prop where
  draws : ModelsOn Morn.lit g band
  tame : TameZ g band

namespace Morning

variable [Gear] [Morn.Ready] {g : Hy FieldM}

lemma slice_kerr : ModelsOn kerr (Kerr.bl holeSpin) band ∧ TameZ (Kerr.bl holeSpin) band :=
  spin_slice KerrK.model_bl KerrK.tame_bl (fun _ hx => kerr_outer
    (by karith [Shoal.wide_lower (Shoal.outer_wide hx)]))

lemma models (m : Morning g) : ModelsOn (Morn.lit-kerr) (g-Kerr.bl holeSpin) band :=
  fun _ hx _ hr => (m.draws hx hr).sub (slice_kerr.1 hx hr)

lemma tame_sub (m : Morning g) : TameZ (g-Kerr.bl holeSpin) band :=
  m.tame.sub slice_kerr.2

lemma tests (m : Morning g)
    (ht : Ev (∀ x ∈ belt, Ax.StationaryAt (g-Kerr.bl holeSpin) x))
    {x : Hy (V 4)} (hx : Ev (test x)) :
    JetAt thin 3 (h^2) (g-Kerr.bl holeSpin) x := by
  have b : ‖pin x‖ ≲[thin] stepR 0 := by
    simp only [stepR_zero]
    exact thin.of_bound ((Bound.of_le (.of_forall (norm_nonneg _))
      (hx.mono fun h => (test_pin h).2)).trans (.const _))
  obtain ⟨a, r⟩ := (Moderate.of_thin b).exists_norm_value (A := KV 4)
  have v := AxK.model_srad (Set.mem_univ _) r
  have l : 3.65 ≤ AxK.srad a :=
    (readsScientific ..).le v (hx.mono fun h => (test_pin h).1.1)
  have u : AxK.srad a ≤ 4.4 :=
    v.le (readsScientific ..) (hx.mono fun h => (test_pin h).1.2)
  have i : a ∈ band := Shoal.outer_of_far (by karith [l]) (.inl (by karith [u]))
  have e : NearZ a band := ⟨_, Shoal.outer_cove.thick i⟩
  refine JetAt.of_iter ?_ ?_
  · filter_upwards [hx, ht, (m.tame_sub i r 3).1] with _ hx ht d
    exact (pinned hx ht 3).1 d
  intro j hj
  obtain ⟨k, hk, n⟩ := (Set.finite_Iic 3).isCompact.ultrafilter_le_nhds' (ultra.map @j) hj
  have he : Ev (j = k) := n (show {k} ∈ 𝓝 k by simp [nhds_discrete])
  have hr : k ≤ s 210 := le_trans hk (by eprice [])
  have b' := (m.models.price_iter_iff m.tame_sub e r).mpr
    (Morn.Ready.far a ⟨by karith [l], u⟩ k hr)
  refine (thin.of_bound (Bound.of_le (.of_forall (norm_nonneg _)) ?_)).trans
    (b'.trans h_square.2)
  filter_upwards [he, hx, ht] with _ he hx ht
  rw [he, (pinned hx ht k).2]

end Morning

/-- Synthesis: AF hypothesis and sharp price of the comparison to Kerr. -/
structure Day (g : Hy FieldM) (C : Hy ℝ) : Prop
    extends Morning g, FarData holeSpin C g where
  cost : C ≲[thin] h^2

lemma day_exists [Gear] [Morn.Ready] [Respond] [RawTheory] [Morn.RawLit]
    [Kerr.BLTheory] [FarTheory] : ∃ g C, Day g C := by
  obtain ⟨S, H, hs, md, tm⟩ := Morn.RawLit.sources
  let g : Hy FieldM := cr h holeSpin 0 S H
  have m : Morning g := ⟨md, tm⟩
  have hr : Ev (RawOK h) := by
    obtain ⟨u, p, s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp RawTheory.eventually_ok
    exact (h_tiny.lt_mul p).mono fun t => s ⟨h_pos, by simpa [abs_of_pos h_pos] using t⟩
  have ht : Ev (∀ x ∈ belt, Ax.StationaryAt (g-Kerr.bl holeSpin) x) := by
    filter_upwards [hr, hs] with _ hr hs x hx t
    rw [Pi.sub_apply, Pi.sub_apply, (Kerr.toric_bl _ _).time t]
    exact congrArg (· - _) (((hr.sol hs.safe).toric x hx).time t)
  obtain ⟨b, w, p, e⟩ := jetAt_uniform thin test (fun _ => 3) (fun _ => h^2)
    (fun _ => g - Kerr.bl holeSpin) (fun x => x) (fun _ => m.tests ht)
  let C : Hy ℝ := b * h^2
  have cost : C ≲[thin] h^2 := by
    simpa only [one_mul] using w.mul (Budget.Bound.refl (h^2))
  have pos : Ev (0 < C) := p.mono fun hp => mul_pos hp (pow_pos h_pos _)
  refine ⟨g, C, m, FarTheory.decay (.of_forall h_pos) h_tiny pos
    (price_small height_price_pos (cost.trans h_square.1)) hs ?_, cost⟩
  intro x hx
  refine ⟨(e.and hx).mono (fun t => (t.1 _ t.2).1), Budget.bound_base.mpr
    (Bound.of_le (.of_forall (jnorm_nonneg ..)) ?_)⟩
  filter_upwards [e, hx] with _ e hx
  simpa [abs_of_nonneg (sq_nonneg h)] using (e _ hx).2

lemma band_of {x} (hx : x ∈ outer 4.4) : x ∈ band :=
  Shoal.outer_mono (by karith) hx

open Vane

lemma Day.lit_hol [Gear] [Morn.Ready] {g C} (d : Day g C)
    (a : Space) (ha : a ∈ capeB) : Hol Morn.lit (disc 0 a) := by
  have e := capeB_cove.thick ha
  have i : disc 0 a ⊆ band := fun _ hx => band_of (capeB_outer (e hx))
  have hk : Hol kerr (disc 0 a) := kerr_hol (by karith [(capeB_bounds ha).1])
  suffices h : Hol (Morn.lit - kerr) (disc 0 a) by simpa using h.add hk
  apply (d.models.mono i).hol_of_rate (p := 2*T.hVal)
  intro z hz x hr n
  refine ⟨(d.tame_sub (i hz) hr n).1, ?_⟩
  have hx : Ev (3.8 ≤ Ax.srad x) :=
    ((readsScientific ..).ev_lt (AxK.model_srad (Set.mem_univ _) hr)
      (show 3.8 < AxK.srad z by karith [(capeB_bounds (e hz)).1])).mono fun h => h.le
  rw [mul_zero, sub_zero]
  refine (thin.of_bound ((d.decay x hx n).trans (.of_le ?_ ?_))).trans (d.cost.trans h_square.1)
  · filter_upwards [hx, d.pos] with _ _ hp
    exact mul_nonneg hp.le (Real.rpow_nonneg (Ax.srad_nonneg _) _)
  · filter_upwards [hx, d.pos] with _ h hp
    exact mul_le_of_le_one_right hp.le (Real.rpow_le_one_of_one_le_of_nonpos
      ((by norm_num : (1:ℝ) ≤ 3.8).trans h)
      (sub_nonpos.mpr ((by norm_num : (-0.8:ℝ) ≤ 0).trans (Nat.cast_nonneg _))))

/-! ### Evening choices -/

class Evening where
  g : Hy FieldM
  C : Hy ℝ
  f : Hy (Folio 3)
  lamp : Hy Lantern
  day : Day g C
  afternoon : Afternoon holeSpin C g f lamp

@[instance_reducible]
def evening [Gear] [Morn.Ready] [Respond] [RawTheory] [Morn.RawLit]
    [Kerr.BLTheory] [FarTheory] [RegTheory] [Align.EndAPI] [CurvatureAPI] [ConformalAPI] :
    Evening :=
  Classical.choice (by
    obtain ⟨g, C, d⟩ := day_exists
    obtain ⟨f, j, a⟩ := Weyl.normalize (.of_forall holeSpin_pos) d.toFarData
    exact ⟨g, C, f, j, d, a⟩)

open Evening Screen AxK
open scoped Matrix

abbrev Coin := K × KV 3

def stamp (x : Space) : Coin := ((srad x)⁻¹, sdir x)

variable [Evening]

def peso : K := K.of f.mass

def roll : K := K.of f.spin

/-- The decaying remainder in compact variables. -/
def printError : Coin → KMat 4 4 := shadowZ Coin _ f.error

def head (p : Coin) := schwarzFar peso p.1 p.2 + (p.1^2 * roll) • spinTerm p.2

def glyph (p : Coin) := head p + p.1^3 • printError p

def aurum : Pot := glyph ∘ stamp

lemma cost : C ≲[thin] stepR (2*T.sVal) :=
  (day.cost.trans h_square.1).trans (stepR_thin_iff.mpr (by eprice []))

lemma mass_gap : f.mass - 1 ≲[thin] stepR (2*T.sVal) :=
  (thin.of_bound afternoon.mass).trans cost

lemma spin_gap : f.spin - holeSpin ≲[thin] stepR (2*T.sVal) :=
  (thin.of_bound afternoon.spin).trans cost

lemma peso_reads : Reads peso f.mass := by
  apply Moderate.reads
  simpa using (Moderate.of_thin mass_gap).add (Reads.one (A := K) (R := ℝ)).moderate

lemma roll_reads : Reads roll f.spin := by
  apply Moderate.reads
  simpa using (Moderate.of_thin spin_gap).add spin_reads.moderate

lemma peso_price : Price (2*T.sVal) (peso - 1) :=
  (peso_reads.sub .one).price_iff.mpr mass_gap

lemma roll_price : Price (2*T.sVal) (roll - spinRef) :=
  (roll_reads.sub spin_reads).price_iff.mpr spin_gap

lemma peso_range : peso ∈ Set.Icc 0 1.1 := by
  have b := abs_le.mp (Shoal.small (peso_price.high (by eprice [])))
  exact ⟨by karith [b.1], by karith [b.2]⟩

/-- Coin inputs whose raw representatives have standard part in the
compact error domain. -/
def Heads (p : Coin) := ∃ q : Hy Face, Reads p q ∧ ∃ z, Hoop z ∧ q ≈ₛ z

variable {p : Coin} {x : Space}

omit [Evening] [Morn] in
lemma tail_heads (h : p ∈ tailDom) : Heads p := by
  let q : Hy Face := rep p
  have u : Reads p q := .rep _
  have hs : q.1 ≈ₛ 0 := blur_zero.mpr (by simpa using (u.fst.high_iff.mp h.1).strict)
  have v : Reads (p.2 ⬝ᵥ p.2) (q.2 ⬝ᵥ q.2) :=
    .sum fun _ _ => (u.snd.apply _).mul (u.snd.apply _)
  have hn : rad q.2 ≈ₛ 1 := by
    have e : (q.2 ⬝ᵥ q.2) - 1 ≈ₛ 0 :=
      blur_zero.mpr (by simpa using ((v.sub .one).high_iff.mp h.2).strict)
    simpa [rad] using (e.add (.self (a := (1:ℝ)))).map Real.continuous_sqrt.continuousAt
  obtain ⟨n, hb⟩ := Blur.exists_of_bounded ((Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_le_rad q.2))).trans hn.bound)
  exact ⟨q, u, (0, n),
    ⟨show (0:ℝ) ∈ _ from ⟨by norm_num, by norm_num [lip]⟩,
     (hb.map continuous_rad.continuousAt).unique hn⟩,
    hs.pair hb⟩

lemma Heads.rate (h : Heads p) : RateZ f.error (disc 0 p) 0 0 := by
  obtain ⟨q, r, z, hz, b⟩ := h
  intro a ha y hr n
  have u : y ≈ₛ z := b.of_gap (by simpa using ((hr.sub r).high_norm_iff.mp ha).strict)
  have j := afternoon.ink hz u n
  exact ⟨j.cd, by simpa using thin.of_bound (Budget.bound_base.mp (j.iter (.of_forall le_rfl)))⟩

variable [Gear]

lemma Heads.error {q : Hy Face} (h : Heads p) (r : Reads p q) :
    Reads (printError p) (f.error q) :=
  h.rate.tame.models_shadowZ mem_disc_self r

lemma tail : Pilot.HasTail ⟨aurum, peso, roll, 0⟩ := by
  refine ⟨printError, ⟨f.error, fun _ hp _ => (tail_heads hp).error⟩,
    fun _ hp => ⟨(tail_heads hp).rate.hol_shadowZ,
      (tail_heads hp).rate.price_shadowZ mem_disc_self⟩, fun _ _ _ => ?_⟩
  rfl

section Bridge

omit [Evening] [Gear] [Morn]

lemma tx_reads {n : KV 3} {u : Hy X} {t} {s : Hy ℝ}
    (hr : Reads t s) (h : Reads n u) : Reads (ktx t n) (tx s u) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hr
  · exact h.apply j

lemma sp_reads {y : Hy Z} (h : Reads x y) : Reads (ksp x) (sp y) :=
  fun _ => h.apply _

lemma vec_reads {y : Space} {a b : Hy Z} (h : Reads x a) (k : Reads y b) :
    Reads (Matrix.vecMulVec x y) (Matrix.vecMulVec a b) :=
  fun _ _ => (h.apply _).mul (k.apply _)

lemma one_reads : Reads (1 : KMat 4 4) 1 := by
  intro i j
  simp only [Matrix.one_apply]
  by_cases e : i = j
  · simpa only [ite_eq_left e] using (Reads.one (A := K) (R := ℝ))
  · simpa only [ite_eq_right e] using (Reads.zero (A := K) (R := ℝ))

lemma keta_eq : keta 4 = 1 - KerrK.square dt - KerrK.square dt := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [keta, KerrK.square, Matrix.vecMulVec_apply, dt]

lemma parity_reads : Reads parityM Loom.parity := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [parityM, keta, Loom.parity, Reads.one, Reads.zero, Reads.neg]

end Bridge

lemma head_reads {q : Hy Face} (hd : (1 - 2*peso*p.1) ≠ 0) (hr : Reads p q) :
    Reads (head p) (Frame.base f.mass f.spin q) := by
  let r := ktx 0 p.2
  let T₀ := KerrK.square dt
  let R₀ := KerrK.square r
  let d := 1 - 2*peso*p.1
  have e : schwarzFar peso p.1 p.2 =
      1 - T₀ - R₀ - d • T₀ + d⁻¹ • R₀ := by
    rw [schwarzFar, keta_eq, show 2*peso*p.1 / d = d⁻¹ - 1 by
      field_simp [show d ≠ 0 from hd]; dsimp [d]; ring]
    dsimp only [d, T₀, R₀, r]
    module
  have t := vec_reads reads_dt reads_dt
  have n := tx_reads .zero hr.snd
  have a := model_axis (Set.mem_univ _) n
  have w : Reads d (Egg.delta (f.mass*q.1) 0) := by
    simpa only [Egg.delta, ← mul_assoc, add_zero] using
      (Reads.one.sub (((Reads.ofNat 2).mul peso_reads).mul hr.fst))
  rw [head, e, mul_comm (p.1^2)]
  exact ((((one_reads.sub t).sub (vec_reads n n)).sub (w.smul t)).add
    ((w.inv hd).smul (vec_reads n n))).add
    ((roll_reads.mul (hr.fst.pow 2)).smul
      ((Reads.ofNat 2).neg.smul ((vec_reads reads_dt a).add (vec_reads a reads_dt))))

def field : Set Space := {x | 4.195 ≤ srad x}

section
omit [Evening] [Morn]

omit [Gear] in
lemma field_of (hx : 4.2 ≤ srad x) : x ∈ field :=
  show 4.195 ≤ _ by karith [hx]

lemma field_near (hx : 4.2 ≤ srad x) : NearZ x field := by
  refine ⟨0, fun y hy => show 4.195 ≤ _ from ?_⟩
  karith [hx, (abs_le.mp (Shoal.small (Shoal.high_srad hy))).1]

omit [Gear] in
lemma field_bounds (hx : x ∈ field) : 0 < srad x ∧ (stamp x).1 ∈ Set.Icc 0 0.25 := by
  change 4.195 ≤ _ at hx
  have d : 0 < srad x := by karith [hx]
  exact ⟨d, (inv_pos.mpr d).le, (inv_le_comm₀ d (by karith)).mpr (by karith [hx])⟩

variable {y : Hy Z}

lemma shelf (hx : x ∈ field) (hr : Reads x y) : Ev (Shelf y) :=
  ((readsScientific ..).ev_lt (model_srad (Set.mem_univ _) hr)
    (show 4.19 < srad x from lt_of_lt_of_le (by karith) hx)).mono fun h => .of_here h.le

lemma stamp_reads (hx : x ∈ field) (hr : Reads x y) : Reads (stamp x) (dial y) :=
  have r := (model_srad (Set.mem_univ _) hr).inv (field_bounds hx).1.ne'
  r.pair (r.smul (sp_reads hr))

lemma heads_stamp (hx : x ∈ field) : Heads (stamp x) :=
  let r : Reads x (rep x) := .rep _
  ⟨_, stamp_reads hx r, Blur.compact compact_hoop ((shelf hx r).mono fun h => h.hoop)⟩

end

omit [Gear] in
lemma denominator {z : K} (hz : z ∈ Set.Icc (-0.001) 0.251) :
    ExactPrice 0 (1 - 2*peso*z) := by
  have p := peso_range
  have a : Price 0 z := by kgrow [hz.1, hz.2]
  have b : Price 0 peso := by kgrow [p.1, p.2]
  have l : 0.4 ≤ 1 - 2*peso*z := by
    karith [mul_le_mul_of_nonneg_left hz.2 p.1, p.2]
  exact ⟨by kgrow [a, b], by kgrow [l]⟩

lemma models : ModelsOn aurum f.native field := by
  intro x hx y hr
  have d := (field_bounds hx).2
  have n := denominator (z := (stamp x).1) ⟨by karith [d.1], by karith [d.2]⟩
  have r := stamp_reads hx hr
  exact (head_reads n.low.ne_zero r).add
    ((r.fst.pow 3).smul ((heads_stamp hx).error r))

lemma tame : TameZ f.native field := by
  intro x hx y hr n
  have j := afternoon.native (shelf hx hr) n
  exact ⟨j.cd, Moderate.of_thin (p := 0)
    (by simpa using thin.of_bound (Budget.bound_base.mp (j.iter (.of_forall le_rfl))))⟩

lemma Heads.hol_glyph (hp : Heads p) (hz : p.1 ∈ Set.Icc 0 0.25) :
    Hol glyph (disc 0 p) := by
  have hf : Hol Prod.fst (disc 0 p) := Hol.id.fst
  have d := (Hol.const (2*peso)).mul hf
  have frac := d.div ((Hol.const 1).sub d) (fun q hq => denominator (by
    have b := abs_le.mp (Shoal.small ((mem_disc.mp hq).fst))
    change _ ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ _ at b
    exact ⟨by karith [b.1, hz.1], by karith [b.2, hz.2]⟩))
  have ray : Hol (fun q => ktx 0 q.2) (disc 0 p) := by
    intro q a b i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Arc.const _
    · exact a.snd j
  have az := hol_axis.comp ray (fun _ _ => Set.mem_univ _)
  have vec {x y : Coin → Space} (u : Hol x (disc 0 p)) (v : Hol y (disc 0 p)) :
      Hol (fun q => Matrix.vecMulVec (x q) (y q)) (disc 0 p) :=
    fun _ a b i j => (u a b i).mul (v a b j)
  have term := (Hol.const (-2:K)).smul
    ((vec (.const dt) az).add (vec az (.const dt)))
  exact ((((Hol.const _).add (d.smul (.const _))).add (frac.smul (vec ray ray))).add
    (((hf.pow 2).mul (.const _)).smul term)).add ((hf.pow 3).smul hp.rate.hol_shadowZ)

omit [Evening] [Morn] in
lemma dir_cost (y : Space) : Price 0 (sdir y) :=
  fun i => price_dr y i.succ

lemma hol [AFTheory] (hx : x ∈ field) : Hol aurum (discAF 0 x) := by
  obtain ⟨s, hs, e⟩ := exists_cost le_rfl
    (show x ∈ extAF 0 from Or.inl ((by karith : (3:K) ≤ 4.195).trans hx))
  have t : discAF 0 x = disc (-s) x := by simpa using discAF_eq e 0
  rw [t]
  have c (y) (hy : y ∈ disc (-s) x) :=
    cost_discAF e le_rfl (show y ∈ discAF 0 x by rwa [t])
  have i := (hol_srad e.low).inv c
  have h : Hol stamp (disc (-s) x) :=
    i.pair (fun _ a b j => hol_dr e.low a b j.succ)
  refine ((heads_stamp hx).hol_glyph (field_bounds hx).2).comp h ?_
  have cheap (y) (hy : y ∈ disc (-s) x) : Price 0 (stamp y) :=
    ⟨(c y hy).inv.price.mono (by simpa), dir_cost y⟩
  intro y hy
  exact mem_disc.mpr (by
    simpa using h.high_sub_disc cheap hy mem_disc_self (mem_disc.mp hy))

omit [Evening] [Morn] in
lemma term_cost (y : Space) : Price 0 (spinTerm (sdir y)) := by
  have a : Price 0 (axis (ktx 0 (sdir y))) := by
    intro i
    fin_cases i
    · exact Price.zero
    · exact (dir_cost y 1).neg
    · exact dir_cost y 0
    · exact Price.zero
  intro i j
  change Price 0 (-2 * (dt i * _ + _ * dt j))
  kgrow [a i, a j, price_dt i, price_dt j]

lemma sharp_cost (hx : x ∈ field) :
    Price (2*T.sVal) ((stamp x).1 • printError (stamp x)) := by
  have r : Reads x (rep x) := .rep _
  have s := stamp_reads hx r
  rw [(s.fst.smul ((heads_stamp hx).error s)).price_norm_iff]
  have a : holeSpin ^ 2 ≲[thin] stepR (2*T.sVal) :=
    (spin_reads.pow 2).price_iff.mp (by kgrow [spin_price])
  exact (thin.of_bound (afternoon.sharp (shelf hx r))).trans (a.add cost)

lemma close (hx : x ∈ field) :
    Price (2*T.sVal) ((srad x)^2 • (aurum x - schwarz peso x) -
      spinRef • spinTerm (sdir x)) := by
  have e : (srad x)^2 * (stamp x).1^2 = 1 := by
    rw [← mul_pow, stamp, mul_inv_cancel₀ (field_bounds hx).1.ne', one_pow]
  rw [aurum, Function.comp_apply, glyph, head,
    show schwarz peso x = schwarzFar peso (stamp x).1 (stamp x).2 from rfl,
    add_assoc, add_sub_cancel_left, smul_add, smul_smul, smul_smul, pow_succ (stamp x).1 2,
    ← mul_assoc _ _ roll, e, ← mul_assoc _ _ (stamp x).1, e, one_mul, one_mul,
    add_sub_right_comm, show (stamp x).2 = sdir x from rfl, ← sub_smul]
  have b := roll_price.smul (term_cost x)
  rw [add_zero] at b
  exact b.add (sharp_cost hx)

lemma vacuum (hx : 4.2 ≤ srad x) : EE.Spot.ricci aurum x = 0 := by
  have m := models.drawsAt tame (field_near hx)
  have r := Reads.rep x
  have s := shelf (field_of hx) r
  have hd : Low 0 (aurum x).det := (m.det.reads r).low_iff.mpr (by
    simpa using thin.of_bound (afternoon.det s).2)
  refine ((m.spot_ricci hd.ne_zero).reads r).eq .zero ?_
  filter_upwards [afternoon.page, s] with _ a l
  exact (a.quiet l).vac

lemma symm (hx : x ∈ field) : (aurum x).IsSymm := by
  have h := models hx (.rep x)
  ext i j
  exact (h.entry j i).eq (h.entry i j)
    (afternoon.page.mono fun a => (a.symm _).apply i j)

lemma toric (hx : x ∈ field) : ToricAt aurum x := by
  have r := Reads.rep x
  have a : Ev (Ax.ToricAt f.native (rep x)) :=
    (afternoon.page.and (shelf hx r)).mono fun d => d.1.toric d.2
  constructor
  · intro t
    apply Reads.eq (models (by simpa [field, srad_shiftT])
      (model_shiftT (Set.mem_univ _) ((Reads.rep t).pair r))) (models hx r)
    exact a.mono fun d => d.time _
  · intro t
    have v := model_rotM (Set.mem_univ _) (.rep t)
    have vt : Reads (rotM t)ᵀ (Ax.rotM (rep t))ᵀ := fun _ _ => v.entry _ _
    refine Reads.eq (models (by simpa [field, srad_rot])
      (model_rot (Set.mem_univ _) ((Reads.rep t).pair r)))
      ((v.matMul (models hx r)).matMul vt) ?_
    exact a.mono fun d => d.axial _

lemma even (hx : x ∈ field) : EvenAt aurum x := by
  have r := Reads.rep x
  have i : Reads (parity x) (inverted (rep x)) :=
    tx_reads (r.apply _) (sp_reads r).neg
  refine Reads.eq (models (by simpa [field, srad_parity]) i)
    ((parity_reads.matMul (models hx r)).matMul parity_reads) ?_
  filter_upwards [afternoon.page, shelf hx r] with _ a s
  simpa only [Loom.Leads, Loom.parity, Matrix.diagonal_transpose] using a.even s

/-! ### Passing the Schur formula between scales -/

section Binding
open Drum Orbit
variable {z : Plane} {y : Hy (Two ℝ)}

section
omit [Evening] [Morn] [Gear]

lemma edge_reads (h : Reads z y) : Reads (edge z) (edge y) := by
  intro i
  fin_cases i
  · exact Reads.zero
  · exact h.apply _
  · exact Reads.zero
  · exact h.apply _

lemma slice_reads {u : Pot} {v : Hy FieldM} (h : Reads (u (edge z)) (v (edge y))) :
    Reads (slice u z) (slice v y) := by
  intro i j; simp only [slice, pull_swap]; exact h.entry _ _

lemma split_reads {A : Ten K} {B : Hy Quad} (h : Reads A B)
    (d : (gram A).det ≠ 0) : Reads (splitForm A) (splitForm B) := by
  have r : Reads (gram A) (gram B) := fun _ _ => h.entry _ _
  have s : Reads (mixed A) (mixed B) := fun _ _ => h.entry _ _
  have t : Reads (mixed A)ᵀ (mixed B)ᵀ := fun _ _ => s.entry _ _
  have i : Reads (gram A)⁻¹ (gram B)⁻¹ :=
    ((DrawsAt.const r).matrix_inv d).reads (.rep (0:K))
  have m := t.matMul (i.matMul s)
  have b : Reads (base A) (base B) :=
    Reads.sub (fun _ _ => h.entry _ _) m
  intro i j
  cases i using cases4 <;> cases j using cases4 <;>
    simp only [splitForm, block, Matrix.of_apply, combine_bas, combine_fib]
  · exact r.entry _ _
  · exact Reads.zero
  · exact Reads.zero
  · exact b.entry _ _

end
lemma stitched [Morn.Ready] (hz : edge z ∈ reach) :
    slice aurum z = splitForm (slice Morn.lit z) := by
  let y : Hy (Two ℝ) := rep z
  have r : Reads (edge z) (edge y) := edge_reads (.rep z)
  have k := model_srad (Set.mem_univ _) r
  have l := (readsScientific ..).ev_lt k
    (show 4.19 < srad (edge z) by karith [hz.1])
  have u := k.ev_lt (readsScientific ..)
    (show srad (edge z) < 4.5 by karith [hz.2])
  have hx := reach_outer hz
  have m := day.draws (band_of hx) r
  refine (slice_reads (models (field_of hz.1) r)).eq
    (split_reads (slice_reads m) (lit_gale.low hx).ne_zero) ?_
  filter_upwards [afternoon.page, l, u] with _ h l u
  exact h.agrees (show Band (rad y) by rw [← Drum.rad_edge]; exact ⟨l.le, u.le⟩)

end Binding

/-! ### Output -/

@[instance_reducible]
def iris : Iris where
  shift := flag Morn.early
  wisp := flag Morn.lit
  star := aurum
  mass := peso
  spin := roll

attribute [local instance] iris

@[instance_reducible]
def mass : Iris.Mass := ⟨_, peso_reads⟩

attribute [local instance] mass

lemma glow [Morn.Ready] [AxisTwistTheory] [IntegrationTheory] [GenericTheory] [AFTheory] :
    Iris.Glow where
  early := early_gale.shift_good
  lit := lit_gale.shift_good
  agree _ := together
  wisp_far _ := far day.lit_hol
  match_end _ := match_lit aurum
    (fun _ hx => toric (field_of hx.1))
    (fun _ => stitched)
  symm _ hx := symm (field_of hx)
  toric _ hx := toric (field_of hx)
  even _ hx := even (field_of hx)
  vacuum _ := vacuum
  lifts := (models.mono (fun _ => field_of)).lifts
  hol _ hx := hol (field_of hx)
  mass_price := peso_price
  spin_price := roll_price
  close _ hx := close (field_of hx)
  tail := tail

lemma bright : Bright where
  lights := ⟨f.lantern, lamp,
    afternoon.lights.mono (fun d => ⟨d.1, d.2.1, d.2.2, rfl⟩),
    models.mono (fun _ => field_of), tame.mono (fun _ => field_of),
    afternoon.near day.cost, afternoon.model thin⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Ell.Weyl.Dusk.evening
  SmoothBranching.ADS.Ext.Ell.Weyl.Dusk.iris
  SmoothBranching.ADS.Ext.Ell.Weyl.Dusk.mass
  SmoothBranching.ADS.Ext.Ell.Weyl.Dusk.glow
  SmoothBranching.ADS.Ext.Ell.Weyl.Dusk.bright

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Dusk
