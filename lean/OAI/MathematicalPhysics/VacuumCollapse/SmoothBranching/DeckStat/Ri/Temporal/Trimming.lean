module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal.Covariance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.SeedBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.OTor

/-!
# Estimates for the anchor slices

We need sliced symbol estimates with sharp or age budgets; for
tilting we also need the generator on an interval of natural time.
This file:

* an envelope bound for metric insertions (also under low Z variations),
* the annular trimming and profiles, capturing also this envelope.

The spectrum and the choice of annulus capturing all the relevant
frequencies are handled in Adapter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

/-!
# Envelope bound in the metric slots

The inserted seeds used in taking disk traces. For the change
of foliation we want a spatial envelope, uniform in time, for the
pointwise jet norms of the first derivatives. The time maximum
costs a half derivative; thus we exploit the dyadic structure,
unlike for a single time (`Troupe.Strong`). One-dimensional
Sobolev here in its elementary form (FTC for the square).
-/

section
namespace Seeds

open Ultra Micro Stat Stat.D Render Filter
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

/-! ## Elementary vertical maximal bound -/

section Vertical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Dome (f : V 4 → E) (r : ℝ) : Prop :=
  ∃ m : V 3 → ℝ, TorBall 1 m r ∧ ∀ t x, ‖f (tx t x)‖ ≤ m x

open MeasureTheory Set

private theorem lineSob {p t : ℝ} (hp : 0 < p) {u v : ℝ → E}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ s, HasDerivAt u (v s) s)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖u t‖ ≤ √(‖u 0‖ ^ 2 + ∫ s in (0:ℝ)..1, p * ‖u s‖ ^ 2 + p⁻¹ * ‖v s‖ ^ 2) := by
  refine real_dual_norm fun L hl => Real.le_sqrt_of_sq_le ?_
  rw [Real.norm_eq_abs, sq_abs]
  have H (x : E) : L x ^ 2 ≤ ‖x‖ ^ 2 :=
    sq_le_sq.mpr (((L.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hl)).trans
      (le_abs_self _))
  have h' s : HasDerivAt (fun s => L (u s)^2) (2 * L (u s) * L (v s)) s := by
    simpa only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, pow_one] using!
      (L.hasFDerivAt.comp_hasDerivAt s (h s)).pow 2
  have hc : Continuous fun s => 2 * L (u s) * L (v s) := by fun_prop
  have hc' : Continuous fun s => p * ‖u s‖ ^ 2 + p⁻¹ * ‖v s‖ ^ 2 := by fun_prop
  refine (sub_le_iff_le_add'.mp ?_).trans (add_le_add_left (H _) _)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h' s)
    (hc.intervalIntegrable _ _)]

  refine (intervalIntegral.integral_mono_on ht.1 (hc.intervalIntegrable _ _)
    (hc'.intervalIntegrable _ _) ?_).trans (intervalIntegral.integral_mono_interval
    le_rfl ht.1 ht.2 (.of_forall fun s => show 0 ≤ _ from by positivity)
    (hc'.intervalIntegrable _ _))
  intro s _
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (H _) hp.le)
    (mul_le_mul_of_nonneg_left (H _) (inv_pos.mpr hp).le))
  field_simp
  linarith [sq_nonneg (p * L (u s) - L (v s))]

private theorem vat {f : V 4 → E} (hd : Differentiable ℝ f) (x : V 3) (t : ℝ) :
    HasDerivAt (fun t => f (tx t x)) (pd 0 f (tx t x)) t := by
  have h := (txCLE 3).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have he : tx (n:=3) 1 0 = Pi.single (0 : Fin 4) 1 := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [tx]
  have hh : HasDerivAt (fun t => tx t x) (Pi.single (0 : Fin 4) 1) t :=
    he ▸ (show HasDerivAt _ (tx 1 0) t from h)
  exact (hd _).hasFDerivAt.comp_hasDerivAt t hh

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem after {f : V 4 → E} (h : TPer f) (x : V 3) (t : ℝ) :
    f (tx t x) = f (tx (Int.fract t) x) := by
  have he : tx (Int.fract t) x + grid (Pi.single 0 ⌊t⌋) = tx t x := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [tx, grid, Int.fract, -Int.self_sub_floor]
  exact he ▸ h _ _

private theorem swap {b : V 3 → ℝ → ℝ} (hc : Continuous (Function.uncurry b)) {C : ℝ}
    (h : ∀ s, ∫ x, b x s ∂tvol ≤ C) :
    ∫ x, (∫ s in (0:ℝ)..1, b x s) ∂tvol ≤ C := by
  have hi : Integrable (Function.uncurry b) (tvol.prod (volume.restrict (Icc 0 1))) := by
    rw [tvol, Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rw [integral_integral_swap hi]
  refine (integral_mono hi.integral_prod_right (integrable_const _) h).trans ?_
  simp

private theorem dome [FiniteDimensional ℝ E] {f : V 4 → E} {p A B S : ℝ}
    (hp : 0 < p) (hd : Differentiable ℝ f) (hf : TPer f) (hc : Continuous (pd 0 f))
    (h : ∀ t, TorBall 1 (fun x => f (tx t x)) A)
    (h' : ∀ t, TorBall 1 (fun x => pd 0 f (tx t x)) B)
    (hS : 0 ≤ S)
    (hcost : (frameCost E * A)^2 + (p * (frameCost E * A)^2 +
      p⁻¹ * (frameCost E * B)^2) ≤ S^2) :
    Dome f S := by
  let b (x : V 3) (s : ℝ) := p * ‖f (tx s x)‖ ^ 2 + p⁻¹ * ‖pd 0 f (tx s x)‖ ^ 2
  let w x := ∫ s in (0:ℝ)..1, b x s
  have hb : Continuous (Function.uncurry b) :=
    let ht := (txCLE 3).continuous.comp (continuous_snd.prodMk continuous_fst)
    ((hd.continuous.comp ht).norm.pow 2).const_mul p |>.add (((hc.comp ht).norm.pow 2).const_mul _)
  have hw : Continuous w :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hb _ _
  let r x := ‖f (tx 0 x)‖ ^ 2 + w x
  have hr x : 0 ≤ r x := add_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg
    zero_le_one (fun _ _ => by unfold b; positivity))
  refine ⟨fun x => √(r x), torBall_of_integral ?_ (((h 0).continuous.norm.pow 2).add hw).sqrt
    hS ?_, fun t x => ?_⟩

  · intro x k
    have e : b (x + grid k) = b x := by
      funext s; unfold b
      have h1 := (h s).per x k; have h2 := (h' s).per x k
      rw [h1, h2]
    have h1 := (h 0).per x k
    simp only [r, h1, w, e]
  · simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hr _)]
    unfold r
    have hi {u : V 3 → E} {r} (h : TorBall 1 u r) : Integrable (fun x => ‖u x‖ ^ 2) tvol :=
      integrable_tvol (h.continuous.norm.pow 2)
    rw [integral_add (hi (h 0)) (integrable_tvol hw)]
    refine (add_le_add (h 0).l2 (swap hb fun s => ?_)).trans hcost
    unfold b
    rw [integral_add ((hi (h s)).const_mul _)
      ((hi (h' s)).const_mul _),
      integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h s).l2 hp.le)
      (mul_le_mul_of_nonneg_left (h' s).l2 (inv_pos.mpr hp).le)
  · have ht : Continuous (fun s => tx s x) :=
      (txCLE 3).continuous.comp (continuous_id.prodMk continuous_const)
    rw [after hf x t]
    exact lineSob hp (hd.continuous.comp ht) (hc.comp ht) (vat hd x)
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

variable [Freq] {p A B : Hy ℝ} {f : Hy (V 4 → E)} {tight : Prop}

def Vertical (f : Hy (V 4 → E)) (A : Hy ℝ) : Prop :=
  ∀ r : Hy ℝ, Ev (0 < r) → A ≺ₛ r → Ev (Dome f r)

variable [FiniteDimensional ℝ E]

private theorem flat (h : Slip tight p f A) :
    ∃ a : Hy ℝ, a ≲ₛ A ∧ Ev (∀ t, TorBall 1 (fun x => f (tx t x)) a) := by
  have g := h.bundle.low.reg
  obtain ⟨a, ha, -, hh⟩ := OTor.valid.uniform_const (fun _ => True)
    (fun t x => f (tx t x)) A fun t _ =>
      h.slice.otor g.per ((g.cd 0).mono fun h => h.continuous) t
  exact ⟨a, ha, hh.mono fun h t => h t trivial⟩

private theorem vertical [PacketAPI] [SliceFeeAPI] (h : Slip tight p f A)
    (hb : p ^ (0.5 : ℝ) * A ≲ₛ B) : Vertical f B := by
  intro r hr hl
  have hd := h.pd 0
  obtain ⟨a, ha, ah⟩ := flat h
  obtain ⟨b, hb', bh⟩ := flat hd
  have hm : Ev ((frameCost E * a)^2 + (p * (frameCost E * a)^2 +
      p⁻¹ * (frameCost E * b)^2) ≤ r^2) := by
    fgrow [ha, hb', h.scale.pos, h.scale.lower, hb, hl, hr]
  filter_upwards [hm, h.scale.pos, ah, bh, hr, h.bundle.low.reg.cd 1,
    h.bundle.low.reg.per, hd.bundle.low.reg.cd 0] with _ hm hp ah bh hr cd per cd'
  exact dome hp (cd.differentiable (by simp)) per cd'.continuous ah bh hr.le hm

end Vertical

section

variable {I : Type} {E : Type} [NormedAddCommGroup E]

private theorem dome_sum {s : Finset I} {F : I → V 4 → E} {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, Dome (F i) (r / (s.card + 1))) :
    Dome (∑ i ∈ s, F i) r := by
  choose! m hm hbound using h
  refine ⟨∑ i ∈ s, m i, (torGauge_valid 1).mono ((torGauge_valid 1).sum hm) ?_, fun t x => ?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
    simp
  · rw [Finset.sum_apply, Finset.sum_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hbound i hi t x)

variable [Freq]

private theorem vert_sum {s : Hy (Finset I)} {F : Hy (I → V 4 → E)} {A : Hy ℝ}
    (hs : ↑s.card ≲ₛ 1) (h : ∀ i : Hy I, Ev (i ∈ s) → Vertical (F i) A) :
    Vertical (∑ i ∈ s, F i) A := by
  intro r hr hA
  have hp : Ev (0 < (s.card:ℝ) + 1) := .of_forall (by intro; positivity)
  have hm : Ev (∀ i ∈ s, Dome (F i) (r / (s.card + 1))) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi =>
      h i hi _ (by fgrow [hr, hp]) (by fgrow [hr, hA, hp, hs])
  filter_upwards [hm, hr] with _ h r using dome_sum r h

end

/-! ## Dyadic summation -/

variable [Freq]
local notation "G" => knee Freq.N

def twistD (i : Fin 4) (l : List (Fin 4)) (c : Chart) (j : ℤ) (f : Tensor) : Tensor :=
  pds l (pd i (Wave.enter c j f))

/-- Cylinder cost and vertical envelope cost of a metric insertion. -/
structure Press (δ : ℝ) (f : Hy Tensor) : Prop where
  stamp : CStamp False G f (radius N δ)
  gradient (i : Fin 4) : CSlice subpow (Cyl.rpd i f) (radius N δ)
  max {c : Hy Chart} (hv : Chart.Valid c) (j : Hy ℤ) (i : Fin 4) (l : List (Fin 4)) :
    Vertical (twistD i l c j f) (radius N δ * G ^ l.length)

variable {δ ag : ℝ} {f g : Hy Tensor}

omit [Freq] in
private theorem bandWidth : Chart.Width (4/5) (9/10) := by constructor <;> norm_num

theorem Press.congr (h : Press δ f) (e : Ev (f = g)) : Press δ g where
  stamp := h.stamp.congr e
  gradient i := (h.gradient i).congr (e.mono fun e => by rw [e])
  max hv j i l r hr hA := by
    filter_upwards [h.max hv j i l r hr hA, e] with _ h e using e ▸ h

variable [PacketAPI] [BridgeAPI] [Later]

theorem press_sum {I : Type} [Nonempty I] {s : Hy (Finset I)} {F : Hy (I → Tensor)}
    (hs : ↑s.card ≲ₛ 1) (h : ∀ a : Hy I, Ev (a ∈ s) → Press δ (F a)) :
    Press δ (∑ a ∈ s, F a) where
  stamp := .hsum knee_high.scale (radius_tame _) hs fun a ha => (h a ha).stamp
  gradient i := by
    refine (CSlice.hsum (f := fun a => Cyl.rpd i (F a)) hs fun a ha => (h a ha).gradient i).congr ?_
    have hcd : Ev (∀ a ∈ s, Cyl.IsCd (1:ℕ) (F a)) :=
      ev_forall.mpr fun a => ev_imp.mpr fun ha =>
        (h a ha).stamp.nice.cd (knee_high.scale.pos.mono fun h => h.ne') 1
    filter_upwards [hcd] with _ cd
    funext x
    simp only [Finset.sum_apply, Cyl.rpd]
    by_cases hx : x = 0
    · simp [hx]
    rw [pd_sum fun a ha => ((cd a ha).contDiffAt hx).differentiableAt (by simp),
      Finset.smul_sum]
  max {c} hv j i l r hr hA := by
    have hd := vert_sum (F := fun a => twistD i l c j (F a)) hs (fun a ha => (h a ha).max hv j i l) r hr hA
    have cd : Ev (∀ a ∈ s, ContDiff ℝ (l ++ [i]).length (Wave.enter c j (F a))) :=
      ev_forall.mpr fun a => ev_imp.mpr fun ha =>
        ((h a ha).stamp.chart_pull hv bandWidth j).bundle.low.reg.cd _
    filter_upwards [hd, cd] with _ hd cd
    suffices ∑ a ∈ s, twistD i l c j (F a) = twistD i l c j (∑ a ∈ s, F a) from this ▸ hd

    have e z : twistD i l c j z = pds (l ++ [i]) (Wave.enter c j z) := by
      rw [pds_append]; rfl
    simp only [e, map_sum]
    funext x
    rw [Finset.sum_apply, pds_sum fun a ha => (cd a ha).contDiffAt]

theorem press_zero : Press δ 0 := by
  simpa only [Finset.sum_empty] using press_sum (δ := δ) (I := Unit)
    (s := ∅) (F := 0) (by simp; fgrow []) (fun _ h => by simp at h; exact h.exists.choose_spec.elim)

theorem Press.add (hf : Press δ f) (hg : Press δ g) : Press δ (f + g) := by
  let F : Hy (Bool → Tensor) := fun b => if b then f else g
  have h (b : Hy Bool) : Press δ (F b) := by
    by_cases hb : Ev (b = true)
    · exact hf.congr (hb.mono fun h => (ite_eq_left h).symm)
    · exact hg.congr ((ev_not.mpr hb).mono fun h => (ite_eq_right h).symm)
  simpa [F] using press_sum (s := Finset.univ) (by simp; fgrow []) fun b _ => h b

private theorem press_slot [SliceFeeAPI] {p : Hy ℝ} (hp : Scale p) (hpg : p ≲ₛ G)
    {d : Hy Core} (h : D.Slot d δ p f) : Press δ f := by
  have hv : CSlip True p f (radius N δ * p ^ (-1 - sExp)) :=
    ⟨hp, (radius_tame δ).mul (hp.tame.rpow_posBase hp.pos _), h.bundle, h.slice⟩
  exact {
    stamp := (hv.stamp.broaden knee_high.scale hpg).trans
      (by unfold sExp; fgrow [hp.pos, hp.lower]) (radius_tame δ)
    gradient i := (hv.rpd i).slice.trans (by unfold sExp; fgrow [hp.pos, hp.lower])
    max hc j i l := vertical (((hv.chart_pull hc bandWidth j).pd i).pds l) (by
      have hl : p ^ l.length ≲ₛ G ^ l.length := hpg.pow _
      unfold sExp; fgrow [hp.pos, hp.lower, hl])
  }

omit [PacketAPI] [BridgeAPI] [Later] in
private theorem few {s : Hy (Finset ℕ)} (h : Ev (s ⊆ blocks N)) : ↑s.card ≲ₛ 1 := by
  have hle : Ev (0 ≤ (s.card:ℝ) ∧ (s.card:ℝ) ≤ (blocks N).card) :=
    h.mono fun h => ⟨by positivity, Nat.cast_le.mpr (Finset.card_le_card h)⟩
  fgrow [hle, blocks_card]

theorem press_parts [SliceFeeAPI] {d : Hy Core} {u : Hy Parts}
    (h : CanUse d δ u) : Press δ (Parts.w N u) := by
  simp only [Parts.w, Parts.through, LinearMap.sum_apply]
  refine press_sum (F := fun i => u.1 i) (few (.of_forall fun [_] => Finset.filter_subset ..))
    fun i hi => ?_
  have hl : Ev (1 ≤ dyFreq i) := .of_forall (one_le_pow₀ (by norm_num))
  have hh := hi.mono fun h => (Finset.mem_filter.mp h).2
  have hg : dyFreq i ≲ₛ G := by fgrow [hl, hh]
  exact press_slot ⟨by fgrow [hl], by fgrow [hl], hg.trans knee_high.upper⟩ hg
    (h.slot (hi.mono fun h => (Finset.mem_filter.mp h).1))

private theorem press_stamp {p A : Hy ℝ} (h : CStamp True p f A)
    (hg : p ≲ₛ G) (hA : p * A ≲ₛ radius N δ) : Press δ f where
  stamp := (h.broaden knee_high.scale hg).trans (by fgrow [hA, h.scale.lower]) (radius_tame δ)
  gradient i := (h.rpd i).slip.slice.trans hA
  max {c} hc j i l r hr hB := by
    have hs := ((h.chart_pull hc bandWidth j).pd i).pds l
    have he : Ev (∀ y, ‖twistD i l c j f y‖ ≤ r) := ev_forall.mpr fun y => by
      unfold twistD; fgrow [hs.sup y, hg.pow l.length, hA, hB, hr]
    filter_upwards [he, hr] with _ he hr
    refine ⟨fun _ => r, torBall_of_bound (fun _ _ => rfl) continuous_const
      (fun _ => by rw [Real.norm_eq_abs, abs_of_pos hr]), fun _ _ => he _⟩

theorem press_Z (ha : GoodAg ag) (hd : GoodDelta ag δ)
    {v : Family (Pieces NoiseSlot)} {ω : Family Dice}
    (h : ZRead v ω) (t : ℝ) :
    Press δ (t • v.lowZ N ω) := by
  simp only [Pieces.lowZ, Finset.smul_sum]
  refine press_sum (F := fun i => t • v.readZ ω i)
    (few (.of_forall fun [_] i hi => (mem_active.mp (lower_subset _ hi)).1))
    fun i hi => ?_
  have hs := h (hi.mono fun h => (mem_lower.mp h).1)
  have hlow : Ev (width N i ≤ G) := hi.mono fun h => (min_le_left ..).trans (mem_lower.mp h).2
  have hg : width N i ≲ₛ G := by fgrow [hlow, hs.scale.pos]
  refine press_stamp (hs.rsmul₁ (by fgrow [])) hg ?_
  unfold Npow
  dgrow [freq_hints, ha.powers, hd.powers, hs.scale.pos, hg]

/-- Enhanced seed (both at a time and maximal). -/
structure Marked (δ : ℝ) (u : Hy Seed) : Prop where
  press : Press δ u.1
  light : LightCost subpow u.2 (radius N δ)

namespace Marked

theorem zero : Marked δ 0 := ⟨press_zero, .zero⟩

omit [BridgeAPI] [Later] in
theorem strong {u : Hy Seed} (h : Marked δ u) : Troupe.Strong δ u :=
  ⟨⟨h.press.stamp.nice, h.light⟩, h.press.gradient⟩

theorem inserted [SliceFeeAPI] (ha : GoodAg ag) (hd : GoodDelta ag δ)
    {d : Hy Core} {p : Hy Parts} {ω : Family Dice} {v : Family (Pieces NoiseSlot)}
    (hp : CanUse d δ p) (hv : ZRead v ω) (t : ℝ) :
    Marked δ (briefing N p + t • (v.lowZ N ω, 0)) :=
  ⟨(press_parts hp).add (press_Z ha hd hv t),
    by simpa only [briefing, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero] using hp.launch⟩

end Marked

/-! ## Common envelope -/

omit [PacketAPI] [BridgeAPI] [Later] in
private theorem common {E : Type} [NormedAddCommGroup E]
    {f : Hy (ℕ → V 4 → E)} {B P : Hy (ℕ → ℝ)}
    (hf : ∀ k : ℕ, Vertical (f k) (B k))
    (hp : ∀ k : ℕ, Ev (0 < P k)) (hu : ∀ k : ℕ, B k ≺ₛ P k) :
    ∃ m : Hy (V 3 → ℝ), OTor sharp m 1 ∧ Ev (∀ x, 1 ≤ m x) ∧
      ∀ k : ℕ, Ev (∀ t x, ‖f k (tx t x)‖ ≤ P k * m x) := by
  have fin (n : ℕ) (c : ℝ) (hc : 0 < c) :
      Ev (∃ m : V 3 → ℝ, TorBall 1 m (1 + c) ∧ (∀ x, 1 ≤ m x) ∧
        ∀ k < n, 0 < P k ∧ ∀ t x, ‖f k (tx t x)‖ ≤ P k * m x) := by
    induction n generalizing c with
    | zero =>
      exact .of_forall fun [_] =>
        ⟨fun _ => 1, torBall_of_bound (fun _ _ => rfl) continuous_const
          (fun _ => by simpa using hc.le), fun _ => le_rfl, by simp⟩
    | succ n ih =>
      have hd := hf n (P n * (c / 2))
        ((hp n).mono fun h => mul_pos h (half_pos hc))
        (by fgrow [hp n, hu n, show Ev (0 < c) from .of_forall hc])
      filter_upwards [ih (c/2) (half_pos hc), hd, hp n] with _ hi hd hp
      obtain ⟨m, hm, hm1, hb⟩ := hi
      obtain ⟨v, hv, vb⟩ := hd

      let w := m + (P n)⁻¹ • v
      have hw x : m x ≤ w x :=
        le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hp).le
          ((norm_nonneg _).trans (vb 0 x)))
      refine ⟨w, (torGauge_valid _).mono ((torGauge_valid _).add hm
        ((torGauge_valid _).smul _ hv)) ?_, fun x => (hm1 x).trans (hw x), fun k hk => ?_⟩
      · rw [abs_of_pos (inv_pos.mpr hp), inv_mul_cancel_left₀ hp.ne']
        linarith
      · rcases (Nat.lt_succ_iff_lt_or_eq.mp hk) with hk | rfl
        · exact ⟨(hb k hk).1, fun t x => ((hb k hk).2 t x).trans
            (mul_le_mul_of_nonneg_left (hw x) (hb k hk).1.le)⟩
        · refine ⟨hp, fun t x => (vb t x).trans ?_⟩
          change v x ≤ _ * (_ + _ * v x)
          rw [mul_add, mul_inv_cancel_left₀ hp.ne']
          exact le_add_of_nonneg_left (mul_nonneg hp.le (zero_le_one.trans (hm1 x)))
  let p : Hy (ℕ → (V 3 → ℝ) → Prop) :=
    fun k m => TorBall 1 m (1+1) ∧ (∀ x, 1 ≤ m x) ∧ ∀ t x, ‖f k (tx t x)‖ ≤ P k * m x
  have H n : Ev (∃ m, ∀ k ≤ n, p k m) :=
    (fin (n+1) 1 zero_lt_one).mono fun ⟨m, h, l, g⟩ =>
      ⟨m, fun k hk => ⟨h, l, (g k (Nat.lt_succ_of_le hk)).2⟩⟩
  obtain ⟨m, hm⟩ := sat p H
  exact ⟨m, ⟨_, (hm 0).mono fun h => h.1, by fgrow []⟩, (hm 0).mono fun h => h.2.1,
    fun k => (hm k).mono fun h => h.2.2⟩

/-- Chart pointwise gradient control with a single envelope for all orders. -/
structure Halo (w : Hy Tensor) (R : Hy ℝ) (m : Hy (V 3 → ℝ)) : Prop where
  fine : Wave.Fine N G R w
  price : R ≺ₛ N⁻¹
  cost : OTor sharp m 1
  lower (x : Hy (V 3)) : Ev (1 ≤ m x)
  upper (x : Hy (V 3)) : Ev (m x ≤ G)
  dome (t : Hy ℝ) (x : Hy (V 3)) (i : Fin 4) : NiceAt subpow G (R * m x) (pd i w) (tx t x)

theorem Marked.halo {u : Hy Seed} (h : Marked δ u) (hd : 0 < δ)
    {c : Hy Chart} (hv : Chart.Valid c) (j : Hy ℤ) :
    ∃ R m, Halo (Wave.enter c j u.1) R m := by
  let R : Hy ℝ := radius N (δ/2)
  have hR : radius N δ ≺ₛ R := by
    unfold R; dgrow [freq_hints, freq_large hd]
  have hp : Ev (0 < R) := radius_pos _
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin 4 × List (Fin 4))
  have gp (k : ℕ) : Ev (0 < G ^ (e k).2.length) := knee_high.pos.mono fun h => pow_pos h _
  obtain ⟨v, cost, low, dome⟩ := common
    (f := fun k => twistD (e k).1 (e k).2 c j u.1)
    (B := fun k => radius N δ * G ^ (e k).2.length)
    (P := fun k => R * G ^ (e k).2.length)
    (fun k => h.press.max hv j _ _)
    (fun k => by fgrow [hp, gp k]) (fun k => by fgrow [hR, gp k])

  let m : Hy (V 3 → ℝ) := fun x => min (v x) G
  have lv (x : Hy (V 3)) : Ev (1 ≤ v x) := low.mono fun h => h x
  have lm (x : Hy (V 3)) : Ev (1 ≤ m x) := by
    have hk : Ev (1 ≤ G) := by fgrow [knee_high.pos, knee_high.large]
    filter_upwards [hk, lv x] with _ h g using le_min g h
  have hs : Stamp False G (Wave.enter c j u.1) R :=
    (h.press.stamp.chart_pull hv bandWidth j).trans hR.bound (radius_tame _)
  have price : R ≺ₛ N⁻¹ := fee_radius (half_pos hd)
  refine ⟨R, m, ⟨knee_high.scale, by dgrow [freq_hints], hs.tame, price.bound, hs.nice,
    hs.bundle.low.reg.per⟩, price, cost.dom
      (cost.per.mono fun h => h.map (fun r => min r G))
      (cost.continuous.mono fun h => h.min continuous_const) (fun x => by
        have le : Ev (m x ≤ v x) := .of_forall (min_le_left ..)
        fgrow [le, lm x, lv x]), lm, fun _ => .of_forall (min_le_right ..),
    fun t x i => ?_⟩
  by_cases hx : Ev (v x ≤ G)
  · have me : Ev (m x = v x) := hx.mono fun h => min_eq_left h
    refine NiceAt.of_pds knee_high.tame.nz
      (fun k => ((hs.pd i).bundle.low.reg.cd k).mono fun h => h.contDiffAt)
      (fun l => ?_)

    obtain ⟨k, hk⟩ := he (i, l)
    have bound := (dome k).mono fun h => h t x
    simp only [hk, twistD] at bound
    fgrow [bound, me]
  · have me : Ev (m x = G) := (ev_not.mpr hx).mono fun h => min_eq_right (le_of_not_ge h)
    exact ((hs.pd i).nice _).mono (by fgrow [me])

end Seeds
end

/-!
# Trimming the generator and synthesis profiles

We need all symbols compactly supported in an annulus with the right
budget. The launch frame already has annular support, but that can be
too wide to use in the sharper estimates. So we impose another cutoff,
leaving plateau room for everything active.

When cutting a generator (left quantization), we must also correct for
the change in the divergence term. We extract half of this term from
the smooth background and put in half the new one after cutting the
phase. The other rough terms may simply be multiplied by the cutoff.
-/

open scoped TangentTactic Ultra.Grow Ultra.JGrow

open Ultra Micro Stat Stat.D Set Filter
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
  Topology ContDiff
sb_fix_matrix

local notation "X" => V 3
local notation "N" => Freq.N
local notation "G" => knee Freq.N
local notation "K" => capFreq

/-! ## Cutoff -/

def button : ContDiffBump (0 : X) := ⟨1, 2, zero_lt_one, one_lt_two⟩

def trim (n U : ℝ) (ξ : X) : ℝ :=
  button ((U⁻¹ / n) • ξ) - button ((2*U / n) • ξ)

variable {β : Budget} {E : Type}

private theorem inside (ξ : X) (h : ‖ξ‖ ≤ 1) : button ξ = 1 :=
  button.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact h)

theorem outside (ξ : X) (h : 2 ≤ ‖ξ‖) : button ξ = 0 :=
  button.zero_of_le_dist (by rw [dist_zero_right]; exact h)

theorem Encircled.trim_eq {n U : ℝ} {ξ : X} (h : Encircled n U ξ)
    (hn : 0 < n) (hU : 0 < U) :
    trim n U =ᶠ[𝓝 ξ] fun _ => 1 := by
  have h₁ : ‖ξ‖ < n * U := by linarith only [norm_le_rad ξ, h.2, mul_pos hn hU]
  have h₂ : n < ‖ξ‖ * U := by
    have hl : rad ξ ≤ 2 * ‖ξ‖ :=
      (rad_le _).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr
        ⟨by norm_num, by norm_num⟩) (norm_nonneg _))
    linarith [h.1, mul_le_mul_of_nonneg_left hl hU.le]
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h₁),
    (continuous_norm.mul continuous_const).continuousAt.eventually (lt_mem_nhds h₂)] with η a b
  change n < ‖η‖ * U at b
  rw [trim, inside, outside, sub_zero] <;>
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] <;>
    field_simp <;> linarith

private theorem button_jet (ξ : Hy X) : AllJetAt β 1 button ξ := by
  by_cases h : Ev (‖ξ‖ ≤ 2)
  · exact .of_compact (isCompact_closedBall (0 : X) 2)
      (fun _ _ => button.contDiff.contDiffAt) (by simpa using h)
  · apply AllJetAt.zero.congr
    exact (ev_not.mpr h).mono fun h =>
      (continuous_norm.continuousAt.eventually (lt_mem_nhds (not_le.mp h))).mono
        fun _ hl => outside _ hl.le

private theorem trim_supp {n U : ℝ} (hn : 0 < n) (hU : 4 ≤ U) :
    tsupport (trim n U) ⊆ {ξ | n ≤ 2 * U * ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * U * n} := by
  refine closure_minimal ?_ ((isClosed_le continuous_const
    (continuous_const.mul continuous_norm)).inter
      (isClosed_le continuous_norm continuous_const))
  intro ξ hx
  have hu : 0 < U := by linarith
  have hi : U⁻¹ / n ≤ 2 * U / n := by field_simp; nlinarith
  have hab : ‖(U⁻¹/n) • ξ‖ ≤ ‖(2*U/n) • ξ‖ := by
    simp only [norm_smul]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    gcongr
  constructor <;> by_contra! h <;> apply hx
  · have hi' : ‖(2*U/n) • ξ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp; linarith
    rw [trim, inside _ (hab.trans hi'), inside _ hi', sub_self]

  · have ho : 2 ≤ ‖(U⁻¹/n) • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp; linarith
    rw [trim, outside _ ho, outside _ (ho.trans hab), sub_self]

variable [Freq] {z : Hy Z} {r A B U l : Hy ℝ}

theorem Width.in_trim {ξ : Hy X} (w : Width β U) (h : Ev (ξ ∈ tsupport (trim N U))) :
    ‖ξ‖ ≐[β] N := by
  have he : Ev (N ≤ 2 * U * ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * U * N) := by
    filter_upwards [h, Freq.scale.pos, w.large] with _ h hn hu using trim_supp hn hu h
  ugrow [he, w.cost, Freq.scale.pos]

def pad [SMul ℝ E] (n U : ℝ) (f : Z → E) (z : Z) :=
  trim n U z.ξ • f z

omit [Freq] in
theorem Per.pad_per [SMul ℝ E] {f : Z → E} (h : Per f) (n U : ℝ) :
    Per (pad n U f) := by
  intro z k; unfold pad; rw [h]; simp [Z.ξ, step]

theorem Width.trim_cost (w : Width β U) (hz : ‖z.ξ‖ ≐[β] N) :
    At β z r 1 (fun y => trim N U y.ξ) := by
  apply AllJetAt.sub <;>
    refine AllJetAt.comp_left ?_ (button_jet _) <;>
    simp only [liftAt, stretch, Z.ξ, Prod.snd_add] <;>
    jgrow [w.large, w.cost, hz]

theorem Width.off (w : Width β U) (hz : ¬ ‖z.ξ‖ ≐[β] N) :
    Ev ((fun y : Z => trim N U y.ξ) =ᶠ[𝓝 z] fun _ => 0) := by
  have hn : Ev (z.ξ ∉ tsupport (trim N U)) := ev_not.mpr fun h => hz (w.in_trim h)
  have hc : Continuous Z.ξ := continuous_snd.snd.snd
  exact hn.mono fun h => (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto hc.continuousAt

theorem Width.trimmed (w : Width β U) (hl : Focus β z.ξ l) :
    At β z r l (fun y => trim N U y.ξ) := by
  by_cases hz : ‖z.ξ‖ ≐[β] N
  · exact (w.trim_cost hz).mono (hl.ok hz)
  · exact At.zero.congr (w.off hz)

/-! ## Reading symbol bounds -/

def natural (D : ℝ) (f : Wave.Sym E) (z : Z) : E :=
  f (z.s / D) (z.x, z.ξ)

variable {D : Hy ℝ} {c : Hy Chart}

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (Wave.Sym E)}

theorem Width.padded {g : Hy (Z → E)} (w : Width β U) (hl : Focus β z.ξ l)
    (h : ‖z.ξ‖ ≐[β] N → At β z r A g) :
    At β z r (l * A) (pad N U g) := by
  by_cases hz : ‖z.ξ‖ ≐[β] N
  · exact (w.trimmed hl).smul (h hz)

  · refine At.zero.congr ((w.off hz).mono fun he => ?_)
    filter_upwards [he] with y hy
    rw [pad, hy, zero_smul]

theorem natural_good
    (h : TGoodAt β D N 1 A f (z.s / D) z.x z.ξ) :
    At β z 1 A (natural D f) := by
  have hj : AllJetAt β 1 (fun y : Z => y.2) 0 := by jgrow []
  refine (hj.comp_left h).congr (.of_forall (fun [_] => .of_forall fun y => ?_))
  simp [natural, liftAt, stretch, Z.s, Z.x, Z.ξ, mul_comm, div_eq_mul_inv, add_mul]

private theorem macro_at (h : Wave.Clean c N β A f) (hz : ‖z.ξ‖ ≐[β] N) :
    At β z 1 A (natural c.D f) :=
  natural_good (h.good _ _ _ hz)

private theorem micro_at (hd : D⁻¹ ≲ₛ 1)
    (h : TGoodAt subpow G N G A f (z.s / D) z.x z.ξ) :
    At subpow z G A (natural D f) := by
  let P : Hy (Z → ℝ × PS 3) := fun y => (D⁻¹ * y.s, y.2.2)
  have hj : AllJetAt subpow 1 P 0 := by unfold P Z.s; jgrow [hd]
  have he : Ev ((0 : ℝ × PS 3) = P 0) := .of_forall (by intro; simp [P, Z.s];rfl)
  refine (hj.comp_left (AllJetAt.congr_point h he)).congr
    (.of_forall (fun [_] => .of_forall fun y => ?_))
  simp [natural, liftAt, stretch, P, Z.s, Z.x, Z.ξ, div_eq_mul_inv, add_mul]
  ring_nf

private theorem nat_per (h : Wave.Narrow c N r A f) :
    Ev (Per (natural c.D f)) :=
  (h.band 0).per.mono fun h => Per.of_shift fun _ _ _ _ _ => h _ _ _ _

theorem At.gain {g : Hy (Z → E)} (h : At subpow z r A g) (hb : A ≺ₛ B) :
    At β z r B g :=
  fun k => ⟨(h.jet k).cd, β.of_bound ((h.jet k).bound.trans_strict hb).strict.bound⟩

theorem At.scale {g : Hy (Z → E)} (h : At β z r A g)
    {a : Hy ℝ} (hb : a * A ≲[β] B) :
    At β z r B (fun y => a • g y) :=
  (At.smul (At.const (show ‖a‖ ≲[β] a from Budget.Bound.abs (.refl _))) h).mono hb

/-- Time and spatial directions in deformation coordinates. -/
def dir : Fin 4 → Z := Fin.cases es ex

def index (D : ℝ) : Fin 4 → ℝ := Fin.cases D⁻¹ fun _ => 1

omit [Freq] in
private theorem yd_eq {D : ℝ} (hd : D ≠ 0) {f : Wave.Sym E} {z : Z}
    (h : DifferentiableAt ℝ (natural D f) z) (i : Fin 4) :
    joint (dir i) (natural D f) z = index D i • natural D (Wave.yd i f) z := by
  let P (a : V 4) : Z := (z.u, D * a 0, sp a, z.ξ)
  let b := tx (z.s / D) z.x
  have he : P b = z := by simp [P, b, mul_div_cancel₀ _ hd]

  let v : V 4 := index D i • Pi.single i 1
  have dt : HasTan b v P (0, D * v 0, sp v, 0) := by
    unfold P sp
    tangent_deriv
    simp
  have dt' : HasTan b v P (dir i) := by
    convert dt using 1
    dsimp only [v]
    generalize i = k
    cases k using Fin.cases <;> simp [dir, es, ex, index, hd] <;>
      ext <;> simp [sp, Pi.single_apply]
  have ef : natural D (Wave.yd i f) z = pd i (fun a => natural D f (P a)) b := by
    simp [natural, Wave.yd, P, mul_div_cancel_left₀ _ hd, b]
  rw [ef, pd, ← map_smul]
  symm
  change fderiv ℝ _ _ v = _
  tangent_deriv [dt']

  · rw [he, joint]
  · exact he.symm ▸ h

/-- An improved derivative estimate: one spacetime derivative
need not pay the frequency scale, only the spatial envelope price. -/
structure Kicks (β : Budget) (z : Hy Z) (A m : Hy ℝ) (g : Hy (Z → E)) : Prop where
  jet : At β z G A g
  kick (i : Fin 4) : At β z G (A * m) (joint (dir i) g)

variable {g f' : Hy (Z → E)} {m : Hy ℝ}

private theorem slow_knee : 1 ≲[β] G :=
  β.of_bound knee_high.large.strict.bound

private theorem g_ne : Ev (G ≠ 0) := knee_high.tame.nz

theorem At.kicks (h : At β z 1 A g) (hm : 1 ≲[β] m) : Kicks β z A m g where
  jet := h.rate oneNZ slow_knee
  kick i := by
    have e (a : ℝ) : stretch 1 a (dir i) = dir i := by
      cases i using Fin.cases <;> simp [dir, es, ex, stretch, Z.s, Z.u, Z.x, Z.ξ]
    exact (h.diff_joint oneNZ (by simp only [e]; ugrow [hm])).rate oneNZ slow_knee

theorem Kicks.mono (h : Kicks β z A m g) (hb : A ≲[β] B) :
    Kicks β z B m g :=
  ⟨h.jet.mono hb, fun i => (h.kick i).mono (by ugrow [hb])⟩

private theorem Kicks.around (h : Kicks β z A m g) :
    Ev (∀ᶠ y in 𝓝 z, DifferentiableAt ℝ g y) :=
  (h.jet.cd g_ne 1).mono fun h =>
    (h.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)

theorem Kicks.add (h : Kicks β z A m g) (k : Kicks β z A m f') :
    Kicks β z A m (fun y => g y + f' y) :=
  ⟨h.jet.add k.jet, fun i => ((h.kick i).add (k.kick i)).congr (by
    filter_upwards [h.around, k.around] with _ dh dk
    filter_upwards [dh, dk] with y dy ey
    unfold joint; tangent_deriv <;> [rfl; exact dy; exact ey])⟩

theorem Kicks.smul {a : Hy (Z → ℝ)} (h : Kicks β z A m a) (k : Kicks β z B m g) :
    Kicks β z (A * B) m (fun y => a y • g y) :=
  ⟨h.jet.smul k.jet, fun i => At.congr (At.add ((h.jet.smul (k.kick i)).mono (by ugrow []))
    (((h.kick i).smul k.jet).mono (by ugrow []))) (by
      filter_upwards [h.around, k.around] with _ dh dk
      filter_upwards [dh, dk] with y dy ey
      unfold joint; tangent_deriv <;> [rw [add_comm]; exact dy; exact ey])⟩

theorem Kicks.time (h : Kicks β z A m g) : At β z G (A * m) (ds g) :=
  h.kick 0

theorem Kicks.space (h : Kicks β z A m g) (i : Fin 3) : At β z G (A * m) (dx i g) :=
  (show At _ _ _ _ (joint (ex i) g) by simpa [dir] using h.kick i.succ).congr
    (h.jet.horiz_joint g_ne _)

private theorem impulse {B' : Hy ℝ} (hd : D⁻¹ ≲ₛ 1) (hd' : Ev (D ≠ 0))
    (h : TGoodAt subpow G N G B f (z.s / D) z.x z.ξ)
    (h' : ∀ i, TGoodAt subpow G N G B' (Wave.yd i f) (z.s / D) z.x z.ξ)
    (le : B ≺ₛ A) (lt : B' ≺ₛ A * m) :
    Kicks β z A m (natural D f) := by
  have j := micro_at hd h
  refine ⟨j.gain le, fun i => ?_⟩
  have hi : index D i ≲ₛ 1 := by
    cases i using Fin.cases <;> simp only [index, Fin.cases_zero, Fin.cases_succ]
    · exact hd
    · exact .refl _
  refine (((micro_at hd (h' i)).scale (a := index D i) (B := B') (by ugrow [hi])).gain lt).congr ?_
  filter_upwards [j.cd g_ne 1, hd'] with _ hj hd
  filter_upwards [hj.eventually (by simp)] with y hy
  exact yd_eq hd (hy.differentiableAt (by simp)) i

end

/-! ## Synthesis -/
open Render EAlg

/-- The launch frame estimates to be used in trimming. -/
structure Reel (β : Budget) (c : Hy Chart) (d : Hy Core) (j : Hy ℤ)
    (f : Hy Wave.Frame) (w : Hy Tensor) (m : Hy (X → ℝ)) (R U : Hy ℝ) : Prop where
  long : Ev (1 ≤ c.D)
  width : Width β U
  halo : Seeds.Halo w R m
  response : Wave.Response c N G R w f
  bright : Wave.Bright c N β (Wave.plane c N d j d.g) (f.J 0)
  left : Wave.Left c N β (Wave.phase c N d.g j) (f.F 0)

/-- Trimmed principal synthesis. -/
def depict (n : ℝ) (c : Chart) (d : Core) (j : ℤ) (U : ℝ) : MS SymIx JetIx :=
  pad n U (natural c.D (Wave.beam c n d j d.g))

/-- Trimmed actual synthesis. -/
def play (n D : ℝ) (f : Wave.Frame) (w : Tensor) (U : ℝ) : MS SymIx JetIx :=
  pad n U (natural D (f.J w))

variable {d : Hy Core} {j : Hy ℤ} {f : Hy Wave.Frame} {w : Hy Tensor}
  {m : Hy (X → ℝ)} {R s u : Hy ℝ}

namespace Reel

variable (p : Reel β c d j f w m R U)
include p

theorem slow {b : Budget} : c.D⁻¹ ≲[b] 1 := by ugrow [p.long]

private theorem ΔJ : At β z G N⁻¹ (natural c.D (f.J w - f.J 0)) :=
  (micro_at p.slow ((p.response.ΔJ.band _).good _ _)).gain p.halo.price

omit p in
private theorem lessN : N⁻¹ ≲[β] 1 := by
  have : 1 ≲[β] N := β.of_bound Freq.large.strict.bound
  ugrow [this]

theorem full : OnRing β u s G 1 (play N c.D f w U) where
  per := (nat_per p.response.J).mono fun h => h.pad_per _ _
  jet x {ξ _} hl := p.width.padded (z := (u, s, x, ξ)) hl fun hz =>
    (((p.ΔJ).mono lessN).add ((macro_at p.bright.full hz).rate oneNZ slow_knee)).eq
      (.of_forall (fun [_] => funext fun _ => (sub_add_cancel ..).symm))

theorem before : Before β G 1 (play N c.D f w U) :=
  ⟨(p.full (u := 0) (s := 0)).per, fun _ hl => p.full.jet _ hl⟩

theorem principal : OnRing β u s 1 1 (depict N c d j U) where
  per := (nat_per p.bright.prin.toNarrow).mono fun h =>
    (h.map Wave.oscillate).pad_per _ _
  jet x {ξ _} hl := p.width.padded (z := (u, s, x, ξ)) hl fun hz =>
    ((macro_at p.bright.full hz).sub ((macro_at p.bright.lower hz).mono lessN)).eq
      (.of_forall (fun [_] => funext fun _ => (sub_sub_cancel ..).symm))

theorem read {q : Hy (Z → ℝ)} (h : OnRing β u s 1 1 q) :
    Readout β u s G q (depict N c d j U) (play N c.D f w U) := by
  refine ⟨h, p.principal, p.full, ⟨?_, fun x {ξ l} hl => ?_⟩⟩
  · filter_upwards [(p.principal (u := u) (s := s)).per, (p.full (u := u) (s := s)).per]
      with _ h g using g.sub h
  · refine (p.width.padded (z := (u, s, x, ξ)) hl fun hz =>
      p.ΔJ.add ((macro_at p.bright.lower hz).rate oneNZ slow_knee)).eq (.of_forall ?_)
    intro _
    funext y
    simp only [play, depict, pad, natural, Wave.beam, Pi.sub_apply, sub_add_sub_cancel, smul_sub]

end Reel

/-! ## Correcting the divergence -/

abbrev EdgeMat := Matrix SymIx SymIx ℂ
abbrev Edge := Z → EdgeMat

section

omit [Freq]

def aim (n : ℝ) (c : Chart) (d : Core) (j : ℤ) (z : Z) : ℝ :=
  -c.D⁻¹ * natural c.D (Wave.phase c n d.g j) z

/-- Trimmed generator phase. -/
def lead (n : ℝ) (c : Chart) (d : Core) (j : ℤ) (U : ℝ) : Z → ℝ :=
  pad n U (aim n c d j)

/-- Half divergence term of a phase. -/
def share (p : Z → ℝ) (z : Z) : EdgeMat :=
  div p z • ((1 / 2 : ℝ) • 1)

/-- Smooth-background subprincipal, removing the divergence. -/
def remain (n : ℝ) (c : Chart) (d : Core) (j : ℤ) (f : Wave.Frame) (z : Z) : EdgeMat :=
  c.D⁻¹ • natural c.D (fun t a => f.F 0 t a +
      (Complex.I * Wave.phase c n d.g j t a) • 1) z -
    share (aim n c d j) z

/-- Generator perturbation due to metric insertion, on natural time. -/
def echo (D : ℝ) (f : Wave.Frame) (w : Tensor) (z : Z) : EdgeMat :=
  D⁻¹ • natural D (f.F w - f.F 0) z

/-- Corrected subprincipal for launch. -/
def fin (n : ℝ) (c : Chart) (d : Core) (j : ℤ) (f : Wave.Frame) (w : Tensor) (U : ℝ)
    (z : Z) : EdgeMat :=
  (pad n U (remain n c d j f) z + share (lead n c d j U) z) + pad n U (echo c.D f w) z

private theorem Per.share_per {p : Z → ℝ} (h : Per p) : Per (share p) :=
  h.div_per.map (· • ((1 / 2 : ℝ) • 1))

private theorem share_eq {p q : Z → ℝ} {z : Z} (h : p =ᶠ[𝓝 z] q) :
    share p z = share q z := by
  unfold share div
  congr 1
  exact Finset.sum_congr rfl fun _ _ =>
    (horiz_congr (horiz_congr h _) _).eq_of_nhds

theorem Encircled.pad_germ [MulAction ℝ E] {n U : ℝ} {z : Z}
    (h : Encircled n U z.ξ) (hn : 0 < n) (hu : 0 < U) (f : Z → E) :
    pad n U f =ᶠ[𝓝 z] f := by
  have hc : Continuous Z.ξ := continuous_snd.snd.snd
  filter_upwards [hc.continuousAt.eventually (h.trim_eq hn hu)] with y hy
  rw [pad, hy, one_smul]

theorem Encircled.fin_exact {n U : ℝ} {z : Z} (h : Encircled n U z.ξ) (hn : 0 < n) (hu : 0 < U)
    (c : Chart) (d : Core) (j : ℤ) (f : Wave.Frame) (w : Tensor) :
    gen (lead n c d j U) (fin n c d j f w U) z = c.D⁻¹ • natural c.D (f.F w) z := by
  have he : lead n c d j U =ᶠ[𝓝 z] aim n c d j := h.pad_germ hn hu _
  rw [gen, imaginary, fin, he.eq_of_nhds, share_eq he, (h.pad_germ hn hu _).eq_of_nhds,
    (h.pad_germ hn hu _).eq_of_nhds, remain, sub_add_cancel]
  simp only [aim, echo, natural, Pi.sub_apply]
  module

private theorem horiz_scale (r : ℝ) (g : Z → ℝ) (v : PS 3) :
    horiz v (r • g) = r • horiz v g := by
  funext z
  change fderiv ℝ (r • slice g z.u z.s) _ _ = _
  rw [fderiv_const_smul_field]; rfl

private theorem div_aim (n : ℝ) (c : Chart) (d : Core) (j : ℤ) (z : Z) :
    div (aim n c d j) z =
      -c.D⁻¹ * natural c.D (Wave.divξ (Wave.phase c n d.g j)) z := by
  rw [natural, Wave.divξ, Finset.mul_sum]
  change div (-c.D⁻¹ • natural c.D (Wave.phase c n d.g j)) z = _
  unfold div dx dk
  simp only [horiz_scale]
  rfl

def selfPart (e : Edge) : Edge :=
  fun z => e z + (e z)ᴴ

private theorem fin_balance (n : ℝ) (c : Chart) (d : Core) (j : ℤ) (f : Wave.Frame)
    (w : Tensor) (U : ℝ) :
    balance (fin n c d j f w U) (div (lead n c d j U)) =
      fun z => pad n U (selfPart (remain n c d j f)) z + pad n U (selfPart (echo c.D f w)) z := by
  funext z
  simp only [balance, fin, pad, selfPart, share, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
  module

abbrev Dry := Matrix SymIx SymIx ℝ

def castMat : Dry →L[ℝ] EdgeMat :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => M.map Complex.ofReal
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp
  }

def waveMat : Dry →L[ℝ] EdgeMat :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => Complex.I • castMat (M - Mᵀ)
    map_add' := by intros; rw [Matrix.transpose_add, add_sub_add_comm, map_add, smul_add]
    map_smul' := by intros; rw [Matrix.transpose_smul, ← smul_sub, map_smul, smul_comm]; rfl
  }

private theorem split (r h v : ℝ) (F : EdgeMat) :
    let T := r • (F + (Complex.I * h) • 1) - (-r * v) • ((1/2 : ℝ) • (1 : EdgeMat))
    T + Tᴴ = r • castMat ((F + Fᵀ).map Complex.re + v • 1) +
      r • waveMat (F.map Complex.im + h • 1) := by
  have ec (M : Dry) : castMat M = M.map Complex.ofReal := rfl
  have ew (M : Dry) : waveMat M = Complex.I • castMat (M - Mᵀ) := rfl
  ext i k : 1
  apply Complex.ext <;>
    by_cases he : i = k <;>
    simp [ew, ec, he, eq_comm] <;> ring
end

private theorem At.share_cost {p : Hy (Z → ℝ)} (h : At β z 1 (l * N) p) :
    At β z 1 l (share p) :=
  h.div_cost.copy _

namespace Reel

variable (p : Reel β c d j f w m R U)
include p

private theorem aim_at (hz : ‖z.ξ‖ ≐[β] N) :
    At β z 1 N (aim N c d j) :=
  (macro_at p.left.ham hz).scale (by ugrow [])

private theorem aim_per : Ev (Per (aim N c d j)) :=
  (nat_per p.left.ham.toNarrow).mono fun h => h.map (-c.D⁻¹ * ·)

theorem lead_cost (hl : Focus β z.ξ l) :
    At β z 1 (l * N) (lead N c d j U) :=
  p.width.padded hl (fun hz => p.aim_at hz)

theorem lead_per : Ev (Per (lead N c d j U)) :=
  p.aim_per.mono fun h => h.pad_per _ _

private theorem stay_per : Ev (Per (remain N c d j f)) := by
  filter_upwards [nat_per p.left.lower.toNarrow, p.aim_per] with _ h g
  exact (h.map (c.D⁻¹ • ·)).sub g.share_per

private theorem remain_at (hz : ‖z.ξ‖ ≐[β] N) :
    At β z 1 1 (remain N c d j f) :=
  ((macro_at p.left.lower hz).scale (by ugrow [])).sub
    (((p.aim_at hz).mono (by ugrow [])).share_cost)

private theorem sym_at (hz : ‖z.ξ‖ ≐[β] N) :
    At β z 1 N⁻¹ (selfPart (remain N c d j f)) := by
  refine At.eq (At.add (((macro_at p.left.sym hz).map castMat).scale (a := c.D⁻¹)
      (by ugrow [lessN (β := β)]))
    (((macro_at p.left.im hz).map waveMat).scale (a := c.D⁻¹) (by ugrow []))) (.of_forall ?_)
  intro _
  funext y
  rw [selfPart, remain, share, div_aim]
  exact split _ _ _ _

theorem m_one {b : Budget} (x : Hy X) : 1 ≲[b] m x := by ugrow [p.halo.lower x]

private theorem echo_per : Ev (Per (echo c.D f w)) :=
  (nat_per p.response.ΔF).mono fun h => h.map (c.D⁻¹ • ·)

private theorem echo_size : Kicks β z 1 (m z.x) (echo c.D f w) := by
  have hz := p.response.pulse (z.s / c.D) z.x _ (p.m_one _) (p.halo.dome _ _) z.ξ
  refine (Kicks.smul ((At.const (show ‖c.D⁻¹‖ ≲[β] 1 from p.slow.abs)).kicks (p.m_one _))
    (impulse p.slow (by ugrow [p.long]) ((p.response.ΔF.band _).good _ _) hz.1 (A := 1)
      (by ugrow [p.halo.price, p.halo.lower z.x])
      (by ugrow [p.halo.price, p.halo.lower z.x]))).mono (by ugrow [])

private theorem echo_sym :
    At β z G (m z.x / N) (selfPart (echo c.D f w)) := by
  have hz := p.response.pulse (z.s / c.D) z.x _ (p.m_one _) (p.halo.dome _ _) z.ξ
  refine (((micro_at p.slow hz.2.2).scale (a := c.D⁻¹) (B := R * m z.x)
    (by ugrow [p.long])).gain (by ugrow [p.halo.price, p.halo.lower z.x])).eq
      (.of_forall ?_)
  intro _
  funext y
  rw [selfPart, echo, Matrix.conjTranspose_smul, star_trivial, ← smul_add]
  rfl

theorem fin_per : Ev (Per (fin N c d j f w U)) := by
  filter_upwards [p.stay_per, p.lead_per, p.echo_per] with _ a b c
  exact ((a.pad_per _ _).add b.share_per).add (c.pad_per _ _)

theorem fin_kicks (hl : Focus β z.ξ l) :
    Kicks β z l (m z.x) (fin N c d j f w U) :=
  Kicks.add ((((p.width.padded hl p.remain_at).mono (by ugrow [])).add
      (p.lead_cost hl).share_cost).kicks (p.m_one _))
    ((((p.width.trimmed hl).kicks (p.m_one _)).smul p.echo_size).mono (by ugrow []))

theorem initial :
    Initial β G m (lead N c d j U) (fin N c d j f w U) where
  per := p.fin_per
  jet _ hl := (p.fin_kicks hl).jet
  time _ hl := (p.fin_kicks hl).time
  space _ hl := (p.fin_kicks hl).space
  balanced {z l} _ hl := by
    simp only [fin_balance]
    exact At.add (((p.width.padded hl p.sym_at).rate oneNZ slow_knee).mono
        (by ugrow [p.halo.lower z.x]))
      (p.width.padded hl (fun _ => p.echo_sym))

theorem playGen :
    OnRing β u s G N (gen (lead N c d j U) (fin N c d j f w U)) where
  per := by
    filter_upwards [p.lead_per, p.fin_per] with _ a b using a.gen_per b
  jet x {ξ l} hl :=
    ((p.lead_cost hl).skew.rate oneNZ slow_knee).add
      ((p.fin_kicks hl).jet.mono (by ugrow [lessN (β := β), nz]))

end Reel

/-! ## Small shear

The slopes are small, but only over level one. This does *not*
let us absorb sharp constants in testing shallowness: we must
bound phase velocities at level one. First use duality and
positive homogeneity to do this for uncut roots; then note that
scaled bump cutoffs preserve Lipschitz bounds uniformly.
-/

section

open Bichar

omit [Freq]

private theorem lag {M : Mat 4 4} (h : Sliced M) (p q : X) :
    ham M (p-q) ≤ ham M p - ham M q := by
  have ex : ∃ v : X, v ≠ 0 ∧ p ⬝ᵥ Bichar.vel M v = ham M p := by
    by_cases hp : p = 0
    · obtain ⟨v, hv⟩ := exists_ne (0:X)
      exact ⟨v, hv, by simp [hp]⟩
    · exact ⟨p, hp, dot_vel h hp⟩
  obtain ⟨v, hv, e⟩ := ex
  have support (x : X) : ham M x ≤ x ⬝ᵥ Bichar.vel M v := by
    by_cases hx : x = 0
    · simp [hx]
    have hx := (wav_spec h hx).mono h _ (tang_causal h hv)
    rw [tang, dot_tx, wav_time, sp_wav] at hx
    linarith
  refine (support _).trans ?_
  rw [sub_dotProduct, e]
  linarith [support q]

local notation "L" => Budget.level 1

private theorem ham_coord {x : Mat 4 4 × X} (h : Sliced x.1) (hx : x.2 ≠ 0) :
    ContinuousAt (fun z : Mat 4 4 × X => ham z.1 z.2) x :=
  (cd_ham (n := 0) h hx).continuousAt

private theorem halo_price {E : Type} [TopologicalSpace E] {x : Hy E} {s : Set E}
    (h : Halo 1 s x) (f : E → ℝ) (hc : ∀ a ∈ s, ContinuousAt f a) : f x ≲[L] 1 := by
  have hb := (h.map hc (mapsTo_univ _ _)).bound
  ugrow [hb]

private theorem sound_speed {M : Hy (Mat 4 4)} (hm : Halo 1 {m | Sliced m} M)
    (p : Hy X) : ham M p ≲[L] ‖p‖ := by
  by_cases hp : Ev (p = 0)
  · exact .of_ev_eq (hp.mono fun e => by simp [e])
  let q : Hy X := ‖p‖⁻¹ • p
  have ne := (ev_not.mpr hp).mono norm_ne_zero_iff.mpr
  have he : Ev (‖q‖ = 1) := ne.mono fun n => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ n]
  have hq : Halo 1 {p | p ≠ 0} q :=
    (Halo.univ_of_norm (.of_ev_eq he)).punctured (by ugrow [he])
  have hb := halo_price (hm.prod hq) (fun z => ham z.1 z.2)
    (fun x h => ham_coord (x := x) h.1 h.2)
  have e : Ev (ham M p = ‖p‖ * ham M q) := ne.mono fun n => by
    rw [← ham_smul _ _ (norm_nonneg _), smul_smul, mul_inv_cancel₀ n, one_smul]
  ugrow [hb, e]

private theorem sound_lip {M : Hy (Mat 4 4)} (hm : Halo 1 {m | Sliced m} M)
    (hs : Ev (Sliced M)) (p q : Hy X) :
    ham M p - ham M q ≲[L] ‖p-q‖ := by
  have he : Ev (|ham M p - ham M q| ≤ |ham M (p-q)| + |ham M (q-p)|) :=
    hs.mono fun h => by
      rw [abs_le]
      exact ⟨(neg_le_neg (le_add_of_nonneg_right (abs_nonneg _))).trans
          ((neg_abs_le _).trans (lag h p q)), by
        rw [← neg_sub (ham M q)]
        exact (neg_le_neg (lag h q p)).trans
          ((neg_le_abs _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
  have hr := sound_speed hm (q-p)
  simp only [fun [UIdx] => norm_sub_rev q p] at hr
  ugrow [he, (sound_speed hm (p-q)).abs.add hr.abs]

theorem root_lip (ctx : Context d) (hc : Ev c.Works) {y : Hy (V 4)}
    (hy : Ev (y ∈ c.zone 1)) (j : Hy ℤ) (p q : Hy X) :
    c.root d.g j y p - c.root d.g j y q ≲[L] ‖p-q‖ := by
  have hx : Ev (c.phys j y ≠ 0) := by
    filter_upwards [hc, hy] with _ hc hy using hc.phys_ne hy j
  let M : Hy (Mat 4 4) := EAlg.mat (d.g (c.phys j y))
  have hm : Halo 1 {m | Sliced m} M :=
    (ctx.halo hx).map (fun _ _ => EAlg.mat.continuous.continuousAt) (fun _ h => h)
  have hs : Ev (Sliced M) := by
    filter_upwards [ctx.sound, hx] with _ h hx using h.choose_spec.base.good _ hx
  have hl := sound_lip hm hs (c.B⁻¹ • p) (c.B⁻¹ • q)
  simp only [← smul_sub, norm_smul] at hl
  have hr : c.tau (y 0) * (sp y ⬝ᵥ (p-q)) ≲[L] ‖p-q‖ := by
    have hed : Ev (|sp y ⬝ᵥ (p-q)| ≤ rad (sp y) * rad (p-q)) :=
      .of_forall (abs_dotProduct_le ..)
    have het : Ev (|c.tau (y 0)| < 1) := .of_forall (c.abs_tau_lt _)
    have he : Ev (‖sp y‖ ≤ 1/8) := by
      filter_upwards [hc, hy] with _ hc hy using hc.norm_sp hy
    ugrow [hed, het, he, rad_order (b := L) (sp y), rad_order (b := L) (p-q)]
  refine Budget.Bound.trans (.of_ev_eq (.of_forall ?_))
    ((hl.trans (by ugrow [hc.mono Chart.Works.bLarge])).sub hr)
  intro _
  rw [Chart.root, Chart.root, sub_sub_sub_comm, ← mul_sub, ← dotProduct_sub]

theorem root_zero (c : Chart) (d : Core) (j : ℤ) (y : V 4) : c.root d.g j y 0 = 0 := by
  simp [Chart.root]

/-- Velocity bound at level one (earlier than sharp). -/
structure Mild (g : Hy (X → ℝ)) : Prop where
  zero : Ev (g 0 = 0)
  lip (p q : Hy X) : g p - g q ≲[L] ‖p-q‖

variable {g g' : Hy (X → ℝ)}

theorem root_mild (ctx : Context d) (hc : Ev c.Works) {y : Hy (V 4)}
    (hy : Ev (y ∈ c.zone 1)) (j : Hy ℤ) : Mild (c.root d.g j y) :=
  ⟨.of_forall (root_zero ..), root_lip ctx hc hy j⟩

theorem Mild.size (h : Mild g) (p : Hy X) : g p ≲[L] ‖p‖ := by
  have hb := h.lip p 0
  simp only [sub_zero] at hb
  exact .trans (.of_ev_eq (h.zero.mono fun h => by rw [h, sub_zero])) hb

private theorem Mild.congr (h : Mild g) (e : Ev (g = g')) : Mild g' where
  zero := by filter_upwards [e, h.zero] with _ e h using e ▸ h
  lip p q := .trans (.of_ev_eq (e.mono fun e => by rw [e])) (h.lip p q)

private theorem Mild.bump_left (h : Mild g) (b : Hy ℝ) (p q : Hy X)
    (hp : Ev (‖b • p‖ < 2)) :
    button (b • p) * g p - button (b • q) * g q ≲[L] ‖p-q‖ := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    button.hasCompactSupport button.contDiff (show (1 : ℕ∞ω) ≠ 0 by simp)

  have hl : Ev (dist (button (b • p)) (button (b • q)) ≤ C * dist (b • p) (b • q)) :=
    .of_forall (hC.dist_le_mul _ _)
  have hq : Ev (0 ≤ button (b • q) ∧ button (b • q) ≤ 1) :=
    .of_forall ⟨button.nonneg, button.le_one⟩
  simp only [dist_eq_norm, ← smul_sub, norm_smul] at hp hl
  refine Budget.Bound.trans (.of_ev_eq (.of_forall (sub_add_sub_cancel _
    (button (b • q) * g p) _).symm)) ?_
  simp only [← sub_mul, ← mul_sub]
  ugrow [hp, hl, hq, h.size p, h.lip p q]

private theorem Mild.bump (h : Mild g) (b : Hy ℝ) (p q : Hy X) :
    button (b • p) * g p - button (b • q) * g q ≲[L] ‖p-q‖ := by
  by_cases hp : Ev (‖b • p‖ < 2)
  · exact h.bump_left b p q hp
  by_cases hq : Ev (‖b • q‖ < 2)
  · simpa only [neg_sub, fun [UIdx] => norm_sub_rev q p] using (h.bump_left b q p hq).neg
  refine .trans (.of_ev_eq ?_) .zero
  filter_upwards [ev_not.mpr hp, ev_not.mpr hq] with _ hp hq
  rw [outside _ (not_lt.mp hp), outside _ (not_lt.mp hq), zero_mul, zero_mul, sub_self]

private theorem Mild.trimmed (h : Mild g) (n U : Hy ℝ) :
    Mild (fun p => trim n U p * g p) where
  zero := h.zero.mono fun e => by rw [e, mul_zero]
  lip p q := by
    refine .trans (.of_ev_eq (.of_forall ?_)) ((h.bump (U⁻¹/n) p q).sub (h.bump (2*U/n) p q))
    intro _
    rw [trim, trim, sub_mul, sub_mul, sub_sub_sub_comm]

private theorem soft_root (ctx : Context d) (hc : Ev c.Works) (y : Hy (V 4)) (j : Hy ℤ) :
    Mild (fun p => -(c.cut (1/2) (3/4) y * c.root d.g j y p)) where
  zero := .of_forall (by intro; rw [root_zero, mul_zero, neg_zero])
  lip p q := by
    simp only [neg_sub_neg, ← mul_sub]
    by_cases hz : Ev (c.cut (1/2) (3/4) y = 0)
    · exact .trans (.of_ev_eq (hz.mono fun h => by rw [h, zero_mul])) .zero
    have hy : Ev (y ∈ c.zone 1) := by
      have hw : Chart.Width (1/2) (3/4) := by constructor <;> norm_num
      filter_upwards [hc, ev_not.mpr hz] with _ hc hz using hc.cut_zone hw hz
    have hv : Ev (0 ≤ c.cut (1/2) (3/4) y ∧ c.cut (1/2) (3/4) y ≤ 1) :=
      .of_forall ⟨c.cut_nonneg _ _ _, c.cut_le_one _ _ _⟩
    have hl := root_lip ctx hc hy j q p
    simp only [fun [UIdx] => norm_sub_rev q p] at hl
    ugrow [hv, hl]

def fiber (p : Z → ℝ) (z : Z) (ξ : X) : ℝ := p (z.u, z.s, z.x, ξ)

private theorem Mild.grad (h : Mild g) (x v : Hy X) :
    fderiv ℝ g x v ≲[L] ‖v‖ := by
  obtain ⟨C, hC, hp, hg⟩ := (Budget.level 1).uniform (fun _ => True)
    (fun z : X × X => g z.1 - g z.2) (fun z => ‖z.1-z.2‖) (fun z _ => h.lip _ _)
  have hd : Ev (|fderiv ℝ g x v| ≤ C * ‖v‖) := by
    filter_upwards [hp, hg] with _ hp hg
    have hl : LipschitzWith ⟨C, hp.le⟩ g := LipschitzWith.of_dist_le_mul fun a b => by
      simpa [dist_eq_norm] using! hg (a, b) trivial
    exact (fderiv ℝ g x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hl) v
  ugrow [hd, (Budget.level 1).bound_one.mpr hC, hp]

theorem fiber_der {p : Z → ℝ} {z : Z} (hp : DifferentiableAt ℝ p z) (v : X) :
    fderiv ℝ (fiber p z) z.ξ v = joint (vert v) p z := by
  unfold fiber; tangent_deriv <;> [rfl; exact hp]

theorem n_slope {h : X → ℝ} {z : Z} (hh : DifferentiableAt ℝ h z.x) :
    n h z = slope h z.x := by
  funext i
  unfold n dx horiz slice space Z.x; tangent_deriv <;> [rfl; exact hh]

variable {h : Hy (X → ℝ)}

theorem Near.height (hh : Near h) : Height sharp h :=
  ⟨hh.jet, hh.per.mono fun h => Per.of_shift fun _ _ _ _ _ => h _ _⟩

theorem Near.diff (hh : Near h) (x : Hy X) : Ev (DifferentiableAt ℝ h x) :=
  (hh.jet x 1).cd.mono fun h => h.differentiableAt (by simp)

theorem Near.small (hh : Near h) (z : Hy Z) : ‖n h z‖ ≺[L] 1 :=
  Budget.Bound.trans_strict (.of_ev_eq ((hh.diff z.x).mono fun hd =>
    congrArg norm (n_slope hd))) (hh.flat _)

private theorem Near.slope_ok (hh : Near h) {p : Hy (Z → ℝ)} {z : Hy Z}
    (mild : Mild (fiber p z)) (hd : Ev (DifferentiableAt ℝ p z)) :
    Ev (|normal h p z| ≤ 1/4) := by
  have e : Ev (fderiv ℝ (fiber p z) z.ξ (n h z) = normal h p z) :=
    hd.mono fun h => (fiber_der h _).trans (joint_nv _ h)
  ugrow [mild.grad z.ξ (n h z), e, hh.small z]

private theorem Near.ratio_ok (hh : Near h) {p : Hy (Z → ℝ)} {z : Hy Z}
    (mild : Mild (fiber p z)) : Ev (|p z| * ‖n h z‖ ≤ ‖z.ξ‖ / 4) := by
  have he : p z ≲[L] ‖z.ξ‖ := mild.size _
  ugrow [he, hh.small z]

theorem Mild.injective (hm : Mild g) {v : Hy X} (hv : ‖v‖ ≺[L] 1) :
    Ev (Function.Injective (fun p => p - g p • v)) := by
  refine ev_forall.mpr fun p => ev_forall.mpr fun q => ev_imp.mpr fun h => ?_
  have e : Ev (‖p-q‖ = ‖g p - g q‖ * ‖v‖) :=
    h.mono fun h => by rw [← norm_smul, sub_smul, sub_eq_sub_iff_sub_eq_sub.mp h]
  have ez : Ev (‖p-q‖ = 0) := by ugrow [e, hm.lip p q, hv]
  exact ez.mono fun e => sub_eq_zero.mp (norm_eq_zero.mp e)

end

variable {h : Hy (X → ℝ)}

variable [Later]

private theorem mild_lead (ctx : Context d) (hc : Chart.Valid c) (w : Width sharp U)
    (z : Hy Z) (j : Hy ℤ) :
    Mild (fiber (lead N c d j U) z) := by
  refine ((soft_root ctx hc.works (Cyl.wrap (tx (z.s / c.D) z.x)) j).trimmed N U).congr ?_
  simp only [funext_iff]
  refine ev_forall.mpr fun ξ => ?_
  simp only [fiber, lead, pad, aim, natural, smul_eq_mul, Z.ξ, Z.x, Z.s]
  by_cases ht : Ev (trim N U ξ = 0)
  · exact ht.mono fun h => by rw [h, zero_mul, zero_mul]
  have hz := w.in_trim ((ev_not.mpr ht).mono fun h => subset_tsupport _ h)
  have ann := Wave.ann_of_mid hc Freq.high zero_lt_one
    (hz.mono (Chart.sharp_le_mid c))
  filter_upwards [hc.works, ann] with _ hc h

  have e := (Wave.phase_germ (z := (z.x, ξ)) d.g j (z.s / c.D) h).eq_of_nhds
  simp only [Function.uncurry_apply_pair, Z.s, Z.x] at e
  rw [e, Chart.ham]
  have hp := hc.dPos
  field_simp

theorem Reel.shallow (p : Reel sharp c d j f w m R U)
    (ctx : Context d) (hc : Chart.Valid c) (hh : Near h) :
    Shallows sharp h (lead N c d j U) where
  high := hh.height
  slight := by
    let g : Hy (Z → ℝ) := lead N c d j U
    have he : Ev (∀ z, ContDiffAt ℝ 5 (space h) z ∧ ContDiffAt ℝ 5 g z ∧
        |normal h g z| ≤ 1/4 ∧ |g z| * ‖n h z‖ ≤ ‖z.ξ‖ / 4) := by
      refine ev_forall.mpr fun z => ?_
      have atz := p.lead_cost (z := z) Focus.one
      have mild := mild_lead ctx hc p.width z j
      refine Filter.Eventually.and ?_ ((atz.cd oneNZ 5).and
        ((hh.slope_ok mild (atz.diff oneNZ)).and (hh.ratio_ok mild)))
      exact (hh.jet z.x 5).cd.mono fun h =>
        h.comp _ contDiffAt_id.snd.snd.fst
    exact he.mono fun h => ⟨fun z => (h z).1, fun _ => (h _).2.1,
      fun _ => (h _).2.2.1, fun _ => (h _).2.2.2⟩
  per₀ := p.lead_per
  jet₀ _ hl := p.lead_cost hl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal
