module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.Emit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBump
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.WP
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot

/-!
# Outgoing expansion and comparison

We need a sharp outgoing asymptotic rule with bounds valid even when
the density has only a globally bad price. We use the full stationary
phase expansion, localizable to a single jet (while its remainder,
badly priced, is arbitrarily small).

Here:

* expansion (`series_out`), sharp transfer wave to kernel (`local_vol`)
* variation (`variation_kernel`, `compare_kernel`)
* plot inheritance (`Family`, fixed geometry, narrow-band criterion)

Internal material; `API` finishes the proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret

set_option autoImplicit false

noncomputable section
open scoped Dominance Price

section
open scoped VDom

open Wave
open Ep (K l)
open Filter Topology
open scoped ContDiff Accelerate FastAdditive Like

variable {ι : Type} [Fintype ι] {a b c d e : ℝ} {p : ℋ (LinearEq ι)} {g : ℋ Front}
  {x : ℋ (X 4)} {J : ℋ (Leaf → ℂ)}

/-! ## Reordered arguments for stationary phase -/

abbrev Fiber := ℝ × ℝ

def tile (J : Leaf → ℂ) (y : X 4 × Fiber) : ℂ := J ((y.1, y.2.1), y.2.2)

def panel (J : Leaf → ℂ) (x : X 4) (z : Fiber) : ℂ := tile J (x, z)

def pairWord (j : ℕ) : List (Unit ⊕ Unit) :=
  List.replicate j (.inl ()) ++ List.replicate j (.inr ())

def coeff (L : ℝ) (j : ℕ) : ℂ := (Complex.I / (L : ℂ)) ^ j / j.factorial

/-- One term of the asymptotic series (without the 2π factor).
Using joint derivatives on purpose: they coincide with the slice derivatives
where needed, and are immediately estimated. -/
def moment (L : ℝ) (J : Leaf → ℂ) (j : ℕ) (x : X 4) : ℂ :=
  coeff L j * pds ((pairWord j).map Sum.inr) (tile J) (x, 0)

def circle : ℂ := 2 * Real.pi

def series (L : ℝ) (J : Leaf → ℂ) (n : ℕ) (x : X 4) : ℂ :=
  circle * ∑ j ∈ Finset.range n, moment L J j x

lemma tile_sym {z : ℋ Fiber} (hj : K.Sym d b J ((x, z.1), z.2)) :
    K.Sym d b (tile J) (x, z) := by
  have h := idW d (x, z)
  exact ((h.fst.prodMk h.snd.fst).prodMk h.snd.snd).kthen hj

lemma panel_sym {z : ℋ Fiber} (hj : K.Sym d b J ((x, z.1), z.2)) :
    K.Sym d b (panel J x) z :=
  ((Gauge.Drift.const x).prodMk (idW d z)).kthen (tile_sym hj)

namespace Setup
variable [Epoch] (hs : Setup e d p g)
include hs

lemma coeff_bd (j : ℕ) : K.Bd (-e*j) (coeff g.L j) := by
  unfold coeff
  have h : K.Bd (-e) (Complex.I / (g.L : ℂ)) := by dominance only [hs.freq]
  exact ((h.pow j).mul (K.const_bd (j.factorial : ℂ)⁻¹)).mono (by price)

lemma moment_sym (hj : K.Sym d b J ((x, 0), 0)) (j : ℕ) :
    K.Sym d (b - 0.9*e*j) (moment g.L J j) x := by
  have h := ((idW d x).prodMk (.const (0 : ℋ Fiber))).kthen
    ((tile_sym (z := 0) hj).kpds ((pairWord j).map Sum.inr))
  refine ((Gauge.Sym.kconst (hs.coeff_bd j)).kmul h).kmono ?_
  simp only [List.length_map, pairWord, List.length_append, List.length_replicate]
  price only [hs.fast, hs.dp]

lemma series_sym (hj : K.Sym d b J ((x, 0), 0)) (n : ℕ) :
    K.Sym d b (series g.L J n) x :=
  (Gauge.Sym.kfixed circle).kmul₀ (.sum _ fun j _ =>
    (hs.moment_sym hj j).kmono (by price only [hs.ep]))

lemma series_first (hj : K.Sym d b J ((x, 0), 0)) (n : ℕ) :
    K.Bd (b - 0.9*e) (series g.L J (n+1) x - circle * J ((x, 0), 0)) := by
  have hz : Ev (moment g.L J 0 x = J ((x, 0), 0)) := by
    evt []
    simp [moment, coeff, pairWord, tile]
  have ht : K.Bd (b - 0.9*e) (∑ j ∈ Finset.range n, moment g.L J (j+1) x) :=
    .sum _ fun j _ => (hs.moment_sym hj (j+1)).kval.mono (by price only [hs.ep])
  refine (((K.const_bd circle).mul ht).mono (by price)).congr ?_
  evt [hz]
  rw [series, Finset.sum_range_succ', hz, mul_add, add_sub_cancel_right]

end Setup

/-! ## Clipping the fiber -/

variable [Epoch]

def guard : ContDiffBump (0 : Fiber) :=
  ⟨9/10, 1, by norm_num, by norm_num⟩

def frame [Cur] (z : Fiber) : Fiber := (flight⁻¹ • z.1, (6 : ℝ)⁻¹ • z.2)

def view [Cur] (y : Leaf) : Fiber := frame (y.1.2, y.2)

def clip [Cur] (J : Leaf → ℂ) (y : Leaf) : ℂ :=
  guard (view y) • J y

lemma continuous_frame [Cur] : Continuous frame := by
  unfold frame; fun_prop

lemma clip_far [Cur] (J : Leaf → ℂ) {y : Leaf} (h : 1 < ‖view y‖) :
    clip J =ᶠ[𝓝 y] (fun _ => 0) := by
  have hc : Continuous view := continuous_frame.comp (continuous_fst.snd.prodMk continuous_snd)
  filter_upwards [hc.norm.continuousAt.eventually (lt_mem_nhds h)] with z hz
  rw [clip, guard.zero_of_le_dist, zero_smul]
  rw [dist_zero_right]
  exact hz.le

lemma frame_norm [Cur] (z : Fiber) (r : ℝ) :
    ‖frame z‖ ≤ r ↔ |z.1| ≤ flight*r ∧ |z.2| ≤ 6*r := by
  simp only [frame, Prod.norm_def, max_le_iff, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos flight_pos, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  rw [inv_mul_le_iff₀ flight_pos, inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 6)]

lemma panel_support [Cur] (J : Leaf → ℂ) (x : X 4) :
    Function.support (panel (clip J) x) ⊆ Set.Icc (-flight) flight ×ˢ Set.Icc (-6) 6 := by
  intro z hz
  have hf : ‖frame z‖ ≤ 1 := by
    by_contra! h
    exact hz ((clip_far J (y := ((x, z.1), z.2)) h).self_of_nhds)
  rw [frame_norm, mul_one, mul_one] at hf
  exact ⟨abs_le.mp hf.1, abs_le.mp hf.2⟩

lemma panel_cp [Cur] (J : Leaf → ℂ) (x : X 4) :
    HasCompactSupport (panel (clip J) x) :=
  .of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) (panel_support ..)

omit [Epoch] in
lemma unbox {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℝ → ℝ → ℂ}
    (hf : ∀ s t, f s t ≠ 0 → s ∈ Set.Icc a b ∧ t ∈ Set.Icc c d) :
    (∫ s in a..b, ∫ t in c..d, f s t) = ∫ s, ∫ t, f s t := by
  have ht (s : ℝ) : (∫ t in c..d, f s t) = ∫ t, f s t := by
    rw [intervalIntegral.integral_of_le hcd, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      fun t h => by_contra fun hn => h (hf s t hn).2
  simp only [ht]
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  have h (t : ℝ) : f s t = 0 := by_contra fun hn => hs (hf s t hn).1
  simp [h]

lemma panel_full [Cur] (g : Front) (J : Leaf → ℂ) (x : X 4) :
    full g (clip J) x =
      (g.L : ℂ) * ∫ s, ∫ t, SP.cis (g.L * s * t) * panel (clip J) x (s, t) := by
  have e (s t : ℝ) : expi (g.L * t * s) • clip J ((x, s), t) =
      SP.cis (g.L * s * t) * panel (clip J) x (s, t) := by
    rw [mul_right_comm g.L]
    rfl
  simp only [full, rawRow, e, Complex.real_smul]
  congr 1
  refine unbox ((neg_nonpos.mpr flight_pos.le).trans flight_pos.le) (by norm_num) ?_
  exact fun s t h => panel_support J x (a := (s, t)) (right_ne_zero_of_mul h)

lemma panel_near [Cur] (J : Leaf → ℂ) (x : X 4) :
    panel (clip J) x =ᶠ[𝓝 0] panel J x := by
  have h0 : ‖frame 0‖ < 9/10 := by norm_num [frame]
  filter_upwards [continuous_frame.norm.continuousAt.eventually (gt_mem_nhds h0)] with z hz
  have hv : guard (view ((x, z.1), z.2)) = 1 :=
    guard.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.le)
  rw [panel, tile, clip, hv, one_smul]
  rfl

variable {y : ℋ Leaf}

lemma view_leaf (hx : Patch y.1.1) (h : Ev (‖view y‖ ≤ 1)) : AtLeaf y := by
  simp only [view, frame_norm, mul_one, Ev.and_iff] at h
  refine ⟨hx, ?_, ⟨_, by norm_num, h.2⟩⟩
  unfold Small
  dominance only [small_flight.bd, h.1]

lemma clip_sym (hd : l ≤ d) (hj : Ev (‖view y‖ ≤ 1) → K.Sym d b J y) :
    K.Sym d b (clip J) y := by
  by_cases h : Ev (‖view y‖ ≤ 1)
  · have hf : K.Bd l flight⁻¹ := by dominance only [flight_mag]
    have hv : K.Wander d 0 view y :=
      .prodMk (((idW d y).fst.snd.ksmul hf).kmono (by price))
        (((idW d y).snd.ksmul (K.const_bd (6 : ℝ)⁻¹)).kmono (by price [lp]))
    have hg := hv.kcutoff guard.hasCompactSupport guard.contDiff
    exact hg.ksmul₀ (hj h)
  · refine Gauge.Sym.zero.congr ?_
    evt [Ev.not_iff.mpr h] with h
    exact clip_far _ (not_le.mp h)

namespace Setup
variable (hs : Setup e d p g)
include hs

lemma clip_kernel (hj : Kernel g d b J) : Kernel g d b (clip J) :=
  ⟨fun _ h => clip_sym hs.ld (fun _ => hj.cap h),
    fun _ _ h => clip_sym hs.ld (fun _ => hj.tail _ h)⟩

lemma clip_panel (hj : Kernel g d b J) (hx : Patch x) (z : ℋ Fiber) :
    K.Sym d b (panel (clip J) x) z :=
  panel_sym (clip_sym hs.ld (fun h => hj.cap (view_leaf hx h)))

lemma clip_same (hj : Kernel g d b J) (hy : AtLeaf y) : J y ≈ₖ clip J y := by
  by_cases h : Lit g (tip g y)
  · have ha : Ev (|y.1.2| ≤ flight * (9/10)) := by
      dominance only [hs.spot_ray_tiny hy.patch hy.small h.1, flight_mag, lp,
        show Ev (0 < flight) from .all flight_pos]
    apply Like.of_eq
    have hη : Ev (|y.2| ≤ 6 * (9/10)) := h.2 _ (by norm_num)
    evt [ha, hη]
    rw [clip, guard.one_of_mem_closedBall, one_smul]
    rw [Metric.mem_closedBall, dist_zero_right, view, frame_norm]
    exact ⟨ha, hη⟩
  · intro c
    have hv : (dark g).leaf y := ⟨hy, h⟩
    exact (hj.tail c hv).kval.sub ((hs.clip_kernel hj).tail c hv).kval

/-- On Out, can use the full rectangle (instead of the variable-limit
integral) and truncate smoothly in it. -/
lemma clip_full (hj : Kernel g d b J) (hx : Out x) :
    demod g (vol g J) x ≈ₖ full g (clip J) x := by
  have hc := hs.clip_kernel hj
  have he : vol g J x ≈ₖ vol g (clip J) x :=
    hs.emit_same (P := .body J) hj.cap (b := b) .zero (.body hc) hx.1
      (fun _ hy => hs.clip_same hj hy) (fun _ _ => .refl)
  exact (he.smul (expi_bd _).modt).trans (hs.vol_full hc hx)

end Setup

/-! ## Stationary phase estimate -/

lemma series_clip (hj : K.Sym d b J ((x, 0), 0)) (L : ℋ ℝ) (n : ℕ) :
    Ev (series L J n x =
      circle * ∑ j ∈ Finset.range n, coeff L j * pds (pairWord j) (panel (clip J) x) 0) := by
  evt [(tile_sym (z := 0) hj).uc (n+n) le_top] with h
  rw [series]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have he : pds (pairWord j) (panel J x) 0 = pds ((pairWord j).map Sum.inr) (tile J) (x, 0) := by
    refine pds_right _ (h.lower ?_)
    simp only [pairWord, List.length_append, List.length_replicate, Nat.cast_le]
    exact add_le_add (Finset.mem_range.mp hj).le (Finset.mem_range.mp hj).le
  rw [pds_congr _ (panel_near J x), he, moment]

namespace Setup
variable (hs : Setup e d p g)
include hs

lemma full_mixed (hj : Kernel g d b J) (hx : Patch x) (n : ℕ) :
    K.Bd (b - 0.9*e*n) (full g (clip J) x - series g.L J n x) := by
  have cost : K.g.Dom (K.val ^ d) (Real.sqrt g.L) := by
    dominance only [hs.freq, hs.pos, hs.fast, hs.ep]
  have cp : Ev (HasCompactSupport (panel (clip J) x)) := by
    apply Ev.all
    intro
    exact panel_cp ..
  have sp := SP.dom_mixed n hs.pos cost cp (hs.clip_panel hj hx)
  have ha : K.Bd (-0.9*e) ((K.val ^ d)^2 / g.L) := by
    dominance only [hs.freq, hs.fast, hs.ep]
  have h := Scale.of_dom_bd sp ((K.pow_mag b).bd.mul (ha.pow n))
  refine (h.mono (by price)).congr ?_
  have hjx : K.Sym d b J ((x, 0), 0) := hj.cap ⟨hx, small_zero, freq_zero⟩
  evt [series_clip hjx g.L n] with he
  rw [panel_full, he]
  rfl

lemma series_out (hj : Kernel g d b J) {u : ℋ (X 4 → ℂ)} (hx : Out x)
    (h : u x ≈ₖ vol g J x) (n : ℕ) :
    K.Bd (b - 0.9*e*n) (demod g u x - series g.L J n x) :=
  (((h.smul (expi_bd _).modt).trans (hs.clip_full hj hx)).sub .refl).bd
    (hs.full_mixed hj hx.1 n)

end Setup

/-! ## Sharp local estimates -/

namespace Setup
variable (hs : Setup e d p g)
include hs

lemma many (a b : ℝ) : ∃ n : ℕ, b - 0.9*e*(n+1 : ℕ) ≤ a := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/(0.9*e))
  have h := (div_lt_iff₀ (by price only [hs.ep])).mp hn
  exact ⟨n, by price only [h, hs.ep]⟩

lemma scalar_local (hj : Kernel g d b J) {u : ℋ (X 4 → ℂ)}
    (hu : ∃ r, Priced e r u) (he : ∀ x : ℋ (X 4), Out x → u x ≈ₖ vol g J x)
    (hx : Out x) (loc : K.Sym d a J ((x, 0), 0)) :
    K.Sym d a (demod g u) x ∧
    K.Bd (a - 0.9*e) (demod g u x - circle * J ((x, 0), 0)) := by
  constructor
  · obtain ⟨a', hu⟩ := hu
    have hd := hs.de
    have hr : Cap Out e a' (demod g u) :=
      fun _ hy => (hs.unspin hy.1).ksmul₀ (hu _ hy.slab)
    refine sym_of_approx (c := e)
      (fun _ hy => hr (hx.near (hs.ld2.trans hd) hy)) ?_
    intro r
    obtain ⟨n, hn⟩ := hs.many r b
    refine ⟨_, b, hs.series_sym loc (n+1), fun y hy => ?_⟩
    have hv := hx.near (hs.ld2.trans hd) hy
    have hl : K.Sym d b J ((y, 0), 0) := hj.cap ⟨hv.1, small_zero, freq_zero⟩
    exact ⟨(hs.series_sym hl _).kcost hd, (hs.series_out hj hv (he _ hv) _).mono hn⟩
  · obtain ⟨n, hn⟩ := hs.many (a - 0.9*e) b
    simpa only [sub_add_sub_cancel] using
      ((hs.series_out hj hx (he _ hx) (n+1)).mono hn).add (hs.series_first loc n)

end Setup

section
variable {J : ℋ (WaveLeaf ι)} {u : ℋ (WaveField ι)}

lemma Kernel.coord (h : Kernel g d b J) (i : ι) :
    Kernel g d b (fun z => J z i) :=
  ((Packed.body h).get i).kernel

namespace Setup
variable (hs : Setup e d p g)
include hs

lemma vol_coord (hj : Kernel g d b J) (hx : Patch x)
    (he : u x ≈ₖ vol g J x) (i : ι) :
    u x i ≈ₖ vol g (fun z => J z i) x :=
  .trans (fun _ => (he.negl _).coord i) (Like.of_eq (hs.emit_get (.body hj) hx i)).symm

/-- Use the expansion for fine transfer on waves. At `x`, only need a
good price on the kernel at one point (jet sense). -/
lemma local_vol (hj : Kernel g d b J) (hu : ∃ r, Priced e r u)
    (he : ∀ x : ℋ (X 4), Out x → u x ≈ₖ vol g J x)
    (hx : Out x) (loc : K.Sym d a J ((x, 0), 0)) :
    K.Sym d a (demod g u) x ∧
    K.Bd (a - 0.9*e) (demod g u x - circle • J ((x, 0), 0)) := by
  obtain ⟨a', hu⟩ := hu
  have ht (i : ι) : ∃ r, Priced e r (fun y => u y i) :=
    ⟨_, fun _ hy => (hu _ hy).apply i⟩
  have hv (i : ι) := hs.scalar_local (hj.coord i) (ht i)
    (fun _ hy => hs.vol_coord hj hy.1 (he _ hy) i) hx (loc.apply i)
  exact ⟨.pi fun i => (hv i).1, .pi fun i => (hv i).2⟩

variable {F : ℋ (WaveDensity ι)}

lemma born_spine (hf : Amp g d b F) (hx : Patch x)
    (loc : K.Sym d a F (g.screen x, 0)) :
    Cap (spine g x).leaf d a (born b p g F) :=
  hs.total_cap Cap.zero hf.cap (hs.spine_crown hx)
    .zero (hf.localize loc (hs.patch_screen hx))

lemma born_local (hf : Amp g d b F) (hu : Sol e p (forcing g F) u)
    (hx : Out x) (loc : K.Sym d a F (g.screen x, 0)) :
    K.Sym d a (demod g u) x ∧
    K.Bd (a - 0.9*e) (demod g u x - circle • born b p g F ((x, 0), 0)) :=
  hs.local_vol (hs.born_kernel hf) hu.reg
    (fun _ hy => hs.born_same hf hu hy.slab) hx
    (hs.born_spine hf hx.1 loc (hs.spine_leaf hx.1))

omit hs [Epoch] in
lemma lead_flow (g : Front) (F : WaveDensity ι) (x : X 4) :
    lead g F x = circle • flow g (fun _ => 0) F ((x, 0), 0) := by
  simp only [lead, flow, seed, stream, divF, tip, divR, divI_eq, Front.divisor, zero_mul,
    add_zero, smul_zero, intervalIntegral.integral_zero, smul_smul, div_eq_mul_inv]
  rfl

end Setup

end

/-! ## Variation in the retarded solve

The sharp variation estimate compares actual solutions; no differentiation
of solution choices is needed. We construct the variation kernel using
the nominal one, apply the same sharp wave-to-kernel rule to both, and compare
their transport on the spine.
-/

variable {J H : ℋ (WaveLeaf ι)} {F G : ℋ (WaveDensity ι)}
  {u v : ℋ (WaveField ι)} {dp : ℋ (LinearEq ι)}
  {P : ℋ (Pack (Val ι))} {A B C : ℝ}

def errorPack (dp : LinearEq ι) (g : Front) (J : WaveLeaf ι) : Pack (Val ι) where
  interior := tErr (varOp dp) g J
  rim := bErr (varOp dp) g J

/-- Varied sources: the variation of the density minus the
contribution from varying the wave operator. -/
def coupled (dp : LinearEq ι) (g : Front) (J : WaveLeaf ι) (G : WaveDensity ι) :
    Pack (Val ι) where
  interior z := -tErr (varOp dp) g J z
  rim v := G v - bErr (varOp dp) g J v

namespace Setup
variable (hs : Setup e d p g)
include hs

lemma error_cap {W : Gates} (hw : Crown g W) (hj : Cap W.leaf d b J)
    (hd : ∀ z : ℋ Leaf, W.leaf z → K.Sym d (c-e) dp z.1.1) :
    Cap W.leaf d (b+c) (errorPack dp g J).interior ∧
    Cap W.edge d (b+c) (errorPack dp g J).rim :=
  ⟨fun _ hz => (hs.tErr_sym (hw.leaf hz)
      (hs.variation_rate (hw.leaf hz).patch (hd _ hz)) (hj hz)).kmono (by price),
    fun _ hv => (hs.bErr_sym (hw.edge hv)
      (hs.variation_rate (hw.edge hv).patch (hd _ (hw.diag hv))) (hj (hw.diag hv))).kmono
        (by price only [hs.ep])⟩

lemma error_pack (hj : Kernel g d b J) (hd : Cap Patch d C dp) :
    Packed g d (b+(C+e)) (errorPack dp g J) := by
  have hd' := hd.mono (by price : C ≤ C+e-e)
  have h := hs.error_cap hs.whole_crown hj.cap (fun _ hz => hd' hz.patch)
  have h' (c : ℝ) := hs.error_cap hs.dark_crown (hj.tail (c-(C+e)))
    (fun _ hz => hd' hz.1.patch)
  exact ⟨⟨h.1, fun c => ((h' c).1).mono (by price)⟩,
    ⟨h.2, fun c => ((h' c).2).mono (by price)⟩⟩

omit hs in
lemma coupled_pack (he : Packed g d a (errorPack dp g J)) (hg : Amp g d a G) :
    Packed g d a (coupled dp g J G) :=
  ⟨⟨he.kernel.cap.neg, fun _ => (he.kernel.tail _).neg⟩,
    ⟨hg.cap.sub he.amp.cap, fun _ => (hg.tail _).sub (he.amp.tail _)⟩⟩

lemma coupled_serve (hj : Kernel g d A J) (he : Packed g d a (errorPack dp g J))
    (hg : Amp g d a G) (hx : Patch x) :
    Ev (serve g (coupled dp g J G) x =
      forcing g G x + (dp x).acc (vol g J) x) := by
  evt [hs.serve_add (coupled_pack he hg) he hx, hs.wave_vol_var hj hx dp] with ha hv
  have h : (coupled dp g J G).add (errorPack dp g J) = Pack.edge G := by
    simp [coupled, Pack.add, errorPack, Pack.edge]
  change _ = serve g (errorPack dp g J) x at hv
  rw [h, serve_edge, ← hv] at ha
  rw [ha, add_assoc, neg_add_cancel, add_zero]

lemma acc_same (hu : Priced e a u) (hv : Priced e b v)
    (h : ∀ x : ℋ (X 4), Slab x → u x ≈ₖ v x) (hx : Slab x)
    (hd : K.Sym d C dp x) :
    (dp x).acc u x ≈ₖ (dp x).acc v x := by
  intro c
  have hr : Priced e (c-C-e-e) (fun y => u y - v y) :=
    (hu.sub hv).renew hs.le_fq (fun _ hx => (h _ hx).negl _)
  have hm := acc_sym (hd.kcost hs.de) (hr _ hx) hs.ep.le
  refine (hm.kval.mono (by price)).congr ?_
  evt [(hu _ hx).uc 2 le_top, (hv _ hx).uc 2 le_top] with hu hv
  exact Coeff.acc_sub _ hu hv

/-- Solve the varied transport system; the resulting wave solves
the varied wave system (the nominal wave in its RHS need only agree
in powers with the one from the nominal kernel). -/
lemma variation_kernel (hf : Amp g d A F) (hg : Amp g d B G)
    (hd : Cap Patch d C dp) (hu : Sol e p (forcing g F) u) :
    ∃ (B' : ℝ) (H : ℋ (WaveLeaf ι)),
      Answer d B' p g (coupled dp g (born A p g F) G) H ∧
      Sol e p (varSource dp g G u) (vol g H) := by
  have hj := hs.born_kernel hf
  have he := (hs.error_pack hj hd).mono (le_max_left _ B)
  have hg' := hg.mono (le_max_right (A+(C+e)) _)
  have hp := coupled_pack he hg'
  have ha := hs.answer hp
  refine ⟨_, _, ha, (hs.solve hp ha).congr ?_⟩
  intro x hx
  refine (Like.of_eq (hs.coupled_serve hj he hg' hx.1)).trans (.add .refl ?_)
  obtain ⟨_, hr⟩ := hu.reg
  obtain ⟨_, hr'⟩ := (hs.born_sol hf).reg
  exact (hs.acc_same hr hr' (fun _ hy => hs.born_same hf hu hy) hx (hd hx.1)).symm

end Setup

/-! ## Comparison on a single ray

The short ODE estimate for the significant transport equation is
elementary: each iteration pays for the subpower coefficients by one
factor of the length.
-/

def reach (g : ℋ Front) (x : ℋ (X 4)) (t : ℋ ℝ) : Prop :=
  Ev (t ∈ Set.uIcc 0 (g.s x))

def point (g : Front) (x : X 4) (t : ℝ) : Leaf := ((g.ray (x, t), 0), 0)

def line (g : Front) (x : X 4) (J : WaveLeaf ι) (t : ℝ) : Val ι :=
  J (point g x t)

def unit (g : Front) (x : X 4) (t : ℝ) : ℂ :=
  Complex.I * g.b (g.ray (x, t))

/-- Significant terms of interior transport on the ray. -/
def transport (p : LinearEq ι) (g : Front) (x : X 4) (f : ℝ → Val ι) (t : ℝ) : Val ι :=
  unit g x t • pd () f t + (baseOp p g).head g (g.ray (x, t)) (f t)

variable {t : ℋ ℝ}

omit [Epoch] in
lemma reach_zero : reach g x 0 := Ev.all Set.left_mem_uIcc

omit [Epoch] in
lemma reach_end : reach g x (g.s x) := Ev.all Set.right_mem_uIcc

omit [Epoch] in
lemma reach.sub (ht : reach g x t) {r : ℋ ℝ} (hr : Ev (r ∈ Set.uIcc 0 t)) :
    reach g x r := by
  unfold reach at *
  evt [ht, hr]
  exact Set.uIcc_subset_uIcc Set.left_mem_uIcc ht hr

namespace Setup
variable (hs : Setup e d p g) (hx : Patch x)
include hs hx

lemma here (ht : reach g x t) : (spine g x).leaf (point g x t) :=
  hs.spine_ray hx ht

lemma unit_mag (ht : reach g x t) : K.Mag 0 (unit g x t) := by
  have hy : Patch (g.ray (x, t)) := (hs.here hx ht).1.patch
  unfold unit
  dominance only [(hs.b_sym hy).kval, hs.b_lo hy]

lemma head_bd (ht : reach g x t) {v : ℋ (Val ι)} (hv : K.Bd a v) :
    K.Bd a ((baseOp p g).head g (g.ray (x, t)) v) :=
  ((hs.head_sym (hs.here hx ht).1 (hs.base_rate (hs.here hx ht).1.patch)
    (Gauge.Sym.kconst hv)).kval).mono (by price)

/-- Errors in the interior and trace control the field. Bootstrap the price
by `gain` thanks to the short segment. -/
lemma ode {f : ℋ (ℝ → Val ι)}
    (hd : ∀ t : ℋ ℝ, reach g x t → Ev (DifferentiableAt ℝ f t))
    (hr : ∀ t : ℋ ℝ, reach g x t → K.Bd b (f t)) (hi : K.Bd a (unit g x 0 • f 0))
    (he : ∀ t : ℋ ℝ, reach g x t → K.Bd a (transport p g x f t))
    (ht : reach g x t) : K.Bd a (f t) := by
  have hi' : K.Bd a (f 0) := by dominance only [hi, hs.unit_mag hx reach_zero]
  refine arch_back (fun c => ∀ t : ℋ ℝ, reach g x t → K.Bd c (f t)) gain_pos b
    (fun _ h _ ht => (hr _ ht).mono h) ?_ t ht
  intro c hc ih t ht
  have len := (hs.spine_small hx ht).bd.sub .zero
  refine nearby (hi'.mono hc) (len.mvt_gap (b := c+gain) ?_) (by unfold gain; price)
  intro s vs
  have hv := ht.sub vs
  refine ⟨pd () f s, (hd _ hv).mono (fun h => h.hasDerivAt), ?_⟩
  unfold transport at he
  vdom [he _ hv, hs.unit_mag hx hv, hs.head_bd hx hv (ih _ hv), hc, gain_pos]

/-! ## Interior and trace equations restricted to the spine -/

lemma line_diff (hj : Kernel g d A J) (ht : reach g x t) :
    Ev (DifferentiableAt ℝ (line g x J) t) :=
  (hs.track_sym hj.cap (hs.spine_leaf hx).1 (hs.spine_small hx ht)).uc.diff le_top

lemma line_deriv (hj : Kernel g d A J) (ht : reach g x t) :
    unit g x t • pd () (line g x J) t ≈ₖ T₀ g J (point g x t) :=
  (hs.track_deriv hj.cap (hs.spine_leaf hx).1 (hs.spine_small hx ht)).smul (hs.unit_mag hx ht).bd.modt

lemma line_end (hj : Kernel g d A J) :
    J ((x, 0), 0) ≈ₖ line g x J (g.s x) :=
  (hj.cap.same_leaf (hs.spine_leaf hx).1 (hs.along_stop (hs.spine_leaf hx).1)).symm

lemma line_zero (hj : Kernel g d A J) :
    unit g x 0 • line g x J 0 ≈ₖ B₀ g J (g.screen x, 0) := by
  have he : point g x 0 ≈ₖ diag g (g.screen x, 0) :=
    .prod (.prod .refl (Like.symm (hs.ray_s _ hx _ small_zero))) .refl
  simp only [B₀, Front.divisor, zero_mul, add_zero]
  exact ((hj.cap.same_leaf (hs.here hx reach_zero).1 he.symm).symm).smul (hs.unit_mag hx reach_zero).bd.modt

/-- Interior equation on the spine: we can drop all but the significant terms. -/
lemma line_residual (ha : Answer d A p g P J)
    (hj : Cap (spine g x).leaf d b J) (ht : reach g x t) :
    K.Bd (b - 0.9*e) (transport p g x (line g x J) t - P.interior (point g x t)) := by
  apply ((Like.add (hs.line_deriv hx ha.kernel ht) .refl).sub
    (ha.interior (hs.here hx ht).1).symm).bd
  have hz := hs.here hx ht
  simp only [transOp, tErr, ← add_assoc, line, point, sub_add_cancel_left]
  exact (hs.tWeak_sym hz.1 (hs.base_rate hz.1.patch) (hj hz)).kval.neg.mono (by price)

/-- Likewise for trace. -/
lemma line_initial (ha : Answer d A p g P J) (hj : Cap (spine g x).leaf d b J) :
    K.Bd (b - 0.9*e) (unit g x 0 • line g x J 0 - P.rim (g.screen x, 0)) := by
  have hv := hs.spine_edge hx
  apply ((hs.line_zero hx ha.kernel).sub (ha.rim hv.1).symm).bd
  simp only [edgeOp, sub_add_cancel_left]
  exact (hs.bErr_sym hv.1 (hs.base_rate hv.1.patch)
    (hj ((hs.spine_crown hx).diag hv))).kval.neg.mono (by price)

end Setup

/-! ## Discrepancy correction -/

/-- Shift divided by the transport coefficient. -/
def shiftOver (dp : LinearEq ι) (g : Front) (x : X 4) (t : ℝ) : ℝ :=
  let y := g.ray (x, t)
  (varOp dp).shift g y * (g.b y)⁻¹

def correctionFactor (dp : LinearEq ι) (g : Front) (x : X 4) (D : ℂ) (t : ℝ) : ℂ :=
  D - Complex.I * ∫ r in (0 : ℝ)..t, shiftOver dp g x r

omit [Fintype ι] [Epoch] in
lemma correction_zero (dp : LinearEq ι) (g : Front) (x : X 4) (D : ℂ) :
    correctionFactor dp g x D 0 = D := by simp [correctionFactor]

omit [Fintype ι] [Epoch] in
lemma correction_end (dp : LinearEq ι) (g : Front) (x : X 4) (D : ℂ) :
    correctionFactor dp g x D (g.s x) = D - Complex.I * discrepancy dp.prin g x := by
  simp only [correctionFactor, discrepancy, shiftOver, Op.shift, mul_assoc,
    intervalIntegral.integral_const_mul, varOp, div_eq_mul_inv]
  rfl

variable {D : ℋ ℂ}

/-- Variation bound on the spine. -/
def Mild (d a : ℝ) (g : ℋ Front) (x : ℋ (X 4)) (dp : ℋ (LinearEq ι)) : Prop :=
  ∀ z : ℋ Leaf, (spine g x).leaf z → K.Sym d a dp z.1.1

namespace Setup
variable (hs : Setup e d p g) (hx : Patch x) (hm : Mild d (c-e) g x dp)
include hs hx

lemma mild (hd : Cap Patch d C dp)
    (seg : ∀ t : ℋ ℝ, reach g x t → K.Sym d a dp (g.ray (x, t))) :
    Mild d a g x dp := by
  rintro z ⟨_, t, ht, he⟩
  exact move_sym (fun _ hy => hd ((hs.here hx ht).1.patch.near le_rfl (hy _)))
    (seg _ ht) he.fst.fst

include hm

lemma shift_over (ht : reach g x t) : K.Sym d c (shiftOver dp g x) t := by
  have hz := hs.here hx ht
  have hr : K.Wander d (-d) (fun t => g.ray (x, t)) t :=
    ((Gauge.Drift.const x).prodMk (idW d t)).kthenD
      ((hs.ray _ hx _ (hs.spine_small hx ht)).2.wander hs.ld)
  exact hr.kthen (((hs.variation_rate hz.1.patch (hm _ hz)).shift.kmul
    (hs.b_inv hz.1.patch)).kmono (by price))

lemma correction_bd (hD : K.Bd c D) (ht : reach g x t) :
    K.Bd c (correctionFactor dp g x D t) := by
  have ht' : K.Bd (-0.8*l) (t-0) := by simpa using (hs.spine_small hx ht).bd
  have hb := int_bd (f := shiftOver dp g x)
    (fun _ hr => (hs.shift_over hx hm (ht.sub hr)).kval) ht'
  unfold correctionFactor
  dominance only [hb, hD, lp]

lemma correction_deriv (D : ℋ ℂ) (ht : reach g x t) :
    Ev (DifferentiableAt ℝ (correctionFactor dp g x D) t ∧
      unit g x t * pd () (correctionFactor dp g x D) t =
        (varOp dp).shift g (g.ray (x, t))) := by
  have hc := int_deriv_ev (fun _ h => hs.shift_over hx hm (ht.sub h))
  have hy : Patch (g.ray (x, t)) := (hs.here hx ht).1.patch
  have hn : Ev ((g.b (g.ray (x, t)) : ℂ) ≠ 0) := by dominance only [hs.b_lo hy]
  evt [hc, hn]
  have hd : HasDerivAt (correctionFactor dp g x D) (-(Complex.I * shiftOver dp g x t)) t :=
    (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hc).const_mul
      Complex.I).const_sub D)
  refine ⟨hd.differentiableAt, ?_⟩
  change _ * deriv _ _ = _
  rw [hd.deriv]
  simp only [unit, shiftOver]
  push_cast
  rw [mul_neg, mul_mul_mul_comm _ _ Complex.I, Complex.I_mul_I, neg_one_mul, neg_neg,
    mul_left_comm, mul_inv_cancel₀ hn, mul_one]

end Setup

section
omit [Epoch]

lemma head_sub_scaled (o : Op ι) (g : Front) (x : X 4) (u v : Val ι) (c : ℂ) :
    o.head g x (u - c • v) = o.head g x u - c • o.head g x v := by
  rw [← Op.head_scale, eq_sub_iff_add_eq, ← Op.head_add, sub_add_cancel]

lemma transport_diff {f v : ℝ → Val ι} {c : ℝ → ℂ} {p : LinearEq ι} {g : Front} {x : X 4}
    {t : ℝ} (hf : DifferentiableAt ℝ f t) (hv : DifferentiableAt ℝ v t)
    (hc : DifferentiableAt ℝ c t) {s : ℝ} (hs : unit g x t * pd () c t = s) :
    transport p g x (fun t => f t - c t • v t) t =
      transport p g x f t - s • v t - c t • transport p g x v t := by
  have hd : DifferentiableAt ℝ (fun t => c t • v t) t := hc.smul hv
  unfold transport
  rw [pd_sub _ hf hd, pd_smul _ hc hv, head_sub_scaled, smul_sub, smul_add,
    smul_smul, hs, smul_comm _ (c t), smul_add]
  have he : (s : ℂ) • v t = s • v t := rfl
  rw [he]
  abel

end

omit [Epoch] in
/-- Transfer a comparison (`y ≈ D x`) across two approximations. -/
lemma transfer_cmp {v y u x : ℋ (Val ι)} {r : ℝ}
    (hd : K.Bd c D) (hv : K.Bd b (v - y)) (hu : K.Bd a (u - x)) (h : K.Bd r (y - D • x)) :
    K.Bd (max (max b (c+a)) r) (v - D • u) := by
  refine ((hv.sub_max (hd.smul hu)).add_max h).congr ?_
  evt []
  rw [smul_sub]
  abel

/-! ## Sharp comparison of varied to nominal -/

namespace Setup

variable (hs : Setup e d p g) (hx : Patch x) (hm : Mild d (c-e) g x dp)
  (ha : Answer d A p g (.edge F) J)
  (ha' : Answer d B p g (coupled dp g J G) H)
  (hj : Cap (spine g x).leaf d b J)
  (hj' : Cap (spine g x).leaf d (b+c) H)

include hs hx hm ha' hj

lemma coupled_loc (hg : Cap (spine g x).edge d (b+c) G) : Cap (spine g x).leaf d (b+c) H := by
  obtain ⟨hi, hr⟩ := hs.error_cap (hs.spine_crown hx) hj hm
  exact ha'.inherit_loc (hs.spine_crown hx) hi.neg (hg.sub hr)

include hj'

/-! When using spine equations on a variation (`H`), only the `shift`
term from varying coefficients matters. -/

lemma coupled_initial :
    K.Bd (b+c - 0.9*e) (unit g x 0 • line g x H 0 - G (g.screen x, 0)) := by
  have hv := hs.spine_edge hx
  have hz := (hs.spine_crown hx).diag hv
  have hr := hs.line_initial hx ha' hj'
  simp only [coupled] at hr
  have hw := (hs.bErr_sym hv.1 (hs.variation_rate hv.1.patch (hm _ hz)) (hj hz)).kval
  vdom [hr, hw]

lemma coupled_line (ht : reach g x t) :
    K.Bd (b+c - 0.9*e) (transport p g x (line g x H) t -
      (varOp dp).shift g (g.ray (x, t)) • line g x J t) := by
  have hz := hs.here hx ht
  have hv := hm _ hz
  have hw := (hs.tWeak_sym hz.1 (hs.variation_rate hz.1.patch hv) (hj hz)).kval
  have hd := (hs.drag_sym (o := varOp dp) hz.1
    (varied_sym hv.fst) hv.snd.neg (hj hz)).kval
  have hr := hs.line_residual hx ha' hj' ht
  simp only [coupled, tErr, Op.head, point] at hr hw hd
  simp only [line, point]
  vdom [hr, hw, hd, hs.ep]

include ha

/-- Compare the varied kernel to the nominal on the spinal ray, by
the ODE estimate. `transport_diff` gives the needed cancellation in
the transport of the difference. -/
lemma compare_kernel {r : ℝ} (hD : K.Bd c D)
    (err : K.Bd r (G (g.screen x, 0) - D • F (g.screen x, 0))) :
    K.Bd (max (b+c - 0.9*e) r) (H ((x, 0), 0) -
      correctionFactor dp g x D (g.s x) • J ((x, 0), 0)) := by
  apply ((hs.line_end hx ha'.kernel).sub ((hs.line_end hx ha.kernel).smul
    (hs.correction_bd hx hm hD reach_end).modt)).bd
  refine hs.ode (f := fun t => line g x H t - correctionFactor dp g x D t • line g x J t)
    (b := b+c) hx ?_ ?_ ?_ ?_ reach_end
  · intro t ht
    evt [hs.line_diff hx ha'.kernel ht, hs.line_diff hx ha.kernel ht,
      hs.correction_deriv hx hm D ht] with h' h hc
    exact h'.sub (hc.1.smul h)
  · intro t ht
    have hz := hs.here hx ht
    exact (hj' hz).kval.sub (((hs.correction_bd hx hm hD ht).smul
      (hj hz).kval).mono (by price))
  · have hi := hs.line_initial hx ha hj
    simp only [Pack.edge] at hi
    have hv := hs.coupled_initial hx hm ha' hj hj'
    simp only [correction_zero, smul_sub, smul_comm (unit _ _ _) (_ : ℂ)]
    exact (transfer_cmp hD hv hi err).mono (by price)
  · intro t ht
    have hi := hs.line_residual hx ha hj ht
    simp only [Pack.edge, sub_zero] at hi
    have hv := hs.coupled_line hx hm ha' hj hj' ht
    refine ((hv.sub (((hs.correction_bd hx hm hD ht).smul hi).mono (by price))).mono
      (le_max_left _ _)).congr ?_
    evt [hs.line_diff hx ha'.kernel ht, hs.line_diff hx ha.kernel ht,
      hs.correction_deriv hx hm D ht] with h' h hc
    rw [transport_diff h' h hc.1 hc.2]

end Setup

end

/-!
# Plots

For analytic dependence on parameters we need two variants, depending on
whether the optical geometry moves. In the moving case only the outgoing
amplitude needs to be a plot. Also in that case it suffices that the
density be a plot on a narrow band around resonance.

The transport series inherits the plot property on such a band provided all
its operations do. For derivatives it is sufficient to have plots of values
throughout even a tiny neighborhood. For the evaluations on the moved
rays, it suffices for movement to be small relative to the amplitude
variation scale and leave the frequency coordinate fixed, thus never testing
off-band.
-/

open Wave
open Ep (K l)
open Filter Topology
open scoped ContDiff Accelerate FastAdditive

variable [Epoch] {ι : Type} [Fintype ι] {a b d e : ℝ}
  {p : ℋ (ℝ → LinearEq ι)} {g : ℋ (ℝ → Front)}
  {F : ℋ (ℝ → WaveDensity ι)} {J : ℋ (ℝ → WaveLeaf ι)}
  {u : ℋ (ℝ → WaveField ι)}
  {x : ℋ (X 4)} {v : ℋ Edge} {z : ℋ Leaf} {s : ℋ ℝ}
  {m : PlotKind}

variable {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]

section
omit [Epoch]

lemma bil_plot {A : ℋ (ℝ → Mat 4)} {u v : ℋ (ℝ → X 4)}
    (ha : K.Plot m A) (hu : K.Plot m u) (hv : K.Plot m v) :
    K.Plot m (fun t => (A t).bil (u t) (v t)) := by
  simp only [Mat.bil_eq_dot]
  exact hu.bilin (ha.bilin hv Mat.clmEquiv.toContinuousLinearMap) (dotCLM _)

lemma psum {f : ℋ (ℝ → κ → E)} (h : ∀ i : κ, K.Plot m (fun t => f t i)) :
    K.Plot m (fun t => ∑ i, f t i) :=
  .sum _ fun i _ => h i

end

/-- Plotted data sufficient for the construction. The frequency band
is allowed to be tiny (only need a power neighborhood for derivatives). -/
structure Family (e d : ℝ) (m : PlotKind) (band : (ℋ ℝ) → Prop)
    (p : ℋ (ℝ → LinearEq ι)) (g : ℋ (ℝ → Front)) : Prop where
  setup (t : ℋ ℝ) (ht : K.PlotDom m t) : Setup e d (p t) (g t)
  near {η ν : ℋ ℝ} : band η → K.Bd (-e) (ν-η) → band ν
  same (t : ℋ ℝ) (ht : K.PlotDom m t) :
    Ev ((g t).q = (g 1).q ∧ (g t).s = (g 1).s)
  eqn (x : ℋ (X 4)) (hx : Patch x) : K.Plot m (fun t => p t x)
  phase (x : ℋ (X 4)) (hx : Patch x) : K.Plot m (fun t => (g t).phase x)
  posL : K.Plot m (fun t => (g t).L)
  invL : K.Plot m (fun t => (g t).L⁻¹)
  bi (x : ℋ (X 4)) (hx : Patch x) : K.Plot m (fun t => ((g t).b x)⁻¹)
  divi (v : ℋ Edge) (hv : AtEdge v) (h : band v.2) :
    K.Plot m (fun t => ((g t).divisor v.1 v.2)⁻¹)
  ray (x : ℋ (X 4)) (hx : Patch x) (s : ℋ ℝ) (hv : Small s) :
    K.Plot m (fun t => (g t).ray (x, s))
  shift (t : ℋ ℝ) (ht : K.PlotDom m t) (x : ℋ (X 4)) (hx : Patch x)
      (s : ℋ ℝ) (hv : Small s) :
    K.Fine d ((g t).ray (x, s) - (g 1).ray (x, s))

variable {band : (ℋ ℝ) → Prop}

def LeafPlot (m : PlotKind) (band : (ℋ ℝ) → Prop) (J : ℋ (ℝ → Leaf → E)) : Prop :=
  ∀ ⦃z : ℋ Leaf⦄, AtLeaf z → band z.2 → K.Plot m (fun t => J t z)

def EdgePlot (m : PlotKind) (band : (ℋ ℝ) → Prop) (F : ℋ (ℝ → Edge → E)) : Prop :=
  ∀ ⦃v : ℋ Edge⦄, AtEdge v → band v.2 → K.Plot m (fun t => F t v)

abbrev LeafCap (m : PlotKind) (d b : ℝ) (J : ℋ (ℝ → Leaf → E)) : Prop :=
  ∀ t : ℋ ℝ, K.PlotDom m t → Cap AtLeaf d b (J t)

abbrev EdgeCap (m : PlotKind) (d b : ℝ) (F : ℋ (ℝ → Edge → E)) : Prop :=
  ∀ t : ℋ ℝ, K.PlotDom m t → Cap AtEdge d b (F t)

namespace Family
variable (h : Family e d m band p g)
include h

lemma one : Setup e d (p 1) (g 1) := h.setup _ .one

lemma leaf_dx {J : ℋ (ℝ → Leaf → E)} (hj : LeafCap m d b J)
    (hp : LeafPlot m band J) (i : Fin 4) : LeafPlot m band (fun t => dx i (J t)) := by
  intro z hz hg
  exact K.plot_local_pds (d := e) (x := z)
    (fun t ht _ hy => hj t ht (hz.near h.one.le_fq hy.bd))
    (fun _ hy => hp (hz.near h.one.le_fq hy.bd) (h.near hg hy.bd.snd)) [.inl (.inl i)]

lemma edge_pd {F : ℋ (ℝ → Edge → E)} (hf : EdgeCap m d b F)
    (hp : EdgePlot m band F) (i : Fin 4) :
    EdgePlot m band (fun t => pd (.inl i) (F t)) := by
  intro v hv hg
  exact K.plot_local_pds (d := e) (x := v)
    (fun t ht _ hy => hf t ht (hv.near h.one.le_fq hy.bd))
    (fun _ hy => hp (hv.near h.one.le_fq hy.bd) (h.near hg hy.bd.snd)) [.inl i]

lemma trace_plot {J : ℋ (ℝ → Leaf → E)} (hp : LeafPlot m band J) :
    EdgePlot m band (fun t => trace (g t) (J t)) := by
  intro v hv hg
  apply (hp (h.one.whole_crown.diag hv) hg).congr
  intro t ht
  evt [h.same t ht] with he
  unfold trace diag
  rw [he.2]

/-- Evaluate at a moving ray point. -/
lemma ray_plot {f : ℋ (ℝ → X 4 → E)}
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → Cap Patch d b (f t))
    (hp : ∀ x : ℋ (X 4), Patch x → K.Plot m (fun t => f t x))
    (hx : Patch x) (hv : Small s) :
    K.Plot m (fun t => f t ((g t).ray (x, s))) := by
  have hy := h.one.patch_ray hx hv
  exact K.plot_eval (fs := f)
    (fun t ht _ hw => hf t ht (hy.near h.one.ld hw.bd))
    (fun _ hw => hp _ (hy.near h.one.ld hw.bd))
    ((h.ray _ hx _ hv).sub (.const_bd hy.bd))
    (fun t ht => h.shift t ht _ hx _ hv)

lemma seed_plot (hf : EdgeCap m d b F) (hp : EdgePlot m band F) :
    LeafPlot m band (fun t => seed (g t) (F t)) := by
  intro z hz hg
  exact h.ray_plot (f := fun t y => F t (y, z.2))
    (fun t ht y hy => ((idW d y).prodMk (.const z.2)).kthen (hf t ht ⟨hy, hz.freq⟩))
    (fun _ hy => hp ⟨hy, hz.freq⟩ hg) hz.patch hz.small

lemma along_plot (hj : LeafCap m d b J) (hp : LeafPlot m band J)
    (hz : AtLeaf z) (hg : band z.2) (hv : Small s) :
    K.Plot m (fun t => J t (along (g t) z s)) :=
  h.ray_plot (f := fun t y => J t ((y, z.1.2), z.2))
    (fun t ht y hy => (((idW d y).prodMk (.const z.1.2)).prodMk (.const z.2)).kthen
      (hj t ht ⟨hy, hz.small, hz.freq⟩))
    (fun _ hy => hp ⟨hy, hz.small, hz.freq⟩ hg) hz.patch hv

lemma stream_plot (hj : LeafCap m d b J) (hp : LeafPlot m band J) :
    LeafPlot m band (fun t => stream (g t) (J t)) := by
  intro z hz hg
  have hi := K.plot_intervalIntegral (m := m) (f := fun t => track (g t) (J t) z)
    (h.one.span hz).modt
  refine (hi ?_ ?_).congr ?_
  · exact fun t ht => int_ok (fun _ hs =>
      (h.setup t ht).track_sym (hj t ht) hz (h.one.small_along hz hs))
  · exact fun _ hs => h.along_plot hj hp hz hg
      (h.one.small_along hz (hs.mono fun h => Set.uIoc_subset_uIcc h))
  · intro t ht
    evt [h.same t ht] with he
    unfold stream stop
    rw [he.2]
    rfl

lemma flow_plot (hj : LeafCap m d b J) (hp : LeafPlot m band J)
    (hf : EdgeCap m d a F) (hq : EdgePlot m band F) :
    LeafPlot m band (fun t => flow (g t) (J t) (F t)) := by
  have q : EdgePlot m band (fun t => divF (g t) (F t)) := fun _ hv hg =>
    ((K.plot_const m Complex.I).mul (h.divi _ hv hg).ofReal).neg.smul (hq hv hg)
  have r : LeafPlot m band (fun t => divR (g t) (J t)) := fun _ hz hg =>
    ((K.plot_const m Complex.I).mul (h.bi _ hz.patch).ofReal).neg.smul (hp hz hg)
  intro z hz hg
  have q' : EdgeCap m d a (fun t => divF (g t) (F t)) :=
    fun t ht => (h.setup t ht).divF_cap (h.setup t ht).whole_crown (hf t ht)
  have r' : LeafCap m d b (fun t => divR (g t) (J t)) :=
    fun t ht => (h.setup t ht).divR_cap (h.setup t ht).whole_crown (hj t ht)
  exact (h.seed_plot q' q hz hg).add (h.stream_plot r' r hz hg)

/-! ## Lower terms -/

lemma high (hx : Patch x) :
    K.Plot m (fun t => (baseOp (p t) (g t)).H x) := by
  simpa only [WP.ellL_eq] using! ((h.eqn _ hx).fst.map WP.ellL).add (K.plot_const m (0 : WP).ell)

lemma bend (hx : Patch x) :
    K.Plot m (fun t => (baseOp (p t) (g t)).bend x) :=
  (h.high hx).sub ((Scale.Plot.const_bd (h.one.ell_q hx).kval).congr
    (fun t ht => (h.same t ht).mono (by intro _ he; rw [he.1])))

lemma act (hx : Patch x) {f : ℋ (ℝ → Val ι)}
    {D : ℋ (ℝ → Fin 4 → Val ι)} {A : ℋ (ℝ → Fin 4 → Fin 4 → Val ι)}
    (hf : K.Plot m f)
    (hd : ∀ i : Fin 4, K.Plot m (fun t => D t i))
    (ha : ∀ i j : Fin 4, K.Plot m (fun t => A t i j)) :
    K.Plot m (fun t => (baseOp (p t) (g t)).act x (f t) (D t) (A t)) := by
  have lo (i : Option (Fin 4)) (k j : ι) :
      K.Plot m (fun t => (baseOp (p t) (g t)).low x i k j) :=
    ((((h.eqn _ hx).snd.eval i).eval k).eval j).neg
  unfold Op.act
  refine .pi fun k => .add (.add ?_ ?_) ?_
  · exact psum fun i => psum fun j => (((h.high hx).eval i).eval j).smul ((ha i j).eval k)
  · exact psum fun i => psum fun j => (lo (some i) k j).smul ((hd i).eval j)
  · exact psum fun j => (lo none k j).smul (hf.eval j)

lemma phase_pds (hx : Patch x) (w : List (Fin 4)) :
    K.Plot m (fun t => pds w (g t).phase x) :=
  K.plot_local_pds (d := l) (fs := fun t => (g t).phase)
    (fun t ht _ hy => ((h.setup t ht).phase _ (hx.near le_rfl hy.bd)).1.1)
    (fun _ hy => h.phase _ (hx.near le_rfl hy.bd)) w

lemma dφ (hx : Patch x) : K.Plot m (fun t => grad (g t).phase x) :=
  .pi fun i => h.phase_pds hx [i]

lemma ds (hx : Patch x) : K.Plot m (fun t => grad (g t).s x) :=
  (Scale.Plot.const_bd (h.one.ds hx).kval).congr
    (fun t ht => (h.same t ht).mono (by intro _ he; rw [he.2]))

lemma shift_plot (hx : Patch x) :
    K.Plot m (fun t => (baseOp (p t) (g t)).shift (g t) x) :=
  h.posL.mul (bil_plot (h.high hx) (h.dφ hx) (h.dφ hx))

lemma head (hx : Patch x) {f : ℋ (ℝ → Val ι)} (hf : K.Plot m f) :
    K.Plot m (fun t => (baseOp (p t) (g t)).head (g t) x (f t)) := by
  unfold Op.head Op.drag
  exact ((K.plot_const m Complex.I).smul
    (h.act hx (K.plot_const m 0) (fun i => (h.phase_pds hx [i]).smul hf)
      (fun i j => (h.phase_pds hx [i, j]).smul hf))).sub ((h.shift_plot hx).smul hf)

lemma t_plot (hj : LeafCap m d b J) (hp : LeafPlot m band J) :
    LeafPlot m band (fun t => tErr (baseOp (p t) (g t)) (g t) (J t)) := by
  have hd (i : Fin 4) : LeafCap m d (b+d) (fun t => dx i (J t)) :=
    fun t ht _ hz => (hj t ht hz).kpd _
  have h1 := h.leaf_dx hj hp
  intro z hz hg
  have hx := hz.patch
  unfold tErr tWeak Op.push
  refine (h.head hx (hp hz hg)).add (.add ?_ ?_)
  · have v := (h.bend hx).bilin (h.dφ hx) Mat.clmEquiv.toContinuousLinearMap
    exact (K.plot_const m Complex.I).smul (psum fun i =>
      ((K.plot_const m (2 : ℝ)).mul (v.eval i)).smul (h1 i hz hg))
  · exact h.invL.smul (h.act hx (hp hz hg) (fun i => h1 i hz hg)
      (fun i j => h.leaf_dx (hd j) (h1 j) i hz hg))

lemma slip (hv : AtEdge v) :
    K.Plot m (fun t => (baseOp (p t) (g t)).slip (g t) v) := by
  have hx := hv.patch
  exact ((K.plot_const m (2 : ℝ)).mul (bil_plot (h.bend hx) (h.dφ hx) (h.ds hx))).add
    ((Scale.Plot.const_bd hv.freq.bd).mul (bil_plot (h.bend hx) (h.ds hx) (h.ds hx)))

lemma jump_plot (hp : LeafPlot m band J) (i : Fin 4) :
    EdgePlot m band (fun t => jump (g t) (J t) i) :=
  fun _ hv hg => ((h.ds hv.patch).eval i).smul (h.trace_plot hp hv hg)

lemma b_plot (hj : LeafCap m d b J) (hp : LeafPlot m band J) :
    EdgePlot m band (fun t => bErr (baseOp (p t) (g t)) (g t) (J t)) := by
  have hj' (i : Fin 4) : EdgeCap m d b (fun t => jump (g t) (J t) i) :=
    fun t ht _ hv => (h.setup t ht).jump_sym hv
      (hj t ht ((h.setup t ht).whole_crown.diag hv)) i
  intro v hv hg
  unfold bErr
  refine ((K.plot_const m Complex.I).smul ((h.slip hv).smul (h.trace_plot hp hv hg))).add
    (h.invL.smul (h.act hv.patch (K.plot_const m 0) (fun i => h.jump_plot hp i hv hg) ?_))
  exact fun i j => (h.jump_plot (h.leaf_dx hj hp j) i hv hg).add
    (h.edge_pd (hj' j) (h.jump_plot hp j) i hv hg)

lemma correction_plot (hj : LeafCap m d b J) (hp : LeafPlot m band J) :
    LeafPlot m band (fun t => correction (p t) (g t) (J t)) := by
  unfold correction
  refine h.flow_plot (b := b) (a := b-gain) ?_ ?_ ?_ ?_
  · exact fun t ht => ((h.setup t ht).tErr_cap (h.setup t ht).whole_crown (hj t ht)).neg
  · exact fun _ hz hg => (h.t_plot hj hp hz hg).neg
  · exact fun t ht => ((h.setup t ht).bErr_cap (h.setup t ht).whole_crown (hj t ht)).neg
  · exact fun _ hv hg => (h.b_plot hj hp hv hg).neg

/-! ## Transport series -/

lemma term_plot (hf : EdgeCap m d b F) (hq : EdgePlot m band F) (n : ℕ) :
    LeafPlot m band (fun t => term (p t) (g t) (fun _ => 0) (F t) n) := by
  induction n with
  | zero =>
    exact h.flow_plot (J := fun _ _ => 0) (b := b)
      (fun _ _ => .zero) (fun _ _ _ => .zero) hf hq
  | succ n ih =>
    apply h.correction_plot (b := b - gain*n)
      (J := fun t => term (p t) (g t) (fun _ => 0) (F t) n) _ ih
    exact fun t ht => (h.setup t ht).term_cap (h.setup t ht).whole_crown .zero (hf t ht) n

lemma approx_plot (hf : EdgeCap m d b F) (hq : EdgePlot m band F) (n : ℕ) :
    LeafPlot m band (fun t => approx (p t) (g t) (fun _ => 0) (F t) n) := by
  induction n with
  | zero => exact h.term_plot hf hq 0
  | succ n ih => exact fun _ hz hg => (ih hz hg).add (h.term_plot hf hq (n+1) hz hg)

/-- Plot on the nominal kernel. `LeafPlot` and `EdgePlot` restricted to band;
`LeafCap` and `EdgeCap` are unrestricted. -/
lemma born_plot (hf : EdgeCap m d b F) (hq : EdgePlot m band F) :
    LeafPlot m band (fun t => born b (p t) (g t) (F t)) := by
  intro z hz hg
  apply Scale.Plot.of_approx
  intro a
  obtain ⟨n, hn⟩ := gain_large b a
  exact ⟨_, h.approx_plot hf hq n hz hg, fun t ht =>
    ((h.setup t ht).total_approx .zero (hf t ht) n hz).kval.mono hn⟩

/-! ## Outgoing dependence -/

lemma series_plot {J : ℋ (ℝ → Leaf → ℂ)} (hj : LeafCap m d b J)
    (hp : LeafPlot m band J) (hz : band 0) (hx : Patch x) (n : ℕ) :
    K.Plot m (fun t => series (g t).L (J t) n x) := by
  have lift {y : ℋ (X 4 × Fiber)} (hy : K.Fine e (y - (x, 0))) :
      AtLeaf ((y.1, y.2.1), y.2.2) ∧ band y.2.2 := by
    -- Use the projection lemma in this form for performance.
    have hw : K.Bd (-e) (y.2 - 0) := by simpa only [Prod.snd_sub] using hy.bd.snd
    exact ⟨⟨hx.near h.one.le_fq hy.bd.fst, small_zero.near h.one.le_fq hw.fst,
      freq_zero.near h.one.ep hw.snd⟩, h.near hz hw.snd⟩
  have pd_plot (w : List (Fin 4 ⊕ (Unit ⊕ Unit))) :
      K.Plot m (fun t => pds w (tile (J t)) (x, 0)) :=
    K.plot_local_pds (fs := fun t => tile (J t))
      (fun t ht y hy => tile_sym (x := y.1) (z := y.2) (hj t ht (lift hy).1))
      (fun _ hy => hp (lift hy).1 (lift hy).2) w
  have ci : K.Plot m (fun t => ((g t).L : ℂ)⁻¹) := by
    simpa only [Complex.ofReal_inv] using h.invL.ofReal
  unfold series moment coeff
  exact (K.plot_const m circle).mul (.sum _ fun j _ =>
    ((((K.plot_const m Complex.I).mul ci).pow j).mul
      (K.plot_const m (j.factorial : ℂ)⁻¹)).mul (pd_plot _))

lemma outgoing_plot
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → Amp (g t) d b (F t))
    (hu : ∀ t : ℋ ℝ, K.PlotDom m t → Sol e (p t) (forcing (g t) (F t)) (u t))
    (hq : EdgePlot m band F) (hz : band 0) (hx : Out x) :
    K.Plot m (fun t => demod (g t) (u t) x) := by
  let J : ℋ (ℝ → WaveLeaf ι) := fun t => born b (p t) (g t) (F t)
  have hq' : EdgeCap m d b F := fun t ht => (hf t ht).cap
  have hp : LeafPlot m band J := h.born_plot hq' hq
  have hj (t : ℋ ℝ) (ht : K.PlotDom m t) : Kernel (g t) d b (J t) :=
    (h.setup t ht).born_kernel (hf t ht)
  apply Scale.Plot.pi
  intro i
  apply Scale.Plot.of_approx
  intro a
  obtain ⟨n, hn⟩ := h.one.many a b
  have hi : LeafCap m d b (fun t z => J t z i) :=
    fun t ht => ((hj t ht).coord i).cap
  refine ⟨_, h.series_plot hi (fun _ hw hg => (hp hw hg).eval i) hz hx.1 (n+1), ?_⟩
  intro t ht
  have hs := h.setup t ht
  exact (hs.series_out (u := fun y => u t y i) ((hj t ht).coord i) hx
    (hs.vol_coord (hj t ht) hx.1 (hs.born_same (hf t ht) (hu t ht) hx.slab) i)
    (n+1)).mono hn

end Family

/-! ## Fixed geometry -/

section

variable {g : ℋ Front}

lemma family_fixed (hs : ∀ t : ℋ ℝ, K.PlotDom m t → Setup e d (p t) g)
    (pp : ∀ x : ℋ (X 4), Patch x → K.Plot m (fun t => p t x)) :
    Family e d m (fun _ => True) p (fun _ => g) := by
  have h := hs 1 .one
  have hi : K.Bd (-e) g.L⁻¹ := by dominance only [h.freq]
  refine ⟨hs, fun _ _ => trivial, fun _ _ => .all ⟨rfl, rfl⟩, pp,
    fun _ hx => .const_bd (h.phase _ hx).1.1.kval, .const_bd h.freq.bd, .const_bd hi,
    fun _ hx => .const_bd (h.b_inv hx).kval, fun _ hv _ =>
      .const_bd (h.div_inv hv.patch hv.freq).kval,
    fun _ hx _ hv => .const_bd (h.patch_ray hx hv).bd, ?_⟩
  intros
  simp only [sub_self]
  exact .zero

lemma vol_plot (hs : ∀ t : ℋ ℝ, K.PlotDom m t → Setup e d (p t) g)
    (hj : LeafCap m d b J) (hp : LeafPlot m (fun _ => True) J) (hx : Patch x) :
    K.Plot m (fun t => vol g (J t) x) := by
  simp only [vol_eq, bulk]
  have h := hs 1 .one
  apply (Scale.Plot.const_bd h.freq.bd).smul
  refine K.plot_intervalIntegral (h.len_past hx).modt
    (fun t ht => (hs t ht).row_ok (hj t ht) hx past (h.small_s hx)) ?_
  intro s hw
  have hv := h.past_range hx (hw.mono fun h => Set.uIoc_subset_uIcc h)
  refine K.plot_intervalIntegral len_band.modt
    (fun t ht => (hs t ht).hit_ok (hj t ht) hx hv) ?_
  intro η hη
  have hz : AtLeaf ((x, s), η) := ⟨hx, hv, freq_band (hη.mono fun h => Set.uIoc_subset_uIcc h)⟩
  exact (Scale.Plot.const_bd (h.kick_sym hz).kval).smul (hp hz trivial)

end

/-! ## Small frequency band

The split divisor at η = 0 is an input. Extend by inverting a unit plus
a small term. -/

lemma div_plot (hs : ∀ t : ℋ ℝ, K.PlotDom m t → Setup e d (p t) (g t)) (hx : Patch x)
    (same : ∀ t : ℋ ℝ, K.PlotDom m t → Ev ((g t).q = (g 1).q ∧ (g t).s = (g 1).s))
    (hb : K.Plot m (fun t => ((g t).b x)⁻¹)) (hη : K.Bd (-0.2*e) s) :
    K.Plot m (fun t => ((g t).divisor x s)⁻¹) := by
  let w : ℋ ℝ := s * ((g 1).q x).ell.bil (grad (g 1).s x) (grad (g 1).s x)
  have h := hs 1 .one
  have hw : K.Bd (-0.2*e) w :=
    (hη.mul (bil_sym (h.ell_q hx) (h.ds hx) (h.ds hx)).kval).mono (by price)
  have plot : K.Plot m (fun t => 1 + w * ((g t).b x)⁻¹) :=
    .add (.const_bd (K.const_bd 1)) (.mul (.const_bd hw) hb)
  refine (hb.mul (plot.recip_of_fine (K.const_mag one_ne_zero) ?_)).congr ?_
  · intro t ht
    simp only [add_sub_cancel_left]
    exact (hw.mul ((hs t ht).b_inv hx).kval).fine (by price only [h.ep])
  intro t ht
  evt [same t ht, ((hs t ht).b_lo hx).ne_zero] with he hn
  have heq : (g t).divisor x s = (g t).b x + w := by
    rw [Front.divisor, he.1, he.2]
  rw [heq, ← mul_inv, mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ hn, mul_one]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret
