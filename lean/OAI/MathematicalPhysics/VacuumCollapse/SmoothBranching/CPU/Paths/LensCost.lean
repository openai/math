module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.BeamKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUPathsLensBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.NSP
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Cost of a lens integral — analytic estimate

See Ci5.

This file proves an estimate for a single junction lens followed by a
through-passage operator. We first establish decay and locality for
the through-kernel. We then integrate by parts as in `BeamKernel`
and use weighted estimates; this gives the desired gain provided the
transverse gradient has appropriate nondegeneracy, formulated as a
criterion for choosing centers for the logarithmic weights. We then prove the criterion in both marked and
rank cases.

* `Surface`: basic patch conditions. `Y` is transverse taper scale.
* `Light`: test bounds on the incoming message.
* `LensGain`: criterion to obtain some scalar gain, potentially
  depending on the output label.
* `LensGain.estimate`: then, transverse jet estimate on the outgoing
  message.
* `Marked.gain`: marked lens gives gain 1/(KR) provided transverse
  Hessian hardness is at least R (up to a floor) and the label taper
  isn't costing more than 1/R, at labels contributing to the test.
  Uses `LensPatch`.
* `RankRadius.gain`: if there is curvature along the second transverse
  coordinate and the aperture derivatives are cheap, we gain K^(-1/2).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

set_option autoImplicit false
public section
noncomputable section
open SmoothBranching.Extensions
open scoped Ultra.Grow Ultra.UPar

open _root_.Filter Topology MeasureTheory
open Pass Micro Param Ultra
open scoped Matrix Matrix.Norms.Elementwise _root_.ContDiff FastInstances FastInstances.Normed

variable [Scale] [Fact Scale.Ok]

/-! ### Frequency scale -/

structure Pitch (k K : Hy ℝ) : Prop where
  std : Std YY k
  floor : Ev (b / 4 ≤ k)
  ceiling : Ev (k ≤ 1)
  pos : Ev (0 < K)
  rate : K ≐[sub] hh ^ (-k)

/-- Locality scale in labels, with some slack. -/
@[expose] def CloseLabel (k v u : Hy ℝ) : Prop :=
  u - v ≲[sub] hh ^ (0.9 * k)

variable {k K : Hy ℝ}

namespace Pitch

variable (h : Pitch k K)
include h

omit [Fact Scale.Ok] in
theorem k_pos : Ev (0 < k) := by upar [h.floor]

theorem high : 1 ≺[sub] K := by
  ugrow [scaleOk.strict_rpow h.std h.k_pos, h.rate, scaleOk.pos]

theorem moderate : K ≐[powb] 1 := by
  ugrow [scaleOk.powb_rpow (h.std.map (-·)), h.rate, sub_le_powb]

theorem loss : logLoss K ≲[sub] 1 := by
  have cmp : hh ^ (-k) ≺[sub] hh ^ (-2 : ℝ) :=
    (scaleOk.rpow_lt_rpow (h.std.map (-·)) (.const _)).mpr (by upar [h.ceiling])
  have hi : Ev (2 * K + 1 ≤ hh ^ (-2 : ℝ)) := by
    ugrow [cmp, h.high, h.rate, scaleOk.rpow_pos (-2)]
  have bounds : Ev (0 ≤ Real.log (2*K+1) ∧ Real.log (2*K+1) ≤ 2 * L) := by
    filter_upwards [hi, h.pos, scaleOk.pos] with i hi pk ph
    constructor
    · exact Real.log_nonneg (by linarith)
    · refine (Real.log_le_log (by positivity) hi).trans ?_
      rw [Real.log_rpow ph, L, Real.log_inv, neg_mul, mul_neg]
  unfold logLoss
  ugrow [bounds, scaleOk.L_sub]

end Pitch

/-! ### Spools and differentiated spools -/

/-- Low-order sharp control plus high-order typed control at some cost. -/
structure Spin (n : Hy ℕ) (B : Hy Spool) : Prop where
  order : Std YY n
  round : ∃ r : Hy ℝ, Std YY r ∧ Ev (Round r B)
  sharp (z : Hy (Arg → ℝ)) : Jet n 0 0 B z
  typed : ∃ a : Hy ℝ, Std YY a ∧ ∀ z : Hy (Arg → ℝ), Typed fee a B z

variable {n m : Hy ℕ} {B : Hy Spool}

namespace Spin

section
omit [Fact Scale.Ok]

theorem of_spool (h : SpoolOK B) : Spin (giant 1410) B where
  order := by upar
  round := by
    obtain ⟨r, sr, hp⟩ := h.supp
    refine ⟨r, sr, ?_⟩
    filter_upwards [hp, h.smooth] with i hp hs
    refine ⟨hs, hp.1, fun z hz => ?_⟩
    obtain ⟨hz, hq⟩ := hp.2 z hz
    exact ⟨hq, (le_abs_self _).trans ((norm_le_pi_norm z _) |>.trans hz)⟩
  sharp := h.sharp
  typed := ⟨0, .const _, h.typed⟩

theorem mono (h : Spin n B) (le : Ev (m ≤ n)) : Spin m B where
  order := h.order.of_le le
  round := h.round
  sharp z := (h.sharp z).of_le le
  typed := h.typed

theorem partials (h : Spin n B) (l : Hy (List Arg)) (le : Ev (m + l.length ≤ n)) :
    Spin m (pds l B) := by
  have sm : Std YY m := h.order.of_le (le.mono fun h => (Nat.le_add_right ..).trans h)
  refine ⟨sm, ?_, ?_, ?_⟩
  · obtain ⟨r, sr, hr⟩ := h.round
    exact ⟨r, sr, hr.mono fun hr => hr.partials _⟩
  · intro z
    exact (((h.sharp z).of_le le).pds l sm).congr_cost (.of_forall (by simp))
  · obtain ⟨a, sa, ha⟩ := h.typed
    have sl : Std YY l.length := h.order.of_le (le.mono fun h => (Nat.le_add_left ..).trans h)
    exact ⟨_, sa.map₂ sl (fun a n => a - (n : ℝ) * fee), fun z => (ha z).pds sl⟩

theorem partialOne (h : Spin 2 B) (i : Hy Arg) : Spin 1 (pd i B) :=
  h.partials [i] (.of_forall le_rfl)

end

private theorem inv_q {z : Hy (Arg → ℝ)} {r : Hy ℝ} (sr : Std YY r)
    (hr : Ev (0 < r)) (hz : Ev (z .q ∈ Set.Icc r⁻¹ r)) :
    Typed 0 0 (fun x => (x .q)⁻¹) z := by
  have hv : Typed 0 0 (fun q => q⁻¹) (z .q) :=
    (Warm.of_compact (sr.map fun s => Set.Icc s⁻¹ s)
      (.of_forall (fun h => isCompact_Icc h)) hz).typed (.const _) <|
      hr.mono fun hr _ hx => contDiffAt_id.inv ((inv_pos.mpr hr).trans_le hx.1).ne'
  exact hv.comp_centered (x := z) (f := fun x => x .q) (Typed.id_sub.apply Arg.q)

private theorem jet_antider {z : Hy (Arg → ℝ)} {p a r : Hy ℝ}
    (sr : Std YY r) (hr : Ev (Round r B)) (sn : Std YY n)
    (hp : Ev (0 ≤ p)) (hz : Jet n p a B z) :
    Jet n p a (antider B) z := by
  by_cases h : Ev (z .q ∈ Set.Icc r⁻¹ r)
  · have hq := ((inv_q sr (hr.mono fun h => h.pos) h).jet sn).mono_p hp
    exact (hq.smul (hz.map (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)) sn).congr_cost
      (.of_forall (zero_add _))
  · refine Jet.zero.congr ?_
    filter_upwards [hr, ev_not.mpr h] with i hr h
    exact hr.antider_round.off h

theorem prim (h : Spin n B) : Spin n (antider B) := by
  obtain ⟨r, sr, hr⟩ := h.round
  obtain ⟨a, sa, ha⟩ := h.typed
  exact ⟨h.order, ⟨r, sr, hr.mono fun h => h.antider_round⟩,
    fun z => jet_antider sr hr h.order (.of_forall le_rfl) (h.sharp z),
    ⟨a, sa, fun z n sn => jet_antider sr hr sn (by upar) ((ha z).jet sn)⟩⟩

end Spin

/-! ### Decay of the beam -/

private def coil (K δ : ℝ) (B : Spool) (v : ℝ) (Y : V 3) (u : ℝ) (X : V 3) :=
  ∫ q, strand K δ B v Y u X q

section

omit [Scale] [Fact Scale.Ok]

variable {K δ u v r : ℝ} {X Y : V 3} {B : Spool}

private theorem strand_band (h : Round r B) :
    Function.support (strand K δ B v Y u X) ⊆ Set.Icc r⁻¹ r :=
  fun q hq => h.band (pack q v X Y) fun hn => hq (by simp [strand, hn])

private theorem strand_cd (h : Round r B) :
    ContDiff ℝ 1 (strand K δ B v Y u X) :=
  (strand_smooth h.smooth contDiff_const contDiff_const contDiff_const contDiff_const
    contDiff_id).of_le (by simp)

private theorem strand_cpt (h : Round r B) :
    Cpt (strand K δ B v Y u X) :=
  ⟨(strand_cd h).continuous, .of_support_subset_isCompact isCompact_Icc (strand_band h)⟩

private theorem strand_deriv (h : Round r B) (q : ℝ) :
    deriv (strand K δ B v Y u X) q =
      (Complex.I * ((K * (v + δ - u) : ℝ) : ℂ)) • strand K δ B v Y u X q +
        strand K δ (pd .q B) v Y u X q := by
  have hc := hasDerivAt_cis (((hasDerivAt_id' q).const_mul K).mul_const (v+δ-u))
  have he : ∀ t : ℝ, pack q v X Y + (t-q) • Pi.single Arg.q 1 = pack t v X Y := by
    intro t; ext i; cases i <;> simp [pack]
  have hb := pd_line (h.smooth.differentiable (by simp) (pack q v X Y)) .q
  rw [← sub_self q] at hb
  have hb' := hb.comp_sub_const q q
  simp_rw [he] at hb'
  rw [strand, smul_smul, mul_comm _ (cis _), add_comm]
  rw [mul_one] at hc
  exact (hc.smul hb').deriv

private theorem coil_ibp (h : Round r B) :
    |K * (v + δ - u)| * ‖coil K δ B v Y u X‖ =
      ‖coil K δ (pd .q B) v Y u X‖ := by
  have hc := strand_cpt (K := K) (δ := δ) (v := v) (Y := Y) (u := u) (X := X) h
  have hd : ∫ q, deriv (strand K δ B v Y u X) q = 0 :=
    (total_deriv hc.compact (strand_cd h) 1).2
  simp_rw [strand_deriv h] at hd
  rw [integral_add, integral_smul, add_eq_zero_iff_eq_neg] at hd
  swap; exact hc.integrable.smul (Complex.I * ((K * (v + δ - u) : ℝ) : ℂ))
  swap; exact (strand_cpt (h.partialOne .q)).integrable
  have e := congrArg norm hd
  rw [norm_smul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    one_mul, norm_neg] at e
  exact e

private theorem norm_strand {q : ℝ} :
    ‖strand K δ B v Y u X q‖ = ‖B (pack q v X Y)‖ := by
  simp [strand, norm_smul, cis, Complex.norm_exp]

end

omit [Fact Scale.Ok] in
/-- Small integral on a bounded support. -/
theorem compact_cost
    {E F : Type} [TopologicalSpace E] [MeasureSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Hy (Set E)} {f : Hy (E → F)} {A : Hy ℝ}
    (ss : Std YY s) (hc : Ev (IsCompact s)) (hs : Ev (Function.support f ⊆ s))
    (hf : ∀ x : Hy E, Ev (x ∈ s) → ‖f x‖ ≲[sub] A) :
    ‖∫ x, f x‖ ≲[sub] A := by
  have hv : volume.real s ≲[sub] 1 := (ss.map _).level_bound.mono level_le_sub
  exact .norm_integral (hc.mono fun h => h.measure_lt_top)
    (hs.mono fun h _ hx => by_contra fun hn => hx (h hn))
    (fun x hx => by ugrow [hv, hf x hx])

namespace Spin

variable {u v δ : Hy ℝ} {X Y : Hy (V 3)}

omit [Fact Scale.Ok] in
private theorem coil_bound (h : Spin n B) (K δ v : Hy ℝ) (Y : Hy (V 3))
    (u : Hy ℝ) (X : Hy (V 3)) :
    ‖coil K δ B v Y u X‖ ≲[sub] 1 := by
  obtain ⟨r, sr, hr⟩ := h.round
  refine compact_cost (sr.map fun s => Set.Icc s⁻¹ s)
    (.of_forall (fun h => isCompact_Icc h)) (hr.mono fun h => strand_band h)
    (fun q _ => ?_)
  simpa only [norm_strand, Real.rpow_zero] using (h.sharp (pack q v X Y)).val

omit [Fact Scale.Ok] in
private theorem scale_beam :
    ‖beam K δ B v Y u X‖ ≲[sub] K * ‖coil K δ B v Y u X‖ := by
  change ‖(K / (2 * Real.pi)) • coil K δ B v Y u X‖ ≲[sub] _
  simp_rw [norm_smul, Real.norm_eq_abs]
  ugrow []

omit [Fact Scale.Ok] in
theorem beam_cost (h : Spin n B) :
    ‖beam K δ B v Y u X‖ ≲[sub] K :=
  scale_beam.trans (by ugrow [h.coil_bound K δ v Y u X])

omit [Fact Scale.Ok] in
theorem beam_decay (h : Spin 1 B) :
    (|v + δ - u| + K⁻¹) * ‖beam K δ B v Y u X‖ ≲[sub] 1 := by
  obtain ⟨r, _, hr⟩ := h.round
  have main : |K * (v + δ - u)| * ‖coil K δ B v Y u X‖ ≲[sub] 1 := by
    have hq : Spin 0 (pd .q B) := h.partials [.q] (.of_forall le_rfl)
    exact .trans (.of_ev_eq (hr.mono fun h => coil_ibp h)) (hq.coil_bound K δ v Y u X)
  ugrow [main, h.coil_bound K δ v Y u X,
    scale_beam (K := K) (δ := δ) (B := B) (v := v) (Y := Y) (u := u) (X := X)]

private theorem pack_q_typed (p q v : Hy ℝ) (X Y : Hy (V 3)) :
    Typed p p (fun s => pack s v X Y - pack q v X Y) q := by
  refine .pi (fun i => ?_)
  cases i
  · exact Typed.id_sub
  all_goals
    simp only [Pi.sub_apply, pack, sub_self]
    exact Typed.zero

theorem beam_close (h : Spin n B) (pk : Pitch k K)
    (hn : 1 ≲[powb] ‖beam K δ B v Y u X‖) :
    CloseLabel k (v + δ) u := by
  have hi : 1 ≲[powb] ‖coil K δ B v Y u X‖ :=
    hn.trans ((scale_beam.mono sub_le_powb).trans (pk.moderate.1.mul_left .rfl))
  obtain ⟨r, sr, hr⟩ := h.round
  obtain ⟨a, sa, ha⟩ := h.typed
  let M : Hy (ℝ →L[ℝ] ℝ) :=
    (((ContinuousLinearMap.lsmul ℝ ℝ).flip (v+δ-u)).comp
      (ContinuousLinearMap.lsmul ℝ ℝ K))
  have supp (q : Hy ℝ) (hq : Ev (B (pack q v X Y) ≠ 0)) : ‖q - 0‖ ≲[powb] 1 := by
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (sr.level_bound.mono level_le_powb)
    filter_upwards [hr, hq] with i hr hq
    have hp : q ∈ Set.Icc r⁻¹ r := hr.band _ hq
    rw [sub_zero, Real.norm_of_nonneg (((inv_pos.mpr hr.pos).trans_le hp.1).le)]
    exact hp.2
  obtain ⟨q, _, hs⟩ := exists_stationary (p := fee) (φ := fun s => M s)
    (a := fun s => B (pack s v X Y)) scaleOk sa 0 supp
    (fun q _ => ⟨.clm M, (ha (pack q v X Y)).comp_centered (f := fun s => pack s v X Y)
      (pack_q_typed _ _ _ _ _)⟩) hi
  simp_rw [ContinuousLinearMap.fderiv] at hs
  have ht : K * (v + δ - u) ≲[sub] hh ^ (-fee) := by
    refine .trans (.of_abs_le (.of_forall ?_)) hs
    intro i
    have hm := M.le_opNorm 1
    change ‖K * 1 * (v + δ - u)‖ ≤ _ at hm
    simpa using hm
  have e := scaleOk.rpow_le (a := k - fee) (b := 0.9 * k) (by upar [pk.floor])
  unfold CloseLabel
  have hn' : Ev (-(v+δ-u) = u-(v+δ)) := .of_forall (neg_sub ..)
  ugrow [hn', ht, pk.rate, scaleOk.pos, e]

theorem beam_far (h : Spin n B) (pk : Pitch k K)
    (hf : ¬ CloseLabel k (v + δ) u) :
    ‖beam K δ B v Y u X‖ ≺[powb] 1 :=
  fun hn => hf (h.beam_close pk hn)

end Spin

/-! ### Surface and estimate criterion -/

@[expose] section

/-- Regularity of the aperture and phase on a patch. Y measures the
transverse taper. -/
structure Surface (K Y : Hy ℝ) (χ Ψ : Hy (V 3 → ℝ)) : Prop where
  low : K⁻¹ ≲[sub] Y
  high : Y ≲[sub] 1
  smooth : Ev (ContDiff ℝ 1 χ)
  small : Ev (∀ p ∈ tsupport χ, ‖p‖ ≤ 1)
  phase {p : Hy (V 3)} : Ev (p ∈ tsupport χ) → JetAt sub 2 1 Ψ p
  val {p : Hy (V 3)} : Ev (p ∈ tsupport χ) → χ p ≲[sub] 1
  label {p : Hy (V 3)} : Ev (p ∈ tsupport χ) → pd 0 χ p ≲[sub] K
  side {p : Hy (V 3)} : Ev (p ∈ tsupport χ) →
    ∀ i : Hy (Fin 2), Y * pd i.succ χ p ≲[sub] 1

/-- Squared angular gradient plus regularisation; equivalent to Pane.m.
Here we just spell out the same definition without the other Pane data. -/
def weight (K R : ℝ) (Ψ : V 3 → ℝ) (p : V 3) : ℝ :=
  R / K + ∑ i : Fin 2, pd i.succ Ψ p * pd i.succ Ψ p

structure Hedge (K R : Hy ℝ) : Prop where
  pos : Ev (0 < R)
  low : K⁻¹ ≲[sub] R
  high : R ≲[sub] 1

/-- Criterion at a point for the IBP step to give a factor 1/(Kα). -/
structure Discount (K R Y : Hy ℝ) (χ Ψ : Hy (V 3 → ℝ)) (p : Hy (V 3))
    (α : Hy ℝ) : Prop where
  size : α ≲[sub] R * Y ^ 2
  label : α * pd 0 χ p ≲[sub] 1
  regular : α * R ≲[sub] weight K R Ψ p
  hessian (i j : Hy (Fin 2)) :
    α * pd j.succ (pd i.succ Ψ) p ≲[sub] weight K R Ψ p

def αweight (K gain d e x y : ℝ) : ℝ :=
  (logWeight K d x * logWeight K e y) / (K * gain)

/-- Criterion on a patch for obtaining the indicated gain, given
output label plus offset equal to c. The centers can be chosen fiber-by-fiber. -/
structure LensGain (k K R Y : Hy ℝ) (χ Ψ : Hy (V 3 → ℝ)) (c gain : Hy ℝ) :
    Prop where
  floor : 1 ≲[powb] gain
  hedge : Hedge K R
  centers (u : Hy ℝ) : CloseLabel k c u →
    ∃ d : Hy ℝ, ∀ x : Hy ℝ, ∃ e : Hy ℝ, ∀ y : Hy ℝ,
      Ev (tx u (two x y) ∈ tsupport χ) →
      Discount K R Y χ Ψ (tx u (two x y)) (αweight K gain d e x y)

/-- Incoming transverse control. -/
def Feed (Ψ : Hy (V 3 → ℝ)) (g : Hy Msg) (A : Hy ℝ) (p : Hy (V 3)) : Prop :=
  JetAt sub 1 A (g (p 0 + Ψ p)) (base p)

structure Light (k : Hy ℝ) (χ Ψ : Hy (V 3 → ℝ)) (c : Hy ℝ)
    (g : Hy Msg) (A : Hy ℝ) : Prop where
  smooth : Ev (ContDiff ℝ 1 (Function.uncurry g))
  floor : 1 ≲[powb] A
  near {p : Hy (V 3)} : Ev (p ∈ tsupport χ) → CloseLabel k c (p 0) → Feed Ψ g A p
  broad {p : Hy (V 3)} : Ev (p ∈ tsupport χ) → ∃ a : Hy ℝ, a ≲[powb] 1 ∧ Feed Ψ g a p

end

variable {χ Ψ : Hy (V 3 → ℝ)} {p : Hy (V 3)}
  {δ v R Y α : Hy ℝ} {g : Hy Msg}

section
omit [Fact Scale.Ok]

theorem weight_lemmata (kp : Ev (0 < K)) (rp : Ev (0 < R)) (Ψ : Hy (V 3 → ℝ))
    (p : Hy (V 3)) :
    Ev (0 < weight K R Ψ p) ∧
    R / K ≲[sub] weight K R Ψ p ∧
    ∀ i : Hy (Fin 2), pd i.succ Ψ p ^ 2 ≲[sub] weight K R Ψ p := by
  have lo : Ev (0 < R/K) := by ugrow [kp, rp]
  have reg : Ev (R/K ≤ weight K R Ψ p) :=
    .of_forall (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  refine ⟨by ugrow [lo, reg], by ugrow [lo, reg], fun i =>
    .of_le (.of_forall (sq_nonneg _)) (lo.mono fun h => ?_)⟩
  rw [sq]
  exact le_add_of_nonneg_of_le h.le
    (Finset.single_le_sum (fun i _ => mul_self_nonneg (pd i.succ Ψ p)) (Finset.mem_univ i))

namespace Surface

variable (sf : Surface K Y χ Ψ)
include sf

theorem second (hp : Ev (p ∈ tsupport χ)) (i j : Hy (Fin 3)) :
    pd j (pd i Ψ) p ≲[sub] 1 := by
  have h := (((sf.phase hp).pd (k := 1) i).pd (k := 0) j).val
  ugrow [h]

theorem cd : Ev (∀ p ∈ tsupport χ, ContDiffAt ℝ 2 Ψ p) :=
  ev_forall.mpr fun p => ev_imp.mpr fun hp => by simpa using (sf.phase hp).cd

theorem compact : Ev (HasCompactSupport χ) :=
  sf.small.mono fun h => (isCompact_closedBall (0 : V 3) 1).of_isClosed_subset
    (isClosed_tsupport _) (fun p hp => by simpa using h p hp)

theorem shift (hg : Ev (Continuous (Function.uncurry g))) :
    Ev (Cpt (shiftLabel χ Ψ g)) := by
  filter_upwards [sf.cd, sf.smooth, sf.compact, hg] with i h hs hc hg
  exact Round.shiftLabel_cpt ⟨hs.continuous, hc⟩ (fun p hp => (h p hp).continuousAt) hg

theorem refract_smooth (hB : SpoolOK B) (hg : Ev (Continuous (Function.uncurry g))) :
    Ev (ContDiff ℝ ∞ (Function.uncurry (refract K δ B χ Ψ g))) := by
  obtain ⟨_, _, hb⟩ := (Spin.of_spool hB).round
  filter_upwards [hb, sf.shift hg] with i hb hc
  exact hb.refract_smooth hc

end Surface
end

private theorem Surface.crude (sf : Surface K Y χ Ψ) (hp : Ev (p ∈ tsupport χ))
    (pk : Pitch k K) (r : Hedge K R) :
    Discount K R Y χ Ψ p (K⁻¹ ^ 3) := by
  have reg := (weight_lemmata pk.pos r.pos Ψ p).2.1
  exact ⟨by ugrow [r.low, sf.low], by ugrow [sf.label hp, pk.high],
    by ugrow [reg, pk.high],
    fun i j => by ugrow [pk.high, sf.second hp i.succ j.succ, reg, r.low]⟩

/-! ### Pointwise estimate for the corrected integrand -/

namespace Pane

section
omit [Fact Scale.Ok]

structure Spot (s : Hy Pane) (Y : Hy ℝ) (p : Hy (V 3)) (α : Hy ℝ) : Prop where
  sf : Surface s.K Y s.χ s.Ψ
  here : Ev (s.Here p)
  d : Discount s.K s.R Y s.χ s.Ψ p α

namespace Spot

variable {s : Hy Pane} (h : Spot s Y p α)
include h

private theorem in_ap : Ev (p ∈ tsupport s.χ) := h.here.mono fun e => e.2

private theorem pos : Ev (0 < s.m p) := h.here.mono fun e => e.1.m_pos

private theorem sq (i : Hy (Fin 2)) : s.F i p ^ 2 ≲[sub] s.m p :=
  (weight_lemmata (h.here.mono fun e => e.1.K)
    (h.here.mono fun e => e.1.R) s.Ψ p).2.2 i

private theorem reg : α * s.R ≲[sub] s.m p := h.d.regular

private theorem slope (i : Hy (Fin 2)) :
    α * s.F i p ≲[sub] Y * s.m p := by
  ugrow [h.reg, h.d.size, h.sq i]

private theorem tilt (i : Hy (Fin 2)) :
    α * s.A i p ≲[sub] Y := by
  unfold A
  ugrow [h.slope i]

private theorem cross (i j : Hy (Fin 2)) :
    s.A i p * s.F j p ≲[sub] 1 := by
  unfold A
  ugrow [h.sq i, h.sq j]

private theorem deriv {z : Hy ℝ} (j : Hy (Fin 3))
    (hz : ∀ i : Hy (Fin 2), z * pd j (s.F i) p ≲[sub] s.m p) (i : Hy (Fin 2)) :
    z * pd j (s.A i) p ≲[sub] 1 := by
  have dm : z * s.A i p * pd j s.m p ≲[sub] s.m p := by
    have e : Ev (pd j s.m p = 2 * s.F 0 p * pd j (s.F 0) p +
        2 * s.F 1 p * pd j (s.F 1) p) :=
      h.here.mono fun he => by rw [he.pd_m, Fin.sum_univ_two]
    ugrow [e, h.cross i 0, h.cross i 1, hz 0, hz 1]
  ugrow [dm, hz i, h.pos, h.here.mono fun he => he.pd_A j i]

private theorem a_bound : s.a p ≲[sub] 1 := by
  unfold a
  ugrow [((h.sf.phase h.in_ap).pd (k := 1) 0).val]

private theorem val : s.χ p ≲[sub] 1 := h.sf.val h.in_ap

private theorem left_bound (i : Hy (Fin 2)) :
    α * s.left i p ≲[sub] 1 := by
  unfold left
  ugrow [h.tilt i, h.sf.high, h.a_bound, h.val]

private theorem left_deriv (i : Hy (Fin 2)) :
    α * pd i.succ (s.left i) p ≲[sub] 1 := by
  have da : pd i.succ s.a p ≲[sub] 1 :=
    .trans (.of_ev_eq (h.here.mono fun he => he.pd_a i.succ)) (h.sf.second h.in_ap 0 i.succ)
  have dA : α * pd i.succ (s.A i) p ≲[sub] 1 :=
    h.deriv i.succ (fun j => h.d.hessian j i) i
  ugrow [h.here.mono fun he => he.pd_left i.succ i, da, dA,
    h.tilt i, h.sf.high, h.a_bound, h.val, h.sf.side h.in_ap i]

private theorem right_deriv (i : Hy (Fin 2)) :
    α * pd 0 (s.right i) p ≲[sub] 1 := by
  have df (j : Hy (Fin 2)) : pd 0 (s.F j) p ≲[sub] 1 := h.sf.second h.in_ap j.succ 0
  have dA : α * s.F i p * pd 0 (s.A i) p ≲[sub] 1 :=
    h.deriv 0 (fun j => by ugrow [h.slope i, h.sf.high, df j]) i
  ugrow [h.here.mono fun he => he.pd_right 0 i, df i, dA,
    h.cross i i, h.tilt i, h.sf.high, h.val, h.d.label]

private theorem ratio : α * (s.χ p * s.R / s.m p) ≲[sub] 1 := by
  ugrow [h.val, h.reg]

end Spot

@[expose] def roll (s : Pane) (p : V 3) : ℝ :=
  ‖s.beam p‖ + ‖s.prim p‖ + ‖pd (Fin.succ 0) s.prim p‖ + ‖pd (Fin.succ 1) s.prim p‖

end

end Pane

section
omit [Fact Scale.Ok]

variable {X Y : Hy (EAlg.Ten ℂ)} {A B : Hy ℝ}

theorem cost_mulVec {M : Hy Proc}
    (hm : ‖M‖ ≲[sub] A) (hx : ‖X‖ ≲[sub] B) :
    ‖M *ᵥ X‖ ≲[sub] A * B := by
  obtain ⟨C, _, hc⟩ := bil_mulVec.bound
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (hc _ _)))
    (.mul (.mul_left (.const _) hm) hx)

private theorem cost_add (hx : α * ‖X‖ ≲[sub] A) (hy : α * ‖Y‖ ≲[sub] A) :
    α * ‖X + Y‖ ≲[sub] A := by vgrow [hx, hy]

private theorem cost_add_unweighted (hx : ‖X‖ ≲[sub] A) (hy : ‖Y‖ ≲[sub] A) :
    ‖X + Y‖ ≲[sub] A := by vgrow [hx, hy]

private theorem cost_smul (hB : α * B ≲[sub] 1) (hx : ‖X‖ ≲[sub] A) :
    α * ‖B • X‖ ≲[sub] A := by vgrow [hB, hx]

end

namespace Pane

variable {s : Hy Pane} {C : Hy ℝ}

section
omit [Fact Scale.Ok]

private theorem Spot.charge_cost (h : Spot s Y p α) (feed : Feed s.Ψ s.g C p) :
    α * ‖s.charge p‖ ≲[sub] s.roll p * C := by
  have read : ‖s.read p‖ ≲[sub] C := feed.val
  have qb : ‖s.beam p‖ ≲[sub] s.roll p := by unfold roll; ugrow []
  have qp : ‖s.prim p‖ ≲[sub] s.roll p := by unfold roll; ugrow []
  have res (i : Hy (Fin 2)) (qi : ‖pd i.succ s.prim p‖ ≲[sub] s.roll p) :
      α * ‖s.residual i p‖ ≲[sub] s.roll p * C := by
    have diff : α * (pd i.succ (s.left i) p - pd 0 (s.right i) p) ≲[sub] 1 := by
      simp_rw [mul_sub]; exact (h.left_deriv i).sub (h.right_deriv i)
    have dr : ‖s.dRead i p‖ ≲[sub] C := (feed.pd (k := 0) i.succ).val
    exact cost_add (cost_smul diff (cost_mulVec qp read)) (cost_smul (h.left_bound i)
      (cost_add_unweighted (cost_mulVec qi read) (cost_mulVec qp dr)))
  have r0 := res 0 (by unfold roll; ugrow [])
  have r1 := res 1 (by unfold roll; ugrow [])
  exact .trans (.of_ev_eq (h.here.mono fun he => by rw [he.charge_eq, Fin.sum_univ_two]))
    (cost_add (cost_smul h.ratio (cost_mulVec qb read)) (cost_add r0 r1))

end

private theorem roll_cap (h : Spin 2 s.B)
    {cap : Hy ℝ → Prop}
    (norm_cost : ∀ {D : Hy Spool}, Spin 1 D → cap ‖ray s.K s.δ D s.v s.Y p‖)
    (add : ∀ {x y : Hy ℝ}, cap x → cap y → cap (x + y))
    (congr : ∀ {x y : Hy ℝ}, cap y → Ev (x = y) → cap x) : cap (s.roll p) := by
  have hb := h.prim
  have le : Ev (1 ≤ (2 : ℕ)) := .of_forall (by intro; decide)
  have side (i : Fin 2) : cap ‖pd i.succ s.prim p‖ := by
    obtain ⟨_, _, hr⟩ := hb.round
    exact congr (norm_cost (hb.partialOne (.src i.succ)))
      (hr.mono fun h => congrArg norm (h.ray_side _ _))
  exact add (add (add (norm_cost (h.mono le)) (norm_cost (hb.mono le))) (side 0)) (side 1)

private theorem roll_far (h : Spin 2 s.B) (pk : Pitch k s.K)
    (hf : ¬ CloseLabel k (s.v + s.δ) (p 0)) :
    s.roll p ≺[powb] 1 :=
  roll_cap h (cap := fun x => x ≺[powb] 1)
    (fun hd => hd.beam_far pk hf)
    (fun hx hy => by ugrow [hx, hy])
    (fun hy e => by ugrow [hy, e])

private theorem roll_decay (h : Spin 2 s.B) :
    (|s.v + s.δ - p 0| + s.K⁻¹) * s.roll p ≲[sub] 1 :=
  roll_cap h (cap := fun x => (|s.v + s.δ - p 0| + s.K⁻¹) * x ≲[sub] 1)
    (fun hd => hd.beam_decay)
    (fun hx hy => by simp_rw [mul_add]; exact hx.add hy)
    (fun hy e => by ugrow [hy, e])

end Pane

/-! ### Integral bound -/

omit [Fact Scale.Ok] in
theorem logWeight_raw {x c : Hy ℝ} (pk : Ev (0 < K)) (hx : Ev (|x| ≤ 1)) :
    logWeight K c x ≲[sub] |x - c| + K⁻¹ :=
  .of_le (pk.mono fun h => (logWeight_pos h).le) (hx.mono fun h => (logWeight_le h).1)

theorem Pitch.logWeight_bound {x c : Hy ℝ} (pk : Pitch k K) (hx : Ev (|x| ≤ 1)) :
    logWeight K c x ≲[sub] 1 :=
  .trans (.of_le (pk.pos.mono fun h => (logWeight_pos h).le)
    (hx.mono fun h => (logWeight_le h).2)) (by ugrow [pk.high])

namespace Pane

structure Ready (s : Hy Pane) (k Y gain C : Hy ℝ) : Prop where
  pk : Pitch k s.K
  sf : Surface s.K Y s.χ s.Ψ
  lens : LensGain k s.K s.R Y s.χ s.Ψ (s.v + s.δ) gain
  light : Light k s.χ s.Ψ (s.v + s.δ) s.g C
  spin : Spin 2 s.B

namespace Ready

variable {s : Hy Pane} {gain C : Hy ℝ} (h : Ready s k Y gain C)
include h

omit [Fact Scale.Ok] in
private theorem good : Ev s.Good := by
  obtain ⟨r, _, hr⟩ := h.spin.round
  filter_upwards [h.pk.pos, h.lens.hedge.pos, hr, h.sf.smooth, h.sf.compact, h.sf.cd,
    h.light.smooth] with i pk rp hr sm cp cd msg
  exact ⟨pk, rp, ⟨r, hr⟩, sm, cp, cd, msg⟩

omit [Fact Scale.Ok] in
private theorem here (hp : Ev (p ∈ tsupport s.χ)) : Ev (s.Here p) :=
  h.good.and hp

omit [Fact Scale.Ok] in
private theorem small (hp : Ev (p ∈ tsupport s.χ)) (i : Fin 3) : Ev (|p i| ≤ 1) := by
  filter_upwards [hp, h.sf.small] with _ hp hs
  exact (norm_le_pi_norm _ i).trans (hs _ hp)

private theorem far (hp : Ev (p ∈ tsupport s.χ))
    (hf : ¬ CloseLabel k (s.v + s.δ) (p 0)) :
    ‖s.charge p‖ ≲[sub] s.K * (C * gain) := by
  obtain ⟨a, ha, feed⟩ := h.light.broad hp
  have spot : Spot s Y p (s.K⁻¹ ^ 3) :=
    ⟨h.sf, h.here hp, h.sf.crude hp h.pk h.lens.hedge⟩
  have negl : ‖s.charge p‖ ≺[powb] 1 := by
    ugrow [(spot.charge_cost feed).mono sub_le_powb, roll_far h.spin h.pk hf, ha, h.pk.moderate]
  ugrow [negl, sub_le_powb, h.pk.moderate, h.light.floor, h.lens.floor]

private theorem near (hp : Ev (p ∈ tsupport s.χ))
    (hc : CloseLabel k (s.v + s.δ) (p 0))
    (d : Discount s.K s.R Y s.χ s.Ψ p α) :
    logWeight s.K (s.v + s.δ) (p 0) * (α * ‖s.charge p‖) ≲[sub] C := by
  have spot : Spot s Y p α := ⟨h.sf, h.here hp, d⟩
  have decay : logWeight s.K (s.v + s.δ) (p 0) * s.roll p ≲[sub] 1 := by
    refine .trans (.mul (logWeight_raw h.pk.pos (h.small hp 0)) .rfl) ?_
    exact .trans (.of_ev_eq (.of_forall (by intro; rw [abs_sub_comm]))) (roll_decay h.spin)
  ugrow [decay, spot.charge_cost (h.light.near hp hc)]

private def weighted (s : Pane) (u d x e y : ℝ) :=
  logWeight s.K (s.v + s.δ) u * logWeight s.K d x * logWeight s.K e y *
    ‖s.charge (tx u (two x y))‖

private theorem pointwise {u d x e y : Hy ℝ}
    (disc : CloseLabel k (s.v + s.δ) u →
      Ev (tx u (two x y) ∈ tsupport s.χ) →
      Discount s.K s.R Y s.χ s.Ψ (tx u (two x y)) (αweight s.K gain d e x y)) :
    weighted s u d x e y ≲[sub] s.K * (C * gain) := by
  unfold weighted
  by_cases hp : Ev (tx u (two x y) ∈ tsupport s.χ)
  · by_cases hc : CloseLabel k (s.v + s.δ) u
    · have hn := h.near hp hc (disc hc hp)
      simp only [αweight, tx_zero] at hn
      ugrow [hn, h.pk.pos, h.lens.floor]
    · have hw₀ := h.small hp 0
      have hw₁ := h.small hp 1
      have hw₂ := h.small hp 2
      exact .mul_left
        (.mul_left (.mul_left (h.pk.logWeight_bound (x := u) hw₀)
          (h.pk.logWeight_bound (x := x) hw₁)) (h.pk.logWeight_bound (x := y) hw₂))
        (h.far hp hc)
  · refine .trans (.of_ev_eq ((ev_not.mpr hp).mono fun hp => ?_)) .zero
    rw [off_charge hp, norm_zero, mul_zero]

private theorem centers (u : Hy ℝ) :
    ∃ d : Hy ℝ, ∀ x : Hy ℝ, ∃ e : Hy ℝ, ∀ y : Hy ℝ,
      weighted s u d x e y ≲[sub] s.K * (C * gain) := by
  by_cases hc : CloseLabel k (s.v + s.δ) u
  · obtain ⟨d, hd⟩ := h.lens.centers u hc
    refine ⟨d, fun x => ?_⟩
    obtain ⟨e, he⟩ := hd x
    exact ⟨e, fun y => h.pointwise (fun _ => he y)⟩
  · exact ⟨0, fun _ => ⟨0, fun _ => h.pointwise (fun hn => (hc hn).elim)⟩⟩

private theorem estimate :
    ‖refract s.K s.δ s.B s.χ s.Ψ s.g s.v s.Y‖ ≲[sub] C * gain := by
  have hw : Ev (∃ u, ∀ d, ∃ x, ∀ e, ∃ y,
      s.K * ‖refract s.K s.δ s.B s.χ s.Ψ s.g s.v s.Y‖ ≤
        logLoss s.K ^ 3 * weighted s u d x e y) := by
    filter_upwards [h.good, h.sf.small] with i hg sm
    have hs (p) (hp : s.charge p ≠ 0) : ‖p‖ ≤ 1 :=
      sm p (by_contra fun he => hp (off_charge he))
    have w := exists_log_three hg.K hg.charge_cpt hs (s.v + s.δ)
    rw [hg.integral_charge, norm_smul, Real.norm_of_nonneg hg.K.le] at w
    exact w
  obtain ⟨u, hu⟩ := ev_exists.mp hw
  obtain ⟨d, hd⟩ := h.centers u
  obtain ⟨x, hx⟩ := ev_exists.mp (hu.all d)
  obtain ⟨e, he⟩ := hd x
  obtain ⟨y, hy⟩ := ev_exists.mp (hx.all e)
  ugrow [h.pk.loss, h.pk.pos, hy, he y]

end Ready
end Pane

omit [Fact Scale.Ok] in
theorem spin_deriv (hB : SpoolOK B) (l : Hy (List (Fin 3)))
    (hl : Ev (l.length ≤ giant 1400)) :
    Spin 2 (pds (l.map Arg.dst) B) := by
  refine (Spin.of_spool hB).partials _ ?_
  simp_rw [List.length_map]
  upar [hl]

omit [Scale] [Fact Scale.Ok] in
theorem transverse_sm (h : Ev (ContDiff ℝ ∞ (Function.uncurry g))) (v : Hy ℝ)
    (z : Hy (V 3)) (n : Hy ℕ) :
    Ev (ContDiffAt ℝ n (g v) z) :=
  h.mono fun h =>
    (h.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr (le_top (α := ℕ∞) (a := n)))

omit [Fact Scale.Ok] in
theorem depth_powClosed : sub.PowClosed (giant 1400) :=
  sub_powers (by upar)

/-- Transverse jet cost for one junction lens followed by a through passage. -/
theorem LensGain.estimate {gain C : Hy ℝ}
    (h : LensGain k K R Y χ Ψ (v+δ) gain)
    (pk : Pitch k K) (sf : Surface K Y χ Ψ)
    (light : Light k χ Ψ (v+δ) g C)
    (hB : SpoolOK B) (z : Hy (V 3)) :
    JetAt sub (giant 1400) (C * gain) (refract K δ B χ Ψ g v) z := by
  have hg := light.smooth.mono fun h => h.continuous
  refine JetAt.of_pds (transverse_sm (sf.refract_smooth hB hg) v z _) (fun l hl => ?_)
    depth_powClosed
  let s : Hy Pane := ⟨K, R, δ, pds (l.map Arg.dst) B, χ, Ψ, g, v, z⟩
  have ready : Pane.Ready s k Y gain C := ⟨pk, sf, h, light, spin_deriv hB l hl⟩
  obtain ⟨_, _, hb⟩ := (Spin.of_spool hB).round
  refine .trans (.of_ev_eq ?_) ready.estimate
  filter_upwards [hb, sf.shift hg] with i hb hc
  exact congrArg norm (hb.refract_pds hc _)

/-! ### Geometry -/

namespace Surface

variable (sf : Surface K Y χ Ψ)
include sf
omit [Fact Scale.Ok]

theorem unit (hp : Ev (p ∈ tsupport χ)) : Ev (‖p‖ ≤ 1) := by
  filter_upwards [hp, sf.small] with i hp hs
  exact hs _ hp

theorem proj_unit (hp : Ev (p ∈ tsupport χ)) (i : Hy (Fin 2)) :
    Ev (|sp p i| ≤ 1) :=
  (sf.unit hp).mono fun h => (norm_le_pi_norm p i.succ).trans h

private theorem pick (S : Hy (Set (V 3))) (hs : Ev (IsClosed S)) :
    ∃ c : Hy (V 3), ∀ p : Hy (V 3), Ev (p ∈ tsupport χ) → Ev (p ∈ S) →
      Ev (c ∈ tsupport χ) ∧ Ev (c ∈ S) ∧ ‖gradY Ψ c‖ ≲[sub] ‖gradY Ψ p‖ := by
  have h : Ev (∃ c, ∀ p ∈ tsupport χ ∩ S,
      c ∈ tsupport χ ∩ S ∧ ‖gradY Ψ c‖ ≤ ‖gradY Ψ p‖) := by
    filter_upwards [sf.compact, sf.cd, hs] with i hc hq hs
    by_cases hn : (tsupport χ ∩ S).Nonempty
    · obtain ⟨c, hc, hm⟩ := (hc.inter_right hs).exists_isMinOn hn
        (f := fun p => ‖gradY Ψ p‖) (fun p hp =>
          ((continuousAt_pi.mpr fun i : Fin 2 =>
            ((hq p hp.1).pd (m := 1) i.succ le_rfl).continuousAt) : ContinuousAt (gradY Ψ) p).norm.continuousWithinAt)
      exact ⟨c, fun _ hp => ⟨hc, hm hp⟩⟩
    · exact ⟨0, fun p hp => (hn ⟨p,hp⟩).elim⟩
  obtain ⟨c, hc⟩ := ev_exists.mp h
  refine ⟨c, fun p hp hs => ?_⟩
  have w := ev_imp.mp (hc.all p) (hp.and hs)
  exact ⟨w.mono fun h => h.1.1, w.mono fun h => h.1.2,
    .of_le (.of_forall (norm_nonneg _)) (w.mono fun h => h.2)⟩

end Surface

/-! ### Marked patch -/

/-- Floor for Hessian hardness: the value at the natural y scale
K^(-1/D). -/
@[expose] def dust : Hy (ℝ → ℝ) := fun k => hh ^ (k * (1 - 2 * ι))

variable {f : Hy Focus} {r : Hy ℝ}

theorem Pitch.dust_hedge (pk : Pitch k K) : Hedge K (dust k) where
  pos := scaleOk.rpow_pos _
  high := by
    simpa only [Real.rpow_zero, dust] using scaleOk.rpow_le (b := 0) (a := k*(1-2*ι))
      (by upar [pk.k_pos])
  low := by
    have e := scaleOk.rpow_le (a := k) (b := k*(1-2*ι)) (by upar [pk.k_pos])
    unfold dust; ugrow [scaleOk.pos, pk.rate, e]

theorem Pitch.dust_full (pk : Pitch k K) :
    hh ^ (1 - 2 * ι) ≲[sub] dust k :=
  scaleOk.rpow_le (by upar [pk.ceiling])

omit [Fact Scale.Ok] in
private theorem weight_grad (kp : Ev (0 < K)) (rp : Ev (0 < R)) (Ψ : Hy (V 3 → ℝ))
    (p : Hy (V 3)) : ‖gradY Ψ p‖ ^ 2 ≲[sub] weight K R Ψ p := by
  have hw : Ev (∃ i : Fin 2, ‖gradY Ψ p‖ ≤ |pd i.succ Ψ p|) := .of_forall (by
    intro _
    obtain ⟨i, hi⟩ := Finite.exists_max (fun i => ‖gradY Ψ p i‖)
    exact ⟨i, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi⟩)
  obtain ⟨i, hi⟩ := ev_exists.mp hw
  ugrow [hi, (weight_lemmata kp rp Ψ p).2.2 i]

namespace Mark

private theorem small_side (sh : ShapeOK f) (small : f.hard p ≲[sub] dust k) :
    ‖sp p‖ ≲[sub] hh ^ (k * ι) := by
  have hr : ‖sp p‖ ^ ((D:ℝ)-2) ≲[sub] f.hard p := by
    refine .of_le (.of_forall (Real.rpow_nonneg (norm_nonneg _) _)) ?_
    filter_upwards [sh.degree, sh.defocus_nonneg, show Ev (2 ≤ D) by upar] with i hd hn h2
    unfold Focus.hard
    rw [hd, ← Real.rpow_natCast _ (D-2), Nat.cast_sub h2, Nat.cast_ofNat]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) hn
  refine (Budget.bound_rpow_iff (a := (D:ℝ)-2) sub_powers (by upar) (by upar)
    (.of_forall (norm_nonneg _)) ((scaleOk.rpow_pos _).mono fun h => h.le)).mp ?_
  exact (hr.trans small).trans (.of_ev_eq (by
    filter_upwards [scaleOk.pos, show Ev (k*(1-2*ι) = k*ι*((D:ℝ)-2)) by upar] with i hp e
    rw [dust, e, Real.rpow_mul hp.le]))

variable {z : Hy (V 3)}

private theorem soft
    (pk : Pitch k K) (sh : ShapeOK f)
    (sp₁ : f.hard p ≲[sub] dust k) (sp₂ : f.hard z ≲[sub] dust k) :
    ((f.hard p + dust k) * ‖sp p - sp z‖) ^ 2 ≲[sub] dust k / K := by
  have hd : ‖sp p - sp z‖ ≲[sub] hh ^ (k * ι) := by
    vgrow [small_side sh sp₁, small_side sh sp₂]
  have cmp : dust k * (hh ^ (k * ι))^2 ≲[sub] hh ^ k := by
    have he := scaleOk.rpow_le (a := k*(1-2*ι) + 2*(k*ι)) (b := k) (by upar)
    unfold dust
    ugrow [he, scaleOk.pos]
  ugrow [hd, sp₁, cmp, pk.rate, scaleOk.pos]

omit [Fact Scale.Ok] in
private theorem pair (lp : LensPatch f Ψ r)
    (hp : Ev (‖p‖ < r)) (hz : Ev (‖z‖ < r)) (hz0 : Ev (z 0 = p 0)) :
    max (f.hard p) (f.hard z) * ‖sp p - sp z‖ ≲[sub]
      ‖gradY Ψ p - gradY Ψ z‖ + hh^(1-2*ι) * ‖sp p - sp z‖ := by
  have e : Ev (tx (p 0) (sp z) = z) := hz0.mono fun e => by rw [← e, tx_sp]
  have ez : Ev (‖tx (p 0) (sp z)‖ < r) := by
    filter_upwards [hz, e] with i hz e; rwa [e]
  have H := (lp.pair (x := sp p) (by simpa) ez).2.mono level_le_sub
  simp only [tx_sp] at H
  exact .trans (.of_ev_eq (e.mono fun e => by rw [e]))
    (H.trans (.of_ev_eq (e.mono fun e => by rw [e])))

/-- Radius estimate around a best gradient match z. -/
theorem radius (pk : Pitch k K) (lp : LensPatch f Ψ r)
    (rp : Ev (0 < R)) (larger : dust k ≲[sub] R)
    (hp : Ev (‖p‖ < r)) (hz : Ev (‖z‖ < r)) (hz0 : Ev (z 0 = p 0))
    (least : ‖gradY Ψ z‖ ≲[sub] ‖gradY Ψ p‖) :
    ((f.hard p + dust k) * ‖sp p - sp z‖) ^ 2 ≲[sub] weight K R Ψ p := by
  let H : Hy ℝ := max (f.hard p) (f.hard z)
  have h1 : f.hard p ≲[sub] H :=
    .of_le (lp.shape.hard_nonneg _) (.of_forall (le_max_left ..))
  have h2 : f.hard z ≲[sub] H :=
    .of_le (lp.shape.hard_nonneg _) (.of_forall (le_max_right ..))
  by_cases sm : H ≲[sub] dust k
  · exact (soft pk lp.shape (h1.trans sm) (h2.trans sm)).trans
      (.trans (by ugrow [larger]) (weight_lemmata pk.pos rp Ψ p).2.1)
  · have subGrad : ‖gradY Ψ p - gradY Ψ z‖ ≲[sub] ‖gradY Ψ p‖ := by vgrow [least]
    have large : H * ‖sp p - sp z‖ ≲[sub] ‖gradY Ψ p‖ := by
      unfold H at *
      ugrow [pair lp hp hz hz0, sm, pk.dust_full, subGrad]
    ugrow [large, sm, h1, weight_grad pk.pos rp Ψ p]

private theorem second (pk : Pitch k K) (lp : LensPatch f Ψ r) (hp : Ev (‖p‖ < r))
    (i j : Hy (Fin 2)) :
    pd j.succ (pd i.succ Ψ) p ≲[sub] f.hard p + dust k := by
  have cmp : Ev (|pd j.succ (pd i.succ Ψ) p| ≤
      ‖fderiv ℝ (gradY Ψ) p (tx 0 (Pi.single j 1))‖) := by
    filter_upwards [((lp.jets p hp).of_le (j := 2) (by upar)).cd] with a ha
    have hg : DifferentiableAt ℝ (gradY Ψ) p :=
      differentiableAt_pi.mpr fun l =>
        (ha.pd (m := 1) l.succ le_rfl).differentiableAt one_ne_zero
    have e : tx 0 (Pi.single j 1) = Pi.single j.succ 1 := by
      ext a; induction a using Fin.cases <;> simp [Pi.single_apply]
    change |pd j.succ (fun z => gradY Ψ z i) p| ≤ _
    rw [pd_apply hg, e]
    exact norm_le_pi_norm (pd j.succ (gradY Ψ) p) i
  have bd := (lp.hessian hp (Pi.single j 1)).1.mono level_le_sub
  simp only [Pi.norm_single, norm_one, mul_one] at bd
  ugrow [cmp, bd, pk.dust_full, lp.shape.hard_nonneg p, pk.dust_hedge.pos]

end Mark

/-- Conditions for a marked gain 1/(KR). The choice R = dust is usual
when no bonus is needed. The lower Hessian and taper requirements are
local in label. -/
structure Marked (f : Hy Focus) (k K R Y : Hy ℝ) (χ Ψ : Hy (V 3 → ℝ)) (c : Hy ℝ) : Prop where
  patch : ∃ r : Hy ℝ, LensPatch f Ψ r ∧ Ev (∀ p ∈ tsupport χ, ‖p‖ < r)
  hedge : Hedge K R
  floor : dust k ≲[sub] R
  side {p : Hy (V 3)} : Ev (p ∈ tsupport χ) → ‖sp p‖ ≲[sub] Y
  near {p : Hy (V 3)} : Ev (p ∈ tsupport χ) → CloseLabel k c (p 0) →
    R ≲[sub] f.hard p + dust k ∧ R * pd 0 χ p ≲[sub] 1

namespace Marked

variable {c : Hy ℝ} (h : Marked f k K R Y χ Ψ c)
  (pk : Pitch k K) (sf : Surface K Y χ Ψ)
include h pk sf

private theorem discount {z : Hy (V 3)} (hp : Ev (p ∈ tsupport χ))
    (hc : CloseLabel k c (p 0)) (hz : Ev (z ∈ tsupport χ))
    (hz0 : Ev (z 0 = p 0)) (least : ‖gradY Ψ z‖ ≲[sub] ‖gradY Ψ p‖) :
    Discount K R Y χ Ψ p (αweight K (K*R)⁻¹ (sp z 0) (sp z 1) (sp p 0) (sp p 1)) := by
  have logs (i : Fin 2) :
      logWeight K (sp z i) (sp p i) ≲[sub] ‖sp p - sp z‖ + K⁻¹ := by
    refine (logWeight_raw pk.pos (sf.proj_unit hp i)).trans ?_
    refine .of_le (pk.pos.mono fun h => add_nonneg (abs_nonneg _) (inv_nonneg.mpr h.le))
      (.of_forall (add_le_add_left ?_ _))
    exact norm_le_pi_norm (sp p - sp z) i
  let α : Hy ℝ := αweight K (K*R)⁻¹ (sp z 0) (sp z 1) (sp p 0) (sp p 1)
  have bound : α ≲[sub] R * (‖sp p - sp z‖ + K⁻¹)^2 := by
    unfold α αweight; ugrow [logs 0, logs 1]
  have size : α ≲[sub] R * Y^2 := by vgrow [bound, h.side hp, h.side hz, sf.low]
  obtain ⟨lower, taper⟩ := h.near hp hc
  obtain ⟨r, lp, small⟩ := h.patch
  have sm := ev_imp.mp (small.all p) hp
  have radius := Mark.radius pk lp h.hedge.pos h.floor sm
    (ev_imp.mp (small.all z) hz) hz0 least
  have paid {x : Hy ℝ} (hx : x ≲[sub] f.hard p + dust k) (hx' : x ≲[sub] 1) :
      α * x ≲[sub] weight K R Ψ p := by
    ugrow [bound, lower, radius, hx, hx', pk.high,
      (weight_lemmata pk.pos h.hedge.pos Ψ p).2.1]
  change Discount _ _ _ _ _ _ α
  exact ⟨size, by ugrow [size, taper, sf.high], paid lower h.hedge.high,
    fun i j => paid (Mark.second pk lp sm i j) (sf.second hp i.succ j.succ)⟩

theorem gain : LensGain k K R Y χ Ψ c (K*R)⁻¹ where
  floor := by ugrow [pk.moderate, h.hedge.pos, h.hedge.high.mono sub_le_powb]
  hedge := h.hedge
  centers u hu := by
    obtain ⟨z, hz⟩ := sf.pick {p | p 0 = u}
      (.of_forall (isClosed_eq (continuous_apply _) continuous_const))
    refine ⟨sp z 0, fun x => ⟨sp z 1, fun y hp => ?_⟩⟩
    obtain ⟨hz, hz0, least⟩ := hz _ hp (.of_forall rfl)
    exact h.discount pk sf hp hu hz hz0 least

end Marked

/-! ### Rank case -/

omit [Fact Scale.Ok] in
theorem micro_disk {E : Type} [NormedAddCommGroup E]
    (P : Hy (E → Prop)) (small : ∀ p : Hy E, Mic 0 0 p → Ev (P p)) :
    ∃ r : Hy ℝ, Std YY r ∧ Ev (0 < r) ∧ Ev (∀ p, ‖p‖ ≤ r → P p) := by
  by_contra hn
  have bad (n : Hy ℕ) (sn : Std YY n) :
      Ev (∃ p, ‖p‖ ≤ ((n : ℝ) + 1)⁻¹ ∧ ¬ P p) := by
    simp only [← Classical.not_imp, ← not_forall, ev_not]
    exact fun h => hn ⟨_, sn.map (fun n => ((n : ℝ) + 1)⁻¹),
      .of_forall (by intro; positivity), h⟩
  obtain ⟨n, _, hi, hb⟩ := std_overspill (fun n => ∃ p, ‖p‖ ≤ ((n : ℝ)+1)⁻¹ ∧ ¬ P p) bad
  obtain ⟨p, hp⟩ := ev_exists.mp hb
  obtain ⟨hp, hnp⟩ := ev_and.mp hp
  apply ev_not.mp hnp
  apply small
  apply Mic.of_zero
  simp only [sub_zero]
  have big := huge_natCast_iff.mpr hi
  ugrow [hp, big.pos, big.one_strict_level]

@[expose] def RankRadius (Ψ : Hy (V 3 → ℝ)) (r : Hy ℝ) : Prop :=
  ∀ p z : Hy (V 3), Ev (‖p‖ ≤ r) → Ev (‖z‖ ≤ r) →
    Ev (z 0 = p 0 ∧ sp z 0 = sp p 0) →
    sp p 1 - sp z 1 ≲[sub] ‖gradY Ψ p‖ + ‖gradY Ψ z‖

omit [Scale] [Fact Scale.Ok] in
private theorem rank_chord {Ψ : V 3 → ℝ} {r : ℝ}
    (h : ∀ p, ‖p‖ ≤ r → DifferentiableAt ℝ (pd 2 Ψ) p ∧
      ‖fderiv ℝ (pd 2 Ψ) p - fderiv ℝ (pd 2 Ψ) 0‖ ≤ |pd 2 (pd 2 Ψ) 0| / 2)
    {p z : V 3} (hp : ‖p‖ ≤ r) (hz : ‖z‖ ≤ r)
    (e : z 0 = p 0 ∧ sp z 0 = sp p 0) :
    |pd 2 (pd 2 Ψ) 0| * |sp p 1 - sp z 1| ≤
      2 * (‖gradY Ψ p‖ + ‖gradY Ψ z‖) := by
  let d := sp p 1 - sp z 1
  have line : p - z = d • Pi.single 2 1 := by
    change z 0 = p 0 ∧ z 1 = p 1 at e
    change _ = (p 2 - z 2) • Pi.single 2 1
    ext i
    fin_cases i <;> simp [e]
  simp_rw [← mem_closedBall_zero_iff (r := r)] at h hp hz
  have bd := (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le'
    (fun p hp => (h p hp).1) (fun p hp => (h p hp).2) hz hp
  rw [line, map_smul, norm_smul, Pi.norm_single, norm_one, mul_one, norm_sub_rev] at bd
  have q : |d| * |pd 2 (pd 2 Ψ) 0| ≤
      ‖gradY Ψ p‖ + ‖gradY Ψ z‖ + |pd 2 (pd 2 Ψ) 0| / 2 * |d| := by
    rw [← abs_mul]
    refine (norm_le_norm_add_norm_sub' (d * pd 2 (pd 2 Ψ) 0) (pd 2 Ψ p - pd 2 Ψ z)).trans (add_le_add ?_ bd)
    exact (norm_sub_le ..).trans
      (add_le_add (norm_le_pi_norm (gradY Ψ p) 1) (norm_le_pi_norm (gradY Ψ z) 1))
  change _ * |d| ≤ _
  linarith only [q]

omit [Fact Scale.Ok] in
/-- Given control of the mismatch derivatives on a microscopic disk
and one nonvanishing second derivative at the center, obtain a fixed
patch for rank pricing. -/
theorem exists_rankRadius
    (jet : ∀ p : Hy (V 3), Mic 0 0 p → JetAt (Budget.level YY) 3 1 Ψ p)
    (rank : 1 ≲[Budget.level YY] pd 2 (pd 2 Ψ) 0) :
    ∃ r : Hy ℝ, Std YY r ∧ Ev (0 < r) ∧ RankRadius Ψ r := by
  have jd (p : Hy (V 3)) (hp : Mic 0 0 p) :
      JetAt (Budget.level YY) 2 1 (pd 2 Ψ) p := (jet p hp).pd 2
  obtain ⟨r, sr, pr, hd⟩ := micro_disk (fun p => DifferentiableAt ℝ (pd 2 Ψ) p ∧
    ‖fderiv ℝ (pd 2 Ψ) p - fderiv ℝ (pd 2 Ψ) 0‖ ≤ |pd 2 (pd 2 Ψ) 0| / 2) (by
      intro p hp
      refine ev_and.mpr ⟨(jd p hp).cd.mono fun h => h.differentiableAt (by norm_num), ?_⟩
      have mi := hp.smooth (f := fderiv ℝ (pd 2 Ψ)) (fun z hz =>
        have h := (jd z hz).fderiv (k := 1)
        ⟨h.cd.mono fun h => h.differentiableAt (by norm_num),
          (h.fderiv (k := 0)).val⟩)
      ugrow [mi.tiny, rank])
  refine ⟨r, sr, pr, fun p z hp hz e => ?_⟩
  have bd : Ev (|pd 2 (pd 2 Ψ) 0| * |sp p 1 - sp z 1| ≤
      2 * (‖gradY Ψ p‖ + ‖gradY Ψ z‖)) := by
    filter_upwards [hd, hp, hz, e] with i hh hp hz he
    exact rank_chord hh hp hz he
  ugrow [rank, bd, level_le_sub]

theorem Pitch.unit_hedge (pk : Pitch k K) : Hedge K 1 where
  pos := .of_forall one_pos
  low := by ugrow [pk.high]
  high := .rfl

namespace RankRadius

variable (rank : RankRadius Ψ r) (pk : Pitch k K) (sf : Surface K 1 χ Ψ)
include rank pk sf

private theorem discount {z : Hy (V 3)} (hp : Ev (p ∈ tsupport χ))
    (hz : Ev (z ∈ tsupport χ))
    (e : Ev (z 0 = p 0 ∧ sp z 0 = sp p 0))
    (least : ‖gradY Ψ z‖ ≲[sub] ‖gradY Ψ p‖)
    (small : Ev (∀ p ∈ tsupport χ, ‖p‖ ≤ r))
    (taper : pd 0 χ p ≲[sub] 1) :
    Discount K 1 1 χ Ψ p (αweight K (√K)⁻¹ 0 (sp z 1) (sp p 0) (sp p 1)) := by
  let α : Hy ℝ := αweight K (√K)⁻¹ 0 (sp z 1) (sp p 0) (sp p 1)
  change Discount _ _ _ _ _ _ α
  have w₀ : logWeight K 0 (sp p 0) ≲[sub] 1 := pk.logWeight_bound (sf.proj_unit hp 0)
  have w₁ : logWeight K (sp z 1) (sp p 1) ≲[sub] 1 := pk.logWeight_bound (sf.proj_unit hp 1)
  have size : α ≲[sub] 1 := by unfold α αweight; ugrow [w₀, w₁, pk.pos, pk.high]
  have axis : sp p 1 - sp z 1 ≲[sub] ‖gradY Ψ p‖ :=
    (rank p z (ev_imp.mp (small.all p) hp) (ev_imp.mp (small.all z) hz) e).trans
      (.add .rfl least)
  have reg := (weight_lemmata pk.pos pk.unit_hedge.pos Ψ p).2.1
  have sharp : logWeight K (sp z 1) (sp p 1) ^ 2 ≲[sub] weight K 1 Ψ p := by
    ugrow [logWeight_raw (c := sp z 1) pk.pos (sf.proj_unit hp 1), axis,
      weight_grad pk.pos pk.unit_hedge.pos Ψ p, reg, pk.high]
  have pay : α ≲[sub] weight K 1 Ψ p := by
    unfold α αweight
    ugrow [w₀, sharp, pk.pos, reg]
  exact ⟨by simpa, size.mul_left taper, by simpa, fun i j =>
    pay.mul_right (sf.second hp i.succ j.succ)⟩

theorem gain
    (small : Ev (∀ p ∈ tsupport χ, ‖p‖ ≤ r))
    (taper : ∀ p : Hy (V 3), Ev (p ∈ tsupport χ) → pd 0 χ p ≲[sub] 1) (c : Hy ℝ) :
    LensGain k K 1 1 χ Ψ c (√K)⁻¹ where
  floor := by ugrow [pk.pos, pk.moderate]
  hedge := pk.unit_hedge
  centers u _ := by
    refine ⟨0, fun x => ?_⟩
    obtain ⟨z, hz⟩ := sf.pick ({p | p 0 = u} ∩ {p | sp p 0 = x})
      (.of_forall ((isClosed_eq (continuous_apply _) continuous_const).inter
        (isClosed_eq (continuous_apply _) continuous_const)))
    refine ⟨sp z 1, fun y hp => ?_⟩
    obtain ⟨hz, e, least⟩ := hz _ hp (.of_forall ⟨rfl, rfl⟩)
    exact rank.discount pk sf hp hz e least small (taper _ hp)

end RankRadius

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths
