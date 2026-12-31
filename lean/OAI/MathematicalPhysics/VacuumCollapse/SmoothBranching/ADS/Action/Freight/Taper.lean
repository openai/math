module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Freight.Freight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICargo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIWet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BudgetPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIClip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootFormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomPhysical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAdapterRecovery
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Taper calculus and validation of the tapered data

Taper a physical trajectory furnished by `Spine` into a smooth periodic
entry (with smooth extension across the wall). Send the doubled graph
to spectral variables: this defines the action data. Estimate continuity
and physical costs.

* `taper_eq`: throughout slightly more than a period (`ample`),
  the taper is simply multiplication by a time cutoff.
* `graph_taper_bound`: in any finite order the taper costs an
  absolute factor on the graph jets.
* `joint_taper`: joint continuity of derivatives for families with
  varying time horizon. We only need this on the physical side in the
  period. Where the cutoff can be nonzero we're inside history, where
  the input has this continuity by assumption.
* `joint_limit`, `wet_cont`: pass to the wall-doubled spectral data
  in any temporal order by the linear estimates from `Freight`.
  Provides `CargoWet`, also verifying its short-start estimate.
* `raw_motif`: transfer a physical-side Sobolev bound for the
  trajectory state, giving conormal bounds on the spectral field.
* After specialization to a trajectory obeying the classical
  bootstrap, this gives `v`, `tail_jets`, `pointwise`, `wide`, `moot`.
  In particular, the windowed data still has the same conormal
  orders available (`D`) with costs calibrated by the mark, and
  is negligible for marks outside history. On a history unit box, where
  the tapered field doesn't vanish we get either negligible wide-window
  multiplier or paid trajectory cost thanks to slow drift (`Credit.wide_deriv`).
  Pass pointwise bounds to Sobolev, sum and reflect (`Credit.motif`).
* `physical`, `strip`: tails agree on the physical slab before interaction
  with the terminal taper.
* `tile_eq`: outside the terminal taper region, on buffered tiles we have
  a genuine chart satisfying gauge constraints; the exact tile equation
  there identifies the force with the clipped trail error.
* `clip`, `trail_agree`: the latter is temporally controlled, agreeing up
  to negligible errors with the incoming force. Uses strip agreement on
  the physical side, and that on the subsequent interval the (untapered)
  trajectory has zero residual through the end of the history.
* `agree`: galaxies at significant times avoid the terminal taper by slow
  weight drift; thus their forces agree with the incoming one there.
* Gives `CargoOK`.

Compare ADS ysetup on the tapered field, ydegree on continuity in
the reversal domain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Freight

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open CEFE Matrix Ultra Years Reflection Micro RM
open scoped ContDiff Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

open scoped KArith

open MeasureTheory Set Filter

section Taper

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {x : ESU → E} {p : ESU} {t : ℝ}

section Cell
variable [Request] [Design] [Moment]

def band := Icc (-(Yperiod / 2)) (Yperiod / 2)
def ample (t : ℝ) := |t| < 3 * Yperiod / 4

lemma band_compact : IsCompact band := isCompact_Icc

lemma band_ample (h : t ∈ band) : ample t :=
  (abs_le.mpr h).trans_lt (by karith [Yperiod_pos])

lemma ample_open : IsOpen {p : ESU | ample p.1} :=
  isOpen_lt continuous_fst.abs continuous_const

lemma band_shift (t : ℝ) : ∃ n : ℤ, t + n • Period.len ∈ band := by
  refine ⟨-toIcoDiv Yperiod_pos (-(Yperiod / 2)) t, ?_⟩
  change t + _ • Yperiod ∈ band
  rw [neg_smul, ← sub_eq_add_neg, self_sub_toIcoDiv_zsmul]
  exact abs_le.mp (foldTime_bound t)

lemma band_cm (hp : Per x)
    (h : ∀ p : ESU, p.1 ∈ band → CmAt ESU ∞ x p) : Cm ESU ∞ x := by
  intro p
  obtain ⟨n, hn⟩ := band_shift p.1
  rw [show x = x ∘ ESU.shift (n • Period.len) from (funext (hp.zshift n)).symm]
  exact (h _ hn).comp _ (ESU.cd_shift _ _)

lemma dnorm_band [BaseAPI] (hx : Cm ESU ∞ x) (hp : Per x) :
    dNorm k (cylVol.restrict ESU.half) x ≤ dNorm k (iSlabVol band) x := by
  convert dnorm_cell hx hp (-(Yperiod / 2)) using 1
  rw [show -(Yperiod / 2) + Period.len = Yperiod / 2 by
    karith [show Period.len = Yperiod by rfl]]
  rfl

variable [Horizon]

def support := Icc (-0.8 * L) (tT + 1.6 * L)

lemma support_history : support ⊆ history :=
  Icc_subset_Icc (by karith [L_pos]) (by karith [L_pos])

lemma hist_quarter (r : Room) (h : t ∈ history) : |t| < Yperiod / 4 := by
  rw [abs_lt]
  constructor <;> karith [h.1, h.2, r.1, r.2, L_pos]

lemma hist_band (r : Room) (h : t ∈ history) : t ∈ band :=
  abs_le.mp ((hist_quarter r h).le.trans (by karith [Yperiod_pos]))

lemma gate_zero (h : t ∉ support) : tailGate t = 0 := by
  unfold tailGate
  by_cases hl : -0.8 * L ≤ t
  · have hr : tT + 1.6 * L < t := lt_of_not_ge fun h' => h ⟨hl, h'⟩
    have : 1.6 ≤ (t - tT) / L := (le_div_iff₀ L_pos).mpr (by karith [hr])
    exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by karith [this]))
  · have : t / L ≤ -0.8 := (div_le_iff₀ L_pos).mpr (lt_of_not_ge hl).le
    exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (by karith [this])) _

lemma gate_one (hl : -0.4 * L ≤ t) (hr : t ≤ tT + 1.5 * L) : tailGate t = 1 := by
  have h : -0.4 ≤ t / L := (le_div_iff₀ L_pos).mpr hl
  have h' : (t - tT) / L ≤ 1.5 := (div_le_iff₀ L_pos).mpr (by karith [hr])
  unfold tailGate
  refine (congrArg₂ (· * ·) ?_ ?_).trans (one_mul (1 : ℝ))
  · exact Real.smoothTransition.one_of_one_le (by karith [h])
  · exact Real.smoothTransition.one_of_one_le (by karith [h'])

lemma gate_abs (t : ℝ) : |tailGate t| ≤ 1 := by
  unfold tailGate
  rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _))]
  exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

lemma gate_fold (r : Room) (h : ample t) : tailGate (foldTime t) = tailGate t := by
  refine fold_support tailGate (fun t h => gate_zero fun ht => ?_) _ h
  have h' := abs_lt.mp (hist_quarter r (support_history ht))
  rcases h with h | h <;> karith [h, h'.1, h'.2]

lemma taper_eq (r : Room) (hp : ample p.1) (x : ESU → E) :
    taper x p = tailGate p.1 • x p := by
  rw [taper, gate_fold r hp]
  by_cases h : p.1 ∈ support
  · rw [r.fold_eq (history_subset (support_history h))]
  · rw [gate_zero h, zero_smul, zero_smul]

lemma taper_germ (r : Room) (hp : ample p.1) (x : ESU → E) :
    taper x =ᶠ[𝓝 p] (fun p => tailGate p.1 • x p) :=
  (ample_open.eventually_mem hp).mono fun _ hp => taper_eq r hp x

lemma taper_dead (r : Room) (hp : ample p.1) (h : p.1 ∉ support) (x : ESU → E) :
    taper x =ᶠ[𝓝 p] 0 := by
  have ho : IsOpen {q : ESU | q.1 ∉ support} := isClosed_Icc.isOpen_compl.preimage continuous_fst
  refine (taper_germ r hp x).trans ((ho.eventually_mem h).mono fun q hq => ?_)
  change tailGate q.1 • x q = 0
  rw [gate_zero hq, zero_smul]

lemma taper_per (x : ESU → E) : Per (taper x) := by
  intro p
  show tailGate (foldTime (p.1 + Yperiod)) • x (foldTime (p.1 + Yperiod), p.2) = _
  rw [foldTime_periodic p.1]
  rfl

end Cell

/-! ## Derivative costs of gates -/

def panel (a b t : ℝ) : ℝ := Real.smoothTransition (a + b * t)

lemma panel_cd (a b : ℝ) : ContDiff ℝ ∞ (panel a b) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

lemma panel_derivs (a b t : ℝ) (k : ℕ) :
    iteratedDeriv k (panel a b) t =
      b ^ k * iteratedDeriv k Real.smoothTransition (a + b * t) := by
  let g := fun x => Real.smoothTransition (a + x)
  have hg : ContDiff ℝ k g :=
    Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv k (fun x => g (b * x)) t = _
  rw [iteratedDeriv_comp_const_mul hg]
  unfold g
  rw [iteratedDeriv_comp_const_add]

lemma transition_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |iteratedDeriv k Real.smoothTransition t| ≤ C := by
  have hc := Real.smoothTransition.contDiff.continuous_iteratedDeriv k finite_ord
  obtain ⟨C, h⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hn : (0 : ℝ) ≤ max 1 C := zero_le_one.trans (le_max_left ..)
  refine ⟨max 1 C, hn, fun t => ?_⟩
  rcases lt_or_ge t 0 with h₁ | h₁
  · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
      (eventually_lt_nhds h₁).mono fun _ h => Real.smoothTransition.zero_of_nonpos h.le
    rwa [he.iteratedDeriv_eq, iteratedDeriv_const, ite_self, abs_zero]
  rcases le_or_gt t 1 with h₂ | h₂
  · exact (h t ⟨h₁, h₂⟩).trans (le_max_right ..)
  · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
      (eventually_gt_nhds h₂).mono fun _ h => Real.smoothTransition.one_of_one_le h.le
    rw [he.iteratedDeriv_eq, iteratedDeriv_const]
    split
    · exact (abs_one (α := ℝ)).le.trans (le_max_left ..)
    · exact abs_zero.le.trans hn

lemma panel_bound (k : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b, |b| ≤ B → ∀ p, eNorm k (fun x => panel a b x.1) p ≤ C := by
  choose C hC h using transition_bound
  refine ⟨∑ j ∈ Finset.range (k + 1), B ^ j * C j,
    Finset.sum_nonneg (fun j _ => mul_nonneg (pow_nonneg hB _) (hC j)), ?_⟩
  intro a b hb p
  apply eNorm_lift (panel_cd a b) p
  intro j hj
  rw [panel_derivs, Real.norm_eq_abs, abs_mul, abs_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg b) hb j)
    (h j _) (abs_nonneg _) (pow_nonneg hB _)).trans (Finset.single_le_sum
      (fun j _ => mul_nonneg (pow_nonneg hB j) (hC j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

lemma en_smul {a : ESU → ℝ} (ha : Cm ESU ∞ a) (hx : Cm ESU ∞ x) {C : ℝ}
    (h : eNorm k a p ≤ C) :
    eNorm k (fun q => a q • x q) p ≤ 2 ^ k * C * eNorm k x p :=
  (ESU.isDFrame.frNorm_smul (ha.cmAt.of_le finite_ord)
    (hx.cmAt.of_le finite_ord)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity)) frNorm_nonneg)

section
variable [Request] [Design]

lemma gate_panels [Moment] [Horizon] :
    tailGate = fun t => panel 2 (2.5 / L) t * panel (16 + 10 * tT / L) (-10 / L) t := by
  funext t
  unfold tailGate panel
  rw [show (2.5 / L) * t = 2.5 * (t / L) by karith,
      show 16 + 10 * tT / L + -10 / L * t = 16 - 10 * ((t - tT) / L) by karith]

lemma gate_cd [Moment] [Horizon] : ContDiff ℝ ∞ tailGate := by
  rw [gate_panels]
  exact (panel_cd _ _).mul (panel_cd _ _)

lemma taper_cm [Moment] [Horizon] (r : Room) (hx : Cm ESU ∞ x) : Cm ESU ∞ (taper x) := by
  refine band_cm (taper_per x) (fun p hp => ?_)
  exact ((lift gate_cd).smul hx).cmAt.congr_of_eventuallyEq (taper_germ r (band_ample hp) x)

lemma gate_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ [Moment] [Horizon], 1 ≤ L →
    ∀ p, eNorm k (fun x => tailGate x.1) p ≤ C := by
  obtain ⟨C, hC, h⟩ := panel_bound k 10 (by norm_num)
  refine ⟨2 ^ k * C * C, by positivity, ?_⟩
  intros _ _ hL p
  have aux (a : ℝ) (ha : |a| ≤ 10) : |a / L| ≤ 10 := by
    rw [abs_div, abs_of_pos L_pos, div_le_iff₀ L_pos]
    karith [ha, hL]
  rw [gate_panels]
  exact (en_smul (lift (panel_cd _ _)) (lift (panel_cd _ _))
    (h _ _ (aux 2.5 (by norm_num)) p)).trans (mul_le_mul_of_nonneg_left
    (h _ _ (aux (-10) (by norm_num)) p) (by positivity))

lemma gate_deriv_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ [Moment] [Horizon], 1 ≤ L →
    ∀ p, eNorm k (fun x => deriv tailGate x.1) p ≤ C := by
  obtain ⟨C, hC, h⟩ := gate_bound (k + 1)
  refine ⟨C, hC, ?_⟩
  intros _ _ hL p
  have e : Ederiv 0 (fun x => tailGate x.1) = fun x => deriv tailGate x.1 :=
    funext (fun x => (lift_one gate_cd x 0).trans (ite_eq_left rfl))
  rw [← e]
  exact frNorm_frD.trans (h hL p)

/-- Uniform cost of tapering on the band (slightly extended here). -/
lemma taper_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ [Moment] [Horizon], Room → 1 ≤ L →
      ∀ {x : ESU → E} {p : ESU}, Cm ESU ∞ x → ample p.1 →
        eNorm k (taper x) p ≤ C * eNorm k x p := by
  obtain ⟨C, hC, h⟩ := gate_bound k
  refine ⟨2 ^ k * C, by positivity, ?_⟩
  intros _ _ r hL x p hx hp
  exact Eq.trans_le (frNorm_congr (taper_germ r hp x)) (en_smul (lift gate_cd) hx (h hL p))

variable {u : ESU → Phase}

/-- No derivative loss relative to the graph of the untapered field. -/
lemma graph_taper_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ [Moment] [Horizon], Room → 1 ≤ L →
      ∀ {u : ESU → Phase} {p : ESU}, Cm ESU ∞ u → ample p.1 →
        eNorm k (graph (taper u)) p ≤ C * eNorm k (graph u) p := by
  obtain ⟨A, hA, ha⟩ := gate_bound k
  obtain ⟨B, hB, hb⟩ := gate_deriv_bound k
  refine ⟨2 ^ k * A + 2 ^ k * B * ‖bump‖, by positivity, ?_⟩
  intros _ _ r hL u p hu hp
  let v := graph u
  let v₁ := fun q : ESU => tailGate q.1 • v q
  let v₂ := fun q : ESU => deriv tailGate q.1 • bump (v q)
  have he : graph (taper u) =ᶠ[𝓝 p] (fun q => v₁ q + v₂ q) :=
    (taper_germ r hp u).eventuallyEq_nhds.mono fun q hq =>
      (graph_germ hq).trans (graph_gate hu gate_cd q)
  have hv : Cm ESU ∞ v := graph_cm hu
  have ht := lift gate_cd
  have hd := lift (contDiff_infty_iff_deriv.mp gate_cd).2
  have hx : Cm ESU ∞ (fun q => bump (v q)) := (cm_const (y := bump)).clm_apply hv
  have h₁ : Cm ESU k v₁ := (ht.smul hv).of_le finite_ord
  have h₂ : Cm ESU k v₂ := (hd.smul hx).of_le finite_ord
  rw [add_mul, mul_assoc _ ‖bump‖]
  exact Eq.trans_le (frNorm_congr he) ((ESU.isDFrame.frNorm_add h₁.cmAt h₂.cmAt).trans
    (add_le_add (en_smul ht hv (ha hL p)) ((en_smul hd hx (hb hL p)).trans
      (mul_le_mul_of_nonneg_left
        (ESU.isDFrame.frNorm_clm (hv.cmAt.of_le finite_ord) bump) (by positivity)))))

lemma graph_taper_dnorm (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ [Moment] [Horizon], Room → 1 ≤ L →
      ∀ {u : ESU → Phase}, Cm ESU ∞ u → ∀ {I : Set ℝ}, IsCompact I → I ⊆ band →
        dNorm k (iSlabVol I) (graph (taper u)) ≤ C * dNorm k (iSlabVol I) (graph u) := by
  obtain ⟨C, hC, h⟩ := graph_taper_bound k
  refine ⟨(frameWords k).card * C, by positivity, ?_⟩
  intros _ _ r hL u hu I hI hi
  have hv := (graph_cm (taper_cm r hu)).of_le (finite_ord (k := k))
  refine ((inside (k := k) (graph_cm hu) hI).of_eNorm_le
    (.of_forall hv) hC ?_).2
  exact (ae_restrict_mem (SlabLaw.ms_half hI.measurableSet)).mono
    fun p hp => h r hL hu (band_ample (hi hp.1))

omit [Request] [Design] in
lemma graph_nil : graph 0 = 0 := by
  simpa using graph_smul (cm_const (y := (0 : Phase))) 0

lemma graph_taper_dead [Moment] [Horizon] (r : Room) (hp : ample p.1)
    (h : p.1 ∉ support) (u : ESU → Phase) : graph (taper u) =ᶠ[𝓝 p] 0 := by
  rw [← graph_nil]
  exact (taper_dead r hp h u).eventuallyEq_nhds.mono fun _ => graph_germ

lemma tail_entry [StabilizerAPI] [EdgeAPI] [Moment] [Horizon] [StagePt]
    (r : Room) (hp : Background pump) (hu : Book t (tT + 2 * L) u) : Entry (tailPert u) := by
  refine ⟨taper_per _, taper_cm r (hu.smooth.sub hp.smooth), ?_, ?_⟩
  · intro p hz
    rw [tailPert, taper]
    by_cases hs : foldTime p.1 ∈ support
    · let q : ESU := (foldTime p.1, p.2)
      have hq := hu.good q ⟨(support_history hs).2, hz⟩
      have ha := StabilizerAPI.sub (StabilizerAPI.good_admissible hq)
        (StabilizerAPI.good_admissible (hp.good q))
      exact StabilizerAPI.smul _ ⟨ha.a, ha.b⟩
    rw [gate_zero hs, zero_smul]
    exact StabilizerAPI.zero p
  · intro p hz
    rw [tailPert, taper]
    by_cases hs : foldTime p.1 ∈ support
    · have hw := hu.wall (foldTime p.1, p.2) (support_history hs).2 hz
      exact EdgeAPI.edge_smul _ ⟨hw.vanishes, hw.c, hw.f⟩
    rw [gate_zero hs, zero_smul]
    exact EdgeAPI.edge_zero p

end

/-! ## Continuous families -/

section Joint
variable {X : Type} [TopologicalSpace X] {f g : X → ESU → E} {S : Set (X × ESU)}

structure Joint (f : X → ESU → E) (S : Set (X × ESU)) : Prop where
  cm : ∀ w, Cm ESU ∞ (f w)
  cont : ∀ l, ContinuousOn (fun p => Ederivs l (f p.1) p.2) S

lemma Joint.at_ord (h : Joint f S) (w) : CmAt ESU k (f w) p :=
  (h.cm w).cmAt.of_le finite_ord

lemma Joint.fixed (hx : Cm ESU ∞ x) : Joint (fun _ => x) S :=
  ⟨fun _ => hx, fun l =>
    ((hx.frDs_infty ESU.isDFrame l).continuous.comp continuous_snd).continuousOn⟩

lemma Joint.sub (hf : Joint f S) (hg : Joint g S) : Joint (f - g) S :=
  ⟨fun w => (hf.cm w).sub (hg.cm w), fun l =>
    ((hf.cont l).sub (hg.cont l)).congr
      (fun _ _ => ESU.isDFrame.frDs_sub _ (hf.at_ord _) (hg.at_ord _))⟩

lemma Joint.smul {a : X → ESU → ℝ} (ha : Joint a S) (hf : Joint f S) :
    Joint (fun w p => a w p • f w p) S := by
  refine ⟨fun w => (ha.cm w).smul (hf.cm w), fun l => ?_⟩
  refine ContinuousOn.congr ?_ (fun _ _ => ESU.isDFrame.frDs_smul l (ha.at_ord _) (hf.at_ord _))
  exact continuousOn_finsetSum _ (fun _ _ => (ha.cont _).smul (hf.cont _))

lemma Joint.clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hf : Joint f S) (A : E →L[ℝ] F) : Joint (fun w p => A (f w p)) S :=
  ⟨fun w => (cm_const (y := A)).clm_apply (hf.cm w), fun l =>
    (A.continuous.comp_continuousOn (hf.cont l)).congr
      (fun _ _ => ESU.isDFrame.frDs_clm _ (hf.at_ord _) A)⟩

lemma joint_panel {a : X → ℝ} (ha : Continuous a) (b : ℝ) :
    Joint (fun w p => panel (a w) b p.1) S := by
  refine ⟨fun w => lift (panel_cd _ _), fun l => Continuous.continuousOn ?_⟩
  simp only [lift_many (panel_cd _ _), panel_derivs]
  by_cases h : spaceWord l = []
  · simp only [ite_eq_left h]
    exact continuous_const.mul
      ((Real.smoothTransition.contDiff.continuous_iteratedDeriv _ finite_ord).comp
        ((ha.comp continuous_fst).add (continuous_const.mul continuous_snd.fst)))
  · simp only [ite_eq_right h]
    exact continuous_const

variable [Request] [Design] [Moment]

lemma Joint.dnorm_cont (hf : Joint f (univ ×ˢ iSlab band)) (k : ℕ) :
    Continuous (fun w => dNorm k (iSlabVol band) (f w)) := by
  have hc := SlabLaw.compact_half band_compact
  exact continuous_finsetSum _ fun l _ =>
    Escape.continuous_lpNorm hc hc.measurableSet (hf.cont l)

variable {hs : X → Horizon}

lemma joint_gate (hh : Continuous (fun w => letI := hs w; tT)) :
    Joint (fun w p => letI := hs w; tailGate p.1) S := by
  have h : Continuous (fun w => letI := hs w; 16 + 10 * tT / L) :=
    continuous_const.add ((continuous_const.mul hh).div_const _)
  convert (joint_panel (S := S) (continuous_const (y := (2 : ℝ))) (2.5 / L)).smul
    (joint_panel h (-10 / L)) using 1
  funext w p
  let := hs w
  exact congrFun gate_panels _

def route (hs : X → Horizon) : Set (X × ESU) :=
  {q | letI := hs q.1; q.2 ∈ iSlab history}

lemma joint_taper (hf : Joint f (route hs)) (hr : ∀ w, letI := hs w; Room)
    (hh : Continuous (fun w => letI := hs w; tT)) :
    Joint (fun w => letI := hs w; taper (f w)) (univ ×ˢ iSlab band) := by
  let F (w : X) := letI := hs w; taper (f w)
  let B : Set (X × ESU) := univ ×ˢ iSlab band
  let T (q : X × ESU) := letI := hs q.1; tT
  have ht : Continuous T := hh.comp continuous_fst
  have hx : Continuous (fun q : X × ESU => q.2.1) := continuous_snd.fst
  let D : Set (X × ESU) := {q | -0.8 * L ≤ q.2.1 ∧ q.2.1 ≤ T q + 1.6 * L}
  have hd : IsClosed D := (isClosed_le continuous_const hx).inter
    (isClosed_le hx (ht.add continuous_const))
  refine ⟨fun w => ?_, fun l p hp => ?_⟩
  · let := hs w
    exact taper_cm (hr w) (hf.cm w)
  let g := fun q : X × ESU => Ederivs l (F q.1) q.2
  change ContinuousWithinAt g B p
  by_cases hp' : p ∈ D
  · have hc : ContinuousOn g (route hs) := by
      refine (((joint_gate hh).smul hf).cont l).congr ?_
      intro q hq
      let := hs q.1
      exact frDs_congr _ _ (taper_germ (hr q.1)
        (band_ample (hist_band (hr q.1) hq.1)) _)
    let U : Set (X × ESU) := {q | -L < q.2.1 ∧ q.2.1 < T q + 2 * L}
    have hu : IsOpen U := (isOpen_lt continuous_const hx).inter
      (isOpen_lt hx (ht.add continuous_const))
    have hpu : p ∈ U := ⟨by karith [hp'.1, L_pos], by karith [hp'.2, L_pos]⟩
    have hm : ∀ q ∈ U, q ∈ B → q ∈ route hs :=
      fun _ hq h => ⟨⟨hq.1.le, hq.2.le⟩, h.2.2⟩
    refine (hc p (hm p hpu hp)).mono_of_mem_nhdsWithin ?_
    filter_upwards [(hu.eventually_mem hpu).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with q hq h using hm q hq h
  have hz : ContinuousOn g (B ∩ Dᶜ) := by
    refine (continuousOn_const (c := (0 : E))).congr ?_
    intro q hq
    let := hs q.1
    have he : F q.1 =ᶠ[𝓝 q.2] 0 :=
      taper_dead (hr q.1) (band_ample hq.1.2.1) hq.2 _
    exact (frDs_congr _ _ he).trans (congrFun (frDs_zero _ _) _)
  exact (hz p ⟨hp, hp'⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (hd.isOpen_compl.mem_nhds hp')))

end Joint

section

variable {X : Type} [TopologicalSpace X] [StabilizerAPI] [EdgeAPI] [FreightAPI]
    [Request] [Design] [Moment]

lemma joint_limit {f : X → ESU → Phase} (hf : Joint f (univ ×ˢ iSlab band))
    (he : ∀ w, Entry (f w)) (s : ℝ) (w : X) :
    WLimit (temp s) (fun y => entryData (f y)) (𝓝 w) (entryData (f w)) := by
  let k := ⌈s⌉₊
  apply WLimit.wmono (w := temp k) _ (temp.mono (Nat.le_ceil s))
  obtain ⟨C, _, h⟩ := FreightAPI.global_bound k
  let b y := C * dNorm (k + 1) (iSlabVol band) (f y - f w)
  have hb : Continuous b :=
    ((hf.sub (.fixed (hf.cm w))).dnorm_cont _).const_mul _
  have hz : b w = 0 := by unfold b; rw [sub_self, dnorm_zero, mul_zero]
  refine WLimit.of_bound (b := b) (h (he w) 0).fits (hz ▸ hb.continuousAt) (.of_forall fun y => ?_)
  have hy := (he y).sub (he w)
  have heq : entryData (f y - f w) = entryData (f y) - entryData (f w) := by
    apply eq_sub_of_add_eq
    rw [← FreightAPI.add hy (he w), sub_add_cancel]
  have hu := h hy (-(Yperiod / 2))
  rw [heq, show -(Yperiod / 2) + Period.len = Yperiod / 2 by
    karith [show Period.len = Yperiod by rfl]] at hu
  exact hu

end

/-! ## Choosing the fields -/

section Cargo
variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet] [Vessel]
  [Stage] [RawKit] [Kit]

@[instance_reducible]
def makeCargo : Cargo where
  rawVAt w := letI := leg w; tailData (actualAt w)
  rawFAt w := letI := leg w; tailForce (actualAt w)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Freight.makeCargo
attribute [local instance] makeCargo

section
variable [Voyage] [Shot] [Span] [GoodShot]

lemma v_eq : Ev (rawV = tailData actual) := by
  filter_upwards [GoodShot.course] with i h
  change (letI := leg control; tailData actual) = tailData actual
  rw [h.leg_eq]

lemma f_eq : Ev (rawF = tailForce actual) := by
  filter_upwards [GoodShot.course] with i h
  change (letI := leg control; tailForce actual) = tailForce actual
  rw [h.leg_eq]

end

variable [Primitive] [Strip.Seed] [Timing] [StageOK] [Spine] [VesselOK]
  [StabilizerAPI] [EdgeAPI] [FreightAPI]

lemma wet_cont [Voyage] (s : ℝ) : Ev (WContinuousOn (temp s) rawVAt wet) := by
  filter_upwards [Timing.room_all, Timing.full_ok, StageOK.background,
    Spine.written, VesselOK.cont] with i hr hok hb h hc
  let hs : wet → Horizon := fun w => leg w.val
  have room (w : wet) : letI := hs w; Room :=
    letI := hs w
    hr (duration_bounds w.property.1 hok)
  let f := fun w : wet => actualAt w.val - pump
  have cm (w : wet) : Cm ESU ∞ (f w) :=
    (h _ w.property).2.smooth.sub hb.smooth
  let v := fun w : wet => phVAt w.val
  have hv : Joint v (route hs) := by
    constructor
    · intro w
      unfold v
      rw [(h _ w.property).1]
      exact graph_cm (cm w)
    · intro l
      exact (hc l).comp (((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd).continuousOn) (fun p hp => ⟨p.1.property, hp⟩)
  have hf : Joint f (route hs) := by
    let A : State →L[ℝ] Phase := ContinuousLinearMap.fst ℝ _ _
    convert hv.clm A using 1
    funext w
    unfold v
    rw [(h _ w.property).1]
    rfl
  let u := fun w : wet => letI := hs w; taper (f w)
  have hu : Joint u (univ ×ˢ iSlab band) :=
    joint_taper hf room (duration_cont.comp continuous_subtype_val)
  have he (w : wet) : Entry (u w) :=
    letI := hs w
    tail_entry (room w) hb (h _ w.property).2.toBook
  intro w hw
  have hm : Filter.map Subtype.val (𝓝 (⟨w, hw⟩ : wet)) = 𝓝[wet] w := map_nhds_subtype_val _
  rw [← hm]
  exact joint_limit hu he s ⟨w, hw⟩

end Cargo

/-! ## Costs on slabs -/

open scoped Years.TimePrice RM.BudgetPrice

def halfArea := area3.real {q | 0 ≤ S3.z q}

lemma slab_mass {a b : ℝ} (hab : a ≤ b) :
    (iSlabVol (Icc a b)).real univ = (b - a) * halfArea := by
  rw [Measure.real, iSlabVol, Measure.restrict_apply_univ]
  change ((volume.prod area3) (Icc a b ×ˢ {q | 0 ≤ S3.z q})).toReal = _
  rw [Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hab)]
  rfl

lemma slab_ones {a b : ℝ} (hab : a ≤ b) :
    lpNorm (fun _ => (1 : ℝ)) 2 (iSlabVol (Icc a b)) ≤ Real.sqrt ((b - a) * halfArea) := by
  by_cases h : iSlabVol (Icc a b) = 0
  · rw [h]
    simp [lpNorm]
  · rw [lpNorm_const (by norm_num) h, slab_mass hab, norm_one, one_mul,
        ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]

lemma budget_sup {lo hi c : Hy ℝ} {u : Budget} {f : Hy (ESU → E)}
    (hab : Ev (lo ≤ hi)) (hl : hi - lo ≲[u] 1)
    (hf : Ev (Cm ESU ∞ f))
    (hb : ∀ p : Hy ESU, Ev (p ∈ iSlab (Icc lo hi)) → eNorm k f p ≲[u] c) :
    dNorm k (iSlabVol (Icc lo hi)) f ≲[u] c := by
  obtain ⟨r, hr, hrp, h⟩ := u.uniform (fun p => p ∈ iSlab (Icc lo hi)) (eNorm k f) (fun _ => c) hb
  have hr' : r ≲[u] 1 := u.bound_one.mpr hr
  have hz : Ev (dNorm k (iSlabVol (Icc lo hi)) f ≤
      (frameWords k).card * (r * |c|) * Real.sqrt ((hi - lo) * halfArea)) := by
    filter_upwards [hab, hf, hrp, h] with _ hab hf hr h
    have hc := SlabLaw.compact_half (isCompact_Icc (a := lo) (b := hi))
    have : IsFiniteMeasure (iSlabVol (Icc lo hi)) :=
      ⟨by rw [iSlabVol, Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
    refine (DGood.compare (.of_forall (hf.of_le finite_ord)) (mul_nonneg hr.le (abs_nonneg c))
      (memLp_const _) (slab_ones hab) ?_).2
    refine (ae_restrict_mem hc.measurableSet).mono fun p hp => ?_
    rw [mul_one]
    exact (le_abs_self _).trans (h p hp)
  refine Budget.Bound.trans (.of_le (.of_forall dNorm_nonneg) hz) ?_
  price [hl, hr']

section Rates
variable [Request] [Design] [Scene]

lemma L_ge (C : ℝ) : Ev (C ≤ L) := by price []

lemma M_pow_faint [Sparse] (r : ℝ) : M ^ r ≲[faint] 1 := by
  refine faint.bound_one.mpr (BudgetPrice.huge.subpow_ok_iff.mpr (fun ε he hp => ?_))
  obtain ⟨e, he⟩ := std_zero_iff.mp he
  price [he, hp]

lemma len_faint [Sparse] : Yperiod ≲[faint] 1 := by
  price [Yperiod_bounds, M_pow_faint (-1.011)]

variable [Pace] [Timing] [Span] [GoodSpan]

lemma hist_length : Ev (-L + 1 ≤ tT + 2 * L ∧ tT + 2 * L - -L ≤ Yperiod) := by
  filter_upwards [Timing.room, L_ge 1] with _ r hL
  constructor <;> karith [r.1, r.2, hL]

lemma hist_ord : Ev (-L ≤ tT + 2 * L) :=
  hist_length.mono fun h => (le_add_of_nonneg_right zero_le_one).trans h.1

lemma hist_faint [Sparse] : tT + 2 * L - -L ≲[faint] 1 :=
  Budget.Bound.trans (.of_le (hist_ord.mono fun h => sub_nonneg.mpr h)
    (hist_length.mono fun h => h.2)) len_faint

end Rates

/-! ## Tapering the trajectory -/

attribute [local instance] makeCargo

variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet] [Vessel]
  [Stage] [RawKit] [Kit] [Primitive] [Strip.Seed]
  [Sparse] [Timing] [StageOK] [Spine] [VesselOK]
  [StabilizerAPI] [EdgeAPI] [ReflectionAPI] [FreightAPI]
  [BaseAPI] [LocalPWAPI] [ConAPI]

section

variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Afloat]

-- Uniform trajectory assumptions on implementation lemmas.

set_option linter.unusedSectionVars false

/-- Untapered realized perturbation. -/
def pen [UIdx] : ESU → Phase := actual - pump

/-- The graph after tapering. -/
def manifest [UIdx] := graph (tailPert actual)

lemma pen_cm : Ev (Cm ESU ∞ pen) := by
  filter_upwards [spine_actual, StageOK.background] with _ h hp
  exact h.2.smooth.sub hp.smooth

lemma paper_eq : Ev (phV = graph pen) := spine_actual.mono fun h => h.1

lemma ph_cm : Ev (Cm ESU ∞ phV) := by
  filter_upwards [pen_cm, paper_eq] with _ hp h
  rw [h]
  exact graph_cm hp

lemma entry : Ev (Entry (tailPert actual)) := by
  filter_upwards [spine_actual, StageOK.background, Timing.room] with _ h hp r
  exact tail_entry r hp h.2.toBook

lemma tail_ok : Ev (Cm ESU ∞ (tailPert actual) ∧ Per (tailPert actual)) :=
  entry.mono fun h => ⟨h.smooth, h.per⟩

lemma manifest_cm : Ev (Cm ESU ∞ manifest) :=
  entry.mono fun h => graph_cm h.smooth

lemma manifest_per : Ev (Per manifest) :=
  entry.mono fun h => per_graph h.smooth h.per

lemma manifest_dead :
    Ev (∀ p : ESU, p.1 ∈ band → p.1 ∉ support → manifest =ᶠ[𝓝 p] 0) :=
  Timing.room.mono fun r _ hp h => graph_taper_dead r (band_ample hp) h _

lemma manifest_cut (k : ℕ) : Ev (dNorm k (iSlabVol band) manifest ≤
    dNorm k (iSlabVol history) manifest) := by
  filter_upwards [manifest_cm, manifest_dead] with _ hf h
  exact cutout hf isCompact_Icc band_compact.measurableSet (fun p hp he =>
    h p hp (fun hs => he (support_history hs)))

lemma manifest_bill (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ Ev
    (∀ I, IsCompact I → I ⊆ history →
      dNorm k (iSlabVol I) manifest ≤ C * dNorm k (iSlabVol I) phV) := by
  obtain ⟨C, hC, h⟩ := graph_taper_dnorm k
  refine ⟨C, hC, ?_⟩
  filter_upwards [Timing.room, L_ge 1, pen_cm, paper_eq] with _ r hL hp he
  intro I hI hi
  rw [he]
  exact h r hL hp hI (fun _ hx => hist_band r (hi hx))

variable {u : Budget} {c : Hy ℝ}

lemma manifest_band
    (hb : dNorm k (iSlabVol history) phV ≲[u] c) :
    dNorm k (iSlabVol band) manifest ≲[u] c := by
  obtain ⟨C, _, h⟩ := manifest_bill k
  refine Budget.Bound.trans (u.of_bound (.of_at C ?_)) hb
  filter_upwards [manifest_cut k, h] with _ hc h
  rw [abs_of_nonneg dNorm_nonneg, abs_of_nonneg dNorm_nonneg]
  exact hc.trans (h _ isCompact_Icc Subset.rfl)

lemma raw_motif
    (hb : dNorm k (iSlabVol history) phV ≲[u] c) :
    MotifOver k u c rawV := by
  have hd : dNorm k (cylVol.restrict ESU.half) manifest ≲[u] c := by
    refine Budget.Bound.trans (.of_le (.of_forall dNorm_nonneg) ?_) (manifest_band hb)
    filter_upwards [manifest_cm, manifest_per] with _ hf hp using dnorm_band hf hp
  exact (motif Pack.state ht manifest_cm manifest_per hd).congr (v_eq.mono fun h => h.symm)

/-! ## Short-start estimate -/

lemma short [AtStart] (k : ℕ) : MotifOver k faint m rawV := by
  obtain ⟨r, h⟩ := VesselOK.short k
  apply raw_motif (budget_sup hist_ord hist_faint ph_cm _)
  intro p hp
  apply budget_jet
  intro l hl
  have he : Ev (‖Ederivs l phV p‖ ≤ m * M ^ r) :=
    (h.and hp).mono fun hh => hh.1 l hl p hh.2
  price [he, M_pow_faint r]

end

theorem makeCargoWet : CargoWet where
  v := wet_cont
  short := short

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Freight.makeCargoWet

end

/-! ## Comparing costs -/

open scoped Years.TimePrice RM.BudgetPrice

/-- Pass a relative pointwise bound through the Sobolev norm. -/
lemma budget_inside
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (ESU → E)} {g : Hy (ESU → F)} {I : Hy (Set ℝ)}
    {u : Budget} {w : Hy ℝ} {l k : ℕ}
    (hI : Ev (IsCompact I)) (hf : Ev (Cm ESU ∞ f)) (hg : Ev (Cm ESU ∞ g))
    (h : ∀ p : Hy ESU, Ev (p ∈ iSlab I) → eNorm l f p ≲[u] w * eNorm k g p) :
    dNorm l (iSlabVol I) f ≲[u] w * dNorm k (iSlabVol I) g := by
  obtain ⟨r, hr, hrp, h⟩ := u.uniform (fun p => p ∈ iSlab I)
    (eNorm l f) (fun p => w * eNorm k g p) h
  have hb : Ev (dNorm l (iSlabVol I) f ≤
      (frameWords l).card * (r * |w|) * dNorm k (iSlabVol I) g) := by
    filter_upwards [hI, hf, hg, hrp, h] with _ hi hf hg hr h
    refine ((inside hg hi).of_eNorm_le (.of_forall (hf.of_le finite_ord))
      (mul_nonneg hr.le (abs_nonneg w)) ?_).2
    refine (ae_restrict_mem (SlabLaw.ms_half hi.measurableSet)).mono fun p hp => ?_
    refine (le_abs_self _).trans ((h p hp).trans_eq ?_)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ eNorm k g p from frNorm_nonneg), mul_assoc]
  refine Budget.Bound.trans (.of_le (.of_forall dNorm_nonneg) hb) ?_
  price [u.bound_one.mpr hr]

lemma double_bound [ReflectionAPI]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : S3 → E → E} {k : ℕ} (h : Turns T k)
    {ι : Type} [Fintype ι] (e : E ≃ₗ[ℝ] ι → ℝ) :
    ∃ C : ℝ, ∀ {f : ESU → E} {b : ℝ → ℝ}, (∀ p, 0 ≤ ESU.z p → ‖f p‖ ≤ b p.1) →
      ∀ p, ‖Pack.enc e (doubled T f p)‖ ≤ C * b p.1 := by
  let U : S3 → E →L[ℝ] E := fun q =>
    ⟨(h.lin q).mk' _, LinearMap.continuous_of_finiteDimensional _⟩
  have hc : Continuous U := continuous_clm_apply.mpr fun y => (h.smooth y).continuous
  obtain ⟨R, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let A : E →L[ℝ] ι → ℂ := ⟨Pack.enc e, LinearMap.continuous_of_finiteDimensional _⟩
  refine ⟨‖A‖ * max 1 R, fun {f b} hf p => ?_⟩
  have hn : 0 ≤ max 1 R := zero_le_one.trans (le_max_left ..)
  rw [mul_assoc]
  refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg A))
  unfold doubled
  split
  next hp =>
    exact (le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 R)).trans
      (mul_le_mul_of_nonneg_left (hf p hp) hn)
  next hp =>
    have hz : 0 ≤ ESU.z (wall.map p) := by
      rw [ReflectionAPI.map_z]
      exact mul_nonneg_of_nonpos_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num) (lt_of_not_ge hp).le
    exact ((U p.2).le_opNorm _).trans (mul_le_mul
      ((hb p.2 trivial).trans (le_max_right _ _)) (hf _ hz) (norm_nonneg _) hn)

lemma vals_bound (x : State) : ‖x.vals‖ ≤ ‖x‖ := norm_fst_le x
lemma a_smul (x : Phase) (c : ℝ) : (c • x).a = c • x.a := rfl

lemma enc_inl (x : Phase) (i : Ix.a) :
    Pack.enc Pack.phase x (.inl i) = Pack.enc (Pack.one Pack.alg) x.a i := by rfl'

lemma doubled_conn (f : ESU → Phase) (p : ESU) :
    (doublePhase f p).a = doubled (viaConn wall) (fun p => (f p).a) p := by
  unfold doublePhase doubled
  split <;> rfl

lemma exchange [Request] [Design] [Scene] : faint ≤ coarse := Budget.subpow_le_poly ..

/-! ## Imported estimates, jet and phase bounds -/

attribute [local instance] makeCargo

variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet] [Vessel]
  [Stage] [RawKit] [Kit] [Primitive] [Strip.Seed]
  [Sparse] [Timing] [StageOK] [Spine] [VesselOK]
  [StabilizerAPI] [EdgeAPI] [ReflectionAPI] [FreightAPI]
  [BaseAPI] [LocalPWAPI] [ConAPI]

variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Primed]

-- Uniform trajectory assumptions on implementation lemmas.

set_option linter.unusedSectionVars false

lemma invoices : Ev ((∀ t ∈ Escape.times,
    dNorm D (iSlabVol (Escape.box t)) phV ≤ Escape.priceD t) ∧
    ∀ p ∈ iSlab history, ‖(phV p).vals.a‖ + ‖phV p‖ / P p.1 ≤ N ^ (-kap)) := by
  filter_upwards [Timing.room, ph_cm, Primed.classical] with _ r hc h
  simpa only [one_mul] using (Escape.score_le_iff _ r
    (fun l _ => (hc.frDs_infty ESU.isDFrame l).continuous.continuousOn)).mp h

lemma trace_box {t : Hy ℝ} (ht : Ev (t ∈ Escape.times)) :
    Ev (dNorm D (iSlabVol (Escape.box t)) phV ≤ Escape.priceD t) :=
  (invoices.and ht).mono fun h => h.1.1 _ h.2

lemma fee_soft (t : Hy ℝ) : Escape.priceD t ≲[coarse] 1 := by
  unfold Escape.priceD
  price [Timing.P_upper t, Timing.mu_upper t]

lemma trace_history : dNorm D (iSlabVol history) phV ≲[coarse] 1 := by
  refine budget_cover (hist_length.mono fun h => h.1) ph_cm ?_ ?_
  · price [hist_faint, exchange]
  · exact fun t ht => Budget.Bound.trans (.of_le (.of_forall dNorm_nonneg)
      (trace_box ht)) (fee_soft t)

lemma v : Motif D rawV := raw_motif trace_history

lemma tail_jets (l : List (Fin 4)) (hl : l.length ≤ D - 8)
    (p : Hy ESU) (hp : Ev (0 ≤ S3.z p.2)) :
    ‖Ederivs l (tailPert actual) p‖ ≲[coarse] 1 := by
  obtain ⟨C, _, h⟩ := LocalPWAPI.slabEstimates State D 0
  have hw : l.length + 3 ≤ D := by
    have : 3 ≤ D := by price []
    omega
  refine Budget.Bound.trans (coarse.of_bound (.of_at C ?_)) (manifest_band trace_history)
  have hy : Ev (1 ≤ Yperiod) := by price [Yperiod_bounds]
  filter_upwards [hp, manifest_cm, tail_ok, hy] with _ hp hc ht hy
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg dNorm_nonneg]
  obtain ⟨n, hn⟩ := band_shift p.1
  let q := ESU.shift (n • Period.len) p
  let A : State →L[ℝ] Phase := ContinuousLinearMap.fst ℝ _ _
  rw [← (ht.2.ederivs l (ht.1.of_le finite_ord)).zshift n p]
  change ‖Ederivs l (fun x => A (manifest x)) q‖ ≤ _
  rw [Ederivs, ESU.isDFrame.frDs_clm _ (hc.cmAt.of_le finite_ord) A]
  have hb : -(Yperiod / 2) + 1 / 4 ≤ Yperiod / 2 := by karith [hy]
  have ha (x : State) : A x = x.vals := rfl
  rw [ha]
  exact (vals_bound (Ederivs l manifest q)).trans
    ((h hb).1.sup (fun _ _ => hc.cmAt.of_le finite_ord) hw ⟨hn, hp⟩)

lemma half_bounds : Ev (∀ p, 0 ≤ ESU.z p →
    ‖tailPert actual p‖ ≤ N ^ (-kap) * P p.1 ∧
    ‖(tailPert actual p).a‖ ≤ N ^ (-kap)) := by
  filter_upwards [invoices, paper_eq] with _ h he
  intro p hp
  let q : ESU := (foldTime p.1, p.2)
  have eq : P (foldTime p.1) = P p.1 := by
    unfold foldTime
    rw [← self_sub_toIcoDiv_zsmul]
    exact (P_periodic.zsmul _).sub_eq _
  have hb :
      foldTime p.1 ∈ support → ‖pen q‖ ≤ N ^ (-kap) * P p.1 ∧ ‖(pen q).a‖ ≤ N ^ (-kap) := by
    intro hq
    rw [← eq]
    rw [he] at h
    have hi := h.2 q ⟨support_history hq, hp⟩
    exact ⟨(vals_bound (graph pen q)).trans ((div_le_iff₀ (P_pos _)).mp
      ((le_add_of_nonneg_left (norm_nonneg _)).trans hi)),
      (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (P_pos _).le)).trans hi⟩
  rw [show tailPert actual = taper pen from rfl, taper, a_smul]
  by_cases hq : foldTime p.1 ∈ support
  · rw [norm_smul, norm_smul]
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) (gate_abs _)).trans (hb hq).1,
      (mul_le_of_le_one_left (norm_nonneg _) (gate_abs _)).trans (hb hq).2⟩
  · rw [gate_zero hq, zero_smul, zero_smul, norm_zero, norm_zero]
    have hn : 0 ≤ N ^ (-kap) := Real.rpow_nonneg N_pos.le _
    exact ⟨mul_nonneg hn (P_pos _).le, hn⟩

lemma pointwise : Ev (∀ p,
    ‖tailValues actual p‖ ≤ N ^ (-0.9 * kap) * P p.1 ∧
    ∀ i, ‖tailValues actual p (.inl i)‖ ≤ N ^ (-0.9 * kap)) := by
  obtain ⟨A, h⟩ := double_bound (ReflectionAPI.viaPhase_unit wall).toTurns Pack.phase
  obtain ⟨B, g⟩ := double_bound (ReflectionAPI.viaConn_unit wall).toTurns (Pack.one Pack.alg)
  have hn (C : ℝ) : Ev (C * N ^ (-kap) ≤ N ^ (-0.9 * kap)) := by price []
  filter_upwards [half_bounds, hn A, hn B] with _ hb ha hc
  intro p
  constructor
  · refine (h (b := fun t => N ^ (-kap) * P t) (fun q hq => (hb q hq).1) p).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (P_pos _).le
  · intro i
    rw [tailValues, Function.comp_apply, enc_inl, doubled_conn]
    exact (norm_le_pi_norm _ i).trans
      ((g (b := fun _ => N ^ (-kap)) (fun q hq => (hb q hq).2) p).trans hc)

/-! ## Wide estimates -/

lemma near_history {i : HPane} {s : Hy ℝ} (hs : Ev (s ∈ support))
    (hn : Ev (arc s (mark i) ≤ 2 * d⁻¹)) : Ev (mark i ∈ history) := by
  have hd : Ev (2 * d⁻¹ ≤ 0.1 * L) := by price []
  filter_upwards [hs, hn, hd, Timing.room] with _ hs hn hd r
  have h : s + RM.fold (mark i - s) ∈ history := by
    rw [arc_comm] at hn
    have hf := abs_le.mp (hn.trans hd)
    exact ⟨by karith [hs.1, hf.1, L_pos], by karith [hs.2, hf.2, L_pos]⟩
  have e : RM.fold (s + RM.fold (mark i - s)) = _ :=
    r.fold_eq (history_subset h)
  rw [fold_add_fold, add_sub_cancel, fold_mark] at e
  rw [e]
  exact h

/-- Price attached to the center. -/
def stamp [UIdx] (s : ℝ) := mu s * P s ^ (D + 110)

lemma near_fee {s t u : Hy ℝ} (hs : Ev (s ∈ Escape.box t))
    (hn : Ev (arc s u ≤ 2 * d⁻¹)) : Escape.priceD t ≲[faint] stamp u := by
  have hd : Ev (1 + 2 * d⁻¹ ≤ d ^ (-4 : ℝ)) := by price []
  have hm : Ev (arc t u ≤ d ^ (-4 : ℝ)) := by
    filter_upwards [hs, hn, hd] with _ hs hn hd
    have h : |t - s| ≤ 1 := abs_le.mpr ⟨by karith [hs.2], by karith [hs.1]⟩
    exact (arc_triangle _ s _).trans ((add_le_add ((arc_le _ _).trans h) hn).trans hd)
  have ⟨hp, hμ⟩ : Ev (P t ≤ 2 * P u) ∧ Ev (mu t ≤ 2 * mu u) :=
    ⟨(Timing.drift t u hm).left, (Timing.drift t u hm).right.left⟩
  unfold Escape.priceD stamp
  price [hp, hμ, Timing.P_lower u]

lemma fee_pos (t : Hy ℝ) : Ev (0 < Escape.priceD t) :=
  .of_forall (Escape.priceD_pos _)

/-- Test costs: not negligible, and sufficient to pay for
any box meeting our support close to the mark. -/
structure Credit (i : HPane) (w : Hy ℝ) : Prop where
  live : 1 ≲[coarse] w
  pay : Ev (mark i ∈ history) → stamp (mark i) ≲[faint] w

variable [GalaxyAPI] [BrightSky] {i : HPane} {w t : Hy ℝ}

lemma shutter_wide [UIdx] (j : Pane) : Shutter (WideFn j) (fun _ => Wide j) :=
  (GalaxyAPI.wideOps.Wide_narrow j).toShutter

lemma Credit.wide_deriv (c : Credit i w) {s : Hy ℝ} (hs : Ev (s ∈ Escape.box t))
    (hm : Ev (s ∈ support)) (k : ℕ) :
    iteratedDeriv k (WideFn i) s ≲[faint] w / Escape.priceD t := by
  by_cases hn : Ev (arc s (mark i) ≤ 2 * d⁻¹)
  · have hf := (near_fee hs hn).trans (c.pay (near_history hm hn))
    obtain ⟨C, h⟩ := GalaxyAPI.wideOps.WideFn_est k
    have hb : Ev (|iteratedDeriv k (WideFn i) s| ≤ C) := .of_forall (h i s)
    price [hf, hb, fee_pos t]
  · have h : Ev (2 * d⁻¹ ≤ arc s (mark i)) :=
      (ev_not.mpr hn).mono fun h => (lt_of_not_ge h).le
    price [GalaxyAPI.tails.WideFn_tail k h, c.live, fee_soft t, fee_pos t, exchange]

def shade [UIdx] (j : Pane) (p : ESU) := WideFn j p.1
def parcel [UIdx] (j : Pane) (p : ESU) := shade j p • manifest p

lemma shade_cm [UIdx] (j : Pane) : Cm ESU ∞ (shade j) := lift (shutter_wide j).smooth
lemma shade_per [UIdx] (j : Pane) : Per (shade j) :=
  fun _ => (shutter_wide j).periodic _

lemma Credit.shade_bound (c : Credit i w) {p : Hy ESU} (hs : Ev (p.1 ∈ Escape.box t))
    (hm : Ev (p.1 ∈ support)) :
    eNorm D (shade i) p ≲[faint] w / Escape.priceD t := by
  refine budget_jet (fun l _ => Budget.Bound.trans (.of_abs_le (.of_forall ?_))
    (c.wide_deriv hs hm (l.count 0)))
  intro _
  unfold shade
  rw [Real.norm_eq_abs, abs_abs, lift_many (shutter_wide i).smooth]
  split
  · exact le_rfl
  · exact abs_zero.le.trans (abs_nonneg _)

lemma parcel_cm (i : HPane) : Ev (Cm ESU ∞ (parcel i)) :=
  manifest_cm.mono fun h => (shade_cm i).smul h

lemma parcel_per (i : HPane) : Ev (Per (parcel i)) :=
  manifest_per.mono fun h => (shade_per i).map₂ h (· • ·)

lemma parcel_dead (i : HPane) :
    Ev (∀ p : ESU, p.1 ∈ band → p.1 ∉ support → parcel i =ᶠ[𝓝 p] 0) :=
  manifest_dead.mono fun h p hp hs => (h p hp hs).mono fun q hq => by
    change manifest q = 0 at hq
    rw [parcel, hq, smul_zero]
    rfl

lemma Credit.parcel_bound (c : Credit i w) {p : Hy ESU} (hs : Ev (p.1 ∈ Escape.box t))
    (hb : Ev (p.1 ∈ band)) :
    eNorm D (parcel i) p ≲[faint] (w / Escape.priceD t) * eNorm D manifest p := by
  by_cases hm : Ev (p.1 ∈ support)
  · have he : Ev (eNorm D (parcel i) p ≤ 2 ^ D * eNorm D (shade i) p * eNorm D manifest p) :=
      manifest_cm.mono fun h => en_smul (shade_cm i) h le_rfl
    exact Budget.Bound.trans (.of_le (.of_forall frNorm_nonneg) he)
      (.mul (.mul_left (.const _) (c.shade_bound hs hm)) .rfl)
  · refine Budget.Bound.trans (.of_ev_eq ?_) .zero
    filter_upwards [hb, ev_not.mpr hm, parcel_dead i] with _ hb hm h
    exact (frNorm_congr (h p hb hm)).trans frNorm_zero_fun

lemma manifest_box {t : Hy ℝ} (ht : Ev (t ∈ Escape.times)) :
    dNorm D (iSlabVol (Escape.box t)) manifest ≲[faint] Escape.priceD t := by
  obtain ⟨C, _, h⟩ := manifest_bill D
  refine Budget.Bound.trans (faint.of_bound (.of_at C ?_))
    (.of_le (.of_forall dNorm_nonneg) (trace_box ht))
  filter_upwards [ht, h] with _ ht h
  rw [abs_of_nonneg dNorm_nonneg, abs_of_nonneg dNorm_nonneg]
  exact h _ isCompact_Icc (Escape.box_sub ht)

lemma Credit.box (c : Credit i w) (ht : Ev (t ∈ Escape.times)) :
    dNorm D (iSlabVol (Escape.box t)) (parcel i) ≲[faint] w := by
  refine Budget.Bound.trans (budget_inside (w := fun {_} => w / Escape.priceD t)
    (k := D) (.of_forall fun {_} => isCompact_Icc) (parcel_cm i) manifest_cm (fun p hp =>
      c.parcel_bound (hp.mono fun h => h.1) ?_)) ?_
  · filter_upwards [hp, ht, Timing.room] with _ hp ht r
    exact hist_band r (Escape.box_sub ht hp.1)
  · price [manifest_box ht, fee_pos t]

lemma parcel_cut (i : HPane) :
    Ev (dNorm D (cylVol.restrict ESU.half) (parcel i) ≤
      dNorm D (iSlabVol history) (parcel i)) := by
  filter_upwards [parcel_cm i, parcel_per i, parcel_dead i] with _ hf hp h
  exact (dnorm_band hf hp).trans
    (cutout hf isCompact_Icc band_compact.measurableSet fun p hb he =>
      h p hb fun hs => he (support_history hs))

lemma wide_eq (i : HPane) : Ev (Wide i rawV = Pack.cf Pack.state (doubleState (parcel i))) := by
  filter_upwards [v_eq, manifest_cm] with _ h hf
  rw [h]
  exact shutter Pack.state (shutter_wide i) ht hf

lemma Credit.motif (c : Credit i w) : MotifOver D faint w (Wide i rawV) := by
  refine (Freight.motif Pack.state ht (parcel_cm i) (parcel_per i) ?_).congr
    ((wide_eq i).mono fun h => h.symm)
  refine Budget.Bound.trans (.of_le (.of_forall dNorm_nonneg) (parcel_cut i))
    (budget_cover (hist_length.mono fun h => h.1) (parcel_cm i) ?_ (fun _ => c.box))
  price [hist_faint]

lemma wide (i : HPane) : MotifOver D faint (stamp (mark i)) (Wide i rawV) := by
  apply Credit.motif
  refine ⟨?_, fun _ => .rfl⟩
  unfold stamp
  price [Timing.P_lower (mark i), Timing.mu_lower (mark i)]

lemma tiny_cost {z : Hy ℝ} (h : ∀ w : Hy ℝ, (1 ≲[coarse] w) → z ≲[faint] w) :
    z ≺₀[coarse] 1 := by
  apply Budget.StrictBound.little
  intro hn
  have hz := h (m * z) (by price [hn])
  price [hn, hz, exchange]

lemma moot (hi : Ev (mark i ∉ history)) : Moot (Wide i rawV) := by
  refine RBall.iff.mpr ⟨(wide i).ball.fits, tiny_cost (fun w hw => ?_)⟩
  have c : Credit i w := ⟨hw, fun h => False.elim ((ev_not.mp hi) h)⟩
  exact c.motif.ball.norm

end Taper

/-! ## Tile localization -/

open scoped Years.TimePrice RM.BudgetPrice

variable {t : ℝ}

lemma eq_sub {X E : Type} [Sub E] {S : Set X} {f g : X → E}
    (h : EqOn f g S) (z : X → E) : EqOn (f - z) (g - z) S :=
  fun _ hp => congrArg (· - _) (h hp)

lemma thick_Icc {a b : ℝ} (h : a < b) :
    iSlab (Icc a b) ⊆ closure (interior (iSlab (Icc a b))) :=
  SlabLaw.thick_iSlab (by rw [interior_Icc, closure_Ioo h.ne])

lemma thick_Iic : iSlab (Iic t) ⊆ closure (interior (iSlab (Iic t))) :=
  SlabLaw.thick_iSlab (by rw [interior_Iic, closure_Iio])

lemma jets_match {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ESU → E} {S : Set ESU} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (hs : S ⊆ closure (interior S)) (h : EqOn f g S) (w) :
    EqOn (Ederivs w f) (Ederivs w g) S := by
  refine (Set.EqOn.closure ?_ (hf.frDs_infty ESU.isDFrame w).continuous
      (hg.frDs_infty ESU.isDFrame w).continuous).mono hs
  exact fun _ hp => frDs_congr _ _
    ((isOpen_interior.eventually_mem hp).mono fun _ hq => h (interior_subset hq))

lemma doubled_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : S3 → E → E} {k : ℕ} (h : Turns T k) : doubled T 0 = 0 := by
  have e := doubled_add h 0 0
  rwa [add_zero, eq_comm, add_eq_left] at e

lemma high_nil [Adapter.SplitAPI] : high 0 = 0 := by
  have hz : Cm ESU ∞ (0 : ESU → Phase) := cm_const
  have h := high_sub hz hz
  rwa [sub_self, sub_self] at h

def buffer [Period] (i : Pane) := Icc (mark i - 4) (mark i + 4)

lemma buffer_sub [Period] (i : Pane) : unroll i ⊆ buffer i :=
  Icc_subset_Icc (by karith) (by karith)

lemma buffer_lag [Period] {i : Pane} {p : ESU} (hp : p ∈ Slab (unroll i)) :
    lagPast p ⊆ buffer i :=
  Icc_subset_Icc (by karith [hp.1]) (buffer_sub i hp).2

section Local

variable [Primitive] [StagePt] [ReflectionAPI]

lemma pump_gauged [Adapter.SplitAPI] : Gauged t pump := by
  have h : doublePhase 0 = 0 :=
    doubled_zero (ReflectionAPI.viaPhase_unit wall).toTurns
  have hh : doubledHigh 0 = 0 := by
    rw [doubledHigh, high_nil]
    exact doubled_zero (ReflectionAPI.turnTwo_turns ReflectionAPI.turnLor_unit.toTurns)
  constructor
  · intro p _ _
    rw [sub_self, h]
    exact congrFun (map_zero ha₁) p
  · intro p _ _
    rw [sub_self, hh, h, map_zero]
    rfl

variable [Period]

/-- Compute a tile by agreement with a gauged chart on its buffered interval.
Uses retarded memory there; outside this slab the data can differ. -/
lemma tile_chart [RawKit] [KitPt] [EulerAPI] [PrimitivePhysical]
    (ha : Assembled) (i : Pane) {u : ESU → Phase} (hu : Entry u)
    {r : ESU → Res} (hp : Per r) (hm : MemLp r 2 cylVol)
    {f : ESU → Phase} (hf : Cm ESU ∞ f) (hg : Gauged t f)
    (hi : buffer i ⊆ Iic t) (hd : ∀ p ∈ iSlab (Iic t), (f p).Good p)
    (he : EqOn u (f - pump) (iSlab (buffer i)))
    (hr : EqOn r (residual f - residual pump) (iSlab (buffer i))) :
    RM.tile i (entryForce u) = RM.tile i (clipError r) := by
  have hb := ha.background.smooth
  have hs : iSlab (buffer i) ⊆ closure (interior (iSlab (buffer i))) :=
    thick_Icc (by karith)
  have he₁ : EqOn (doublePhase u) (doublePhase (f - pump)) (Slab (buffer i)) :=
    eq_doubled he
  have he₂ : EqOn (doubledHigh u) (doubledHigh (f - pump)) (Slab (buffer i)) :=
    eq_doubled (high_congr hu.smooth (hf.sub hb) hs he)
  have ef : EqOn (pump + u) f (iSlab (buffer i)) := by
    intro p hp
    rw [Pi.add_apply, he hp, Pi.sub_apply, add_sub_cancel]
  have hi' : iSlab (unroll i) ⊆ iSlab (buffer i) :=
    fun _ hp => ⟨buffer_sub i hp.1, hp.2⟩
  refine EulerAPI.tile_eq ha i hu ?_ ?_ ?_ hp hm ?_
  · intro p hp
    rw [← Pi.add_apply, ef (hi' hp)]
    exact hd p ⟨hi (hi' hp).1, hp.2⟩
  · intro p hp hz
    refine Eq.trans ?_ (hg.conn p (hi (buffer_sub i hp)) hz)
    exact retarded_ha₁.memory (fun _ hq => congrArg Phase.a (he₁ (buffer_lag hp hq.1)))
  · intro p hp hz
    apply sub_eq_zero.mpr
    rw [he₁ (buffer_sub i hp), ← hg.potential p (hi (buffer_sub i hp)) hz]
    exact retarded_hc₂.memory (fun _ hq => (he₂ (buffer_lag hp hq.1)).symm)
  · have hsmooth : Cm ESU ∞ (pump + u) := hb.add hu.smooth
    exact (hr.trans (eq_sub (residual_congr hsmooth hf hs ef).symm _)).mono hi'

end Local

section Physical

variable [Request] [Design] [Moment] [Horizon]

def reach := Icc (-L) (tT + 1.5 * L)

lemma reach_history : reach ⊆ history :=
  Icc_subset_Icc le_rfl (by karith [L_pos])

lemma reach_thick (r : Room) :
    iSlab reach ⊆ closure (interior (iSlab reach)) :=
  thick_Icc (by karith [L_pos, r.1])

omit [Request] [Design] [Moment] [Horizon] in
-- Project away the spatial factor here to avoid defeq work
-- on the gate of a folded time below.
lemma fold_profile {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : ESU → E} {k : ℝ → ℝ}
    (he : ∀ p, 0 ≤ ESU.z p → f p = k p.1 • g p + k p.1 • h p) (t : ℝ) (q : S3)
    (hq : 0 ≤ S3.z q) : f (t, q) = k t • g (t, q) + k t • h (t, q) :=
  he (t, q) hq

lemma taper_full {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : Room) {f g : ESU → E} (h : EqOn f g (iSlab (Iic 0))) :
    EqOn (taper (f - g)) (f - g) (iSlab reach) := by
  intro p hp
  rw [taper_eq r (band_ample (hist_band r (reach_history hp.1)))]
  rcases le_total p.1 0 with hz | hz
  · rw [Pi.sub_apply, h ⟨hz, hp.2⟩, sub_self, smul_zero]
  · rw [gate_one (by karith [hz, L_pos]) hp.1.2, one_smul]

lemma buffer_choice (r : Room) (hl : 50 ≤ L)
    {i : Pane} (hi : mark i ∉ Icc (tT + 1.4 * L) (tT + 1.7 * L)) :
    buffer i ⊆ reach ∨ buffer i ⊆ {s | ample s ∧ s ∉ support} := by
  have ha (s) (hs : s ∈ buffer i) : ample s := by
    have hb : -(Yperiod / 2) ≤ mark i ∧ mark i ≤ Yperiod / 2 := abs_le.mp (mark_bound i)
    exact abs_lt.mpr ⟨by karith [hb.1, hs.1, r.1, r.2, hl], by karith [hb.2, hs.2, r.1, r.2, hl]⟩
  rcases lt_or_ge (mark i) (-0.9 * L) with hm | hm
  · right
    exact fun s hs => ⟨ha s hs, fun h => by karith [h.1, hs.2, hl, hm]⟩
  rcases lt_or_ge (mark i) (tT + 1.4 * L) with h | h
  · left
    exact Icc_subset_Icc (by karith [hm, hl]) (by karith [h, hl])
  · right
    have hm' : tT + 1.7 * L < mark i := lt_of_not_ge (fun h' => hi ⟨h, h'⟩)
    exact fun s hs => ⟨ha s hs, fun h => by karith [h.2, hs.1, hl, hm']⟩

end Physical

/-! ## The physical chart and the tapered error -/

attribute [local instance] makeCargo

variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet] [Vessel]
  [Stage] [RawKit] [Kit] [Primitive] [Strip.Seed]
  [Sparse] [Timing] [StageOK] [Spine] [VesselOK]
  [StabilizerAPI] [EdgeAPI] [ReflectionAPI] [FreightAPI]
  [BaseAPI] [LocalPWAPI] [ConAPI]
  [GalaxyAPI] [BrightSky] [ClipAPI] [PrimitivePhysical] [Adapter.SplitAPI]
  [StageActive] [KitCook] [Strip.Basic] [EulerAPI] [RawMotifAPI]

section

variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Primed]

-- Uniform trajectory assumptions on implementation lemmas.

set_option linter.unusedSectionVars false

lemma bound_spine : Ev (BoundSpine (tT + 2 * L) actual (Strip.seed control)) :=
  spine_actual.right

lemma assembly : Ev Assembled :=
  (StageOK.background.and KitCook.k_eq).mono fun h => ⟨h.1, h.2⟩

lemma valid : Ev (Strip.Initial control) := by
  filter_upwards [Strip.Basic.valid, wet_control] with _ h hw using h _ hw.1

def Δ [UIdx] (f : ESU → Phase) := residual f - residual pump

lemma Δ_cm : Ev (Cm ESU ∞ (Δ actual)) :=
  (bound_spine.and StageOK.background).mono fun h =>
    (residual_cm h.1.smooth).sub (residual_cm h.2.smooth)

lemma trail_cm : Ev (Cm ESU ∞ (trailError actual)) :=
  (Timing.room.and Δ_cm).mono fun h => taper_cm h.1 h.2

lemma trail_per : Ev (Per (trailError actual)) :=
  .of_forall (taper_per _)

lemma trail_lp : Ev (MemLp (trailError actual) 2 cylVol) :=
  trail_cm.mono fun h => Base.Periodic.memLp_cylVol h.continuous

lemma pen_full : Ev (EqOn (tailPert actual) pen (iSlab reach)) :=
  (Timing.room.and bound_spine).mono fun h => taper_full h.1 h.2.before

lemma trail_full : Ev (EqOn (trailError actual) (Δ actual) (iSlab reach)) := by
  filter_upwards [Timing.room, bound_spine, StageOK.background] with _ r h hb
  exact taper_full r (residual_congr h.smooth hb.smooth thick_Iic h.before)

lemma reach_state : Ev (EqOn (tailState actual) (doubleState phV) (Slab reach)) := by
  filter_upwards [Timing.room, pen_full, tail_ok, pen_cm, paper_eq] with _ r h ht hp e
  rw [e]
  exact eq_doubled (graph_congr ht.1 hp (reach_thick r) h)

lemma physical : Ev (EqOn (tailState actual) (doubleState phV)
    (Slab (Icc (-L) (tT + 1.4 * L)))) :=
  reach_state.mono fun h _ hp => h ⟨hp.1, by karith [hp.2, L_pos]⟩

lemma strip_state : Ev (EqOn (doubleState phV) (doubleState (paper (Strip.seed control)))
    (Slab (Iic (Strip.time 6)))) := by
  filter_upwards [paper_eq, bound_spine, pen_cm, valid, StageOK.background] with _ e h hp hv hb
  rw [e]
  exact eq_doubled (graph_congr hp (hv.book.smooth.sub hb.smooth) thick_Iic (eq_sub h.agrees _))

lemma strip_bound : Ev (0 ≤ Strip.time (-1) ∧ Strip.time 6 ≤ tT) := by
  unfold Strip.time r0 r2
  refine Ev.and ?_ ?_
  · price []
  · price [Timing.tT_bounds]

lemma strip : Ev (EqOn (tailState actual) (doubleState (paper (Strip.seed control)))
    (Slab (Icc (-L) (Strip.time 4)))) := by
  filter_upwards [reach_state, strip_state, strip_bound] with _ h he hb
  intro p hp
  have hl : p.1 ≤ Strip.time 6 := hp.2.trans (Strip.time_mono.monotone (by norm_num))
  exact (h ⟨hp.1, by karith [hl, hb.2, L_pos]⟩).trans (he hl)

lemma tile_eq : Ev (∀ i : Pane, mark i ∉ Icc (tT + 1.4 * L) (tT + 1.7 * L) →
    RM.tile i rawF = RM.tile i (clipError (trailError actual))) := by
  filter_upwards [f_eq, Timing.room, L_ge 50, assembly, entry, trail_per, trail_lp,
    bound_spine, pen_full, trail_full] with _ ef r hl ha hu hp hm h he hr
  rw [ef]
  intro i hi
  rcases buffer_choice r hl hi with hi | hi
  · have hs : iSlab (buffer i) ⊆ iSlab reach := fun _ hp => ⟨hi hp.1, hp.2⟩
    exact tile_chart ha i hu hp hm h.smooth h.gauged (fun _ hx => (reach_history (hi hx)).2)
      h.good (he.mono hs) (hr.mono hs)
  · refine tile_chart (t := mark i + 4) ha i hu hp hm ha.background.smooth pump_gauged
      (fun _ hx => hx.2) (fun p _ => ha.background.good p) ?_ ?_
    · rw [sub_self]
      exact fun _ hp => (taper_dead r (hi hp.1).1 (hi hp.1).2 _).self_of_nhds
    · rw [sub_self]
      exact fun _ hp => (taper_dead r (hi hp.1).1 (hi hp.1).2 _).self_of_nhds

/-! ## Cost of the clipped trail -/

lemma bill {r : Hy (ESU → Res)} {k : ℕ} {w : Hy ℝ} {u : Budget} (hu : faint ≤ u)
    (hc : Ev (Cm ESU ∞ r))
    (h : ∀ p : Hy ESU, Ev (p ∈ iSlab history) → eNorm k r p ≲[u] w) :
    OBall u (temp k) (clipError (taper r)) w := by
  have hf : Ev (Cm ESU ∞ (taper r)) :=
    (Timing.room.and hc).mono fun h => taper_cm h.1 h.2
  have hb : dNorm k (iSlabVol history) (taper r) ≲[u] w := by
    obtain ⟨C, _, hm⟩ := taper_bound (E := Res) k
    refine budget_sup hist_ord (hist_faint.mono hu) hf (fun p hp =>
      Budget.Bound.trans (u.of_bound (.of_at C ?_)) (h p hp))
    filter_upwards [Timing.room, hc, hp, L_ge 1] with _ ht hc hp hl
    have nn (x : ESU → Res) : 0 ≤ eNorm k x p := frNorm_nonneg
    rw [abs_of_nonneg (nn _), abs_of_nonneg (nn _)]
    exact hm ht hl hc (band_ample (hist_band ht hp.1))
  have hb' : dNorm k (cylVol.restrict ESU.half) (taper r) ≲[u] w := by
    refine Budget.Bound.trans (.of_le (.of_forall dNorm_nonneg) ?_) hb
    filter_upwards [hf, Timing.room] with _ hf ht
    exact (dnorm_band hf (taper_per _)).trans
      (cutout hf isCompact_Icc band_compact.measurableSet fun _ hp he =>
        taper_dead ht (band_ample hp) (fun hs => he (support_history hs)) _)
  obtain ⟨C, h⟩ := ClipAPI.temporal k
  refine RBall.iff.mpr ⟨hf.mono fun hf => (h (taper_per _) hf).1,
    Budget.Bound.trans (u.of_bound (.of_at C ?_)) hb'⟩
  filter_upwards [hf] with _ hf
  rw [abs_of_nonneg (wnorm_nonneg _ _), abs_of_nonneg dNorm_nonneg]
  exact (h (taper_per _) hf).2

lemma hist_active : Ev (history ⊆ active) :=
  GoodSpan.timeOK.mono fun h => Icc_subset_Icc
    (by karith [L_pos]) (by karith [h.2, L_pos])

lemma Δ_seed : Ev (EqOn (Δ actual) (Δ (Strip.seed control)) (iSlab (Iic (Strip.time 6)))) :=
  (bound_spine.and valid).mono fun h => eq_sub
    (residual_congr h.1.smooth h.2.book.smooth thick_Iic h.1.agrees) _

lemma Δ_charge {p : Hy ESU} (hp : Ev (p ∈ iSlab history)) (k : ℕ) :
    eNorm k (Δ actual) p ≲[coarse] 1 := by
  apply budget_jet
  intro w hw
  by_cases hq : Ev (p.1 ≤ Strip.time 6)
  · obtain ⟨c, hc⟩ := Strip.Basic.cost k
    have hb : Ev (‖Ederivs w (Δ actual) p‖ ≤ m⁻¹ ^ w.length * M ^ c) := by
      filter_upwards [hc, hp, hq, wet_control, Δ_seed, Δ_cm, valid, StageOK.background] with
        _ hc hp hq hwet he hf hv hb
      rw [jets_match hf ((residual_cm hv.book.smooth).sub (residual_cm hb.smooth))
        thick_Iic he w ⟨hq, hp.2⟩]
      exact (hc w hw control hwet.1 p ⟨hq, hp.2⟩).actual_res
    price [hb, M_pow_faint c, exchange]
  · apply Budget.Bound.of_le (.of_forall (norm_nonneg _))
    filter_upwards [hp, ev_not.mpr hq, bound_spine, Δ_cm, StageOK.background, strip_bound,
      hist_active, StageActive.error w 0] with _ hp hq h hf hb ht ha he
    have hm : Strip.time (-1) < Strip.time 6 := Strip.time_mono (by norm_num)
    have hp' : p ∈ iSlab (Icc (Strip.time (-1)) (tT + 2 * L)) :=
      ⟨⟨(hm.trans (lt_of_not_ge hq)).le, hp.1.2⟩, hp.2⟩
    have hz : EqOn (Δ actual) (fun p => -residual pump p)
        (iSlab (Icc (Strip.time (-1)) (tT + 2 * L))) := by
      intro p hp
      rw [Δ, Pi.sub_apply, h.actual p hp, zero_sub]
    have hr := residual_cm hb.smooth
    rw [jets_match hf hr.neg (thick_Icc (by karith [hm, ht.2, L_pos])) hz w hp',
      Ederivs, ESU.isDFrame.frDs_neg w (hr.cmAt.of_le finite_ord), norm_neg]
    exact (he p ⟨ha hp.1, hp.2⟩).trans_eq (pow_zero _)

lemma clip : OBall coarse (temp ((D : ℝ) + 2)) (clipError (trailError actual)) 1 := by
  simpa only [trailError, Δ, Nat.cast_add, Nat.cast_ofNat] using
    bill (k := D + 2) exchange Δ_cm (fun _ hp => Δ_charge hp _)

/-! ## Comparison with the strip error -/

def rise [UIdx] (p : ESU) :=
  (1 - Strip.gate p.1) • residual pump p

lemma rise_cm : Ev (Cm ESU ∞ rise) := by
  filter_upwards [StageOK.background] with _ hb
  have hg : ContDiff ℝ ∞ Strip.gate :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  exact (lift (contDiff_const.sub hg)).smul (residual_cm hb.smooth)

lemma head_agrees : Ev (∀ p, 0 ≤ ESU.z p →
    Strip.head (Strip.seed control) p =
      Strip.gate p.1 • tailGate p.1 • Δ actual p) := by
  filter_upwards [bound_spine, Δ_seed, StageOK.background, strip_bound] with _ h he hb ht
  intro p hp
  rw [Strip.head]
  change Strip.gate p.1 • Δ (Strip.seed control) p = _
  rcases le_total p.1 (Strip.time 0) with hl | hl
  · have hl' : p.1 ≤ Strip.time 6 :=
      hl.trans (Strip.time_mono.monotone (by norm_num))
    rw [← he ⟨hl', hp⟩]
    rcases le_total p.1 0 with hn | hn
    · have hz : Δ actual p = 0 :=
        sub_eq_zero.mpr (residual_congr h.smooth hb.smooth thick_Iic h.before ⟨hn, hp⟩)
      rw [hz, smul_zero, smul_zero, smul_zero]
    rw [gate_one (by karith [hn, L_pos]) (by karith [hl', ht.2, L_pos]), one_smul]
  · rw [Strip.gate_zero hl, zero_smul, zero_smul]

lemma head_eq : Ev (∀ p, 0 ≤ ESU.z p →
    Strip.head (Strip.seed control) p =
      tailGate p.1 • Δ actual p + tailGate p.1 • rise p) := by
  filter_upwards [head_agrees, bound_spine] with _ he h
  intro p hp
  rw [he p hp, smul_comm, ← smul_add, rise]
  by_cases hs : p.1 ∈ support
  · apply congrArg
    rcases le_total p.1 (Strip.time (-1)) with hl | hl
    · rw [Strip.gate_one hl, one_smul, sub_self, zero_smul, add_zero]
    · rw [Δ, Pi.sub_apply, h.actual p ⟨⟨hl, (support_history hs).2⟩, hp⟩,
        zero_sub, sub_smul, one_smul, smul_neg, ← add_sub_assoc, neg_add_cancel, zero_sub]
  · rw [gate_zero hs, zero_smul, zero_smul]

lemma incoming_eq : Ev (incoming =
    clipError (trailError actual) + clipError (taper rise)) := by
  filter_upwards [head_eq, trail_lp, Timing.room, rise_cm] with _ he hl hr hc
  have hm : MemLp (taper rise) 2 cylVol :=
    Base.Periodic.memLp_cylVol (taper_cm hr hc).continuous
  rw [← ClipAPI.add (hl.restrict _) (hm.restrict _)]
  rw [incoming, incomingAt]
  apply ClipAPI.congr
  intro p hp
  rw [Strip.headError, Pi.add_apply, trailError, taper, taper]
  unfold Δ at he
  exact fold_profile he _ _ hp

lemma rise_bound : Ev (∀ p, ‖rise p‖ ≤ ‖residual pump p‖) :=
  .of_forall (fun p => by
    have hl : 0 ≤ Strip.gate p.1 := Real.smoothTransition.nonneg _
    have hh : Strip.gate p.1 ≤ 1 := Real.smoothTransition.le_one _
    rw [rise, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hh)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hl))

lemma rise_tiny {p : Hy ESU} (hp : Ev (p ∈ iSlab history)) :
    eNorm 0 rise p ≺[coarse] 1 := by
  apply BudgetPrice.huge.strict_poly_iff.mpr
  intro e he
  obtain ⟨r, hr⟩ := std_zero_iff.mp he
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hz : Ev (|eNorm 0 rise p| ≤ m ^ n) := by
    filter_upwards [StageActive.error [] n, rise_bound, hp, hist_active] with _ h hb hp ha
    rw [eNorm, frNorm_zero, abs_of_nonneg (norm_nonneg _)]
    exact (hb p).trans (h p ⟨ha hp.1, hp.2⟩)
  price [hr, hn, hz]

lemma rise_moot : Moot (clipError (taper rise)) := by
  have h (w : Hy ℝ) (hw : 1 ≲[coarse] w) : OBall faint 1 (clipError (taper rise)) w := by
    simpa only [Nat.cast_zero, SobWt.zero] using
      bill (k := 0) (w := w) le_rfl rise_cm (fun p hp => by price [hw, rise_tiny hp, exchange])
  exact RBall.iff.mpr ⟨(h 1 .rfl).fits, tiny_cost (fun w hw => (h w hw).norm)⟩

lemma trail_agree (i : HPane) : Agree (clipError (trailError actual)) incoming i := by
  apply GalaxyAPI.agreement.of_moot
  refine rise_moot.neg.congr ?_
  filter_upwards [incoming_eq] with _ e
  rw [e, ← sub_sub, sub_self, zero_sub]

/-! ## The force -/

lemma rep : Ev (CRep rawV (Pack.enc Pack.state ∘ tailState actual)) := by
  filter_upwards [v_eq, manifest_per, manifest_cm] with _ h hp hc
  rw [h]
  exact Pack.crep_cf Pack.state (per_doubled hp) ((pw_doubled ht hc).memLp_cyl)

lemma outcome : Ev (OnPaper (tailPert actual)) :=
  (assembly.and entry).mono fun h => EulerAPI.onPaper h.1 h.2

lemma variation : Ev (∀ w, Fits 1 w → rawVar rawF rawV w = 0) := by
  filter_upwards [v_eq, f_eq, outcome] with _ hv hf h
  rw [hv, hf]
  exact fun _ => h.var

lemma force : Motif 8 rawF :=
  RawMotifAPI.force v (by
    filter_upwards [f_eq, outcome] with _ hf h
    rw [hf]
    exact h.force_fits) variation

lemma away {i j : HPane} (hi : 1 ≲[coarse] W (mark i)) (hg : Galaxy i j) :
    Ev (mark j ∉ Icc (tT + 1.4 * L) (tT + 1.7 * L)) := by
  have ha : Ev (arc (mark i) (mark j) ≤ d ^ (-4 : ℝ)) := by
    unfold Galaxy at hg; price [hg]
  have hw := (Timing.drift (mark i) (mark j) ha).right.right.right.left
  rw [ev_not]
  intro he
  have ht : Ev (tT + L ≤ mark j ∧ mark j ≤ tT + 3 * L) :=
    he.mono fun h => ⟨by karith [h.1, L_pos], by karith [h.2, L_pos]⟩
  obtain ⟨e, he', h⟩ := BudgetPrice.huge.bound_poly_iff.mp hi
  obtain ⟨r, hr⟩ := std_zero_iff.mp he'
  price [hw, h, hr, Timing.suppress (mark j) ht (r + 1)]

lemma agree {i : HPane} (hi : 1 ≲[coarse] W (mark i)) : Agree rawF incoming i := by
  have hb : OBall coarse 1 (clipError (trailError actual)) 1 := by
    simpa only [Nat.cast_zero, SobWt.zero, trailError, Δ] using
      bill (k := 0) exchange Δ_cm (fun _ hp => Δ_charge hp _)
  refine GalaxyAPI.agreement.trans (GalaxyAPI.agreeTests.of_tile (force.ball.sub hb) ?_)
    (trail_agree i)
  intro j hg
  refine RBall.zero.congr ?_
  filter_upwards [away hi hg, tile_eq] with _ hj h
  rw [map_sub, h j hj, sub_self]

theorem cargo_on : CargoOn where
  v_wall := by
    filter_upwards [v_eq, outcome] with _ e h
    rw [e]
    exact h.data_wall
  v_bar := by
    filter_upwards [v_eq, outcome] with _ e h
    rw [e]
    exact h.data_bar
  f_wall := by
    filter_upwards [f_eq, outcome] with _ e h
    rw [e]
    exact h.force_wall
  f_bar := by
    filter_upwards [f_eq, outcome] with _ e h
    rw [e]
    exact h.force_bar
  phase := by
    filter_upwards [v_eq, outcome] with _ e h
    rw [e]
    exact h.phase
  v_eq := v_eq
  f_eq := f_eq
  rep := rep
  physical := physical
  strip := strip
  taper := tail_ok
  jets := tail_jets
  pointwise := pointwise
  v := v
  wide := wide
  moot := moot
  f := force
  var := variation
  tile_eq := tile_eq
  clip := clip
  agree := agree

end

theorem makeCargoOK : CargoOK where
  holds := cargo_on

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Freight.makeCargoOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Freight
