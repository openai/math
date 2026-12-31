module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.PhotoAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Passage symbol: diagonalization

The slot symbols may themselves have only finite (arbitrarily high)
regularity. For the symbol we can still request internal smoothness
without spoiling any of the estimates.

Here we diagonalize Wick expansions up through all YY orders into a
single symbol. Large losses in remainder estimates do not enter into
*any* of the symbol bounds, or into mark estimates.
* `Reel.fade`: diagonalization.
* `Reel.Fade.to_coeff`: interpolated accuracy through mark depth,
  given accuracy of a specific finite Wick expansion.
* `Reel.tint_poly`: reader polynomiality of these finite coefficients.
* `Roll`: forming `Reel` data with the per-slot normalization in Ci.
* `Exposed.transfer`: the expansion in literal kernel units.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false
public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow
section
open scoped FilterAll Ultra.UPar

open Ultra Param
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed
  FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

/-! ## Smoothing -/
section Smoothing

open MeasureTheory
open scoped Convolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem approx_radius [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} {f : E → F}
    (hf : ContDiff ℝ k f) (hc : HasCompactSupport f) :
    ∃ r : ℝ, 0 < r ∧
      ∀ φ : ContDiffBump (0 : E), φ.rOut ≤ r →
      ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j
        ((φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) - f) x‖ ≤ ε := by
  induction k generalizing F
  all_goals
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
      (hc.uniformContinuous_of_continuous hf.continuous) ε hε
    have zero (φ : ContDiffBump (0 : E)) (hφ : φ.rOut ≤ δ) (x : E) :
        ‖iteratedFDeriv ℝ 0
          ((φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) - f) x‖ ≤ ε := by
      rw [norm_iteratedFDeriv_zero, Pi.sub_apply, ← dist_eq_norm_sub]
      exact ContDiffBump.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
        fun _ hy => (hd (lt_of_lt_of_le hy hφ)).le
  case zero =>
    refine ⟨δ,hδ,fun φ hφ j hj => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact zero φ hφ
  case succ k ih _ _ _ =>
    obtain ⟨r,hr,h⟩ := ih (hf.fderiv_right (by simp)) (hc.fderiv ℝ)
    refine ⟨min δ r, lt_min hδ hr, fun φ hφ j hj => ?_⟩
    cases j with
    | zero => exact zero φ (le_min_iff.mp hφ).1
    | succ j =>
      intro x
      have one := hf.of_le (show (1:ℕ∞ω) ≤ ↑(k+1) by exact_mod_cast Nat.succ_pos k)
      rw [← norm_iteratedFDeriv_fderiv, show
        fderiv ℝ ((φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) - f) =
          (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (fderiv ℝ f)) - fderiv ℝ f from ?_]
      · exact h φ (le_min_iff.mp hφ).2 _ (Nat.le_of_succ_le_succ hj) x
      · funext y
        exact ((hc.hasFDerivAt_convolution_right _ φ.continuous_normed.locallyIntegrable one y).sub
          (one.differentiable one_ne_zero y).hasFDerivAt).fderiv

theorem exists_contDiff_approx {k : ℕ} {f : E → F}
    (hf : ContDiff ℝ k f) (hc : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g, ContDiff ℝ ∞ g ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (g - f) x‖ ≤ ε := by
  borelize E
  obtain ⟨r,hr,h⟩ := approx_radius .addHaar hε hf hc
  let φ : ContDiffBump (0 : E) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  exact ⟨_,φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    hf.continuous.locallyIntegrable,h φ le_rfl⟩

theorem exists_approx_on {k : ℕ} {f : E → F} {S : Set E} (hc : IsCompact S)
    (hf : ∀ x ∈ S, ContDiffAt ℝ k f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, ContDiff ℝ ∞ g ∧
      ∀ j ≤ k, ∀ x ∈ S, ‖iteratedFDeriv ℝ j (g - f) x‖ ≤ ε := by
  cases S.eq_empty_or_nonempty with
  | inl h => exact ⟨fun _ => 0, contDiff_const, by simp [h]⟩
  | inr hs =>
    obtain ⟨r,hr⟩ := hc.isBounded.subset_ball 0
    let t := Metric.ball 0 r ∩ {x | ContDiffAt ℝ k f x}
    have ht : IsOpen t := Metric.isOpen_ball.inter
      (isOpen_iff_mem_nhds.mpr fun _ hx => ContDiffAt.eventually hx (by simp))
    obtain ⟨χ,hχ,dχ,bχ⟩ := ht.exists_contDiff_support_eq (n := k)
    obtain ⟨z,hz,h⟩ := hc.exists_isMinOn hs dχ.continuous.continuousOn
    have hp : 0 < χ z :=
      lt_of_le_of_ne (bχ ⟨z,rfl⟩).1
        (Ne.symm <| show z ∈ Function.support χ from hχ ▸ ⟨hr hz,hf _ hz⟩)
    let p := fun x => 4 * χ x / χ z - 1
    have dp : ContDiff ℝ k p := ((contDiff_const.mul dχ).div_const _).sub contDiff_const
    let g := fun x => Real.smoothTransition (p x) • f x
    have outside (x : E) (hx : x ∉ t) : g =ᶠ[𝓝 x] fun _ => 0 := by
      have hz : χ x = 0 := not_not.mp (show x ∉ Function.support χ by rwa [hχ])
      filter_upwards [dp.continuous.continuousAt.eventually (gt_mem_nhds
        (show p x < 0 by simp [p,hz]))] with y hy
      simp only [g, Real.smoothTransition.zero_of_nonpos (le_of_lt hy), zero_smul]
    have hg : ContDiff ℝ k g := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ t
      · exact ((Real.smoothTransition.contDiff.comp dp).contDiffAt).smul hx.2
      · exact contDiffAt_const.congr_of_eventuallyEq (outside _ hx)
    have c : HasCompactSupport g := by
      refine .of_support_subset_isCompact (isCompact_closedBall 0 r) (fun x hx =>
        Metric.ball_subset_closedBall (show x ∈ t from ?_).1)
      by_contra h
      exact hx (outside _ h).self_of_nhds
    obtain ⟨m,hm,ha⟩ := exists_contDiff_approx hg c hε
    refine ⟨m,hm,fun j hj x hx => ?_⟩
    have e : m - f =ᶠ[𝓝 x] m - g := by
      have h1 : 1 < p x :=
        lt_sub_iff_add_lt.mpr ((lt_div_iff₀ hp).mpr (by linarith only [hp, show χ z ≤ χ x from h hx]))
      filter_upwards [dp.continuous.continuousAt.eventually (lt_mem_nhds h1)] with y hy
      simp [g, Real.smoothTransition.one_of_one_le (le_of_lt hy)]
    rw [(e.iteratedFDeriv ℝ j).self_of_nhds]
    exact ha j hj x

end Smoothing

variable [Scale]

namespace Reel

variable {n : Hy ℕ}

@[expose, upar_def] def decay : ℝ := b/1000

/-- High and low order control at a point. -/
structure Clear (F : Family (Reel n)) (z : Hy W) : Prop where
  fast : F.gain⁻¹ ≲[sub] hh ^ (2 * decay)
  sharp : Grain F z 1 (giant 1413)
  deep (k : Hy ℕ) : Std YY k → Grain F z (hh ^ fee) k

namespace Clear

variable {F : Family (Reel n)} {z : Hy W} (c : Clear F z)

variable [Fact Scale.Ok]
include c

lemma gain : F.gain⁻¹ ≲[sub] 1 :=
  c.fast.trans (scaleOk.strict_rpow (.const _) (.of_forall (by intro _; unfold decay b; positivity))).bound

lemma sharp_rubs {j k : Hy ℕ} (h : Ev (k + 2*j ≤ giant 1413)) :
    Jet k 0 0 (fun x => F.rubs x j) z := by
  apply Jet.of_zoom
  simpa only [Real.rpow_zero, zoom] using c.sharp.rubs c.gain h

lemma typed_rubs {j : Hy ℕ} (h : Std YY j) :
    Typed fee 0 (fun x => F.rubs x j) z := by
  intro k hk
  apply Jet.of_zoom
  simpa only [Real.rpow_zero, zoom] using
    (c.deep _ (hk.map₂ h fun k j => k + 2*j)).rubs c.gain (.of_forall le_rfl)

lemma gain_pow {m : Hy ℕ} (hm : Std YY m) :
    F.gain⁻¹^m ≲[sub] hh ^ (2*decay*m) := by
  have b := sub_powers hm (show F.gain⁻¹ / hh^(2*decay) ≲[sub] 1 by ugrow [c.fast, scaleOk.pos])
  simp only [div_pow] at b
  have e : Ev ((hh^(2*decay))^m = hh^(2*decay*m)) :=
    filter_all _ => (Real.rpow_mul_natCast (¡scaleOk.pos).le _ _).symm
  ugrow [b,e,scaleOk.pos]

lemma tail {l m : Hy ℕ} (hm : Std YY m) (hl : Ev (l ≤ m)) :
    Typed fee (2*decay*l) (fun x => F.rubs x m - F.rubs x l) z := by
  intro k hk
  apply Jet.of_zoom
  refine (mend_sum (s := Finset.Ico l m) (f := fun i x => F.rub (zoom z (hh^fee) x) i)
    ?_ ?_).congr ?_
  · exact ((hm.of_le hl).map₂ hm fun l m => ((Finset.Ico l m).card : ℝ)).level_bound.mono
      level_le_sub
  · intro i hi
    have si := hm.of_le (hi.mono fun h => (Finset.mem_Ico.mp h).2.le)
    refine ((c.deep _ (hk.map₂ si fun k i => k + 2*i)).rub (.of_forall le_rfl)).mono
      ((c.gain_pow si).trans <| scaleOk.rpow_le ?_)
    filter_upwards [hi] with _ hi
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.mem_Ico.mp hi).1)
      (by unfold decay b; positivity)
  · exact hl.mono fun h => .of_forall fun x => (Finset.sum_Ico_eq_sub _ h).symm

end Clear

variable {F : Family (Reel n)} {S : Hy (Set W)} [Fact Scale.Ok]

private theorem converge (hc : Ev (IsCompact S))
    (hf : ∀ z : Hy W, Ev (z ∈ S) → Clear F z) :
    ∃ b : Hy Spool, Ev (ContDiff ℝ ∞ b) ∧
      ∀ z : Hy W, Ev (z ∈ S) → ∀ m : Hy ℕ, Std YY m → Ev (0 < m) →
        Typed fee (decay*m) (fun x => b x - F.rubs x m) z := by
  let p : Hy (ℕ → Prop) := fun k =>
    ∃ b : Spool, ContDiff ℝ ∞ b ∧
      ∀ z ∈ S, ∀ m ∈ Set.Ioc 0 k, ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j (fun x => b x - F.rubs x m) z‖ ≤ hh ^ (decay*m - j*fee)
  have finite (k : Hy ℕ) (hk : Std YY k) : Ev (p k) := by
    have d : Ev (∀ z ∈ S, ContDiffAt ℝ k (fun x => F.rubs x k) z) :=
      ev_forall.mpr fun z => ev_imp.mpr fun hz => ((hf z hz).typed_rubs hk k hk).1
    obtain ⟨b,hb⟩ := ev_exists.mp (filter_all _ =>
      exists_approx_on ¡hc ¡d (Real.rpow_pos_of_pos ¡scaleOk.pos (2*decay*k)))
    exact ev_exists.mpr ⟨b,ev_and.mpr ⟨hb.mono And.left, ev_forall.mpr fun z =>
      ev_imp.mpr fun hz => ev_forall.mpr fun m => ev_imp.mpr fun hm =>
      ev_forall.mpr fun j => ev_imp.mpr fun hj => by
        have c := hf z hz
        have mk := hm.mono fun h => h.2
        have jet : Jet k fee (2*decay*k) (fun x => b x - F.rubs x k) z := by
          refine ⟨filter_all _ => (((¡hb).1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt).sub ((¡d) z ¡hz),
            fun i hi => .trans (.of_le (.of_forall (norm_nonneg _))
              (filter_all _ => (¡hb).2 i ¡hi z ¡hz)) (scaleOk.rpow_le ?_)⟩
          exact .of_forall (sub_le_self _ (by unfold fee b0; positivity))
        have all : Jet k fee (2*decay*m) (fun x => b x - F.rubs x m) z :=
          ((jet.mono_cost (mk.mono fun h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h)
            (by unfold decay Param.b; positivity))).add (c.tail hk mk k hk)).congr
            (.of_forall (.of_forall fun x => (sub_add_sub_cancel _ _ _).symm))
        have e := scaleOk.bound_iff.mp (all.iter hj) (decay*m)
          ((hk.of_le mk).map fun m => decay*m) (hm.mono fun h =>
            mul_pos (by unfold decay Param.b; positivity) (Nat.cast_pos.mpr h.1))
        filter_upwards [e] with _ e
        rwa [show 2*decay*m-j*fee-decay*m = decay*m-j*fee by ring, abs_norm] at e ⟩⟩
  obtain ⟨k,_,hk,h⟩ := std_overspill p finite
  obtain ⟨b,hb⟩ := ev_exists.mp h
  refine ⟨b,hb.mono And.left, ?_⟩
  intro z hz m hm hp l hl
  have d := ((hf _ hz).typed_rubs hm _ hl).cd
  refine ⟨filter_all _ => (((¡hb).1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt).sub ¡d,
    fun i hi => .of_le (.of_forall (norm_nonneg _)) ?_⟩
  exact filter_all _ => (¡hb).2 z ¡hz m ⟨¡hp,(¡(not_std_iff.mp hk m hm)).le⟩ i
    ((¡hi).trans (¡(not_std_iff.mp hk l hl)).le)

end Reel

namespace Shutter

omit [Scale]

variable {a : Hy ℝ} {L : Hy (W → ℝ)} (l : Shutter a L)

private theorem patch {a r : ℝ} :
    IsCompact {z : W | ‖pose z‖ ≤ a/2 ∧ z .q ∈ Set.Icc r⁻¹ r} := by
  have hc := ((isCompact_Icc (a := r⁻¹) (b := r)).prod
    (isCompact_closedBall (0 : Aim) (a/2))).image repackCLE.continuous
  convert hc using 1
  ext z
  erw [repackCLE.toEquiv.image_eq_preimage_symm]
  change (_ ∧ _) ↔ (z .q ∈ _ ∧ pose z ∈ Metric.closedBall 0 (a/2))
  simp [and_comm]

include l

theorem compact : Ev (HasCompactSupport L) := by
  obtain ⟨r,_,h⟩ := l.supp
  exact h.mono fun h => .of_support_subset_isCompact patch h.2

theorem patch_point (z : Hy W) (hz : Ev (z ∈ tsupport L)) :
    Ev (‖pose z‖ ≤ a/2) ∧ Ev (0 < z .q) ∧ z .q ≐[Budget.level YY] 1 := by
  obtain ⟨r,s,h⟩ := l.supp
  have e := filter_all _ => patch.isClosed.closure_subset_iff.mpr (¡h).2 ¡hz
  change Ev (_ ∧ (r⁻¹ ≤ z .q ∧ z .q ≤ r)) at e
  obtain ⟨e1,e2⟩ := ev_and.mp e
  obtain ⟨e3,e4⟩ := ev_and.mp e2
  have pos := h.mono And.left
  exact ⟨e1,by ugrow [e3,pos],by ugrow [e3,e4,pos,s.level_bound]⟩

theorem bounded : ∃ r : Hy ℝ, Std YY r ∧
    Ev (0 < r ∧ ∀ z, L z ≠ 0 → ‖z‖ ≤ r ∧ r⁻¹ ≤ z .q) := by
  refine (l.std.map fun L r => 0 < r ∧ ∀ z, L z ≠ 0 → ‖z‖ ≤ r ∧ r⁻¹ ≤ z .q).ev_exists.mp ?_
  obtain ⟨r,_,h⟩ := l.supp
  filter_upwards [l.compact,h] with _ hc h
  obtain ⟨s,hs⟩ := hc.isBounded.subset_ball 0
  refine ⟨max r s,lt_max_of_lt_left h.1,fun z hz => ?_⟩
  have zs : ‖z‖ < s := by simpa using hs (subset_tsupport _ hz)
  exact ⟨le_max_of_le_right zs.le,
    (inv_anti₀ h.1 (le_max_left _ _)).trans (h.2 z hz).2.1⟩

theorem typed [Scale] (z : Hy W) (hz : Ev (z ∈ tsupport L)) : Typed 0 0 L z :=
  (Warm.of_compact (l.std.map tsupport) l.compact hz).typed l.std
    (l.smooth.mono fun hl _ _ => hl.contDiffAt)

end Shutter

namespace Reel

variable {n : Hy ℕ} {F : Family (Reel n)} {a : Hy ℝ} {L : Hy (W → ℝ)} {b B : Hy Spool} {z : Hy W}
  [Fact Scale.Ok]

/-- A symbol matched to all partial sums on the shutter. -/
structure Fade (F : Family (Reel n)) (L : Hy (W → ℝ)) (B : Hy Spool) : Prop where
  spool : SpoolOK B
  supp : Ev (∀ z, L z = 0 → B z = 0)
  approx (z : Hy W) (hz : Ev (L z ≠ 0)) (m : Hy ℕ)
      (sm : Std YY m) (hm : Ev (0 < m)) :
    ‖B z - L z • F.rubs z m‖ ≲[sub] hh ^ (decay*m)

private lemma bounds (c : Clear F z)
    (h : Typed fee (decay * giant 1411) (fun x => b x - F.rubs x (giant 1411)) z) :
    Typed fee 0 b z ∧ Jet (giant 1410) 0 0 b z := by
  constructor
  · exact ((h.mono_cost (.of_forall (by intro _; unfold decay Param.b; positivity))).add
      (c.typed_rubs (by upar))).congr (.of_forall (.of_forall fun x => (sub_add_cancel _ _).symm))
  · refine (((h.jet (by upar)).mono_each ?_).add
      (c.sharp_rubs (j := giant 1411) (by upar))).congr
        (.of_forall (.of_forall fun x => (sub_add_cancel _ _).symm))
    have w : Ev (fee * giant 1410 ≤ decay * giant 1411) := by upar
    filter_upwards [w] with _ w i hi
    simpa [mul_comm fee] using
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi)
        (show 0 ≤ fee by unfold fee b0; positivity)).trans w

theorem fade (l : Shutter a L)
    (h : ∀ z : Hy W, Ev (z ∈ tsupport L) → Clear F z) :
    ∃ B, Fade F L B := by
  obtain ⟨b,d,r⟩ := converge l.compact h
  let B : Hy Spool := fun z => L z • b z
  have s := l.typed
  have env (z : Hy W) : Typed fee 0 B z ∧ Jet (giant 1410) 0 0 B z := by
    by_cases hz : Ev (z ∈ tsupport L)
    · obtain ⟨bt,bj⟩ := bounds (h _ hz) (r _ hz _ (by upar) (by upar))
      have st := s z hz
      exact ⟨((st.mono_p (by upar)).smul bt).congr_cost (.of_forall (zero_add _)),
        ((st.jet (by upar)).smul bj (by upar)).congr_cost (.of_forall (zero_add _))⟩
    · have e : Ev (B =ᶠ[𝓝 z] fun _ => 0) := by
        filter_upwards [ev_not.mpr hz] with _ hz
        exact (notMem_tsupport_iff_eventuallyEq.mp hz).mono fun _ hx => by simp [B,hx]
      exact ⟨.congr .zero e, .congr .zero e⟩
  have supp : Ev (∀ z, L z = 0 → B z = 0) :=
    .of_forall (by intro _ z hz; simp [B,hz])
  refine ⟨B,⟨filter_all _ => (¡l.smooth).smul ¡d, fun z => (env z).1,
    fun z => (env z).2, ?_⟩, supp, ?_⟩
  · obtain ⟨R,sR,bR⟩ := l.bounded
    exact ⟨R,sR,filter_all _ =>
      ⟨(¡bR).1,fun z hz => (¡bR).2 _ (mt ((¡supp) z) hz)⟩⟩
  · intro z hz m sm hm
    have hz' := hz.mono fun hz => subset_tsupport _ hz
    simp only [B, ← smul_sub, norm_smul]
    have lz := (s _ hz').val
    simp only [Real.rpow_zero] at lz
    exact Budget.Bound.mul_left lz (r _ hz' _ sm hm).val

lemma Fade.negligible (p : Fade F L B) (l : Shutter a L)
    (hz : Ev (L z ≠ 0)) (s : SetUp F z) (c : Clear F z) :
    ‖B z - L z • F.shot z‖ ≺[powb] 1 := by
  obtain ⟨C,h,e⟩ := error_le scaleOk s
  obtain ⟨v,sv,hv⟩ := scaleOk.powb_iff.mp h
  have bv : C ≲[sub] hh ^ v := .of_abs_le (hv.mono fun h => h.trans (le_abs_self _))
  have bz := (l.typed _ (hz.mono fun h => subset_tsupport _ h)).val
  simp only [Real.rpow_zero] at bz
  rw [scaleOk.negl_iff]
  intro u su
  have d : 0 < decay := by unfold decay Param.b; positivity
  obtain ⟨j,sj,hj⟩ := (su.map₂ sv fun u v (j : ℕ) =>
    0 < j ∧ u ≤ decay * j ∧ u ≤ v + 2*decay*j).ev_exists.mp (.of_forall (by
      intro _
      obtain ⟨j,h⟩ := exists_nat_gt (max 0 (max (u / decay) ((u-v)/(2*decay))))
      obtain ⟨h0,h1,h2⟩ : 0 < (j:ℝ) ∧ _ ∧ _ := by simpa only [max_lt_iff] using h
      exact ⟨j,Nat.cast_pos.mp h0,(div_lt_iff₀' d|>.mp h1).le,
        sub_le_iff_le_add'.mp (div_lt_iff₀' (by positivity) |>.mp h2).le⟩))
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sub_le_norm_sub_add_norm_sub _ _ _)))
    (.add ((p.approx _ hz j sj (hj.mono And.left)).trans
      (scaleOk.rpow_le (hj.mono fun h => h.2.1))) ?_)
  simp only [← smul_sub, norm_smul]
  refine Budget.Bound.mul_left bz (.trans (.of_ev_eq (.of_forall (norm_sub_rev _ _))) ?_)
  exact ((e sj).trans <| ((bv.mul (c.gain_pow sj)).trans
    (.of_ev_eq (scaleOk.pos.mono fun h => (Real.rpow_add h _ _).symm))).trans
    (scaleOk.rpow_le (hj.mono fun h => h.2.2)))

end Reel

/-! ## Recovering no-cost jets -/

theorem rebate [Fact Scale.Ok]
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Hy (X → Y)} {x : Hy X} {k j : Hy ℕ} {a b c : Hy ℝ}
    (p : Hy ℝ) (hp : Ev (0 ≤ p)) (hk : Std YY k) (hj : Ev (j ≤ k))
    (h1 : Ev (b - k*p ≤ a)) (h2 : Ev (c ≤ b - j*p))
    (hf : ∀ y : Hy X, ‖y - x‖ ≺[Budget.level YY] 1 →
      Jet k 0 a f y ∧ ‖f y‖ ≲[sub] hh ^ b) :
    Jet j 0 c f x := by
  have h := jet_interp hk hp (fun y hy => (hf y hy.tiny).1)
    (fun y hy => (hf y hy.tiny).2) (by simpa using h1)
  refine (h.of_le hj).mono_each ?_
  filter_upwards [h2,hp] with _ h2 hp i hi
  simpa using h2.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hp) b)

namespace Reel
open SmoothBranching.Extensions

/-- Finite Wick formula to be used around a mark. -/
@[expose] def plate {n : ℕ} (F : Reel n) [UIdx] : Spool :=
  fun z => F.rubs z inkDepth

variable {n : Hy ℕ} {F G : Family (Reel n)} {z : Hy W} {L : Hy (W → ℝ)}
  {b B : Hy Spool} [Fact Scale.Ok]

@[expose,upar_def] def quality : Hy ℝ := 1.9955 * A

lemma Grain.plate (h : Grain F z 1 (giant 1413)) (hg : F.gain⁻¹ ≲[sub] 1) :
    Jet (giant 1410) 0 0 F.plate z := by
  apply Jet.of_zoom
  simp only [Real.rpow_zero]
  exact h.rubs hg (by upar)

lemma Fade.to_plate (p : Fade F L B) (e : Ev (L z = 1)) :
    ‖B z - F.plate z‖ ≲[sub] hh ^ quality := by
  refine Budget.Bound.trans (.of_ev_eq ?_)
    ((p.approx z (e.mono fun e => e ▸ one_ne_zero) inkDepth (by upar) (by upar)).trans
      (scaleOk.rpow_le (by unfold quality; upar)))
  filter_upwards [e] with _ e
  rw [e,one_smul,plate]

omit [Scale] [Fact Scale.Ok] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Spool.coeff_apply (b : Spool) (s : Multiset Arg) :
    b.coeff s = pds s.toList b mark := by
  have e (l : List Arg) : pds l (fun z => b (mark + z)) = fun z => pds l b (mark + z) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      funext z
      rw [pds_cons, pds_cons, ih]
      simp only [pd, fderiv_comp_add_left]
  simp only [Spool.coeff,e,add_zero]

omit [Fact Scale.Ok] in
lemma coeff_bound {a : Hy ℝ} (h : Jet inkDepth 0 a b mark)
    (s : Hy (Multiset Arg)) (hs : Ev (s.card ≤ inkDepth)) :
    ‖b.coeff s‖ ≲[sub] hh ^ a := by
  simp only [Spool.coeff_apply]
  simpa only [mul_zero,sub_zero] using h.val_pds (l := s.toList) (by simpa)
lemma Fade.to_coeff (p : Fade F L B)
    (h : ∀ z : Hy W, ‖z - mark‖ ≺[Budget.level YY] 1 →
      Ev (L z = 1) ∧ Jet (giant 1410) 0 0 b z ∧
        ‖F.plate z - b z‖ ≲[sub] hh ^ quality)
    (s : Hy (Multiset Arg)) (hs : Ev (s.card ≤ inkDepth)) :
    ‖B.coeff s - b.coeff s‖ ≲[sub] hh ^ (1.995 * (A:ℝ)) := by
  have d : Jet inkDepth 0 (1.995*A) (B - b) mark :=
    rebate (k := giant 1410) (a := 0) (b := quality) (giant 1300 : ℝ)⁻¹
      (by upar) (by upar) (by upar)
      (by unfold quality; upar) (by unfold quality; upar)
      (fun z hz => by
        obtain ⟨e,d,w⟩ := h z hz
        refine ⟨?_,.trans (.of_le (.of_forall (norm_nonneg _))
          (.of_forall (norm_sub_le_norm_sub_add_norm_sub _ _ _))) ((p.to_plate e).add w)⟩
        simp only [sub_eq_add_neg]
        exact (p.spool.sharp z).add d.neg)
  refine Budget.Bound.trans (.of_ev_eq ?_) (coeff_bound d s hs)
  have hsm : Ev (s.toList.length ≤ giant 1410) := by
    simp only [Multiset.length_toList]
    exact filter_all _ => (¡hs).trans (¡(show Ev (inkDepth ≤ giant 1410) by upar))
  have hmark := h mark (by simp only [sub_self,norm_zero]; ugrow [])
  filter_upwards [((p.spool.sharp mark).of_le hsm).cd,(hmark.2.1.of_le hsm).cd]
    with _ d e
  rw [Spool.coeff_apply,Spool.coeff_apply,Spool.coeff_apply,pds_sub d e]

/-! ## Reader polynomiality -/

omit [Scale] [Fact Scale.Ok] in
private lemma plate_linear [UIdx] {n : ℕ} (F : Reel n) (z : W)
    (s : ℝ) (w u v r : Wand)
    (e : ∀ i ≤ n, ∀ᶠ p in 𝓝 (focusP i (F.center z)),
      w z i p = s • (u z i p - v z i p) + r z i p)
    (hu : ContDiffAt ℝ (↑(2*inkDepth)) ((F.tint u).mosaic z) 0)
    (hv : ContDiffAt ℝ (↑(2*inkDepth)) ((F.tint v).mosaic z) 0)
    (hr : ContDiffAt ℝ (↑(2*inkDepth)) ((F.tint r).mosaic z) 0) :
    (F.tint w).plate z =
      s • ((F.tint u).plate z - (F.tint v).plate z) + (F.tint r).plate z := by
  unfold plate
  rw [rubs_tint F z Finset.univ ![s,-s,1] (by simp [Fin.sum_univ_succ]) w ![u,v,r]]
  · simp [Fin.sum_univ_succ, sub_eq_add_neg, add_assoc]
  · intro i hi
    simpa [Fin.sum_univ_succ, smul_sub, sub_eq_add_neg, add_assoc] using (e i hi)
  · intro i _
    fin_cases i
    · exact hu
    · exact hv
    · exact hr

omit [Fact Scale.Ok] in
lemma Grain.image_cd (h : Grain F z 1 (giant 1413)) :
    Ev (ContDiffAt ℝ (↑(2*inkDepth)) (F.mosaic z) 0) := by
  filter_upwards [h.mosaic.cd, show Ev (2*inkDepth ≤ giant 1413) by upar] with _ hc hd
  have hc' := ContDiffAt.comp (f := fun x => (0,x)) 0 hc
    (contDiffAt_const (c := (0:W)) |>.prodMk (contDiffAt_id (E := Y n)))
  simpa only [Function.comp_def, id, zoom_zero] using hc'.of_le (Nat.cast_le.mpr hd)

lemma tint_poly (r : Hy (Fld → Wand))
    (hg : F.gain⁻¹ ≲[sub] 1)
    (h : ∀ z : Hy W, ‖z - mark‖ ≺[Budget.level YY] 1 →
      ∀ m : Hy Fld, ReadCost 0 m → Grain (F.tint (r m)) z 1 (giant 1413))
    (ha : ∀ (u v : Hy Fld) (s : Hy ℝ), ReadCost 0 u → ReadCost 0 v → Lim s →
      ∀ z : Hy W, ‖z - mark‖ ≺[Budget.level YY] 1 →
      ∀ i : Hy ℕ, Ev (i ≤ n) →
      ∀ p : Hy Patch, Mic 1 (focusP i (F.center z)) p →
        Ev (r (s • u + v) z i p = s • (r u z i p - r 0 z i p) + r v z i p))
    (l : Hy (Multiset Arg)) (hl : Ev (l.card ≤ inkDepth)) :
    ReadPoly (fun m => (F.tint (r m)).plate.coeff l) := by
  apply ReadPoly.of_affine
  intro u v s hu hv hs
  let b : Hy (Fld → Spool) := fun m => (F.tint (r m)).plate
  have d (m : Hy Fld) (hm : ReadCost 0 m) :
      Ev (ContDiffAt ℝ l.toList.length (b m) mark) :=
    (((h mark (by simp only [sub_self,norm_zero]; ugrow []) m hm).plate hg).of_le <| by
      simp only [Multiset.length_toList]
      exact filter_all _ => (¡hl).trans (¡(show Ev (inkDepth ≤ giant 1410) by upar))).cd
  have e : Ev (b (s • u + v) =ᶠ[𝓝 mark] s • (b u - b 0) + b v) := by
    refine Mic.eventually (p := 0) (fun z hz => ?_)
    have w : Ev (∀ i ≤ n, ∀ᶠ p in 𝓝 (focusP i (F.center z)),
        r (s • u + v) z i p = s • (r u z i p - r 0 z i p) + r v z i p) :=
      ev_forall.mpr fun i => ev_imp.mpr fun hi =>
        Mic.eventually (ha u v s hu hv hs z hz.tiny i hi)
    exact filter_all _ => plate_linear _ _ _ _ _ _ _ ¡w
      (¡(h _ hz.tiny u hu).image_cd) (¡(h _ hz.tiny 0 ReadCost.zero).image_cd)
      (¡(h _ hz.tiny v hv).image_cd)
  filter_upwards [e,d u hu,d 0 ReadCost.zero,d v hv] with _ e du dz dv
  change (b _).coeff _ = _ • ((b u).coeff _ - (b 0).coeff _) + (b v).coeff _
  simp only [Spool.coeff_apply]
  rw [(e.pds _).self_of_nhds, pds_add (f := s • (b u - b 0)) ((du.sub dz).const_smul s) dv,
    pds_const_smul,pds_sub du dz]

end Reel

end

@[expose] section

open scoped Matrix Real Matrix.Norms.Elementwise FastInstances FastInstances.Normed
  FastInstances.Elementwise ContDiff Topology
open Ultra Ch MeasureTheory Finset

sb_fix_matrix

/-! ## Rolls

Now record the data feeding the `Reel`. We use two kinds:

* clean synthetic crossing: shelf life may be limited to some giant
  order, but the data include a ray term for encoding the reader's
  first-order effect;
* actual crossing: includes all the masks and has a price; expanded
  at arbitrarily high orders.
-/

/-- Normalized amplitudes at K. Already includes the K factor for the
impulse amplitude. -/
abbrev Cast := Bool → Args → Proc

structure Roll (n : ℕ) where
  N : Negative n
  center : W → Y n
  K : ℝ
  ask : ℝ
  δ : ℝ
  imp : Bool
  cut : V 3 → ℝ
  mask : ℕ → Args → ℝ
  cast : Cast
  flash : Cast
  deriving Inhabited

section
variable {n : ℕ}

def Negative.mix (N : Negative n) (z : W) (i : ℕ) (p : Patch) : Args :=
  (N.time z i, N.time z (i+1), N.snd z i p, p.k)

lemma Negative.mix_focus (N : Negative n) (z : W) (y : Y n) {i : ℕ} (h : i ≤ n) :
    N.mix z i (focusP i y) =
      (N.time z i, N.time z (i+1), N.x z y (i+1), y.k i) := by
  simp only [mix, snd_focus _ _ h, focusP_k]

/-- Per-slot Jacobian: full spatial volume change at the entrance. -/
def Negative.pull (N : Negative n) (z : W) (i : ℕ) (p : Patch) :=
  if i = 0 then N.src.xjac (z (.src 0)) (tx p.u (sp (pose z).1)) else 1

def Negative.timer (N : Negative n) (z : W) (i : ℕ) :=
  N.time z (i+1) - N.time z i

def sideJ (S : Band) (p : Args) :=
  S.J p.1 p.2.1 p.2.2.1 p.2.2.2

namespace Roll

variable (D : Roll n) (z : W)

def pulse (i : ℕ) := D.imp && i == 0

def p (i : ℕ) := focusP i (D.center z)

def atMix (i : ℕ) := D.N.mix z i (D.p z i)

def frost (i : ℕ) (x : Patch) :=
  let y := D.N.mix z i x
  D.cut y.2.2.1 * D.cut (D.N.fst z i x) * D.mask i y

def slot (A : Cast) (i : ℕ) (x : Patch) : Proc :=
  D.frost z i x • D.N.pull z i x • A (D.pulse i) (D.N.mix z i x)

def j (i : ℕ) := sideJ D.N.S (D.atMix z i)

def light (i : ℕ) := Real.log (D.j z i) + D.N.timer z i

def reel : Reel n where
  N := D.N
  K := D.K
  R := D.K ^ (-0.4 : ℝ)
  ask := D.ask
  δ := D.δ
  center := D.center
  light := D.light
  base := fun z => D.slot z D.cast
  ray := fun z => D.slot z D.flash

/-- Normalized slot at center with candidate leading symbol. -/
def leading (A : Cast) (i : ℕ) :=
  Real.exp (-D.light z i) • D.slot z A i (D.p z i)

/-- Leading coefficient candidate, before the small fringe phase. -/
def primary (A : Cast) :=
  D.reel.aura z • strand 0 (n+1) (D.leading z A)

lemma tile_zero (i : ℕ) : D.reel.tile z i 0 = D.leading z D.cast i := by
  rw [Reel.tile, Reel.shade_zero, Reel.atP_zero, Complex.coe_smul]; rfl

lemma tilt_zero (i : ℕ) : D.reel.tilt z i 0 = D.leading z D.flash i := by
  rw [Reel.tilt, Reel.shade_zero, Reel.atP_zero, Complex.coe_smul]; rfl

end Roll

/-- Normalization exponent when the charged price is
`K * h * h ^ (-c)` (times `K⁻¹` for an impulse). -/
def tariff (h c : ℝ) := (c - 1) * Real.log h - Real.log (2 * π)

namespace Scan

variable (S : Scan)

/-- Reel data of a fully masked scan, at given tariff and center. -/
def roll (m : Masks) (ask : ℝ) (C : W → Y n) : Roll n where
  N := S.negative n
  center := C
  K := S.K
  ask := ask
  δ := S.δ
  imp := S.imp
  cut := S.F.χ
  mask i := onScale S.K ((S.M * m) (S.G.lo + i))
  cast := aScale S.K S.F.a
  flash := 0

lemma slots_time (hn : S.G.hi = S.G.lo + n + 1) (z : W) (i : ℕ) :
    (S.slots z).time (S.G.lo + i) = (S.negative n).time z i := by
  simp only [slots,grid,Grid.ends_time,hn,add_assoc,Nat.add_left_cancel_iff,
    Negative.time,negative]
  simp

variable {S} {m : Masks} {ask : ℝ} {C : W → Y n}

open Micro

private lemma unpack (hn : S.G.hi = S.G.lo + n + 1)
    (hs : ∀ s t x k, S.F.S s t x (S.K • k) = S.K * S.F.S s t x k)
    (z : W) (y : Y n) {i : ℕ} (hi : i ≤ n) :
    let N := S.negative n
    (N.pull z i (focusP i y) * (if i = 0 ∧ S.imp then S.K else 1)) •
      S.rawSlot m z i (N.x z y (i+1)) (N.x z y i) (y.k i) =
    (S.K / (2*π)) ^ 3 • cis (S.K * N.slot z i y) •
      (S.roll m ask C).reel.raw z y i := by
  intro N
  have ep : (S.slots z).pulse S.imp (S.G.lo+i) = (S.imp && i == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [slots,grid,Grid.pulse]
  unfold rawSlot
  simp only [ep, add_assoc, slots_time S hn, Sym.wave, hs, dotProduct_smul]
  let D := S.roll m ask C
  change _ = _ • _ • D.slot z D.cast i _
  have hN : D.N = N := rfl
  rw [Roll.slot,Roll.frost,hN,N.mix_focus z y hi,N.fst_focus z hi]

  simp only [D,Roll.pulse,roll,aScale,onScale,Bool.and_eq_true,beq_iff_eq,
    and_comm, smul_eq_mul, ← mul_sub]
  exact aux ..
where
  aux (r w K t a b m : ℝ) (u : ℂ) (v : Proc) :
      (r*w) • K^3 • (a*b / t^3) • u • m • v =
      (K/t)^3 • u • (a*b*m) • r • w • v := by
    rw [smul_comm u m, smul_comm u (a*b*m), smul_comm u r, smul_comm u w]
    simp only [smul_smul,div_pow]
    congr 1
    ring

private lemma unwind (hn : S.G.hi = S.G.lo + n + 1)
    (hs : ∀ s t x k, S.F.S s t x (S.K • k) = S.K * S.F.S s t x k)
    (z : W) (y : Y n) :
    let N := S.negative n
    (if S.imp then S.K else 1) •
      S.src.xjac (z (.src 0)) (tx (y .u) (sp (pose z).1)) •
        strand 0 (n+1) (fun i =>
          S.rawSlot m z i (N.x z y (i+1)) (N.x z y i) (y.k i)) =
    ((S.K / (2*π)) ^ 3) ^ (n+1) •
      cis (S.K * ∑ i ∈ range (n+1), N.slot z i y) •
      strand 0 (n+1) ((S.roll m ask C).reel.raw z y) := by
  intro N
  have e := strand_congr (l := 0) (r := n+1)
    (fun i _ h => unpack (m := m) (ask := ask) (C := C) hn hs z y (Nat.lt_succ_iff.mp h))
  rw [strand_smul_zero,strand_smul_zero,strand_smul_zero] at e
  have eq : (∏ i ∈ range (n+1), (if i = 0 ∧ S.imp then S.K else 1)) =
      (if S.imp then S.K else 1) := by
    by_cases h : S.imp <;> simp [h]
  simp only [prod_mul_distrib,eq,prod_const,card_range, ← cis_sum, ← mul_sum,
    Negative.pull, focusP_u] at e
  rw [smul_comm, smul_smul]
  simp only [prod_ite_eq', mem_range, Nat.zero_lt_succ, ite_true] at e
  exact e

private lemma tariffs {K h : ℝ} (hp : 0 < h) (hk : 0 < K) (c : ℝ) (n : ℕ) :
    ((K*h) * h ^ (-c)) * (Real.exp (tariff h c) * SP.weight (Ix n) K)
      = ((K/(2*π)) ^ 3) ^ (n+1) := by
  rw [tariff, Real.exp_sub, Real.exp_log (by positivity), mul_comm (c-1),
    ← Real.rpow_def_of_pos hp, Real.rpow_sub hp, Real.rpow_one, Real.rpow_neg hp.le]
  have hr : 0 < h ^ c := by positivity
  rw [SP.weight, card_ix, show 6*n+4 = 2*(3*n+2) by omega, pow_mul,
    Real.sq_sqrt (by positivity), ← pow_mul, show 3*(n+1)=3*n+2+1 by omega, pow_succ _ (3*n+2)]
  field_simp

theorem shot_eq (hn : S.G.hi = S.G.lo + n + 1)
    (hs : ∀ s t x k, S.F.S s t x (S.K • k) = S.K * S.F.S s t x k)
    {h : ℝ} (hp : 0 < h) (hk : 0 < S.K) (c : ℝ)
    (hd : S.D = (S.K * h) * h ^ (-c) * (if S.imp then S.K⁻¹ else 1))
    (m : Masks) (C : W → Y n) (z : W) :
    S.D • cis (S.K * z .q * (z .v + S.δ)) •
        (S.roll m (tariff h c) C).reel.shot z = S.flatShot m z (C z) := by
  let k := if S.imp then S.K else 1
  apply smul_right_injective _ (show k ≠ 0 by unfold k; split <;> positivity)
  beta_reduce
  have hd' : k * S.D = (S.K * h) * h ^ (-c) := by
    rw [hd, mul_comm k, mul_assoc]
    simp only [k]; split <;> simp [hk.ne']
  rw [smul_smul, hd', Reel.shot, localShot,
    smul_comm (cis _), smul_smul]
  let F := (S.roll m (tariff h c) C).reel
  have tariff_eq : _ * (Real.exp F.ask * SP.weight (Ix n) F.K) = _ := tariffs hp hk c n
  rw [tariff_eq, flatShot, ← integral_smul, ← integral_smul, ← integral_smul]
  congr 1
  funext y
  have ea : S.K * z .q * (z .v + S.δ) +
      F.K * (F.N.phase z y - z .q * (z .v + F.δ)) =
      S.K * z .q * y .u + S.K * ∑ i ∈ range (n+1), (S.negative n).slot z i y := by
    change _ + S.K * (_ + (∑ i ∈ range (n+1), (S.negative n).slot z i y)
      - z .q * (z .v + S.δ)) = _
    ring
  dsimp only [k]
  rw [smul_smul (cis _), ← cis_add, ea]
  rw [smul_comm k (locator _), smul_comm k (cis _),
    (unwind (ask := tariff h c) (C := C) hn hs z y)]
  exact endgame ..
where
  endgame (r x y l : ℝ) (A : Proc) :
      r • cis (x+y) • l • A = l • cis x • r • cis y • A := by
    rw [smul_comm (cis _) l, smul_comm r l, smul_comm (cis x) r,
      smul_smul (cis _), cis_add]

end Scan
end

open Code Param

/-- Price exponent. -/
def charge [Built] [UIdx] (x : Node) := layout.gain volts x + 2 * ι

def PassPlan.roll [Built] [UIdx] (P : PassPlan) {n : ℕ} (S : Scan) (m : Masks)
    (C : W → Y n) : Roll n :=
  S.roll m (tariff P.h (charge P.node)) C

open Ch Cal Stab

section
variable [Device] [Built] [Bench] [Scope] [Stock] [Clock] [Annual]
  [Gait] [Graphite] [Master] [Drum] [MasterSym]
  [Scale] [Fact Scale.Ok]
  {P : Hy PassPlan} {S : Hy Scan} {n : Hy ℕ}
  {m : Hy Masks} {a : Hy ℝ} {L : Hy (W → ℝ)} {C : Family (W → Y n)}

theorem Exposed.transfer (h : Exposed P S) (w : Window S)
    (hn : Ev (S.G.hi = S.G.lo + n + 1))
    (l : Shutter a L)
    (hs : ∀ z : Hy W, Ev (z ∈ tsupport L) →
      Reel.Clear (P.roll S m C).reel z ∧ Reel.SetUp (P.roll S m C).reel z) :
    ∃ B, NegativePrint S C m L B ∧ Reel.Fade (P.roll S m C).reel L B := by
  obtain ⟨B,p⟩ := Reel.fade l fun z hz => (hs z hz).1
  refine ⟨B, ⟨p.spool,p.supp, ?_⟩, p⟩
  intro z
  let F : Family (Reel n) := (P.roll S m C).reel
  have v : ‖B z - L z • F.shot z‖ ≺[powb] 1 := by
    by_cases hz : Ev (L z ≠ 0)
    · have g := hs z (hz.mono fun hz => subset_tsupport _ hz)
      exact p.negligible l hz g.2 g.1
    · have e : Ev (‖B z - L z • F.shot z‖ = 0) := by
        filter_upwards [ev_not.mpr hz, p.supp] with _ hz supp
        simp [not_not.mp hz, supp z (not_not.mp hz)]
      ugrow [e]
  let c : Hy ℂ := Micro.cis (S.K * z .q * (z .v + S.δ))
  have e : Ev (‖S.D • c • B z - L z • S.flatShot m z (C z)‖ =
      ‖S.D‖ * ‖B z - L z • F.shot z‖) := by
    filter_upwards [hn,w.front,h.pos,h.band.pos,h.price] with _ hn hf hp hk hd
    rw [← Scan.shot_eq hn (by rw [hf]; exact fun _ _ _ _ => phase_smul hk)
      hp hk (charge P.node) hd]
    rw [smul_comm (L z) S.D, smul_comm (L z) c, ← smul_sub, ← smul_sub,
      norm_smul,norm_smul,Micro.norm_cis,one_mul]
    rfl
  unfold c at e
  ugrow [e,v,w.price]

end

end
end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
