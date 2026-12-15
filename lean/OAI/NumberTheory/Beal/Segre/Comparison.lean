module

public import OAI.NumberTheory.Beal.Segre.Laws
public import OAI.NumberTheory.Beal.Profile.Laws
public import OAI.NumberTheory.Beal.Degree.DegreeBound
import OAI.NumberTheory.Beal.Segre.Trial
import OAI.NumberTheory.Beal.Segre.Grid
import OAI.NumberTheory.Beal.ProbeCalculus.Partition

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile ScaledModel Degree Filter MeasureTheory Real
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (g : Angle) (n : ℕ) (D : Band) (t : ℝ)

/-- Rectangular output probe in the comparison. -/
@[expose] public def window : Probe Z.series g.all Z.R :=
  Z.view ⟨_,_,g.wide_le⟩ .id 0 (D.up 0 t)

/-- Square-root degree loss applied. -/
@[expose] public def mainTerm (n : ℕ) : ℝ := 2*n - √(2*(n:ℝ))

public lemma mainTerm_nonneg : 0 ≤ mainTerm n := by
  rcases n with _ | n
  · simp [mainTerm]
  · refine sub_nonneg.mpr ((sqrt_le_left (by positivity)).mpr ?_)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-! ## Gluing a condition (joint interpolation) across a cut -/

private lemma glue {ι : Type} {u : Ultrafilter ι} {L : Series u} {X : ι → Type}
    [∀ z, Finite (X z)] [∀ z, AddCommGroup (X z)] {A B : Sector}
    (h : B ≤ A)
    (C : Probe L A X → Prop) (mono : ∀ ⦃P Q⦄, P ≤ Q → C Q → C P)
    (sup : ∀ ⦃P Q⦄, C P → C Q → C (P ⊔ Q)) (P : Probe L A X)
    (pieces : ∀ I ≤ A, B = I ∨ B.Apart I → ∃ Q, C Q ∧ P.res I ≤ Q.res I) :
    C P := by
  suffices aux : ∀ I, B ≤ I → I ≤ A → ∃ Q, C Q ∧ P.res I ≤ Q.res I by
    obtain ⟨Q,hQ,hPQ⟩ := aux A h le_rfl
    exact mono (by simpa using hPQ) hQ
  intro I hI
  induction hI using Sector.subsector_induction with
  | self => exact fun _ => pieces B h (.inl rfl)
  | @split I J K' s hJ _ ih =>
    intro hi
    obtain ⟨Q,hQ,hPQ⟩ := ih (s.left_le.trans hi)
    obtain ⟨R,hR,hPR⟩ := pieces K' (s.right_le.trans hi) (.inr (s.apart.mono hJ le_rfl))
    refine ⟨Q ⊔ R, sup hQ hR, ?_⟩
    have hj : (P.res I).res J ≤ ((Q ⊔ R).res I).res J := by
      rw [Probe.res_res _ hi s.left_le, Probe.res_res _ hi s.left_le]
      exact hPQ.trans (Probe.res_mono (s.left_le.trans hi) le_sup_left)
    have hk : (P.res I).res K' ≤ ((Q ⊔ R).res I).res K' := by
      rw [Probe.res_res _ hi s.right_le, Probe.res_res _ hi s.right_le]
      exact hPR.trans (Probe.res_mono (s.right_le.trans hi) le_sup_right)
    rcases s with s | s
    · exact (Probe.le_split s).mpr ⟨hj,hk⟩
    · exact (Probe.le_split s).mpr ⟨hk,hj⟩

/-! ## Joint trial interpolation -/

variable [Z.WindowLaws]

private lemma half_mem : (1/2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num

namespace Mesh

private lemma fresh_interp (M : Mesh) :
    Read.Interp (1/2) ⊥ (fresh Z g n M.G2) (fresh Z g n M.G) := by
  rw [← inputs_tap_zero g n]
  unfold fresh inputs
  refine Read.interp_finset_sup fun i _ => ?_
  simpa only [win_const, up_zero] using!
    (Z.interp_win (S := .id) (.const 0) M.radial_G2 M.radial_G half_mem
      (fun _ _ => by unfold G2; exact le_of_eq (by ring)) (typed_input i))

variable {g D t} {M : Mesh}

/-- On each piece, use the target window as applicable (given by profile `w`),
then fill in the complementary endpoint using the residual-output profile. -/
private lemma piece (h : M.Fits g D t) {I} (hi : I ≤ g.all)
    {w : ℝ → ℝ} (hw : Radial 0 w)
    (ok : ∀ z ∈ I, z ∈ Set.Ioo g.wide.lo g.wide.hi → ∀ r ∈ D, t ≤ w r)
    (useWindow : Z.view ⟨_,_,hi⟩ .id 0 w ≤ window Z g D t) :
    Read.Interp (1/2) (outputs g n (window Z g D t)) (fresh Z g n M.G2)
      (outputs g n (Z.view ⟨_,_,hi⟩ .id 0 M.F)) := by
  let res := Z.view ⟨_,_,hi⟩ .id 0 (M.residual w)
  have hr := M.radial_residual hw
  have supply : outputs g n res ≤ fresh Z g n M.G2 :=
    outputs_le_inputs _ fun _ _ _ =>
      has_view_mul M.radial_G2 M.radial_G2 hr g.left_le g.right_le (h.energy I hw ok)
  refine Read.Interp.mono ?_ (outputs_le useWindow) supply le_rfl
  unfold outputs res
  exact Read.interp_finset_sup fun k _ =>
    interp_view hw hr M.radial_F half_mem (fun _ _ => M.residual_mid ..) (typed_output k)

private lemma trial_interp (h : M.Fits g D t) :
    Read.Interp (1/2) (outputs g n (window Z g D t)) (fresh Z g n M.G2) (M.trial Z g n) := by
  let C (P : Probe Z.series g.all Z.R) :=
    Read.Interp (1/2) (outputs g n (window Z g D t)) (fresh Z g n M.G2) (outputs g n P)
  suffices ho : C (Z.win g.all .id 0 M.F) by
    simpa only [bot_sup_eq, sup_idem, trial] using (fresh_interp Z g n M).sup ho
  refine glue g.wide_le C (fun _ _ he hq => hq.mono le_rfl le_rfl (outputs_le he)) ?_ _ ?_
  · unfold C
    intro P Q hp hq
    rw [outputs_sup]
    simpa only [sup_idem] using hp.sup hq
  intro I hi hi'
  refine ⟨Z.view ⟨_,_,hi⟩ .id 0 M.F, ?_, ?_⟩
  · have hw := (D.window_up 0 t).toRadial
    rcases hi' with rfl | ha
    · refine piece Z n h hi hw ?_ le_rfl
      intro _ _ _ _ hr
      rw [D.up_of_mem _ _ hr]
      exact le_max_right ..
    · refine piece Z n h hi (.const 0) ?_ ?_
      · intro z hz hzw
        rcases ha with ha | ha
        · exact False.elim (hzw.2.not_ge (ha.trans hz.1))
        · exact False.elim (hzw.1.not_ge (hz.2.trans ha))
      · rw [view_const]
        exact Z.tap_le_view (c := ⟨_,_,g.wide_le⟩) (S := .id) hw
  · exact (win_res M.radial_F hi).le.trans (view_res (c := ⟨_,_,hi⟩)).ge

private lemma fresh_cost (g : Angle) {f : ℝ → ℝ} (hf : Radial 0 f) :
    (fresh Z g n f).cost =
      ∑ i : Bool × Fin n, (Z.win (g.side i.1) .id 0 f).cap (up 0) := by
  rw [fresh, inputs_cost, up_zero]
  exact Finset.sum_congr rfl fun _ _ => Probe.defect_of_ge (Z.tap_le_win_zero (S := .id) hf)

private lemma fresh_double (g : Angle) (M : Mesh) :
    (fresh Z g n M.G2).cost = (2:ℝ) • (fresh Z g n M.G).cost := by
  rw [fresh_cost _ _ _ M.radial_G2, fresh_cost _ _ _ M.radial_G, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [win_cap_μ M.radial_G2, win_cap_μ M.radial_G]
  simp_rw [sub_zero, G2, integral_const_mul]
  exact Asymptotic.mk_const_mul 2 _

private lemma compare [Bose] [SegreTheory] (h : M.Fits g D t) :
    Asymptotic.const Z.U (mainTerm n * (g.ω * M.gain)) ≤
      (outputs g n (window Z g D t)).cost := by
  have hu := (trial_interp Z n h).cost half_mem
  rw [fresh_double, smul_smul, show (1/2:ℝ)*2=1 by norm_num, one_smul, ← sub_le_iff_le_add] at hu
  have hb := smul_le_smul_of_nonneg_left ((M.trial_lower Z g n).trans hu) (zero_le_two (α := ℝ))
  rw [smul_smul, show (2:ℝ)*(1 - 1/2)=1 by norm_num, one_smul,
    ← map_smul, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (by norm_num)] at hb
  exact hb

end Mesh

public lemma compare [Bose] [SegreTheory] (ht : 0 ≤ t) :
    Asymptotic.const Z.U (mainTerm n * (g.ω * (D.len * t))) ≤
      (outputs g n (window Z g D t)).cost := by
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  let f (b) := mainTerm n * (g.ω * b)
  have hc : ContinuousAt f (D.len * t) :=
    continuousAt_const.mul (continuousAt_const.mul continuousAt_id)
  obtain ⟨b,hb,hf⟩ := (eventually_mem_nhdsWithin.and
    ((hc.continuousWithinAt (s := Set.Iio (D.len * t))).eventually
      (lt_mem_nhds (sub_lt_self _ hε)))).exists
  obtain ⟨M,hfit,hg⟩ := Mesh.exists_gain_gt g D ht hb
  have hm : f b ≤ f M.gain := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hg.le g.omega_pos.le) (mainTerm_nonneg n)
  rw [← sub_le_iff_le_add, ← map_sub]
  exact (Asymptotic.const_le.mpr ((le_of_lt hf).trans hm)).trans (Mesh.compare Z n hfit)

end OAI.NumberTheory.Beal.Segre
