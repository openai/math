module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Dossier

/-!
# Recognizing the beacon and anchoring translation (Paper IV)

Assume in one window that we have recovered the incident regular jet
up to the gauge applied to the ideal narrowly-resized pulse; the error
is weak (bump tests).

The gauge extracted by the beacon then agrees with the putative one
up to very small error. For translation this only addresses a single
mean (the `mark`); the full translation will be addressed using
the anchored normalization.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace StableCascade.BeaconRegistration
open Analysis.AsymptoticField StableCascade FrameRegistration SensingAperture TwoRegionControl VJet
open Set
open scoped FastNormed FastVector FastRealJet FastCol FastMatrix FastVJet
open scoped Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

section Recognize

open RotatingShear Beacon Hyper

/-! ## Localizing to the beacon -/

abbrev beacon := uIcc (0.11 : 𝓡) 0.12

lemma beacon_closed : beacon = Icc 0.11 0.12 := uIcc_of_le (by norm_num)

lemma col_box {a b : Tm} {x y} (ha : a.ProjectsTo x) (hb : b.ProjectsTo y) :
    Icc a b ⊆ colRange (Icc x y) := by
  intro t ht
  have hm := ha.moderate.of_mem_uIcc hb.moderate (Icc_subset_uIcc ht)
  exact ⟨hm, ha.le hm.represents ht.1, hm.represents.le hb ht.2⟩

variable [p : Params] [FarApart] {s : Stops} {i : Bool}

lemma beacon_core : beacon ⊆ (win s i).core := by
  rw [beacon_closed]
  exact (Icc_subset_Icc (by norm_num) (by norm_num)).trans (SensingAperture.core s i)

lemma beacon_span : beacon ⊆ (win s i).span := fun _ ht => (beacon_core ht).1

private lemma beacon_bump {φ : 𝓡 → 𝓡} (hr : Regular φ)
    (hj : ∀ t, JetBound {v | ‖v‖ ≤ 1} φ t 1)
    (hoff : EqOn φ 0 (Ioo 0.11 0.12)ᶜ) :
    Bump (win s i) φ 1 :=
  ⟨⟨hr, fun t _ => (hj t).mono_set dirs_unit⟩,
   fun _ ht => hoff <| fun h => ht <| beacon_core <| beacon_closed.symm ▸ Ioo_subset_Icc_self h⟩

lemma hear_beacon {X : Type} {E : ℕ → Type} [Model X E] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]
    {f : Tm → X} (hf : Channel (win s i).span f)
    {φ : 𝓡 → 𝓡} (hb : Bump (win s i) φ 1) (hoff : EqOn φ 0 (Ioo 0.11 0.12)ᶜ) :
    hear (win s i) φ f = fold 0.11 0.12 (fun t => φ t.col • f t) := by
  apply restrict_fold (show start ≤ 0.11 by norm_num [start]) (by norm_num)
    ((show (0.12 : 𝓡) ≤ 0.143 by norm_num).trans (s.le_stop i)) ((Channel.curve hb.ni).smul hf)
  exact fun _ _ h => by rw [hoff h, Pi.zero_apply, zero_smul]

variable [Beacon]

section
variable [Price]

omit [FarApart] in
lemma lobe_open : EqOn lobe 0 (Ioo 0.11 0.12)ᶜ := by
  rw [← interior_Icc, ← closure_compl]
  exact Price.lobe_off.closure (continuousOn_univ.mp Price.lobe_regular.continuousOn) continuous_const

lemma lobe_bump (s i) : Bump (win s i) lobe 1 :=
  beacon_bump Price.lobe_regular Price.lobe_small lobe_open

lemma lobe_mass (s i) : intervalIntegral (win s i).a (win s i).b lobe = 1 := by
  have hb := lobe_bump s i
  have h := hear_beacon (Channel.const (1 : 𝓡)) hb lobe_open
  simp only [hear, smul_eq_mul, mul_one, fold_curve hb.ni] at h
  exact h.trans Price.lobe_intervalIntegral

end

/-! ## Beacon coefficients from weak recovery -/

variable [NominalLaunch.Main] [BufferedCylinder.Signal]

/-- Incident minus putative ideal image (`c` the putative gauge). -/
@[expose] def residual (r : Dossier) (c : Compass) (t : Tm) :=
  resize (r.k t) -
    image c.θ (c.T t.col) (c.T' t.col) t.col (thin t.col) (thin' t.col)

/-- Weak recovery modulo `c`. This should imply (`Match.stabilize`)
weak recovery for the *actual* registration. -/
structure Match (r : Dossier) (c : Compass) (i : Bool) : Prop extends c.Fair r.s where
  weak : Soft (win r.s i) (residual r c) (fine i 0.975)

variable [NominalLaunch.Insignia] [NominalLaunch.Embossed] [BufferedCylinder.SignalOK]

omit [Beacon] [FarApart] in
private lemma song_match {t : 𝓡} (ht : t ∈ Icc 0.11 0.12) :
    thin t = song t ∧ thin' t = song' t := by
  have h : thin =ᶠ[𝓝 t] song := by
    have n : Icc tTurn 0.13 ∈ 𝓝 t :=
      Icc_mem_nhds (lt_of_lt_of_le (by norm_num [tTurn]) ht.1) (ht.2.trans_lt (by norm_num))
    exact Filter.mem_of_superset n fun _ hu => congrArg nick (NominalLaunch.ideal_eq_insignia hu)
  exact ⟨h.eq_of_nhds, dirDerivWithin_congr_near h _⟩

namespace Match

variable {r : Dossier} {c : Compass} (m : Match r c i)
include m

omit [Beacon] in
private lemma mismatch : mismatch r.k c.θ c.T c.T' (fine i 0.975) := by
  intro φ hr hj hoff f e
  have hb : Bump (win r.s i) φ 1 := beacon_bump hr hj hoff
  have h := m.weak.test hb
  rw [hear_beacon m.weak.channel hb hoff, fold_eq (h := f) _] at h
  · exact h
  intro t ht
  rw [show uIcc (0.11 : 𝓡) 0.12 = _ from beacon_closed] at ht
  dsimp
  rw [residual, (song_match ht.2).1, (song_match ht.2).2, e _ ht]

variable [Trill]

lemma shape_error : ‖r.θ - marked c.θ c.T‖ ≤ fine i 0.974 :=
  (Trill.stable _ _ m.reg m.reg' m.mismatch).trans (by trop [room_below i])

end Match

@[expose] def deviation (r : Dossier) (c : Compass) : Θ :=
  r.θ - marked c.θ c.T

variable [Registry]

/-- Discrepancy in translation: registered minus putative. -/
@[expose] def gap (r : Dossier) (c : Compass) (t : Tm) :=
  Registry.T r.k t - c.T t.col

@[expose] def gap' (r : Dossier) (c : Compass) (t : Tm) :=
  Registry.T' r.k t - c.T' t.col

section
omit [NominalLaunch.Insignia] [NominalLaunch.Embossed] [BufferedCylinder.SignalOK]
  [NominalLaunch.Main] [BufferedCylinder.Signal] [FarApart]
variable (r : Dossier) (c : Compass)

omit [Registry] in
lemma dev_q (t) : (deviation r c).q t = r.θ.q t - c.q t := by
  simp only [deviation, Compass.q, Θ.q, Θ.lam, Θ.beta, Prod.fst_sub, Prod.snd_sub, marked]
  ring

omit [Registry] in
lemma dev_rate : (2 * (deviation r c).lam) = 2 * r.θ.lam - c.rate := mul_sub ..

lemma dev_frame (t ρ) :
    atRadius ρ (r.helm t) - atRadius ρ (c.frame t.col) - pureShift ρ (gap r c t) =
      poseOf (deviation r c) 0 := by
  simp [atRadius_apply, pureShift_apply, deviation, Dossier.helm, Compass.frame, poseOf, marked,
    Θ.ell, Θ.lam, Θ.sigma, Θ.spin, gap, sub_add_sub_comm, smul_sub]

end

namespace Match

variable [Trill] {r : Dossier} {c : Compass} (m : Match r c i)
include m

omit [Registry] in
lemma q_error {t} (ht : t ∈ (win r.s i).span) :
    ‖r.θ.q t - c.q t‖ ≤ fine i 0.974 := by
  rw [← dev_q]
  unfold Θ.q
  trop [time_cost ht, show ‖deviation r c‖ ≤ _ from m.shape_error]

omit [Registry] in
lemma rate_error : ‖2 * r.θ.lam - c.rate‖ ≤ fine i 0.974 := by
  rw [← dev_rate]
  trop [show ‖deviation r c‖ ≤ _ from m.shape_error]

lemma frame_error (t ρ) :
    ‖atRadius ρ (r.helm t) - atRadius ρ (c.frame t.col) - pureShift ρ (gap r c t)‖ ≤
      fine i 0.974 := by
  rw [dev_frame]
  unfold poseOf Θ.ell
  trop [show ‖deviation r c‖ ≤ _ from m.shape_error]

end Match

/-! ## Comparing translation means -/

variable [Score] [FrameRegistration.Anchor] [Registry.Law] [Price] [Trill]
variable [HarmCol] [HarmColShift] [Anchor.Afford] [Tone]

omit [Registry] [Registry.Law] [Price] in
lemma mild : Registry.Mild ((stepFee 1005)⁻¹) := by
  intro t ht
  have hh : t ∈ colRange (Icc 0.102 0.12) :=
    col_box (projectsTo_ofScientific ..) (projectsTo_ofScientific ..) (Ico_subset_Icc_self ht)
  have hr : t ∈ colRange Anchor.dawn :=
    colRange_sub (Icc_subset_Icc_right (by norm_num)) hh
  have he : t.col ∈ Icc tTurn 0.13 :=
    Icc_subset_Icc (by norm_num [tTurn]) (by norm_num) hh.2
  rw [Anchor.Afford.dark hh.2]
  have h := narrow_error (Score.H t) (NominalLaunch.ideal t.col)
    (x := 0) (by rw [norm_zero]; exact norm_nonneg _)
  have small := h.trans (Tone.tone _ hr)
  rw [NominalLaunch.ideal_eq_insignia he, Trill.dark, sub_zero] at small
  exact small

/-- The **mark** is close to the beacon mean of both translations:
for the putative translation by definition of `marked`, for the
registered translation by registration law in mild weather. Hence
the translation discrepancy has tiny beacon mean. -/
lemma Match.mean [Tests.Cuts] [Capacity] [Scheme] {r : Dossier} (sound : r.Sound)
    {c : Compass} (m : Match r c i)
    {v} (hv : Channel (win r.s i).span v) (e : EqOn v (gap r c) (colRange beacon)) :
    ‖hear (win r.s i) lobe v‖ ≤ fine i 0.974 := by
  obtain ⟨b, tr, ni, hm⟩ := Registry.Law.T_mean r.k
  have nb := ni.mono (show beacon ⊆ strip by
    rw [beacon_closed]
    exact Icc_subset_Icc (by norm_num)
      (le_trans (by norm_num) Age.C.good.one_lt_last.le))
  let l := fun t => lobe t • b t
  let g := fun t => lobe t • c.T t
  have nl : NearlyInternalOn l beacon := Price.lobe_regular.ni.onSet.smul nb
  have ng : NearlyInternalOn g beacon :=
    (Price.lobe_regular.ni.smul m.reg.ni).onSet
  have ee : hear (win r.s i) lobe v = intervalIntegral 0.11 0.12 l -
    intervalIntegral 0.11 0.12 g := by
    rw [hear_beacon hv (lobe_bump _ _) lobe_open, ← intervalIntegral_sub nl ng,
        ← fold_curve (nl.sub ng)]
    symm
    apply (Channel.curve (nl.sub ng)).fold_congr
    intro t ht
    dsimp [l, g]
    rw [e ht, gap, tr _ (span_stamp (colRange_sub (beacon_span (s := r.s) (i := i)) ht)), smul_sub]
  rw [ee, ← sub_add_sub_cancel _ r.θ.mark]
  apply um_add
  · exact (hm _ mild).trans (by trop [sound.k, room_above i])
  · change ‖(r.θ - marked c.θ c.T).mark‖ ≤ _
    trop [m.shape_error]

end Recognize

/-!
## Translational ambiguity

`y` is the registered incident variation (actual nominal and actual
mechanism; in particular anchored). What is observed is closeness
to a gauge with the *ideal* nominal and with translation not yet
determined. After recognizing the beacon and comparing, this says
that

* `y` is weakly small *modulo* a translational variation; and
* hence this variation is weakly small at the anchor.

Use the latter to solve for the translation via the cheap fundamental
matrix, weakly.
-/

private def applyMat : AsymptoticMatrix3 →L[𝓡] AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  Matrix.toLin'.toLinearMap.mkContinuous₂ 1
    (fun A x => by rw [one_mul]; exact norm_mulVec_le A x)

private lemma toFrame {W : RotatingShear.Window} {f m} (h : Soft W f m)
    {F : 𝓡 → AsymptoticMatrix3} (r : Regular F)
    {n} (j : ∀ t ∈ W.span, JetBound W.dirs F t n) :
    Soft W (fun t => F t.col *ᵥ f t) (n * m) := by
  refine h.operator (fun t => applyMat (F t)) (fun v => r.mulVec (.const v)) ?_
  intro v hv t ht
  simpa only [mul_one] using! (j t ht).mulVec (.const_of hv)

private lemma inv_flow {F G : 𝓡 → AsymptoticMatrix3} (rf : Regular F) (rg : Regular G)
    (e : ∀ t, F t * G t = 1) {t A} (h : RotatingShear.dt F t = A * F t) :
    RotatingShear.dt G t = -(G t * A) := by
  have a : HasRegularDerivAlongAt t 1 F (A * F t) := ⟨rf.regAt Filter.univ_mem, h⟩
  have b : HasRegularDerivAlongAt t 1 G (RotatingShear.dt G t) := ⟨rg.regAt Filter.univ_mem, rfl⟩
  have k := (a.matMul b).eqn
  rw [funext e, (HasRegularDerivAlongAt.const _).eqn, mul_assoc, e, mul_one] at k
  have g := congrArg (G t * ·) k.symm
  rw [mul_add, ← mul_assoc (G t) (F t), mul_eq_one_comm.mp (e _), one_mul, mul_zero] at g
  exact eq_neg_of_add_eq_zero_right g

open Hyper Score Registry
variable [p : Params] [FarApart]

omit [FarApart] in
lemma resize_const [HarmCol] [HarmColShift] [HarmColRecovery] (v) :
    resize (cconstant _ v) = cconstant _ v := by
  apply ceval_injective
  funext x
  rw [resize, ceval_cscale, ceval_cconstant, ceval_cconstant]

lemma resize_gen [HarmGauge] (a b v j) :
    resize (cgen (a, b, Rc⁻¹ • v) j) = cgen (a, b, rm⁻¹ • v) (resize j) := by
  have e : Rc⁻¹ • v = (rm / Rc) • rm⁻¹ • v := by
    rw [smul_smul, div_eq_mul_inv, mul_comm rm, mul_assoc, mul_inv_cancel₀ (by tfast), mul_one]
  simp only [resize, e, cscale_cgen]

variable [Beacon] [Registry] [Score] [FrameRegistration.Anchor]
variable [NominalLaunch.Main] [BufferedCylinder.Signal]

/-- Image of the translational discrepancy. -/
@[expose] def shift (r : Dossier) (c : Compass) (t : Tm) :=
  cgen (pureShift rm (gap r c t)) (thin t.col) + cconstant _ (gap' r c t)

@[expose] def along (t) := jacobianWithin univ (ceval (NominalLaunch.ideal t)) (Anchor.p t)

/-- Registration in narrow units. -/
@[expose] def stabilized (r : Dossier) : Fields := resizeH (y r.k)

variable {r : Dossier} {c : Compass} {i : Bool}

lemma gap_primitive [Law] (m : Match r c i) :
    Primitive (win r.s i).span (gap r c) (gap' r c) :=
  (Primitive.of_mcad ((Law.T_prim _).mono span_stamp)).sub (Primitive.of_regular m.reg)

variable [HarmColShift] [HarmGauge]

omit [Beacon] [Score] in
lemma eval_shift [HarmCol] (t) :
    ceval (shift r c t) (rm⁻¹ • Anchor.p t.col) =
      gap' r c t - along t.col *ᵥ gap r c t := by
  have e : ceval (NominalLaunch.ideal t.col) = fun x => ceval (thin t.col) (rm⁻¹ • x) :=
    funext fun _ => (eval_nick _ _).symm
  rw [along, e, jacobianWithin_comp_smul, Matrix.smul_mulVec, ← Matrix.mulVec_smul,
      shift, ceval_add, ceval_cconstant, pureShift_apply, ceval_cgen]
  simp [sub_eq_add_neg, add_comm]

/-- Like `stabilized` (actual registration), but evaluating
the gauge image on the ideal pulse. -/
@[expose] def projected (r : Dossier) (t : Tm) :=
  resize (r.k t) - image r.θ (T r.k t) (T' r.k t) t.col (thin t.col) (thin' t.col)

variable [HarmCol] [HarmColRecovery] [Tone] [Law]
variable [Capacity] [Scheme] [Tests.Cuts] [Tethered] [Beacon.Price]

lemma stabilized_error (hr : r.Sound) {t} (ht : t ∈ colRange (win r.s i).span) :
    ‖stabilized r t - projected r t‖ ≤ fine i 1 := by
  let j := resize (H t) - thin t.col
  let k := resize (H' t) - thin' t.col
  have e : stabilized r t - projected r t =
      r.θ.q t.col • k + (2 * r.θ.lam) • j -
      cgen (r.θ.ell, r.θ.spin, rm⁻¹ • T r.k t) j := by
    simp only [stabilized, resizeH_apply, Law.y_spec _ t (span_stamp ht), j, k, projected, image,
      Dossier.θ, map_add, map_sub, map_smul, resize_const, resize_gen, smul_sub]
    abel
  have hj : ‖j‖ ≤ _ := Tone.tone _ (colRange_sub span_read ht)
  have hk : ‖k‖ ≤ _ := Tethered.fine' _ _ _ ht
  rw [e]
  unfold Θ.q Θ.ell
  trop [hr.shape, hj, hk, time_cost ht.2, hr.translation ht, norm_cgen (p.K 1070), room_above i]

namespace Match

variable [NominalLaunch.Insignia] [NominalLaunch.Embossed]
  [BufferedCylinder.SignalOK] [Trill] [Anchor.Foreshadow]
variable (m : Match r c i)
include m

omit [Score] [Capacity] [Scheme] [HarmCol] [HarmColRecovery] [Tone] [Law]
  [Tests.Cuts] [Tethered] [Beacon.Price] [HarmGauge] in
lemma compare {t : Tm} (ht : t.col ∈ (win r.s i).span) :
    ‖projected r t + shift r c t - residual r c t‖ ≤ fine i 0.973 := by
  have e : projected r t + shift r c t - residual r c t =
      (r.θ.q t.col - c.q t.col) • thin' t.col +
      (2 * r.θ.lam - c.rate) • thin t.col -
      cgen (atRadius rm (r.helm t) - atRadius rm (c.frame t.col) - pureShift rm (gap r c t))
        (thin t.col) := by
    simp only [projected, image, residual, shift, gap', sub_smul, map_sub, sub_apply,
      atRadius_apply, Dossier.helm, Compass.frame, poseOf]
    abel
  rw [e]
  trop [m.q_error ht, m.rate_error, m.frame_error t rm, (thin_jet t.col).norm,
    (thin'_jet t.col).norm, norm_cgen (p.K 1070), room_below i]

/-- Corrected recovery up to translation: `stabilized + shift`
is weakly small, since it is close to `projected + shift`, which
is close to `residual`. -/
lemma approximate (hr : r.Sound) :
    Soft (win r.s i) (fun t => stabilized r t + shift r c t) (fine i 0.973) := by
  have d := gap_primitive m
  apply m.weak.transfer (by trop [room_below i])
  · exact (channel _).add
      (((d.position.clm (pureShift rm)).bilinear cgen
        (Channel.curve thin_regular.ni.onSet)).add (d.rate.clm (cconstant _)))
  intro t ht
  rw [← sub_add_sub_cancel _ (projected r t + shift r c t), add_sub_add_right_eq_sub]
  exact um_add ((stabilized_error hr ht).trans (by trop [room_below i])) (m.compare ht.2)

variable [Anchor.Afford]

/-- By evaluating the weak relation at the anchor (a cheap
profile), the `stabilized` term drops out exactly; so we get an ODE
with weak error for the translation discrepancy. -/
lemma ode (hr : r.Sound) :
    Soft (win r.s i) (fun t => gap' r c t - along t.col *ᵥ gap r c t) (fine i 0.973) := by
  let x := fun t => rm⁻¹ • Anchor.low t
  have j (t) : JetBound (win r.s i).dirs x t 1 :=
    (((JetBound.const _).smul (Anchor.Afford.jet t)).mono (by trop [])).mono_set dirs_cheap
  have h := (m.approximate hr).operator (n := 1) (fun t => cevalL (x t))
    (fun v => NearlyInternal.RegOn.ceval (RegularOn.const v)
      ((RegularOn.const rm⁻¹).smul Anchor.Afford.reg))
    (fun v hv t _ => NearlyInternal.CJet.ceval (JetBound.const_of hv) (j t))
  rw [one_mul] at h
  apply h.congr
  intro t ht
  dsimp only [x, stabilized]
  rw [resizeH_apply, ← Anchor.Afford.agrees (span_read ht.2), cevalL_apply, ceval_add, eval_shift,
    eval_resize, Law.y_anchor _ t (span_stamp ht), zero_add]

/-- Variation of parameters. After multiplying by inverse
fundamental matrix the derivative is weakly small. For the
integration constant use the beacon mean: on the beacon, the
propagator is the identity (ideal nominal gradient at the anchor
is zero) and we have `Match.mean`. -/
lemma position_error (hr : r.Sound) : Soft (win r.s i) (gap r c) (fine i 0.97) := by
  obtain ⟨F, G, rf, rg, jf, jg, e, park, d⟩ := Anchor.Foreshadow.shadow
  have back {t} (ht : t ∈ (win r.s i).span) : RotatingShear.dt G t = -(G t * along t) :=
    inv_flow rf rg e (d t (span_read ht))
  have pg : Primitive (win r.s i).span (fun t => G t.col) (fun t => RotatingShear.dt G t.col) :=
    Primitive.of_regular rg
  let v := fun t : Tm => G t.col *ᵥ gap r c t
  let w := fun t : Tm => RotatingShear.dt G t.col *ᵥ gap r c t + G t.col *ᵥ gap' r c t
  have prim : Primitive (win r.s i).span v w :=
    pg.bilinear (gap_primitive m) ordConnected_uIcc applyMat
  have deriv : Soft (win r.s i) w (fine i 0.972) := by
    have h := toFrame (m.ode hr) rg (fun t _ => (jg t).mono_set dirs_cheap)
    apply (h.mono (by trop [room_below i])).congr
    intro t ht
    dsimp only [w]
    rw [back ht.2, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.neg_mulVec]
    abel
  have h : Soft (win r.s i) v (fine i 0.972) := by
    apply deriv.integrate prim (lobe_bump _ _) (lobe_mass _ _)
    refine (m.mean hr prim.position ?_).trans (by trop [room_below i])
    intro t ht
    have hsub : beacon ⊆ Icc 0.102 0.12 := by
      rw [beacon_closed]
      exact Icc_subset_Icc_left (by norm_num)
    have k := e t.col
    rw [park (hsub ht.2), one_mul] at k
    dsimp only [v]
    rw [k, Matrix.one_mulVec]
  have k := toFrame h rf (fun t _ => (jf t).mono_set dirs_cheap)
  apply (k.mono (by trop [room_below i])).congr
  intro t _
  dsimp only [v]
  rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]

/-- The correction `shift` is now weakly small; remove it. -/
lemma stabilize (hr : r.Sound) : Soft (win r.s i) (stabilized r) (fine i 0.94) := by
  have t := m.position_error hr
  have v := (t.diff (gap_primitive m)).clm (cconstant (p.K 1070))
  have g := (t.clm (pureShift rm)).bilinear cgen thin_regular
    (fun x _ => (thin_jet x).mono_set dirs_cheap)
  have h : Soft (win r.s i) (shift r c) (fine i 0.969) :=
    (g.add v).mono (by
      trop [rate_cost r.s i, show 0 ≤ (win r.s i).rate from Real.exp_nonneg _, room_below i,
        norm_cconstant (p.K 1070), norm_cgen (p.K 1070)])
  have k := ((m.approximate hr).sub h)
  simp only [add_sub_cancel_right] at k
  exact k.mono (by trop [room_below i])

end Match

open ShellMeasurement

variable [NominalLaunch.Insignia] [NominalLaunch.Embossed]
  [BufferedCylinder.SignalOK] [Trill] [Anchor.Afford] [Anchor.Foreshadow]

lemma recovered (hr : r.Sound) (match_all : ∀ i, Match r c i)
    (probe : Muffled r.s r.w) : Recovered r.k r.w := by
  refine ⟨r.s, hr.covers, probe, fun i => (match_all i).stabilize hr, ?_⟩
  refine MCad.norm_le_iff.mpr (fun t => ?_)
  rw [resizeH_apply]
  trop [hr.k, Law.y_norm, MCad.norm_apply_le (y r.k) t, norm_resize_le_one]

end StableCascade.BeaconRegistration

end

end OAI.MathematicalPhysics.NavierStokes
