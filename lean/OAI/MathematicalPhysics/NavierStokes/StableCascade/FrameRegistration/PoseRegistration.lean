module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Strings.TransportOnSealStrip
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.View
public import OAI.Analysis.AsymptoticField.Flow.Linear
import OAI.Analysis.AsymptoticField.ValuationHistory.MCad.Control
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.FrameRegistration.Strings

open Analysis.AsymptoticField Set View MCad
open scoped FastCol FastNormed FastRealJet FastTriple

variable [Scale]

/-! ## Preview and mark -/

/-- Preview window reference; `early` its column image. -/
abbrev watch := Ico (0.102 : Tm) 0.12
abbrev early := Icc (0.102 : 𝓡) 0.12
abbrev ear := uIcc (0.11 : 𝓡) 0.12
abbrev late := Icc (0.12 : 𝓡) Age.C.last

lemma early_span : (0.102 : 𝓡) < 0.12 := by norm_num
lemma late_span : 0.12 < Age.C.last := lt_trans (by norm_num) Age.C.good.one_lt_last

lemma through : Age.C.last ∈ late := ⟨late_span.le, le_rfl⟩

lemma early_sub : early ⊆ strip := Icc_subset_Icc_right late_span.le
lemma late_sub : late ⊆ strip := Icc_subset_Icc_left early_span.le

lemma ear_sub : ear ⊆ early := by
  rw [ear, uIcc_of_le (by norm_num)]
  exact Icc_subset_Icc_left (by norm_num)

lemma hear {t} (ht : t ∈ late) : ear ⊆ uIcc 0.102 t :=
  ear_sub.trans ((Icc_subset_Icc_right ht.1).trans Icc_subset_uIcc)

lemma twelve : (0.12 : Tm).ProjectsTo 0.12 := Hyper.projectsTo_ofScientific ..

lemma ride_congr {r : Tm} {k j : Trail} (h : EqOn k j (Ico 0.102 r)) {t : Tm}
    (ht : t ∈ stamp) (he : t ≤ r) : ii 0.102 t.col k = ii 0.102 t.col j := by
  rw [← seal_rep.col]
  refine ii_congr_hyper seal_rep.moderate (moderate ht) (h.mono ?_)
  rw [uIoo_of_le ht.1]
  exact fun _ hs => ⟨hs.1.le, hs.2.trans_le he⟩

lemma watch_sub : watch ⊆ stamp :=
  Ico_subset_Ico_right (twelve.lt Age.projectsTo_last late_span).le

lemma early_lift {t} (ht : t ∈ early) : ∃ u ∈ watch, u.col = t :=
  seal_rep.exists_Ico twelve early_span ht

lemma seal_watch : (0.102 : Tm) ∈ watch :=
  ⟨le_rfl, seal_rep.lt twelve early_span⟩

lemma last_mem : Age.C.last ∈ strip := late_sub through

section

variable [Params] [Beacon]
open Beacon

/-- Lobe-weighted mean on the ear. -/
def avg (f : 𝓡 → AsymptoticVector3) := intervalIntegral 0.11 0.12 (fun t => lobe t • f t)

variable {f g : 𝓡 → AsymptoticVector3}

lemma avg_congr (h : EqOn f g ear) : avg f = avg g :=
  intervalIntegral_congr (fun _ ht => congrArg _ (h ht))

variable [Beacon.Price]

lemma lobe_ni : NearlyInternalOn lobe ear :=
  Price.lobe_regular.ni.mono (subset_univ _)

lemma avg_add (hf : NearlyInternalOn f ear) (hg : NearlyInternalOn g ear) :
    avg (fun t => f t + g t) = avg f + avg g := by
  unfold avg
  simp_rw [smul_add]
  exact intervalIntegral_add (lobe_ni.smul hf) (lobe_ni.smul hg)

lemma avg_sub (hf : NearlyInternalOn f ear) (hg : NearlyInternalOn g ear) :
    avg (fun t => f t - g t) = avg f - avg g := by
  unfold avg
  simp_rw [smul_sub]
  exact intervalIntegral_sub (lobe_ni.smul hf) (lobe_ni.smul hg)

lemma avg_smul (hf : NearlyInternalOn f ear) (c : 𝓡) :
    avg (fun t => c • f t) = c • avg f := by
  unfold avg
  simp_rw [smul_comm _ c]
  exact intervalIntegral_smul (lobe_ni.smul hf) _

lemma avg_const (x : AsymptoticVector3) : avg (fun _ => x) = x := by
  simpa [avg, Price.lobe_intervalIntegral] using intervalIntegral_clm lobe_ni
    ((ContinuousLinearMap.id 𝓡 𝓡).smulRight x)

lemma avg_cost (hf : NearlyInternalOn f ear) {C : ℝ} (h : ∀ t ∈ ear, ‖f t‖ ≤ C) :
    ‖avg f‖ ≤ C := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (h _ left_mem_uIcc)
  refine (norm_intervalIntegral_le (A := C) (lobe_ni.smul hf) ?_).trans ?_
  · intro t ht
    trop [h t ht, (Price.lobe_small t).norm]
  · trop [hc, strip_norm (early_sub (ear_sub left_mem_uIcc)),
      strip_norm (early_sub (ear_sub right_mem_uIcc))]

/-- Lobe-weighted mean of the primitive. -/
def listen : Trail →ₗ[𝓡] AsymptoticVector3 where
  toFun k := avg (fun t => ii 0.102 t k)
  map_add' k j := by
    simp only [map_add]
    exact avg_add (by fun_prop) (by fun_prop)
  map_smul' c k := by
    simp only [map_smul]
    exact avg_smul (by fun_prop) c

lemma listen_ni : NearlyInternal listen :=
  NearlyInternalOn.intervalIntegral_const
    ((lobe_ni.comp NearlyInternalOn.id.snd (fun _ h => h.2)).smul
    (show NearlyInternalOn (fun p : Trail × 𝓡 => ii 0.102 p.2 p.1) _ by fun_prop))

lemma listen_cost {t} (ht : t ∈ late) {k : Trail} {C} (h : Buoy k t C) :
    ‖listen k‖ ≤ C :=
  avg_cost (by fun_prop) (fun _ hs => h.cost _ (hear ht hs))

lemma listen_congr {k j : Trail} (h : EqOn k j watch) : listen k = listen j := by
  refine avg_congr fun t ht => ?_
  obtain ⟨u, hu, rfl⟩ := early_lift (ear_sub ht)
  exact ride_congr h (watch_sub hu) hu.2.le

end

/-! ## Coefficients from the seated anchor -/

open HarmonicTransfer Score Anchor

-- Keep common construction hypotheses through to `law`.
variable [pr : Params] [FarApart] [HarmCol] [Anchor] [Score]
  [Anchor.Afford] [Score.Valid] [Score.Safe]

open scoped Matrix Matrix.Norms.Elementwise

/-- Evaluation at the seating point. `dE` below is its time derivative. -/
abbrev E (t) := take (p t)

omit [FarApart] [Score] [Valid] [Safe] in
lemma E_cost {t} (ht : t ∈ strip) (j) : ‖E t j‖ ≤ ‖j‖ :=
  take_bound (Afford.width t ht) j

abbrev dE (t j) := View.jac j (p t) *ᵥ dirDerivWithin univ 1 p t

omit [Score] [Valid] [Safe] in
lemma E_pace : Pace E dE (stepFee 541) where
  moves := take_ni (Afford.ni.comp NearlyInternalOn.id.fst (fun _ ht => ht.1)) NearlyInternalOn.id.snd
  nonneg := (Real.exp_pos _).le
  norm t ht j := by trop [E_cost ht j]
  velocity t ht j := by
    unfold dE
    apply (norm_mulVec_le ..).trans
    trop [jac_bound (Afford.width t ht) j, Afford.velocity t ht]
  deriv t _ j := by
    rw [dE, View.jac, jacobianWithin_mulVec, dirDerivWithin,
      fderivWithin_univ, dirDerivWithin, fderivWithin_univ]
    exact ((eval_diff j _).hasFDerivAt.comp_hasDerivAt t
      ((differentiableOn_univ.mp Afford.regular_p.diff t).hasFDerivAt.hasDerivAt)).hasDerivWithinAt

/-- Column trace of H (`V` below: companion for H'). -/
def U := Safe.secured.choose
def V := Safe.secured.choose_spec.choose

omit [FarApart] [HarmCol] [Afford] [Valid] in
lemma secure : Secured U V := Safe.secured.choose_spec.choose_spec

omit [FarApart] [HarmCol] [Afford] in
lemma UV_cost {t} (ht : t ∈ strip) : max ‖U t‖ ‖V t‖ ≤ stepFee 540 := by
  obtain ⟨_, h, rfl⟩ := on_stamp ht
  rw [← secure.left _ h, ← secure.right _ h]
  exact max_le ((norm_apply_le ..).trans Valid.H_norm) ((norm_apply_le ..).trans Valid.H'_norm)

/-- Linear velocity matrix along the seated point. -/
def A (t : 𝓡) : AsymptoticVector3 →ₗ[𝓡] AsymptoticVector3 :=
  (fderiv 𝓡 (evalWide (U t)) (p t)).toLinearMap

omit [FarApart] [HarmCol] [Afford] [Valid] in
lemma A_apply (t x) : A t x = View.jac (U t) (p t) *ᵥ x :=
  clin_apply (fun s => evalWide (U s)) p ..

lemma A_cost {t} (ht : t ∈ strip) (x) :
    ‖A t x‖ ≤ stepFee 540 * ‖x‖ := by
  rw [A_apply]
  exact (norm_mulVec_le ..).trans (mul_le_mul_of_nonneg_right
    ((jac_bound (Afford.width t ht) _).trans (max_le_iff.mp (UV_cost ht)).1) (norm_nonneg _))

omit [FarApart] [HarmCol] [Afford] [Valid] in
lemma stability {s t} (hs : s ∈ strip) (ht : t ∈ strip) :
    LinStable (fun r => A r) s t (stepFee 540) :=
  secure.stable _ hs _ ht

omit [FarApart] [HarmCol] [Afford] [Valid] in
lemma A_moves : Moves A := by
  have h := (stability seal_strip last_mem).ni
  rw [span_eq] at h
  exact h

/-! ## Wilson frame and inverse -/

open Classical in
/-- Fundamental solution. From seal: `F`; back to seal: `G`. -/
def jump (s t : 𝓡) : AsymptoticVector3 →ₗ[𝓡] AsymptoticVector3 :=
  if h : s ∈ strip ∧ t ∈ strip then (stability h.1 h.2).prop.toLinearMap else 0

section

omit [FarApart] [HarmCol] [Afford] [Valid]

lemma jump_apply {s t} (hs : s ∈ strip) (ht : t ∈ strip) (x) :
    jump s t x = cflow (fun r => A r) s t x := by
  rw [jump, dite_eq_left ⟨hs, ht⟩]
  rfl

lemma jump_cost {s t} (hs : s ∈ strip) (ht : t ∈ strip) (x) :
    ‖jump s t x‖ ≤ stepFee 540 * ‖x‖ := by
  rw [jump_apply hs ht]
  exact (stability hs ht).cflow_bound _

lemma jump_back {s t} (hs : s ∈ strip) (ht : t ∈ strip) (x) :
    jump t s (jump s t x) = x := by
  have h := (stability hs ht).traj x
  rw [uIcc_comm] at h
  rw [jump_apply hs ht, jump_apply ht hs]
  simpa using (stability ht hs).cflow_eq h

end

abbrev F := jump 0.102
abbrev G (t) := jump t 0.102

omit [FarApart] [HarmCol] [Afford] [Valid] in
lemma FG {t} (ht : t ∈ strip) (x) : F t (G t x) = x := jump_back ht seal_strip x

omit [FarApart] [HarmCol] [Afford] [Valid] in
@[simp]
lemma F_head (x) : F 0.102 x = x := by
  rw [F, jump_apply seal_strip seal_strip]
  simp

lemma F_pace : Pace F (fun t x => A t (F t x)) (stepFee 541) where
  moves := ((stability seal_strip last_mem).niOn_cflow
    (S := strip ×ˢ (univ : Set AsymptoticVector3))
      (NearlyInternalOn.const 0.102) NearlyInternalOn.id.fst NearlyInternalOn.id.snd
    (fun _ _ => left_mem_uIcc) (fun _ ht => span_eq.symm ▸ ht.1)).congr
    (fun _ ht => jump_apply seal_strip ht.1 _)
  nonneg := (Real.exp_pos _).le
  norm t ht x := by trop [jump_cost seal_strip ht x]
  velocity t ht x := by trop [A_cost ht (F t x), jump_cost seal_strip ht x]
  deriv t ht x := by
    rw [F, jump_apply seal_strip ht]
    have h := (stability seal_strip last_mem).cflow_deriv
      (t := t) (by rwa [span_eq]) x
    rw [span_eq] at h
    exact h.congr (fun _ hs => jump_apply seal_strip hs x) (jump_apply seal_strip ht x)

omit [FarApart] [HarmCol] [Afford] [Valid] in
lemma G_moves : Moves G :=
  ((stability last_mem seal_strip).niOn_cflow
    (S := strip ×ˢ (univ : Set AsymptoticVector3)) NearlyInternalOn.id.fst
      (NearlyInternalOn.const 0.102) NearlyInternalOn.id.snd
    (fun _ ht => by rw [uIcc_comm, span_eq]; exact ht.1)
    (fun _ _ => right_mem_uIcc)).congr (fun _ ht => jump_apply ht.1 seal_strip _)

open Filter Topology in
lemma G_pace : Pace G (fun t x => -G t (A t x)) (stepFee 541) where
  moves := G_moves
  nonneg := (Real.exp_pos _).le
  norm t ht x := by trop [jump_cost ht seal_strip x]
  velocity t ht x := by trop [jump_cost ht seal_strip (A t x), A_cost ht x]
  deriv t ht x := by
    -- Derivative of inverse frame: transport the forward difference quotient.
    rw [hasDerivWithinAt_iff_tendsto_slope]
    let df := slope (fun s => F s (G t x)) t
    have hd := F_pace.deriv t ht (G t x)
    rw [FG ht, hasDerivWithinAt_iff_tendsto_slope] at hd
    have hd' : Tendsto (fun s => (s, df s)) (𝓝[strip \ {t}] t)
        (𝓝[strip ×ˢ univ] (t, A t x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_id'.mpr nhdsWithin_le_nhds).prodMk_nhds hd,
        eventually_mem_nhdsWithin.mono fun _ hs => ⟨hs.1, trivial⟩⟩
    refine ((NearlyInternalOn.continuousOn G_moves (t, A t x)
      ⟨ht, trivial⟩).tendsto.comp hd').neg.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    change -G s (df s) = _
    simp [df, slope, FG ht, show G s (F s (G t x)) = _ from jump_back seal_strip hs.1 _]
    rw [← smul_neg, neg_sub]

/-! ## Early drift -/

section Drift
variable {D : ℝ} (mild : Registry.Mild D)
include mild

omit [FarApart] [HarmCol] [Afford] [Valid] [Safe] in
lemma D_nonneg : 0 ≤ D :=
  le_trans (norm_nonneg (View.jac (H 0.102) (p (Hyper.col 0.102)))) (mild _ seal_watch)

omit [FarApart] [HarmCol] [Afford] [Valid] in
lemma A_early {t} (ht : t ∈ early) (x) : ‖A t x‖ ≤ D * ‖x‖ := by
  obtain ⟨u, hu, rfl⟩ := early_lift ht
  rw [A_apply, ← secure.left _ (watch_sub hu)]
  exact (norm_mulVec_le ..).trans
    (mul_le_mul_of_nonneg_right (mild u hu) (norm_nonneg _))

lemma drift {t} (ht : t ∈ early) (x) :
    ‖F t x - x‖ ≤ stepFee 540 * ‖x‖ * D := by
  have hsub : uIcc 0.102 t ⊆ early := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have w := hsub.trans early_sub
  have e : ∀ s ∈ uIcc 0.102 t, ‖A s (F s x)‖ ≤ stepFee 540 * ‖x‖ * D := by
    intro s hs
    trop [A_early mild (hsub hs) (F s x), jump_cost seal_strip (w hs) x, D_nonneg mild]
  have h := F_pace.lip w x e
  rw [F_head] at h
  trop [h, D_nonneg mild, head_cost (early_sub ht)]

end Drift

/-! ## Register a pair -/

variable [HarmGauge] [Beacon] [Beacon.Price]
open VJet

abbrev Pair := Fields × Θ

/-- Gauge ticket against fixed score: clock shift + height rescaling
minus generator of the full similarity. Linear on beat and position together. -/
def toll (t : 𝓡) : Θ × AsymptoticVector3 →ₗ[𝓡] FieldsAt where
  toFun z := ticket t (U t) (V t) z.1 z.2
  map_add' _ _ := ticket_add ..
  map_smul' _ _ := ticket_smul ..

omit [HarmGauge] [Beacon] [Beacon.Price] [FarApart] [HarmCol] [Afford] [Valid] in
lemma toll_moves : Moves toll :=
  have hd := show MapsTo (fun p : 𝓡 × Θ × AsymptoticVector3 => p.1)
    (strip ×ˢ univ) strip from fun _ h => h.1
  ticket_ni NearlyInternalOn.id.fst (secure.ni.comp NearlyInternalOn.id.fst hd)
    (secure.ni'.comp NearlyInternalOn.id.fst hd)
    NearlyInternalOn.id.snd.fst NearlyInternalOn.id.snd.snd

omit [Beacon] [Beacon.Price] [FarApart] [Afford] [Valid] in
lemma toll_take (t θ x) :
    E t (toll t (θ, x)) = E t (toll t (θ, 0)) + A t x := by
  rw [A_apply]
  exact take_ticket ..

/-! ## Source and rider -/

open Process

def bill (d : Process Pair Trail) : Process Pair Fields :=
  (move toll_moves).comp ((Process.lift.comp Process.snd).twin d)

omit [HarmGauge] [Beacon] [Beacon.Price] [FarApart] [HarmCol] [Afford] [Valid] in
lemma bill_apply (d z s) :
    bill d z s = toll (clip s) (z.2, d z s) := by
  change toll_moves.wire ((Process.lift z.2).prod (d z)) s = _
  rw [Moves.wire_apply, prod_apply, lift_act]

/-- Reading at anchor including toll for zero position. -/
def source : Process Pair Trail :=
  (move E_pace.moves).comp (Process.fst + bill 0)

omit [HarmGauge] [Beacon] [Beacon.Price] [Valid] in
lemma source_def (z) : source z = E_pace.moves.wire (z.1 + bill 0 z) := rfl

omit [HarmGauge] [Beacon] [Beacon.Price] [Valid] in
lemma source_apply (z s) :
    source z s = E (clip s) (z.1 s + toll (clip s) (z.2, 0)) := by
  rw [source_def, Moves.wire_apply, MCad.add_apply, bill_apply, zero_act, MCad.zero_apply]

/-- Unwind source with inverse Wilson frame. -/
def rider : Process Pair Trail :=
  (move G_moves).comp source

omit [HarmGauge] [Beacon] [Beacon.Price] [Valid] in
lemma rider_def (z) : rider z = G_moves.wire (source z) := rfl

omit [HarmGauge] [Beacon] [Beacon.Price] [Valid] in
lemma rider_apply (z s) : rider z s = G (clip s) (source z s) := by
  rw [rider_def, Moves.wire_apply]

/-! ## Translation -/

/-- Choose initial position to set unwound mark. -/
def liftOff : Process Pair AsymptoticVector3 :=
  Process.snd.comp (Process.snd.comp Process.snd) -
    (⟨listen, listen_ni⟩ : Process Trail AsymptoticVector3).comp rider

omit [HarmGauge] [Valid] in
lemma liftOff_apply (z) : liftOff z = z.2.mark - listen (rider z) := rfl

/-- Position in Wilson coordinates. -/
def unwind (z : Pair) (t) := liftOff z + ii 0.102 t (rider z)

omit [HarmGauge] [Valid] in
lemma unwind_ni (z) : NearlyInternalOn (unwind z) strip :=
  (NearlyInternalOn.const _).add (by fun_prop)

/-- Position in original coordinates. `travel` is this as MCad. -/
def path (z : Pair) (t) := F t (unwind z t)

omit [HarmGauge] in
lemma path_ni (z) : NearlyInternalOn (path z) strip :=
  F_pace.moves.act .id (mapsTo_id _) (unwind_ni z)

def travel : Process Pair Trail :=
  (move F_pace.moves).comp (Process.lift.comp liftOff + integral.comp rider)

omit [HarmGauge] in
lemma travel_apply (z s) : travel z s = path z (clip s) := by
  change F_pace.moves.wire (Process.lift (liftOff z) + integral (rider z)) s = _
  rw [Moves.wire_apply, MCad.add_apply, lift_act, integral_act, path, unwind]

/-- Translation velocity incl. linear action. `speed_apply` absorbs
that term into toll-at-position, realizing this as boost. -/
def speed : Process Pair Trail :=
  source + (move A_moves).comp travel

omit [HarmGauge] in
lemma speed_def (z) : speed z = source z + A_moves.wire (travel z) := rfl

lemma speed_apply (z s) :
    speed z s = E (clip s) (z.1 s + bill travel z s) := by
  rw [speed_def, MCad.add_apply, source_apply, Moves.wire_apply, bill_apply,
    map_add, map_add, toll_take _ _ (travel z s), add_assoc]

omit [HarmGauge] [Valid] in
lemma unwind_avg (z) : avg (unwind z) = z.2.mark := by
  unfold unwind
  have h := avg_add (NearlyInternalOn.const (liftOff z))
    (show NearlyInternalOn (fun t => ii 0.102 t (rider z)) ear by fun_prop)
  rw [h, avg_const]
  change liftOff z + listen (rider z) = z.2.mark
  rw [liftOff_apply, sub_add_cancel]

section

omit [HarmGauge]

lemma travel_stamp (z) : Traces (travel z) (path z) stamp :=
  fun _ hs => by rw [travel_apply, clip_eq (stamp_days hs)]

lemma launch (z) : travel z 0.102 = liftOff z := by
  rw [travel_stamp z _ seal_stamp, path, seal_rep.col]
  rw [F_head, unwind, ii_self, add_zero]

/-- Exact primitive law: integration by parts against F
picks up `A * path`, precisely the velocity correction. -/
lemma path_speed (z) {t} (ht : t ∈ strip) :
    path z t = liftOff z + ii 0.102 t (speed z) := by
  have mot : F_pace.moves.wire (rider z) = source z :=
    MCad.ext fun _ => by rw [Moves.wire_apply, rider_apply, FG (clip_mem _)]
  have h := F_pace.parts (liftOff z) (rider z) ht
  rw [mot, F_head, add_assoc] at h
  have tr : Traces (A_moves.wire (travel z)) (fun r => A r (path z r))
      (Hyper.colRange (uIcc 0.102 t)) := by
    intro s hs
    rw [Moves.wire_apply, travel_apply, clip_eq ⟨hs.1, range_sub seal_strip ht hs.2⟩]
  rw [speed_def, map_add, tr.ii_eq_intervalIntegral_colRange]
  unfold path unwind
  exact h

lemma travel_prim (z) : (travel z).PrimOn (speed z) stamp := by
  intro t ht u hu
  rw [travel_stamp z t ht, travel_stamp z u hu, path_speed z (on_strip ht),
    path_speed z (on_strip hu), add_sub_add_left_eq_sub, ii_sub]

end

/-! ## Registered field -/

def ink : Process Trail Fields :=
  ofCLM (ni_postCLM _ (ni_cconstant (pr.K 1070)))

omit [FarApart] [HarmCol] [Anchor] [Score] [Afford]
  [Valid] [Safe] [HarmGauge] [Beacon] [Beacon.Price] in
lemma ink_apply (k s) : ink k s = cconstant (pr.K 1070) (k s) :=
  postCLM_apply _ (ni_cconstant (pr.K 1070)) k s

/-- Registered field (before cutting). -/
def page (z : Pair) := z.1 + bill travel z - ink (speed z)

def register : Process Pair Fields :=
  Process.cut.comp (Process.fst + bill travel - ink.comp speed)

section

omit [HarmGauge]

lemma register_def (z) : register z = fromTime 0.102 (page z) := rfl

lemma page_apply (z s) :
    page z s = z.1 s + bill travel z s - cconstant (pr.K 1070) (speed z s) := by
  rw [page, MCad.sub_apply, MCad.add_apply, ink_apply]

lemma formula (z) {s} (hs : s ∈ stamp) : register z s =
    z.1 s + ticket s.col (H s) (H' s) z.2 (travel z s) - cconstant (pr.K 1070) (speed z s) := by
  rw [register_def, fromTime_apply, ite_eq_left hs.1, page_apply, bill_apply,
    clip_eq (stamp_days hs), secure.left s hs, secure.right s hs]
  rfl

end

lemma anchored (z) : Registry.Anchored (register z) := by
  intro s hs
  change E s.col _ = 0
  rw [← clip_eq (stamp_days hs), register_def, fromTime_apply, ite_eq_left hs.1, page_apply,
    map_sub, take_constant, speed_apply, sub_self]

omit [HarmGauge] in
/-- Perfect registration on silent inputs already anchored. -/
lemma fixed {k : Fields} (hk : Registry.Anchored k) :
    EqOn (register (k, 0)) k stamp := by
  have hc {s} (hs : s ∈ stamp) : source (k, 0) s = 0 := by
    rw [source_apply, show toll _ (0, 0) = 0 by exact map_zero _, add_zero, clip_eq (stamp_days hs)]
    exact hk s hs
  have hr : EqOn (rider (k, 0)) (0 : Trail) stamp := by
    intro s hs
    rw [rider_apply, hc hs, map_zero, MCad.zero_apply]
  have he : liftOff (k, 0) = 0 := by
    rw [liftOff_apply, listen_congr (hr.mono watch_sub), map_zero, sub_zero]
    rfl
  intro s hs
  have ei : ii 0.102 s.col (rider (k, 0)) = 0 := by
    rw [ride_congr hr hs hs.2.le, map_zero]
  have ht : travel (k, 0) s = 0 := by
    rw [travel_stamp _ s hs, path, unwind, ei, he, add_zero, map_zero]
  have hd : speed (k, 0) s = 0 := by
    rw [speed_def, MCad.add_apply, hc hs, Moves.wire_apply, ht, map_zero, add_zero]
  rw [formula _ hs, ht, hd, ticket_zero_zero, add_zero, map_zero, sub_zero]

/-! ## Programming -/

open Registry (Reading EchoRead)

/-- Pre-integrator readout. Only uses current field and the finite
parameters, apart from fixed data. -/
def pre (r : Reading) :=
  G r.1 (E r.1 (r.2.1 + toll r.1 (r.2.2, 0)))

def postlude (z : Registry.EchoRead) :=
  E z.1 (z.2.1.1 + toll z.1 (z.2.1.2, F z.1 z.2.2))

omit [HarmGauge] [Beacon] [Beacon.Price] [Valid] in
lemma pre_ni : NearlyInternalOn pre (strip ×ˢ univ) := by
  let D : Set Registry.Reading := strip ×ˢ univ
  have ht : NearlyInternalOn Prod.fst D := NearlyInternalOn.id.fst
  have w : MapsTo Prod.fst D strip := fun _ h => h.1
  exact G_moves.act ht w (E_pace.moves.act ht w
    (NearlyInternalOn.id.snd.fst.add
      (toll_moves.act ht w (NearlyInternalOn.id.snd.snd.prod (.const 0)))))

omit [HarmGauge] [Beacon] [Beacon.Price] in
lemma postlude_ni : NearlyInternalOn postlude (strip ×ˢ univ) := by
  let D : Set Registry.EchoRead := strip ×ˢ univ
  have ht : NearlyInternalOn Prod.fst D := NearlyInternalOn.id.fst
  have w : MapsTo Prod.fst D strip := fun _ h => h.1
  exact E_pace.moves.act ht w (NearlyInternalOn.id.snd.fst.fst.add (toll_moves.act ht w
    (NearlyInternalOn.id.snd.fst.snd.prod (F_pace.moves.act ht w NearlyInternalOn.id.snd.snd))))

omit [FarApart] [Afford] [Valid] [HarmGauge] [Beacon] [Beacon.Price] in
lemma pre_lin (t) : IsLinearMap 𝓡 (fun p => pre (t, p)) :=
  ((G t).comp ((E t).comp (LinearMap.fst _ _ _ +
    (toll t).comp ((LinearMap.snd _ _ _).prod 0)))).isLinear

omit [FarApart] [Afford] [Valid] [HarmGauge] [Beacon] [Beacon.Price] in
lemma postlude_lin (t) : IsLinearMap 𝓡 (fun p => postlude (t, p)) :=
  let l := LinearMap.fst 𝓡 (FieldsAt × Θ) AsymptoticVector3
  let r := LinearMap.snd 𝓡 (FieldsAt × Θ) AsymptoticVector3
  ((E t).comp ((LinearMap.fst _ _ _).comp l +
    (toll t).comp (((LinearMap.snd _ _ _).comp l).prod ((F t).comp r)))).isLinear

omit [HarmGauge] [Beacon] [Beacon.Price] [Valid] in
lemma pre_run (z) {s} (hs : s ∈ stamp) :
    rider z s = pre (s.col, z.1 s, z.2) := by
  rw [rider_apply, source_apply, clip_eq (stamp_days hs), pre]

lemma postlude_run (z) {s} (hs : s ∈ stamp) :
    speed z s = postlude (s.col, (z.1 s, z.2), travel z 0.102 + ii 0.102 s.col (rider z)) := by
  rw [launch, speed_apply, bill_apply, clip_eq (stamp_days hs), travel_stamp z s hs,
    path, unwind, postlude]

omit [HarmGauge] in
lemma launch_congr {k j : Fields} (h : EqOn k j watch) (θ) :
    travel (k, θ) 0.102 = travel (j, θ) 0.102 := by
  have hr : EqOn (rider (k, θ)) (rider (j, θ)) watch := by
    intro s hs
    rw [pre_run _ (watch_sub hs), pre_run _ (watch_sub hs)]
    simp only [h hs]
  rw [launch, launch, liftOff_apply, liftOff_apply, listen_congr hr]

/-!
## Price

Allow the gauge-parameter charge in the budget. Price the
primitive readout, hence translation, directly by budget.
Then in the registered field:

* input already charged by primitives
* boost primitive is translation (already charged)
* the remaining (time, gauge) terms can be charged pointwise.

Also if the gradient is mild during the beacon window, the actual
mean mark is close to the target mean mark; unwind and compare.
-/

open Beacon

structure Budget (z : Pair) (t : 𝓡) (C : ℝ) : Prop where
  time : t ∈ late
  buoy : Buoy z.1 t C
  fare : ‖z.2‖ ≤ stepFee 545 * C

omit [HarmGauge] [Beacon] [Price] [HarmCol] [Afford] in
lemma toll_cost {t} (ht : t ∈ strip) (θ x) :
    ‖toll t (θ, x)‖ ≤ stepFee 540 * max ‖θ‖ ‖x‖ := by
  apply (ticket_bound (strip_norm ht) (U t) (V t) θ x).trans
  exact mul_le_mul_of_nonneg_right (UV_cost ht) (by positivity)

namespace Budget

variable {z : Pair} {t : 𝓡} {C : ℝ}
variable (h : Budget z t C)
include h

omit [HarmGauge] [Beacon] [Price] in
lemma src : Buoy (source z) t (stepFee 545.2 * C) := by
  rw [source_def]
  have ib : ‖bill 0 z‖ ≤ stepFee 545.1 * C := by
    apply MCad.norm_le
    intro s
    rw [bill_apply, Process.zero_act, MCad.zero_apply]
    trop [h.fare, toll_cost (clip_mem s) z.2 0, h.buoy.nonneg]
  have ik : Buoy z.1 t (stepFee 545.1 * C) := h.buoy.mono (by trop [h.buoy.nonneg])
  refine (E_pace.carry (ik.add (.of_norm h.buoy.time ib))).mono ?_
  trop [h.buoy.nonneg]

omit [HarmGauge] [Beacon] [Price] in
lemma ride : Buoy (rider z) t (stepFee 545.3 * C) := by
  rw [rider_def]
  exact (G_pace.carry h.src).mono (by trop [h.buoy.nonneg])

section

omit [HarmGauge]

lemma lift : ‖liftOff z‖ ≤ stepFee 545.3 * C := by
  rw [liftOff_apply]
  unfold Θ.mark
  trop [h.fare, listen_cost h.time h.ride, h.buoy.nonneg]

lemma unwound {u} (hu : u ∈ uIcc 0.102 t) :
    ‖unwind z u‖ ≤ stepFee 545.3 * C := by
  unfold unwind
  trop [h.lift, h.ride.cost u hu, h.buoy.nonneg]

lemma on_path {u} (hu : u ∈ uIcc 0.102 t) :
    ‖path z u‖ ≤ stepFee 545.4 * C := by
  unfold path F
  apply (jump_cost seal_strip (range_sub seal_strip h.buoy.time hu) _).trans
  trop [h.unwound hu, h.buoy.nonneg]

lemma mark_gap {D} (hd : Registry.Mild D) :
    ‖avg (path z) - z.2.mark‖ ≤ stepFee 547 * C * D := by
  have w := ear_sub.trans early_sub
  have p₁ := (path_ni z).mono w
  have p₂ := (unwind_ni z).mono w
  rw [← unwind_avg, ← avg_sub p₁ p₂]
  refine avg_cost (p₁.sub p₂) fun u hu => ?_
  apply (drift hd (ear_sub hu) (unwind z u)).trans
  trop [h.unwound (hear h.time hu), h.buoy.nonneg, D_nonneg hd]

lemma position {s} (hs : clip s ∈ uIcc 0.102 t) :
    ‖travel z s‖ ≤ stepFee 547 * C := by
  rw [travel_apply]
  trop [h.on_path hs, h.buoy.nonneg]

lemma charge {s} (hs : clip s ∈ uIcc 0.102 t) :
    ‖bill travel z s‖ ≤ stepFee 547 * C := by
  rw [bill_apply, travel_apply]
  apply (toll_cost (clip_mem _) _ _).trans
  trop [h.fare, h.on_path hs, h.buoy.nonneg]

end

lemma boost {s} (hs : clip s ∈ uIcc 0.102 t) :
    ‖speed z s‖ ≤ max ‖z.1 s‖ (stepFee 547 * C) := by
  rw [speed_apply]
  apply (E_cost (clip_mem _) _).trans
  trop [h.charge hs]

lemma read {s} (hs : clip s ∈ uIcc 0.102 t) :
    ‖register z s‖ ≤ max ‖z.1 s‖ (stepFee 547 * C) := by
  rw [register_def, fromTime_apply, page_apply]
  split
  · trop [h.charge hs, h.boost hs, norm_cconstant (pr.K 1070)]
  · rw [norm_zero]
    exact le_max_of_le_left (norm_nonneg _)

section

omit [HarmGauge]

lemma ink_buoy : Buoy (ink (speed z)) t (stepFee 547 * C) := by
  refine ⟨h.buoy.time, fun u hu => ?_⟩
  rw [ii_map (ILinear.clm (cconstant (pr.K 1070)))
    (fun _ _ => ink_apply (speed z) _),
    eq_sub_iff_add_eq'.mpr
      (path_speed z (range_sub seal_strip h.buoy.time hu)).symm]
  trop [h.on_path hu, h.lift, h.buoy.nonneg, norm_cconstant (pr.K 1070)]

lemma page_buoy : Buoy (page z) t (stepFee 547 * C) := by
  have ib := Buoy.of_early h.buoy.time (mul_nonneg (Real.exp_pos _).le h.buoy.nonneg)
    (fun _ hs => h.charge hs)
  exact ((h.buoy.mono (by trop [h.buoy.nonneg])).add ib).sub h.ink_buoy

lemma thin : Thin (register z) t (stepFee 547 * C) := by
  intro u hu
  rw [register_def, ii_fromTime seal_rep.moderate, seal_rep.col,
    max_eq_right (show (0 : 𝓡) ≤ 0.102 by norm_num)]
  have hu' : max u 0.102 ∈ uIcc 0.102 t :=
    Icc_subset_uIcc ⟨le_max_right .., max_le hu.2 h.buoy.time.1⟩
  exact h.page_buoy.cost _ hu'

end

end Budget

structure Bounds (z : Pair) (C : ℝ) : Prop where
  field : ‖register z‖ ≤ stepFee 547 * C
  position : ‖travel z‖ ≤ stepFee 547 * C
  boost : ‖speed z‖ ≤ stepFee 547 * C

lemma Budget.bounds {z C} (h : Budget z Age.C.last C) (hc : ‖z.1‖ ≤ C) : Bounds z C := by
  have lo s : ‖z.1 s‖ ≤ stepFee 547 * C := by
    trop [hc, norm_apply_le z.1 s]
  have hi s : clip s ∈ uIcc 0.102 Age.C.last := by rw [span_eq]; exact clip_mem s
  exact ⟨MCad.norm_le (fun s => (h.read (hi s)).trans (max_le (lo s) le_rfl)),
    MCad.norm_le (fun s => h.position (hi s)),
    MCad.norm_le (fun s => (h.boost (hi s)).trans (max_le (lo s) le_rfl))⟩

/-! ## Actual commands -/

abbrev command (k : Fields) : Pair := (k, beat k)
/-- Zero input plus σ only. Used to construct the similarity specimen. -/
abbrev specimenCmd : Pair := (0, imagine)

omit [FarApart] [HarmCol] [Anchor] [Score] [Afford] [Valid] [Safe] [HarmGauge] in
lemma budget_of_thin {k t C} (ht : t ∈ late) (hk : Thin k t C) :
    Budget (command k) t C where
  time := ht
  fare := Price.price (fun u hu => hk u (Icc_subset_Icc_right ht.1 hu))
  buoy := Buoy.of_thin (late_sub ht) hk

omit [FarApart] [HarmCol] [Anchor] [Score] [Afford] [Valid] [Safe] [HarmGauge] in
lemma budget_command (k) : Budget (command k) Age.C.last ‖k‖ where
  time := through
  fare := beat_norm _
  buoy := Buoy.of_norm last_mem le_rfl

lemma actual (k) : Bounds (command k) ‖k‖ :=
  (budget_command k).bounds le_rfl

lemma specimenCmd_bounds : Bounds specimenCmd 1 := by
  have hz : ‖specimenCmd.1‖ ≤ 1 := (norm_zero).trans_le zero_le_one
  apply Budget.bounds _ hz
  refine ⟨through, Buoy.of_norm last_mem hz, ?_⟩
  change ‖imagine‖ ≤ _
  unfold imagine
  trop []

/-! ## Installation of the registry -/

open Registry

def run : Process Fields Pair :=
  ⟨LinearMap.id.prod beat.toLinearMap, NearlyInternalOn.id.prod Price.ni⟩

local instance make : Registry where
  y := (register.comp run).toCLM
  T := (travel.comp run).toCLM
  T' := (speed.comp run).toCLM
  Z := travel specimenCmd
  Z' := speed specimenCmd
  specimen := -register specimenCmd

/-- Switch off σ (and only σ). The same pair calculus thus
controls both y and h; similarly for T and TF. -/
abbrev bare (k : Fields) : Pair :=
  (k, beat k - (beat k).sigma • imagine)

omit [FarApart] [HarmCol] [Anchor] [Score] [Afford] [Valid] [Safe] [HarmGauge] [Price] in
lemma budget_bare {k t C} (h : Budget (command k) t C) : Budget (bare k) t C where
  time := h.time
  buoy := h.buoy
  fare := by
    have z : ‖imagine‖ ≤ 1 := by unfold imagine; trop
    dsimp only [bare, Θ.sigma]
    trop [z, show ‖beat k‖ ≤ _ from h.fare]

omit [HarmGauge] in
lemma bare_agrees (k) :
    register (bare k) = Registry.h k ∧ travel (bare k) = TF k ∧ speed (bare k) = TF' k := by
  have q : bare k = command k - (beat k).sigma • specimenCmd :=
    Prod.ext (by simp [command, specimenCmd]) rfl
  rw [q]
  simp only [Process.act_sub, Process.act_smul]
  refine ⟨?_, rfl, rfl⟩
  rw [Registry.h, show specimen = -register specimenCmd from rfl,
    smul_neg, ← sub_eq_add_neg]
  rfl

lemma pinned {k t C} (ht : t ∈ late) (hk : Thin k t C)
    (u) (hu : u ∈ stamp) (hle : u.col ≤ t) : Pin k u (stepFee 547 * C) := by
  have h := budget_of_thin ht hk
  have hv : clip u ∈ uIcc 0.102 t := by
    rw [clip_eq (stamp_days hu)]
    exact Icc_subset_uIcc ⟨(on_strip hu).1, hle⟩
  have b := budget_bare h
  obtain ⟨i, j, e⟩ := bare_agrees k
  refine ⟨h.read hv, i ▸ b.read hv, h.position hv, h.boost hv, j ▸ b.position hv, e ▸ b.boost hv⟩

omit [Scale] pr [FarApart] [HarmCol] [Anchor] [Score]
  [Afford] [Valid] [Safe] [HarmGauge] [Beacon] [Price] in
private lemma flattened {G : Type} [AddGroup G] {x a b c d e : G}
    (h : x = a + (b + c - d) - e) : x = a + b + c - d - e := by
  rw [add_assoc, add_sub_assoc]
  exact h

set_option backward.isDefEq.respectTransparency false in
lemma law : Law where
  y_spec k s hs := flattened (formula (command k) hs)
  specimen_spec s hs := by
    change (-register specimenCmd) s = _
    rw [MCad.neg_apply, formula _ hs]
    dsimp only [specimenCmd]
    rw [ticket_imagine, MCad.zero_apply, zero_add, ← neg_add', neg_neg]
    rfl
  y_anchor k := anchored (command k)
  h_anchor k := (bare_agrees k).1 ▸ anchored (bare k)
  specimen_anchor := by
    intro s hs
    change E s.col ((-register specimenCmd) s) = 0
    rw [MCad.neg_apply, map_neg]
    exact neg_eq_zero.mpr (anchored specimenCmd s hs)
  fixed {k} hb hk := by
    change EqOn (register (k, beat k)) k stamp
    rw [hb]
    exact fixed hk
  T_prim k := travel_prim (command k)
  Z_prim := travel_prim specimenCmd
  T_mean k :=
    ⟨_, travel_stamp (command k), path_ni _, fun _ hd => (budget_command k).mark_gap hd⟩
  ni := (register.comp run).ni
  y_norm := y.opNorm_le_bound (Real.exp_pos _).le (fun k => (actual k).field)
  specimen_norm := (norm_neg (register specimenCmd)).trans_le
    (specimenCmd_bounds.field.trans_eq (mul_one _))
  Z_norm := specimenCmd_bounds.position.trans_eq (mul_one _)
  Z'_norm := specimenCmd_bounds.boost.trans_eq (mul_one _)
  pin := pinned
  thin ht hk := (budget_of_thin ht hk).thin
  ni_T := (travel.comp run).ni
  ni_T' := (speed.comp run).ni
  T_norm := T.opNorm_le_bound (Real.exp_pos _).le (fun k => (actual k).position)
  T'_norm := T'.opNorm_le_bound (Real.exp_pos _).le (fun k => (actual k).boost)
  launch {k j} h := by
    change travel (command k) 0.102 = travel (command j) 0.102
    rw [command, Price.congr (h.mono (Ico_subset_Ico_left (by norm_num)))]
    exact launch_congr h _
  program :=
    ⟨_, _, pre_ni, postlude_ni, pre_lin, postlude_lin, fun k =>
      ⟨rider (command k), fun _ hs => pre_run _ hs, fun _ hs => postlude_run _ hs⟩⟩

end StableCascade.FrameRegistration.Strings

namespace StableCascade.FrameRegistration
open Analysis.AsymptoticField HarmonicTransfer

theorem register [HarmCol] [HarmGauge] :
    WStep (FarApart Anchor.Afford Score.Safe Score.Valid Beacon.Price)
      (Registry : Registry.Law) := by
  filter_upwards
  intros
  exact ⟨Strings.make, Strings.law⟩

end StableCascade.FrameRegistration

end

end OAI.MathematicalPhysics.NavierStokes
