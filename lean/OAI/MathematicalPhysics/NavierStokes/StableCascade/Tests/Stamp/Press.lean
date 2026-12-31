module

import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ball.Once
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.Stamp.Codec
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalRecovery
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.Insertion
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Strings.TransportOnSealStrip
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.View
import OAI.Analysis.NormEstimates.Triangle


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Tests.Stamp
open Analysis.AsymptoticField Set
open scoped FastCol FastNormed FastRealJet FastVJet
open FrameRegistration Strings
variable [Scale]

/-! ## Constructors for processes (linear, nearly internal) -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma ni_overlay : NearlyInternal (fun p : CCad ℝ × CCad E => p.1 •ₜ p.2) :=
  ⟨fun _ v => Raw.overlay v.1 v.2, fun _ _ _ h => represents_overlay h.fst h.snd⟩

/-- Multiply by a given scalar history. -/
def layer (u : CCad ℝ) : Process (CCad E) (CCad E) where
  send := {
    toFun h := u •ₜ h
    map_add' _ _ := MCad.ext fun _ => by simp
    map_smul' _ _ := MCad.ext fun _ => by simp; exact smul_comm .. }
  ni := ni_overlay.after (f := fun h => (u, h)) ((NearlyInternalOn.const _).prod NearlyInternalOn.id)

end

section
variable {A : Type} {E : ℕ → Type} [Model A E] [NormedAddCommGroup A] [NormedSpace 𝓡 A]
  {F : ℕ → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {ι : ℕ → Type} [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]

variable (f : Ultra ι → A →ₗ[𝓡] DCol F) (hf : NearlyInternal (fun p : A × Ultra ι => f p.2 p.1))

include hf in
private lemma getColumn (x d) : cget (ColArray.ofFn (fun i => f i x)) d = f d x :=
  congrFun (ColArray.cget_ofFn
    (hf.after (f := fun i => (x, i)) ((NearlyInternalOn.const _).prod NearlyInternalOn.id))) d

/-- Assemble page entries linear in the input and jointly nearly internal. -/
def column : Process A (ColArray ι F) where
  send := {
    toFun x := ColArray.ofFn (fun i => f i x)
    map_add' _ _ := ColArray.ext fun _ => by simp [↓getColumn f hf]
    map_smul' _ _ := ColArray.ext fun _ => by simp [↓getColumn f hf] }
  ni := ColArray.niOn_ofFn (hf.mono (subset_univ _))

lemma column_apply (x d) : cget (column f hf x) d = f d x :=
  getColumn f hf ..

end

section
variable [Dial] [Grid] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `printPage` as a process. -/
def pressPage : Process (Page E) (CCad E) where
  send := {
    toFun := printPage
    map_add' _ _ := MCad.ext fun _ => by simp [print_apply]
    map_smul' _ _ := MCad.ext fun _ => by simp [print_apply]; exact smul_comm .. }
  ni := ni_print

end

variable [p : Params]

/-! ## Places in the anchor schedule -/

lemma I_col {t} (ht : t ∈ I) : t.col ∈ Icc 0.144 (0.30 - margin.col) := by
  have tm := moderate_I ht
  have lo := (Hyper.moderate_ofScientific ..).col_le tm ht.1
  have hi := tm.col_le moderate_right ht.2.le
  rw [Hyper.col_ofScientific] at lo
  rw [right, (Hyper.moderate_ofScientific ..).col_sub moderate_margin, Hyper.col_ofScientific] at hi
  exact ⟨lo, hi⟩

lemma I_dawn {t} (ht : t ∈ I) : t.col ∈ Anchor.dawn :=
  Icc_subset_Icc (by norm_num)
    (sub_le_self _ (moderate_margin.col_nonneg margin_pos.le)) (I_col ht)

/-! ## Scanning a page -/

section
lemma plain_integral (h : H) : ‖MCad.ii 0 1 h‖ ≤ ‖h‖ :=
  shrinks_norm ((MCad.opNorm_ii_le ..).trans (by simp)) h

variable [Dial] [Grid]

omit p in
lemma probe_le (d t) : ‖probe d t‖ ≤ 1 :=
  (MCad.norm_apply_le ..).trans (norm_probe d)

abbrev charge := w.col⁻¹

lemma probe_post (A : FieldsAt →L[𝓡] FieldsAt) (hA : NearlyInternal A) (h : H) (d) :
    MCad.ii 0 1 (probe d •ₜ MCad.postCLM A hA h) = A (MCad.ii 0 1 (probe d •ₜ h)) :=
  MCad.ii_map (ILinear.clm A) (fun _ _ => by
    rw [MCad.overlay_apply, MCad.overlay_apply, MCad.postCLM_apply, map_smul])

section
variable [Spaced]

lemma dose_I {t} (ht : dose t ≠ 0) : t ∈ I :=
  Spaced.zone_I (cell_lt _) (band_subset _ (here ht))

lemma probe_I {d t} (ht : probe d t ≠ 0) : t ∈ I :=
  Spaced.zone_I (cell_lt _) (there ht)

lemma norm_charge : ‖charge‖ = Real.exp rate := by
  rw [charge, norm_inv, Spaced.price, Real.exp_neg, inv_inv]

lemma w_ne : w.col ≠ 0 :=
  norm_ne_zero_iff.mp (Spaced.price.symm ▸ (Real.exp_pos _).ne')

end

variable [HarmCol]

/-- Scan by normalized moments, keeping positive degrees. -/
def scan : Process H Sheet :=
  column (fun d => charge • (P.comp (MCad.ii 0 1)).toLinearMap.comp (layer (probe d)).send) (by
    have a := (ni_overlay (E := HighJet)).after
      (f := fun z : H × Tag => (probe z.2, z.1))
      ((ni_probe.after (f := Prod.snd) (NearlyInternalOn.id.snd)).prod NearlyInternalOn.id.fst)
        (S := univ)
    exact (NearlyInternalOn.const charge).smul (ni_P.after ((MCad.iLinear_ii 0 1).ni.after a)))

lemma scan_apply (h d) :
    cget (scan h) d = charge • P (MCad.ii 0 1 (probe d •ₜ h)) := column_apply ..

lemma positive_scan (h) : Positive (scan h) :=
  fun d => by rw [scan_apply, map_smul, P_P]

/-- History of positive-degree parts of a history. -/
def stripP := MCad.postCLM P ni_P

omit [Dial] [Grid] in
lemma stripP_apply (h : H) (t) : stripP h t = P (h t) :=
  MCad.postCLM_apply ..

lemma scan_inside (h d) :
    cget (scan h) d = charge • MCad.ii 0 1 (probe d •ₜ stripP h) := by
  rw [scan_apply, stripP, probe_post]

variable [Spaced]

lemma scan_congr {h k : H} (he : EqOn h k I) : scan h = scan k :=
  ColArray.ext fun d => by
    have e : probe d •ₜ h = probe d •ₜ k := MCad.ext fun t => by
      rw [MCad.overlay_apply, MCad.overlay_apply]
      by_cases ht : probe d t = 0
      · rw [ht, zero_smul, zero_smul]
      · rw [he (probe_I ht)]
    rw [scan_apply, scan_apply, e]

lemma scan_price (h d) :
    ‖cget (scan h) d‖ ≤ Real.exp rate * ‖MCad.ii 0 1 (probe d •ₜ h)‖ := by
  rw [scan_apply, norm_smul, norm_charge]
  gcongr
  exact shrinks_norm norm_P _

lemma scan_le (h) : ‖scan h‖ ≤ Real.exp rate * ‖h‖ := by
  refine ColArray.norm_le_iff.mpr (fun d => (scan_price ..).trans ?_)
  gcongr
  refine (plain_integral _).trans (MCad.norm_le fun t => ?_)
  rw [MCad.overlay_apply, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (probe_le ..)).trans (MCad.norm_apply_le ..)

end

/-! ## Restoring at a station -/

section
variable [HarmonicTransfer.FarApart] [HarmCol] [HarmColShift] [HarmColRecovery]

open VJet

lemma resize_project (z x) :
    resize (project (HarmonicTransfer.Rc⁻¹ • z) x) = project (rm⁻¹ • z) (resize x) := by
  rw [project_apply, map_sub, resize_const, project_apply, eval_resize]
  rfl

lemma resize_P (x) : resize (P x) = P (resize x) := by
  simpa only [smul_zero] using resize_project 0 x

/-- Scanning after resizing agrees entrywise with resizing the page. -/
lemma scan_resize [Dial] [Grid] (h d) :
    resize (cget (scan h) d) = cget (scan (resizeH h)) d := by
  rw [scan_apply, scan_apply, map_smul, resize_P, resizeH, probe_post]

end

/-- Two apertures storing jet histories. -/
inductive Lens | wide | narrow
open Lens

def radius : Lens → 𝓡
  | wide => HarmonicTransfer.Rc
  | narrow => rm

section
variable [HarmCol] [Anchor]

/-- Scaled anchor for restoration, using the low (slowly varying) extension. -/
def station (b : Lens) (s : 𝓡) := (radius b)⁻¹ • Anchor.low s

/-- Restore the constant, forcing evaluation zero at the anchor. -/
def R (b : Lens) (s : 𝓡) := project (station b s)

lemma R_P (b s x) : R b s (P x) = R b s x := proj_twice ..

lemma P_R (b s x) : P (R b s x) = P x := proj_twice ..

lemma resize_R [HarmonicTransfer.FarApart] [HarmColShift] [HarmColRecovery] (s x) :
    resize (R wide s x) = R narrow s (resize x) :=
  resize_project (Anchor.low s) x

variable [Anchor.Afford]

lemma regular_R (b) : Regular (fun u : 𝓡 × FieldsAt => R b u.1 u.2) := by
  have r := (RegularOn.const ((radius b)⁻¹)).smul Anchor.Afford.reg
  have x : Regular (Prod.snd : 𝓡 × FieldsAt → FieldsAt) := by fun_prop
  exact x.sub ((NearlyInternal.RegOn.ceval x (r.after (by fun_prop))).clm _)

lemma moves_R (b) : Moves (fun t => (R b t).toLinearMap) :=
  (regular_R b).ni.mono (subset_univ _)

omit [HarmCol] in
lemma station_wide {t} (ht : t ∈ I) :
    station wide t.col = HarmonicTransfer.Rc⁻¹ • Anchor.p t.col := by
  rw [Anchor.Afford.agrees (I_dawn ht)]; rfl

lemma restore_eq {f} (hf : Registry.Anchored f) {t} (ht : t ∈ I) :
    R wide t.col (f t) = f t := by
  rw [R, station_wide ht, project_apply]
  change f t - VJet.cconstant _ (evalWide (f t) (Anchor.p t.col)) = _
  rw [hf _ (Ball.I_stamp ht), map_zero, sub_zero]

/-- Restoration has no jet cost at these slow scales: evaluation is on the unit ball. -/
lemma jet_R [HarmonicTransfer.FarApart] (b) {f : 𝓡 → FieldsAt} {s : 𝓡} {A : ℝ} {dirs : Set 𝓡}
    (hd : dirs ⊆ cheap) (hf : JetBound dirs f s A) :
    JetBound dirs (fun t => R b t (f t)) s A := by
  have k : JetBound dirs (station b) s 1 :=
    ((JetBound.const _).smul ((Anchor.Afford.jet s).mono_set hd)).mono
      (by cases b <;> rw [radius] <;> trop)
  have j := NearlyInternal.CJet.ceval hf k
  exact (hf.sub (j.clm _)).mono (max_le le_rfl
    (mul_le_of_le_one_left hf.nonneg (VJet.norm_cconstant _)))

lemma R_le [HarmonicTransfer.FarApart] (b s x) : ‖R b s x‖ ≤ ‖x‖ :=
  (jet_R b (s := s) (Subset.refl _) (JetBound.const x)).norm

/-! ## The write -/

variable [Dial] [Grid] [Spaced]

/-- Write: print the page with restoration. -/
def write (b : Lens) : Process Sheet H :=
  (Process.move (moves_R b)).comp pressPage

lemma write_apply (b a t) :
    write b a t = R b t.col (printPage a t) := by
  rw [write, Process.comp_act, Process.move_act]
  change R b (clip t) (printPage a t) = _
  by_cases h : dose t = 0
  · rw [print_apply, h, zero_smul, map_zero, map_zero]
  · rw [clip_eq (stamp_days (Ball.I_stamp (dose_I h)))]

lemma write_zero (b a) {t} (ht : dose t = 0) : write b a t = 0 := by
  rw [write_apply, print_apply, ht, zero_smul, map_zero]

lemma write_off (b a) {t} (ht : t ∉ I) : write b a t = 0 :=
  write_zero _ _ (not_not.mp (mt dose_I ht))

lemma write_spot [HarmonicTransfer.FarApart] (b a t) : ‖write b a t‖ ≤ ‖cget a (spot t)‖ := by
  rw [write_apply, print_apply]
  refine (R_le ..).trans ?_
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_dose _)

lemma satin_write [HarmonicTransfer.FarApart] {a : Sheet} {A} (ha : ‖a‖ ≤ Real.exp A) (b) :
    Satin (write b a) (Real.exp A) := by
  obtain ⟨v, r, tr, j⟩ := (trace_print Spaced.price ha).mono (show _ ≤ p.S 203 by separate)
  refine ⟨fun s => R b s (v s), (regular_R b).after (f := fun s => (s, v s)) (RegularOn.id.prod r),
    fun t ht => by rw [write_apply, tr _ ht],
    fun s => jet_R b (f := v) ?_ (j s)⟩
  intro x h
  change ‖x‖ ≤ _
  exact le_trans h (by trop [])

lemma anchored_write (a) : Registry.Anchored (write wide a) := by
  intro t _
  by_cases h : t ∈ I
  · rw [write_apply, R, station_wide h]
    exact eval_project ..
  · rw [write_off _ _ h]; exact VJet.ceval_zero ..

lemma beat_write [Beacon] [Beacon.Price] (b a) : Beacon.beat (write b a) = 0 := by
  rw [← map_zero Beacon.beat]
  refine Beacon.Price.congr fun t ht => ?_
  rw [MCad.zero_apply, write_off]
  intro h
  exact ht.2.not_ge (le_trans (by norm_num [left]) h.1)

/-- Exact on the full positive-degree page; reduce to `print_identity`
by bringing `P` inside, killing restoration. -/
lemma scan_write {a} (ha : Positive a) (b) : scan (write b a) = a := by
  have s : stripP (write b a) = printPage a :=
    MCad.ext fun _ => by rw [stripP_apply, write_apply, P_R, print_apply, map_smul, ha]
  exact ColArray.ext fun d => by
    rw [scan_inside, s, print_identity, charge, inv_smul_smul₀ w_ne]

/-- Also exact with intervening registration: this write misses the beacon
and is already anchored. -/
lemma scan_registered [Beacon] [Beacon.Price] [Registry] [Score] [Registry.Law]
    {a} (ha : Positive a) :
    scan (Registry.y (write wide a)) = a := by
  have e := Registry.Law.fixed (beat_write ..) (anchored_write a)
  exact (scan_congr (e.mono Ball.I_stamp)).trans (scan_write ha wide)

end

/-! ## Toll charges -/

section
variable [Dial] [Grid] [Cuts] [Weight] [Tolls]

def due (d) := if Whole d then toll d else 0

omit p in
lemma ni_due : NearlyInternal due := by
  have a : NearlyInternal (fun n : Hyper ℕ => n + 1) := by ni_hyper
  have c : NearlyInternalOn Whole univ := NearlyInternalOn.cut_lt
    (a.after ni_cell) (NearlyInternalOn.const _)
  exact c.ni_ite .mv (Tolls.ni.mono (subset_univ _)) (NearlyInternalOn.const _)

omit p in
lemma due_bound (d) : ‖due d‖ ≤ ‖toll d‖ := by unfold due; split <;> simp

/-- Resize to narrow and multiply by the weight; **zero** the last cell
(which the codec need not recover). -/
def bill : Process Sheet Sheet :=
  column (fun d => due d • (resize.comp (cgetL d)).toLinearMap) (by
    have a : NearlyInternal (fun z : Sheet × Tag => resize (cget z.1 z.2)) :=
      (ILinear.clm _).ni.after ni_cget
    exact (ni_due.after NearlyInternalOn.id.snd).smul a)

lemma bill_apply (a d) :
    cget (bill a) d = due d • resize (cget a d) :=
  column_apply ..

variable [Weight.OK]

lemma toll_lo (d) : 1 ≤ ‖toll d‖ := (Weight.OK.lo _).trans (Tolls.pay d _ (roof_mem _))

lemma toll_ne (d) : toll d ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (toll_lo d))

abbrev budget := Real.exp (1.02 * Expo.visc)

/-- Offset coefficients: divide by toll. -/
def net : Process Sheet Sheet :=
  column (fun d => (toll d)⁻¹ • (cgetL d).toLinearMap) (by
    have a := Tolls.ni.inv (fun _ _ => toll_ne _)
    exact (a.after NearlyInternalOn.id.snd).smul ni_cget)

lemma net_apply (a d) : cget (net a) d = (toll d)⁻¹ • cget a d :=
  column_apply ..

lemma net_le (a) : ‖net a‖ ≤ ‖a‖ :=
  ColArray.norm_le_iff.mpr fun d => by
    rw [net_apply]
    trop [norm_cget_le a d, toll_lo d]

variable [HarmonicTransfer.FarApart]

lemma toll_budget (d) : ‖toll d‖ ≤ budget := by
  trop [Tolls.bill d, Weight.OK.hi (roof (cell d)), Weight.OK.lo (roof (cell d))]

lemma bill_budget [HarmColShift] {a} (ha : ‖a‖ ≤ 1) : ‖bill a‖ ≤ budget :=
  ColArray.norm_le_iff.mpr fun d => by
    rw [bill_apply]
    trop [norm_cget_le a d, ha, norm_resize_le_one, (due_bound d).trans (toll_budget d)]

end

/-! ## The beacon -/

lemma satin_le {h : H} {A : ℝ} (hh : Satin h A) (hn : 0 ≤ A)
    (hoff : ∀ t ∉ Ioo (0.104 : Hyper ℝ) 0.31, h t = 0) : ‖h‖ ≤ A :=
  MCad.norm_le fun t => by
    by_cases ht : t ∈ Ioo (0.104 : Hyper ℝ) 0.31
    · exact hh.norm ((Hyper.moderate_ofScientific ..).of_le
        (le_trans (by norm_num) ht.1.le) ht.2.le)
    · rwa [hoff t ht, norm_zero]

open Process

section
variable [Beacon] [Beacon.Price]

/-- Read σ. -/
def indicial : Process H 𝓡 :=
  fst.comp (fst.comp (snd.comp (.ofCLM Beacon.Price.ni)))

lemma indicial_eq (k) : indicial k = (Beacon.beat k).sigma := rfl

lemma chime_off {t} (h : t ∉ Ioo (0.104 : Hyper ℝ) 0.31) : Beacon.chime t = 0 :=
  Beacon.Price.chime_off <| fun hx =>
    h ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans (by norm_num)⟩

variable [HarmonicTransfer.FarApart]

lemma satin_chime : Satin Beacon.chime (stepFee 545) := by
  obtain ⟨f, r, tr, j⟩ := Beacon.Price.chime_regular
  exact ⟨f, r, tr, fun s => (j s).mono_ball (Real.exp_le_one_iff.mpr (by separate))⟩

lemma chime_le : ‖Beacon.chime‖ ≤ stepFee 545 :=
  satin_le satin_chime (Real.exp_nonneg _) (fun _ => chime_off)

end

/-! ## Wide scan through registration -/

variable [Dial] [Grid] [HarmCol]

section
variable [Anchor] [Beacon] [Registry] [Score] [Registry.Law]

/-- Scan the registered history. -/
def inspect := scan.comp (.ofCLM Registry.Law.ni)

lemma inspect_eq (k) : inspect k = scan (Registry.y k) := rfl

lemma inspect_pos (k) : Positive (inspect k) := positive_scan (Registry.y k)

lemma inspect_le [Spaced] (k) : ‖inspect k‖ ≤ Real.exp rate * stepFee 547 * ‖k‖ := by
  rw [inspect_eq]
  trop [scan_le (Registry.y k), Registry.Law.y_norm]

end

/-! ## Packing and unpacking via the codec -/

variable [Width] [Codec]

/-- Scalar coordinate upon unpacking. -/
def code := fst.comp (.ofCLM Codec.ni_unpack)

/-- Page coordinate upon unpacking. -/
def page := snd.comp (.ofCLM Codec.ni_unpack)

lemma code_pack (x) : code (pack x) = x.1 := Codec.scalar x
lemma page_pack (x d) (hd : Whole d) : cget (page (pack x)) d = P (cget x.2 d) :=
  Codec.at_cell x d hd
lemma pack_id (u) : pack (code u, page u) = u := Codec.section_id u

lemma page_pos (u) : Positive (page u) := Codec.positive u

lemma pack_le {x a B} (hx : ‖x‖ ≤ B) (ha : ‖a‖ ≤ B) : ‖pack (x, a)‖ ≤ B :=
  (shrinks_norm Codec.norm_pack _).trans (max_le hx ha)

lemma decode_le {u : U} (hu : ‖u‖ ≤ 1) : ‖code u‖ ≤ 1 ∧ ‖page u‖ ≤ 1 :=
  max_le_iff.mp ((shrinks_norm Codec.norm_unpack u).trans hu)

/-! ## Instruments -/

variable [Beacon]

/-- Write the scalar to a wide history, for the actuator. -/
def bell := code.smulRight Beacon.chime

lemma bell_eq (u) : bell u = code u • Beacon.chime := rfl

lemma bell_le [Beacon.Price] [HarmonicTransfer.FarApart]
    {u} (hu : ‖u‖ ≤ 1) : ‖bell u‖ ≤ stepFee 545 := by
  rw [bell_eq]
  trop [(decode_le hu).1, chime_le]

variable [Anchor] [Registry] [Score] [Registry.Law]

/-- Remaining page needed after `bell`. -/
def supplement := page - inspect.comp bell

lemma supplement_eq (u) : supplement u = page u - inspect (bell u) := rfl

lemma supplement_pos (u) : Positive (supplement u) :=
  fun d => by rw [supplement_eq, cget_sub, map_sub, page_pos u d, inspect_pos _ d]

lemma supplement_le [Beacon.Price] [Spaced] [HarmonicTransfer.FarApart] {u} (hu : ‖u‖ ≤ 1) :
    ‖supplement u‖ ≤ stepFee 548 := by
  rw [supplement_eq]
  trop [(decode_le hu).2, bell_le hu, inspect_le (bell u)]

/-! ### Assembly -/

variable [Anchor.Afford] [Beacon.Price]
variable [Cuts] [Weight] [Weight.OK] [Tolls]

abbrev fee := cpowN (0.005 * Expo.visc)

def recorder := (ofCLM Codec.ni_pack).comp (indicial.prod inspect)
def embedder := (ofCLM Codec.ni_pack).comp ((code.smulRight fee).prod (bill.comp page))
def supplier := (code.smulRight fee⁻¹).prod
  ((layer φ).comp ((write narrow).comp (net.comp page)))
def actuator := bell + (write wide).comp supplement

/-- Instrument assembled from these processes. -/
@[implicit_reducible] def press : Instrument where
  extract := recorder.toCLM
  embed := embedder.toCLM
  offset := supplier.toCLM
  beta := actuator.toCLM

lemma extract_eq (k) : press.extract k = pack (indicial k, inspect k) := rfl
lemma embed_eq (u) : press.embed u = pack (fee * code u, bill (page u)) := by rw [mul_comm]; rfl
lemma offset_fee (u) : (press.offset u).1 = fee⁻¹ * code u := by rw [mul_comm]; rfl
lemma offset_layer (u) : (press.offset u).2 = φ •ₜ write narrow (net (page u)) := rfl
lemma beta_eq (u) : press.beta u = bell u + write wide (supplement u) := rfl

/-! ### Algebra -/

lemma extract_beta_id [Spaced] (u) : press.extract (press.beta u) = u := by
  have s : indicial (press.beta u) = code u := by
    rw [indicial_eq, beta_eq, map_add, beat_write, add_zero, bell_eq, map_smul,
      Beacon.Price.chime_beat]
    exact mul_one _
  rw [extract_eq, s, beta_eq, Process.act_add, inspect_eq (write wide _),
    scan_registered (supplement_pos u), supplement_eq, add_sub_cancel, pack_id]

def send (k : H) := press.embed (press.extract k)
def clamp (k : H) := press.offset (send k)

lemma send_eq (k) : send k = pack (fee * indicial k, bill (inspect k)) := by
  have z : bill (page (pack (indicial k, inspect k))) = bill (inspect k) :=
    ColArray.ext fun d => by
      rw [bill_apply, bill_apply]
      by_cases hd : Whole d
      · rw [page_pack _ _ hd, inspect_pos k d]
      · rw [due, ite_eq_right hd, zero_smul, zero_smul]
  rw [send, embed_eq, extract_eq, code_pack, z]

lemma scalar (k) : (clamp k).1 = (Beacon.beat k).sigma := by
  rw [clamp, offset_fee, send_eq, code_pack,
    inv_mul_cancel_left₀ (cpowN_pos _).ne', indicial_eq]

section
variable [HarmColRecovery] [HarmonicTransfer.FarApart] [HarmColShift]

lemma at_port (k d) (hd : Whole d) :
    cget (net (page (send k))) d = resize (cget (inspect k) d) := by
  rw [net_apply, send_eq, page_pack _ _ hd, bill_apply, due, ite_eq_left hd,
    map_smul, inv_smul_smul₀ (toll_ne d), ← resize_P, inspect_pos k d]

/-- Go through the port and back: this writes the scanned page
at narrow aperture, with gate φ. -/
lemma clamped [Spaced] (k t) :
    (clamp k).2 t = φ t • resize (write wide (inspect k) t) := by
  rw [clamp, offset_layer, MCad.overlay_apply]
  by_cases hz : φ t = 0
  · rw [hz, zero_smul, zero_smul]
  by_cases ht : dose t = 0
  · rw [write_zero _ _ ht, write_zero _ _ ht, map_zero]
  rw [write_apply, write_apply, resize_R, print_apply, print_apply, map_smul resize]
  rw [at_port]
  -- This must be a full cell, since the last cell writes only outside φ.
  by_contra! ge
  have eq := le_antisymm (Hyper.hsucc_le (cell_lt (spot t))) ge
  exact hz (Spaced.clear eq _ (here ht))

end

/-! ### More budgets and regularity -/

variable [HarmonicTransfer.FarApart]

lemma embed_norm [HarmColShift] : ‖press.embed‖ ≤ budget := by
  refine copNorm_le_of_unit (Real.exp_nonneg _) (fun u hu => ?_)
  obtain ⟨hc, ha⟩ := decode_le hu.le
  rw [embed_eq]
  exact pack_le (by trop [hc]) (bill_budget ha)

variable [Spaced]

lemma launch : letI := press; Launch := by
  let := press
  constructor
  · intro u t h
    rw [beta_eq, MCad.add_apply, bell_eq, MCad.smul_apply, chime_off h,
      smul_zero, zero_add, write_off]
    exact fun hx => h ⟨lt_of_lt_of_le (by norm_num [left]) hx.1,
      hx.2.trans (right_lt.trans (by norm_num))⟩
  · intro u hu
    obtain ⟨f, r, tr, j⟩ := satin_chime
    obtain ⟨g, s, tg, k⟩ := satin_write (supplement_le hu) wide
    rw [beta_eq, bell_eq]
    refine ⟨_, ((RegularOn.const (code u)).smul r).add s, fun t ht => ?_, fun t => ?_⟩
    · rw [MCad.add_apply, MCad.smul_apply, tr t ht, tg t ht]
    · exact (((JetBound.const _).smul (j t)).add (k t)).mono (by trop [(decode_le hu).1])

lemma beta_norm : ‖press.beta‖ ≤ stepFee 548 := by
  let := press
  have : Launch := launch
  exact copNorm_le_of_unit (Real.exp_nonneg _) (fun u hu =>
    satin_le (Launch.satin u hu.le) (Real.exp_nonneg _) (fun _ => Launch.support u))

/-! ### The offset -/

lemma weighted {u} (hu : ‖u‖ ≤ 1) (t) :
    G t * ‖(press.offset u).2 t‖ ≤ 1 := by
  rw [offset_layer, MCad.overlay_apply]
  by_cases h : dose t = 0
  · rw [write_zero _ _ h, smul_zero, norm_zero, mul_zero]
    exact zero_le_one
  have w := write_spot narrow (net (page u)) t
  rw [net_apply] at w
  trop [w, Weight.OK.lo t, Tolls.pay _ _ (here h),
    (norm_cget_le _ (spot t)).trans (decode_le hu).2,
    (MCad.norm_apply_le _ t).trans norm_φ_le]

omit [Spaced] in
lemma scalar_fee {u} (hu : ‖u‖ ≤ 1) :
    ‖(press.offset u).1‖ ≤ Real.exp (-0.005 * Expo.visc) := by
  rw [offset_fee]
  trop [(decode_le hu).1]

lemma offset_norm : ‖press.offset‖ ≤ 1 := by
  refine copNorm_le_of_unit zero_le_one (fun u hu => max_le
    ((scalar_fee hu.le).trans (by trop []))
    (MCad.norm_le (fun t => ?_)))
  trop [weighted hu.le t, Weight.OK.lo t]

lemma offer : letI := press; Offer := by
  let := press
  refine ⟨fun _ => scalar_fee, fun _ => weighted, ?_, ?_, ?_⟩
  · intro u t h
    rw [offset_layer, MCad.overlay_apply, h, zero_smul]
  · intro u
    have z : dose tg = 0 := not_not.mp (fun h => Tolls.avoid _ (here h))
    rw [offset_layer, MCad.overlay_apply, write_zero _ _ z, smul_zero]
  · intro u hu
    have h := (net_le _).trans (decode_le hu).2
    rw [← Real.exp_zero] at h
    have f := satin_write h narrow
    rw [Real.exp_zero] at f
    rw [offset_layer]
    exact (taper_φ.mono (show _ ≤ p.S 203 by separate)).mul f

end StableCascade.Tests.Stamp

end

end OAI.MathematicalPhysics.NavierStokes
