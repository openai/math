module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Lift.TuningEachSideOfPressureColumn
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.BillsOnJetOnlyBoxes
import OAI.Analysis.AsymptoticField.OpenImage
import OAI.Analysis.AsymptoticField.KSet

/-!
# Program on the clock axis

Read each component via the clamped seek time. No edge error:
the low component stops early, and a high component may remain
constant, not necessarily zero, up to the right clock taper.
Gluing across endpoint clock levels doesn't cost estimates, since
the time profiles are constant near each endpoint (possibly different constants).
This constructs and prices the wave `Track.send`; the sensor/actuator
pickup test comes next (`WaveProof`).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.KernelSynthesis.Lift
open Analysis.AsymptoticField Set PlaneKinematics PressureLaw Matrix
open scoped FastCol Matrix.Norms.Elementwise Quick

open Chart

variable [Scale] [p : Params]

section

/-! ## Seeking on a clock window

Between corresponding endpoint clock levels this has no edge effect;
here we estimate the price of inversion, using the **centered** clock
jets from `Price`.
-/

def above (c : Chart) (k : Fin 2) (t : 𝓡) : Set Event :=
  axis c ∩ {y | c.clock k y.2 t < y.1}

def below (c : Chart) (k : Fin 2) (t : 𝓡) : Set Event :=
  axis c ∩ {y | y.1 < c.clock k y.2 t}

def window (c : Chart) (k) (v) := above c k lo ∩ below c k (cap v)

structure Sampled (c : Chart) (k : Fin 2) (v : Speed) (x : AsymptoticVector3) (z t : 𝓡) : Prop where
  run : t ∈ run v
  above : lo < t → c.clock k x t ≤ z
  below : t < cap v → z ≤ c.clock k x t

/-- Seek playback time, clamped to the run interval. No smoothness
claim at the endpoint clock levels (the time profiles will have stopped
changing nearby). -/
def seek (c : Chart) (k v) (y : Event) :=
  Classical.epsilon (Sampled c k v y.2 y.1)

variable [Separated p]

namespace Stage

variable {c : Chart} {I} (h : Stage c I) (k : Fin 2) (v : Speed)
include h

omit [Separated p] in
lemma open_axis : OpenRep (axis c) :=
  OpenRep.univ.prod h.openU

lemma post {t} (ht : t ∈ wide) :
    RegularOn (fun y : Event => c.clock k y.2 t) (axis c) :=
  (h.clock_tab k t (h.wide_tape ht)).reg.comp RegularOn.id.snd (fun _ hy => hy.2)

lemma open_above {t} (ht : t ∈ wide) : OpenRep (above c k t) := by
  simpa [above, preimage] using h.open_axis.inter_preimage
    (NearlyInternalOn.id.fst.sub (h.post k ht).ni) (OpenRep.Ioi 0)

lemma open_below {t} (ht : t ∈ wide) : OpenRep (below c k t) := by
  simpa [below, preimage] using h.open_axis.inter_preimage
    ((h.post k ht).ni.sub NearlyInternalOn.id.fst) (OpenRep.Ioi 0)

lemma open_window : OpenRep (window c k v) :=
  (h.open_above k lo_wide).inter (h.open_below k (cap_wide v))

variable {x : AsymptoticVector3} {z t u : 𝓡}

lemma clock_lt (hx : x ∈ c.U) (ht : t ∈ wide) (hu : u ∈ wide) (l : t < u) :
    c.clock k x t < c.clock k x u :=
  h.clock_mono k hx (h.wide_tape ht) (h.wide_tape hu) l

lemma sampled (hx : x ∈ c.U) (z) : Sampled c k v x z (seek c k v (z, x)) := by
  apply Classical.epsilon_spec
  rcases le_or_gt z (c.clock k x lo) with l | l
  · exact ⟨_, lo_run v, fun lt => (lt_irrefl _ lt).elim, fun _ => l⟩
  rcases le_or_gt (c.clock k x (cap v)) z with r | r
  · exact ⟨_, cap_run v, fun _ => r, fun lt => (lt_irrefl _ lt).elim⟩
  have ni : NearlyInternalOn (c.clock k x) (uIcc lo (cap v)) :=
    (h.column_clock k hx).ni.mono
      (h.interval.uIcc_subset (h.wide_mem lo_wide) (h.wide_mem (cap_wide v)))
  obtain ⟨t, ht, e, _⟩ := ni.hit l.le r.le
  rw [uIcc_of_le (lo_lt_cap v).le] at ht
  exact ⟨t, ht, fun _ => e.le, fun _ => e.ge⟩

lemma seek_wide (hx : x ∈ c.U) (z) : seek c k v (z, x) ∈ wide :=
  run_wide v (h.sampled k v hx z).run

variable {k v}

lemma seek_le (hx : x ∈ c.U) (ht : t ∈ run v) (l : z ≤ c.clock k x t) :
    seek c k v (z, x) ≤ t := by
  by_contra! gt
  exact (h.clock_lt k hx (run_wide v ht) (h.seek_wide k v hx z) gt).not_ge
    (((h.sampled k v hx z).above (ht.1.trans_lt gt)).trans l)

lemma le_seek (hx : x ∈ c.U) (ht : t ∈ run v) (l : c.clock k x t ≤ z) :
    t ≤ seek c k v (z, x) := by
  by_contra! gt
  exact (h.clock_lt k hx (h.seek_wide k v hx z) (run_wide v ht) gt).not_ge
    (l.trans ((h.sampled k v hx z).below (gt.trans_le ht.2)))

lemma seek_clock (k) (hx : x ∈ c.U) (ht : t ∈ run v) :
    seek c k v (c.clock k x t, x) = t :=
  le_antisymm (h.seek_le hx ht le_rfl) (h.le_seek hx ht le_rfl)

lemma seek_spec {y} (hy : y ∈ window c k v) :
    seek c k v y ∈ Ioo lo (cap v) ∧ c.clock k y.2 (seek c k v y) = y.1 := by
  have g := h.sampled k v hy.1.1.2 y.1
  generalize seek c k v y = t at *
  have l : lo < t := g.run.1.lt_of_ne (by
    rintro rfl
    exact hy.1.2.not_ge (g.below (lo_lt_cap v)))
  have r : t < cap v := g.run.2.lt_of_ne (by
    rintro rfl
    exact hy.2.2.not_ge (g.above (lo_lt_cap v)))
  exact ⟨⟨l, r⟩, le_antisymm (g.above l) (g.below r)⟩

lemma seek_run {y} (hy : y ∈ window c k v) : seek c k v y ∈ run v :=
  Ioo_subset_Icc_self (h.seek_spec hy).1

lemma seek_reg (k v) : RegularOn (seek c k v) (window c k v) := by
  let D := c.U ×ˢ Ioo lo (cap v)
  have o : OpenRep D := h.openU.prod (OpenRep.Ioo ..)
  have mem : Ioo lo (cap v) ⊆ wide := Ioo_subset_Icc_self.trans (run_wide v)
  have sw : RegularOn (fun p => (p.2, p.1)) D := RegularOn.id.snd.prod RegularOn.id.fst
  have cl := (h.reg_clock k).comp sw (fun _ hp => ⟨h.wide_mem (mem hp.2), hp.1⟩)
  let F (z : AsymptoticVector3 × 𝓡) := (z.1, c.clock k z.1 z.2)
  have bij : ∀ z ∈ D, Function.Bijective (fderiv 𝓡 F z) := by
    intro z hz
    apply bijective_fderiv_fiber (p := c.clock k) (cl.diff.differentiableAt (o.isOpen.mem_nhds hz))
    rw [(h.clock_deriv k hz.1 (h.wide_mem (mem hz.2))).hasFDerivAt.fderiv]
    exact mulRight_bijective₀ _ (h.rate_pos k hz.1 (h.wide_tape (mem hz.2))).ne'
  have rg : RegularOn (fun z => (z.1, seek c k v (z.2, z.1))) (F '' D) :=
    (RegularOn.id.fst.prod cl).leftInv o bij fun _ hp =>
      Prod.ext rfl (h.seek_clock k hp.1 (Ioo_subset_Icc_self hp.2))
  have inc : MapsTo (fun y => (y.2, y.1)) (window c k v) (F '' D) := fun y hy =>
    ⟨(y.2, seek c k v y), ⟨hy.1.1.2, (h.seek_spec hy).1⟩, Prod.ext rfl (h.seek_spec hy).2⟩
  exact (rg.comp (RegularOn.id.snd.prod RegularOn.id.fst) inc).snd

end Stage

/-! ### Inversion rates

Clock price `sizeQ` on a large direction set, in particular for time
steps of width `pulse`, is from the clock centered at a fixed time (to
avoid a large offset from history). Show all positive jets of the
seeking time are priced at `stride` on our final axes: time movement
`resolution`, spatial movement `tight`. Through implicit differentiation
we can assume lower orders already have this price. This cheapens the
multilinear terms by at least two factors of `stride / pulse`, which
is enough; the spatial first derivative gets an even better gain. See
`PositiveOrderJetBound.implicit_ball` for a similar estimate with isotropic widths.
-/

/-- Lower bound on the speed. -/
def bottom : Speed → ℝ
  | .low => loss⁻¹ * H ^ 2
  | .high => (cost 690)⁻¹

/-- Target movement of the inverse. -/
abbrev stride (v) := resolution v / bottom v

/-- Ratio pulse/stride. -/
abbrev boost (v) := pulse v / stride v

lemma bottom_pos (v) : 0 < bottom v := by cases v <;> tfast

lemma stride_pos (v) : 0 < stride v := div_pos (resolution_pos v) (bottom_pos v)

lemma stride_le (v) : stride v ≤ pulse v := by cases v <;> tfast

lemma boost_one (v) : 1 ≤ boost v := (one_le_div (stride_pos v)).mpr (stride_le v)

lemma boost_pos (v) : 0 < boost v := zero_lt_one.trans_le (boost_one v)

/-- Two shrink factors in the mixed jet bring us within the resolution. -/
lemma square_gain (v) : sizeQ ≤ boost v ^ 2 * resolution v := by cases v <;> tfast

abbrev both (v) := band (stride v) ×ˢ tight

lemma both_boost {v} {a : 𝓡} (ha : ‖a‖ = boost v) {w} (hw : w ∈ both v) :
    a • w ∈ band (pulse v) ×ˢ strong := by
  refine ⟨?_, coarse_smul (ha.trans_le (by cases v <;> tfast)) (tight_coarse hw.2)⟩
  change ‖a • w.1‖ ≤ _
  rw [norm_smul, ha]
  exact (mul_le_mul_of_nonneg_left hw.1 (boost_pos v).le).trans_eq
    (div_mul_cancel₀ _ (stride_pos v).ne')

/-! ### Nonlinear terms in implicit differentiation -/

section

variable {v : Speed} {F : Event → 𝓡} {p₀ : Event}

lemma upper_terms (h : JetBound (band (pulse v) ×ˢ strong) F p₀ sizeQ)
    (ws) (hw : ∀ w ∈ ws, w ∈ both v) (l : 2 ≤ ws.length) :
    cds univ ws F p₀ ∈ band (resolution v) := by
  obtain ⟨a, n⟩ := exists_norm_col_eq (boost_pos v)
  have m := h.scaled_bound a ws (fun _ he => both_boost n (hw _ he))
  rw [n] at m
  exact le_of_mul_le_mul_left ((m.trans (square_gain v)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (boost_one v) l) (resolution_pos v).le))
    (pow_pos (boost_pos v) _)

lemma spatial_term (h : JetBound (band (pulse v) ×ˢ strong) F p₀ sizeQ)
    {w} (hw : w ∈ tight) :
    dirDerivWithin univ (0, w) F p₀ ∈ band (resolution v) := by
  have pos : 0 < high 0.9 := Real.exp_pos _
  refine (h.dirDerivWithin_of_width _ pos ?_).norm.trans (by cases v <;> tfast)
  intro a n
  refine ⟨?_, coarse_smul n.le (tight_coarse hw)⟩
  simpa using zero_band (pulse_pos v).le

lemma pull_dir (hf : JetBound (band (pulse v) ×ˢ strong) F p₀ sizeQ)
    {q} (ht : HasDerivAt (fun t => F (t, p₀.2)) q p₀.1) (low : bottom v ≤ ‖q‖)
    {a w} (hw : w ∈ tight)
    (billed : dirDerivWithin univ (a, w) F p₀ ∈ band (resolution v)) :
    a ∈ band (stride v) := by
  have d : dirDerivWithin univ (a, 0) F p₀ ∈ band (resolution v) := by
    rw [show (a, (0 : AsymptoticVector3)) = (a, w) - (0, w) by ext <;> simp, dirDerivWithin, map_sub]
    exact um_sub billed (spatial_term hf hw)
  rw [← hf.reg.dirDerivWithin_left, dirDerivWithin_as_smul_deriv, ht.deriv, smul_eq_mul,
    band, mem_ofPred, norm_mul] at d
  exact (le_div_iff₀ (bottom_pos v)).mpr
    ((mul_le_mul_of_nonneg_left low (norm_nonneg _)).trans d)

end

/-- Invertible jet, abstracting the centered clock. -/
private lemma implicit_view {v : Speed} {y : Event} {u F : Event → 𝓡}
    (hu : RegularAt u y)
    (hf : JetBound (band (pulse v) ×ˢ strong) F (u y, y.2) sizeQ)
    {q} (ht : HasDerivAt (fun t => F (t, y.2)) q (u y)) (low : bottom v ≤ ‖q‖)
    (eq : PositiveOrderJetBound (KernelSynthesis.axes v)
      (fun z => F (u z, z.2)) y (band (resolution v))) :
    PositiveOrderJetBound (KernelSynthesis.axes v) (fun z => (u z, z.2)) y (both v) := by
  have hj := lab v y
  refine PositiveOrderJetBound.of_comp_aux
    (hu.prod hj.reg) hf.reg eq (zero_band (resolution_pos v).le)
    (fun _ ha _ hb => um_sub ha hb) (upper_terms hf) fun vs hv hn => ?_
  rw [hu.cdr.cds_prod hj.reg.cdr]
  have m := hj.maps vs hv hn
  exact fun cd_mem => ⟨pull_dir hf ht low m cd_mem, m⟩

/-! ### Putting together -/

namespace Stage

variable {c : Chart} {I} (h : Stage c I) {v : Speed}
include h

/-- Static-time term for centering. Its spatial movement is available
even on coarser directions. -/
lemma departure (k v) {y} (hy : y ∈ axis c) :
    CJetOffset (KernelSynthesis.axes v) (fun z => z.1 - c.clock k z.2 (hand 0)) y (resolution v) := by
  have h₀ := (h.clock_tab k _ (h.wide_tape hand0_wide)).cjet hy.2 trivial
  have b := (slight (h₀.mono (by tfast))).comp ((lab v y).mono tight_coarse)
  exact ((lab_time v y).sub b).mono (max_le le_rfl (by cases v <;> tfast))

omit [Separated p] in
lemma lower (k) {t} (ht : t ∈ run v) {x} (hx : x ∈ c.U) :
    bottom v ≤ ‖rate c k (t, x)‖ := by
  cases v
  · exact (h.window k x hx).dwell t (slow_dwell ht)
  · exact (h.latest k (run_wide _ ht) hx).base

/-- Through the open clock window the seeking substitution maps
workspace scan directions cheaply into playback directions. -/
theorem seek_view {k y} (hy : y ∈ window c k v) :
    PositiveOrderJetBound (KernelSynthesis.axes v)
      (fun z => (seek c k v z, z.2)) y (band (pulse v) ×ˢ tight) := by
  have near := (h.open_window k v).isOpen.mem_nhds hy
  have ht := h.seek_run hy
  have hx := hy.1.1.2
  have t := h.wide_mem (run_wide v ht)
  have d := h.departure k v hy.1.1
  have j := playback_jet (h.centered v k) ht ⟨t, hx⟩
  refine (implicit_view ((h.seek_reg k v).regAt near) j
    ((h.clock_deriv k hx t).sub_const (c.clock k y.2 (hand 0))) (h.lower k ht hx)
    (d.toMap.congr (Filter.eventually_of_mem near ?_))).mono ?_
  · exact fun w hz => congrArg (· - c.clock k w.2 (hand 0)) (h.seek_spec hz).2
  · exact fun _ hw => ⟨le_trans hw.1 (stride_le v), hw.2⟩

end Stage

end

/-! ## Workspace program

We compose with the seek, gluing across window edges where profiles
have settled. -/

/-- Radius for the workspace taper (`length` in norm). -/
abbrev slack := cpowN (2 * p.B 525 + p.S 207.985)

def tailgate (c : Chart) (k) (y : Event) :=
  ccut slack (y.1 - c.clock k y.2 (hand 0))

variable {J : Type}

namespace Track

variable (r : Track J)

def readout (k v j) (y : Event) :=
  r.part k v j (seek r.c k v y, y.2)

/-- Emitted wave. -/
def send : Wave J :=
  fun k v j y => tailgate r.c k y * r.readout k v j y

end Track

/-! ### Tail taper -/

lemma slack_pos : 0 < slack := cpowN_pos _

variable [Separated p]

lemma taper_length {c : Chart} {k x z} (r : tailgate c k (z, x) ≠ 0) :
    ‖z - c.clock k x (hand 0)‖ ≤ length :=
  le_of_not_gt fun gt => r (ccut_eq_zero_of_lt slack_pos
    ((show ‖slack‖ ≤ length by tfast).trans_lt gt))

namespace Stage

variable {c : Chart} {I} (h : Stage c I)
include h

lemma taper (k v) : Tab (c.axesBox v) (tailgate c k) 1 := by
  refine Tab.of_jet ((regular_ccut _).after
    (RegularOn.id.fst.sub (h.post k hand0_wide))) zero_le_one fun y hy => ?_
  apply (cjet_ccut slack_pos _).comp_offset
  exact (h.departure k v hy).mono
    (le_max_of_le_right (by cases v <;> tfast))

lemma full_tailgate (k) {x} (hx : x ∈ c.U) {t} (ht : t ∈ wide) :
    tailgate c k (c.clock k x t, x) = 1 :=
  ccut_eq_one_of_lt slack_pos ((h.latest k ht hx).clock.trans_lt (by tfast))

end Stage

/-! ### Gluing the price -/

omit [Separated p] in
lemma five_wide : hand 5 ∈ wide := dwell_wide (tick_dwell (by norm_num) (by norm_num))

lemma rest_run (v) : rest v ∈ run v :=
  ⟨(hand0_run v).1.trans (hand0_lt_rest v).le, (rest_lt_cap v).le⟩

lemma mute_run (v) : mute ∈ run v :=
  ⟨lo_lt_mute.le, (mute_lt_start.trans start_lt_hand0).le.trans (hand0_run v).2⟩

lemma rest_wide (v) : rest v ∈ wide := run_wide v (rest_run v)

lemma mute_wide : mute ∈ wide := run_wide .low (mute_run .low)

lemma Stage.cover {c I} (h : Stage c I) (k v) :
    axis c ⊆ window c k v ∪ (below c k mute ∪ above c k (rest v)) := by
  rintro ⟨z, x⟩ hy
  rcases lt_or_ge z (c.clock k x mute) with l | l
  · exact .inr (.inl ⟨hy, l⟩)
  rcases le_or_gt z (c.clock k x (rest v)) with r | r
  · exact .inl ⟨⟨hy, (h.clock_lt k hy.2 lo_wide mute_wide lo_lt_mute).trans_le l⟩,
      hy, r.trans_lt (h.clock_lt k hy.2 (rest_wide v) (cap_wide v) (rest_lt_cap v))⟩
  · exact .inr (.inr ⟨hy, r⟩)

abbrev fare := cost 800.3

variable [Index J]

namespace Loaded

variable {r : Track J} {I L} (g : Loaded r I L)
variable (k : Fin 2) (v : Speed)
include g

private lemma price_at {S : Set Event} (o : OpenRep S) (ax : S ⊆ axis r.c)
    {time : Event → 𝓡} (reg : RegularOn time S)
    (t : ∀ y ∈ S, time y ∈ run v)
    (view : ∀ y ∈ S, PositiveOrderJetBound (KernelSynthesis.axes v)
      (fun z => (time z, z.2)) y (band (pulse v) ×ˢ tight))
    (eq : ∀ j, ∀ y ∈ S, r.readout k v j y = r.part k v j (time y, y.2)) :
    Bill (Box.jet S (KernelSynthesis.axes v)) (r.readout k v) fare := by
  have sub : MapsTo (fun y => (time y, y.2)) S (L ×ˢ r.c.U) :=
    fun _ hy => ⟨g.mem (run_wide v (t _ hy)), (ax hy).2⟩
  have b := g.bill k v
  have w := b.store.comp (.const (reg.prod RegularOn.id.snd)) (fun _ => sub)
  refine Bill.congr ⟨w, fun j => Tab.of_jet (w.slice j) (Real.exp_pos _).le ?_⟩
    o.isOpen (fun j y hy => eq j y hy)
  exact fun y hy =>
    (playback_jet (b.tab j) (t y hy) (sub hy)).comp (f := fun z => (time z, z.2)) (view y hy)

/-- Glue on the three opens: inverse clock on the window and constant times
on either side (where profiles have settled). -/
lemma readout_bill : Bill (r.c.axesBox v) (r.readout k v) fare := by
  have h := g.stage
  have a := h.open_window k v
  have b := h.open_below k mute_wide
  have c := h.open_above k (rest_wide v)
  have jconst (t y) := (PositiveOrderJetBound.const t (zero_band (pulse_pos v).le)).prod (lab v y)
  have mid := g.price_at k v a (fun _ hy => hy.1.1)
    (h.seek_reg k v) (fun _ => h.seek_run) (fun _ => h.seek_view)
    (fun _ _ _ => rfl)
  have early := g.price_at k v b inter_subset_left (.const mute)
    (fun _ _ => mute_run v) (fun _ _ => jconst ..) (by
      rintro j ⟨z, x⟩ hy
      have l := h.seek_le hy.1.2 (mute_run v) hy.2.le
      exact (r.early k v j x l).trans (r.early k v j x le_rfl).symm)
  have late := g.price_at k v c inter_subset_left (.const (cap v))
    (fun _ _ => cap_run v) (fun _ _ => jconst ..) (by
      rintro j ⟨z, x⟩ hy
      exact g.stable k v j hy.1.2 (h.seek_wide k v hy.1.2 z)
        (h.le_seek hy.1.2 (rest_run v) hy.2.le))
  exact (mid.union (early.union late b c) a (b.union c)).restrict (.jet (h.cover k v) Subset.rfl)

lemma send_bill : Bill (r.c.axesBox v) (r.send k v) fare :=
  ((Bill.const (g.stage.taper k v)).mul (g.readout_bill k v)).mono (one_mul _).le

/-! ### Playback identity -/

variable (j : J) {x} (hx : x ∈ r.c.U)
include hx

lemma play {t} (ht : t ∈ wide) :
    r.send k v j (r.c.clock k x t, x) = r.part k v j (t, x) := by
  have h := g.stage
  rw [Track.send, h.full_tailgate k hx ht, one_mul, Track.readout]
  change r.part k v j (_, x) = _
  rcases le_total t mute with l | l
  · have a := h.seek_le hx (mute_run v) (h.clock_le k hx ht mute_wide l)
    rw [r.early k v j x l, r.early k v j x a]
  rcases le_total (rest v) t with e | e
  · have a := h.le_seek hx (rest_run v) (h.clock_le k hx (rest_wide v) ht e)
    rw [g.stable k v j hx ht e, g.stable k v j hx (h.seek_wide k v hx _) a]
  rw [h.seek_clock k hx ⟨lo_lt_mute.le.trans l, e.trans (rest_run v).2⟩]

lemma play_wave {t} (ht : t ∈ span) :
    r.send.wave k j x (r.c.clock k x t) = r.normal k j (t, x) := by
  rw [Wave.wave, g.play k .low j hx (span_wide ht), g.play k .high j hx (span_wide ht)]
  exact r.tune k j x ht

/-! ### Air support and reach -/

lemma send_off (s : r.s = true) (z) : r.send k .low j (z, x) = 0 :=
  mul_eq_zero_of_right _ (g.off k j hx (g.stage.seek_wide k .low hx z) s)

variable {k v j} {z : 𝓡}

lemma send_support (nz : r.send k v j (z, x) ≠ 0) :
    r.c.Air k x v z ∧
    (r.s = false → z + reach v ≤ r.c.clock k x (r.focus j - gap 698)) ∧
    (r.s = true → r.c.clock k x (r.focus j + gap 698) + reach v ≤ z) := by
  let t := seek r.c k v (z, x)
  change tailgate r.c k (z, x) * r.part k v j (t, x) ≠ 0 at nz
  obtain ⟨exit, nz⟩ := mul_ne_zero_iff.mp nz
  have h := g.stage
  have sample := h.sampled k v hx z
  have ht : t ∈ wide := run_wide v sample.run
  have active : mute < t := lt_of_not_ge fun l => nz (r.early k v j x l)
  have played : r.c.clock k x t ≤ z := sample.above (lo_lt_mute.trans active)
  have l := (h.clock_le k hx lo_wide ht sample.run.1).trans played
  have guard : t ∉ guard r.s (r.focus j) := fun m => nz (g.stop k v j hx ht m)
  have focus := g.focus j
  refine ⟨⟨taper_length exit, l, ?_⟩, ?_, ?_⟩
  · rintro rfl
    have a : hand 5 ≤ t := le_of_not_ge fun n => nz (r.slow_only k j x n)
    exact (h.clock_le k hx five_wide ht a).trans played
  · intro s
    -- For sensors, also bound z above via an upper bound u on t,
    -- chosen early enough (t < cap, i.e., not on a clamped right tail).
    have aux {u} (hu : u ∈ wide) (tu : t < u) (uc : u ≤ cap v) :
        z + reach v ≤ r.c.clock k x u + reach v :=
      add_le_add ((sample.below (tu.trans_le uc)).trans (h.clock_le k hx ht hu tu.le)) le_rfl
    cases v
    · have e : t < rest .low := lt_of_not_ge fun n => nz (r.low_rest k j x n)
      exact (aux (cap_wide _) (e.trans (rest_lt_cap _)) le_rfl).trans (h.low_reach k hx focus)
    · rw [s] at guard
      exact (aux (before_wide focus) (lt_of_not_ge guard)
        (le_trans (late_guard focus) (rest_lt_cap .high).le)).trans (h.early_reach k hx focus)
  · intro s
    cases v
    · exact (nz (g.off k j hx ht s)).elim
    rw [s] at guard
    exact (h.late_reach k hx focus).trans
      ((h.clock_le k hx (after_wide focus) ht (le_of_not_ge guard)).trans played)

end Loaded

end PressureFeedback.KernelSynthesis.Lift

end

end OAI.MathematicalPhysics.NavierStokes
