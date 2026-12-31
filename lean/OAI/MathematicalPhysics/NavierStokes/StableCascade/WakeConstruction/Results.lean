module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Script
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Receipt
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Clip
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Activation results

`Awards`: on the isolated final writing gate, after programming.
`Results`: through ignition, with an inserted signal.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.WakeConstruction

@[expose] public section

open Analysis.AsymptoticField RegularStages CapsuleExposure Activation
open scoped FastCol

variable [Scale] [p : Params] [Width] [Screens] [Activation.Script] [Palette]

class Awards : Prop where
  awake {x} : Palette.run.Ok x → Awake x.2.2 (Palette.run.out x).2
  paints : Paints Dose

class Results [Gates] : Prop where
  receipt : Receipt Dose

/-- Writing response to a pure cue column (for calibration). -/
theorem Awards.tune [Separated p] [Awards] {a w z f M}
    (run : Palette.run.At ⦗a, w, z⦘ ⦗f, M⦘)
    (hw : w.vel = 0) (ha : ∀ t ∈ intakes, SmTime.trace a.vel.1 t = 0)
    (hb : a.vel.2.2 = 0) (hz : ‖z.vel‖ ≤ request) :
    Dose z.vel M.vel ∧ ‖f.vel‖ ≤ Real.exp (-Expo.visc) := by
  obtain ⟨hf, hM⟩ := (Awards.paints run).bright
    (by rw [hw, norm_zero]; trop []) hz
    (fun t ht => by rw [ha t ht, norm_zero, mul_zero]; trop [])
    (by rw [hb, norm_zero]; trop [])
  refine ⟨hM _ (by rw [sub_self, norm_zero]; trop []), ?_⟩
  rw [← SmTime.norm_trace]
  refine MCad.norm_le fun t => ?_
  have h := hf t
  unfold gain at h
  split at h <;> trop [h]

end

/-!
## Combining the writing receipts

Bright case: the ignition sees **only** the very first part of
the environment tangent. The large gain used here leaves the
inscription and bias slopes (from the ignition gates)
under the `notch` price, yielding the desired charge for the Writer.
In the ash case they are actually erased.
-/

open Analysis.AsymptoticField RegularStages CapsuleExposure Activation Set Cost Aura
open scoped FastCol

/-!
### Flash prices in Main replay

Beginning through ignition, on *every* valid replay path through
the gates. These are the probe receipts for the hall gates.
-/

section

variable [Scale] [p : Params] [Width] [Gates]

abbrev fuse := Ico (0.13 : Tm) 0.153

abbrev sparkWind := Real.exp (-Expo.visc - 5 * Expo.memOrd)
abbrev sparkUnit := Real.exp (-5 * Expo.memOrd)
abbrev sparkSend := Real.exp (-Expo.visc - 69 * Expo.memOrd)

structure SparkGrade (a : Sky.X) (v : Cargo.X) (F : Fax.X) (w : (Qty .data).X)
    (q : Cue.X) : Prop where
  emits : Emits fuse F
  quiet : v = 0 → (∀ t ∈ Ico 0.13 0.144, SmTime.trace a.1 t = 0) →
    a.2.1 = 0 → ∀ t < 0.144, SmTime.trace F t = 0
  erases : (∀ t ∈ Ico 0.147 0.153, SmTime.trace a.1 t = 0) →
    a.2.2 = 0 → w = 0 ∧ q = 0
  fee {r : ℝ} : 0 ≤ r → (∀ t ∈ fuse, ‖SmTime.trace a.1 t‖ ≤ r * sparkWind) →
    ‖a.2‖ ≤ r * sparkUnit → ‖v‖ ≤ r * sparkUnit →
    (∀ t, ‖SmTime.trace F t‖ ≤ r * sparkSend) ∧ ‖w‖ ≤ r ∧ ‖q‖ ≤ r

theorem wipe [Return] [Regular] {s a b h w d}
    (hf : (Gates.flash .early s).At ⦗a, b⦘ h)
    (hw : (Gates.wand s.2).At ⦗a, h⦘ w)
    (hd : (Gates.dial .early s.1).At ⦗a, h⦘ d)
    (hv : ∀ t ∈ Ico 0.147 0.153, SmTime.trace a.vel.1 t = 0)
    (hm : a.vel.2.2 = 0) :
    w.vel = 0 ∧ (2 : 𝓡) • ControllerOperation.bias Width.panel d.l.vel = 0 := by
  have hx : FixedDot .early a (.rest a.val) := by
    refine ⟨⟨fun _ _ => rfl, rfl⟩, ⟨fun t ht => ?_, hm⟩⟩
    change _ = SmTime.trace 0 _
    rw [hv t ht, map_zero, MCad.zero_apply]
  have hs := Return.flash hf ((Regular.flash ..).reg.rest hf) hx
  have ew := Return.wand hw ((Regular.wand _).reg.rest hw) hx hs
  have ed := Return.dial hd ((Regular.dial _ _).reg.rest hd) hx hs
  rw [ew, ed]
  exact ⟨rfl, by change (2 : 𝓡) • ControllerOperation.bias Width.panel 0 = 0; rw [map_zero,
    smul_zero]⟩

theorem scout [Bid] [Legacy] [Separated p]
    {r : ℝ} (hr : 0 ≤ r) {a f k x y}
    (hf : (Gates.survey .early k).At ⦗a, f, x⦘ y)
    (ha : SkyFee (r * Cost.e 1) a.vel)
    (hp : ProxyFee (r * Cost.e 1) f.vel)
    (hx : ‖x.vel‖ ≤ r * sparkUnit) :
    ‖y.vel‖ ≤ r * P⁻¹ := by
  obtain ⟨ha', hp', hx'⟩ := Bid.survey.mp hf.ok
  have h := Legacy.survey (w := a) (g := f) k ha' hp'
  rw [← hf.run]
  apply (h.vary (by trop [hr]) ⟨ha, hp⟩ x).trans
  have h₁ := (Pkt.viewAll_le x.vel 0).trans hx
  have h₂ := (Pkt.viewAll_le x.val 0).trans hx'
  trop [hr, h₁, h₂]

section

omit [Width] [Gates]

theorem at_fax (F : Fax.X) (t : Tm) : ‖SmTime.trace F t‖ ≤ ‖F‖ :=
  (MCad.norm_apply_le ..).trans (SmTime.norm_trace F).le

theorem light_fuse {F : Fax.X} (h : ‖F‖ ≤ u 70) (he : Emits fuse F) :
    Light F := by
  intro t
  by_cases ht : t ∈ fuse
  · have hr : rate t = Expo.memOrd := ite_eq_right fun k =>
      not_lt_of_ge (show (0.153 : Tm) ≤ 0.159 by norm_num) (k.1.trans_lt ht.2)
    rw [weather, hr]
    exact (at_fax F t).trans h
  · rw [he t ht, norm_zero]
    exact (Real.exp_pos _).le

theorem times {e h : Dot Fax.X} (he : Timed 0.130 0.147 e) (hh : Timed 0.147 0.153 h) :
    Emits fuse (e.val + h.val) ∧ Emits fuse (e.vel + h.vel) := by
  have h₁ : Ico 0.130 0.147 ⊆ fuse := Ico_subset_Ico (by norm_num) (by norm_num)
  have h₂ : Ico 0.147 0.153 ⊆ fuse := Ico_subset_Ico (by norm_num) le_rfl
  constructor
  · intro t ht
    rw [map_add, MCad.add_apply, he.val (mt (@h₁ t) ht), hh.val (mt (@h₂ t) ht), add_zero]
  · intro t ht
    rw [map_add, MCad.add_apply, he.vel (mt (@h₁ t) ht), hh.vel (mt (@h₂ t) ht), add_zero]

end

theorem spark_paid [Separated p] [Regular] [Return] [Shots] [Legacy]
    [Bid] [Award] [Clipped] ⦃s a v F w q⦄ : Spark s a v F w q →
    Light F.val ∧ Emits fuse F.val ∧ SparkGrade a.vel v.vel F.vel w.vel q := by
  rintro ⟨e, b, h, d, he, hl, hr, hf, hw, hd, rfl, rfl⟩
  obtain ⟨tval, tvel⟩ := times (Clipped.main he) (Clipped.mainFlash hf)
  refine ⟨light_fuse ?_ tval, tval, ⟨tvel, ?_, wipe hf hw hd, ?_⟩⟩
  · change ‖e.val + h.val‖ ≤ _
    rw [← he.val, ← hf.val]
    exact um_add (Award.enter he.ok).norm (Award.flash hf.ok).norm
  · intro hv ha hm t ht
    have ne : t ∉ Ico 0.147 0.153 := fun hh =>
      not_lt_of_ge (show (0.144 : Tm) ≤ 0.147 by norm_num) (hh.1.trans_lt ht)
    have ev : e.vel = 0 := Shots.quiet he (congrArg (fun x => x.2.2) hv) hm
      (fun u hu => ha u ⟨le_trans (by norm_num) hu.1, hu.2⟩)
    change SmTime.trace (e.vel + h.vel) t = 0
    rw [ev, zero_add]
    exact (Clipped.mainFlash hf).vel ne
  · intro r h₀ ha hm hv
    have a₀ : SkyFee (r * Cost.e 1) a.vel :=
      ⟨fun t ht => (ha t ⟨le_trans (by norm_num) ht.1, ht.2⟩).trans (by trop [h₀]),
        hm.trans (by trop [h₀])⟩
    have ev : ‖e.vel‖ ≤ r * Cost.e 1 * u 70 :=
      Shots.enter he a₀
        ((le_max_right ..).trans ((le_max_right ..).trans (hv.trans (by trop [h₀]))))
    have pr : ProxyFee (r * Cost.e 1) e.vel := ev.trans (by trop [h₀])
    have bv : ‖b.vel‖ ≤ r * P⁻¹ :=
      max_le (scout h₀ hl a₀ pr ((le_max_left ..).trans ((le_max_left ..).trans hv)))
        (scout h₀ hr a₀ pr ((le_max_right ..).trans ((le_max_left ..).trans hv)))
    have a₁ : SkyFee r a.vel :=
      ⟨fun t ht => (a₀.velocity t ht).trans (by trop [h₀]), a₀.viscosity.trans (by trop [h₀])⟩
    have hv' := Shots.flash hf a₁ bv
    have ph : ProxyFee r h.vel := hv'.trans (by trop [h₀])
    refine ⟨fun t => (at_fax (e.vel + h.vel) t).trans ?_, Shots.wand hw a₁ ph, ?_⟩
    · trop [h₀, ev, hv']
    · have db := ((ControllerOperation.bias_desc Width.panel).bound d.l.vel).trans
        ((le_max_left ..).trans (Shots.dial hd a₁ ph))
      trop [h₀, db]

end

/-! ### Combined receipt -/

theorem fuse_window : fuse ⊆ window :=
  Ico_subset_Ico le_rfl (by norm_num)

theorem intakes_window : intakes ⊆ window :=
  Ico_subset_Ico (by norm_num) le_rfl

theorem paint_window : paint ⊆ window :=
  Ico_subset_Ico (by norm_num) le_rfl

section
variable [Scale] [p : Params]

theorem emit_add {g f : Fax.X} (hg : Emits fuse g) (hf : Emits paint f) :
    Emits window (g + f) := by
  intro t ht
  rw [map_add, MCad.add_apply, hg t (mt (@fuse_window t) ht),
    hf t (mt (@paint_window t) ht), add_zero]

theorem light_add {g f : Fax.X} (hg : Light g) (hf : Light f) :
    Light (g + f) := by
  intro t
  rw [map_add, MCad.add_apply]
  exact um_add (hg t) (hf t)

variable [Width] {a : Sky.X} {v : Cargo.X} {g : Fax.X}
    {w : (Qty .data).X} {q : Cue.X}

theorem ashErase (h : SparkGrade a v g w q)
    (ha : ∀ t ∈ intakes, SmTime.trace a.1 t = 0) (hb : a.2.2 = 0) :
    w = 0 ∧ q = 0 :=
  h.erases (fun t ht => ha t ⟨ht.1, ht.2.trans (by norm_num)⟩) hb

theorem spark_zero (h : SparkGrade a 0 g w q)
    (ha : ∀ t ∈ fuse, SmTime.trace a.1 t = 0) (hb : a.2 = 0) :
    g = 0 ∧ w = 0 ∧ q = 0 := by
  obtain ⟨hg, rest⟩ := h.fee (r := 0) le_rfl
    (fun t ht => by rw [ha t ht, norm_zero, zero_mul]) (by rw [hb, norm_zero, zero_mul]) (by simp)
  refine ⟨SmTime.trace_ext fun t => ?_, by simpa using rest⟩
  simpa using hg t

section
variable [Separated p]

theorem ashSpark (h : SparkGrade a v g w q)
    (hv : ‖v‖ ≤ Real.exp (Expo.visc + 5.4 * Expo.memOrd))
    (ha : ∀ t ∈ fuse, ‖SmTime.trace a.1 t‖ ≤ allowance)
    (hb : ‖a.2‖ ≤ allowance) (t : Tm) :
    ‖SmTime.trace g t‖ ≤ tiny := by
  obtain ⟨hg, _⟩ := h.fee (Real.exp_pos (Expo.visc + 11 * Expo.memOrd)).le
    (fun t ht => (ha t ht).trans (by trop [])) (hb.trans (by trop []))
    (hv.trans (by trop []))
  exact (hg t).trans (by trop [])

theorem brightSpark (h : SparkGrade a 0 g w q)
    (ha : ∀ t ∈ fuse, gain t * ‖SmTime.trace a.1 t‖ ≤ allowance)
    (hb : ‖a.2‖ ≤ Real.exp (-0.004 * Expo.visc)) :
    (∀ t, gain t * ‖SmTime.trace g t‖ ≤ tiny) ∧ ‖w‖ ≤ notch ∧ ‖q‖ ≤ notch := by
  have hvel t (ht : t ∈ fuse) : ‖SmTime.trace a.1 t‖ ≤ notch * sparkWind := by
    have h := ha t ht
    rw [gain, ite_eq_left (ht.2.trans (by norm_num))] at h
    trop [h]
  obtain ⟨hg, rest⟩ := h.fee (Real.exp_pos _).le hvel (hb.trans (by trop []))
    (by rw [norm_zero]; trop [])
  refine ⟨fun t => ?_, rest⟩
  refine (mul_le_mul_of_nonneg_left (hg t) (Real.exp_pos _).le).trans ?_
  split <;> trop []

variable [Screens] {dS : Cue.X → Wake.X → Prop}

theorem combined {f : Fax.X} {M : Wake.X} {ξ : Cue.X}
    (kEmit : Emits paint f)
    (h : SparkGrade a v g w q) (k : PaintGrade dS a w (q + ξ) f M) :
    SpinGrade dS a v ξ (g + f) M where
  emits := emit_add h.emits kEmit
  quiet hv ha hb t ht := by
    have ht' : t ∉ paint := fun h => ((show (0.144 : Tm) ≤ 0.153 by norm_num).trans h.1).not_gt ht
    rw [map_add, MCad.add_apply, h.quiet hv ha hb t ht, kEmit t ht', add_zero]
  blank hv hξ ha hb := by
    subst v
    obtain ⟨hg, hw, hq⟩ := spark_zero h (fun t ht => ha t (fuse_window ht)) hb
    rw [hg, zero_add]
    exact k.dark hw (by rw [hq, hξ, add_zero])
      (fun t ht => ha t (intakes_window ht)) (by rw [hb]; rfl)
  ash hξ hv ha hb ha' hb' := by
    obtain ⟨hw, hq⟩ := ashErase h ha' hb'
    obtain ⟨hf, hM⟩ := k.dark hw (by rw [hq, hξ, add_zero]) ha' hb'
    rw [hf, add_zero]
    exact ⟨ashSpark h hv (fun t ht => ha t (fuse_window ht)) hb, hM⟩
  bright hv ha hb hξ := by
    subst v
    obtain ⟨hg, hw, hq⟩ := brightSpark h (fun t ht => ha t (fuse_window ht)) hb
    obtain ⟨hf, hM⟩ := k.bright hw
      (um_add (hq.trans (by trop [])) hξ)
      (fun t ht => ha t (intakes_window ht))
      ((le_max_right _ _).trans hb)
    constructor
    · intro t
      rw [map_add, MCad.add_apply]
      refine (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max ..)
        (Real.exp_pos _).le).trans ?_
      rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
      exact max_le (hg t) (hf t)
    · intro ζ hζ
      apply hM
      rw [add_comm q, ← sub_sub]
      exact um_sub hζ (hq.trans (by trop []))

end

variable [Separated p] [Screens] [Gates] [Palette]

theorem bill [Coda] [Paid] [Regular] [Return] [Shots] [Legacy]
    [Bid] [Award] [Clipped] {dS : Cue.X → Wake.X → Prop}
    (paints : Paints dS) : Receipt dS := by
  rintro s zval a v ξ F M ⟨g, w, q, z, f, hs, _, hz, run, rfl⟩
  obtain ⟨light, emits, h⟩ := spark_paid hs
  have k := paints run
  rw [hz] at k
  have time := Coda.writer run
  have eqn : (Palette.run.out _).1 = f.1 := congrArg (fun x => x.1.1) run.2
  refine ⟨light_add light ?_, emit_add emits (fun _ => time.val),
    combined (fun _ => time.vel) h k⟩
  rw [← eqn]
  exact Paid.light run.1

end

public theorem results :
    WStep (CapsuleExposure.Regular Return Shots
      Legacy Bid Award Clipped Coda Paid Awards) (: Results) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  exact ⟨bill Awards.paints⟩

end StableCascade.WakeConstruction

end

end OAI.MathematicalPhysics.NavierStokes
