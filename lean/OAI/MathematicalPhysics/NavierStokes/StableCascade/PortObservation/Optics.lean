module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColRead
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalRecovery
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PortObservation.PortObservationStage
import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PortObservation
open Analysis.AsymptoticField Set HarmonicTransfer
open scoped FastCol FastVector FastVJet

set_option autoImplicit false

section
variable [Scale] [p : Params]

/-- Common apparatus for either reader. Aperture viewed in slot
coordinates (interior: as an offset from the pole). -/
abbrev Sensor := VJet.Reader

namespace Sensor

/-- Sample offsets used by the reader. -/
def field : Sensor → Set AsymptoticVector3
  | .ball => eye 0
  | .shell => shell

/-- Velocity read at slot coordinates, child reader centered at zero. -/
def scan : Sensor → (AsymptoticVector3 → AsymptoticVector3) → PortJet
  | .ball => readIn 0
  | .shell => readOut

/-- Slot-to-reading-frame velocity unit conversion. -/
def gain : Sensor → 𝓡
  | .ball => Nscl⁻¹
  | .shell => 1

/-- Normalize from `rq` to `Rc`. -/
def zoom : Sensor → PortJet →L[𝓡] PortJet
  | .ball => VJet.cscale (Rc / rq)
  | .shell => VJet.cscaleOut (Rc / rq)

variable (s : Sensor)

def scale := s.gain • s.zoom

/-- Offset in slot from a point in the unit reading ball/shell. -/
def sample (x : AsymptoticVector3) : AsymptoticVector3 := s.gain • (rq • x)

theorem scale_le [FarApart] [HarmColShift] : ‖s.scale‖ ≤ 1 := by
  cases s
  · rw [scale, norm_smul, gain]
    exact (mul_le_mul_of_nonneg_left (VJet.norm_cscale_le ..) (norm_nonneg _)).trans (by tfast)
  · rw [scale, gain, one_smul]
    exact VJet.norm_cscaleOut_le_one (by trop []) _

theorem sample_maps : MapsTo s.sample s.domain s.field := by
  intro x hx
  have h := s.norm_le_one hx
  cases s
  · change ‖_ - 0‖ ≤ _
    rw [sample, gain, sub_zero]; trop [h]
  · change ‖_‖ = ‖rq‖
    rw [sample, gain, one_smul, norm_smul, VJet.norm_cshell hx, mul_one]

theorem field_nonempty : s.field.Nonempty :=
  let ⟨_, hx⟩ := s.domain_nonempty
  ⟨_, s.sample_maps hx⟩

variable {v : AsymptoticVector3 → AsymptoticVector3}

theorem ni_sample (hv : NearlyInternalOn v s.field) : NearlyInternalOn (v ∘ s.sample) s.domain :=
  hv.comp (f := s.sample)
    ((NearlyInternalOn.const _).smul ((NearlyInternalOn.const _).smul .id)) s.sample_maps

theorem scan_eq :
    s.scan v = s.scale (s.apply (p.K 1070) (v ∘ s.sample)) := by
  have e : Slot.rStar / (rq / Nscl) = Rc / rq :=
    div_div_div_cancel_right₀ Slot.Nscl_pos.ne' _ _
  cases s
  · simp only [scan, readIn, zero_add, VJet.cin, e, Function.comp_def, sample, gain,
      smul_smul, ← div_eq_inv_mul]
    rfl
  · simp only [Function.comp_def, sample, scale, gain, one_smul]
    rfl

variable [HarmFrame]

theorem ni_scan {X : Type} {E : ℕ → Type} [Model X E]
    {f : X → AsymptoticVector3 → AsymptoticVector3} {S}
    (hf : NearlyInternalOn (Function.uncurry f) (S ×ˢ s.field)) :
    NearlyInternalOn (fun x => s.scan (f x)) S := by
  have h := hf.comp (S := S ×ˢ s.domain)
    (f := fun p => (p.1, s.sample p.2)) (by unfold sample; fun_prop)
    (fun _ hp => ⟨hp.1, s.sample_maps hp.2⟩)
  simp only [scan_eq]
  exact (s.niOn_apply (p.K 1070) (f := fun x => f x ∘ s.sample) h).clm s.scale

variable [FarApart] [HarmColShift]

theorem window : Window s.scan s.field where
  norm_le hv _ h := by
    rw [s.scan_eq]
    exact (s.scale.le_of_opNorm_le s.scale_le _).trans (by
      rw [one_mul]
      exact s.norm_apply_le (p.K 1070) (s.ni_sample hv) fun _ hx => h _ (s.sample_maps hx))
  sub hu hv := by
    rw [scan_eq, scan_eq, scan_eq, ← map_sub,
      ← s.apply_sub _ (s.ni_sample hu) (s.ni_sample hv)]
    rfl
  smul hu a := by
    rw [scan_eq, scan_eq, ← map_smul, ← s.apply_smul _ (s.ni_sample hu)]
    rfl

end Sensor

private theorem eye_shift (c) : MapsTo (c + ·) (eye 0) (eye c) := by
  intro x hx
  simpa only [eye, mem_ofPred_eq, add_sub_cancel_left, sub_zero] using hx

private theorem ni_shift {c} {u : AsymptoticVector3 → AsymptoticVector3}
    (h : NearlyInternalOn u (eye c)) :
    NearlyInternalOn (u ∘ (c + ·)) (eye 0) :=
  h.comp ((NearlyInternalOn.const _).add .id) (eye_shift c)

theorem readIn_eq (c u) :
    readIn c u = Sensor.scan .ball (u ∘ (c + ·)) := by
  simp only [Sensor.scan, readIn, Function.comp_apply, zero_add]

theorem inward_window [FarApart] [HarmFrame] [HarmColShift] (c) :
    Window (readIn c) (eye c) := by
  rw [funext (readIn_eq c)]
  have w := Sensor.window .ball
  exact {
    sub := fun hu hv => w.sub (ni_shift hu) (ni_shift hv)
    smul := fun hu a => w.smul (ni_shift hu) a
    norm_le hu _ h := w.norm_le (ni_shift hu) fun _ hx => h _ (eye_shift c hx)
  }

open Age in
theorem pole_cost [FarApart] {t} (ht : t ∈ cavity) : ‖pole t‖ ≤ 1 := by
  have hu := slow_of_life (child_mem ht)
  have h := projectsTo_dn hu.moderate.represents
  rw [dn, good.dn_up] at h
  rw [pole, Slot.norm_center, h.col, Age.C.dn, IV.Age.Clock.dn, add_sub_cancel_left]
  trop [hu.norm_col]

theorem Window.linear {R s} (h : Window R s) :
    IsLinearMap 𝓡 (fun b : PacketField => R (SolX.evalLift b)) where
  map_add b c := by
    rw [← h.add (ni_packet b) (ni_packet c)]
    exact congrArg R (funext (SolX.evalLift_add (by decide) b c))
  map_smul a b := by
    rw [← h.smul (ni_packet b)]
    exact congrArg R (funext (SolX.evalLift_smul (by decide) a b))

theorem ni_exterior [HarmFrame] : NearlyInternal exterior :=
  Sensor.ni_scan .shell (ni_eval.mono (subset_univ _))

theorem ni_interior [HarmFrame] :
    NearlyInternal (fun p : AsymptoticVector3 × PacketField => interior p.1 p.2) := by
  simp only [interior, readIn_eq]
  exact Sensor.ni_scan .ball
    (ni_eval.after (NearlyInternalOn.id.fst.snd.prod
      (NearlyInternalOn.id.fst.fst.add NearlyInternalOn.id.snd)))

section Transmission

open VJet Slot

variable [HarmColShift]

private theorem inward_regular [HarmColRecovery] [HarmColAlgebra] (c) (k) :
    readIn c (Slot.regField k) = plunge c k := by
  have eq : (fun x => Slot.regField k (c + x)) =
      ceval (cscale Rc⁻¹ (ctranslate (Rc⁻¹ • c) k)) := by
    funext x
    rw [ceval_cscale, ceval_ctranslate, Slot.regField, smul_add]
  have h : Rc⁻¹ * rStar = Nscl⁻¹ := by
    rw [rStar, div_eq_mul_inv, inv_mul_cancel_left₀ Rc_pos.ne']
  rw [readIn, eq, cin_ceval _ _ (div_pos rq_pos Nscl_pos), ccut_self, cscale_cscale, h]
  rfl

variable [FarApart]

private theorem outward_singular [HarmColOutgoing] [HarmColAlgebra] [HarmCol]
    {c} (hc : ‖c‖ ≤ 1) (j) :
    readOut (singular c j) = rise c j := by
  have h : clen (-(Rc⁻¹ • c)) < Rc⁻¹ * rq := by
    exact col_lt (mul_nonneg (inv_nonneg.mpr Rc_pos.le) rq_pos.le) (by
      rw [norm_clen]
      trop [hc])
  let v := fun x => couter (Nscl • cscaleOut Nscl j) (-(Rc⁻¹ • c) + x)
  have eq : singular c j = fun x => v (Rc⁻¹ • x) := by
    funext x
    unfold v
    rw [couter_smul, couter_cscaleOut _ Nscl_pos, singular, neg_add_eq_sub, ← smul_sub,
      smul_smul, div_eq_mul_inv]
  rw [eq, readOut, cout_scale _ _ _ _ (inv_ne_zero Rc_pos.ne'), inv_mul_cancel₀ Rc_pos.ne']
  unfold v
  rw [cout_couter_shift _ _ h, ccut_self, map_smul]
  rfl

private theorem transfer_norm {c} (hc : ‖c‖ ≤ 1) :
    ‖plunge c‖ ≤ ‖Nscl‖⁻¹ ∧ ‖rise c‖ ≤ ‖Nscl‖⁻¹ ^ 2 := by
  have h : 1 ≤ ‖Nscl‖ := by trop []
  have g : ‖Rc⁻¹ • c‖ ≤ 1 := by trop [hc]
  exact ⟨(norm_cdown_le (p.K 1070) h _).trans (by rw [max_eq_left g, one_pow, mul_one]),
    (norm_cup_le (p.K 1070) h _).trans (by rw [max_eq_left g, one_pow, mul_one])⟩

end Transmission

private theorem ni_singular [FarApart] [HarmCol] {c} (hc : ‖c‖ ≤ 1) (j) :
    NearlyInternalOn (singular c j) shell := by
  refine (NearlyInternalOn.const _).smul
    (NearlyInternal.NearlyInternalOn.couter (NearlyInternalOn.const j)
    ((NearlyInternalOn.const (Nscl / Rc)).smul (NearlyInternalOn.id.sub (.const c))) ?_)
  intro x hx
  refine smul_ne_zero (div_ne_zero Slot.Nscl_pos.ne' Slot.Rc_pos.ne') (sub_ne_zero.mpr ?_)
  rintro rfl
  exact (hc.trans_lt (by tfast : 1 < ‖rq‖)).ne hx

private theorem tape_pole :
    ∃ m : MCad AsymptoticVector3, ∀ t ∈ cavity, m t = pole t := by
  have ni : NearlyInternalOn Slot.center (uIcc 1 Age.C.last) :=
    ((NearlyInternalOn.const _).sub .id).smul (.const _)
  refine ⟨_, fun t ht => MCad.traces_ofCurve ni t ?_⟩
  have hm := (Age.slow_of_life (cavity_subset ht)).moderate
  exact ⟨hm, Icc_subset_uIcc ⟨Age.projectsTo_one.le hm.represents ht.1,
    hm.represents.le Age.projectsTo_last ht.2.le⟩⟩

/-! ### Instantaneous linear laws operate on histories -/

section
open Classical

variable {X : Type} {E : ℕ → Type} [Model X E] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]

/-- Laws for the CLM selected as in `inside` etc. -/
private def selects (g : Hyper ℝ → X → PortJet) : Prop :=
  let P (L : MCad X →L[𝓡] Ribbon) := ∀ b t, L b t = g t (b t)
  P (epsilon P) ∧ NearlyInternal (epsilon P : MCad X →L[𝓡] Ribbon)

private theorem selects_of_post (g : Hyper ℝ → X → PortJet) (h : ∀ t, IsLinearMap 𝓡 (g t))
    {f : MCad X → Ribbon} (hf : NearlyInternal f) (he : ∀ b t, f b t = g t (b t)) :
    selects g := by
  let L : MCad X →L[𝓡] Ribbon := {
    toFun := f
    cont := continuousOn_univ.mp hf.continuousOn
    map_add' b c := MCad.ext fun t => by
      rw [he, MCad.add_apply, MCad.add_apply, he, he, (h t).map_add]
    map_smul' a b := MCad.ext fun t => by
      rw [he, MCad.smul_apply, MCad.smul_apply, he, (h t).map_smul]; rfl
  }
  let P (L : MCad X →L[𝓡] Ribbon) := ∀ b t, L b t = g t (b t)
  have hs : P (epsilon P) := epsilon_spec ⟨L, he⟩
  exact ⟨hs, hf.congr fun b _ => MCad.ext fun t => (hs b t).trans (he b t).symm⟩

private theorem selects_cavity {g : AsymptoticVector3 → X → PortJet}
    (hg : NearlyInternal (Function.uncurry g))
    (lin : ∀ c, IsLinearMap 𝓡 (g c)) :
    selects (fun t x => if t ∈ cavity then g (pole t) x else 0) := by
  obtain ⟨m, hm⟩ := tape_pole
  have hf := (MCad.ni_post hg).after
    (MCad.ni_prod.after ((NearlyInternalOn.const m).prod (NearlyInternalOn.id (S := univ))))
  refine selects_of_post _ ?_ (NearlyInternalOn.segment hf (.const 1) (.const Age.last)) ?_
  · intro t
    split
    · exact lin _
    · exact LinearMap.isLinear (0 : X →ₗ[𝓡] PortJet)
  · intro b t
    rw [MCad.segment_apply, MCad.post_apply hg, MCad.prod_apply]
    by_cases ht : t ∈ cavity
    · rw [ite_eq_left ht, ite_eq_left ht, hm t ht]; rfl
    · rw [ite_eq_right ht, ite_eq_right ht]

private theorem selects_transfer {R : AsymptoticVector3 → PortJet →L[𝓡] PortJet}
    (h : Regular (fun p : AsymptoticVector3 × PortJet => R p.1 p.2)) :
    selects (fun t x => if t ∈ cavity then R (Rc⁻¹ • pole t) x else 0) := by
  refine selects_cavity (g := fun c => R (Rc⁻¹ • c)) ?_ (fun _ => (R _).isLinear)
  exact h.ni.after
    (((NearlyInternalOn.const Rc⁻¹).smul NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)

end

end

theorem apertures [HarmFrame] [HarmCol] [HarmColShift]
    [HarmColAlgebra] [HarmColRecovery] [HarmColOutgoing] : WStep (FarApart) (: Reads) := by
  filter_upwards with p
  intros
  have i := selects_cavity (g := interior) ni_interior (fun c => (inward_window c).linear)
  have o := selects_of_post (fun _ => exterior) (fun _ => (Sensor.window .shell).linear)
    (MCad.ni_post ni_exterior) (MCad.post_apply ni_exterior)
  have k := selects_transfer (VJet.regular_cdown (p.K 1070) Nscl)
  have j := selects_transfer (VJet.regular_cup (p.K 1070) Nscl)
  exact {
    pole_le := pole_cost
    inward := inward_window
    outward := Sensor.window .shell
    plunge_le := fun h => (transfer_norm h).1
    rise_le := fun h => (transfer_norm h).2
    inward_regular := inward_regular
    outward_singular := outward_singular
    ni_singular := ni_singular
    inside_at := fun b t ht => (i.1 b t).trans (ite_eq_left ht)
    inside_zero := fun b t ht => (i.1 b t).trans (ite_eq_right ht)
    outside_at := o.1
    down_at := fun b t ht => (k.1 b t).trans (ite_eq_left ht)
    down_zero := fun b t ht => (k.1 b t).trans (ite_eq_right ht)
    up_at := fun b t ht => (j.1 b t).trans (ite_eq_left ht)
    up_zero := fun b t ht => (j.1 b t).trans (ite_eq_right ht)
    ni_inside := i.2
    ni_outside := o.2
    ni_down := k.2
    ni_up := j.2
  }

/-! ## Posing at both apertures -/

section Posing

variable [Scale] [p : Params]

open FrameRegistration
open scoped Matrix Matrix.Norms.Elementwise

/-- Geometry data: both frames and child position. -/
abbrev Bearings := Angles × AsymptoticVector3

/-- Geometry data in the near-identity regime used in optics. -/
structure Aligned (a : Bearings) : Prop where
  facing : ‖a.1 - front‖ < 1
  placed : ‖a.2‖ ≤ 1

namespace Sensor

/-!
For either sensor we compute the intrinsic report position `pos` from
geometry data and a sample aperture offset. Given report value there (and
the corresponding polynomial or singular signal), `light` is the velocity
sent to the reader. Here we prove the regularity and valuation-jet laws
for both operations. The same estimates serve for preservation of silk
in GT, quadratic approximation on modeled inputs, and pricing variations
in geometry at reference inputs.

All costs are uniform over sample offsets in the sharp-norm apertures;
these include the points used in readings, as well as the real-geometry
counterparts projected to the quotient.
-/

/-- Point in current coordinates corresponding to sensor offset x. -/
def panel (s : Sensor) (a : Bearings) (x : AsymptoticVector3) : AsymptoticVector3 :=
  match s with
  | .ball => a.2 + x
  | .shell =>
    let f := a.1.1
    f.2.1⁻¹ • ((cay f.1)ᵀ *ᵥ (x - f.2.2))

def pos (s : Sensor) (a : Bearings) (x : AsymptoticVector3) : AsymptoticVector3 :=
  let m := a.1.2
  m.1⁻¹ • (s.panel a x - m.2)

def port (s : Sensor) (a : Bearings) (x : AsymptoticVector3) (j : PortJet) : AsymptoticVector3 :=
  let y := s.panel a x
  match s with
  | .ball => Slot.regField j y
  | .shell => singular a.2 j y

def light (s : Sensor) (a : Bearings) (x : AsymptoticVector3)
    (j : PortJet) (w : AsymptoticVector3) : AsymptoticVector3 :=
  let v := a.1.2.1 • w + s.port a x j
  match s with
  | .ball => v
  | .shell =>
    let f := a.1.1
    f.2.1⁻¹ • (cay f.1 *ᵥ v)

end Sensor

section
omit [Params]

theorem norm_front : ‖front‖ = 1 := by
  simp [front, Prod.norm_def]

variable {a : Bearings}

theorem Aligned.norm (h : Aligned a) : ‖a‖ ≤ 1 := by
  rw [Prod.norm_def]
  trop [h.placed, h.facing, norm_front]

theorem Aligned.ell (h : Aligned a) : ‖a.1.1.2.1‖ = 1 := by
  have e : ‖a.1.1.2.1 - 1‖ < 1 :=
    (norm_fst_le _).trans_lt ((norm_snd_le _).trans_lt ((norm_fst_le _).trans_lt h.facing))
  trop [e]

theorem Aligned.mag (h : Aligned a) : ‖a.1.2.1‖ = 1 := by
  have e : ‖a.1.2.1 - 1‖ < 1 :=
    (norm_fst_le _).trans_lt ((norm_snd_le _).trans_lt h.facing)
  trop [e]

open Matrix in
private theorem rotated {Q : AsymptoticMatrix3} (h : Qᵀ * Q = 1) (x : AsymptoticVector3) :
    ‖Q *ᵥ x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← norm_dotProduct_self, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h,
    one_mulVec, norm_dotProduct_self]

end

namespace Sensor

variable (s : Sensor) {a : Bearings}

theorem light_sub (ha : Aligned a) (x) (j) (w w') :
    ‖s.light a x j w - s.light a x j w'‖ = ‖w - w'‖ := by
  cases s with
  | ball =>
    rw [light, light, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, ha.mag, one_mul]
  | shell =>
    rw [light, light, ← smul_sub, ← Matrix.mulVec_sub, add_sub_add_right_eq_sub, ← smul_sub,
      norm_smul, rotated (cay_orth _), norm_smul, ha.mag, norm_inv, ha.ell, inv_one,
      one_mul, one_mul]

private theorem field_norm {x} (hx : x ∈ s.field) : ‖x‖ ≤ ‖rq‖ := by
  cases s
  · change ‖_ - 0‖ ≤ _ at hx
    rw [sub_zero] at hx
    exact hx.trans (mul_le_of_le_one_left (norm_nonneg _) (by trop []))
  · exact le_of_eq hx

variable [FarApart]

/-- Distance from a sample on the outer shell to child, in current coordinates. -/
theorem panel_dist (ha : Aligned a) {x} (hx : x ∈ shell) :
    ‖panel .shell a x - a.2‖ = ‖rq‖ := by
  have h : ‖panel .shell a x‖ = ‖rq‖ := by
    rw [panel, norm_smul, norm_inv, ha.ell, rotated
      (by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp (cay_orth _))]
    trop [show ‖x‖ = ‖rq‖ from hx, ha.norm, norm_snd_le a.1.1.2]
  trop [h, ha.placed]

/-- Argument for the singular field, normalized in child space. -/
def offset (a : Bearings) (x : AsymptoticVector3) : AsymptoticVector3 :=
  (Nscl / Rc) • (panel .shell a x - a.2)

theorem norm_offset (ha : Aligned a) {x} (hx : x ∈ shell) :
    ‖offset a x‖ = ‖Nscl / Rc‖ * ‖rq‖ := by
  rw [offset, norm_smul, panel_dist ha hx]

theorem offset_ne (ha : Aligned a) {x} (hx : x ∈ shell) :
    offset a x ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_offset ha hx]; trop [])

omit [Params] [FarApart] in
private theorem nz {r : 𝓡} (h : ‖r‖ = 1) : r ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_eq h.symm)

variable {X : Type} {E : ℕ → Type} [Model X E] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {g : X → Bearings} {j : X → PortJet} {w : X → AsymptoticVector3}

section Regular

variable {S : Set X} {x : X → AsymptoticVector3}

omit [Params] [FarApart] in
private theorem reg_panel (hg : RegularOn g S) (hx : RegularOn x S) (ha : ∀ t ∈ S, Aligned (g t)) :
    RegularOn (fun t => s.panel (g t) (x t)) S := by
  cases s
  · exact hg.snd.add hx
  · have f := hg.fst.fst
    exact (f.snd.fst.inv (fun t ht => nz (ha t ht).ell)).smul
      ((regular_cay.after f.fst).transpose.mulVec (hx.sub f.snd.snd))

omit [Params] [FarApart] in
theorem reg_pos (hg : RegularOn g S) (hx : RegularOn x S) (ha : ∀ t ∈ S, Aligned (g t)) :
    RegularOn (fun t => s.pos (g t) (x t)) S :=
  (hg.fst.snd.fst.inv (fun t ht => nz (ha t ht).mag)).smul
    ((s.reg_panel hg hx ha).sub hg.fst.snd.snd)

variable [HarmCol]

private theorem reg_port (hg : RegularOn g S) (hx : RegularOn x S) (hj : RegularOn j S)
    (ha : ∀ t ∈ S, Aligned (g t)) (hf : MapsTo x S s.field) :
    RegularOn (fun t => s.port (g t) (x t) (j t)) S := by
  have py := s.reg_panel hg hx ha
  cases s
  · exact (NearlyInternal.RegOn.ceval hj ((RegularOn.const Rc⁻¹).smul py) : _)
  · have hz : RegularOn (fun t => offset (g t) (x t)) S :=
      (RegularOn.const _).smul (py.sub hg.snd)
    exact ((RegularOn.const Nscl).smul (NearlyInternal.RegOn.couter hj hz
      (fun t ht => offset_ne (ha t ht) (hf ht))) : _)

theorem reg_light (hg : RegularOn g S) (hx : RegularOn x S) (hj : RegularOn j S) (hw : RegularOn w S)
    (ha : ∀ t ∈ S, Aligned (g t)) (hf : MapsTo x S s.field) :
    RegularOn (fun t => s.light (g t) (x t) (j t) (w t)) S := by
  have hv := (hg.fst.snd.fst.smul hw).add (s.reg_port hg hx hj ha hf)
  cases s
  · exact hv
  · exact (hg.fst.fst.snd.fst.inv (fun t ht => nz (ha t ht).ell)).smul
      ((regular_cay.after hg.fst.fst.fst).mulVec hv)

end Regular

section NearInternal
omit [NormedAddCommGroup X] [NormedSpace 𝓡 X]

variable {S : Set X} {x : X → AsymptoticVector3}

omit [Params] [FarApart] in
theorem ni_pos (hg : NearlyInternalOn g S) (hx : NearlyInternalOn x S) (ha : ∀ t ∈ S, Aligned (g t)) :
    NearlyInternalOn (fun t => s.pos (g t) (x t)) S :=
  (s.reg_pos RegularOn.id.fst RegularOn.id.snd
    (S := {p : Bearings × AsymptoticVector3 | Aligned p.1}) (fun _ h => h)).ni.comp
      (f := fun t => (g t, x t)) (hg.prod hx) ha

theorem ni_light [HarmCol] (hg : NearlyInternalOn g S) (hx : NearlyInternalOn x S)
    (hj : NearlyInternalOn j S) (hw : NearlyInternalOn w S)
    (ha : ∀ t ∈ S, Aligned (g t)) (hf : MapsTo x S s.field) :
    NearlyInternalOn (fun t => s.light (g t) (x t) (j t) (w t)) S := by
  let U := {p : (Bearings × AsymptoticVector3) × PortJet ×
    AsymptoticVector3 | Aligned p.1.1 ∧ p.1.2 ∈ s.field}
  have i := RegularOn.id (S := U)
  exact (s.reg_light i.fst.fst i.fst.snd i.snd.fst i.snd.snd
    (fun _ h => h.1) (fun _ h => h.2)).ni.comp
    (f := fun t => ((g t, x t), j t, w t)) ((hg.prod hx).prod (hj.prod hw))
    (fun t ht => ⟨ha t ht, hf ht⟩)

end NearInternal

section Estimates

variable {P : Set X} {z : X} {x : AsymptoticVector3}

private theorem jet_panel (hg : JetBound P g z 1) (ha : Aligned (g z)) (hx : x ∈ s.field) :
    JetBound P (fun t => s.panel (g t) x) z ‖rq‖ := by
  have h := (JetBound.const (P := P) (x := z) x).mono (s.field_norm hx)
  cases s
  · exact (hg.snd.add h).mono (by trop [])
  · have f := hg.fst.fst
    exact ((f.snd.fst.inv (nz ha.ell) ha.ell.ge).smul
      ((cjet_cay f.fst).transpose.mulVec (h.sub f.snd.snd))).mono (by trop [])

theorem jet_pos (hg : JetBound P g z 1) (ha : Aligned (g z)) (hx : x ∈ s.field) :
    JetBound P (fun t => s.pos (g t) x) z ‖rq‖ :=
  ((hg.fst.snd.fst.inv (nz ha.mag) ha.mag.ge).smul
    ((s.jet_panel hg ha hx).sub hg.fst.snd.snd)).mono (by trop [])

variable [HarmCol] {L : ℝ}

private theorem jet_port (hg : JetBound P g z 1) (ha : Aligned (g z)) (hx : x ∈ s.field)
    (hj : JetBound P j z L) :
    JetBound P (fun t => s.port (g t) x (j t)) z L := by
  have py := s.jet_panel hg ha hx
  cases s with
  | ball =>
    exact (NearlyInternal.CJet.ceval hj (((JetBound.const Rc⁻¹).smul py).mono (by trop [])) : _)
  | shell =>
    let y := fun t => offset (g t) x
    have m : ‖y z‖ = _ := norm_offset ha hx
    have hy : JetBound P y z ‖y z‖ := ((JetBound.const _).smul (py.sub hg.snd)).mono (by trop [m])
    have h := VJet.cjet_couter_joint hj.norm (show y z ≠ 0 from offset_ne ha hx)
    rw [max_eq_left (by trop [m]), one_pow, mul_one] at h
    exact ((JetBound.const Nscl).smul (h.comp (f := fun t => (j t, y t))
      (hj.map.prod hy.map))).mono (by trop [m, hj.nonneg])

theorem jet_light (hg : JetBound P g z 1) (ha : Aligned (g z)) (hx : x ∈ s.field)
    (hj : JetBound P j z L) (hw : JetBound P w z L) :
    JetBound P (fun t => s.light (g t) x (j t) (w t)) z L := by
  have hv := (hg.fst.snd.fst.smul hw).add (s.jet_port hg ha hx hj)
  rw [one_mul, max_self] at hv
  cases s
  · exact hv
  · have f := hg.fst.fst
    exact ((f.snd.fst.inv (nz ha.ell) ha.ell.ge).smul
      ((cjet_cay f.fst).mulVec hv)).mono (by rw [one_mul, inv_one, one_mul])

end Estimates

end Sensor

/-! ### Shot velocity on both sensors -/

namespace Sensor

def pick : Sensor → PortJet × PortJet →L[𝓡] PortJet
  | .ball => .fst _ _ _
  | .shell => .snd _ _ _

theorem pick_le (s : Sensor) (p) : ‖s.pick p‖ ≤ ‖p‖ := by
  cases s
  · exact norm_fst_le _
  · exact norm_snd_le _

/-- Pre-reading velocity for sample offset x. -/
def ray (s : Sensor) (q : Negative) (x : AsymptoticVector3) : AsymptoticVector3 :=
  s.light q.1 x (s.pick q.2.1) (SolX.evalLift q.2.2 (s.pos q.1 x))

variable [HarmCol]

theorem read_shot [Reads] (s : Sensor) (q) : s.pick (shot q) = s.scan (s.ray q) := by
  cases s
  · change readIn _ _ + plunge _ _ = _
    have he (m b) {S} : NearlyInternalOn (emission m b) S :=
      (NearlyInternalOn.const m.1).smul ((ni_packet b).after
        ((NearlyInternalOn.const m.1⁻¹).smul (NearlyInternalOn.id.sub (.const m.2))))
    have hj (k : PortJet) {S} : NearlyInternalOn (Slot.regField k) S :=
      NearlyInternal.NearlyInternalOn.ceval (NearlyInternalOn.const k)
        ((NearlyInternalOn.const Rc⁻¹).smul .id)
    rw [← Reads.inward_regular, ← (Reads.inward _).add (he ..) (hj ..), readIn_eq]
    rfl
  · rfl

variable [FarApart]

theorem ni_ray_joint (s : Sensor) :
    NearlyInternalOn (Function.uncurry s.ray) ({q | Aligned q.1} ×ˢ s.field) := by
  have i := NearlyInternalOn.id (S := {q : Negative | Aligned q.1} ×ˢ s.field)
  have p := s.ni_pos i.fst.fst i.snd (fun _ h => h.1)
  exact s.ni_light i.fst.fst i.snd (i.fst.snd.fst.clm s.pick)
    (ni_eval.after (i.fst.snd.snd.prod p)) (fun _ h => h.1) (fun _ h => h.2)

theorem ni_ray (s : Sensor) {q : Negative} (hq : Aligned q.1) :
    NearlyInternalOn (s.ray q) s.field :=
  s.ni_ray_joint.comp (f := fun x => (q, x))
    ((NearlyInternalOn.const _).prod .id) (fun _ hx => ⟨hq, hx⟩)

end Sensor

theorem Aimed.aligned [FarApart] {q} (h : Aimed q) : Aligned q.1 :=
  ⟨h.pose.trans_lt (by trop []), h.placement⟩

variable [HarmCol] [FarApart] [Reads]

theorem ni_shot [HarmFrame] : NearlyInternalOn shot {q | Aimed q} := by
  have h (s : Sensor) := (s.ni_scan s.ni_ray_joint).congr
    (g := fun q => s.pick (shot q)) (fun q _ => s.read_shot q)
  exact ((h .ball).prod (h .shell)).mono fun _ hq => (Aimed.aligned hq)

end Posing

/-! ## Time silk for port reads -/

open ExchangeMoments

section
variable [Scale] [p : Params]

namespace Sensor
variable {a b : Hyper ℝ}

/-- Silk on readings, via modeled aperture velocity `v`. -/
private theorem silk_scan [HarmFrame] (s : Sensor) (hab : Span a b)
    {f : Hyper ℝ → PortJet} {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {L}
    (hp : ∀ t ∈ Ico a b, f t = s.scan (v t.col))
    (hn : NearlyInternalOn (Function.uncurry v) (Icc a.col b.col ×ˢ s.field))
    (hr : RegularOn (Function.uncurry v) (Ioo a.col b.col ×ˢ s.field))
    (hj : ∀ t ∈ Ioo a.col b.col, ∀ x ∈ s.field,
      JetBound (taps a b rateGT t) (fun u => v u x) t L) :
    Silk a b rateGT f := by
  let w := fun t => v t ∘ s.sample
  let g := fun t : Hyper ℝ => s.apply (p.K 1070) (w t.col)
  let r := fun x : 𝓡 × AsymptoticVector3 => (x.1, s.sample x.2)
  have reg (S) : RegularOn r (S ×ˢ s.domain) := by unfold r sample; fun_prop
  have map (S : Set 𝓡) : MapsTo r
      (S ×ˢ s.domain) (S ×ˢ s.field) :=
    fun _ h => ⟨h.1, s.sample_maps h.2⟩
  have fam : s.Family w (Ioo a.col b.col) :=
    ⟨isOpen_Ioo, hr.comp (f := r) (reg _) (map _)⟩
  have hh : Silk a b rateGT g := by
    refine ⟨L, silkFee_mk hab (F := fun t => s.apply (p.K 1070) (w t)) (fun _ _ => rfl) ?_
      (fam.reg_apply (p.K 1070)) ?_⟩
    · exact s.niOn_apply (p.K 1070) (hn.comp (f := r) (reg _).ni (map _))
    · exact fun t ht => fam.apply_cjet (p.K 1070) ht
        fun _ hx => hj t ht _ (s.sample_maps hx)
  exact (hh.clm s.scale).congr hab fun t ht => (hp t ht).trans s.scan_eq

private theorem tap_time (t : 𝓡) :
    PositiveOrderJetBound (taps a b rateGT t) (fun t => t) t (taps a b rateGT t) :=
  .id_box t (tiny_nonneg rateGT_pos.le)

variable [FarApart]

/-- The quiet positive-order jets of geometry give position jets fitting
within allowed spatial taps for velocity inputs. -/
private theorem tap_pos (s : Sensor) {t} {g : 𝓡 → Bearings} {x}
    (hc : Aligned (g t)) (hx : x ∈ s.field)
    (m : PositiveOrderJetBound (taps a b rateGT t) g t {y | ‖y‖ ≤ liftGT}) :
    JetBound (taps a b rateGT t) g t 1 ∧
    PositiveOrderJetBound (taps a b rateGT t) (fun u => (u, s.pos (g u) x))
      t (taps2 a b rateGT widthGT t) := by
  have h : liftGT ≤ 1 := by trop []
  have e := (s.jet_pos (.id_box hc.norm) hc hx).map
  have j := e.narrow (by tfast) h (b := widthGT) (by tfast)
  exact ⟨(m.mono (fun _ hv => le_trans hv h)).cjet hc.norm, (tap_time t).prod
    (j.comp (f := g) m (fun _ ha _ hb => um_add ha hb))⟩

/-- At fixed aperture offset, compose posing, the velocity input and
transmission. Preserve silk through the reader. -/
private theorem silk_pose [HarmCol] [HarmFrame] (s : Sensor) (hab : Span a b)
    {g : Hyper ℝ → Bearings} {k : Hyper ℝ → PortJet} {f : Tape}
    (hg : Silk a b rateGT g) (hk : Silk a b rateGT k) (hf : Sheer a b f)
    (ha : ∀ t ∈ Ico a b, Aligned (g t))
    (hq : Calm a b g) :
    Silk a b rateGT (fun t =>
      s.scan fun x => s.light (g t) x (k t) (SolX.evalLift (f t) (s.pos (g t) x))) := by
  obtain ⟨A, hk⟩ := hk
  obtain ⟨B, hf⟩ := hf
  let w := sheet a b (fun t => SolX.evalLift (f t))
  let P := fun q : 𝓡 × AsymptoticVector3 => (q.1, s.pos (reel a b g q.1) q.2)
  let v := fun t x => s.light (reel a b g t) x (reel a b k t) (w (P (t, x)))
  have h (t) (ht : t ∈ Icc a.col b.col) : Aligned (reel a b g t) :=
    ha _ (hab.bead_spec ht).1
  refine s.silk_scan hab (v := v) (L := max A B) ?_ ?_ ?_ ?_
  · intro t ht
    apply congrArg s.scan
    funext x
    dsimp only [v, P, w]
    rw [hk.pay ht, hf.pay ht, hg.pay ht]
  · have i := NearlyInternalOn.id (S := Icc a.col b.col ×ˢ s.field)
    have g' := hg.ni.comp i.fst (fun _ hx => hx.1)
    have p := s.ni_pos g' i.snd (fun _ hx => h _ hx.1)
    exact s.ni_light g' i.snd (hk.ni.comp i.fst (fun _ hx => hx.1))
      (hf.ni.comp (f := P) (i.fst.prod p) (fun _ hx => ⟨hx.1, trivial⟩))
      (fun _ hx => h _ hx.1) (fun _ hx => hx.2)
  · have i := RegularOn.id (S := Ioo a.col b.col ×ˢ s.field)
    have g' := hg.reg.comp i.fst (fun _ hx => hx.1)
    have p := s.reg_pos g' i.snd (fun _ hx => h _ (Ioo_subset_Icc_self hx.1))
    exact s.reg_light g' i.snd (hk.reg.comp i.fst (fun _ hx => hx.1))
      (hf.reg.comp (f := P) (i.fst.prod p) (fun _ hx => ⟨hx.1, trivial⟩))
      (fun _ hx => h _ (Ioo_subset_Icc_self hx.1)) (fun _ hx => hx.2)
  · intro t ht x hx
    have hc := h t (Ioo_subset_Icc_self ht)
    obtain ⟨geom, pos⟩ := s.tap_pos hc hx (hq t ht)
    exact s.jet_light geom hc hx ((hk.jet ht).mono (le_max_left ..))
      (((hf.jet ht _).comp (f := fun t => P (t, x)) pos).mono (le_max_right ..))

end Sensor

end

theorem veil [HarmCol] [HarmFrame] :
    WStep (FarApart Reads) (: VeilLaw) := by
  filter_upwards with p
  intros
  constructor
  · intro a b hab hs x hx hv hm
    have ha : ∀ t ∈ Ico a b, Aligned ((focus x t).1) := fun t ht =>
      ⟨(hx.pose _ (hs ht)).trans_lt (by trop []), hx.placed _ (hs ht)⟩
    have h (s : Sensor) : Silk a b rateGT (fun t => s.pick (shot (focus x t))) := by
      simp only [Sensor.read_shot]
      have hk : Silk a b rateGT (fun t => s.pick (focus x t).2.1) := by
        cases s
        · exact hv.current
        · exact hv.singular
      exact (s.silk_pose hab hv.pose hk hm ha hv.quiet : _)
    exact (h .ball).prod (h .shell)
  · intro a b hab f hf
    obtain ⟨L, hf⟩ := hf
    refine Sensor.silk_scan .shell hab (L := L)
      (v := fun t x => sheet a b (fun t => SolX.evalLift (f t)) (t, x)) ?_
      (hf.ni.mono (prod_mono Subset.rfl (subset_univ _)))
      (hf.reg.mono (prod_mono Subset.rfl (subset_univ _))) ?_
    · exact fun _ ht => congrArg readOut (funext (hf.pay ht)).symm
    · exact fun t ht x _ => (hf.jet ht x).comp (f := fun t => (t, x))
        ((Sensor.tap_time t).prod (.const x (norm_zero.trans_le (by trop []))))

end StableCascade.PortObservation

end

end OAI.MathematicalPhysics.NavierStokes
