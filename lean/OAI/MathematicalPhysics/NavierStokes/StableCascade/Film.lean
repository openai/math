module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PortObservation.Optics
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Arrow.Rising
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Channel.Pointwise
import OAI.Analysis.Calculus.JetBounds.Taylor


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

set_option autoImplicit false

namespace StableCascade.PortObservation
open Analysis.AsymptoticField Set StableCascade
open scoped FastCol FastVector FastVJet

variable [Scale] [p : Params]

namespace FilmFast

-- Cache instances of the largest product space used on histories.
abbrev Raw := (RegularStages.VS.of Negative).raw

fast_pair 𝓡 Bearings
fast_pair 𝓡 Negative
fast_instances Negative [Module 𝓡, SMul 𝓡, Norm, Add, Sub, Zero]

variable (i : ℕ)
fast_pair ℝ (Raw i)

@[reducible] scoped instance (priority := high) : Model Negative Raw := inferInstance

scoped instance (priority := high) :
    @ModelNorm _ Negative Raw _ _ _
      (fun _ => NormedAddCommGroup.toSeminormedAddCommGroup) _ := inferInstance

end FilmFast

open scoped FilmFast

/-!
Across a chord in input data we propagate the following three-point
valuation estimates. They apply at fixed aperture offset, both for
posed sample coordinates and for pre-reading velocity.
-/

section
omit [Params]

variable {X : Type}

def chord [AddCommGroup X] [SMul 𝓡 X] (a b : X) (t : 𝓡) := a + t • (b - a)

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]

@[simp] theorem chord_zero (a b : X) : chord a b 0 = a := by simp [chord]
@[simp] theorem chord_one (a b : X) : chord a b 1 = b := by simp [chord]

/-- Three-point estimates at times 0, 1, t along a chord, with gap δ
and cost A. -/
structure Mark (t : 𝓡) (δ A : ℝ) (a b c : X) : Prop where
  size : ‖a‖ ≤ A
  gap : ‖b - a‖ ≤ A * δ
  error : ‖c - chord a b t‖ ≤ A * δ ^ 2 * ‖t‖

private abbrev disc := {x : 𝓡 | ‖x‖ ≤ 1}

variable {E : ℕ → Type} [Model X E] [ModelVectorSpace X E] [IsUltrametricDist X]
variable {δ A : ℝ} {t : 𝓡}

omit [IsUltrametricDist X] in
private theorem jet_chord (hd : δ ∈ Ioc 0 1) {a b : X} (ha : ‖a‖ ≤ A)
    (hg : ‖b - a‖ ≤ A * δ) (ht : ‖t‖ ≤ 1) :
    JetBound {v | ‖v‖ ≤ δ⁻¹} (chord a b) t A := by
  have ji : JetBound {v | ‖v‖ ≤ δ⁻¹} (fun t : 𝓡 => t) t δ⁻¹ :=
    JetBound.id_box (by trop [ht, hd.1, hd.2])
  exact ((JetBound.const a).add (ji.smul (.const _))).mono (by trop [hd.1, ha, hg])

omit [IsUltrametricDist X] in
private theorem reg_chord (a b : X) : RegularOn (chord a b) disc :=
  (RegularOn.const a).add (.smul .id (.const _))

private theorem Mark.of_jet (hd : δ ∈ Ioc 0 1) (ht : ‖t‖ ≤ 1)
    {f : 𝓡 → X} (hf : RegularOn f disc)
    (hj : ∀ u ∈ disc, JetBound {v | ‖v‖ ≤ δ⁻¹} f u A) :
    Mark t δ A (f 0) (f 1) (f t) := by
  let D := dirDerivWithin univ 1 f
  have h := hj 0 (norm_zero.trans_le zero_le_one)
  have width : ∀ c : 𝓡, ‖c‖ = δ⁻¹ → ‖c • (1 : 𝓡)‖ ≤ δ⁻¹ := fun _ hc => by simp [hc]
  have H (s : 𝓡) (hs : ‖s‖ ≤ 1) :
      ‖f s - (f 0 + s • D 0)‖ ≤ ‖s‖ ^ 2 * (A * δ * δ) := by
    have seg (r) (hr : r ∈ uIcc 0 s) : (0 : 𝓡) + r • (1 : 𝓡) ∈ disc := by
      rw [zero_add, smul_eq_mul, mul_one]
      exact (dc_norm_step hr).trans hs
    simpa [sub_sub] using hf.quadratic_open (um_box_isOpen zero_lt_one) seg (fun r hr =>
      (((hj _ (seg r hr)).dirDerivWithin_of_cost 1 hd.1
        width).dirDerivWithin_of_cost 1 hd.1 width).norm)
  have e := H 1 norm_one.le
  rw [one_smul, norm_one, one_pow, one_mul, ← sub_sub] at e
  refine ⟨h.norm, ?_, ?_⟩
  · have hv : ‖D 0‖ ≤ _ := (h.dirDerivWithin_of_cost 1 hd.1 width).norm
    trop [hv, e, hd.1, hd.2, h.nonneg]
  · let w := f 0 + t • D 0
    rw [← sub_add_sub_cancel (f t) w]
    have hw : ‖w - chord (f 0) (f 1) t‖ = ‖t‖ * ‖f 1 - f 0 - D 0‖ := by
      rw [norm_sub_rev, chord, add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
    trop [hw, H t ht, e, h.nonneg, ht, hd.1]

end

open RegularStages

omit [Params] in
private theorem mark_reg {X Y : VS} {ok : X.X → Prop} {f : X.X → Y.X} {L : ℝ}
    (one : 1 ≤ L)
    (safe : ∀ {x y}, ok x → ‖y - x‖ ≤ L⁻¹ → ok y)
    (ni : NearlyInternalOn f {x | ok x})
    (mark : ∀ {x y t}, ok x → ok y → ‖y - x‖ ∈ Ioc 0 1 → ‖t‖ ≤ 1 →
      Mark t ‖y - x‖ L (f x) (f y) (f (chord x y t))) :
    (Arrow.byDiff X Y ok f).Reg L := by
  have h {x y t} (hx : ok x) (hy : ‖y - x‖ ≤ L⁻¹) (hne : y ≠ x) (ht : ‖t‖ ≤ 1) :=
    mark hx (safe hx hy) ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hne), by trop [one, hy]⟩ ht
  refine Arrow.byDiff_reg one safe ni ?_ ?_
  · intro x y hx hy
    obtain rfl | hne := eq_or_ne y x
    · simp
    exact (h hx hy hne norm_one.le).gap
  · intro x y hx hy t ht
    obtain rfl | hne := eq_or_ne y x
    · simp
    rw [sub_sub]
    exact (h hx hy hne (col_unit_le ht)).error.trans (by trop [one])

variable {δ A : ℝ} {t : 𝓡}

omit [Params] in
private theorem Aligned.along {a b : Bearings} (ha : Aligned a) (hb : Aligned b)
    (ht : ‖t‖ ≤ 1) : Aligned (chord a b t) := by
  constructor
  · change ‖a.1 + t • (b.1 - a.1) - front‖ < 1
    rw [add_sub_right_comm, ← sub_sub_sub_cancel_right b.1 a.1 front]
    trop [ha.facing, hb.facing, ht]
  · exact step_box ha.placed (um_sub hb.placed ha.placed) ht

namespace Sensor

variable (s : Sensor) [FarApart] {a b : Bearings} {x : AsymptoticVector3}

private theorem mark_pos (ha : Aligned a) (hb : Aligned b)
    (hd : δ ∈ Ioc 0 1) (ht : ‖t‖ ≤ 1) (hg : ‖b - a‖ ≤ δ) (hx : x ∈ s.field) :
    Mark t δ ‖rq‖ (s.pos a x) (s.pos b x) (s.pos (chord a b t) x) := by
  simpa only [chord_zero, chord_one] using Mark.of_jet hd ht
    (s.reg_pos (reg_chord a b) (.const x) (fun _ => ha.along hb))
    (fun _ hu => s.jet_pos (jet_chord hd ha.norm (by rwa [one_mul]) hu) (ha.along hb hu) hx)

variable [HarmCol]

private theorem mark_light (ha : Aligned a) (hb : Aligned b)
    (hd : δ ∈ Ioc 0 1) (ht : ‖t‖ ≤ 1) (hg : ‖b - a‖ ≤ δ) (hx : x ∈ s.field)
    {j k : PortJet} (hj : ‖j‖ ≤ A) (hk : ‖k - j‖ ≤ A * δ)
    {v w z} (hw : Mark t δ A v w z) :
    Mark t δ A (s.light a x j v) (s.light b x k w) (s.light (chord a b t) x (chord j k t) z) := by
  have m := Mark.of_jet hd ht
    (s.reg_light (reg_chord a b) (.const x) (reg_chord j k) (reg_chord v w)
      (fun _ => ha.along hb) (fun _ _ => hx))
    (fun _ hu => s.jet_light (jet_chord hd ha.norm (by rwa [one_mul]) hu)
      (ha.along hb hu) hx (jet_chord hd hj hk hu) (jet_chord hd hw.size hw.gap hu))
  rw [chord_zero, chord_zero, chord_zero, chord_one, chord_one, chord_one] at m
  refine ⟨m.size, m.gap, ?_⟩
  rw [← sub_add_sub_cancel (s.light _ _ _ z) (s.light (chord a b t) x (chord j k t)
    (chord v w t))]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ m.error)
  rw [light_sub _ (ha.along hb ht)]
  exact hw.error

variable [HarmColShift] [HarmFrame]

omit [HarmCol] in
private theorem mark_scan
    {u v w} (hu : NearlyInternalOn u s.field)
      (hv : NearlyInternalOn v s.field) (hw : NearlyInternalOn w s.field)
    (h : ∀ x ∈ s.field, Mark t δ A (u x) (v x) (w x)) :
    Mark t δ A (s.scan u) (s.scan v) (s.scan w) := by
  have m := s.window
  have hsub : NearlyInternalOn (v - u) s.field := hv.sub hu
  have hmul : NearlyInternalOn (t • (v - u)) s.field := (NearlyInternalOn.const t).smul hsub
  let p := chord u v t
  have hp : NearlyInternalOn p s.field := hu.add hmul
  have ep : s.scan p = chord (s.scan u) (s.scan v) t := by
    rw [chord, ← m.sub hv hu, ← m.smul hsub, ← m.add hu hmul]
    rfl
  constructor
  · exact m.norm_le hu fun _ hy => (h _ hy).size
  · exact m.sub_le hv hu fun _ hy => (h _ hy).gap
  · rw [← ep]
    exact m.sub_le hw hp fun _ hy => (h _ hy).error

variable [Reads]

/-- Criterion reducing chord estimates for readings to three-point
estimates for velocity evaluation. -/
theorem mark_shot {q r : Negative} (hq : Aligned q.1) (hr : Aligned r.1)
    (hd : δ ∈ Ioc 0 1) (ht : ‖t‖ ≤ 1) (hg : ‖r.1 - q.1‖ ≤ δ)
    (hj : ‖s.pick q.2.1‖ ≤ A) (hk : ‖s.pick r.2.1 - s.pick q.2.1‖ ≤ A * δ)
    (he : ∀ x ∈ s.field, ∀ y z,
      Mark t δ ‖rq‖ (s.pos q.1 x) y z →
      Mark t δ A (SolX.evalLift q.2.2 (s.pos q.1 x))
        (SolX.evalLift r.2.2 y) (SolX.evalLift (chord q.2.2 r.2.2 t) z)) :
    Mark t δ A (s.pick (shot q)) (s.pick (shot r)) (s.pick (shot (chord q r t))) := by
  rw [read_shot, read_shot, read_shot]
  refine s.mark_scan (s.ni_ray hq) (s.ni_ray hr) (s.ni_ray (hq.along hr ht)) ?_
  intro x hx
  have eq : s.pick (chord q r t).2.1 = chord (s.pick q.2.1) (s.pick r.2.1) t := by
    unfold chord
    rw [← map_sub, ← map_smul, ← map_add]
    rfl
  unfold ray
  rw [eq]
  exact (s.mark_light hq hr hd ht hg hx hj hk (he x hx _ _
    (s.mark_pos hq hr hd ht hg hx)) : _)

end Sensor

/-! ## Chord estimate for velocity packets -/

open SolX

omit [Scale] [Params] in
private theorem raw_chord {m : ℕ} {L : ℝ} (hm : 2 ≤ m) (f : Sol m L) (x y : R3) (t : ℝ) :
    ‖f (x + t • (y - x)) - (f x + t • (f y - f x))‖ ≤
      ‖f‖ * (‖t‖ * ‖y - x‖) ^ 2 + ‖t‖ * (‖f‖ * ‖y - x‖ ^ 2) := by
  have tay (z : R3) : ‖f (x + z) - (f x + (fderiv ℝ (⇑f) x) z)‖ ≤ ‖f‖ * ‖z‖ ^ 2 := by
    rw [← taylorApprox_one, ← div_one ‖z‖]
    exact JetBoundOn.taylor_le (fun v _ => (jetAt f v).order hm) zero_lt_one
  rw [← sub_add_sub_cancel (f _) (f x + (fderiv ℝ (⇑f) x) (t • (y - x)))]
  refine (norm_add_le ..).trans (add_le_add ((tay _).trans_eq (by rw [norm_smul])) ?_)
  rw [norm_sub_rev, map_smul, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, sub_sub]
  exact mul_le_mul_of_nonneg_left (by simpa only [add_sub_cancel] using tay (y - x)) (norm_nonneg _)

omit [Scale] [Params] in
private theorem m_one : 1 ≤ (1000200 : ℕ) := by decide

private theorem eval_chord (f : PacketField) (x y : AsymptoticVector3) (ht : ‖t‖ ≤ 1) :
    ‖evalLift f (chord x y t) - chord (evalLift f x) (evalLift f y) t‖ ≤
      ‖f‖ * ‖y - x‖ ^ 2 * ‖t‖ := by
  obtain ⟨_, hf⟩ := exists_represents f
  obtain ⟨_, hx⟩ := VRep.exists_rep x
  obtain ⟨_, hy⟩ := VRep.exists_rep y
  obtain ⟨_, hr⟩ := exists_represents t
  have e := evalLift_represents m_one hf hx
  have h := ((evalLift_represents m_one hf (hx.add ((hy.sub hx).smul hr))).sub
    (e.add (((evalLift_represents m_one hf hy).sub e).smul hr))).rep
  have g := (hy.sub hx).rep.cmag
  have b := (hf.cmag.mul ((hr.cmag.mul g).pow 2)).add (hr.cmag.mul (hf.cmag.mul (g.pow 2)))
  have k := norm_mono_cmag (h.cmag.le b (holds_of_all fun _ => raw_chord (by decide) ..))
  rw [LinearIsometryEquiv.norm_map] at k
  refine k.trans ((IsUltrametricDist.norm_add_le_max ..).trans ?_)
  simp only [norm_mul, norm_pow, norm_cmag, LinearIsometryEquiv.norm_map]
  trop [ht]

variable [FarApart]

/-- Propagate chord estimates for spatial points through tape evaluation. -/
private theorem mark_eval {x y z} (hd : δ ∈ Ioc 0 1) (ht : ‖t‖ ≤ 1)
    (m : Mark t δ ‖rq‖ x y z)
    {f g : PacketField} (hf : ‖f‖ ≤ cap) (hdif : ‖g - f‖ ≤ δ) :
    Mark t δ price (evalLift f x) (evalLift g y) (evalLift (chord f g t) z) := by
  have dye : evalLift g y = evalLift f y + evalLift (g - f) y := by
    rw [← evalLift_add m_one, add_sub_cancel]
  constructor
  · trop [packet_bound f x, hf]
  · rw [dye, add_sub_right_comm]
    trop [evalLift_lip m_one f y x, m.gap, packet_bound (g - f) y, hf, hdif, hd.1]
  have fixed : ‖evalLift f z - chord (evalLift f x) (evalLift f y) t‖ ≤ price * δ ^ 2 * ‖t‖ := by
    rw [← sub_add_sub_cancel (evalLift f z) (evalLift f (chord x y t))]
    trop [evalLift_lip m_one f z (chord x y t), m.error, eval_chord f x y ht, hf, m.gap, hd.1]
  have near : ‖z - y‖ ≤ ‖rq‖ * δ := by
    rw [← sub_add_sub_cancel z (chord x y t)]
    have e : ‖chord x y t - y‖ ≤ ‖rq‖ * δ := by
      rw [norm_sub_rev, chord, ← sub_sub]
      trop [m.gap, ht]
    trop [e, m.error, ht, hd.1, hd.2]
  unfold chord at fixed ⊢
  rw [evalLift_add m_one, evalLift_smul m_one, dye, add_sub_right_comm (evalLift f y),
    smul_add, ← add_assoc,
    add_sub_add_comm, ← smul_sub]
  trop [fixed, near, evalLift_lip m_one (g - f) z y, hdif]

/-! ## Instantaneous arrow -/

theorem Aimed.safe {q r} (hq : Aimed q) (hd : ‖r - q‖ ≤ price⁻¹) : Aimed r where
  size := by trop [hd, hq.size]
  pose := by
    have e : ‖r.1.1 - q.1.1‖ ≤ price⁻¹ :=
      (norm_fst_le _).trans ((norm_fst_le _).trans hd)
    rw [← sub_add_sub_cancel r.1.1 q.1.1]
    trop [e, hq.pose]
  placement := by
    have e : ‖r.1.2 - q.1.2‖ ≤ price⁻¹ :=
      (norm_snd_le _).trans ((norm_fst_le _).trans hd)
    trop [e, hq.placement]

variable [HarmCol] [HarmColShift] [HarmFrame] [Reads]

private theorem aim_chord {q r} (hq : Aimed q) (hr : Aimed r) (hd : δ ∈ Ioc 0 1)
    (ht : ‖t‖ ≤ 1) (hg : ‖r - q‖ ≤ δ) :
    Mark t δ price (shot q) (shot r) (shot (chord q r t)) := by
  have h (s : Sensor) : Mark t δ price
      (s.pick (shot q)) (s.pick (shot r)) (s.pick (shot (chord q r t))) := by
    refine s.mark_shot hq.aligned hr.aligned hd ht ((norm_fst_le _).trans hg) ?_ ?_ ?_
    · trop [s.pick_le q.2.1, hq.size]
    · rw [← map_sub]
      have e : ‖r.2.1 - q.2.1‖ ≤ δ := (norm_fst_le _).trans ((norm_snd_le _).trans hg)
      trop [s.pick_le (r.2.1 - q.2.1), e]
    · exact fun _ _ _ _ m => mark_eval hd ht m
        ((norm_snd_le _).trans ((norm_snd_le _).trans hq.size))
        ((norm_snd_le _).trans ((norm_snd_le _).trans hg))
  constructor <;> rw [Prod.norm_def]
  · exact max_le (h .ball).size (h .shell).size
  · exact max_le (h .ball).gap (h .shell).gap
  · exact max_le (h .ball).error (h .shell).error

theorem shot_size {q} (hq : Aimed q) : ‖shot q‖ ≤ price :=
  (aim_chord hq hq ⟨zero_lt_one, le_rfl⟩ (norm_zero.trans_le zero_le_one) (by simp)).size

def exposeArrow : VS.of Negative ⇝ VS.of (PortJet × PortJet) :=
  Arrow.byDiff _ _ Aimed shot

theorem expose_reg : exposeArrow.Reg price :=
  mark_reg (by tfast) (fun h => Aimed.safe h) ni_shot
    (fun hx hy hd ht => aim_chord hx hy hd ht le_rfl)

end StableCascade.PortObservation

/-! ## Lifting to histories -/

namespace StableCascade.RegularStages.Arrow.Lin

open Analysis.AsymptoticField
open scoped FastCol

variable [Scale] {A : VS}

variable {X Y : Type} {E F : ℕ → Type}
  [Model X E] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [ModelNorm X E]
  [Model Y F] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [ModelNorm Y F]

theorem zip {f : A.X → MCad X} {g : A.X → MCad Y}
    (hf : Lin A (VS.of (MCad X)) f 1) (hg : Lin A (VS.of (MCad Y)) g 1) :
    Lin A (VS.of (MCad (X × Y))) (fun x => MCad.prod (f x) (g x)) 1 :=
  (hf.pair hg).through (AmbientField.Channel.zip (.of X) (.of Y))

theorem unpack : Lin (VS.of (MCad (X × Y))) (VS.of (MCad X) ×ₚ VS.of (MCad Y))
    (fun (f : MCad (X × Y)) => (f.fst, f.snd)) 1 := by
  let split := fun (f : MCad (X × Y)) => (f.fst, f.snd)
  refine ⟨le_rfl, MCad.ni_fst.prod MCad.ni_snd, fun f =>
    (max_le (MCad.norm_fst_le f) (MCad.norm_snd_le f)).trans (one_mul _).ge, ?_, ?_⟩
  · intro (f : MCad (X × Y)) (g : MCad (X × Y))
    change split (f + g) = split f + split g
    apply Prod.ext <;> exact MCad.ext (fun _ => by simp [split])
  · intro c (f : MCad (X × Y))
    change split (c • f) = c • split f
    apply Prod.ext <;> exact MCad.ext (fun _ => by simp [split])

end StableCascade.RegularStages.Arrow.Lin

namespace StableCascade.PortObservation
open Analysis.AsymptoticField Set StableCascade RegularStages FrameRegistration RegularStages.Arrow
open scoped FastCol FastVector FastVJet

variable [Scale]

/-! ## Padding -/

section

variable {X : Type} {E : ℕ → Type}
  [Model X E] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [ModelNorm X E]

/-- Pad a history with its value at 0 outside the slot life. -/
def padding (v : MCad X) : MCad X :=
  MCad.const (v 0) + MCad.segment 0 Age.last (v - MCad.const (v 0))

def peg (t : Hyper ℝ) : Hyper ℝ :=
  if t ∈ Ico 0 Age.last then t else 0

theorem peg_mem (t) : peg t ∈ Age.life := by
  unfold peg
  split
  · assumption
  · exact ⟨le_rfl, Age.good.last_pos⟩

theorem padding_at (v : MCad X) (t) : padding v t = v (peg t) := by
  rw [padding, MCad.add_apply, MCad.segment_apply, peg]
  split <;> simp

theorem padding_lin : Lin (VS.of (MCad X)) (VS.of (MCad X)) (padding (X := X)) 1 := by
  refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · have h : NearlyInternal (fun v : MCad X => MCad.const (v 0)) := by fun_prop
    exact h.add (NearlyInternalOn.segment (NearlyInternalOn.id.sub h) (.const 0) (.const Age.last))
  · intro v
    refine MCad.norm_le (X := X) fun t => ?_
    rw [padding_at, one_mul]
    exact MCad.norm_apply_le _ _
  · intro v w
    exact MCad.ext (X := X) fun t => by
      rw [MCad.add_apply, padding_at, padding_at, padding_at, MCad.add_apply]
  · intro c v
    exact MCad.ext (X := X) fun t => by
      rw [MCad.smul_apply, padding_at, padding_at, MCad.smul_apply]

end

/-! ## Film of instantaneous inputs -/

variable [p : Params]

open scoped FilmFast

/-- Inputs throughout the life; no clipping. -/
def film (x : Payload.X) : MCad Negative :=
  let f := (note x).1.2
  let m := (note x).2.1
  let F : MCad (Sim 𝓡) :=
    MCad.prod (f.1 : MCad AsymptoticVector3)
      (MCad.prod (f.2.1 : MCad 𝓡) (f.2.2.1 : MCad AsymptoticVector3))
  let M := MCad.prod (m.1 : MCad 𝓡) (m.2.1 : MCad AsymptoticVector3)
  ((F.prod M).prod (placement x)).prod (((regular x).prod (beacon x)).prod (mainTape x))

theorem film_at (x) (t) : film x t = focus x t := by
  simp only [film, MCad.prod_apply]
  rfl

theorem lin_trace : Lin CapsuleExposure.Fax (VS.of Tape) (fun x => SmTime.trace x) 1 :=
  ⟨le_rfl, SmTime.trace_ni, fun x => (SmTime.norm_trace x).trans_le (one_mul _).ge,
    map_add _, map_smul _⟩

abbrev spool := VS.of (MCad Negative)

theorem lin_film : Lin Payload spool film 1 := by
  have i := Lin.wire Payload
  have n := i.fst.fst.fst
  have f := n.fst.snd
  have m := n.snd.fst
  have F := f.fst.zip (f.snd.fst.zip f.snd.snd.fst)
  have M := m.fst.zip m.snd.fst
  have ports := n.fst.fst.zip i.fst.fst.snd
  exact (((F.zip M).zip n.snd.snd.fst).zip (ports.zip (i.snd.fst.through lin_trace)) : _)

theorem focus_aimed {x} (hx : Ready x) {t} (ht : t ∈ Age.life) : Aimed (focus x t) := by
  refine ⟨?_, hx.pose t ht, hx.placed t ht⟩
  rw [← film_at]
  exact (MCad.norm_apply_le _ _).trans
    ((lin_film.bound x).trans ((one_mul _).trans_le hx.size))

def feed (x : Payload.X) : MCad Negative := padding (film x)

theorem feed_at (x) {t} (ht : t ∈ Age.life) : feed x t = focus x t := by
  change t ∈ Ico 0 Age.last at ht
  rw [feed, padding_at, film_at, peg, ite_eq_left ht]

abbrev Movie := MCad (PortJet × PortJet)
abbrev screen := VS.of Movie

open StableCascade.AmbientField.Channel (Depot record record_reg record_out record_push)

abbrev plates := Depot.of Negative
abbrev stereo := Depot.of (PortJet × PortJet)

/-- Through recording paired readings. -/
def exhibit : Payload ⇝ screen :=
  ((record plates stereo exposeArrow).comp (lin feed : Payload ⇝ spool)).restrict
    (fun x => ‖x‖ ≤ cap)

theorem exhibit_ok (x) : exhibit.Ok x ↔ Ready x := by
  change ((True ∧ (∀ t, Aimed (feed x t))) ∧ ‖x‖ ≤ cap) ↔ _
  constructor
  · intro h
    have g (t) (ht : t ∈ Age.life) : Aimed (focus x t) := (feed_at x ht) ▸ h.1.2 t
    exact ⟨h.2, fun t ht => (g t ht).pose, fun t ht => (g t ht).placement⟩
  · intro h
    refine ⟨⟨trivial, fun t => ?_⟩, h.size⟩
    rw [feed, padding_at, film_at]
    exact focus_aimed h (peg_mem _)

variable [FarApart] [Reads] [HarmCol] [HarmColShift] [HarmFrame]

theorem exhibit_reg : exhibit.Reg price := by
  have e : Lin Payload spool feed 1 :=
    lin_film.through (padding_lin (X := Negative))
  have r := (record_reg (A := plates) (B := stereo) expose_reg).comp e.reg
  rw [mul_one] at r
  refine r.restrict ?_
  intro x y _ hx hy
  trop [hx, hy]

theorem exhibit_out {x} (hx : exhibit.Ok x) {t} (ht : t ∈ Age.life) :
    exhibit.out x t = shot (focus x t) := by
  rw [← feed_at _ ht]
  exact record_out (A := plates) (B := stereo) expose_reg (x := feed x) hx.1.2 t

theorem exhibit_push {x} (hx : exhibit.Ok x) (v) {t} (ht : t ∈ Age.life) :
    exhibit.push x v t = dshot (focus x t) (focus v t) := by
  rw [← feed_at _ ht, ← feed_at _ ht]
  exact record_push (A := plates)
    (B := stereo) expose_reg (x := feed x) hx.1.2 (feed v) t

end StableCascade.PortObservation

/-! ## Completion of the reading stage -/

namespace StableCascade.PortObservation
open Analysis.AsymptoticField Set StableCascade
open scoped FastCol FastVector FastVJet

variable [Scale] [p : Params]

open FrameRegistration RegularStages RegularStages.Arrow
open scoped FilmFast

namespace Strip

/-- Repack recordings: k in child time, j in slot time. -/
def pack (m : Movie) : Ribbon × Ribbon :=
  (child m.fst, m.snd)

abbrev outputs : VS := Jet ×ₚ Jet

theorem pack_lin : Lin screen outputs pack 1 := by
  have c : Lin Jet Jet child 1 := lin_clm (A := Jet) (B := Jet) child le_rfl
    (NearlyInternalOn.retime NearlyInternalOn.id (.const _) (.const _)) (MCad.norm_retime ..)
  have h := Lin.unpack (X := PortJet) (Y := PortJet)
  exact ((h.fst.through c).pair h.snd : _)

/-- Keep final records on slot life only. -/
def crop := MCad.segment (X := PortJet) 0 Age.last

def trim (v : Ribbon × Ribbon) := (crop v.1, crop v.2)

theorem trim_lin : Lin outputs outputs trim 1 := by
  have c : Lin Jet Jet crop 1 := lin_clm (A := Jet) (B := Jet) crop le_rfl
    (NearlyInternalOn.segment NearlyInternalOn.id (X := PortJet) (.const 0) (.const Age.last))
    (MCad.norm_segment (X := PortJet) ..)
  exact (((Lin.wire outputs).fst.through c).pair ((Lin.wire outputs).snd.through c) : _)

theorem crop_eq (w) {t} (ht : t ∈ Age.life) : crop w t = w t :=
  (MCad.segment_apply ..).trans (ite_eq_left ht)

theorem crop_zero (w) {t} (ht : t ∉ Age.life) : crop w t = 0 :=
  (MCad.segment_apply ..).trans (ite_eq_right ht)

theorem side_lin : Lin Payload (VS.of Tape) sideTape 1 :=
  (Lin.wire Payload).snd.snd.through lin_trace

theorem outside_lin [Reads] [FarApart] : Lin (VS.of Tape) Jet outside price :=
  lin_clm (A := VS.of Tape) (B := Jet) (L := price) outside (by trop []) Reads.ni_outside (by
    change ‖outside‖ ≤ price
    apply ContinuousLinearMap.opNorm_le_bound _ (by trop [])
    intro w
    refine MCad.norm_le fun t => ?_
    exact (Reads.out_norm_le w t).trans (by trop [MCad.norm_apply_le w t]))

variable [Score]

def warpFee (w : MCad 𝓡) : Ribbon :=
  MCad.post (fun p : 𝓡 × PortJet => -(p.1 • p.2)) (w.prod Score.H')

omit [Score] in
private theorem negMul :
    NearlyInternal (fun p : 𝓡 × PortJet => -(p.1 • p.2)) := by fun_prop

theorem warpFee_at (w) (t) : warpFee w t = -(w t • Score.H' t) := by
  rw [warpFee, MCad.post_apply negMul, MCad.prod_apply]

/-- Linear adjustment, including exterior contribution of side reports. -/
def overlay (x : Payload.X) : Ribbon × Ribbon :=
  (warpFee (childWarp x), outside (sideTape x))

/-- Boost and subtraction of score. -/
def offset : Ribbon × Ribbon :=
  (MCad.const bonus - Score.H, -Score.J)

/-- Whole stage with output adjustments. -/
def stage : Payload ⇝ outputs where
  Ok := exhibit.Ok
  out x := trim (pack (exhibit.out x) + overlay x + offset)
  push x v := trim (pack (exhibit.push x v) + overlay v)

variable [Score.Valid] [FarApart]

theorem warpFee_lin : Lin Rate Jet warpFee price := by
  have ni : NearlyInternal (fun w : MCad 𝓡 => w.prod Score.H') :=
    (MCad.ni_prod (X := 𝓡) (Y := PortJet)).after (f := fun w => (w, Score.H'))
      (NearlyInternalOn.id.prod (.const Score.H'))
  refine ⟨by trop [], ((MCad.ni_post negMul).after ni : _), ?_, ?_, ?_⟩
  · intro (w : MCad 𝓡)
    refine MCad.norm_le (f := warpFee w) fun t => ?_
    rw [warpFee_at]
    trop [MCad.norm_apply_le w t, MCad.norm_apply_le Score.H' t, Score.Valid.H'_norm]
  · intro (u : MCad 𝓡) (v : MCad 𝓡)
    change warpFee (u + v) = warpFee u + warpFee v
    exact MCad.ext fun t => by
      rw [MCad.add_apply, warpFee_at, warpFee_at, warpFee_at, MCad.add_apply, add_smul, neg_add]
  · intro c (u : MCad 𝓡)
    change warpFee (c • u) = c • warpFee u
    exact MCad.ext fun t => by simp [warpFee_at, mul_smul]

variable [Reads]

theorem overlay_lin : Lin Payload outputs overlay price :=
  (((Lin.wire Payload).fst.snd.through warpFee_lin).pair (side_lin.through outside_lin) : _)

variable [HarmFrame] [HarmCol] [HarmColShift]

theorem stage_reg : stage.Reg price := by
  have r := pack_lin.reg.comp exhibit_reg
  rw [one_mul] at r
  have s := (r.plus overlay_lin.reg).plus
    ((reg_const (B := outputs) offset).mono r.one)
  have e := trim_lin.reg.comp s
  rw [one_mul] at e
  refine reg_congr e (fun _ => ⟨fun h => ⟨⟨⟨⟨h, trivial⟩, trivial⟩, trivial⟩, trivial⟩,
    fun h => h.1.1.1.1⟩) rfl ?_
  funext x v
  exact congrArg trim (add_zero _).symm

omit [HarmFrame] [HarmCol] [HarmColShift] [Score.Valid] [FarApart] in
private theorem read_of_movie (x : Dot Payload.X) (hx : Ready x.val) (m n : Movie)
    (hm : ∀ t ∈ Age.life, m t = shot (focus x.val t))
    (hn : ∀ t ∈ Age.life, n t = dshot (focus x.val t) (focus x.vel t)) :
    Readout x (trim (pack m + overlay x.val + offset), trim (pack n + overlay x.vel)) := by
  refine ⟨hx, ?_, ?_, ?_, ?_, ?_⟩ <;> intro t ht
  · change crop (child m.fst + warpFee (childWarp x.val) + (MCad.const bonus - Score.H)) t = _
    rw [crop_eq _ ht, MCad.add_apply, MCad.add_apply, warpFee_at, MCad.sub_apply, MCad.const_apply,
      child_apply, MCad.fst_apply, hm _ (cavity_subset (dn_mem ht)),
      add_right_comm, ← add_sub_assoc]
    exact (sub_eq_add_neg _ _).symm
  · change crop (m.snd + outside (sideTape x.val) + -Score.J) t = _
    rw [crop_eq _ ht, MCad.add_apply, MCad.add_apply, Reads.outside_at, MCad.neg_apply,
      MCad.snd_apply, hm _ ht]
    exact (sub_eq_add_neg _ _).symm
  · change crop (child n.fst + warpFee (childWarp x.vel)) t = _
    rw [crop_eq _ ht, MCad.add_apply, warpFee_at, child_apply, MCad.fst_apply,
      hn _ (cavity_subset (dn_mem ht))]
    exact (sub_eq_add_neg _ _).symm
  · change crop (n.snd + outside (sideTape x.vel)) t = _
    rw [crop_eq _ ht, MCad.add_apply, Reads.outside_at, MCad.snd_apply, hn _ ht]
  · exact ⟨crop_zero _ ht, crop_zero _ ht, crop_zero _ ht, crop_zero _ ht⟩

omit [Score.Valid] in
theorem stage_read {x y} (h : stage.At x y) : Readout x y := by
  obtain ⟨hx, rfl⟩ := h
  exact read_of_movie x ((exhibit_ok _).mp hx)
    (exhibit.out x.val) (exhibit.push x.val x.vel)
    (fun _ ht => exhibit_out hx ht) (fun _ ht => exhibit_push hx x.vel ht)

end Strip
end StableCascade.PortObservation

namespace StableCascade.PortObservation
open Analysis.AsymptoticField StableCascade

theorem stage [HarmFrame] [HarmCol] [HarmColShift] :
    WStep (FarApart Reads FrameRegistration.Score.Valid) (Op : Op.Law) := by
  filter_upwards
  intros
  let : Op := ⟨Strip.stage⟩
  exact ⟨this, exhibit_ok, Strip.stage_read, Strip.stage_reg⟩

end StableCascade.PortObservation

end

end OAI.MathematicalPhysics.NavierStokes
