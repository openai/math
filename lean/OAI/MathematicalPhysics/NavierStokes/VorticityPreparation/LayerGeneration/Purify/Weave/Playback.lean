module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PacketAmplitudeRecordsAndPrices
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Weave.DataAndPilotEnvelopeConstruction
import OAI.Analysis.VectorCalculus.Complex

/-!
# From reference envelopes to packets

`Fits`: bounds and support of the two seat envelopes.
`play`: packet in actual coordinates, their sum after unwinding
and inserting the wave (and the appropriate coefficient convention).
We check bounds, and intertwining with curl and scrub.
Also helpers for the final summation over carriers.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Weave

open Set Metric VortexLayer
open scoped FastNormed FastVector ContDiff ComplexConjugate

variable {p : TierBudgets}

section
/-!
## Row geometry

A seat uses one of the two tilt signs throughout each round. The row
mask doesn't shear it; the tilt always shears it linearly. We unwind
the tilts *exactly*, not merely up to a small displacement.
-/

/-- Which row centers a seat occupies. -/
def Focus (c : Bool) (u : ℝ) : Prop :=
  u = pilotRow c ∨ u = dataRow ∧ c = false

/-- Localization of a field in reference coordinates. -/
def Seated (p : TierBudgets) (c : Bool) (F : Field) : Prop :=
  ∀ x, F x ≠ 0 → ∃ u, Focus c u ∧ InRow p u 0.02 x

lemma seated_site {w : Job p} {k c} {s : Scale p} {n F A}
    (h : Swatch s (w.site k c) n F A) (hn : n ≤ limit p) : Seated p c F := by
  intro x hx
  obtain ⟨y, hy, hd⟩ := h.loc x hx
  have g : ∃ u, Focus c u ∧ InRow p u 0.01 y := by
    rcases hy with h | h
    · exact ⟨_, .inr ⟨rfl, h.2.1⟩, w.canvas.seat _ h.1⟩
    exact ⟨_, .inl rfl, h.1⟩
  obtain ⟨u, hu, h⟩ := g
  exact ⟨u, hu, h.enlarge ((PiLp.dist_apply_le x y 1).trans
    ((hd.trans (halo_mono p hn)).trans (by payfund []))) (by norm_num)⟩

lemma mask_on {C} (st : Stencil C) {c u} (hu : Focus c u) {j : ℤ} {t} (ht : |t - j - u| ≤ 0.04) :
    maskProfile t = 0 := by
  apply st.mask_zero
  use j
  rcases hu with rfl | ⟨rfl, _⟩
  · exact .inr ⟨c, ht⟩
  exact .inl ht

lemma focus_false {u} (hu : Focus false u) : u ∈ Icc 0.2 0.32 := by
  rcases hu with rfl | ⟨rfl, _⟩ <;> norm_num [pilotRow, dataRow]

lemma focus_true {u} (hu : Focus true u) : u = 0.75 := by
  rcases hu with rfl | ⟨rfl, h⟩
  · rfl
  contradiction

lemma tilt_on {C} (st : Stencil C) {c u} (hu : Focus c u) {j : ℤ} {t} (ht : |t - j - u| ≤ 0.04) :
    tiltProfile t = -face c * (t - j) := by
  rw [abs_le] at ht
  cases c
  · obtain ⟨h₁, h₂⟩ := focus_false hu
    rw [st.tilt_lo j ⟨by linear_combination ht.1 + h₁, by linear_combination ht.2 + h₂⟩]
    simp [face]
  · rw [focus_true hu] at ht
    rw [st.tilt_hi j ⟨by linear_combination ht.1, by linear_combination ht.2⟩]
    simp [face]

lemma slope_on {C} (st : Stencil C) {c u} (hu : Focus c u) {j : ℤ} {t} (ht : |t - j - u| ≤ 0.02) :
    deriv maskProfile t = 0 ∧ deriv tiltProfile t = -face c := by
  have h : Continuous (fun z : ℝ => |z - j - u|) := by fun_prop
  have he : ∀ᶠ z in nhds t, |z - j - u| < 0.04 :=
    h.continuousAt.eventually (gt_mem_nhds (ht.trans_lt (by norm_num)))
  have hm : maskProfile =ᶠ[nhds t] fun _ => 0 := he.mono fun _ hh => mask_on st hu hh.le
  have hl : tiltProfile =ᶠ[nhds t] fun z => -face c * (z - j) :=
    he.mono fun _ hh => tilt_on st hu hh.le
  rw [hm.deriv_eq, hl.deriv_eq, deriv_const,
    (((hasDerivAt_id' t).sub_const _).const_mul _).deriv, mul_one]
  exact ⟨rfl, rfl⟩

variable (a : Setting p)

lemma back_formula (b x) :
    (Shear.tilt b).back a x =
      x - (p.stripe * face b * tiltProfile (x 1 / p.stripe)) • unitVec 0 := rfl

/-- Through the odd beats, taking actual to reference uses exactly
the back-map for the initial tilt. -/
def unwind (b : Bool) : R3 → R3 :=
  if b then (Shear.tilt false).back a else id

@[simp] lemma unwind_false : unwind a false = id := rfl

lemma unwind_y (b x) : unwind a b x 1 = x 1 := by
  cases b
  · rfl
  exact (Shear.tilt false).back_coord ..

lemma unwind_step (b x) :
    unwind a b ((Shear.tilt b).back a x) = unwind a (!b) x := by
  cases b
  · rfl
  change (Shear.tilt false).back a _ = x
  rw [back_formula]
  rw [show (Shear.tilt true).back a x 1 = x 1 from (Shear.tilt true).back_coord ..,
    back_formula]
  simp [face]

variable [Taut a]

lemma tilt_back (f : Frame) {u} (hu : Focus f.seat u) {j : ℤ} {x : R3}
    (hx : |x 1 / p.stripe - j - u| ≤ 0.04) :
    (Shear.tilt f.parity).back a x =
      x + (face f.sign * (x 1 - j * p.stripe)) • unitVec 0 := by
  rw [back_formula, tilt_on (stencil a) hu hx,
    sub_eq_add_neg, ← neg_smul, Frame.sign, face_xor]
  congr 2
  have hs : 0 < p.stripe := by payfund []
  field_simp

lemma unwind_dist (b x) : dist (unwind a b x) x ≤ p.V ^ (0.26 : ℝ) := by
  rw [unwind]; split
  · rw [Shear.back, dist_eq_norm_sub, sub_sub_cancel_left, norm_neg]
    exact (Taut.plates (a := a)).short (by simp) _
  rw [id, dist_self]
  payfund []

lemma matrix_y (f : Frame) (z) : f.matrix z 1 = z 1 := by
  rw [Frame.matrix]; split
  · simp
  rfl

lemma unwind_local (f : Frame) {u} (hu : Focus f.seat u) (x) {z} (hz : ‖z‖ ≤ 1)
    (h : InRow p u 0.02 (x + z)) :
    unwind a f.parity (x + z) = unwind a f.parity x + f.matrix z := by
  obtain ⟨j, hj⟩ := h
  have hx : |x 1 / p.stripe - j - u| ≤ 0.04 := by
    apply rowBound_enlarge hj _ (by norm_num)
    exact (PiLp.dist_apply_le x (x + z) 1).trans (by simpa using hz.trans (by norm_num))
  unfold unwind Frame.matrix
  split
  · let g : Frame := ⟨false, f.seat⟩
    rw [tilt_back a g hu (hj.trans (by norm_num)), tilt_back a g hu hx,
      show g.sign = f.seat by simp [Frame.sign, g], add_apply, one_apply_eq_self,
      smul_apply, elementary_apply, ← mul_smul]
    rw [show (x + z) 1 = x 1 + z 1 from rfl, add_sub_right_comm, mul_add, add_smul]
    abel
  rfl

lemma seat_or_zero {c F} (hs : Seated p c F) {x y : R3} (h : x 1 = y 1)
    (hy : ¬∃ u, Focus c u ∧ InRow p u 0.02 y) : F x = 0 := by
  by_contra ne
  obtain ⟨u, hu, j, hj⟩ := hs x ne
  rw [h] at hj
  exact hy ⟨u, hu, j, hj⟩

lemma unwind_shift (f : Frame) {F} (hs : Seated p f.seat F) (x) {z} (hz : ‖z‖ ≤ 1) :
    F (unwind a f.parity (x + z)) = F (unwind a f.parity x + f.matrix z) := by
  by_cases h : ∃ u, Focus f.seat u ∧ InRow p u 0.02 (x + z)
  · obtain ⟨u, hu, hr⟩ := h
    rw [unwind_local a f hu x hz hr]
  have hy : (unwind a f.parity x + f.matrix z) 1 = (x + z) 1 := by
    change unwind a f.parity x 1 + f.matrix z 1 = _
    rw [unwind_y, matrix_y]; rfl
  rw [seat_or_zero hs (unwind_y a f.parity _) h, seat_or_zero hs hy h]

def anchor (f : Frame) (x) := unwind a f.parity x - f.matrix x

lemma unwind_affine (f : Frame) {F} (hs : Seated p f.seat F) (x) :
    F ∘ unwind a f.parity =ᶠ[nhds x] fun y => F (anchor a f x + f.matrix y) := by
  filter_upwards [closedBall_mem_nhds x zero_lt_one] with y hy
  have h := unwind_shift a f hs x (show ‖y - x‖ ≤ 1 by rw [← dist_eq_norm_sub]; exact hy)
  rw [add_sub_cancel, map_sub, ← add_sub_assoc, ← sub_add_eq_add_sub] at h
  exact h

lemma unwind_has (f : Frame) {F} (hs : Seated p f.seat F)
    (hd : Differentiable ℝ F) (x) :
    HasFDerivAt (F ∘ unwind a f.parity)
      ((fderiv ℝ F (unwind a f.parity x)).comp f.matrix) x := by
  have hx := f.matrix.hasFDerivAt (x := x) |>.const_add (anchor a f x)
  have h := (hd _).hasFDerivAt.comp x hx
  rw [show anchor a f x + f.matrix x = _ from sub_add_cancel ..] at h
  exact h.congr_of_eventuallyEq (unwind_affine a f hs x)

lemma unwind_cloth (f : Frame) {F} (hs : Seated p f.seat F)
    {r A} (h : Cloth r F A) (hr : 0 ≤ r) :
    Cloth (r / 2) (F ∘ unwind a f.parity) A :=
  fun _ x => ((h _ _).pull f.matrix (by pay [f.norm_matrix, hr])).congr
    (unwind_affine a f hs x)

lemma unwind_diff (b) : Differentiable ℝ (unwind a b) := by
  rw [unwind]; split
  · exact fun x => ((Taut.plates (a := a)).bwd _ x).differentiableAt
  exact differentiable_id

lemma unwind_bound (b x) : ‖fderiv ℝ (unwind a b) x‖ ≤ p.hard := by
  rw [unwind]; split
  · have h := Taut.plates (a := a)
    rw [(h.bwd _ x).fderiv, ← norm_transp]
    exact (h.mat _ false 0 x).norm_le.trans_eq (mul_one _)
  rw [fderiv_id, ContinuousLinearMap.norm_id]
  payfund []

/-! ### Exact packets -/

/-- Vortex phase after tilt. -/
def slant (k : ℝ) (b : Bool) (x : R3) := cis (k * (x 0 + face b * x 1))

@[simp] lemma norm_slant (k b x) : ‖slant k b x‖ = 1 := norm_cis _

lemma cis_lattice {k} (hk : Snapped p k) (n : ℤ) :
    cis (k * n) = 1 := by
  obtain ⟨m, rfl⟩ := hk.lattice
  rw [cis, ← Complex.exp_int_mul_two_pi_mul_I (m * n)]
  congr 1
  push_cast
  ring

lemma map_real_smul (z : ℝ) (v : R3) :
    ofRealVec ℂ (z • v) = (z : ℂ) • ofRealVec ℂ v := by
  rw [map_smul]; exact (Complex.coe_smul ..).symm

lemma tilt_slope (f : Frame) {x}
    (h : ∃ u, Focus f.seat u ∧ InRow p u 0.02 x) :
    ofRealVec ℂ ((Shear.tilt f.parity).slope a x) =
      -(face f.sign : ℂ) • unitVec 0 := by
  obtain ⟨u, hu, j, hj⟩ := h
  rw [Shear.slope, (slope_on (stencil a) hu hj).2, mul_neg, Frame.sign, face_xor,
    map_real_smul, ofRealVec_unitVec, Complex.ofReal_neg]

lemma tilt_wave (f : Frame) {k} (hk : Snapped p k) {x}
    (h : ∃ u, Focus f.seat u ∧ InRow p u 0.02 x) :
    wave k ((Shear.tilt f.parity).back a x) = slant k f.sign x := by
  obtain ⟨u, hu, j, hj⟩ := h
  obtain ⟨n, hn⟩ : ∃ n : ℤ, -(face f.sign * (j * p.stripe)) = n := by
    let m : ℤ := j * ⌈p.V ^ (0.25 : ℝ)⌉₊
    have hm : (m : ℝ) = j * p.stripe := by simp [m, TierBudgets.stripe]
    cases f.sign
    · exact ⟨-m, by simp [face, hm]⟩
    exact ⟨m, by simp [face, hm]⟩
  have eq : (Shear.tilt f.parity).back a x 0 = x 0 + face f.sign * x 1 + n := by
    rw [tilt_back a f hu (hj.trans (by norm_num)), ← hn]
    simp [mul_add, sub_eq_add_neg, add_assoc]
  rw [wave_as, slant, eq, mul_add, cis_add, cis_lattice hk, mul_one]

def note (f : Frame) (k : ℝ) (z : ℂ) (F : Field) (x : R3) :=
  (z * wave k x) • F (unwind a f.parity x)

lemma mask_note (f : Frame) {F} (hs : Seated p f.seat F) (k z vort) :
    a.relabel .mask vort (note a f k z F) = note a f k z F := by
  funext x
  rw [Setting.relabel]
  by_cases h : ∃ u, Focus f.seat u ∧ InRow p u 0.02 x
  · obtain ⟨u, hu, j, hj⟩ := h
    have hb : Shear.mask.back a x = x := by
      change x - (p.stripe * maskProfile _) • _ = x
      rw [mask_on (stencil a) hu (hj.trans (by norm_num)), mul_zero, zero_smul, sub_zero]
    have hz : Shear.mask.slope a x = 0 := by
      rw [Shear.slope, (slope_on (stencil a) hu hj).1, zero_smul]
    rw [hb]
    cases vort
    · rw [mat_impulse, hz, map_zero, sub_apply, outer_apply, dot_zero_left, zero_smul, sub_zero]
      rfl
    rw [mat_vortex, hz, map_zero, add_apply, outer_apply, smul_zero, add_zero]; rfl
  have hy := (unwind_y a f.parity _).trans (Shear.mask.back_coord a x)
  rw [note, note, seat_or_zero hs hy h, seat_or_zero hs (unwind_y a f.parity _) h,
    smul_zero, smul_zero, map_zero]

omit [Taut a] in
lemma tilt_low (f : Frame) {F} (ht : Transverse F) :
    a.relabel (.tilt f.parity) false (note a f 0 1 F) =
      note a f.next 0 1 F := by
  funext x
  rw [Setting.relabel, note, note, wave_zero, wave_zero, unwind_step,
    mul_one, one_smul, one_smul, mat_impulse, sub_apply, outer_apply,
    Shear.slope, map_real_smul, ofRealVec_unitVec, dot_smul_left,
    dot_unitVec_left, ht, mul_zero, zero_smul, sub_zero]
  rfl

lemma tilt_high (f : Frame) {F} (hs : Seated p f.seat F)
    {k} (hk : Snapped p k) (x) :
    a.relabel (.tilt f.parity) true (note a f k 1 F) x =
      slant k f.sign x • bend f (F (unwind a (!f.parity) x)) := by
  rw [Setting.relabel, note, unwind_step, one_mul]
  by_cases h : ∃ u, Focus f.seat u ∧ InRow p u 0.02 x
  · rw [map_smul, tilt_wave a f hk h, mat_vortex, tilt_slope a f h, add_apply,
      one_apply_eq_self, outer_apply, dot_unitVec_left,
      smul_comm _ (-(face f.sign : ℂ)), neg_smul, bend_apply, sub_eq_add_neg]
    rfl
  rw [seat_or_zero hs (unwind_y a (!f.parity) x) h, map_zero, smul_zero,
    smul_zero, map_zero]

end

/-!
## Playing reference envelopes in actual coordinates
-/

open Beat

/-! ### Two heat averages in actual coordinates -/

section
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def fog (p : TierBudgets) (y : Bool) (F : R3 → E) (x) :=
  (mistLaw p y).mean (fun z => F (x + drift p y z))

lemma scrub_fog (p) : (p : TierBudgets).scrub (E := E) = fog p false := rfl
lemma heat_fog (p) : (p : TierBudgets).heatY (E := E) = fog p true := rfl

variable (p) (y : Bool)

lemma fog_add {F G : R3 → E} (hF : Continuous F) (hG : Continuous G) :
    fog p y (F + G) = fog p y F + fog p y G := by
  funext x
  have h := continuous_const (y := x) |>.add (continuous_drift p y)
  exact (mist_good p y).add (hF.comp h) (hG.comp h)

lemma fog_map [CompleteSpace E] [CompleteSpace H] (L : E →L[ℝ] H)
    {F : R3 → E} (hF : Continuous F) :
    fog p y (L ∘ F) = L ∘ fog p y F := by
  funext x
  exact (mist_good p y).map L (hF.comp (continuous_const.add (continuous_drift p y)))

lemma fog_smul (t : ℝ) (F : R3 → E) : fog p y (t • F) = t • fog p y F :=
  funext fun _ => Sampler.smul t

lemma fog_close {F G : R3 → E} (hF : Continuous F) (hG : Continuous G)
    {B} (h : ∀ x, ‖F x - G x‖ ≤ B) (x) : ‖fog p y F x - fog p y G x‖ ≤ B := by
  have hd : Continuous (fun z => x + drift p y z) :=
    continuous_const.add (continuous_drift p y)
  change ‖(mistLaw p y).mean (F ∘ fun z => x + drift p y z) -
    (mistLaw p y).mean (G ∘ fun z => x + drift p y z)‖ ≤ B
  rw [← (mist_good p y).sub (hF.comp hd) (hG.comp hd)]
  exact (mist_good p y).norm (fun _ _ => h _)

lemma fog_sum {ι : Type} {s : Finset ι} {F : ι → R3 → E}
    (hc : ∀ i ∈ s, Continuous (F i)) :
    fog p y (∑ i ∈ s, F i) = ∑ i ∈ s, fog p y (F i) := by
  funext x
  simp_rw [fog, Sampler.mean, Finset.sum_apply, Finset.smul_sum]
  apply MeasureTheory.integral_finsetSum
  exact fun i hi => (mist_good p y).integ ((hc i hi).comp
    (continuous_const.add (continuous_drift p y)))

end

section
variable (a : Setting p) [Taut a]

lemma note_diff (f k z) {F : Field} (hF : Differentiable ℝ F) :
    Differentiable ℝ (note a f k z F) :=
  (differentiable_const z |>.mul (fun x => (wave_has k x).differentiableAt)).smul
    (hF.comp (unwind_diff _ _))

lemma fog_note (y) (f : Frame) (l z l') (h : y = false → l' = l)
    {F} (hs : Seated p f.seat F) (hd : Differentiable ℝ F) :
    fog p y (note a f l z F) = note a f l z ((mistGear p f l' y).run F) := by
  have ht u : wave l' (drift p y u) = wave l (drift p y u) := by
    cases y
    · rw [h rfl]
    simp [wave_as]
  funext x
  conv_rhs => rw [note]
  rw [fog, mist_actual _ _ _ hd, ← Sampler.smul]
  apply Sampler.congr
  intro u hu
  rw [note, wave_add, ht, ← mul_assoc, ← mul_smul,
    unwind_shift a f hs _ ((drift_size hu).1.trans (by payfund []))]

lemma curl_note (f : Frame) (l) {F} (hs : Seated p f.seat F)
    (hd : Differentiable ℝ F) :
    curl (note a f l (coeff l) F) = note a f l 1 ((vortex f l).run F) := by
  funext x
  unfold note
  rw [curl_packet l x hd (unwind_has a f hs hd x), one_mul]

end

/-! ### Play two seats together -/

lemma curl_add {F G : Field} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) :
    curl (F + G) = curl F + curl G :=
  funext fun x => curl_op.add (hF x) (hG x)

lemma relabel_add (a : Setting p) (g v F G) :
    a.relabel g v (F + G) = a.relabel g v F + a.relabel g v G :=
  funext fun _ => map_add _ _ _

abbrev Duo := Bool → Field

def duoWash (p : TierBudgets) (j : ℕ) (l : ℝ) (G : Duo) : Duo :=
  fun c => (wash p (frame j c) l).run (G c)

def duoHeat (p : TierBudgets) (j : ℕ) (G : Duo) : Duo :=
  fun c => (heat p (frame j c)).run (G c)

def duoCurl (j : ℕ) (l : ℝ) (G : Duo) : Duo :=
  fun c => (vortex (frame j c) l).run (G c)

def duoTool (a : Setting p) (j : ℕ) (l : ℝ) (o : Bool) (G : Duo) : Duo :=
  fun c => (tool a (frame j c) l o).run (G c)

namespace Job
variable (w : Job p)

def play (j : ℕ) (l : ℝ) (z : ℂ) (G : Duo) : Field :=
  note w.a (frame j false) l z (G false) +
  note w.a (frame j true) l z (G true)

/-- Nominal physical impulse packet at beat. -/
def script (f : Target) (k : ℝ) (b : Beat) :=
  w.play b.j (carrier p b.j k) (coeff (carrier p b.j k)) (w.part f k b)

def raw (j : ℕ) (G : Duo) := fun x =>
  (G false + G true) (unwind w.a (oddFlag j) x)

lemma play_raw (j l z G x) :
    w.play j l z G x = (z * wave l x) • w.raw j G x :=
  (smul_add ..).symm

lemma play_close (j l) {z} (hz : ‖z‖ ≤ 1) {G H : Duo} {A}
    (h : ∀ c x, ‖G c x - H c x‖ ≤ A) (x) :
    ‖w.play j l z G x - w.play j l z H x‖ ≤ 2 * A := by
  rw [play_raw, play_raw, ← smul_sub, norm_smul, norm_mul, norm_wave, mul_one,
    raw, raw, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) hz) ?_
  rw [two_mul]
  exact (norm_add_le ..).trans (add_le_add (h ..) (h ..))

lemma play_bar (j l z) {G H : Duo} (h : ∀ c, H c = bar ∘ G c) :
    w.play j (-l) (conj z) H = bar ∘ w.play j l z G := by
  funext x
  rw [Function.comp_apply, play_raw, play_raw, bar_smul, map_mul, wave_neg,
    raw, raw, Pi.add_apply, Pi.add_apply, h, h, map_add]
  rfl

lemma script_bar {f} (hf : w.Request f) {k} (hk : k ∈ w.Λ) (b) :
    w.script f (-k) b = bar ∘ w.script f k b := by
  rw [script, script, carrier_neg, coeff_neg]
  exact w.play_bar _ _ _ (w.part_mirror hf hk b)

structure Fits (k : ℝ) (n : ℝ) (G : Duo) (A : ℝ) : Prop where
  lower : 0 ≤ n
  upper : n ≤ 100
  swatch c : Swatch (dataScale p) (w.site k c) (placeSlot p + n) (G c) A

lemma fits {f} (hf : w.Request f) {k} (hk : k ∈ w.Λ) {b : Beat} (hb : b.OK p) :
    w.Fits k 0 (w.part f k b) 1e16 :=
  ⟨le_rfl, by norm_num, fun c => by rw [add_zero]; exact w.part_info hf hk hb c⟩

lemma fits_data {f} (hf : w.Request f) {k} (hk : k ∈ w.Λ) {b : Beat} (hb : b.OK p) :
    w.Fits k 0 (w.data f k b) (p.D ^ (0.98 : ℝ)) :=
  ⟨le_rfl, by norm_num, fun c => by
    rw [add_zero]; exact (w.data_info hf hk hb c).1.enlarge subset_union_left⟩

end Job

abbrev envelopeRad (p : TierBudgets) := p.κ ^ (-0.9811 : ℝ)
abbrev waveRad (p : TierBudgets) := (p.tierBudget 180000)⁻¹

namespace Job.Fits
variable {w : Job p} {k n G A} (h : w.Fits k n G A)
include h

lemma nn : 0 ≤ A := (h.swatch false).nn

lemma floor : 0 ≤ placeSlot p + n := by payfund [h.lower]

lemma ceil : placeSlot p + n ≤ limit p := by payfund [h.lower, h.upper]

lemma ceil_next : placeSlot p + n + 1 ≤ limit p := by payfund [h.lower, h.upper]

lemma seat (c) : Seated p c (G c) := seated_site (h.swatch c) h.ceil

lemma diff (c) : Differentiable ℝ (G c) := (h.swatch c).cloth.diff

lemma note_regular (j c l z) : Differentiable ℝ (note w.a (frame j c) l z (G c)) :=
  note_diff _ _ _ _ (h.diff c)

lemma unwound (j c) :
    Cloth (envelopeRad p) (G c ∘ unwind w.a (oddFlag j)) A := by
  have hl := (dataScale p).rad_min h.ceil
  exact (unwind_cloth w.a (frame j c) (h.seat c) (h.swatch c).cloth
    ((dataScale p).rad_pos h.ceil).le).shrink (by payfund [hl])

lemma raw_cloth (j) : Cloth (envelopeRad p) (w.raw j G) (2 * A) := by
  rw [two_mul]
  exact (h.unwound j false).add (h.unwound j true)

lemma play_cloth (j) {l} (hl : Snapped p l) {z} (hz : ‖z‖ ≤ 1) :
    Cloth (waveRad p) (w.play j l z G) (8 * A) := by
  have ht := wave_cloth (by payfund [hl.hi] : waveRad p * |l| ≤ 1)
  rw [funext (w.play_raw j l z G)]
  apply (((Cloth.const z).smul ht).smul
    ((h.raw_cloth j).shrink (by payfund []))).relax
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hz (by norm_num))
    (by pay [h.nn])).trans (by linarith only [h.nn])

lemma play_fog (y j l z l') (hl : y = false → l' = l) :
    fog p y (w.play j l z G) =
      w.play j l z (fun c => (mistGear p (frame j c) l' y).run (G c)) := by
  rw [play, fog_add _ _ (h.note_regular _ _ _ _).continuous
    (h.note_regular _ _ _ _).continuous,
    fog_note _ _ _ _ _ _ hl (h.seat false) (h.diff false),
    fog_note _ _ _ _ _ _ hl (h.seat true) (h.diff true)]
  rfl

lemma play_wash (j l z) :
    p.scrub (w.play j l z G) = w.play j l z (duoWash p j l G) :=
  h.play_fog false j l z l (fun _ => rfl)

lemma play_heat (j l z) :
    p.heatY (w.play j l z G) = w.play j l z (duoHeat p j G) :=
  h.play_fog true j l z 0 (by simp)

lemma play_curl (j l) :
    curl (w.play j l (coeff l) G) = w.play j l 1 (duoCurl j l G) := by
  rw [play, curl_add (h.note_regular _ _ _ _) (h.note_regular _ _ _ _),
    curl_note _ _ _ (h.seat false) (h.diff false),
    curl_note _ _ _ (h.seat true) (h.diff true)]
  rfl

lemma play_mask (j l z v) :
    w.a.relabel .mask v (w.play j l z G) = w.play j l z G := by
  rw [play, relabel_add, mask_note _ _ (h.seat false), mask_note _ _ (h.seat true)]

lemma mist_fits (y j l) (hn : n + 1 ≤ 100) :
    w.Fits k (n + 1) (fun c => (mistGear p (frame j c) l y).run (G c)) (2 * A) := by
  refine ⟨by pay [h.lower], hn, fun c => ?_⟩
  rw [← add_assoc]
  apply ((mist_near _ _ True l y).run (h.swatch c) h.floor h.ceil_next).relax
  payfund [mist_bound (p := p) (frame j c) l y, h.nn]

lemma washed (j l) (hn : n + 1 ≤ 100) :
    w.Fits k (n + 1) (duoWash p j l G) (2 * A) :=
  h.mist_fits false j l hn

lemma heated (j) (hn : n + 1 ≤ 100) :
    w.Fits k (n + 1) (duoHeat p j G) (2 * A) :=
  h.mist_fits true j 0 hn

lemma curled (j) {l} (hl : Snapped p l) (hn : n + 1 ≤ 100) :
    w.Fits k (n + 1) (duoCurl j l G) (p.κ ^ 2 * A) := by
  refine ⟨by pay [h.lower], hn, fun c => ?_⟩
  rw [← add_assoc]
  apply ((vortex_near _ _ _ not_false).run (h.swatch c) h.floor h.ceil_next).relax
  have he : ‖(vortex (frame j c) l).matrix‖ ≤ 1 := norm_edge l
  payfund [he, coeff_bound hl, h.nn]

lemma tooled (j) {l} (hl : Snapped p l) (o) (hn : n + 1 ≤ 100) :
    w.Fits k (n + 1) (duoTool w.a j l o G) (4 * A) := by
  refine ⟨by pay [h.lower], hn, fun c => ?_⟩
  rw [← add_assoc]
  apply ((tool_near _ _ _ _ _ True).run (h.swatch c) h.floor h.ceil_next).relax
  payfund [tool_bound w.a (frame j c) hl o, h.nn]

lemma finish_transverse (j l c) (ht : Transverse (G c)) :
    Transverse (duoHeat p j (duoWash p j l G) c) :=
  ((finish_near (frame j c) _ True l).advance (h.swatch c) h.floor
    (by payfund [h.lower, h.upper])).2 trivial ht

end Job.Fits

/-!
## Summing actual packets and controlling endpoints
-/

namespace Cloth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r A} {F : R3 → E}

lemma sum {ι : Type*} {s : Finset ι} {g : ι → R3 → E}
    (h : ∀ i ∈ s, Cloth r (g i) A) :
    Cloth r (∑ i ∈ s, g i) (s.card * A) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_fn]
  exact fun n x => JetBoundAt.sum (fun i hi => h i hi n x)

lemma pd_cloth (h : Cloth r F A) (hr : 0 < r) (i : Fin 3) :
    Cloth (r / 4) (partialDeriv i F) (4 * A / r) := by
  intro n x
  have g := (h.fderiv_small hr n x).clm_apply (.const (unitVec i))
  rw [norm_unitVec, mul_one] at g
  exact g

lemma jet_unit (h : Cloth r F A) (hr : 0 < r) :
    JetBoundOn 1 1 1 F univ (A + 4 * A / r) := by
  intro x _
  refine ⟨(h 1 x).smooth, ?_⟩
  rw [jetNorm_one, max_eq_right zero_le_one, one_mul]
  exact add_le_add (h.value _) ((h.fderiv_small hr).value _)

end Cloth

namespace Job
variable (w : Job p)

/-- Realizing the sum by a real field. -/
def Realizes (u : R3 → R3) (F : ℝ → Field) : Prop :=
  ofRealVec ℂ ∘ u = ∑ k ∈ w.Λ, F k

def combine : (ℝ → Field) →ₗ[ℝ] (R3 → R3) :=
  ((reVec ℂ).toLinearMap.compLeft R3).comp (∑ k ∈ w.Λ, LinearMap.proj k)

lemma combine_eq (F) :
    w.combine F = reVec ℂ ∘ (∑ k ∈ w.Λ, F k) := by
  rw [combine, LinearMap.comp_apply, LinearMap.sum_apply]
  rfl

lemma combine_realizes {F} (hm : ∀ k ∈ w.Λ, F (-k) = bar ∘ F k) :
    w.Realizes (w.combine F) F := by
  rw [combine_eq]
  funext x
  rw [Function.comp_apply, Function.comp_apply, Finset.sum_apply]
  let v := ∑ k ∈ w.Λ, F k x
  have h : bar v = v := by
    unfold v
    rw [map_sum]
    apply Finset.sum_bij' (fun k _ => -k) (fun k _ => -k)
      (fun _ => w.list.neg) (fun _ => w.list.neg)
      (fun k _ => neg_neg k) (fun k _ => neg_neg k)
    intro k hk; rw [hm k hk]; rfl
  exact ofRealVec_reVec (conjVec_eq_iff_im.mp h)

namespace Realizes
variable {w} {u : R3 → R3} {F : ℝ → Field} (h : w.Realizes u F)
include h

lemma point (x) : ofRealVec ℂ (u x) = ∑ k ∈ w.Λ, F k x := by
  rw [← Finset.sum_apply]
  exact congrFun h x

lemma real : u = reVec ℂ ∘ (∑ k ∈ w.Λ, F k) := by
  rw [← h]; exact funext fun _ => (reVec_ofRealVec _).symm

lemma cloth {r A} (hc : ∀ k ∈ w.Λ, Cloth r (F k) A) :
    Cloth r u (w.Λ.card * A) := by
  rw [h.real]
  have g := Cloth.sum hc
  apply (g.map _).relax
  apply mul_le_of_le_one_left g.nn
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v =>
    (norm_reVec_le v).trans_eq (one_mul _).symm)

lemma locate {x} (hne : u x ≠ 0) : ∃ k ∈ w.Λ, F k x ≠ 0 := by
  by_contra! g
  rw [h.real, Function.comp_apply, Finset.sum_apply, Finset.sum_eq_zero g,
    map_zero] at hne
  exact hne rfl

lemma warmed (y) (hc : ∀ k ∈ w.Λ, Continuous (F k)) :
    w.Realizes (fog p y u) (fun k => fog p y (F k)) := by
  have hu : Continuous u := by
    rw [h.real, Finset.sum_fn]
    exact (reVec ℂ).continuous.comp (continuous_finsetSum _ hc)
  rw [Realizes, ← fog_map p y _ hu, h, fog_sum p y hc]

lemma curled (hd : ∀ k ∈ w.Λ, Differentiable ℝ (F k)) :
    w.Realizes (curl u) (fun k => curl (F k)) := by
  funext x
  rw [Function.comp_apply, ← curl_ofRealVec, Finset.sum_apply]
  change curl (ofRealVec ℂ ∘ u) x = _
  rw [h, Finset.sum_fn]
  exact curl_op.sum (fun k hk => hd k hk x)

end Realizes

/-! ### Endpoint geometry -/

lemma pilot_sub (c) : w.pilotSite c ⊆ pilots p w.d := by
  intro x hx
  refine ⟨⟨c, hx.1⟩, fun i => ?_, hx.2.2⟩
  rw [abs_mul, abs_of_pos w.hpos]
  refine (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) w.hpos.le).trans (hx.2.1.trans ?_)
  rw [Port.e]; linarith only [show 0 < w.d.δ by payfund []]

lemma site_sub (k c) : w.site k c ⊆ w.K ∪ pilots p w.d :=
  union_subset_union (fun _ h => h.1) (w.pilot_sub c)

lemma site_norm {k c y} (hy : y ∈ w.site k c) : w.d.h * ‖y‖ ≤ 300 * w.d.e := by
  rcases hy with h | h
  · linarith only [w.canvas_size h.1, w.epos]
  exact h.2.1

lemma site_high {k c y} (hy : y ∈ w.site k c) (hne : k ≠ 0) :
    w.d.h * y 0 ≤ 1.6 * w.d.e := by
  rcases hy with h | h
  · linarith only [h.2.2 hne, w.epos]
  exact h.2.2

lemma play_locate {j l z G x} (hne : w.play j l z G x ≠ 0) :
    ∃ c, G c (unwind w.a (oddFlag j) x) ≠ 0 := by
  by_contra! h
  rw [play_raw, raw, Pi.add_apply, h, h, add_zero, smul_zero] at hne
  exact hne rfl

namespace Fits
variable {w} {k n G A} (h : w.Fits k n G A)
include h

lemma nearby {j l z x} (hne : w.play j l z G x ≠ 0) :
    ∃ c y, y ∈ w.site k c ∧
      dist (unwind w.a (oddFlag j) x) y ≤ p.κ ^ (-0.9816 : ℝ) := by
  obtain ⟨c, hc⟩ := w.play_locate hne
  obtain ⟨y, hy, hd⟩ := (h.swatch c).loc _ hc
  exact ⟨c, y, hy, hd.trans (by payfund [h.lower, h.upper])⟩

lemma quiet (hne : k ≠ 0) (l z) {x} (hx : 1.7 * w.d.e ≤ w.d.h * x 0) :
    w.play 0 l z G x = 0 := by
  by_contra ne
  obtain ⟨c, y, hy, hd⟩ := h.nearby ne
  change dist x y ≤ _ at hd
  rw [dist_eq_norm_sub] at hd
  have ht : w.d.h * (x 0 - y 0) < 0.1 * w.d.e := by
    change w.d.h * (x - y) 0 < _
    payfund [hd, PiLp.norm_apply_le (x - y) 0]
  linarith only [hx, ht, w.site_high hy hne]

lemma outside (j l z) {x} (hx : p.tierBudget 32000 ≤ w.d.h * ‖x‖) :
    w.play j l z G x = 0 := by
  by_contra ne
  obtain ⟨c, y, hy, hd⟩ := h.nearby ne
  have ht := dist_triangle x (unwind w.a (oddFlag j) x) y
  rw [dist_eq_norm_sub x y, dist_comm x] at ht
  payfund [ht, hx, hd, unwind_dist w.a (oddFlag j) x, w.site_norm hy,
    norm_le_norm_sub_add x y]

end Fits

/-! ### Bulk regularity -/

lemma script_cloth {f} (hf : w.Request f) {k} (hk : k ∈ w.Λ)
    {b : Beat} (hb : b.OK p) :
    Cloth (waveRad p) (w.script f k b) (8 * 1e16) :=
  have g := (w.scaleKey hk).snapped hb.le
  (w.fits hf hk hb).play_cloth _ g (coeff_bound g)

lemma script_regular {f} (hf : w.Request f) {k} (hk : k ∈ w.Λ)
    {b : Beat} (hb : b.OK p) :
    Amp.Regular p (w.script f k b) :=
  have h := w.script_cloth hf hk hb
  ⟨h.smooth.of_le (by simp), fun x => (h.value x).trans (by payfund [])⟩

end Job

end VorticityPreparation.LayerGeneration.Purify.Weave

end

end OAI.MathematicalPhysics.NavierStokes
