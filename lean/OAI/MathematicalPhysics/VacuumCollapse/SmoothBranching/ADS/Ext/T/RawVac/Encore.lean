module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Drum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Phase

/-!
# Hard recovery

We analyze the density error (gap) at the fixed point. The hard equations
alone are insufficient to conclude. We have to combine:
* the phase tests (or reversibility);
* audibility from the polarization and force tests;
* the hard equations (including our choice of constraints);
* density divergence;
* the soft gauge recovery estimate.

Here: the computation local to a ring. The gap controls divergence
of its soft part, under an assumption on divergence of the gap itself.
If then we gain on the soft part, we can conclude a gain also on the
hard part.

Companion to ADS `ttorus`, “From transverse states to a vacuum metric”,
also `tprivate` for the private-disk Ward argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc hiding box
open scoped Matrix ComplexConjugate Jazz
open Filter R Ricci Horn

variable [Request] [Design] [Block] [Radii.Spec] [Arts]
variable [FourierTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]

/-! ## Phase sampling -/

def tap (i : Fin 2) := stroke (beat (tip i))

variable {x : R} {p : ℝ}

lemma price_tap (h : Price p x) (i) : Price p (tap i x) := by
  simpa only [tap,add_zero] using price_beat h (price_tip i)

lemma tap_cj (i) (x : R) : tap i (conj x) = conj (tap i x) := stroke_cj ..

lemma chord_tap {k : Fin 2} (h : Chord (solo k 1) x) (i) :
    tap i x = if k = i then Screen.ii * x else 0 := by
  rw [tap,h.beat]
  by_cases e : k = i
  · subst i; simp [tip,solo,castFreq,Screen.ii]
  · simp [tip,solo,castFreq,e,Ne.symm e,Pi.single_eq_of_ne]

lemma tap_theme {f : Fin 2 → R} (h : ∀ i, Chord (solo i 1) (f i)) (i) :
    tap i (theme f) = Screen.ii * f i + conj (Screen.ii * f i) := by
  rw [theme,map_sum,Finset.sum_eq_single i]
  · rw [map_add,tap_cj,chord_tap (h i),ite_eq_left rfl]
  · intro k _ e
    rw [map_add,tap_cj,chord_tap (h k),ite_eq_right e,map_zero,add_zero]
  · simp

lemma mass_tap {f : Fin 2 → R} (h : ∀ i, Chord (solo i 1) (f i))
    (u : Echo false false x) (i) :
    (mass (tap i (theme f) * x)).re =
      2 * (mass (conj (f i) * note (solo i 1) x)).im := by
  have e := mass_note (y := x) (h i).cj
  rw [neg_neg] at e
  have d := mass_cj (conj (f i) * x)
  rw [map_mul, u.real, starRingEnd_self_apply] at d
  rw [e,tap_theme h,add_mul,map_add,map_mul (starRingEnd R),mul_assoc,mul_assoc _ (conj _),
    Screen.ii,mass_c_mul,d]
  simp [mass_c_mul,two_mul]

omit [FourierTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] in
lemma stitch_emb_pair (i : Fin 2) (y : Vo) (X : Mat) :
    ∑ a, ∑ b, conj (stitch i 0 0 (emb y) a b) * X a b =
      ∑ s, conj (y s) * hel (pane X) s := by
  simp only [sum_ix i,stitch_u,stitch_v,stitch_m,frame_u,frame_v,frame_m,
    Pi.zero_apply,map_zero,zero_mul,zero_add,Finset.sum_const_zero]
  exact emb_pair y (pane X)

def applause (M Y : Mat) (i : Fin 2) :=
  (mass (∑ a, ∑ b, tap i (M a b) * Y a b)).re

namespace Session

variable [Ridge] [Ridge.Valid] {j : Center}

def claps (S : Session j) := applause S.metric S.gap

private def front (S : Session j) (i : Fin 2) :=
  stitch i 0 0 (emb (S.aim i 1))

private def prelude (S : Session j) : Mat :=
  Matrix.of (fun a b => theme (fun i => S.front i a b))

namespace Good
open scoped Band Tempo

variable {S : Session j} (g : S.Good)
include g

omit [FourierTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [Ridge.Valid] in
private lemma chord_front (i a b) : Chord (solo i 1) (S.front i a b) :=
  chord_stitch i .zero (fun _ => .zero) (by tune_play [g]) a b

private lemma bare (i) :
    Price (loudVal+hVal) (S.part (.line i 1) - S.front i) := by
  have ga : Gauge i (S.part (.line i 1)) := S.part_gauge (.line i 1)
  have gb : Gauge i (S.front i) := gauge_stitch i (emb_symm _)
  have gauge : Gauge i (S.part (.line i 1) - S.front i) :=
    ⟨ga.symm.sub gb.symm,fun a => by rw [Matrix.sub_apply,ga.row,gb.row,sub_zero]⟩
  refine price_blocks gauge ?_ (fun a => ?_) ?_
  · rw [map_sub,S.part_screen,front,pane_stitch]
    exact (g.pane_control i 1).mono (by tune_time)
  · rw [Matrix.sub_apply,part,return_um,front,stitch_u,frame_m,Pi.zero_apply,sub_zero]
    tune_price [g]; tune_time
  · rw [Matrix.sub_apply,part,return_uu,front,stitch_u,frame_u,sub_zero]
    tune_price [g]; tune_time

private lemma intro_diff :
    Price (loudVal+hVal) (S.hard - S.prelude) :=
  by
    intro a b
    rw [Matrix.sub_apply,prelude,Matrix.of_apply]
    exact g.cost_theme (fun X => X a b) (S.real_hard a b) (fun p => p a b)
      (fun _ => rfl) (by tune_time) (fun i => g.chord_front i a b)
      (fun i => by rw [← Matrix.sub_apply]; exact g.bare i a b)

private lemma prelude_test (i) :
    applause S.prelude S.gap i =
      2 * (mass (∑ s, conj (S.aim i 1 s) * hel (pane (band (solo i 1) S.gap)) s)).im := by
  rw [← stitch_emb_pair i,applause]
  simp only [map_sum, KC.re_sum, KC.im_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    mass_tap (fun k => g.chord_front k a b) (g.real_gap a b) i))

variable (fp : S.strum = S.strings)

include fp in
private lemma phase_value (i) :
    2 * (mass (∑ s, conj (S.aim i 1 s) * hel (pane (band (solo i 1) S.problem)) s)).im =
      2 * (S.gain i * (hZ^2 * S.dialGain i 1)) * S.tune.phase S.song i := by
  rw [g.resonance fp,aim,Tune.score]
  have e (u v : K) (x y : R) :
      conj (u • x) * (v • y) = R.c (KC.ofK (u*v)) * (conj x * y) := by
    change conj (R.c (KC.ofK u) * x) * (R.c (KC.ofK v) * y) = _
    simp; ring
  simp only [Pi.smul_apply,e,← Finset.mul_sum,sway_adj,sway_inv (g.tune.slight i),
    mass_c_mul]
  rw [KC.mul_im]
  simp [Tune.phase,mul_assoc,-KC.ofK_mul]

variable (w : Price p S.gap)
include w

private lemma dual_diff (k : Note) :
    Price (p+hVal) (dual (band k S.gap) - band k S.problem) := by
  rw [← down_eta,← eta_slow.band_down,← g.down_gap,← map_sub]
  apply price_band
  exact (g.proper.diff_down eta_slow.toGood g.metric_near w).sub_symm.mono (by price [])

private lemma tone_diff (k : Note) :
    Price (p+hVal) (hel (pane (band k S.gap)) - hel (pane (band k S.problem))) := by
  rw [← hel_dual (band k S.gap),← map_sub,← map_sub]
  exact price_hel (price_pane (g.dual_diff w k))

section
open scoped Scale
variable [Soft.LogTheory]

private lemma claps_diff (i) : Price (p+3*hVal)
    (S.claps i - applause S.prelude S.gap i) := by
  have e (a b) : Price (loudVal+hVal) (tap i (S.metric a b) - tap i (S.prelude a b)) := by
    rw [metric,Matrix.add_apply,map_add,tap,(g.slow.fixed a b).calm,zero_add,← map_sub]
    exact price_tap (g.intro_diff a b) i
  simp only [claps,applause,← KC.sub_re,← map_sub mass,← Finset.sum_sub_distrib,← sub_mul]
  tune_price [w,e]; price []

include fp in
lemma phase_sample (i) : Price (p+3*hVal)
    (S.claps i - 2 * (S.gain i * (hZ^2 * S.dialGain i 1)) * S.tune.phase S.song i) := by
  apply Price.sub_trans (g.claps_diff w i)
  rw [g.prelude_test,← g.phase_value fp,← mul_sub,← KC.sub_im,
    ← map_sub,← Finset.sum_sub_distrib]
  simp only [← mul_sub,← Pi.sub_apply]
  tune_price [g,g.tone_diff w]; price []

include fp in
private lemma audibility (h : S.tune.Audible S.song)
    (z : S.Rev ∨ Price (p+3*hVal) S.claps) :
    Price (p-3.2*hVal) S.song := by
  refine (h.2 (p-3.1*hVal) ?_).mono (by price [])
  rcases z with u|c
  · rw [u.tune.phase (g.song_rev u)]
    exact .zero
  intro i
  have a := (g.phase_sample fp w i).sub_symm.add (c i)
  rw [sub_add_cancel] at a
  have b : ExactPrice (6*hVal+6*τVal)
      (2 * (S.gain i * (hZ^2 * S.dialGain i 1))) := by
    tune_exact [g]; tune_time
  rw [← inv_mul_cancel_left₀ b.ne_zero (S.tune.phase S.song i)]
  tune_price [a,b]; price []

end

include fp in
omit w in
private lemma hel_gain (s : Price (p-3.2*hVal) S.song) (k : Key) :
    Price (p+0.8*hVal) (hel (pane (band k.mode S.problem))) := by
  cases k with
  | blend k => rw [Key.mode,g.nonresonance fp]; exact .zero
  | line i m =>
    rw [Key.mode,g.resonance fp]
    tune_price [g,s,(g.exact_dialGain i m).price]
    price []

/-! ## Divergence -/

local notation "D" => main j S.δ

omit w in
lemma metric_gamma : Price loudVal ((D).christ S.metric) := by
  change Price _ (gamma D S.metric⁻¹ S.metric)
  rw [metric]
  simpa only [sub_add_cancel] using
    (change_gamma (g.on.sound j) g.slow.toGood g.proper g.price_hard).add g.field_gamma

variable (div : Price (p+loudVal) ((main j S.δ).divDen S.metric S.gap))
include div

private lemma bare_div (b) :
    Price (p+loudVal) (∑ a, D a (S.gap a b)) := by
  have h : Price (p+loudVal)
      (∑ a, ∑ c, (D).christ S.metric b a c * S.gap a c) := by
    tune_price [g.metric_gamma,w]; exact le_of_eq (add_comm ..)
  simpa only [EE.CoordD.divDen,EE.divDen,EE.CoordD.dm_apply,add_sub_cancel_right]
    using (div b).sub h

private lemma band_div (k b) :
    Price (p+loudVal) (∑ a, D a (band k S.gap a b)) := by
  simpa only [band_apply,map_sum,(g.on.sound j).note] using
    price_note (g.bare_div w div b) k

/-- Control on divergence of the soft gap. -/
lemma soft_div :
    Price (p+loudVal) ((D).divDen S.field (band 0 S.gap)) := by
  have h : Price loudVal ((D).christ S.field) := g.field_gamma
  intro b
  rw [EE.CoordD.divDen,EE.divDen]
  apply (g.band_div w div 0 b).add
  tune_price [w,h]; exact le_of_eq (add_comm ..)

include fp

private lemma hard_gain (s : Price (p-3.2*hVal) S.song) (k : Key) :
    Price (p+0.8*hVal) (band k.mode S.gap) := by
  have l : p+0.8*hVal ≤ p+hVal := by price []
  have d := (g.dual_diff w k.mode).mono l
  refine recover_hard (g.on.sound j) (g.on.tone j k.hit)
    (chord_band _ _) (g.gap_symm.map _) (fun b => ?_) (fun b => ?_) ?_
  · have h := g.band_div w div k.mode b
    rw [sum_ix k.hand] at h
    rw [add_comm (D _ _)]
    have meridian : Price (p+hVal) (∑ a, D (mer a) (band k.mode S.gap (mer a) b)) :=
      .sum (fun _ _ => main_m_price (price_band w _ _ _) _ _ _)
    simpa only [add_sub_cancel_right] using (h.mono (by price [])).sub (meridian.mono l)
  · have h := d (vx k.hand) b
    rw [Matrix.sub_apply, g.constraint fp, sub_zero] at h
    exact h
  · have h := price_hel (price_pane d)
    rw [map_sub,map_sub] at h
    simpa using h.add (g.hel_gain fp s k)

variable [Soft.LogTheory]

/-- Recovery step in the ring. -/
theorem encore
    (h : S.tune.Audible S.song)
    (z : S.Rev ∨ Price (p+3*hVal) S.claps)
    (soft : Price (p+1) (band 0 S.gap)) :
    Price (p+1) S.gap :=
  fun a b => price_of_positive (g.real_gap a b) (soft a b)
    fun k => (g.hard_gain fp w div (g.audibility fp w h z) k a b).mono (by price [])

end Good

/-- The total source for the soft system at self-consistency of the packet,
in the derivative units used here. -/
def staff (S : Session j) :=
  strength • dual S.target + band 0 S.forcing

namespace Good

variable {S : Session j} (g : S.Good)
include g

local notation "D" => main j S.δ

lemma soft_gap :
    band 0 S.gap = signal D S.field - S.staff := by
  have h := g.slow.chord_up (g.slow.chord_wave (g.on.sound j))
  have b : band 0 (signal D S.field) = signal D S.field :=
    Matrix.ext fun a b => (h a b).self
  rw [staff,← S.sent,send,gap,map_sub,map_sub,b]
  abel

variable [EE.Theory]

lemma staff_div
    (w : Price p S.gap)
    (div : Price (p+loudVal) ((D).divDen S.metric S.gap)) :
    Price (p+loudVal) ((D).divDen S.field S.staff) := by
  have h := g.soft_div w div
  rw [g.soft_gap,((D).divDen_linear _).sub,g.slow.toGood.bianchi] at h
  simpa using h.neg

lemma unforced_div (z : S.forcing = 0) :
    (D).divDen S.metric S.gap = 0 := by
  rw [gap,z,sub_zero]
  exact g.proper.bianchi _

end Good
end Session

/-! ## Sampling in the Atlas

Transfer for local curvature expressions between the ring and the
fields actually occurring on the Collar. We use a power of the period
to relate quantities, according to derivative count.

At zeroth order `Broadcast 0 M g` just says `M` represents `g`.
The signal then represents density with two powers of period.
-/

def Broadcast (n : ℕ) (M : Mat) (g : Ward.Tensor) :=
  ∀ ⦃Z⦄, Z ∈ collar → ∀ ψ a b, M a b Z ψ = KC.ofK (period^n * g Z ψ a b)

def BroadcastV (n : ℕ) (x : Ix → R) (f : Ward.Sheet (KV 4)) :=
  ∀ ⦃Z⦄, Z ∈ collar → ∀ ψ a, x a Z ψ = KC.ofK (period^n * f Z ψ a)

namespace Broadcast
variable {M H : Mat} {g h : Ward.Tensor} {n : ℕ}

section
omit [FourierTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]

omit [Arts] in
lemma plain (e : Broadcast 0 M g) {Z} (z : Z ∈ collar) (ψ a b) :
    M a b Z ψ = KC.ofK (g Z ψ a b) := by rw [e z,pow_zero,one_mul]

lemma add (x : Broadcast n M g) (y : Broadcast n H h) :
    Broadcast n (M+H) (g+h) := by
  intro Z z ψ a b; simp [x z,y z,mul_add]

lemma sub (x : Broadcast n M g) (y : Broadcast n H h) :
    Broadcast n (M-H) (g-h) := by
  intro Z z ψ a b; simp [x z,y z,mul_sub]

omit [Arts] in
lemma congr (x : Broadcast n M g) (e : Set.EqOn g h collar) :
    Broadcast n M h := by intro Z z ψ a b; rw [← e z]; exact x z ψ a b

lemma scale (x : Broadcast 0 M g) (m : ℕ) :
    Broadcast m (period^m • M) g := by
  intro Z z ψ a b
  rw [Matrix.smul_apply,smulK_apply,x.plain z,KC.smul_def,KC.ofK_mul]

omit [Arts] [Radii.Spec] in
private lemma fee {x : K} :
    Price (p + n*periodVal) (KC.ofK (period^n * x)) ↔ Price p x := by
  rw [price_ofK_iff,add_comm]
  have e := exact_period.pow n
  refine ⟨fun h => ?_, fun h => e.price.mul h⟩
  simpa only [inv_mul_cancel_left₀ e.ne_zero,neg_add_cancel_left] using e.inv.price.mul h

omit [Arts] in
lemma cost (e : Broadcast n M g) :
    Price (p+n*periodVal) M ↔ ∀ Z ∈ collar, ∀ ψ, Price p (g Z ψ) :=
  ⟨fun h Z z ψ a b => fee (n := n) |>.mp (by rw [← e z]; exact h a b Z ψ),
    fun h a b => price_of (fun Z z ψ => by rw [e z,fee]; exact h Z z ψ a b)⟩

omit [Arts] in
lemma costV {x f} (e : BroadcastV n x f) :
    Price (p+n*periodVal) x ↔ ∀ Z ∈ collar, ∀ ψ, Price p (f Z ψ) :=
  ⟨fun h Z z ψ a => fee (n := n) |>.mp (by rw [← e z]; exact h a Z ψ),
    fun h a => price_of (fun Z z ψ => by rw [e z,fee]; exact h Z z ψ a)⟩

lemma det (e : Broadcast 0 M g) {Z} (z : Z ∈ collar) (ψ) :
    M.det Z ψ = KC.ofK (g Z ψ).det := by
  rw [sample_det _ z]
  change _ = algebraMap K KC _
  rw [RingHom.map_det]
  exact congrArg _ (Matrix.ext fun a b => e.plain z ψ a b)

lemma det_near (e : Broadcast 0 M g) (m : Poise M) {Z} (z : Z ∈ collar) (ψ) :
    High 0 (-(g Z ψ).det - 1) := by
  have h := m.det.branch z ψ
  rw [neg_apply,e.det z,← KC.ofK_neg,← KC.ofK_one,← KC.ofK_sub,high_ofK_iff] at h
  exact h

lemma exact_det (e : Broadcast 0 M g) (m : Poise M) {Z} (z : Z ∈ collar) (ψ) :
    ExactPrice 0 (g Z ψ).det :=
  by simpa using (ExactPrice.one.add (e.det_near m z ψ)).neg

end

section
omit [FourierTheory] [IntegrationTheory] [ElemTheory]

lemma volume (e : Broadcast 0 M g) (m : Poise M) {Z} (z : Z ∈ collar) (ψ) :
    vol M Z ψ = KC.ofK (K.sqrt |(g Z ψ).det|) := by
  have pos {x : K} (h : High 0 (x-1)) : 0 < x := by
    simpa using (h.shadows.add Shadows.one).pos (by norm_num)
  have h := pos (e.det_near m z ψ)
  rw [abs_of_neg (neg_pos.mp h),← KC.sqrt_ofK h]
  refine (KC.sqrt_eq (by simpa using h) ?_ ?_).symm
  · apply pos
    simpa using (m.vol_bright.branch z ψ).re
  · rw [← R.pow_apply _ _ z,m.vol_sq,neg_apply,e.det z,KC.ofK_neg]

lemma inverse (e : Broadcast 0 M g) (m : Poise M) {Z} (z : Z ∈ collar) (ψ a b) :
    M⁻¹ a b Z ψ = KC.ofK ((g Z ψ)⁻¹ a b) := by
  have h := Matrix.mul_nonsing_inv _ (e.exact_det m z ψ).ne_zero.isUnit
  have k := congrArg (algebraMap K KC).mapMatrix h
  have f : (algebraMap K KC).mapMatrix (g Z ψ) = M.map (fun x => x Z ψ) :=
    (Matrix.ext fun _ _ => e.plain z ψ ..).symm
  rw [map_mul,map_one,f] at k
  rw [m.sample_inv z,Matrix.inv_eq_right_inv k]
  rfl

end

variable [Ridge] (j : Center) (δ φ : KV 2)

private def seat (p : KV 4) : KV 2 × KV 2 :=
  (pinpoint j (bot2 p),φ + phase j δ (top2 p))

section
omit [Arts] [FourierTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]

private def slopeMap : KV 4 →ₗ[K] (KV 2 × KV 2) where
  toFun v := (rZ⁻¹ • bot2 v,phase j δ (top2 v))
  map_add' x y := by
    rw [show bot2 (x+y) = bot2 x + bot2 y from ext2 rfl rfl,
      show top2 (x+y) = top2 x + top2 y from ext2 rfl rfl, smul_add,phase,Matrix.mulVec_add]; rfl
  map_smul' t v := by
    rw [show bot2 (t • v) = t • bot2 v from ext2 rfl rfl,
      show top2 (t • v) = t • top2 v from ext2 rfl rfl,
      smul_comm,phase,Matrix.mulVec_smul]; rfl

private lemma seat_affine : seat j δ φ =
    fun x => slopeMap j δ x + (- (rZ⁻¹ • loc j),φ) := by
  funext x; rw [seat,pinpoint,smul_sub,sub_eq_add_neg,add_comm φ]; rfl

private lemma matches_step (a : Ix) :
    period • slopeMap j δ (Pi.single a 1) = step j δ a := by
  change period • (rZ⁻¹ • bot2 (Pi.single a 1), phase j δ (top2 (Pi.single a 1))) = _
  refine Horn.split a (fun i => ?_) (fun b => ?_)
  · rw [step_v,beat,
      show bot2 (Pi.single (vx i) (1:K)) = 0 by cases i using both <;> exact ext2 rfl rfl,
      show top2 (Pi.single (vx i) (1:K)) = Pi.single i.rev 1 by cases i using both <;> exact ext2 rfl rfl]
    refine Prod.ext (by simp) (funext fun k => ?_)
    simp only [Prod.smul_snd,Pi.smul_apply,smul_eq_mul,phase,slope,
      Matrix.mulVec_single,rate]
    by_cases e : k = i
    · subst k; cases i using both <;> simp [carrier,Round.kAct,period] <;> ring
    · have : k = i.rev := by cases i using both <;> cases k using both <;> simp_all
      subst k; cases i using both <;> simp [carrier,Round.kAct,period] <;> ring
  · rw [step_m,merDir,
      show bot2 (Pi.single (mer b) (1:K)) = tip b by cases b using both <;> exact ext2 rfl rfl,
      show top2 (Pi.single (mer b) (1:K)) = 0 by cases b using both <;> exact ext2 rfl rfl]
    have e : period*rZ⁻¹ = hZ*τZ^3 := by
      rw [period, mul_right_comm hZ rZ, mul_assoc, mul_inv_cancel₀ (mon_pos rVal).ne',mul_one]
    exact Prod.ext (by simp [smul_smul,e]) (by simp [phase])

private lemma hol_seat (u) : HolAt (seat j δ φ) u := by
  rw [seat_affine]; exact (HolAt.id.linear _).add (.const _)

private lemma der_seat (u a) :
    HasDifZ (seat j δ φ) u (period • Pi.single a 1) (step j δ a) := by
  rw [seat_affine,← matches_step,← map_smul,← add_zero (slopeMap _ _ _)]
  exact (HasDifZ.id.linear _).add (.const _)

end

local notation "inSeat" u:arg => (Prod.fst (seat j δ φ u) ∈ collar)

private def FieldAt (n : ℕ) (x : R) (f : KV 4 → K) :=
  ∀ u, inSeat u → x.raw (seat j δ φ u) = KC.ofK (period^n * f u)

omit [Arts] [FourierTheory] [IntegrationTheory] [ElemTheory] in
private lemma stable {u} (z : inSeat u) :
    ∀ᶠ y in nhdsZ u, inSeat y := by
  have t := (hol_seat j δ φ u).fst.contAtZ.tendsto
  exact (t.eventually (eventually_high_nhdsZ τVal)).mono (fun _ h => Zone.thick z h.price)

omit [IntegrationTheory] in
private lemma field_hol {x f} (e : FieldAt j δ φ n x f)
    {u} (z : inSeat u) : HolAt f u := by
  apply ((HolAt.const (period^n)⁻¹).mul
    (((x.at_raw _).comp (hol_seat j δ φ u)).linear KC.reₗ)).congr
  filter_upwards [stable j δ φ z] with y h
  rw [e y h]
  change _ * (KC.ofK _).re = _
  rw [KC.ofK_re]
  exact inv_mul_cancel_left₀ ((exact_period.pow n).ne_zero) _

private lemma field_der {x f} (e : FieldAt j δ φ n x f) (a) :
    FieldAt j δ φ (n+1) (main j δ a x) (Cal.D a f) := by
  intro u z
  have h := (der_seat j δ φ u a).comp (x.at_raw _)
  have g := ((field_hol j δ φ e z).hasDifZ (Pi.single a 1)).dir_smul period
  have k := (g.const_smul (period^n)).linear (Algebra.linearMap K KC)
  rw [pow_succ,mul_assoc,main,kit_eq,raw,stroke_apply]
  exact h.uniq (k.congr ((stable j δ φ z).mono (fun y t => (e y t).symm)))

open EE.Spot

omit [Arts] [FourierTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] in
private lemma fields (e : Broadcast n M g) (a b) :
    FieldAt j δ φ n (M a b) (fun u => fill j δ g φ u a b) :=
  fun _ z => e z _ a b

omit [IntegrationTheory] in
lemma nice (e : Broadcast n M g) {u} (z : pinpoint j (bot2 u) ∈ collar) :
    Cal.niceM (fill j δ g φ) u :=
  fun a b => field_hol j δ φ (e.fields j δ φ a b) z

omit [IntegrationTheory] in
lemma proper (e : Broadcast 0 M g) (m : Ricci.Good M)
    {u} (z : pinpoint j (bot2 u) ∈ collar) :
    IsMetricAt (fill j δ g φ) u where
  nice := e.nice j δ φ z
  eventually_isSymm := by
    apply (stable j δ φ (u := u) z).mono
    intro v h; refine Matrix.ext fun a b => KC.ofK_injective ?_
    rw [fill,Matrix.transpose_apply]
    have z' : pinpoint j (bot2 v) ∈ collar := h
    rw [← e.plain z',← e.plain z',m.symm.apply]
  det_ne := (e.exact_det m.toPoise z _).ne_zero

private def pj (Z : KV 2) := stack2 0 (place j Z)

omit [Arts] [FourierTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] in
private lemma origin (Z) : seat j δ φ (pj j Z) = (Z,φ) := by
  simp [pj,seat,phase]

omit [Arts] [FourierTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] in
private lemma center (Z) :
    fill j δ g φ (pj j Z) = g Z φ := by simp [pj,fill,phase]

variable {Z : KV 2}

omit [Arts] [FourierTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] in
private lemma at_origin {x f} (e : FieldAt j δ φ n x f) (z : Z ∈ collar) :
    x Z φ = KC.ofK (period ^ n * f (pj j Z)) := by
  have h := e (pj j Z) (by rw [origin]; exact z)
  rw [origin] at h
  exact h

def rel (z : Z ∈ collar) (ψ : KV 2) : EE.Rel R K where
  r _ x v := x Z ψ = KC.ofK v
  mono h _ := h
  add h g := by rw [KC.ofK_add,add_apply,h,g]
  mul h g := by rw [KC.ofK_mul,mul_apply,h,g]
  neg h := by rw [KC.ofK_neg,neg_apply,h]
  zero := by simp
  one := by simp [z]
  half := by rw [ee_half]; simp [half,EE.half,z]

local notation "atZ" => pj j Z
local notation "D" => main j δ

private lemma dm_field (e : Broadcast n M g) (z : Z ∈ collar) (a : Ix) :
    (rel z φ).mat 0 ((D).dm M a)
      ((period ^ (n+1) • dm (fill j δ g φ) atZ) a) :=
  fun b c => at_origin j δ φ (field_der j δ φ (e.fields j δ φ b c) a) z

lemma density (e : Broadcast 0 M g) (m : Ricci.Good M) (region) :
    Broadcast 2 (signal D M) ((space j δ region).density g) := by
  intro Z z ψ
  rw [m.density]
  let G := fill j δ g ψ
  let x := pj j Z
  have c : G x = g Z ψ := center ..
  change (rel z ψ).mat 0 _ (period^2 • EE.Spot.density 0 (EE.Spot.vol G) G x)
  have eq := EE.density_rescale (one_mul (1:K)) period 1 0 (EE.Spot.vol G x)
    (G x) (G x)⁻¹ (dm G x) (ddm G x)
  simp only [one_mul, mul_zero, one_smul, one_pow] at eq
  rw [EE.Spot.density,← eq]
  refine (rel z ψ).density (rel z ψ).zero ?_ ?_ ?_ ?_ ?_
  · rw [EE.Spot.vol,c]
    exact e.volume m.toPoise z ψ
  · rw [c]; exact e.plain z ψ
  · rw [c]; exact e.inverse m.toPoise z ψ
  · simpa only [zero_add,pow_one] using e.dm_field j δ ψ z
  · intro a b k l
    exact at_origin j δ ψ (field_der j δ ψ (field_der j δ ψ (e.fields j δ ψ k l) b) a) z

lemma div (e : Broadcast 0 M g) (m : Poise M) (t : Broadcast n H h) (region) :
    BroadcastV (n+1) ((D).divDen M H) ((space j δ region).divDen g h) := by
  intro Z z ψ a
  let G := fill j δ g ψ
  let F := fill j δ h ψ
  let x := pj j Z
  have c : G x = g Z ψ := center ..
  change (rel z ψ).r 0 _ (period^(n+1) * divDen G F x a)
  have eq :
      period^(n+1) * divDen G F x a =
      EE.divDen (period • christ G x) (period^n • F x) (period^(n+1) • dm F x) a := by
    simp only [divDen,EE.divDen,mul_add,Finset.mul_sum,pow_succ,
      Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
    ac_rfl
  rw [eq]
  refine (rel z ψ).divDen (p := 0) (q := 0) ?_ ?_ (t.dm_field j δ ψ z) a
  · rw [christ,← (EE.christ_linear ..).map_smul]
    refine (rel z ψ).christ (p := 0) (q := 0) ?_ ?_
    · rw [c]; exact e.inverse m z ψ
    · simpa only [zero_add,pow_one] using e.dm_field j δ ψ z
  · rw [show F x = h Z ψ from center ..]
    exact t z ψ

end Broadcast

namespace Broadcast
variable {M H : Mat} {g h : Ward.Tensor} {n : ℕ}

section
omit [FourierTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]

lemma source (e : Broadcast 0 M g) :
    Broadcast 2 (strength • dual M) (fun Z ψ => Soft.toDen (g Z ψ)) := by
  intro Z z ψ a b
  have t : (rel z ψ).mat 0 eta Soft.eta :=
    fun _ _ => r_apply _ z ψ
  have v : (rel z ψ).mat 0 M (g Z ψ) := e.plain z ψ
  have d : dual M a b Z ψ = KC.ofK (Soft.dual (g Z ψ) a b) := by
    rw [dual_eq]
    exact (rel z ψ).rev t t ((rel z ψ).raise t v) a b
  have c : strength = period^2 * (4*K.pi * (hZ/rZ)^2) := by
    have hr : rZ ≠ 0 := (mon_pos _).ne'
    rw [strength,period]; field_simp
  dsimp only
  rw [Matrix.smul_apply,smulK_apply,d,KC.smul_def,← KC.ofK_mul,c,Soft.toDen,
    Matrix.smul_apply,smul_eq_mul,mul_assoc]

omit [Arts] [Radii.Spec] in
lemma pull_integral {A : Type} (μ : MeasureZ A) (c : K) (f : A → K) :
    KC.ofK (c * integralZ μ f) = ∫ᶻ x, KC.ofK (c * f x) ∂μ := by
  rw [← smul_eq_mul,← integralZ_smul]
  exact map_integralZ _ _ (Algebra.linearMap K KC)

omit [Arts] [Radii.Spec] in
lemma integral_matrix {A : Type} (μ : MeasureZ A) (f : A → KMat 4 4) (a b) :
    integralZ μ f a b = ∫ᶻ x, f x a b ∂μ :=
  map_integralZ _ _ (Matrix.entryLinearMap K K a b)

end

omit [IntegrationTheory] [ElemTheory] [ArcTheory] in
lemma mean_zero (x : R) (Z ψ) :
    note 0 x Z ψ = ∫ᶻ y, x Z y ∂unitZ := by
  simp [note_apply,fourierCoeffZ_zero_index]

omit [IntegrationTheory] [ElemTheory] [ArcTheory] in
lemma mean (e : Broadcast n M g) :
    Broadcast n (band 0 M) (fun Z _ => ∫ᶻ y, g Z y ∂unitZ) := by
  intro Z z ψ a b; dsimp only
  rw [band_apply,mean_zero,integral_matrix,pull_integral]
  exact congrArg _ (funext fun _ => e z _ _ _)

omit [ElemTheory] [ArcTheory] in
lemma mass_box {x : R} (u : Thin x) :
    mass x = ∫ᶻ Z in (fun _ => -2)..(fun _ => 2), ∫ᶻ ψ, x Z ψ ∂unitZ := by
  rw [mass_thin u]
  simp only [← mean_zero x _ 0]
  refine volumeZ_eq_boxZ (u.note 0).lifts_leaf ?_ ?_
  · exact Cart.le_pi.mpr fun _ _ => (show (-2:K) ≤ 2 by norm_num)
  · intro Z h
    rw [mem_boxZ_set_pi]
    intro i
    rw [boxZ_set_k]
    obtain ⟨l,r⟩ := abs_le.mp (Zone.small (Zone.ring_in ((u.note 0).ring h)) i).le
    exact Set.mem_uIcc_of_le l r

/-- Transfer the Ward phase moment to the density sampling test. -/
lemma moment
    (e : Broadcast 0 M g) (d : Broadcast n H h)
    (hol : ∀ Z ∈ collar, ∀ ψ, HolAt (g Z) ψ)
    (outside : ∀ Z ∉ collar, g Z = fun _ => g Z 0) (i : Hand) :
    applause M H i =
      ((2*K.pi)⁻¹ * period^n) * Ward.moment g h i := by
  have t (Z) (z : Z ∈ collar) (ψ a b) :
      tap i (M a b) Z ψ =
        KC.ofK ((2*K.pi)⁻¹ * difZ (g Z) ψ (tip i) a b) := by
    rw [tap,beat,stroke_apply,slice_phase]
    have f := (((hol Z z ψ).hasDifZ (tip i)).dir_smul (2*K.pi)⁻¹).linear
      ((Algebra.linearMap K KC).comp (Matrix.entryLinearMap K K a b))
    exact (f.congr (Eventually.of_forall fun y => (e.plain z y a b).symm)).difZ
  have u (a b) : Thin (tap i (M a b)) := by
    intro Z w
    funext ψ
    rw [tap,beat,stroke_apply,slice_phase]
    have f : (M a b) Z = fun _ => (M a b) Z 0 := funext ((M a b).soft w)
    rw [f]
    exact (HasDifZ.const _).difZ
  let x := ∑ a, ∑ b, tap i (M a b) * H a b
  have ux : Thin x := Thin.sum fun _ _ => Thin.sum fun _ _ => (u _ _).mul_right _
  rw [applause,mass_box ux,Ward.moment]
  conv => rhs; rw [← KC.ofK_re (((2*K.pi)⁻¹ * period^n) * _)]
  rw [pull_integral]
  refine congrArg KC.re (congrArg _ (funext fun Z => ?_))
  rw [pull_integral]
  refine congrArg _ (funext fun ψ => ?_)
  by_cases z : Z ∈ collar
  · simp only [x,sum_apply,mul_apply,t Z z,d z,EE.pair,Finset.mul_sum,KC.ofK_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [← KC.ofK_mul, tip]
    ac_rfl
  · rw [outside Z z,(HasDifZ.const _).difZ]
    rw [x.off z]; simp [EE.pair]

end Broadcast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
