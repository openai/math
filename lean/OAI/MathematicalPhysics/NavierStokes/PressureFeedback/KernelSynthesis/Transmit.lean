module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Broadcast
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs

/-!
# The signal and the message

Use the channel calculation to program an arbitrary admissible
waveform. Fix side, inclination, timing data and signal bump (a
`Horn`). Encode the bump as a high-speed signal close to focus
(the program that produces an audible pulse for the hearing).
This gives three signal levels from the signal and its two
overtones. Modulate the waveform (farther from focus) to account
for the decoder polynomial. Now use these two programs and their
compensator.

This is where we use the oracle promise on the signal levels.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.RibbonResponse OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.KernelSynthesis
open Analysis.AsymptoticField Set PlaneKinematics PressureLaw
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

open Lift

/-!
## Signal program
-/

section

variable [p : Params]

/-- Emission setting: one side of the synthesis at a station. -/
structure Horn (J : Type) [Index J] extends Station where
  side : Bool
  bump : 𝓡 → 𝓡
  f : J → 𝓡
  toot : Toot bump
  varies : Varies f
  focus : ∀ j, f j ∈ focusRange

/-- Cut separating the signal band from the message band.
We use two cuts, one on each side of the focus, with both signals
between. With sensor programming, both signal and message are
to the left of focus; we cut between, so the signal is the late
program in that pair. Likewise with actuator programming, both are
to the right, now with signal the early program in the pair. -/
def guard (s : Bool) (f : 𝓡) := if s then f + gap 698 else f - gap 698

namespace Horn
open Station

variable {J : Type} [Index J] (h : Horn J)

abbrev cut (j) := guard h.side (h.f j)
abbrev plus (j) := h.f j + gap 698
abbrev minus (j) := h.f j - gap 698
abbrev center (j) := h.T (h.f j)
abbrev delta (j) (y : Event) := y.1 - h.center j y.2

abbrev width (j) (x) := h.c.width h.k x (h.f j)
abbrev arg (j) (y : Event) := h.delta j y / h.width j y.2
abbrev r (j) (x) := (h.shape (h.f j) x).r

def mirror (z) := h.bump (if h.side then z else -z)

/-- Signal program: in the sensor it follows the message,
in the actuator it precedes it. -/
def call (j) (y : Event) := h.c.toot h.bump h.k y.2 (h.f j) h.side 0 y.1

lemma call_eq : h.call =
    fun j y => (h.r j y.2 / h.width j y.2) * h.mirror (h.arg j y) := by
  funext j y
  unfold call Chart.toot
  simp only [pow_zero, mul_one]
  rfl

lemma back (j) : h.minus j ≤ h.f j := sub_le_self _ (cpowN_pos _).le
lemma ahead (j) : h.f j ≤ h.plus j := le_add_of_nonneg_right (cpowN_pos _).le

variable [Separated p]

lemma plus_mem (j) : h.plus j ∈ wide := (guard_wide (h.focus j)).2
lemma minus_mem (j) : h.minus j ∈ wide := (guard_wide (h.focus j)).1

lemma cut_tape (j) : h.cut j ∈ h.c.tape := by
  apply h.stage.wide_tape
  unfold cut guard
  split
  · exact h.plus_mem j
  · exact h.minus_mem j

lemma mem (j) : h.f j ∈ wide :=
  ⟨(h.minus_mem j).1.trans (h.back j), (h.ahead j).trans (h.plus_mem j).2⟩

lemma tape (j) : h.f j ∈ h.c.tape := h.stage.wide_tape (h.mem j)

abbrev broad := Box.jet h.c.U strong

lemma center_bill : Bill h.patch h.center Station.cap :=
  ((Bill.const (h.stage.clock_session h.k)).atTime h.varies (fun j => h.stage.wide_mem (h.mem j))
    h.tape).restrict (.jet Subset.rfl tight_strong)

lemma photo {M : FieldOn 𝓡} {A}
    (hp : Tab ((playback .low).box h.c h.I strong) M A) :
    Bill h.broad (fun j x => M (h.f j, x)) A :=
  (Bill.const hp).atTime h.varies (fun j => h.stage.wide_mem (h.mem j)) h.mem

abbrev narrow := swift (-1)
abbrev flare := swift 1.003

lemma width_bill : Bill h.patch h.width narrow :=
  (((h.photo (h.stage.rate_playback _ h.k)).mul (Bill.const (Tab.const accent))).mono
    (by tfast)).restrict (.jet Subset.rfl tight_strong)

lemma inverse_bill : Bill h.broad (fun j x => (h.width j x)⁻¹) flare := by
  simp only [width, Chart.width, mul_inv]
  exact ((h.photo (h.stage.inv_playback _ h.k)).mul (Bill.const (Tab.const _))).mono (by tfast)

lemma delta_store : Store (axis h.c) h.delta :=
  (Store.const RegularOn.id.fst).sub (h.static .high h.center_bill).store

variable (j : J)

lemma width_pos {x} (hx : x ∈ h.c.U) : 0 < h.width j x :=
  mul_pos (h.stage.rate_pos h.k hx (h.tape j)) (cpowN_pos _)

lemma delta_jet (v : Speed) {y} (hy : y ∈ axis h.c) :
    CJetOffset (axes v) (h.delta j) y (resolution v) :=
  ((lab_time v y).sub
    (((h.move_T (h.tape j) hy.2).mono_set tight_coarse).comp (lab v y))).mono
      (by cases v <;> tfast)

/-- In the signal region we can afford normalized coordinates. -/
lemma arg_jet {y} (hy : y ∈ axis h.c) (small : ‖h.delta j y‖ ≤ 1) :
    CJetOffset (axes .high) (h.arg j) y 1 := by
  have inv := (h.inverse_bill.tab j).jet_cjet hy.2
  have o := slight (inv.mono (by tfast))
  unfold arg
  simp only [div_eq_mul_inv]
  refine ((h.delta_jet j _ hy).mul ((o.mono_set tight_coarse).comp (lab _ y))).mono ?_
  unfold resolution
  trop [small, inv.norm]

omit [Separated p] in
lemma mirror_tab : Tab (Box.jet univ (band 1)) h.mirror 1 := by
  unfold mirror
  have orig : Tab (Box.jet univ (band 1)) h.bump 1 :=
    .of_jet h.toot.reg zero_le_one fun _ _ => h.toot.unit _
  by_cases b : h.side = true
  · simpa only [b, ite_true] using orig
  · simp only [b]
    exact orig.jet_comp_linear (-ContinuousLinearMap.id _ _) (mapsTo_univ ..) (fun v hv => by
      show ‖-v‖ ≤ 1; rw [norm_neg]; exact hv)

lemma close {y} (hy : y ∈ axis h.c) (nz : h.mirror (h.arg j y) ≠ 0) :
    ‖h.delta j y‖ ≤ narrow := by
  have sup := h.toot.support _ nz
  have n := norm_mono (zero_le_one.trans sup.1) sup.2
  rw [norm_ofNat_col] at n
  have a : ‖h.arg j y‖ ≤ 1 := by split at n <;> simpa using n
  rw [arg, norm_div] at a
  trop [a, norm_pos_iff.mpr (h.width_pos j hy.2).ne', (h.width_bill.tab j).jet_norm hy.2]

lemma mirror_jet {y} (hy : y ∈ axis h.c) :
    JetBound (axes .high) (fun y => h.mirror (h.arg j y)) y 1 := by
  rcases le_or_gt ‖h.delta j y‖ 1 with small | large
  · exact (h.mirror_tab.jet_cjet trivial).comp_offset (h.arg_jet j hy small)
  refine ((JetBound.const 0).mono (by simp)).congr ?_
  have neigh := (h.space .high).isOpen.mem_nhds hy
  have void := (h.delta_jet j .high hy).reg.diff.continuousAt.norm.eventually
    (lt_mem_nhds (lt_trans (show narrow < 1 by tfast) large))
  filter_upwards [neigh, void] with z hz big
  exact not_ne_iff.mp fun nz => big.not_ge (h.close j hz nz)

lemma call_bill : Bill h.fast h.call initial := by
  have inv := h.static .high (h.inverse_bill.restrict (.jet Subset.rfl tight_strong))
  have vol := h.static .high
    ((h.photo (h.stage.r_playback _ h.k)).restrict (.jet Subset.rfl tight_strong))
  have input : Store (axis h.c) h.arg := by
    unfold arg
    simp only [div_eq_mul_inv]
    exact h.delta_store.mul inv.store
  rw [h.call_eq]
  simp only [div_eq_mul_inv]
  exact ((vol.mul inv).mul (bill_jet
    ((Store.const h.mirror_tab.reg).comp input (fun _ => mapsTo_univ ..))
    zero_le_one (fun j _ => h.mirror_jet j))).mono (by tfast)

lemma near_call {x} (hx : x ∈ h.c.U) {z} (nz : h.call j (z, x) ≠ 0) :
    ‖z - h.center j x‖ ≤ narrow := by
  rw [h.call_eq] at nz
  exact h.close j (y := (z, x)) ⟨trivial, hx⟩ (right_ne_zero_of_mul nz)

section
variable {x : AsymptoticVector3} (hx : x ∈ h.c.U)
include hx

lemma gap_sep {t u} (ht : t ∈ wide) (hu : u ∈ wide) (d : u - t = gap 698) :
    narrow < ‖h.T u x - h.T t x‖ :=
  lt_of_lt_of_le (by rw [d]; tfast) (h.stage.clock_wide h.k _ hx _ hu _ ht)

lemma active {z} (near : ‖z - h.center j x‖ ≤ narrow) :
    h.T (h.minus j) x < z ∧ z < h.T (h.plus j) x := by
  let P := h.pod x hx
  constructor
  · exact sub_lt_sub_iff_left (h.center j x) |>.mp (col_lt
      (sub_nonneg.mpr (P.le (h.minus_mem j) (h.mem j) (h.back j)))
      (by rw [norm_sub_rev]; exact near.trans_lt (h.gap_sep hx (h.minus_mem j) (h.mem j)
        (sub_sub_cancel ..))))
  · exact sub_lt_sub_iff_right (h.center j x) |>.mp (col_lt
      (sub_nonneg.mpr (P.le (h.mem j) (h.plus_mem j) (h.ahead j)))
      (near.trans_lt (h.gap_sep hx (h.mem j) (h.plus_mem j) (add_sub_cancel_left ..))))

end

lemma call_air {x} (hx : x ∈ h.c.U) :
    (h.pod x hx).OnAir .high (fun z => h.call j (z, x)) := by
  intro z nz
  let P := h.pod x hx
  have small : ‖z - P.T (h.f j)‖ ≤ narrow := h.near_call j hx nz
  have before : hand 12 ≤ h.minus j := (before_focus (h.focus j)).le.trans (guard_left _)
  have after := (h.active j hx small).1.le
  have low (t) (ht : t ∈ Chart.dwell) : P.T t ≤ z :=
    le_trans (P.le (dwell_wide ht) (h.minus_mem j) (ht.2.trans before)) after
  refine ⟨?_, low _ (tick_dwell (by norm_num) (by norm_num)),
    fun _ => low _ (tick_dwell (by norm_num) (by norm_num))⟩
  change ‖z - P.T (hand 0)‖ ≤ _
  rw [← sub_add_sub_cancel z (P.T (h.f j))]
  trop [small, (P.late (h.mem j)).clock]

def signal : Broadcast J
  | .low => 0
  | .high => h.call

lemma airs : h.Airs h.signal h.call initial where
  bill
    | .low => Bill.zero.mono (by tfast)
    | .high => h.call_bill
  air
    | .low => fun _ _ _ _ ne => (ne rfl).elim
    | .high => fun j _ hx => h.call_air j hx
  eq _ _ _ := (zero_add _).symm

lemma pulse_band : h.Band (!h.side) h.cut h.call := by
  intro j x hx t ht near
  let P := h.pod x hx
  have far : narrow < ‖h.T t x - h.center j x‖ := by
    rw [Bool.not_not, cut] at near
    refine lt_of_not_ge fun close => ?_
    obtain ⟨l, r⟩ := h.active j hx close
    cases e : h.side <;> rw [e] at near
    · exact l.not_ge (P.mono.monotoneOn ht (h.stage.wide_tape (h.minus_mem j)) near)
    · exact r.not_ge (P.mono.monotoneOn (h.stage.wide_tape (h.plus_mem j)) ht near)
  filter_upwards [((continuous_id.sub continuous_const).norm.continuousAt.eventually
    (lt_mem_nhds far))] with z hz
  exact not_ne_iff.mp fun nz => hz.not_ge (h.near_call j hx nz)

end Horn
end

/-!
## Decoder and oracle levels
-/

open ShearTransfer

/-- Decoder polynomial in signal coordinates. -/
def decoderPoly (k : ℕ → 𝓡) (w d : 𝓡) :=
  k 0 * d^2 - 2 * (w * k 1) * d + w^2 * k 2

variable [p : Params] {J : Type} [Index J]

lemma reach_pos (v) : 0 < reach v := by cases v <;> exact cpowN_pos _

namespace Horn
variable (h : Horn J) (l : J → AsymptoticVector3 → Hearing)

section

/-- Signal strength field and two normalized sidebands. -/
def level (i : ℕ) (j : J) (x : AsymptoticVector3) :=
  h.c.listen h.k x h.side (l j x) (h.c.toot h.bump h.k x (h.f j) h.side i)

variable [Separated p]

/-- Identify the RL decoder with a polynomial written
directly in terms of the oracle data. Allow for the different
normalizations (width in the polynomial). -/
lemma read (j : J) {x : AsymptoticVector3} (hx : x ∈ h.c.U) :
    let P := h.pod x hx; letI := P.blade
    let c := P.scene h.side h.k
    let m := P.monitor h.k (l j x)
    let f := fun z => h.call j (z, x)
    Meter m → ∀ z,
      decoder c h.side m (h.center j x) f z =
        decoderPoly (fun i => h.level l i j x) (h.width j x) (h.delta j (z, x)) := by
  intro P; let := P.blade
  intro c m f hm z
  let g := h.c.toot h.bump h.k x (h.f j) h.side
  let w := h.width j x
  let o := h.center j x
  have nz : w ≠ 0 := (h.width_pos j hx).ne'
  have n (i) (u) : overtone o (g i) u = w * g (i + 1) u := by
    have alg (a d : 𝓡) : d * (a * (d / w)^i) = w * (a * (d / w)^(i + 1)) := by
      rw [pow_succ', mul_left_comm w a, ← mul_assoc w, mul_div_cancel₀ _ nz, mul_left_comm d]
    exact alg ..
  have n1 (u) : overtone o f u = w * g 1 u := n _ _
  have n2 (u) : overtone o (overtone o f) u = w^2 * g 2 u := by
    rw [overtone, n1, mul_left_comm, ← overtone, n, sq, mul_assoc]
  have t : Regular f := h.airs.tune j hx
  rw [decoder, detect_scale c _ hm (regular_over t o) nz n1, detect_scale c _ hm
    (regular_over (regular_over t o) o) (pow_ne_zero _ nz) n2]
  rfl

end

/-!
## Decoder gain

The message must be divided by the decoder polynomial in order
to be picked up correctly. We pay for an inverse that works
at distance from focus, clipping inside the dead zone at the
scale of that zone. This is done **per speed**, since an
inverse that worked at a short distance might not be enough
to send a low-track message (we charge larger discs there,
but also have a wider dead zone).

Outside the zone, after taking out a factor displacement²,
there is a dominant term - the leading coefficient. We can
make this work over the workspace using the clipped displacement
inverse. We don't need a uniform price on the coefficient; the
oracle promises suffice.
-/

open Station

/-- Reciprocal of displacement, clipped in the dead zone. -/
def inv (v : Speed) (j) (y) := cinv (reach v) (h.delta j y)
def ratio (v : Speed) (j) (y : Event) := h.width j y.2 * h.inv v j y

/-- Would be decoder polynomial divided by displacement squared, outside the dead zone. -/
def factor (v) (j) (y : Event) :=
  h.level l 0 j y.2 -
    (2 * h.level l 1 j y.2 * h.ratio v j y - h.level l 2 j y.2 * (h.ratio v j y)^2)

def gain (v) (j) (y) :=
  h.inv v j y * h.inv v j y * (h.factor l v j y)⁻¹

variable [Separated p]

lemma inv_bill (v : Speed) :
    Bill (h.workspace v) (h.inv v) ‖reach v‖⁻¹ :=
  bill_after
    (.of_jet (regular_cinv (reach_pos v)) (by positivity)
      (fun _ _ => cjet_cinv_uniform (reach_pos v) _))
    h.delta_store (fun j _ hy => (h.delta_jet j v hy).mono (by cases v <;> tfast))

lemma ratio_bill (v) :
    Bill (h.workspace v) (h.ratio v) (swift (-0.9)) :=
  ((h.static v h.width_bill).mul (h.inv_bill v)).mono (by cases v <;> tfast)

variable {l}
abbrev Clear (l) := Oracle.Sound h.c (h.level l)

abbrev pane := steps 0.976 800.8

lemma pane_env : DiscRegion 𝓡 h.c.U pane :=
  have sub : pane ⊆ strong := steps_subset (by tfast) (by tfast)
  ⟨steps_nhds, fun _ _ hx hv => h.stage.region.add_smul hx (sub hv)⟩

lemma tight_pane : tight ⊆ pane := steps_subset (by tfast) (by tfast)

variable (s : h.Clear l) (v : Speed)
include s

/-- Stability in norm of the leading coefficient on the working discs. -/
lemma flat (j) {x} (hx : x ∈ h.c.U) {u} (hu : u ∈ tight) :
    ‖h.level l 0 j (x + u)‖ = ‖h.level l 0 j x‖ := by
  have q : DiscMap 𝓡 h.c.U pane (h.level l 0 j) (swift 0.1 * ‖h.level l 0 j x‖) :=
    fun _ hy _ hz => (s.disc 0 (by decide) j _ hy _ hz).bdisc fun _ ht =>
      s.ratio 0 (by decide) j _ hx _ (h.pane_env.add_smul hy hz ht)
  have m : (gap 701)⁻¹ • u ∈ pane :=
    ⟨by rw [norm_smul]; trop [hu.1],
     by change ‖(gap 701)⁻¹ * u 2‖ ≤ _; trop [hu.2]⟩
  trop [q.displacement hx _ (cpowN_pos _).ne' (by tfast) m, s.lower j _ hx]

lemma factor_norm (j) {y} (hy : y ∈ axis h.c) :
    ‖h.factor l v j y‖ = ‖h.level l 0 j y.2‖ := by
  unfold factor
  trop [s.lower j _ hy.2, ((h.ratio_bill v).tab j).jet_norm hy,
    s.ratio 1 (by decide) j _ hy.2 _ hy.2, s.ratio 2 (by decide) j _ hy.2 _ hy.2]

lemma factor_ne (j) {y} (hy : y ∈ axis h.c) : h.factor l v j y ≠ 0 :=
  norm_pos_iff.mp (by trop [h.factor_norm s v j hy, s.lower j _ hy.2])

open Index

lemma factor_price : Bill (h.workspace v) (fun j y => (h.factor l v j y)⁻¹) (cost 800.5) := by
  have r := h.ratio_bill v
  have env := h.space v
  refine .jet_of_disc env ?_ (Real.exp_pos _).le ?_ (fun j y hy => ?_)
  · let S := (count J).idx ×ˢ axis h.c
    have k (i) (hi : i ≤ 2) :
        NearlyInternalOn (fun a => h.level l i (decode a.1) a.2.2) S :=
      (s.joint i hi).comp
        (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.snd) fun _ hx => ⟨hx.1, hx.2.2⟩
    have q := r.store.idx.ni
    exact ((k 0 (by decide)).sub ((((NearlyInternalOn.const _).mul (k 1 (by decide))).mul q).sub
      ((k 2 (by decide)).mul (q.pow _)))).inv (fun _ hy => h.factor_ne s v _ hy.2)
  · intro j y hy u hu
    refine Disc.inv_of_norm_le ?_ ?_
    · have q := (r.tab j).jet_disc env hy hu
      have k (i) (hi : i ≤ 2) := s.disc i hi j _ hy.2 _ (tight_pane hu.2)
      exact (k 0 (by decide)).sub ((((Disc.const _).mul (k 1 (by decide))).mul q).sub
        ((k 2 (by decide)).mul (q.pow _)))
    · intro z hz
      rw [zero_smul, add_zero, h.factor_norm s _ _ (env.add_smul hy hu hz), h.factor_norm s _ _ hy]
      exact (h.flat s j hy.2 (steps_smul hz.le hu.2)).le
  · rw [norm_inv, h.factor_norm s _ _ hy]
    trop [s.lower j _ hy.2]

lemma gain_bill : Bill (h.workspace v) (h.gain l v) (cost 800.6) :=
  (((h.inv_bill v).mul (h.inv_bill v)).mul (h.factor_price s v)).mono (by cases v <;> tfast)

/-- The gain exactly cancels the polynomial on the transmission band. -/
lemma cancellation (j) {y} (hy : y ∈ axis h.c) (far : reach v ≤ |h.delta j y|) :
    decoderPoly (fun i => h.level l i j y.2) (h.width j y.2) (h.delta j y) *
      h.gain l v j y = 1 := by
  rw [gain, ← mul_assoc, ← mul_inv_cancel₀ (h.factor_ne s v j hy)]
  congr 1
  unfold factor ratio inv
  rw [cinv_eq (reach_pos v) far]
  have nz := abs_pos.mp ((reach_pos v).trans_le far)
  unfold decoderPoly
  field_simp
  ring

end Horn

/-!
## Sending a waveform
-/

open Station

open scoped Topology

variable [Separated p] {K : Type} [Index K]

namespace Horn
variable (h : Horn J)
variable {f : K → 𝓡} {M : K → FieldOn AsymptoticMatrix3} {W : Wave K} (w : W.OK h.c h.side f M)
  {d : J → K} (eq : ∀ j, f (d j) = h.f j)
include w eq

/-- Support is away from opposite-side clocks. -/
lemma away {v j} {x} (hx : x ∈ h.c.U) {z} (nz : W h.k v (d j) (z, x) ≠ 0)
    {t} (ht : t ∈ h.c.tape) (n : near (!h.side) (h.cut j) t) :
    reach v ≤ |z - h.T t x| := by
  have sup := (w.support h.k v (d j) x hx z nz).2
  rw [eq] at sup
  let P := h.pod x hx
  cases e : h.side <;> rw [cut, e] at n
  · rw [abs_sub_comm]
    refine le_trans (le_sub_iff_add_le'.mpr ((sup.1 e).trans ?_)) (le_abs_self _)
    exact P.mono.monotoneOn (h.stage.wide_tape (h.minus_mem j)) ht n
  · refine le_trans (le_sub_iff_add_le'.mpr (le_trans ?_ (sup.2 e))) (le_abs_self _)
    exact add_le_add (P.mono.monotoneOn ht (h.stage.wide_tape (h.plus_mem j)) n) le_rfl

/-- Program one side in one inclination. Use weights in the
station at this inclination. The channel theorem handles both orders
of signal and message; here we put in the programs, show they
fit the speed slots and timing bands at the correct prices,
and check successful decoding. -/
lemma transmit (hd : Change d)
    {l : J → AsymptoticVector3 → Hearing} (s : h.Clear l)
    (hm : ∀ j, ∀ x (hx : x ∈ h.c.U), let P := h.pod x hx; letI := P.blade
      Meter (P.monitor h.k (l j x))) :
    h.Sends h.side h.cut l (fun j => W.wave h.k (d j)) := by
  -- Message, adjusted for the decoding.
  let F : Broadcast J := fun v j y => h.gain l v j y * W h.k v (d j) y
  have r : h.Airs F (voice F) initial :=
    ⟨fun v => ((h.gain_bill s v).mul ((w.bill h.k v).pull hd)).mono (by tfast),
      fun v _ x hx _ ne => (w.support _ v _ x hx _ (right_ne_zero_of_mul ne)).1, fun _ _ _ => rfl⟩
  have band : h.Band h.side h.cut (voice F) := by
    intro j x hx t ht n
    have piece (v) : ∀ᶠ z in 𝓝 (h.T t x), F v j (z, x) = 0 := by
      filter_upwards [((continuous_abs.comp (continuous_id.sub
        (continuous_const (y := h.T t x)))).continuousAt.eventually
          (gt_mem_nhds (show |h.T t x - h.T t x| < reach v by simpa using reach_pos v)))]
        with z hz
      exact mul_eq_zero_of_right _ (not_ne_iff.mp fun nz => hz.not_ge (h.away w eq hx nz ht n))
    filter_upwards [piece .low, piece .high] with z a b
    exact (congrArg₂ (· + ·) a b).trans (zero_add 0)
  -- Successful decoding.
  have get (j) (x) (hx : x ∈ h.c.U) :
      let P := h.pod x hx; letI := P.blade
      let m := P.monitor h.k (l j x)
      Meter m ∧ ∀ z,
        decoder (P.scene h.side h.k) h.side m (h.center j x)
          (fun u => h.call j (u, x)) z * voice F j (z, x) =
        W.wave h.k (d j) x z := by
    intro P; let := P.blade
    intro m
    refine ⟨hm j x hx, fun z => ?_⟩
    rw [h.read l j hx (hm j x hx) z]
    have n : near (!h.side) (h.cut j) (h.f j) := by
      unfold cut
      cases h.side
      · exact h.back j
      · exact h.ahead j
    have piece (v) :
        decoderPoly (fun i => h.level l i j x) (h.width j x) (h.delta j (z, x)) *
          F v j (z, x) = W h.k v (d j) (z, x) := by
      dsimp only [F]
      by_cases off : W h.k v (d j) (z, x) = 0
      · rw [off, mul_zero, mul_zero]
      · rw [← mul_assoc, h.cancellation s v _ (y := (z, x)) ⟨trivial, hx⟩
          (h.away w eq hx off (h.tape j) n), one_mul]
    rw [voice, mul_add, piece, piece]; rfl
  -- Send in the prescribed order.
  have signal := h.pulse_band
  cases e : h.side <;> rw [e] at band signal get
  · exact h.sends h.center_bill r h.airs band signal h.cut_tape get
  · exact h.sends h.center_bill h.airs r signal band h.cut_tape get

end Horn

end PressureFeedback.KernelSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
