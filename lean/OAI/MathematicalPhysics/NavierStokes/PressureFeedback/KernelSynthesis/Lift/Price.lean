module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Wave
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple.TriGram
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.MixedJetCalculus
public import OAI.Analysis.AsymptoticField.Matrix
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Correction
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.KernelSynthesis.Lift
open Analysis.AsymptoticField Set PlaneKinematics PressureLaw Matrix
open scoped FastCol Matrix.Norms.Elementwise Quick

variable [Scale]

section

/-! ### Plane STF -/

/-- Symmetric tracefree on the plane orthogonal to `d`. -/
def Polar (d : AsymptoticVector3) (M : AsymptoticMatrix3) : Prop :=
  STF M ∧ M *ᵥ d = 0

variable {d : AsymptoticVector3} {M N : AsymptoticMatrix3}

lemma Polar.smul (h : Polar d M) (a : 𝓡) : Polar d (a • M) :=
  ⟨h.1.smul a, by rw [smul_mulVec, h.2, smul_zero]⟩

lemma Polar.add (h : Polar d M) (g : Polar d N) : Polar d (M + N) :=
  ⟨h.1.add g.1, by rw [add_mulVec, h.2, g.2, add_zero]⟩

lemma Polar.sub (h : Polar d M) (g : Polar d N) : Polar d (M - N) := by
  rw [sub_eq_add_neg, ← neg_one_smul 𝓡 N]
  exact h.add (g.smul _)

lemma Polar.perp (h : Polar d M) {v : AsymptoticVector3} (hv : M *ᵥ v = 0) (w : AsymptoticVector3) :
    (M *ᵥ w) ⬝ᵥ v = 0 := by
  rw [dotProduct_comm, ← dotProduct_transpose_mulVec, h.1.1, hv, dotProduct_zero]

variable {R : GramTriple}

/-- Killing the axis and one other leg suffices. -/
lemma polar_zero (r : R.Valid) (h : Polar R.d M) (hx : M *ᵥ R.x = 0) : M = 0 := by
  -- Tracefree forces zero action on the remaining leg: trace in triad coordinates.
  have t := r.trace M
  rw [h.1.2, hx, h.2, zero_dotProduct, zero_dotProduct, zero_add, add_zero] at t
  have hy : M *ᵥ R.y = 0 := by
    by_contra ne
    apply (asymptoticVector_dot_self_pos ne).ne'
    conv_lhs =>
      rhs
      rw [r.line (h.perp hx _) (h.perp h.2 _)]
    rw [dotProduct_smul, ← t, smul_zero]
  apply mulVec_injective
  funext v
  rw [zero_mulVec, ← r.expansion v, mulVec_add, mulVec_add,
    mulVec_smul, mulVec_smul, mulVec_smul, hx, hy, h.2]
  simp only [smul_zero, add_zero]

lemma polar_ext (r : R.Valid) (h : Polar R.d M) (g : Polar R.d N)
    (hx : M *ᵥ R.X = N *ᵥ R.X) : M = N := by
  apply sub_eq_zero.mp
  apply polar_zero r.plane (h.sub g)
  change (M - N) *ᵥ R.X = _
  rw [sub_mulVec, hx, sub_self]

lemma screen_fix {v : AsymptoticVector3} (h : v ⬝ᵥ d = 0) : screen d *ᵥ v = v := by
  rw [screen, sub_mulVec, smul_mulVec, GramTriple.outer_mulVec,
    dotProduct_comm _ v, h, zero_smul, smul_zero, sub_zero, one_mulVec]

/-- Leg projection. -/
def ray (R : GramTriple) := R.shape.Q • vecMulVec R.X R.X

/-- Shape contrast in a diagonal polarization. -/
def pol (R : GramTriple) := (2 : 𝓡) • ray R - screen R.d

lemma pol_mul {v : AsymptoticVector3} (hv : v ⬝ᵥ R.d = 0) :
    pol R *ᵥ v = (2 * (R.shape.Q * (R.X ⬝ᵥ v))) • R.X - v := by
  rw [pol, ray, sub_mulVec, screen_fix hv, smul_mulVec,
    smul_mulVec, GramTriple.outer_mulVec, smul_smul R.shape.Q, smul_smul]

lemma Qxx (r : R.Valid) : R.shape.Q * (R.X ⬝ᵥ R.X) = 1 :=
  inv_mul_cancel₀ r.xx_pos.ne'

lemma polar_pol (r : R.Valid) : Polar R.d (pol R) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [pol, ray, transpose_sub, screen_sym, transpose_smul, transpose_smul, transpose_vecMulVec]
  · rw [pol, ray, trace_sub, trace_screen r.d_ne, trace_smul, trace_smul, trace_vecMulVec,
      smul_eq_mul R.shape.Q, Qxx r, smul_eq_mul, mul_one, sub_self]
  · rw [pol, ray, sub_mulVec, screen_kill, sub_zero, smul_mulVec, smul_mulVec,
      GramTriple.outer_mulVec, r.X_d, zero_smul, smul_zero, smul_zero]

lemma pol_X (r : R.Valid) : pol R *ᵥ R.X = R.X := by
  rw [pol_mul r.X_d, Qxx r, mul_one, two_smul, add_sub_cancel_right]

/-! ### Two inclinations -/

variable [p : Params]

abbrev alpha := cpowN (p.B 800 * (-1.23))

def incline (k : Fin 2) (R : GramTriple) := R.rotate (inclination k)

lemma incline_zero (R : GramTriple) : incline 0 R = R := by
  refine GramTriple.ext ?_ ?_ rfl <;>
    simp [incline, GramTriple.rotate_x, GramTriple.rotate_y,
      inclination, GramTriple.leg, Flag.x, Flag.y]

lemma incline_valid (k) (r : R.Valid) : (incline k R).Valid :=
  r.rotate (det_incl k)

lemma incline_X (R : GramTriple) : (incline 1 R).X = R.X + alpha • R.Y := by
  simp [incline, GramTriple.rotate_X, GramTriple.leg, inclination, Flag.x, alpha]

lemma incline_Y (R : GramTriple) : (incline 1 R).Y = R.Y := by
  simp [incline, GramTriple.rotate_Y, GramTriple.leg, inclination, Flag.y]

/-- Inclined diagonal. -/
def panel (k) (R : GramTriple) := pol (incline k R)

/-- Mixing coefficient of the two directions; will be close to one. -/
def overlap (R : GramTriple) := 1 - alpha * (incline 1 R).shape.η

lemma overlap_eq (r : R.Valid) :
    (incline 1 R).shape.Q * ((incline 1 R).X ⬝ᵥ R.X) = overlap R := by
  conv_lhs =>
    rw [show R.X = (incline 1 R).X - alpha • (incline 1 R).Y by
      rw [incline_X, incline_Y, add_sub_cancel_right]]
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_sub, Qxx (incline_valid 1 r),
    mul_left_comm]
  rfl

lemma panel_X (r : R.Valid) :
    panel 1 R *ᵥ R.X =
      (2 * overlap R) • (R.X + alpha • R.Y) - R.X := by
  rw [panel, pol_mul (show R.X ⬝ᵥ (incline 1 R).d = 0 from r.X_d),
    overlap_eq r, incline_X]

/-- Second coefficient. The argument `inv` will be the reciprocal of
`overlap R` on the relevant interval. -/
def second (R : GramTriple) (M : AsymptoticMatrix3) (inv : 𝓡) :=
  (2 * alpha)⁻¹ * inv * (R.ky ⬝ᵥ M *ᵥ R.X)

/-- Splitting coefficients. -/
def factor (k : Fin 2) (R : GramTriple) (M : AsymptoticMatrix3) (inv : 𝓡) :=
  let b := second R M inv
  if k = 0 then R.kx ⬝ᵥ M *ᵥ R.X + (1 - 2 * overlap R) * b else b

lemma factor_zero (k R inv) : factor k R 0 inv = 0 := by
  simp [factor, second]

variable {inv : 𝓡}

lemma overlap_second (hv : overlap R * inv = 1) :
    (2 * overlap R * second R M inv) * alpha = R.ky ⬝ᵥ M *ᵥ R.X := by
  have a : 2 * alpha ≠ 0 := (mul_pos zero_lt_two (cpowN_pos _)).ne'
  let z := R.ky ⬝ᵥ M *ᵥ R.X
  calc
    _ = ((2 * alpha) * (2 * alpha)⁻¹ * (overlap R * inv)) * z := by
      unfold second z
      ring
    _ = z := by rw [mul_inv_cancel₀ a, hv, one_mul, one_mul]

/-- Exact two-flag splitting. It suffices to match on `X` by `polar_ext`; compare
components along `X` and `Y` using the dual legs (`kx`, `ky`). -/
lemma both_panels (r : R.Valid) (h : Polar R.d M) (hv : overlap R * inv = 1) :
    factor 0 R M inv • panel 0 R + factor 1 R M inv • panel 1 R = M := by
  have hp (k) : Polar R.d (panel k R) := polar_pol (incline_valid k r)
  refine polar_ext r (((hp 0).smul _).add ((hp 1).smul _)) h ?_
  rw [add_mulVec, smul_mulVec, smul_mulVec, panel_X r, panel, incline_zero, pol_X r]
  conv_rhs =>
    rw [r.proj_expansion' (h.perp h.2 R.X), ← overlap_second hv]
  simp only [factor, ↓reduceIte, one_ne_zero]
  module

end

variable [p : Params]

open Chart

section Pricing

/-! ### Separate to joint -/

variable [Separated p]

namespace Stage

variable {c : Chart} {I} (h : Stage c I)
include h

lemma region : DiscRegion 𝓡 c.U strong :=
  steps_region fun _ hx _ hv =>
    h.stable _ hx _ (steps_subset le_rfl (by tfast) hv)

variable {b : Belt}

omit h [Separated p] in
/-- Choose a time direction covering the pace requirement here (zero outside the core). -/
private lemma timeDisc (g : b.OK c) (k : Fin 2) {t} (ht : t ∈ b.span) :
    ∃ d : 𝓡, b.pace t ⊆ band ‖d‖ ∧ (∀ z : 𝓡, ‖z‖ < 1 → t + z * d ∈ b.span) ∧
      ∀ x ∈ c.U, Disc (fun z => c.lit k (t + z * d, x)) := by
  by_cases core : t ∈ b.core
  · obtain ⟨d, n⟩ := NormSurj.exists_eq (K := 𝓡) (pulse_pos b.speed)
    exact ⟨d, fun _ hd => hd.2.trans n.ge,
      fun z hz => g.fit t core _ (um_mul_left hz.le n.le),
      fun x hx => g.disc k x hx t core d n.le⟩
  · refine ⟨0, fun _ hd => (core hd.1).elim, fun _ _ => by simpa, fun _ _ => ?_⟩
    simp only [mul_zero, add_zero]
    exact Disc.const _

abbrev Lights := (GramTriple × AsymptoticMatrix3) × Shape × 𝓡 × 𝓡

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

/-- Price the moving geometry through any good view (regular and taking discs to discs).
Via `Disc.joint_jetNorm`: given discs in the time direction, it suffices to have spatial-only
jets throughout such a time disc. Get these from spatial discs and value bounds. -/
lemma price (g : b.OK c) (k : Fin 2) (view : Lights → Y) (vr : Regular view)
    (vd : ∀ f : 𝓡 → Lights, Disc f → Disc (fun z => view (f z)))
    {A} (pos : 0 ≤ A)
    (bound : ∀ t ∈ b.span, ∀ x ∈ c.U, ‖view (c.lit k (t, x))‖ ≤ A) :
    Tab (b.box c I strong) (fun z => view (c.lit k z)) A := by
  let f (z : Event) := view (c.lit k z)
  have reg : RegularOn f (I ×ˢ c.U) := vr.after (h.regular k)
  have mem : b.span ⊆ I := g.span.trans h.tape_mem
  refine Tab.of_cjet rfl reg pos ?_
  have slice (x : AsymptoticVector3) (hx : x ∈ c.U) (s : 𝓡) (hs : s ∈ b.span) :
      JetBound strong (fun y => f (s, y)) x A := by
    have m : DiscMap 𝓡 c.U strong (fun y => f (s, y)) A :=
      fun y hy _ hv =>
        (vd _ ((h.lit k).spatial (s, y) ⟨g.span hs, hy⟩ _ hv)).bdisc fun _ hz =>
          bound _ hs _ (h.region.add_smul hy hv hz)
    exact m.cjet h.region
      (reg.comp ((RegularOn.const s).prod RegularOn.id) (fun _ hy => ⟨mem hs, hy⟩)).ni hx

  rintro ⟨t, x⟩ hx (ht : t ∈ b.span)
  obtain ⟨d, sub, fit, disc⟩ := timeDisc g k ht
  have joint := Disc.joint_jetNorm h.openI.isOpen h.openU.isOpen reg
    (fun _ hz => mem (fit _ hz)) (fun _ hy => vd _ (disc _ hy)) hx.2
    (fun _ hz => slice x hx.2 _ (fit _ hz))
  apply joint.mono_set
  rintro ⟨a, v⟩ (e | e)
  · exact ⟨(show a = 0 from e.1) ▸ zero_band (norm_nonneg _), e.2⟩
  · exact ⟨sub e.1, (show v = 0 from e.2) ▸ steps_zero⟩

end Stage

/-! ### Prices -/

abbrev sizeQ := loss * H ^ 2

abbrev LitBox (b : Belt) (c : Chart) (I) := b.box c I strong

/-- Clock speed field. -/
def rate (c : Chart) (k : Fin 2) (z : Event) := (c.g k z.2 z.1).Q
def eta (c : Chart) (k : Fin 2) (z : Event) := (c.g k z.2 z.1).η

namespace Stage

variable {c : Chart} {I} (h : Stage c I)
include h

lemma lit_price {b : Belt} (g : b.OK c) (k) :
    Tab (LitBox b c I) (c.lit k) (cost 800.1) :=
  h.price g k id .id (fun _ d => d) (Real.exp_pos _).le
    (fun _ ht _ hx => (h.lit k).bound _ ⟨g.span ht, hx⟩)

lemma rate_price {b : Belt} (g : b.OK c) (k) {A} (pos : 0 ≤ A)
    (bound : ∀ t ∈ b.span, ∀ x ∈ c.U, ‖rate c k (t, x)‖ ≤ A) :
    Tab (LitBox b c I) (rate c k) A :=
  h.price g k (fun v => v.2.1.1.1) RegularOn.id.snd.fst.fst.fst
    (fun _ d => d.snd.fst.fst.fst) pos bound

lemma rate_session (k) :
    Tab (LitBox (session c) c I) (rate c k) (high 0.83) :=
  h.rate_price h.session_OK k (Real.exp_pos _).le
    (fun _ ht _ hx => (h.window k _ hx).cap _ ht)

omit [Separated p] in
lemma latest (k) {t} (ht : t ∈ wide) {x} (hx : x ∈ c.U) :
    Later (c.g k x t) (c.y k x t) (c.z k x t) :=
  (h.window k x hx).later t ht

lemma rate_playback (v k) :
    Tab (LitBox (playback v) c I) (rate c k) sizeQ :=
  h.rate_price (h.playback_OK v) k (by tfast)
    (fun _ ht _ hx => (h.latest k ht hx).mQ)

lemma eta_playback (v k) :
    Tab (LitBox (playback v) c I) (eta c k) (high 0.84) :=
  h.price (h.playback_OK v) k (fun l => l.2.1.1.2) RegularOn.id.snd.fst.fst.snd
    (fun _ d => d.snd.fst.fst.snd) (Real.exp_pos _).le
    (fun _ ht _ hx => (h.latest k ht hx).eta)

lemma inv_playback (v k) :
    Tab (LitBox (playback v) c I) (fun z => (rate c k z)⁻¹) (cost 690) := by
  refine h.price (h.playback_OK v) k (fun l => l.2.2.1) RegularOn.id.snd.snd.fst
    (fun _ d => d.snd.snd.fst) (Real.exp_pos _).le (fun t ht x hx => ?_)
  change ‖(c.g k x t).Q⁻¹‖ ≤ _
  rw [norm_inv]
  exact (inv_anti₀ (inv_pos.mpr (Real.exp_pos _)) (h.latest k ht hx).base).trans_eq
    (inv_inv _)

-- Below, `(term :)` fences off expensive expected-type propagation.
lemma r_playback (v k) :
    Tab (LitBox (playback v) c I) (fun z => (c.g k z.2 z.1).r) (cost 690) := by
  have i : Regular (fun l : Lights => l) := .id
  exact h.price (h.playback_OK v) k (fun l => l.2.1.1.1 * l.2.2.2)
    (i.snd.fst.fst.fst.mul i.snd.snd.snd :)
    (fun _ d => (d.snd.fst.fst.fst.mul d.snd.snd.snd :)) (Real.exp_pos _).le
    (fun _ ht _ hx => (h.latest k ht hx).mr.trans (by tfast))

/-! ### Absolute and centered clocks -/

omit [Separated p] in
lemma board_OK : (board c I).OK :=
  ⟨h.openI, h.openU, h.interval⟩

lemma clock_session (k) :
    Tab (LitBox (session c) c I) (fun z => c.clock k z.2 z.1) (high 0.83) :=
  (h.rate_session k).integrate h.board_OK
    (h.drum_OK h.session_OK _) h.launch_tape

lemma reg_clock (k) : RegularOn (fun z => c.clock k z.2 z.1) (I ×ˢ c.U) :=
  (h.clock_session k).reg

variable {x : AsymptoticVector3} {t : 𝓡}

lemma ni_rate (k) (hx : x ∈ c.U) : NearlyInternalOn (fun t => rate c k (t, x)) I :=
  (reg_column (b := board c I) (h.rate_session k).reg hx).ni

lemma clock_deriv (k) (hx : x ∈ c.U) (ht : t ∈ I) :
    HasDerivAt (c.clock k x) (rate c k (t, x)) t :=
  (hasDerivWithinAt_intervalIntegral h.interval (h.ni_rate k hx)
    (h.tape_mem h.launch_tape) ht).hasDerivAt
    (h.openI.isOpen.mem_nhds ht)

/-- The re-zeroed clock has sharper price: integrate starting at the new zero.
This is important when inverting on low speed. -/
lemma centered (v k) :
    Tab (LitBox (playback v) c I) (fun z => c.z k z.2 z.1) sizeQ := by
  apply ((h.rate_playback v k).integrate h.board_OK
    (h.drum_OK (h.playback_OK v) _) hand0_wide).congr h.open_board
  rintro ⟨t, x⟩ hx
  have sum := (h.ni_rate k hx.2).intervalIntegral_adjacent h.interval
    (h.tape_mem h.launch_tape) (h.wide_mem hand0_wide) hx.1
  exact sub_eq_of_eq_add' sum.symm

omit [Separated p] in
lemma tri_valid (k) (hx : x ∈ c.U) (ht : t ∈ c.tape) :
    (c.tri k (t, x)).Valid :=
  incline_valid _ (h.valid _ ⟨ht, hx⟩)

omit [Separated p] in
lemma rate_pos (k) (hx : x ∈ c.U) (ht : t ∈ c.tape) : 0 < rate c k (t, x) :=
  (h.tri_valid k hx ht).shape_pos.1

lemma column_clock (k) (hx : x ∈ c.U) : RegularOn (c.clock k x) I :=
  reg_column (b := board c I) (h.reg_clock k) hx

lemma clock_mono (k) (hx : x ∈ c.U) :
    StrictMonoOn (c.clock k x) c.tape := by
  intro a ha b hb l
  have sub := ordConnected_Icc.out ha hb
  apply ((h.column_clock k hx).ni.mono (sub.trans h.tape_mem)).lt_of_deriv_pos l
  intro t ht
  have m := sub (Ioo_subset_Icc_self ht)
  exact ⟨_, h.clock_deriv k hx (h.tape_mem m), h.rate_pos k hx m⟩

private lemma clock_sep (k) (hx : x ∈ c.U) {s r : 𝓡}
    (m : Icc s r ⊆ I) {A} (low : ∀ t ∈ Icc s r, A ≤ ‖rate c k (t, x)‖)
    (a) (ha : a ∈ Icc s r) (b) (hb : b ∈ Icc s r) :
    ‖a - b‖ * A ≤ ‖c.clock k x a - c.clock k x b‖ := by
  have sub := ordConnected_Icc.uIcc_subset hb ha
  obtain ⟨_, ht, e⟩ := ((h.column_clock k hx).ni.mono (sub.trans m)).mvt
    (f' := fun t => rate c k (t, x)) fun _ ht => h.clock_deriv k hx (m (sub ht))
  rw [e, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (low _ (sub ht)) (norm_nonneg _)

theorem clock_tab (k) (t) (ht : t ∈ c.tape) :
    Tab (Box.jet c.U strong) (fun x => c.clock k x t) (high 0.83) :=
  (h.clock_session k).slice (h.tape_mem ht) ht

theorem eta_tab (k) (t) (ht : t ∈ wide) :
    Tab (Box.jet c.U strong) (fun x => (c.g k x t).η) (high 0.84) :=
  (h.eta_playback .low k).slice (h.wide_mem ht) ht

lemma clock_wide (k) (x) (hx : x ∈ c.U) :
    ∀ a ∈ wide, ∀ b ∈ wide,
      ‖a - b‖ * (cost 690)⁻¹ ≤ ‖c.clock k x a - c.clock k x b‖ :=
  h.clock_sep k hx h.wide_mem fun _ ht => (h.latest k ht hx).base

lemma clock_dwell (k) (x) (hx : x ∈ c.U) :
    ∀ a ∈ dwell, ∀ b ∈ dwell,
      ‖a - b‖ * (loss⁻¹ * H ^ 2) ≤ ‖c.clock k x a - c.clock k x b‖ :=
  h.clock_sep k hx (dwell_wide.trans h.wide_mem) (h.window k _ hx).dwell

end Stage

/-! ### Reach: focus gaps in clock units -/

omit p [Separated p] in
private lemma have_reach {u v r : 𝓡} (h : u ≤ v) (hn : ‖r‖ < ‖v - u‖) : u + r ≤ v :=
  rail_fit_right (sub_nonneg.mpr h) (add_sub_cancel _ _).le hn

namespace Stage

variable {c I} (h : Stage c I) (k : Fin 2) {x} (hx : x ∈ c.U) {f : 𝓡}
include h hx

lemma clock_le {t u : 𝓡} (ht : t ∈ wide) (hu : u ∈ wide) (l : t ≤ u) :
    c.clock k x t ≤ c.clock k x u :=
  (h.clock_mono k hx).monotoneOn (h.wide_tape ht) (h.wide_tape hu) l

private lemma fast_reach {t u : 𝓡} (ht : t ∈ wide) (hu : u ∈ wide) (l : t ≤ u)
    (d : u - t = gap 697 - gap 698) :
    c.clock k x t + reach .high ≤ c.clock k x u := by
  apply have_reach (h.clock_le k hx ht hu l)
  apply lt_of_lt_of_le _ (h.clock_wide k x hx u hu t ht)
  rw [d, um_sub_eq_left (by tfast : ‖gap 698‖ < ‖gap 697‖)]
  tfast

lemma early_reach (hf : f ∈ focusRange) :
    c.clock k x (f - gap 697) + reach .high ≤ c.clock k x (f - gap 698) :=
  h.fast_reach k hx (before_wide hf) (guard_wide hf).1 (guard_left f) (by abel)

lemma late_reach (hf : f ∈ focusRange) :
    c.clock k x (f + gap 698) + reach .high ≤ c.clock k x (f + gap 697) :=
  h.fast_reach k hx (guard_wide hf).2 (after_wide hf) (guard_right f) (by abel)

lemma low_reach (hf : f ∈ focusRange) :
    c.clock k x (cap .low) + reach .low ≤ c.clock k x (f - gap 698) := by
  have a := slow_dwell (cap_run .low)
  have b : hand 12 ∈ dwell := tick_dwell (by norm_num) le_rfl
  refine le_trans ?_ (h.clock_le k hx (dwell_wide b) (guard_wide hf).1
    ((before_focus hf).le.trans (guard_left f)))
  apply have_reach (h.clock_le k hx (dwell_wide a) (dwell_wide b) a.2)
  apply lt_of_lt_of_le _ (h.clock_dwell k x hx _ b _ a)
  rw [cap, hand_separated (x := 12) (y := 11) (by norm_num)]
  tfast

end Stage

end Pricing

/-! ### Algebraic coefficients

Here we don't need sharp costs, just a polynomial in the
`lit` price. Even off the tape the coefficients are regular
through the board: the inverse axial squared length can everywhere
be written using the inverse length component of `lit`.
-/

abbrev raw := cost 800.1

structure Backdrop (c : Chart) (b : Box Event) : Prop where
  lit : ∀ k, Tab b (c.lit k) raw

def curtain (c : Chart) (z : Event) := screen (c.axes z).d

lemma Stage.backdrop [Separated p] {c I} (h : Stage c I) {b : Belt} (g : b.OK c) :
    Backdrop c (LitBox b c I) := ⟨h.lit_price g⟩

namespace Backdrop

variable {c : Chart} {b : Box Event} (h : Backdrop c b)
include h

lemma x : Tab b (fun z => (c.axes z).x) raw :=
  (h.lit 0).fst.fst.fst.fst

lemma y : Tab b (fun z => (c.axes z).y) raw :=
  (h.lit 0).fst.fst.fst.snd

lemma d : Tab b (fun z => (c.axes z).d) raw :=
  (h.lit 0).fst.fst.snd

lemma A : Tab b c.A raw :=
  (h.lit 0).fst.snd

lemma Q (k) : Tab b (rate c k) raw :=
  (h.lit k).snd.fst.fst.fst

lemma D : Tab b (fun z => (c.axes z).D) raw :=
  (h.lit 0).snd.fst.snd

lemma invD : Tab b (fun z => (c.axes z).D⁻¹) raw :=
  (h.lit 0).snd.snd.snd

lemma invdd : Tab b (fun z => ((c.axes z).d ⬝ᵥ (c.axes z).d)⁻¹) (raw ^ 2) := by
  simpa only [inv_pow, GramTriple.D_sq] using h.invD.pow 2

variable [Separated p]

lemma orientation : Tab b (fun z => (c.axes z).Ω) (raw ^ 3) :=
  (h.x.dot (h.y.cross h.d)).mono (by tfast)

lemma kx : Tab b (fun z => (c.axes z).kx) (raw ^ 5) :=
  (h.orientation.smul (h.y.cross h.d)).mono (by tfast)

lemma ky : Tab b (fun z => (c.axes z).ky) (raw ^ 5) :=
  (h.orientation.smul (h.d.cross h.x)).mono (by tfast)

lemma curtain_price : Tab b (curtain c) (raw ^ 4) := by
  refine ((Tab.const (1 : AsymptoticMatrix3)).sub (h.invdd.smul (h.d.vecMulVec h.d))).mono ?_
  rw [norm_one]
  tfast

lemma proj {v : FieldOn AsymptoticVector3} (hv : Tab b v raw) :
    Tab b (fun z => (c.axes z).proj (v z)) (raw ^ 5) := by
  simp only [GramTriple.proj, GramTriple.axial, div_eq_mul_inv]
  exact (hv.sub (((h.d.dot hv).mul h.invdd).smul h.d)).mono (by tfast)

lemma X : Tab b (fun z => (c.axes z).X) (raw ^ 5) :=
  h.proj h.x

lemma tri_X (k) : Tab b (fun z => (incline k (c.axes z)).X) (raw ^ 5) := by
  fin_cases k
  · change Tab b (fun z => (incline 0 (c.axes z)).X) _
    simpa only [incline_zero] using h.X
  · change Tab b (fun z => (incline 1 (c.axes z)).X) _
    simp only [incline_X]
    exact (h.X.add ((Tab.const _).smul (h.proj h.y))).mono (by tfast)

lemma ray_price (k) : Tab b (fun z => ray (c.tri k z)) (raw ^ 11) :=
  ((h.Q k).smul ((h.tri_X k).vecMulVec (h.tri_X k))).mono (by tfast)

lemma panel_price (k) : Tab b (fun z => panel k (c.axes z)) (raw ^ 11) :=
  (((Tab.const (2 : 𝓡)).smul (h.ray_price k)).sub h.curtain_price).mono (by tfast)

end Backdrop

/-! ### Extract full scalar jets for playback

The drum stores directions supported either on time or on space.
Use multilinearity to get simultaneous directions.
-/

lemma playback_jet {c I v space} {f : FieldOn 𝓡} {A}
    (h : Tab ((playback v).box c I space) f A)
    {t x} (ht : t ∈ run v) (hx : (t, x) ∈ I ×ˢ c.U) :
    JetBound (band (pulse v) ×ˢ space) f (t, x) A := by
  let thin := ((playback v).box c I space).thin (t, x)
  have g : JetBound thin f (t, x) A := h.cjet hx (run_wide v ht)
  refine ⟨g.reg, fun vs hv => ?_⟩
  suffices ∀ us, (∀ u ∈ us, u ∈ thin) → ‖cds univ (us ++ vs) f (t, x)‖ ≤ A from
    this [] (by simp)
  induction vs with
  | nil =>
    intro us hu
    rw [List.append_nil]
    exact g.bound _ hu
  | cons w vs ih =>
    intro us hu
    obtain ⟨⟨a, b⟩, hv⟩ := List.forall_mem_cons.mp hv
    have ih' (z) (hz : z ∈ thin) : ‖cds univ (us ++ z :: vs) f (t, x)‖ ≤ A := by
      simpa using ih hv (us ++ [z]) (List.forall_mem_append.mpr
        ⟨hu, fun _ m => (List.mem_singleton.mp m) ▸ hz⟩)
    rw [show w = (w.1, 0) + (0, w.2) by ext <;> simp, g.reg.cdr.cds_add_dir]
    exact um_add (ih' _ (.inr ⟨⟨ht, a⟩, rfl⟩)) (ih' _ (.inl ⟨rfl, b⟩))

end PressureFeedback.KernelSynthesis.Lift

end

end OAI.MathematicalPhysics.NavierStokes
