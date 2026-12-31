module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MatchStatement
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Match.JetHistoriesWithRateProfile
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import Mathlib.Analysis.Calculus.Deriv.Prod


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Match

open Analysis.AsymptoticField Slot Set Filter
open scoped FastNormed FastVector FastRealJet FastCol FastVJet Topology

section Draft

/-! ## Direct jet transfer

For both directions of the two-way match, apply the time-dependent transfer
matrix on parent time. Use this only on inputs vanishing through time one,
so where we need the bound and input is nonzero, the center has norm at most
one. Then we can get the gains predicted by scaling: inverse slot ratio
for downward, inverse ratio squared for upward.

We keep not just the jet estimates (which can be very loose on higher
derivatives due to rapid rates), but also the time derivative at a
cost independent of the depth. `Speed` is a small helper to track it.
-/

variable [Scale] {s : 𝓡} {A B : ℝ}

section speed
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- A bound on the derivative. -/
structure Speed (f : 𝓡 → Y) (s : 𝓡) (A : ℝ) : Prop where
  diff : DifferentiableAt 𝓡 f s
  bound : ‖deriv f s‖ ≤ A

variable {f g : 𝓡 → Y}

namespace Speed

theorem mk' {y} (hf : HasDerivAt f y s) (h : ‖y‖ ≤ A) : Speed f s A :=
  ⟨hf.differentiableAt, hf.deriv.symm ▸ h⟩

theorem mono (hf : Speed f s A) (h : A ≤ B) : Speed f s B :=
  ⟨hf.diff, hf.bound.trans h⟩

theorem zero : Speed (fun _ => (0 : Y)) s 0 :=
  mk' (hasDerivAt_const ..) norm_zero.le

theorem add [IsUltrametricDist Y] (hf : Speed f s A) (hg : Speed g s A) :
    Speed (fun t => f t + g t) s A :=
  mk' (hf.diff.hasDerivAt.fun_add hg.diff.hasDerivAt) (um_add hf.bound hg.bound)

theorem sub [IsUltrametricDist Y] (hf : Speed f s A) (hg : Speed g s A) :
    Speed (fun t => f t - g t) s A :=
  mk' (hf.diff.hasDerivAt.fun_sub hg.diff.hasDerivAt) (um_sub hf.bound hg.bound)

theorem congr (hf : Speed f s A) (he : g =ᶠ[𝓝 s] f) : Speed g s A :=
  mk' (hf.diff.hasDerivAt.congr_of_eventuallyEq he) hf.bound

theorem comp {g : 𝓡 → 𝓡} (hf : Speed f (g s) A) (hg : Speed g s B) :
    Speed (fun t => f (g t)) s (B * A) :=
  mk' (hf.diff.hasDerivAt.scomp s hg.diff.hasDerivAt)
    ((norm_smul ..).trans_le (mul_le_mul hg.bound hf.bound (norm_nonneg _)
      ((norm_nonneg _).trans hg.bound)))

theorem prod {Z : Type} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
    {g : 𝓡 → Z} (hf : Speed f s A) (hg : Speed g s A) :
    Speed (fun t => (f t, g t)) s A :=
  mk' (hf.diff.hasDerivAt.prodMk hg.diff.hasDerivAt) (max_le hf.bound hg.bound)

theorem phi (s) : Speed phi s ‖(Nscl ^ 2)⁻¹‖ :=
  mk' (hasDerivAt_phi _) le_rfl

theorem psi (s) : Speed psi s ‖Nscl ^ 2‖ :=
  mk' (hasDerivAt_psi _) le_rfl

theorem warp [Params] (s) : Speed warp s 1 :=
  ⟨(regular_warp.regAt univ_mem).diff, deriv_warp_le s⟩

variable {Y₀ : ℕ → Type} [Model Y Y₀]

theorem jet {r} (hr : 0 < r) (hf : JetBound (steps r) f s A) : Speed f s (r * A) :=
  ⟨hf.reg.diff, deriv_of_jet hr hf⟩

theorem ap {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
    {g : Y → Z} {P} (hf : Speed f s B)
    (hg : JetBound P g (f s) A) (hp : Metric.closedBall 0 1 ⊆ P) :
    Speed (fun t => g (f t)) s (B * A) := by
  refine mk' (hg.reg.diff.hasFDerivAt.comp_hasDerivAt s hf.diff.hasDerivAt) ?_
  rw [← dirDerivWithin_univ]
  refine (hg.dirDerivWithin_of_ball_subset zero_lt_one hp _).norm.trans ?_
  rw [div_one]
  exact mul_le_mul_of_nonneg_right hf.bound hg.nonneg

variable [ModelVectorSpace Y Y₀] {S : Set 𝓡}

theorem lip (ho : S.OrdConnected) (hf : RegularOn f S) (h : ∀ s ∈ S, Speed f s A)
    {t} (hs : s ∈ S) (ht : t ∈ S) :
    ‖f s - f t‖ ≤ A * ‖s - t‖ := by
  rw [mul_comm]
  have sub := ho.uIcc_subset ht hs
  exact (hf.mono sub).ni.norm_sub_le'
    (fun _ hx => (h _ (sub hx)).diff.hasDerivAt.hasDerivWithinAt)
    (fun _ hx => (h _ (sub hx)).bound)

theorem limit (ho : S.OrdConnected) (hop : IsOpen S) (hf : RegularOn f S)
    {F : ℕ → 𝓡 → Y} (hF : ∀ n, RegularOn (F n) S) (h : ∀ n s, s ∈ S → Speed (F n) s A)
    (ht : ∀ s ∈ S, Tendsto (fun n => F n s) atTop (𝓝 (f s))) (hs : s ∈ S) :
    Speed f s A := by
  have hd := (hf.regAt (hop.mem_nhds hs)).diff
  have ha := (norm_nonneg _).trans (h 0 s hs).bound
  exact ⟨hd, hd.hasDerivAt.le_of_lip' ha (eventually_of_mem (hop.mem_nhds hs) fun t hu =>
    le_of_tendsto ((ht t hu).sub (ht s hs)).norm
      (Eventually.of_forall fun n => lip ho (hF n) (h n) hu hs))⟩

end Speed
end speed

/-- Transmission estimates through a time-dependent matrix `M`,
for the parent time functions occurring here. -/
def Transmits [Params] {d : ℕ} (M : 𝓡 → Col (VJet d) →L[𝓡] Col (VJet d)) (gain : ℝ) : Prop :=
  ∀ {f a A}, 1 ≤ a → Allowed f collar a rapid A →
  Allowed (fun t => M t (f t)) collar a rapid (gain * A) ∧
  ∀ {s B}, s ∈ collar → A ≤ 1 → scalePowerNorm 2 ≤ B → Speed f s B →
    Speed (fun t => M t (f t)) s (B * gain)

variable [Params] [FarApart] {d : ℕ}

omit [FarApart] in
theorem rapid_allow {f : 𝓡 → Col (VJet d)} {a : 𝓡}
    (hf : RegularOn f collar) (he : ∀ t ≤ a, f t = 0) (ha : 0 ≤ A)
    (hj : ∀ t ∈ collar, a < t → JetBound (steps (rapid t)) f t A) :
    Allowed f collar a rapid A := by
  refine ⟨hf, he _, fun {t} ht => ?_⟩
  rcases le_or_gt t a with h | h
  · exact jet_left_zero (hf.regAt (collar_open.mem_nhds ht)) (fun _ hu => he _ (hu.trans h)) ha
  · exact hj t ht h

theorem transmits {g : ℝ} (hg : 0 ≤ g)
    {p : 𝓡 → AsymptoticVector3} (hp : Regular p)
    (hpj : ∀ s ∈ collar, 1 ≤ s → JetBound (steps (scalePowerNorm 2)) p s 1)
    {L : AsymptoticVector3 → Col (VJet d) →L[𝓡] Col (VJet d)}
    (hL : Regular (fun z : AsymptoticVector3 × _ => L z.1 z.2))
    (hLj : ∀ x y A, ‖x‖ ≤ 1 → ‖y‖ ≤ A →
      JetBound ({v | ‖v‖ ≤ 1} ×ˢ {w | ‖w‖ ≤ A}) (fun z => L z.1 z.2) (x, y) (g * A)) :
    Transmits (fun t => L (p t)) g := by
  intro f a A ha hf
  have early t (ht : t ≤ a) : L (p t) (f t) = 0 := by rw [hf.early ht, map_zero]
  have reg : RegularOn (fun t => L (p t) (f t)) collar :=
    hL.after ((hp.mono (subset_univ _)).prod hf.reg)
  have pos : 0 < scalePowerNorm 2 := Real.exp_pos _
  constructor
  · refine rapid_allow reg early (mul_nonneg hg (hf.jet kick_mem_collar).nonneg) ?_
    intro s hs hs'
    have h := ha.trans hs'.le
    have rate : scalePowerNorm 2 ≤ rapid s :=
      le_trans (by rw [rhoS_late h]; trop []) (rhoS_le_rapid s)
    have jp := (hpj s hs h).mono_set (steps_sub pos rate)
    exact (hLj _ _ _ jp.norm (hf.norm hs)).comp (f := fun t => (p t, f t))
      (jp.map.prod (hf.jet hs).map)
  · intro s B hs hA hB hd
    rcases lt_or_ge s a with h | h
    · exact (Speed.zero.mono (mul_nonneg (pos.le.trans hB) hg)).congr
        ((gt_mem_nhds h).mono fun t ht => early t ht.le)
    have jp := hpj s hs (ha.trans h)
    have dp : Speed p s B := (Speed.jet pos jp).mono ((mul_one _).trans_le hB)
    have j := hLj _ _ _ jp.norm ((hf.norm hs).trans hA)
    rw [mul_one] at j
    exact (dp.prod hd).ap j (fun _ hv => max_le_iff.mp (mem_closedBall_zero_iff.mp hv))

omit [FarApart] in
theorem regular_center : Regular center :=
  ((RegularOn.const 1).sub RegularOn.id).smul (.const _)

theorem jet_center (hs : s ∈ collar) (hl : 1 ≤ s) :
    JetBound (steps (scalePowerNorm 2)) center s 1 := by
  have e : Slot.center = fun t => psi t • (-(Nscl ^ 2)⁻¹ • boost) := by
    funext t
    rw [Slot.center, psi, smul_smul, mul_neg, mul_inv_cancel_right₀
      (pow_ne_zero _ Nscl_pos.ne'), neg_sub]
  have j : JetBound (steps (scalePowerNorm 2)) psi s (1 : ℝ)⁻¹ :=
    (jet_psi (Real.exp_pos _) zero_lt_one (by trop [])).cjet
      ((norm_psi_le_one hs hl).trans_eq inv_one.symm)
  rw [e]
  exact (j.smul (JetBound.const _)).mono (by rw [norm_smul, norm_boost]; trop [])

section
variable [HarmColShift]

theorem transmits_up :
    Transmits (d := d) up (‖Nscl‖⁻¹ ^ 2) := by
  refine transmits (by positivity) regular_center (fun _ => jet_center)
    (VJet.regular_cup d Nscl) (fun x y A hx hy => ?_)
  simpa only [one_pow, mul_one] using
    VJet.cjet_cup (n := Nscl) (by trop []) (max_le le_rfl hx) hy

theorem transmits_down :
    Transmits (d := d) down ‖Nscl‖⁻¹ := by
  refine transmits (by positivity) ((RegularOn.const _).smul regular_center)
    (fun _ hs hl => ((JetBound.const _).smul (jet_center hs hl)).mono ?_)
    (VJet.regular_cdown d Nscl) (fun x y A hx hy => ?_)
  · trop []
  · simpa only [one_pow, mul_one] using
      VJet.cjet_cdown (n := Nscl) (by trop []) (max_le le_rfl hx) hy

end

/-! ## Tightening the readouts -/

/-- Rate of the singular readout before impulse adjustment. -/
def pitch (s : 𝓡) := if s ≤ onset then emitRate else rhoS s

theorem emit_le (h : onset ≤ s) : emitRate ≤ rhoS s :=
  le_trans (by rw [rhoS_onset]; trop []) (rhoS_mono h)

theorem pitch_le (s) : pitch s ≤ plateau := by
  unfold pitch; split
  · exact (emit_le (s := onset) le_rfl).trans (rhoS_le _)
  · exact rhoS_le _

theorem profile_pitch : Profile pitch where
  pos s := by
    unfold pitch; split
    · exact emitRate_pos
    · exact rhoS_pos _
  mono s t h := by
    by_cases ht : t ≤ onset
    · rw [pitch, pitch, ite_eq_left (h.trans ht), ite_eq_left ht]
    rw [pitch, pitch, ite_eq_right ht]; split
    · exact emit_le (le_of_not_ge ht)
    · exact rhoS_mono h
  upper := ⟨_, pitch_le⟩

variable {f : 𝓡 → Col (VJet d)}

theorem Emits.allowed (hf : Emits f) :
    Allowed f collar 0 pitch (scalePowerNorm (-0.82)) := by
  obtain ⟨a, ha⟩ := hf.before
  obtain ⟨b, hb⟩ := hf.after
  have p : Pulse collar pitch f (max a b) := by
    refine ⟨hf.reg, fun s hs => ?_⟩
    rw [pitch]; split
    · exact (ha _ ‹_›).mono (le_max_left ..)
    · exact (hb _ hs (lt_of_not_ge ‹_›)).mono (le_max_right ..)
  exact (p.tighten .collar profile_pitch (fun _ => hf.norm)).allowed (fun _ => hf.early)

theorem Emits.speed (hf : Emits f) (hs : s ∈ collar) : Speed f s (scalePowerNorm 12) :=
  (Speed.jet (profile_pitch.pos _) (hf.allowed.jet hs)).mono (by trop [pitch_le s])

variable {a : 𝓡}

theorem ChangeOK.tight (hf : ChangeOK f a A) :
    Allowed f collar a rapid A := by
  obtain ⟨b, hb⟩ := hf.jet
  have q := rapid_allow hf.reg (fun _ => hf.early) (le_max_left 0 b)
    (fun _ h h' => (hb _ h h').mono (le_max_right ..))
  exact (q.pulse.tighten .collar profile_rapid (fun _ => hf.norm)).allowed (fun _ => hf.early)

omit [FarApart] in
theorem ChangeOK.speed (hf : ChangeOK f a A) (hs : s ∈ collar) :
    Speed f s (scalePowerNorm 12) :=
  ⟨(hf.reg.regAt (collar_open.mem_nhds hs)).diff, (hf.der _ hs).trans (by trop [])⟩

omit [Params] [FarApart] in
theorem Allowed.weaken {a' S rate} (hf : Allowed f S a rate A)
    (ha : a' ≤ a) (h : A ≤ B) :
    Allowed f S a' rate B :=
  (hf.pulse.mono h).allowed fun _ ht => hf.early (ht.trans ha)

/-- Extra speed bounds for iterates. These are invariant but not
strictly so; in particular not part of the contraction box. -/
structure Trial.Calm (x : Trial d) : Prop where
  ret : ∀ ⦃s⦄, s ∈ collar → Speed (⇑x.fast.ret) s (scalePowerNorm 12)
  emit : ∀ ⦃s⦄, s ∈ collar → Speed (⇑x.fast.emit) s (scalePowerNorm 14)

omit [FarApart] in
theorem Trial.calm_zero : Calm (0 : Trial d) :=
  ⟨fun _ _ => Speed.zero.mono (Real.exp_pos _).le, fun _ _ => Speed.zero.mono (Real.exp_pos _).le⟩

variable {x : Trial d} {r : Readouts d}

omit [FarApart] in
theorem Trial.calm_limit (hx : x.OK)
    {F : ℕ → Trial d} (h : ∀ n, (F n).OK ∧ (F n).Calm) (ht : Tendsto F atTop (𝓝 x)) :
    x.Calm where
  ret _ := Speed.limit collar_ord collar_open hx.fast.ret.reg
    (fun n => (h n).1.fast.ret.reg) (fun n _ hs => (h n).2.ret hs)
    (fun s _ => ((continuous_eval_const s).tendsto _).comp ht.snd_nhds.fst_nhds)
  emit _ := Speed.limit collar_ord collar_open hx.fast.emit.reg
    (fun n => (h n).1.fast.emit.reg) (fun n _ hs => (h n).2.emit hs)
    (fun s _ => ((continuous_eval_const s).tendsto _).comp ht.snd_nhds.snd_nhds)

/-! ## The regular draft -/

/-- Correction that should match `slow.ret + fast.ret`. -/
def feed (x : Trial d) (r : Readouts d) (s) :=
  r.regular s + down (phi s) (x.fast.ret (phi s))

theorem pull_rapid (hf : Allowed f collar kick rapid A) :
    Allowed (fun t => f (phi t)) collar onset rapid A :=
  rapid_allow (hf.reg.comp (regular_phi.mono (subset_univ _)) phi_collar)
    (fun _ h => hf.early (phi_mono h)) (hf.jet kick_mem_collar).nonneg
    (fun _ hs h => (hf.jet (phi_collar hs)).comp (jet_phi_rapid h.le))

section
variable [HarmColShift]

theorem feed_allowed (hx : x.OK) (hr : r.OK) :
    Allowed (feed x r) collar onset rapid (scalePowerNorm (-2.3)) :=
  hr.regular.tight.add
    ((pull_rapid (transmits_down one_lt_kick.le hx.fast.ret).1).weaken le_rfl (by trop []))

theorem feed_speed (hx : x.OK) (hr : r.OK) (hc : x.Calm) (hs : s ∈ collar) :
    Speed (feed x r) s (scalePowerNorm 12) := by
  have h := (transmits_down one_lt_kick.le hx.fast.ret).2 (phi_collar hs)
    (by trop []) (by trop []) (hc.ret (phi_collar hs))
  exact (hr.regular.speed hs).add ((h.comp (Speed.phi s)).mono (by trop []))

end

/-! ## The singular draft -/

/-- Singular port draft before warp. -/
def draft (x : Trial d) (r : Readouts d) := preWarp r.outgoing x.sing

theorem incoming (hx : x.OK) :
    Allowed (fun t => x.sing (psi t)) collar 1 rapid emitAmp := by
  simp only [Trial.sing_psi]
  have hf := hx.slow.emit
  apply Allowed.add _ (hx.fast.emit.weaken one_lt_kick.le (by trop []))
  exact rapid_allow (hf.reg.after (regular_psi.mono (subset_univ _)))
    (fun _ h => hf.early (psi_le.mpr (h.trans_eq phi_zero.symm)))
    (Real.exp_pos _).le (fun _ _ h => (hf.jet trivial).comp (jet_psi_emit h.le))

/-- Rate needed for the singular draft. -/
abbrev swing (s) := max emitRate (rapid s)

omit [FarApart] in
theorem swing_pos (s) : 0 < swing s :=
  emitRate_pos.trans_le (le_max_left ..)

def tail (x : Trial d) (r : Readouts d) (s) :=
  r.singular s + up s (x.sing (psi s))

omit [FarApart] in
theorem split (x : Trial d) (r : Readouts d) :
    draft x r = fun s => r.emission s + tail x r s :=
  funext fun _ => add_assoc ..

variable [HarmColShift]

theorem tail_allowed (hx : x.OK) (hr : r.OK) :
    Allowed (tail x r) collar 1 rapid (scalePowerNorm (-1.7)) :=
  (hr.singular.tight.weaken one_lt_kick.le le_rfl).add
    ((transmits_up le_rfl (incoming hx)).1.weaken le_rfl (by trop []))

theorem draft_through (hx : x.OK) (hr : r.OK) (h : s ≤ onset) :
    draft x r s = r.emission s := by
  simp only [split, (tail_allowed hx hr).early (h.trans onset_lt_one.le), add_zero]

theorem draft_pulse (hx : x.OK) (hr : r.OK) :
    Pulse collar swing (draft x r) emitAmp := by
  rw [split]
  have rate (t) : pitch t ≤ swing t := by
    rw [pitch]; split
    · exact le_max_left ..
    · exact le_max_of_le_right (rhoS_le_rapid t)
  exact ((hr.emission.allowed.pulse.faster profile_pitch.pos (fun _ _ => rate _)).add
    ((tail_allowed hx hr).pulse.faster rapid_pos (fun _ _ => le_max_right ..))).mono (by trop [])

theorem draft_change (hx : x.OK) (hr : r.OK) (hs : s ∈ collar) (h : onset ≤ s) :
    ‖draft x r s - r.emission onset‖ ≤ scalePowerNorm (-1.7) := by
  rw [split, add_sub_right_comm]
  exact um_add (hr.emission.change hs h) ((tail_allowed hx hr).norm hs)

theorem draft_speed (hx : x.OK) (hr : r.OK) (hc : x.Calm) (hs : s ∈ collar) :
    Speed (draft x r) s (scalePowerNorm 12) := by
  have inc : Speed (fun t => x.sing (psi t)) s (scalePowerNorm 14) := by
    simp only [Trial.sing_psi]
    exact (((Speed.jet emitRate_pos (hx.slow.emit.jet trivial)).comp (Speed.psi s)).mono
      (by trop [])).add (hc.emit hs)
  exact ((hr.emission.speed hs).add (hr.singular.speed hs)).add
    (((transmits_up le_rfl (incoming hx)).2 hs (by trop []) (by trop []) inc).mono (by trop []))

end Draft

/-! ## Slow continuations

We carry a prefix of a draft to all times, preserving `Pulse` estimates but
with the rate after the prefix held at a prescribed upper bound for the
rates on it.
Crucially, this is by a fixed continuous linear operator (even though we only
control its action on smooth enough inputs). Thus updates preserve discs.
-/

section
variable [Scale] [Params] {d : ℕ}

/-- Prescription for carrying a slow part to all times. -/
def Carries (P : Set 𝓡) (a : 𝓡) (rate new : 𝓡 → ℝ)
    (T : Port d →L[𝓡] Port d) : Prop :=
  ∀ {f A}, Allowed f collar a rate A →
    Allowed (T (pad collar f)) univ a new A ∧ EqOn (T (pad collar f)) f P

def carry (P : Set 𝓡) (a : 𝓡) (rate new : 𝓡 → ℝ) : Port d →L[𝓡] Port d :=
  Classical.epsilon (Carries P a rate new)

theorem collar_cp : IsClopen collar := ⟨collar_closed, collar_open⟩

theorem carries {P a rate new} (hp : Cut P) (hs : P ⊆ collar)
    (ha : a ∈ P) (hn : ∀ s, 0 < new s) (eq : ∀ s ∈ P, rate s = new s)
    {b} (ub : ∀ s, new s ≤ b) (flat : ∀ s ∉ P, new s = b) :
    Carries (d := d) P a rate new (carry P a rate new) := by
  obtain ⟨L, hL⟩ := hp.extend (Y := Col (VJet d)) ((hn 0).trans_le (ub 0))
  refine Classical.epsilon_spec (p := Carries P a rate new) ⟨L, ?_⟩
  intro f A hf
  have h := hf.pad collar_cp
  obtain ⟨p, e⟩ := hL (pad collar f) collar_open hs h.reg
    (fun s ht => (h.jet (hs ht)).mono_set (by rw [eq s ht]; exact steps_sub (hn _) (ub _)))
    (fun _ ht => h.norm (hs ht))
  have e' : EqOn (L (pad collar f)) f P :=
    e.trans (fun _ ht => (hf.pulse.padded collar_cp).eq (hs ht))
  refine ⟨⟨p.reg, fun ht => (e' (hp.lower ht ha)).trans (hf.early ht), ?_⟩, e'⟩
  intro s _
  by_cases ht : s ∈ P
  · rw [← eq s ht]
    exact jet_left (p.regAt trivial) (fun _ hu => e' (hp.lower hu ht)) (hf.jet (hs ht))
  · rw [flat s ht]
    exact p.jet trivial

def dawn : Set 𝓡 := {s | Early (term s)}

omit [Params] in
theorem dawn_cut : Cut dawn := by
  refine ⟨fun k => slot (-(Time.base k * emissionTimescale)), monotone_nat_of_le_succ (fun k => ?_),
    fun _ => Early.iff.trans (exists_congr fun _ => term_le)⟩
  apply slot_mono
  refine neg_le_neg (mul_le_mul_of_nonneg_right ?_ emissionTimescale_pos.le)
  exact (le_add_of_nonneg_right (Time.base_pos _).le).trans (Time.double_base k)

-- Continuing operators for each of the slow histories.
def carryRet : Port d →L[𝓡] Port d := carry (Iic kick) onset rapid rhoS
def carryPre : Port d →L[𝓡] Port d := carry dawn onset rapid rhoPre
def carryEmit : Port d →L[𝓡] Port d := carry (Iic onset) 0 pitch (fun _ => emitRate)

section
variable [FarApart] {s : 𝓡}

theorem dawn_le (hs : s ∈ dawn) : s ≤ kick :=
  (le_of_not_ge (fun h => not_early h hs)).trans one_lt_kick.le

theorem carry_ret :
    Carries (d := d) (Iic kick) onset rapid rhoS carryRet :=
  carries (Cut.point _) (fun _ hs => collar_lower kick_mem_collar hs)
    onset_lt_kick.le rhoS_pos (fun _ => rapid_before)
    rhoS_le (fun _ hs => rhoS_late (one_lt_kick.trans (lt_of_not_ge hs)).le)

theorem carry_pre :
    Carries (d := d) dawn onset rapid rhoPre carryPre :=
  carries dawn_cut (fun _ hs => collar_lower kick_mem_collar (dawn_le hs))
    early_onset rhoPre_pos
    (fun _ hs => (rapid_before (dawn_le hs)).trans (rhoS_eq_pre hs))
    rhoPre_le (fun _ => rhoPre_else)

theorem carry_emit :
    Carries (d := d) (Iic onset) 0 pitch (fun _ => emitRate) carryEmit :=
  carries (Cut.point _) (fun _ hs => collar_lower onset_mem_collar hs)
    onset_pos.le (fun _ => emitRate_pos)
    (fun _ hs => ite_eq_left hs) (fun _ => le_rfl) (fun _ _ => rfl)

end

/-! ## Update formulas -/

def adjust (x : Trial d) (r : Readouts d) : Slow d :=
  (carryRet (pad collar (feed x r)),
   carryPre (pad collar (feed x r)),
   carryEmit (pad collar r.emission))

/-- Regular remainder. -/
def ripple (x : Trial d) (r : Readouts d) (s) :=
  feed x r s - (adjust x r).ret s

/-- Rapid remainder to add to the slow singular part, to give
exactly the new singular draft with warp. Indexed by *parent* time. -/
def splash (x : Trial d) (r : Readouts d) (s) :=
  draft x r (warp (psi s)) - (adjust x r).emit (psi s)

/-- The update. -/
def update (x : Trial d) (r : Readouts d) : Trial d :=
  (adjust x r,
   pad collar (ripple x r),
   pad collar (splash x r))

variable [FarApart] [HarmColShift] {x : Trial d} {r : Readouts d}
variable (hx : x.OK) (hr : r.OK) {s : 𝓡}

include hx hr

theorem adj_ret :
    Allowed (adjust x r).ret univ onset rhoS (scalePowerNorm (-2.3)) ∧
    EqOn (adjust x r).ret (feed x r) (Iic kick) :=
  carry_ret (feed_allowed hx hr)

theorem adj_pre :
    Allowed (adjust x r).pre univ onset rhoPre (scalePowerNorm (-2.3)) ∧
    EqOn (adjust x r).pre (feed x r) dawn :=
  carry_pre (feed_allowed hx hr)

omit hx [HarmColShift] in
theorem adj_emit (x : Trial d) :
    Allowed (adjust x r).emit univ 0 (fun _ => emitRate) (scalePowerNorm (-0.82)) ∧
    EqOn (adjust x r).emit r.emission (Iic onset) :=
  carry_emit hr.emission.allowed

theorem ripple_allowed :
    Allowed (ripple x r) collar kick rapid (scalePowerNorm (-2.3)) := by
  have h := ((adj_ret hx hr).1.pulse.restrict (subset_univ collar)).faster
    rhoS_pos (fun _ _ => rhoS_le_rapid _)
  exact (((feed_allowed hx hr).pulse.sub h).mono (max_le le_rfl le_rfl)).allowed
    (fun _ hs => sub_eq_zero.mpr ((adj_ret hx hr).2 hs).symm)

theorem ripple_speed (hc : x.Calm) (hs : s ∈ collar) :
    Speed (ripple x r) s (scalePowerNorm 12) :=
  (feed_speed hx hr hc hs).sub
    ((Speed.jet (rhoS_pos _) ((adj_ret hx hr).1.jet trivial)).mono (by trop [rhoS_le s]))

/-! ## Rapid part of emission -/

theorem splash_early (hs : s ≤ kick) : splash x r s = 0 := by
  have h : psi s ≤ onset := psi_le.mpr hs
  rw [splash, warp_through (h.trans (onset_lt_one.le.trans one_le_depth_zero)),
    draft_through hx hr h, (adj_emit hr x).2 h, sub_self]

omit hx [HarmColShift] in
theorem predicted_speed (x : Trial d) (s) :
    Speed (⇑(adjust x r).emit) s (emitRate * scalePowerNorm (-0.82)) :=
  Speed.jet emitRate_pos ((adj_emit hr x).1.jet trivial)

/-- Compare at `onset`. Here the carried part is sufficiently slow,
and from `onset` the remaining time sufficiently short, that we can
afford the desired bound on the remainder. -/
theorem splash_norm (hs : s ∈ collar) : ‖splash x r s‖ ≤ scalePowerNorm (-1.7) := by
  rcases le_total s kick with h | h
  · rw [splash_early hx hr h, norm_zero]
    exact (Real.exp_pos _).le
  have h1 := draft_change hx hr (warp_collar (psi s))
    (warp_onset.symm.trans_le (warp_mono (phi_le.mp h)))
  have h2 : ‖(adjust x r).emit (psi s) - r.emission onset‖ ≤ scalePowerNorm (-1.7) := by
    rw [← (adj_emit hr x).2 self_mem_Iic]
    refine (Speed.lip ordConnected_univ (adj_emit hr x).1.reg
      (fun _ _ => predicted_speed hr x _) trivial trivial).trans ?_
    rw [← psi_kick, psi_sub_psi]
    trop [norm_sub_kick hs h]
  exact um_trans' h1 h2

omit hx hr [HarmColShift] in
theorem swing_inner (h : onset ≤ s) :
    swing (warp s) ≤ Slot.inner s :=
  max_le ((emit_le h).trans (rhoS_le_inner _)) (rapid_warp_le _)

/-- Warping to cut one level of rates is what makes this step
possible: after onset, `swing` read at warped time costs only
`Slot.inner`, not `rapid`, so there's room for `psi` to compress. -/
theorem splash_allowed :
    Allowed (splash x r) collar kick rapid (scalePowerNorm (-1.7)) := by
  have d := draft_pulse hx hr
  have e := (adj_emit hr x).1
  have raw : Allowed (splash x r) collar kick rapid emitAmp := by
    refine rapid_allow ?_ (fun _ => splash_early hx hr) (Real.exp_pos _).le ?_
    · exact ((d.reg.comp (regular_warp.after regular_psi) (fun _ _ => warp_collar _)).sub
        (e.reg.after regular_psi)).mono (subset_univ _)
    intro s _ hs
    have j := (d.jet (warp_collar (psi s))).mono_set
      (steps_sub (swing_pos _) (swing_inner (phi_le.mp hs.le)))
    exact (((j.comp (jet_warp le_rfl)).comp (jet_psi_inner hs)).sub
      ((e.jet trivial).comp (jet_psi_emit (one_lt_kick.trans hs).le))).mono (by trop [])
  exact (raw.pulse.tighten .collar profile_rapid (fun _ => splash_norm hx hr)).allowed
    (fun _ => raw.early)

theorem splash_speed (hc : x.Calm) (s) :
    Speed (splash x r) s (scalePowerNorm 14) :=
  ((((draft_speed hx hr hc (warp_collar _)).comp (Speed.warp _)).comp
    (Speed.psi s)).mono (by trop [])).sub
    (((predicted_speed hr x _).comp (Speed.psi s)).mono (by trop []))

/-! ## Trial estimates -/

theorem ripple_padded : Padded collar (ripple x r) :=
  (ripple_allowed hx hr).pulse.padded collar_cp

theorem splash_padded : Padded collar (splash x r) :=
  (splash_allowed hx hr).pulse.padded collar_cp

abbrev shrink := ns (-0.01)

omit hx hr [Params] [FarApart] [HarmColShift] in
theorem shrink_lt : ‖shrink‖ < 1 := by trop []

open scoped Pointwise in
theorem update_small : update x r ∈ shrink • {y : Trial d | y.OK} := by
  refine ⟨shrink⁻¹ • update x r, ?_, smul_inv_smul₀ (cpowN_pos _).ne' _⟩
  refine ⟨⟨(adj_ret hx hr).1.smul (by trop []), (adj_pre hx hr).1.smul (by trop []),
    (adj_emit hr x).1.smul (by trop []), ?_⟩,
    ⟨((ripple_allowed hx hr).pad collar_cp).smul (by trop []),
    ((splash_allowed hx hr).pad collar_cp).smul (by trop []), ?_⟩⟩
  · intro s hs
    exact congrArg (shrink⁻¹ • ·)
      (((adj_pre hx hr).2 hs).trans ((adj_ret hx hr).2 (dawn_le hs)).symm)
  · intro s hs
    change shrink⁻¹ • pad collar (ripple x r) s = 0 ∧ shrink⁻¹ • pad collar (splash x r) s = 0
    rw [(ripple_padded hx hr).out hs, (splash_padded hx hr).out hs, smul_zero]
    exact ⟨rfl, rfl⟩

theorem update_calm (hc : x.Calm) : (update x r).Calm where
  ret _ hs :=
    (ripple_speed hx hr hc hs).congr (eventually_of_mem (collar_open.mem_nhds hs)
      (fun _ ht => (ripple_padded hx hr).eq ht))
  emit s hs :=
    (splash_speed hx hr hc s).congr (eventually_of_mem (collar_open.mem_nhds hs)
      (fun _ ht => (splash_padded hx hr).eq ht))

/-! ## Consequences of a fixed point -/

theorem fixed_match (hc : x.Calm) (hf : update x r = x) : x.Matches r := by
  have reg s (hs : s ∈ collar) : x.slow.ret s + x.fast.ret s = feed x r s := by
    calc
      _ = (adjust x r).ret s + pad collar (ripple x r) s :=
        congrArg (fun y => y.slow.ret s + y.fast.ret s) hf.symm
      _ = _ := by rw [(ripple_padded hx hr).eq hs, ripple, add_sub_cancel]
  refine ⟨hx, reg, ?_, (fun _ hs => (hc.ret hs).bound),
    (fun _ hs => (hc.emit hs).bound.trans (by trop []))⟩
  have sing s (hs : phi s ∈ collar) : x.sing s = draft x r (warp s) := by
    calc
      _ = (adjust x r).emit s + pad collar (splash x r) (phi s) :=
        congrArg (fun y => y.sing s) hf.symm
      _ = _ := by rw [(splash_padded hx hr).eq hs, splash, psi_phi, add_sub_cancel]
  have d := draft_pulse hx hr
  have v s (hs : s ∈ collar) := draft_speed hx hr hc hs
  refine ⟨?_, d.reg, sing, ?_, ?_, ?_, (fun s hs => (v s hs).bound), ?_⟩
  · exact ((d.reg.comp regular_warp (fun _ _ => warp_collar _)).mono (subset_univ _)).congr
      (fun _ hs => sing _ hs)
  · intro s hs
    have h : s ∈ collar := warp_through hs ▸ warp_collar s
    rw [sing s (phi_collar h), warp_through hs]
    rfl
  · intro s hs
    have h := le_mem_collar hs
    rw [sing s (phi_collar h), norm_sub_rev]
    exact (Speed.lip collar_ord d.reg v h (warp_collar _)).trans (warp_tiny hs)
  · intro s hs
    have n := (collar_open.preimage continuous_phi).mem_nhds hs
    exact ((((v _ (warp_collar _)).comp (Speed.warp s)).congr
      (eventually_of_mem n sing)).mono (one_mul _).le).bound
  · exact fun _ hs => (d.jet hs).mono_set
      (steps_sub (swing_pos _) (max_le_max (by trop []) le_rfl))

end

/-! ## Feedback contraction -/

section
variable [Scale] [Params] [FarApart] [HarmColShift] {d : ℕ} {X : Type}
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {U : Set X} {r : X × Trial d → Readouts d}

theorem Oracle.rig_update (h : Oracle U r) :
    RigOn (fun p => update p.2 (r p)) (U ×ˢ {y | y.OK}) := by
  intro f hf hm
  let x z := (f z).2
  let k z := r (f z)
  have dx : Disc x := hf.snd
  have hx z (hz : ‖z‖ < 1) : (x z).OK := (hm z hz).2
  have hk z (hz : ‖z‖ < 1) : (k z).OK := h.ok _ (hm z hz).1 _ (hx z hz)
  have de s (hs : s ∈ collar) : Disc (fun z => (k z).emission s) :=
    h.rig_emission s hs hf hm
  have dd s (hs : s ∈ collar) : Disc (fun z => draft (x z) (k z) s) :=
    ((de s hs).add (h.rig_singular s hs hf hm)).add
      (((Asymptotic.Disc.history_eval dx.fst.snd.snd _).add
        (Asymptotic.Disc.history_eval dx.snd.snd _)).map (up s))
  have df s (hs : s ∈ collar) : Disc (fun z => feed (x z) (k z) s) :=
    (h.rig_regular s hs hf hm).add ((Asymptotic.Disc.history_eval dx.snd.fst _).map _)
  have da : Disc (fun z => adjust (x z) (k z)) := by
    have w := disc_pad (fun z hz =>
      (feed_allowed (hx z hz) (hk z hz)).pulse.padded collar_cp) df
    have v := disc_pad (fun z hz => (hk z hz).emission.allowed.pulse.padded collar_cp) de
    exact (w.map carryRet).prodMk ((w.map carryPre).prodMk (v.map carryEmit))
  have dr := disc_pad (fun z hz => ripple_padded (hx z hz) (hk z hz))
    (fun s hs => (df s hs).sub (Asymptotic.Disc.history_eval da.fst s))
  have ds := disc_pad (fun z hz => splash_padded (hx z hz) (hk z hz))
    (fun _ _ => (dd _ (warp_collar _)).sub (Asymptotic.Disc.history_eval da.snd.snd _))
  exact da.prodMk (dr.prodMk ds)

public theorem exists_solution (h : Oracle U r) : ∃ f, Solution U r f := by
  let F x y := update y (r (x, y))
  have small x hx y hy := update_small hy (h.ok x hx y hy)
  obtain ⟨f, hr, hf⟩ := Trial.box.solve' F h.rig_update shrink_lt small
  refine ⟨f, ?_, hr⟩
  intro x hx
  obtain ⟨hm, he, ht⟩ := hf x hx
  have unshrink := Trial.box (d := d) |>.smul_subset shrink_lt.le
  have ok : (f x).OK := unshrink hm
  refine fixed_match ok (h.ok x hx _ ok) (Trial.calm_limit ok ?_ (ht 0 Trial.ok_zero)) he
  intro n
  induction n with
  | zero => exact ⟨Trial.ok_zero, Trial.calm_zero⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨unshrink (small x hx _ ih.1), update_calm ih.1 (h.ok x hx _ ih.1) ih.2⟩

end

end HarmonicTransfer.Match

end

end OAI.MathematicalPhysics.NavierStokes
