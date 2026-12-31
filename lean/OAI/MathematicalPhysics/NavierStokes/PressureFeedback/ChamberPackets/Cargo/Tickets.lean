module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.HighStop
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.LowStop
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.ProjectionThroughPassiveGaps
import OAI.Analysis.NormEstimates.Absorption
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix

/-!
# Sampling the law

For momentum and launch bills, we need estimates through **all angles**,
knowing only the estimate at phase, i.e., in the physical section.
We use analyticity horizontally and in angle, through the primitive
expressions (including damping even without axial regularity!).

* For the resulting signals on the active labels, the sup norm on
  section zero dominates on all sections: `Audible.listen`.
* `Sleeve.visit`: for low-mode pricing, given the estimates in
  section zero, we now have the input for the prefix and leaf estimates.
* `Solo.rest_audible`: allows the same transfer for high modes.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters Tropical
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Cargo

open Analysis.AsymptoticField Set Filter
open Relay hiding Ang probe
open scoped FastCol Matrix Matrix.Norms.Elementwise
open MovingDomain
open scoped DiffRules MatRules

variable [Scale]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

/-! ## Lacunary phases and listening directions -/

section

/-- Integer turns. -/
def roundTrip (k : Relay.Ang) := ∀ i, k i ∈ cInt

variable [p : Params]

abbrev tap := (fee 701)⁻¹

omit [Scale] in
lemma tap_lt : tap < 1 := by
  exact inv_lt_one_of_one_lt₀ (Real.exp_zero.symm.trans_lt (Real.exp_lt_exp.mpr (p.B_pos _)))

/-- Tune all angles with a single parameter multiplying
the loud slopes. The separation means each new adjustment costs little
through previous angles. -/
lemma tune_in (a d : Relay.Ang) (l : ∀ i, fee 701 ≤ ‖a i‖)
    (gap : ∀ i j, i < j → ‖a i‖ * Real.exp (Deck.angleRate i) * fee 701 ≤ ‖a j‖)
    (n : ℕ) (hn : n ≤ 19) :
    ∃ t : 𝓡, ‖t‖ ≤ tap ∧ ∀ i : Relay.Index, i.val < n →
      ∃ k ∈ cInt, ‖d i + t * a i - k‖ ≤ tap * Real.exp (-Deck.angleRate i) := by
  induction n with
  | zero => exact ⟨0, by trop, fun _ hi => ((Nat.not_lt_zero _) hi).elim⟩
  | succ n ih =>
    obtain ⟨t, ct, q⟩ := ih (Nat.le_of_succ_le hn)
    let j : Relay.Index := ⟨n, hn⟩
    let σ := d j + t * a j
    let m := cfloor σ
    have small : ‖σ - m‖ ≤ 1 := col_unit_le (Ico_subset_Icc_self (sub_cfloor_mem σ))
    have pos : 0 < ‖a j‖ := (Real.exp_pos _).trans_le (l j)
    let u := (σ - m) / a j
    have cost : ‖u‖ ≤ ‖a j‖⁻¹ := by
      unfold u
      trop [pos, small]
    refine ⟨t - u, by trop [ct, l j, cost], fun i hi => ?_⟩

    rcases lt_or_eq_of_le (show i ≤ j from Nat.le_of_lt_succ hi) with lt | rfl
    · obtain ⟨k, r, b⟩ := q i lt
      refine ⟨k, r, ?_⟩
      rw [sub_mul, ← add_sub_assoc, sub_right_comm]
      trop [gap i j lt, pos, b, cost]
    · refine ⟨m, cfloor_mem _, ?_⟩
      unfold u
      rw [sub_mul, div_mul_cancel₀ _ (norm_pos_iff.mp pos), ← add_sub_assoc,
        show d _ + t * a _ = σ from rfl, sub_sub_cancel, sub_self]
      trop

/-- A small step coefficient. -/
def click : 𝓡 := cpowN (-p.B 701)

lemma click_norm : ‖click‖ = tap := (norm_cpowN _).trans (Real.exp_neg _)

/-- Taking a small step from any angle to hit the section. -/
lemma LoudAt.offset {φ : AsymptoticVector3 → Relay.Ang} {x} (g : LoudAt φ x) (θ) :
    ∃ h ∈ hops, ∃ k, roundTrip k ∧
      φ (x + click • h.1) = θ + click • h.2 + k := by
  obtain ⟨v, a, d, sweep, l, gap⟩ := g
  obtain ⟨t, c, b⟩ := tune_in a (φ x - θ) l gap 19 le_rfl
  choose k r w using fun i => b i i.isLt

  refine ⟨(click⁻¹ • (t • v), click⁻¹ • (φ x - θ + t • a - k)), ?_, k, r, ?_⟩
  · obtain ⟨z, wv, _⟩ := d
    dsimp at z wv
    refine ⟨by simp [z], ?_, fun i => ?_⟩
    · dsimp
      trop [wv, c, click_norm]
    · dsimp only
      rw [Pi.smul_apply, norm_smul, norm_inv, click_norm]
      exact (inv_mul_le_iff₀ (by trop)).mpr (w i)
  · dsimp
    have n : (click : 𝓡) ≠ 0 := (cpowN_pos _).ne'
    rw [smul_inv_smul₀ n, smul_inv_smul₀ n, sweep t (c.trans tap_lt.le)]
    abel

end

/-! ## Sampling a primitive equation -/

variable [param : Params] {s : Scene}

section

/-- Essential audibility information, here on a slice of active labels.
Works for symbols but also for primitive expressions without smoothness
claims on axial dependence. -/
structure Signal (s : Scene) (f : XA → Y) (C : ℝ) : Prop where
  disc : DiscMap 𝓡 (s.active ×ˢ univ) hops f C
  period : ∀ x ∈ s.active, ∀ k, roundTrip k → Function.Periodic (fun θ => f (x, θ)) k
  quiet : ∀ x ∈ s.active \ s.g.lanes, ∀ θ η, f (x, θ) = f (x, η)

/-- Signal at some cost. -/
def Audible (s : Scene) (f : XA → AsymptoticVector3) := ∃ C, Signal s f C

variable {C D : ℝ} {f g : XA → AsymptoticVector3}

namespace Signal

lemma sub (a : Signal s f C) (b : Signal s g D) :
    Signal s (fun z => f z - g z) (max C D) where
  disc _ hx _ hv := (a.disc hx hv).sub (b.disc hx hv)
  period x hx k hk := (a.period x hx k hk).sub (b.period x hx k hk)
  quiet x hx θ η := congrArg₂ _ (a.quiet x hx θ η) (b.quiet x hx θ η)

lemma cap_fst (r : Room s.active) {u v : XA} (hu : u.1 ∈ s.active) (hv : v ∈ hops)
    {t : 𝓡} (l : ‖t‖ < 1) :
    (u + t • v).1 ∈ s.active :=
  r.2 _ hu _ (hops_fst (hops_smul hv l.le))

/-- Critical closure through the primitive. -/
lemma integral {f : XA → 𝓡 → AsymptoticVector3} {a b : 𝓡}
    (r : Room s.active)
    (g : ∀ u ∈ uIcc a b, Signal s (fun z => f z u) C)
    (h : ∀ z, z.1 ∈ s.active → NearlyInternalOn (f z) (uIcc a b)) :
    Signal s (fun z => intervalIntegral a b (f z)) (‖b - a‖ * C) where
  disc z hz v hv :=
    BDisc.ci (f := fun t => f (z + t • v)) (fun u hu => (g u hu).disc hz hv)
      (fun _ lt => h _ (cap_fst r hz.1 hv lt))
  period x hx k hk θ := intervalIntegral_congr (fun u hu => (g u hu).period x hx k hk θ)
  quiet x hx θ η := intervalIntegral_congr (fun u hu => (g u hu).quiet x hx θ η)

lemma bound (a : Signal s f C) :
    ∀ u, u.1 ∈ s.active → ‖f u‖ ≤ C :=
  fun u h => by
    simpa using (a.disc (x := u) ⟨h, trivial⟩ hops_zero).norm_zero_le

lemma shrink (a : Signal s f C) (r : Room s.active)
    (h : ∀ u, u.1 ∈ s.active → ‖f u‖ ≤ D) : Signal s f D :=
  { a with
    disc := fun _ huz _ hv =>
      ⟨(a.disc huz hv).tate, fun lt => h _ (cap_fst r huz.1 hv lt)⟩ }

lemma damp (a : Signal s f C) (d : AsymptoticVector3 → 𝓡)
    (axial : ∀ x y, x 2 = y 2 → d x = d y)
    (le : ∀ x ∈ s.active, ‖d x‖ ≤ 1) :
    Signal s (fun z => d z.1 • f z) C where
  disc x hx v hv := by
    have m := a.disc hx hv
    refine (((m.const_smul (d x.1)).weaken (mul_le_of_le_one_left m.nonneg (le _ hx.1))).congr ?_)
    intro t _
    dsimp only
    rw [axial (x + t • v).1 x.1 (by simp [hv.1])]
  period x hx k hk θ := congrArg (d x • ·) (a.period x hx k hk θ)
  quiet x hx θ η := congrArg (d x • ·) (a.quiet x hx θ η)

/-- Pay at phase plus step cost, small compared to the current bill. -/
lemma improve (a : Signal s f C)
    (g : Stagecraft s)
    (hear : ∀ x ∈ s.active, ‖f (x, s.g.phase x)‖ ≤ D)
    {x} (hx : x ∈ s.active) (θ) :
    ‖f (x, θ)‖ ≤ max D (tap * C) := by
  by_cases l : x ∈ s.g.lanes
  · obtain ⟨v, hv, k, hk, e⟩ := (g.loud x ⟨hx, l⟩).offset θ
    have lt := click_norm.trans_lt tap_lt
    have p := (a.disc (x := (x, θ)) ⟨hx, trivial⟩ hv).norm_sub_le
      (x := 0) (by simp) lt
    rw [zero_smul, add_zero, zero_sub, norm_neg, click_norm] at p

    have y : x + click • v.1 ∈ s.active := cap_fst g.active (u := (x, θ)) hx hv lt
    have h := hear _ y
    rw [e] at h
    have eq : f (x + click • v.1, θ + click • v.2 + k) = f ((x, θ) + click • v) :=
      a.period _ y k hk (θ + click • v.2)
    rw [eq] at h
    rw [← sub_add_cancel (f (x, θ)) (f ((x, θ) + click • v)), max_comm]
    exact um_add' p h
  · rw [a.quiet x ⟨hx, l⟩ θ (s.g.phase x)]
    exact (hear x hx).trans (le_max_left ..)

end Signal

lemma Audible.sub (a : Audible s f) (b : Audible s g) :
    Audible s (fun z => f z - g z) :=
  let ⟨_, a⟩ := a
  let ⟨_, b⟩ := b
  ⟨_, a.sub b⟩

/-- Absorb step cost. Hence no loss from sampling. -/
lemma Audible.listen (a : Audible s f) (stage : Stagecraft s)
    (h : ∀ x ∈ s.active, ‖f (x, s.g.phase x)‖ ≤ D)
    {x} (hx : x ∈ s.active) (θ) :
    ‖f (x, θ)‖ ≤ D := by
  obtain ⟨_, b⟩ := a
  have test : AbsorptionTest (fun c => ∀ z, z.1 ∈ s.active → ‖f z‖ ≤ c) := .boundsOn _ _
  exact test.absorb_max ((norm_nonneg _).trans (h x hx)) tap_lt ⟨_, b.bound⟩
    (fun _ _ g _ hz => (b.shrink stage.active g).improve stage h hz _) _ hx

end

/-! ## Audibility of terms in the momentum equation -/

variable {t : 𝓡} {k : PacketField}

section

variable {p : Placement} {T : Set 𝓡}

/-- Signal information through the time interval. -/
def Salvo (s : Scene) (T : Set 𝓡) (v : Pt → Y) : Prop :=
  ∃ C, ∀ t ∈ T, Signal s (MovingDomain.freeze v t) C

variable {w : Watch} {v : Pt → Y}

lemma Salvo.of_jet (r : Room s.active)
    (m : RegularOn v (T ×ˢ (s.active ×ˢ univ)))
    (j : ∃ C, ∀ t ∈ T, ∀ x ∈ s.active, ∀ θ, JetBound hops (MovingDomain.freeze v t) (x, θ) C)
    (p : ∀ t ∈ T, ∀ x ∈ s.active, ∀ θ i,
      v (t, x, θ + Pi.single i 1) = v (t, x, θ))
    (q : ∀ t ∈ T, ∀ x ∈ s.active \ s.g.lanes, ∀ θ η, v (t, x, θ) = v (t, x, η)) :
    Salvo s T v := by
  obtain ⟨C, j⟩ := j
  refine ⟨C, fun t ht => ?_⟩
  have u : RegularOn (MovingDomain.freeze v t) (s.active ×ˢ univ) := m.holdLeft ht
  refine ⟨fun _ hx _ hv => BDisc.of_cjet_line (r.1.prod isOpen_univ) u
    (fun _ hz => j t ht _ hz.1 _) hv
    (fun _ lt => ⟨Signal.cap_fst r hx.1 hv lt, trivial⟩), ?_, q t ht⟩
  intro x hx _ hk
  exact periodic_cInt_pi_one (u.holdLeft hx).ni (fun i θ => p t ht x hx θ i) hk

lemma Shawl.salvo (f : Shawl (s.on w) v) (g : Stagecraft s) (i : T ⊆ w.span) :
    Salvo s T v :=
  let ⟨b, h⟩ := f.mild
  .of_jet g.active
    (h.reg.mono (fun _ hz => ⟨w.span_subset_sea b (i hz.1), g.inner hz.2.1, trivial⟩))
    (f.jet.imp (fun _ j _ ht _ hx => j _ (i ht) _ (g.inner hx)))
    (fun _ ht _ hx => f.periodic _ (i ht) _ (g.inner hx))
    (fun _ ht _ hx => f.quiet _ (i ht) _ ⟨g.inner hx.1, hx.2⟩)

lemma Invitation.Readable.salvo {k} (a : Readable s T k) (h : House s)
    (i : T ⊆ s.rough.span) : Salvo s T (pull s.actual k) :=
  .of_jet h.active a.reg a.jet
    (fun t ht _ hx _ _ => congrArg (MovingDomain.freeze k t)
      (h.rig.Y.periodic t (i ht) _ (h.inner hx) _ _))
    (fun t ht _ hx _ _ =>
      congrArg (MovingDomain.freeze k t) (h.rig.Y.quiet t (i ht) _ ⟨h.inner hx.1, hx.2⟩ _ _))

namespace Salvo

lemma audible (a : Salvo s T k) (ht : t ∈ T) : Audible s (MovingDomain.freeze k t) :=
  let ⟨_, j⟩ := a
  ⟨_, j t ht⟩

lemma add {l} (a : Salvo s T k) (b : Salvo s T l) : Salvo s T (k + l) := by
  obtain ⟨C, j⟩ := a
  obtain ⟨D, n⟩ := b
  refine ⟨max C D, fun t ht => ?_⟩
  have f := j t ht
  have g := n t ht
  exact ⟨fun _ hx _ hv => (f.disc hx hv).add (g.disc hx hv),
    fun x hx w hw => (f.period x hx w hw).add (g.period x hx w hw),
    fun x hx θ η => congrArg₂ (· + ·) (f.quiet x hx θ η) (g.quiet x hx θ η)⟩

/-- Signals through the velocity-to-rate coupling. -/
lemma turn_field (a : Salvo s w.span k) (r : Rig s p w) :
    Salvo s w.span (fun z => turn p z (k z)) := by
  obtain ⟨C, ksig⟩ := a
  obtain ⟨_, F⟩ := r.F.salvo r.toStagecraft subset_rfl
  obtain ⟨_, E⟩ := r.η.salvo r.toStagecraft subset_rfl
  refine ⟨fee 878 ^ 3 * C, fun t ht => ?_⟩
  have a := ksig t ht
  have b := F t ht
  have d := E t ht
  refine ⟨fun x hx v hv => ?_, ?_, ?_⟩
  · have y z hz := Signal.cap_fst r.active (u := x) hx.1 hv (t := z) hz
    have det (z) (hz : ‖z‖ < 1) : ‖(MovingDomain.freeze p.F t (x + z • v)).det‖ = 1 :=
      (r.float ht).det _ (r.inner (y z hz)) _
    have f := a.disc hx hv
    -- Disc inverse because determinant has constant norm onto the disc.
    have j := (b.disc hx hv).disc.matInv_of_norm_le
      (fun z hz => (det z hz).le.trans (det 0 (by simp)).ge)
    refine ((j.mulVec f.disc).cross (d.disc hx hv).disc).bdisc ?_
    intro z hz
    exact (r.turn_le ht (y z hz) _ _).trans
      (mul_le_mul_of_nonneg_left (f.norm_le hz) (by trop))
  · intro x hx w hw θ
    exact congrArg₂ (crossProduct · ·)
      (congrArg₂ (fun M v => M⁻¹ *ᵥ v) (b.period x hx w hw θ) (a.period x hx w hw θ))
      (d.period x hx w hw θ)
  · intro x hx θ η
    exact congrArg₂ (crossProduct · ·)
      (congrArg₂ (fun M v => M⁻¹ *ᵥ v) (b.quiet x hx θ η) (a.quiet x hx θ η))
      (d.quiet x hx θ η)

lemma reach_audible (a : Salvo s w.span k) (r : Rig s p w)
    (n : Line s k w.span) {b} (hb : b ∈ w.span) (ht : t ∈ w.span) :
    Audible s (fun z => reach p k b t z.1 z.2) := by
  obtain ⟨_, g⟩ := a.turn_field r
  exact ⟨_, .integral r.active (fun u hu => g u (uIcc_subset_Icc hb ht hu))
    (fun _ hz => n.shaft_ni r hb ht hz _)⟩

lemma poured (a : Salvo s w.span k) (r : Rig s p w)
    (n : Line s k w.span)
    {D} (h : Mellow s D w) (axial : ∀ x y, x 2 = y 2 → D x = D y)
    (ht : t ∈ w.span) :
    Audible s (fun z => intervalIntegral w.start t (pour p D k t z.1 z.2)) := by
  obtain ⟨C, g⟩ := a.turn_field r
  refine ⟨_, Signal.integral (C := C) r.active ?_ ?_⟩ <;> rw [uIcc_of_le ht.1]
  · exact fun u hu => (g u ⟨hu.1, hu.2.trans ht.2⟩).damp _ (fun x y e => by rw [axial x y e])
      (fun _ hx => h.bound _ ht _ hx _ hu)
  · exact fun _ hz => n.pour_ni r h ht hz _

end Salvo

end

/-! ## Sampling the law -/

/-- Charge at physical section. -/
def ReadLaw (s : Scene) (k : PacketField) (w : Stream) (a t : 𝓡) (e : ℝ) : Prop :=
  ∀ x ∈ s.active,
    ‖scar s.actual k (song s s.actual k w) a t x (s.g.phase x)‖ ≤ e

variable {i : Invitation} {e : ℝ}

namespace Sleeve

variable {x : AsymptoticVector3}
variable (f : Sleeve s k)
include f

lemma letter_loud (ht : t ∈ s.rough.span) : Audible s (MovingDomain.freeze k t) :=
  (f.letter.salvo f.toStagecraft subset_rfl).audible ht

lemma here : s.enter ∈ s.rough.span := ⟨le_rfl, f.rough.long.le⟩

lemma launch (g : ∀ x ∈ s.active, ‖k (s.enter, x, s.g.phase x)‖ ≤ e) :
    Launch s k e :=
  fun _ hx => (f.letter_loud f.here).listen f.toStagecraft g hx

lemma compare {t l w} (a : Invitation.Role s t l w) (ht : s.enter ≤ t)
    (g : ∀ x ∈ s.active, ‖k (s.enter, x, s.g.phase x) - l (s.enter, x, s.g.phase x)‖ ≤ e) :
    Launch s (k - l) e := by
  obtain ⟨_, _, b, _⟩ := a.reg
  let r : Watch := ⟨s.enter, t⟩
  have h : Shawl (s.on r) l := .of_symbol b
  have j := (h.salvo f.toStagecraft subset_rfl).audible
    (show s.enter ∈ r.span from ⟨le_rfl, ht⟩)
  exact fun _ hx => ((f.letter_loud f.here).sub j).listen f.toStagecraft g hx

/-- Upgrade primitive charge from section zero. -/
lemma law [NearlyInternal.ColKernelTheory] (h : House s)
    {r : Watch} (sub : r.span ⊆ s.rough.span)
    {w b} (g : Invitation.Readable s r.span w)
    (hb : b ∈ r.span) (ht : t ∈ r.span) (l : ReadLaw s k w b t e)
    (hx : x ∈ s.active) (θ) :
    ‖scar s.actual k (song s s.actual k w) b t x θ‖ ≤ e := by
  have v := ((f.voice.salvo f.toStagecraft sub).add (g.salvo h sub)).reach_audible
    (h.rig.mono sub) ((f.line.mono sub).add g.line) hb ht
  exact (((f.letter_loud (sub ht)).sub v).sub (f.letter_loud (sub hb))).listen f.toStagecraft l hx θ

/-- Recover active charges and tail regularity. -/
lemma visit [NearlyInternal.ColKernelTheory] [Separated param] (h : House s) (v : i.Valid s)
    (front : ∀ t ∈ s.warm.span, ReadLaw s k i.front s.enter t e)
    (aft : ∀ t ∈ s.aft, ReadLaw s k i.back s.pivot t e) :
    Visit s k i.front i.back e where
  toSurf := f.surf h
  early_bill t ht _ hx := f.law h f.warm_rough (v.front_read h)
    ⟨le_rfl, f.warm.long.le⟩ ht (front t ht) hx
  runs t ht _ hx := f.law h f.tail_rough (v.back_read h)
    ⟨f.meet.le, f.stop⟩ (f.aft_tail ht) (aft t ht) hx

end Sleeve

/-- High-mode damped residual as a signal. -/
lemma Solo.rest_audible [NearlyInternal.ColKernelTheory] {m} (f : Solo s m k)
    {D} (g : Mellow s D s.rough) (axial : ∀ x y, x 2 = y 2 → D x = D y)
    (ht : t ∈ s.rough.span) :
    Audible s (fun z => rest s s.muted D k (selfVel s s.muted k) t z.1 z.2) :=
  have l : Shawl (s.on s.rough) k := f.letter
  have v : Shawl (s.on s.rough) _ := f.voice
  ((l.salvo f.toStagecraft subset_rfl).audible ht).sub
    ((v.salvo f.toStagecraft subset_rfl).poured f.toRig f.line g axial ht)

end PressureFeedback.ChamberPackets.Cargo

end

end OAI.MathematicalPhysics.NavierStokes
