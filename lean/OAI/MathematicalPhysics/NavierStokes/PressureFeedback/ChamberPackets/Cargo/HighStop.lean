module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Modes.RealProbeHarmonics
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Vessel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Glint
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RRCost
import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
import OAI.Analysis.AsymptoticField.VectorIdentities

/-!
# High-mode (discounted) coercivity mechanism

To feed a high-mode momentum into RR (`High`), we have a placement
issue and a time issue:

* The mode is in the muted placement, but RR tests in the virtual one.
  Use purity and quietness to find a supported solenoidal/curl-free
  pair on labels from momentum and velocity. Keep the **same pair**
  when switching placements; we needn't push fields through gaps.
* RR tests on the virtual time interval. Use a rising cut-on to splice
  zero to our pair, on the overlap between the rough warm-up and the
  time tail where placements are comparable.

The result (`Solo.mono_pair`) is a test on the virtual deck. We still
need to price its defect. For this we assume a tiny residue in the
rough covector law (with discount; `Spotlight`). So the splice itself
only affects a part of the solution we can bound to tiny cost by
the warm-prefix estimate. On the tail and on active labels we compare
the defect of the test with that rough residue, paying also for the
determinant error and for changing placement (`Spotlight.first`,
`Spotlight.second`). This allows us to invoke RR to bound the whole
solution.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral Tropical
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Cargo

open Analysis.AsymptoticField Set Filter
open Relay hiding Ang probe
open scoped FastCol Matrix Matrix.Norms.Elementwise
open MovingDomain
open scoped DiffRules MatRules

variable [Scale]
variable {s : Scene} {m : 𝓡} {t : 𝓡} {k : PacketField}

/-! ## Pure harmonics at a muted placement -/

section

open Modes (quarterWave turnQuarter)

/-- Single probe frequency (real form). -/
def Tune (m : 𝓡) (f : 𝓡 → AsymptoticVector3) : Prop :=
  ∀ ξ, f ξ = cre (cchar 1 m ξ) • f 0 + cim (cchar 1 m ξ) • f (quarterWave m)

variable {f g : 𝓡 → AsymptoticVector3}

namespace Tune

lemma zero : Tune m (fun _ => (0 : AsymptoticVector3)) := by intro ξ; simp

lemma congr (h : Tune m f) (e : ∀ ξ, g ξ = f ξ) : Tune m g :=
  (funext e).symm ▸ h

lemma sub (h : Tune m f) (k : Tune m g) : Tune m (fun ξ => f ξ - g ξ) := by
  intro ξ
  dsimp only
  rw [h ξ, k ξ, smul_sub, smul_sub]
  abel

lemma scale (h : Tune m f) (c : 𝓡) : Tune m (fun ξ => c • f ξ) := by
  intro ξ
  dsimp only
  rw [h ξ, smul_add, smul_comm c, smul_comm c]

lemma matrix (h : Tune m f) (A : AsymptoticMatrix3) : Tune m (fun ξ => A *ᵥ f ξ) := by
  intro ξ
  dsimp only
  rw [h ξ, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

lemma pure (h : Tune m f) (i) : pureMode m (fun ξ => f ξ i) := by
  refine ⟨(f 0 i : 𝓒) - f (quarterWave m) i * cI, fun ξ => ?_⟩
  dsimp only
  rw [h ξ]
  simp [cre_mul, cim_mul, mul_comm]

lemma trivial (h : Tune m f) (hm : m ≠ 0) {x} (hx : ∀ ξ, f ξ = x) : x = 0 := by
  let b := quarterWave m + quarterWave m
  have e : cchar 1 m b = -1 := by simp [b, cchar_add, turnQuarter hm]
  have a := h b
  simp [hx, e] at a
  exact neg_eq_self.mp a.symm

end Tune

/-- The harmonic property of a packet, at a fixed time. -/
def Tuned (s : Scene) (m : 𝓡) (k : PacketField) (t : 𝓡) : Prop :=
  ∀ x ∈ s.g.W, ∀ θ, Tune m (Deck.cycle k (t, x, θ))

lemma Tuned.cut (h : Tuned s m k t) (β) {x} (hx : x ∈ s.g.W) :
    Tune m (fun ξ => cutAt s t (β + ping ξ) k x) := by
  simp only [cutAt, address, ← add_assoc]
  exact h x hx (s.g.phase x + β)

variable [Params]

lemma Tuned.slice_tune (h : House s) (ht : t ∈ s.rough.span)
    (g : Still s s.muted k t) (u : Tuned s m k t) (β) (y) :
    Tune m (fun ξ => slice s s.muted k t (β + ping ξ) y) := by
  have flat ξ x (hx : x ∈ s.g.W) :
      cutAt s t (β + ping ξ) s.muted.Y x = cutAt s t β s.muted.Y x ∧
      cutAt s t (β + ping ξ) s.muted.F x = cutAt s t β s.muted.F x := by
    simp only [cutAt, address, ← add_assoc]
    obtain ⟨a, b, _⟩ := h.muted_flat ht hx (s.g.phase x + β) ξ
    exact ⟨a, b⟩
  by_cases hy : y ∈ cutAt s t β s.muted.Y '' s.g.W
  · obtain ⟨x, hx, rfl⟩ := hy
    refine ((u.cut β hx).matrix (cutAt s t β s.muted.F x)⁻¹ᵀ).congr fun ξ => ?_
    rw [← (flat ξ x hx).1, g.at_slice _ _ hx, ← (flat ξ x hx).2]
  · refine Tune.zero.congr fun ξ => ?_
    apply MovingDomain.put_off
    change y ∉ cutAt s t (β + ping ξ) s.muted.Y '' s.g.W
    rwa [EqOn.image_eq (fun x hx => (flat ξ x hx).1)]

variable [NearlyInternal.ColKernelTheory]

omit [Params] in
lemma tune_projection {w : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (rw : ∀ ξ, Regular (w ξ))
    (bw : ∀ ξ, BoundedSupport (w ξ))
    (h : ∀ x, Tune m (fun ξ => w ξ x)) (x) :
    Tune m (fun ξ => NearlyInternal.cLeray (w ξ) x) := by
  intro ξ
  let a := cre (cchar 1 m ξ)
  let b := cim (cchar 1 m ξ)
  have r (c : 𝓡) y : Regular (c • w y) := (RegularOn.const c).smul (rw y)
  have d (c : 𝓡) y : BoundedSupport (c • w y) :=
    (bw y).smul_left (fun _ => c)
  have e : w ξ = a • w 0 + b • w (quarterWave m) := funext fun x => h x ξ
  dsimp only
  rw [e, NearlyInternal.cLeray_op.add (r _ _) (r _ _) (d _ _) (d _ _),
    NearlyInternal.cLeray_op.smul _ (rw _) (bw _), NearlyInternal.cLeray_op.smul _ (rw _) (bw _)]
  rfl

/-- Purity is preserved: placement is probe-flat and projection linear. -/
lemma Tuned.velocity (u : Tuned s m k t) (h : House s) (ht : t ∈ s.rough.span)
    (g : Still s s.muted k t) :
    Tuned s m (selfVel s s.muted k) t := by
  intro x hx θ
  let β := θ - s.g.phase x
  refine (tune_projection (w := fun ξ => slice s s.muted k t (β + ping ξ))
    (fun _ => g.slice_regular _) (fun _ => g.bounded _)
    (u.slice_tune h ht g β) (s.muted.Y (t, x, θ))).congr ?_
  intro ξ
  change selfVel _ _ _ (t, x, θ + ping ξ) = _
  rw [vel_at, (h.muted_flat ht hx θ ξ).1, add_sub_right_comm]

end

/-! ## A pure probe packet aboard the muted rig -/

variable [param : Params] {x : AsymptoticVector3}

/-- Piola velocity on the muted labels. -/
def tenor (s : Scene) (k : PacketField) :=
  helm s.muted (selfVel s s.muted k)

/-- Curl-free remainder. -/
def bass (s : Scene) (k : PacketField) :=
  boom s.muted k (selfVel s s.muted k)

/-- High-mode momentum in the rough phase. -/
structure Solo (s : Scene) (m : 𝓡) (k : PacketField) : Prop
    extends Print s s.muted k where
  freq : m ≠ 0
  tune : ∀ t ∈ s.rough.span, Tuned s m k t

namespace Solo

variable [NearlyInternal.ColKernelTheory]
variable (g : Solo s m k) (h : House s) (ht : t ∈ s.rough.span)
include g h ht

lemma tune_v : Tuned s m (selfVel s s.muted k) t :=
  (g.tune t ht).velocity h ht (g.still ht)

lemma tune_a : Tuned s m (tenor s k) t := by
  intro x hx θ
  refine ((g.tune_v h ht x hx θ).matrix (s.muted.F (t, x, θ)).adjugate).congr fun ξ => ?_
  dsimp only [Deck.cycle, tenor, helm]
  rw [(h.muted_flat ht hx θ ξ).2.1]

lemma tune_b : Tuned s m (bass s k) t := by
  intro x hx θ
  refine ((g.tune t ht x hx θ).sub
    ((g.tune_v h ht x hx θ).matrix (s.muted.F (t, x, θ))ᵀ)).congr fun ξ => ?_
  dsimp only [Deck.cycle, bass, boom]
  rw [(h.muted_flat ht hx θ ξ).2.1]

/-- A nonzero pure mode quiet off active lanes yields both parts
supported even on labels. -/
lemma outside (hx : x ∈ s.g.W)
    (o : x ∉ s.active ∨ x ∉ s.g.lanes) (θ) :
    tenor s k (t, x, θ) = 0 ∧ bass s k (t, x, θ) = 0 := by
  have kv : k (t, x, θ) = 0 ∧ selfVel s s.muted k (t, x, θ) = 0 := by
    rcases o with a | b
    · exact ⟨(g.still ht).onboard _ ⟨hx, a⟩ _,
        (g.tune_v h ht x hx θ).trivial g.freq (fun _ => g.quiet t ht x ⟨hx, a⟩ _ θ)⟩
    · exact ⟨(g.tune t ht x hx θ).trivial g.freq (fun _ => g.letter.quiet t ht x ⟨hx, b⟩ _ θ),
        (g.tune_v h ht x hx θ).trivial g.freq (fun _ => g.voice.quiet t ht x ⟨hx, b⟩ _ θ)⟩
  simp [tenor, bass, helm, boom, kv]

omit ht

omit h in
lemma cleave (ht : t ∈ s.deck.span) (β) :
    Cleave s.g.W (cutAt s t β (tack (rise s) (tenor s k)))
      (cutAt s t β (tack (rise s) (bass s k))) := by
  by_cases z : rise s t = 0
  · unfold cutAt tack
    simp only [address, z, zero_smul]
    exact ⟨.const 0, .const 0, fun _ _ => cdiv_const .., fun _ _ => ccurl_const ..⟩
  have j := g.still (g.tail_rough (g.rising.support t ht z))
  refine ((j.smul (rise s t)).split_self β).congr g.isOpen ?_ ?_
  · intro x _
    dsimp only [cutAt, address, tack, tenor, helm]
    rw [j.vel_smul, Matrix.mulVec_smul]
  · intro x _
    dsimp only [cutAt, address, tack, bass, boom]
    rw [j.vel_smul, Matrix.mulVec_smul, smul_sub, Pi.smul_apply]

omit h [NearlyInternal.ColKernelTheory] in
private lemma mode (u : PacketField) (a : Shawl s.showtime u)
    (b : ∀ t ∈ s.rough.span, Tuned s m u t)
    (c : ∀ t ∈ s.rough.span, ∀ x ∈ s.g.W \ s.g.lanes, ∀ θ, u (t, x, θ) = 0) :
    ∀ᶠ d in atTop, s.g.Mode d m (tack (rise s) u) := by
  have e : Shawl s.g (tack (rise s) u) :=
    g.rising.shawl g.toStagecraft (a.watch g.tail_rough)
  filter_upwards [e.symbol g.deck] with d f
  refine ⟨f.weft, ?_, ?_⟩
  · rintro ⟨t, x, θ⟩ ⟨ht, hx, _⟩ i
    apply Tune.pure
    by_cases z : rise s t = 0
    · exact Tune.zero.congr (fun ξ => by simp [Deck.cycle, tack, z])
    exact (b _ (g.tail_rough (g.rising.support t ht z)) x hx θ).scale (rise s t)
  · rintro ⟨t, x, θ⟩ ⟨ht, hx, _⟩ o
    by_cases z : rise s t = 0
    · simp [tack, z]
    rw [tack, c _ (g.tail_rough (g.rising.support t ht z)) x ⟨hx, o⟩, smul_zero]

/-- Cut on the pair in the overlap. Such a time-only multiplier
preserves the conditions on each slice and allows us to parcel up
the whole pair as an RR test. -/
lemma mono_pair :
    ∀ᶠ d in atTop, s.g.Mono d m (tack (rise s) (tenor s k)) (tack (rise s) (bass s k)) := by
  filter_upwards [g.mode _ (g.F.adjugate.mulVec g.voice)
    (fun _ ht => g.tune_a h ht)
    (fun _ ht _ hx θ => (g.outside h ht hx.1 (Or.inr hx.2) θ).1),
    g.mode _ (g.letter.sub (g.F.transpose.mulVec g.voice))
    (fun _ ht => g.tune_b h ht)
    (fun _ ht _ hx θ => (g.outside h ht hx.1 (Or.inr hx.2) θ).2)] with d a b
  exact ⟨a, b, fun β _ ht => (g.cleave ht β).div, fun β _ ht => (g.cleave ht β).curl⟩

end Solo

/-! ## Using the discounted high-mode test -/

/-- Discount as a damping factor. Here f is focus. -/
abbrev dimmer (f : AsymptoticVector3 → 𝓡) (m : 𝓡) : Damping :=
  fun x t u => discount m (f x) t u

abbrev ember (c : ℝ) := fee 900 ^ (-c)

/-- Rough momentum fit for testing, with defect budget. -/
structure Spotlight (s : Scene) (m : 𝓡) (k : PacketField) (f : AsymptoticVector3 → 𝓡) : Prop
    extends Solo s m k where
  mellow : Mellow s (dimmer f m) s.rough
  cheap : ∀ t ∈ s.rough.span, Holds s t (fee 899.5) k
  residue : ∀ t ∈ s.rough.span, ∀ x ∈ s.active, ∀ θ,
    ‖rest s s.muted (dimmer f m) k (selfVel s s.muted k) t x θ‖ ≤ ember 0.0018

namespace Spotlight

variable [Separated param] {f : AsymptoticVector3 → 𝓡}
variable (g : Spotlight s m k f)
include g

lemma warmup (h : House s) : Stove s s.muted (dimmer f m) k 0 (ember 0.0017) where
  cozy := Or.inr rfl
  boat := g.toBoat.mono g.warm_rough
  cost := by trop []
  damping :=
    ⟨fun _ ht => g.mellow.ni _ (g.warm_rough ht), fun _ ht => g.mellow.bound _ (g.warm_rough ht)⟩
  line := .zero
  wind t ht _ _ _ := norm_zero.trans_le (by trop [h.rod_one ht])
  error t ht x hx θ := by
    rw [add_zero]
    exact (g.residue _ (g.warm_rough ht) x hx θ).trans (by trop [])

local notation "V" => selfVel s s.muted k
local notation "A" => tack (rise s) (tenor s k)
local notation "B" => tack (rise s) (bass s k)
local notation "D" => dimmer f m
local notation "E" => s.g.monoDefect f m A B

variable [NearlyInternal.ColKernelTheory]

lemma cost_v (ht : t ∈ s.rough.span) (x θ) : ‖V (t, x, θ)‖ ≤ fee 899.6 := by
  refine (g.still ht).emit_le (Real.exp_pos _).le ?_ _ _
  intro y hy η
  rw [density]
  trop [g.cheap t ht y hy η, g.icost ht (g.inner hy) η]

variable (h : House s)
include h

lemma rise_fades_v (ht : t ∈ s.rough.span) (x θ) :
    ‖rise s t • V (t, x, θ) - V (t, x, θ)‖ ≤ ember 0.0017 := by
  by_cases ht' : s.pivot ≤ t
  · rw [g.high ht', one_smul, sub_self, norm_zero]; trop []
  trop [rise_norm s t, (g.warmup h).self_bound h ⟨ht.1, (lt_of_not_ge ht').le⟩ x θ]

lemma rise_fades_k (ht : t ∈ s.rough.span) (hx : x ∈ s.active) (θ) :
    ‖rise s t • k (t, x, θ) - k (t, x, θ)‖ ≤ ember 0.0016 := by
  by_cases ht' : s.pivot ≤ t
  · rw [g.high ht', one_smul, sub_self, norm_zero]; trop []
  trop [rise_norm s t, (g.warmup h).label h ⟨ht.1, (lt_of_not_ge ht').le⟩ x hx θ]

/-- Reassembling velocity from the first part of the pair: only an
error from the non-unit determinant (i.e. not identically 1). -/
lemma fa (ht : t ∈ s.rough.span) (hx : x ∈ s.g.W) (θ) :
    ‖s.muted.F (t, x, θ) *ᵥ A (t, x, θ) - rise s t • V (t, x, θ)‖ ≤ ember 0.0017 := by
  rw [tack, tenor, helm, Matrix.mulVec_smul, mulVec_adj,
    ← smul_sub, ← one_smul 𝓡 (V (t, x, θ))]
  rw [smul_smul, mul_one, ← sub_smul]
  trop [h.muted_det ht hx θ, g.cost_v ht x θ, rise_norm s t]

omit h in
lemma cost_a (ht : t ∈ s.rough.span) (hx : x ∈ s.g.W) (θ) :
    ‖A (t, x, θ)‖ ≤ fee 899.7 := by
  rw [tack, tenor, helm]
  trop [g.cost_v ht x θ, g.fcost ht hx θ, rise_norm s t]

lemma a_error (ht : t ∈ s.rough.span) (hx : x ∈ s.g.W) (θ) :
    ‖A (t, x, θ) - (s.muted.F (t, x, θ))⁻¹ *ᵥ V (t, x, θ)‖ ≤ ember 0.0016 := by
  have j := norm_mulVec_le (s.muted.F (t, x, θ))⁻¹
    (s.muted.F (t, x, θ) *ᵥ A (t, x, θ) - V (t, x, θ))
  rw [Matrix.mulVec_sub, inv_mulVec _ ((g.float ht).unit hx θ)] at j
  have e := um_trans (g.fa h ht hx θ) (g.rise_fades_v h ht x θ)
  exact j.trans (by trop [g.icost ht hx θ, e])

/-- Algebraic part of the defect: approximate reconstruction of the
momentum from the pair. Change muted to actual, hence virtual. -/
lemma first (ht : t ∈ s.tail.span) (hx : x ∈ s.active) (θ) :
    let z := (t, x, θ)
    ‖(s.g.F z)ᵀ *ᵥ (s.g.F z *ᵥ A z) + B z - k z‖ ≤ ember 0.0015 := by
  have i := g.inner hx
  have t' := g.tail_rough ht
  intro z
  have fd := (h.muted_close t' i θ).2.1
  rw [norm_sub_rev] at fd
  have e : B z = rise s t • k z - (s.muted.F z)ᵀ *ᵥ (rise s t • V z) := by
    rw [tack, bass, boom, Matrix.mulVec_smul, smul_sub]
  rw [e, show s.g.F z = _ from (h.agreeF ht hx θ).symm,
    ← add_sub_assoc _ (rise s t • k z),
    add_sub_right_comm ((s.actual.F (t, x, θ))ᵀ *ᵥ _) (rise s t • k z), add_sub_assoc]

  have fa : ‖s.actual.F z *ᵥ A z - rise s t • V z‖ ≤ ember 0.0017 := by
    refine um_trans ?_ (g.fa h t' i θ)
    trop [fd, g.cost_a t' i θ]
  trop [fa, fd, h.rig.fcost t' i θ, g.cost_v t' x θ, rise_norm s t, g.rise_fades_k h t' hx θ]

lemma cross_error (ht : t ∈ s.rough.span) (hx : x ∈ s.g.W) (θ) :
    ‖crossProduct (A (t, x, θ)) (s.actual.η (x, θ)) -
      turn s.muted (t, x, θ) (V (t, x, θ))‖ ≤ ember 0.0015 := by
  have e := (h.muted_close ht hx θ).2.2
  rw [norm_sub_rev] at e
  rw [turn]
  trop [e, g.a_error h ht hx θ, g.cost_a ht hx θ, g.ecost ht hx θ]

-- Primitive comparison below can start at rough entrance because the
-- tack vanishes through the meeting and both clocks start no later.
private abbrev row (s : Scene) (f : AsymptoticVector3 → 𝓡) (m : 𝓡) (k : PacketField) (t : 𝓡)
    (x : AsymptoticVector3) (θ : Relay.Ang) (u : 𝓡) :=
  dimmer f m x t u • tack (rise s) (tenor s k) (u, x, θ)

local notation "R" => row s f m k

section

omit h [Separated param] [NearlyInternal.ColKernelTheory]

private lemma row_ni (ht : t ∈ s.rough.span) (hx : x ∈ s.active) (θ) :
    NearlyInternalOn (R t x θ) (Icc s.enter t) := by
  obtain ⟨b, j⟩ : ∃ b, Mild (tenor s k) (s.showtime.labels b) :=
    (g.F.adjugate.mulVec g.voice).mild
  refine (g.mellow.ni t ht x hx).smul (((rise_mild s).reg.ni.mono
    (subset_univ _)).smul
    ((j.reg.holdRight ⟨g.inner hx, trivial⟩).ni.mono ?_))
  exact fun _ hu => s.rough.span_subset_sea b ⟨hu.1, hu.2.trans ht.2⟩

private lemma offset (ht : t ∈ s.tail.span) (hx : x ∈ s.active) (θ) :
    intervalIntegral s.g.start t (R t x θ) = intervalIntegral s.enter t (R t x θ) := by
  have n : NearlyInternalOn (R t x θ) (uIcc s.meet t) :=
    (g.row_ni (g.tail_rough ht) hx θ).mono (uIcc_subset_Icc
      ⟨g.enter, ht.1⟩ ⟨g.enter.trans ht.1, le_rfl⟩)

  have e a (ha : a ≤ s.meet) : intervalIntegral a t
    (R t x θ) = intervalIntegral s.meet t (R t x θ) := by
    have z : EqOn (R t x θ) (fun _ => 0) (uIcc a s.meet) := by
      rw [uIcc_of_le ha]
      intro u hu
      simp only [row, tack, g.low hu.2, zero_smul, smul_zero]
    rw [← intervalIntegral_add_adjacent ((NearlyInternalOn.const 0).congr z) n,
      intervalIntegral_eq_zero_of_uIcc (fun _ hx => z hx), zero_add]
  rw [e _ g.start, e _ g.enter]

end

/-- Primitive part: compare to rough drive using the approximate
velocity from the first member of the pair. -/
private lemma second (ht : t ∈ s.tail.span) (hx : x ∈ s.active) (θ) :
    ‖s.g.B (t, x, θ) *ᵥ intervalIntegral s.g.start t (R t x θ) +
      intervalIntegral s.enter t (pour s.muted D V t x θ)‖ ≤ ember 0.0015 := by
  have dt := g.tail_deck ht
  have rt := g.tail_rough ht
  have i := g.inner hx
  have eq := uIcc_of_le (show s.enter ≤ t from rt.1)
  have n : NearlyInternalOn (R t x θ) (uIcc s.enter t) := eq.symm ▸ g.row_ni rt hx θ
  have j : NearlyInternalOn (pour s.muted D V t x θ) (uIcc s.enter t) :=
    eq.symm ▸ g.line.pour_ni g.toRig g.mellow rt hx θ
  rw [g.offset ht hx θ]
  refine ((n.hasCI.const_mulVec _).add j.hasCI).bound_short (h.rough_short rt) ?_
  rw [eq]
  intro u hu
  change ‖s.g.B (t, x, θ) *ᵥ (D x t u • A (u, x, θ)) + D x t u •
    turn s.muted (u, x, θ) (V (u, x, θ))‖ ≤ _
  rw [Matrix.mulVec_smul, h.spin t dt x i θ, ← smul_add, norm_smul,
    add_comm (-_) _, ← sub_eq_add_neg, ← neg_sub, norm_neg]
  trop [g.cross_error h ⟨hu.1, hu.2.trans rt.2⟩ i θ, g.mellow.bound t rt x hx u hu]

lemma tail_est (ht : t ∈ s.tail.span) (hx : x ∈ s.active) (θ) :
    ‖E (t, x, θ)‖ ≤ ember 0.0015 := by
  let z := (t, x, θ)
  let K := k z
  let P := (s.g.F z)ᵀ *ᵥ (s.g.F z *ᵥ A z) + B z
  let I := s.g.B z *ᵥ intervalIntegral s.g.start t (R t x θ)
  let J := intervalIntegral s.enter t (pour s.muted D V t x θ)
  change ‖P + I‖ ≤ _
  rw [show P + I = (P - K) + (I + J) + (K - J) by abel]
  have c : ‖K - J‖ ≤ ember 0.0018 := g.residue t (g.tail_rough ht) x hx θ
  trop [g.first h ht hx θ, g.second h ht hx θ, c]

lemma small : s.g.Small (ember 0.0015) E := by
  rintro ⟨t, x, θ⟩ ⟨ht, hx, _⟩
  by_cases both : s.meet ≤ t ∧ x ∈ s.active
  · exact g.tail_est h ⟨both.1, ht.2⟩ both.2 θ
  have z (u) (hu : u ∈ Icc s.g.start t) :
      A (u, x, θ) = 0 ∧ B (u, x, θ) = 0 := by
    by_cases n : rise s u = 0
    · simp [tack, n]
    have tu := g.rising.support u ⟨hu.1, hu.2.trans ht.2⟩ n
    obtain ⟨a, b⟩ := g.outside h (g.tail_rough tu) hx
      (Or.inl (fun i => both ⟨tu.1.trans hu.2, i⟩)) θ
    simp [tack, a, b]
  obtain ⟨a, b⟩ := z t ⟨ht.1, le_rfl⟩
  have i : EqOn (R t x θ) (fun _ => 0) (uIcc s.g.start t) := by
    rw [uIcc_of_le ht.1]
    intro u hu
    rw [row, (z u hu).1, smul_zero]
  change ‖(s.g.F (t, x, θ))ᵀ *ᵥ (_ *ᵥ A (t, x, θ)) + B
    (t, x, θ) + _ *ᵥ intervalIntegral _ t (R t x θ)‖ ≤ _
  rw [a, b, intervalIntegral_eq_zero_of_uIcc (fun _ hx => i hx)]
  simp only [Matrix.mulVec_zero, add_zero, norm_zero]
  trop []

/-- If affordable with tiny residue, then actually tiny. -/
theorem extinguish (rr : ∀ᶠ d in atTop, High s.g f d)
    (mk : m ∈ cInt) (lo : 2 ≤ m) (hi : m ≤ ShearAmplifier.sp 1.28)
    (ht : t ∈ s.rough.span) (hx : x ∈ s.g.W) (θ) :
    ‖k (t, x, θ)‖ ≤ ember 0.0013 := by
  by_cases i : x ∈ s.active
  · rcases le_total s.meet t with l | l
    · obtain ⟨_, r, j⟩ := (rr.and (g.mono_pair h)).exists
      obtain ⟨a, b⟩ := r m mk lo hi A B j _ (by trop []) (g.small h)
      have tt : t ∈ s.tail.span := ⟨l, ht.2⟩
      have d := g.tail_deck tt
      have z : (t, x, θ) ∈ s.g.here := ⟨d, hx, trivial⟩
      have y : ‖s.g.F (t, x, θ)‖ ≤ fee 878 := h.rigDeck.fcost d hx θ
      trop [a _ z, b _ z, g.first h tt i θ, y]
    · trop [(g.warmup h).label h ⟨ht.1, l.trans g.meet.le⟩ x i θ]
  · rw [(g.still ht).onboard x ⟨hx, i⟩, norm_zero]
    trop []

end Spotlight

end PressureFeedback.ChamberPackets.Cargo

end

end OAI.MathematicalPhysics.NavierStokes
