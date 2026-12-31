module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Hotel
public import OAI.Analysis.AsymptoticField.CauchyInvariants
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CleatExposure
import OAI.Analysis.NormEstimates.Absorption
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.RawContraction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance.Spill

open Analysis.AsymptoticField MovingDomain StressInverse Repinning Set
open BufferedCylinder (Day Hall)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section Propagation

section Transit

/-- The Lie derivative of momentum `n` is `g`. -/
structure Hauls (S : Set ST) (Y n g : Vec) : Prop where
  move : MovingDomain.Move S Y
  reg : RegularOn n S
  law : EqOn (MovingDomain.haul Y n) g S

/-- Relative frame from p to q. -/
def rel (Y : Vec) (p q : ST) := MovingDomain.frame Y q * (MovingDomain.frame Y p)⁻¹

/-- Change to physical components over p. -/
def via (Y n : Vec) (p q : ST) := (rel Y p q)ᵀ *ᵥ n q

/-- Weighted real-time propagation price for a target t. -/
def Carries (Y : Vec) (w : 𝓡 → ℝ) (a t : 𝓡) (x : AsymptoticVector3) (P : ℝ) : Prop :=
  ∀ s ∈ uIcc a t, ‖rel Y (t, x) (s, x)‖ * w s ≤ P * w t

open Matrix

variable {S : Set ST} {Y n m f g : Vec} {p q : ST}

lemma det_rel (h : MovingDomain.Move S Y) (hp : p ∈ S) (hq : q ∈ S) :
    (rel Y p q).det = 1 := by
  rw [rel, det_mul, det_nonsing_inv, h.vol _ hp, h.vol _ hq, Ring.inverse_one, one_mul]

lemma via_eq : via Y n p =
    fun q => ((MovingDomain.frame Y p)⁻¹)ᵀ *ᵥ MovingDomain.oneForm Y n q := by
  funext q
  rw [via, rel, transpose_mul, ← mulVec_mulVec, MovingDomain.oneForm]

lemma via_self (h : MovingDomain.Move S Y) (hp : p ∈ S) : via Y n p p = n p := by
  rw [via, rel, mul_nonsing_inv _ (h.det _ hp).isUnit, transpose_one, one_mulVec]

namespace Hauls

lemma sub (h : Hauls S Y n f) (k : Hauls S Y m g) :
    Hauls S Y (n - m) (f - g) := by
  refine ⟨h.move, h.reg.sub k.reg, fun p hp => ?_⟩
  have nb := h.move.nhds hp
  rw [MovingDomain.haul_sub _ (h.reg.regAt nb) (k.reg.regAt nb), Pi.sub_apply, h.law hp, k.law hp]

lemma reg_via (h : Hauls S Y n g) (p) : RegularOn (via Y n p) S := by
  rw [via_eq]
  exact (RegularOn.const _).mulVec (h.move.reg_oneForm h.reg)

/-- Work in the fixed physical components over the destination. -/
lemma dot_via (h : Hauls S Y n g) (p) (hq : q ∈ S) :
    MovingDomain.dot (via Y n p) q = via Y g p q := by
  have k := ((h.move.reg_oneForm h.reg).regAt (h.move.nhds hq)).cdr
  rw [via_eq, via_eq, MovingDomain.dot, (RegularAt.const _).cdr.dirDerivWithin_mulVec k,
    dirDerivWithin_const, zero_mulVec, zero_add, ← MovingDomain.dot,
      MovingDomain.haul_form h.move h.reg hq]
  unfold MovingDomain.oneForm
  beta_reduce
  rw [h.law hq]

variable {x : AsymptoticVector3} {a t : 𝓡} {C P : ℝ}

lemma step (h : Hauls S Y n g) (hi : ∀ s ∈ uIcc a t, (s, x) ∈ S)
    (ha : ‖via Y n (t, x) (a, x)‖ ≤ C)
    (hg : ∀ s ∈ uIcc a t, ‖via Y g (t, x) (s, x)‖ ≤ C)
    (ht : ‖t - a‖ ≤ 1) :
    ‖n (t, x)‖ ≤ C := by
  rw [← via_self (n := n) h.move (hi _ right_mem_uIcc)]
  refine MovingDomain.trace_bound h.move.isOpen (h.reg_via _) ht hi ha fun s hs => ?_
  rw [h.dot_via _ (hi s hs)]
  exact hg s hs

lemma vanishes (h : Hauls S Y n g) (hi : ∀ s ∈ uIcc a t, (s, x) ∈ S)
    (ha : n (a, x) = 0) (hg : ∀ s ∈ uIcc a t, g (s, x) = 0)
    (ht : ‖t - a‖ ≤ 1) : n (t, x) = 0 := by
  apply norm_le_zero_iff.mp
  exact h.step hi (by simp [via, ha]) (fun s hs => by simp [via, hg s hs]) ht

lemma carries (h : Hauls S Y n g) (hi : ∀ s ∈ uIcc a t, (s, x) ∈ S)
    (ht : ‖t - a‖ ≤ 1)
    {w} (hc : Carries Y w a t x P) (hc₀ : 0 ≤ C)
    (ha : ‖n (a, x)‖ ≤ C * w a) (hg : ∀ s ∈ uIcc a t, ‖g (s, x)‖ ≤ C * w s) :
    ‖n (t, x)‖ ≤ P * (C * w t) := by
  have adjust (u : Vec) (s) (hs : s ∈ uIcc a t) (hu : ‖u (s, x)‖ ≤ C * w s) :
      ‖via Y u (t, x) (s, x)‖ ≤ P * (C * w t) := by
    refine (norm_mulVec_le ..).trans ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans ?_)
    rw [norm_transpose, mul_left_comm, mul_left_comm P]
    exact mul_le_mul_of_nonneg_left (hc s hs) hc₀
  exact h.step hi (adjust _ _ left_mem_uIcc ha) (fun s hs => adjust _ s hs (hg s hs)) ht

lemma fare (h : Hauls S Y n g) {u : 𝓡}
    (ht : (t, x) ∈ S)
    (hi : ∀ z ∈ MovingDomain.slit, (t + z * u, x) ∈ S)
    (hu : ‖u‖ ≤ 1)
    (hr : Fare (fun z => rel Y (t, x) (t + z * u, x)) P)
    (hg : Fare (fun z => g (t + z * u, x)) C)
    (hn : ‖n (t, x)‖ ≤ P * C) :
    Fare (fun z => n (t + z * u, x)) (P ^ 3 * C) := by
  have atT : ‖via Y n (t, x) (t, x)‖ ≤ P * C := by rwa [via_self h.move ht]
  have charge := (hr.transpose.mulVec hg).fare_prim_width
    (f := fun s => via Y g (t, x) (s, x)) (t := t) (w := u)
    (S := {s | (s, x) ∈ S})
    ((h.reg_via (t, x)).ni.comp (by fun_prop) (fun _ hs => hs))
    (fun s hs => by
      rw [← h.dot_via _ hs]
      exact ((h.reg_via _).regAt (h.move.nhds hs)).hasDerivAt_dot) hi
  have fare := charge.mono (max_le atT
    (mul_le_of_le_one_left ((norm_nonneg _).trans hn) hu))
  rw [show P ^ 3 * C = P ^ 2 * (P * C) by ring]
  refine (hr.transpose.adjugate.mulVec fare).congr (fun z hz => ?_)
  beta_reduce
  rw [via, mulVec_mulVec, adjugate_mul, det_transpose, det_rel h.move ht (hi z hz),
    one_smul, one_mulVec]

end Hauls
end Transit

/-! ## Through a room -/

variable [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [RP.BannerID] [Return.Baseline]
variable {r : Room} {Z : ℝ} {Y : Film} {χ : 𝓡 → 𝓡}
  {w : 𝓡 → ℝ} {a t : 𝓡} {x : AsymptoticVector3} {P C : ℝ}

/-- Frame prices needed to propagate values and temporal prices, per label. -/
structure Paths (r : Room) (Y : Vec) (w : 𝓡 → ℝ) (a : 𝓡) (x : AsymptoticVector3) (P : ℝ) : Prop where
  carries : ∀ t ∈ r.time, Carries Y w a t x P
  relative : ∀ t ∈ r.time, ∀ u ∈ r.clock.width t,
    Fare (fun z => rel Y (t, x) (t + z * u, x)) P

lemma clock_ok (h : r.Ready Y χ Z) : r.clock.OK := h.record.ok.clock

lemma step_in (h : r.Ready Y χ Z) (ht : t ∈ r.time) {u} (hu : u ∈ r.clock.width t)
    {z} (hz : z ∈ MovingDomain.slit) : t + z * u ∈ r.time :=
  (clock_ok h).mem ht ((clock_ok h).same_slit ht hu hz)

namespace Hauls

variable {σ : Pitch} {n g : Vec}

lemma silent (h : Hauls r.S (Y σ) n g) (k : r.Ready Y χ Z) (ha : a ∈ r.time)
    (ht : t ∈ r.time) (hx : x ∈ r.W)
    (hz : n (a, x) = 0) (hg : ∀ s ∈ r.time, g (s, x) = 0) :
    n (t, x) = 0 :=
  h.vanishes (fun _ hs => ⟨k.ord.uIcc_subset ha ht hs, hx⟩) hz
    (fun _ hs => hg _ (k.ord.uIcc_subset ha ht hs)) (k.duration _ _ ht ha)

/-- Propagate an appraisal with any weight. It suffices to have
propagator estimates on labels where there is input. -/
lemma propagate (h : Hauls r.S (Y σ) n g) (k : r.Ready Y χ Z)
    (ha : a ∈ r.time) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (hn : ∀ x ∈ r.W, ‖n (a, x)‖ ≤ C * w a)
    (hg : Appraised r.clock r.W g (fun t => C * w t))
    (paths : ∀ x ∈ r.W, Paths r (Y σ) w a x P ∨ (n (a, x) = 0 ∧ ∀ s ∈ r.time, g (s, x) = 0)) :
    Appraised r.clock r.W n (fun t => P ^ 3 * C * w t) := by
  intro t ht x hx u hu
  have source := hg t ht x hx u hu
  beta_reduce
  rw [mul_assoc]
  rcases paths x hx with p | ⟨hz, he⟩
  · have ok := clock_ok k
    have next : t + u ∈ r.time :=
      ok.mem ht (by rw [Clock.same, add_sub_cancel_left]; exact ok.norm_le ht hu)
    have ub : ‖u‖ ≤ 1 := by simpa using k.duration _ _ next ht
    have inside := k.ord.uIcc_subset ha ht
    exact h.fare ⟨ht, hx⟩ (fun _ hs => ⟨step_in k ht hu hs, hx⟩) ub
      (p.relative t ht u hu) source
      (h.carries (fun _ hs => ⟨inside hs, hx⟩) (k.duration _ _ ht ha)
        (p.carries t ht) hc (hn x hx) (fun _ hs => hg.bound ok (inside hs) hx))
  · exact LineExtensionBound.of_zero (mul_nonneg (pow_nonneg hp _) source.nonneg)
      (fun _ hs => h.silent k ha (step_in k ht hu hs) hx hz he)

end Hauls

/-! ## Construction

Use `momentumPrim` on labels and return in physical components.
-/

abbrev Start := Pitch → AsymptoticVector3 → AsymptoticVector3

/-- Compact momenta through phases. -/
structure Cargo (r : Room) (Z : ℝ) (n : Film) : Prop where
  fresh : Fresh RP.banner (r.book Z) n
  inside (σ) : MovingDomain.Inside r.S r.K (n σ)

structure Initial (r : Room) (Z : ℝ) (m : Start) : Prop where
  good : Good RP.banner r.W Z m
  inside (σ) : MovingDomain.Inside r.W r.core (m σ)

variable {n f g : Film} {m : Start}

lemma Cargo.source (hc : Cargo r Z n) (h : r.Ready Y χ Z) (σ) : Source r.S r.K (n σ) :=
  ⟨(h.record.book.rules hc.fresh).reg σ, hc.inside σ⟩

def form (Y : Film) (a : 𝓡) (m : Start) : Start :=
  fun σ x => (MovingDomain.frame (Y σ) (a, x))ᵀ *ᵥ m σ x

def gather (Y : Film) (a : 𝓡) (m : Start) (f : Film) : Film :=
  fun σ => MovingDomain.worldForm (Y σ) (MovingDomain.momentumPrim (Y σ) (f σ) a (form Y a m σ))

structure Arrival (r : Room) (Y : Film) (Z : ℝ) (a : 𝓡) (m : Start) (f n : Film) : Prop
    extends Cargo r Z n where
  law (σ) : Hauls r.S (Y σ) (n σ) (f σ)
  value (σ) : ∀ x ∈ r.W, n σ (a, x) = m σ x

lemma fresh_frame (h : r.Ready Y χ Z) :
    Fresh RP.banner (r.book Z) (fun σ => MovingDomain.frame (Y σ)) :=
  h.fresh.motion_frame h.record

lemma fresh_inv (h : r.Ready Y χ Z) :
    Fresh RP.banner (r.book Z) (fun σ q => (MovingDomain.frame (Y σ) q)⁻¹) :=
  (fresh_frame h).mat_inv (fun σ => (h.move σ).vol)

lemma Initial.form_good (hm : Initial r Z m) (h : r.Ready Y χ Z) (ha : a ∈ r.time) :
    Good RP.banner r.W Z (form Y a m) := by
  have hs : Good RP.banner r.W Z (fun σ x => MovingDomain.frame (Y σ) (a, x)) :=
    (h.record.book.rules (fresh_frame h)).good a ha
  unfold form
  spool [hs, hm.good]

lemma fresh_gather (h : r.Ready Y χ Z) (ha : a ∈ r.time)
    (hm : Initial r Z m) (hf : Cargo r Z f) :
    Fresh RP.banner (r.book Z) (gather Y a m f) := by
  have hs := h.record.book.still (fun _ _ => hm.form_good h ha)
  have hi : Fresh RP.banner (r.book Z) (fun σ => MovingDomain.oneForm (Y σ) (f σ)) := by
    unfold MovingDomain.oneForm
    spool [fresh_frame h, hf.fresh]
  have hp := h.record.book.prim hi (fun _ _ => rfl) h.ord a ha
  unfold gather MovingDomain.worldForm MovingDomain.momentumPrim
  spool [fresh_inv h, hs, hp]

theorem arrival_gather (h : r.Ready Y χ Z) (ha : a ∈ r.time)
    (hm : Initial r Z m) (hf : Cargo r Z f) :
    Arrival r Y Z a m f (gather Y a m f) := by
  let n := gather Y a m f
  have fr := fresh_gather h ha hm hf
  have start (σ x) (hx : x ∈ r.W) : n σ (a, x) = m σ x := by
    have q : (a, x) ∈ r.S := ⟨ha, hx⟩
    simp only [n, gather, MovingDomain.worldForm,
      MovingDomain.momentumPrim, intervalIntegral_same, add_zero]
    exact (h.move σ).worldForm_oneForm q (fun p => m σ p.2)
  have law (σ) : Hauls r.S (Y σ) (n σ) (f σ) := by
    have hn := (h.record.book.rules fr).reg σ
    have mv := h.move σ
    have star : MovingDomain.TimeStar r.S a := .prod h.ord ha _
    have base : RegularOn (form Y a m σ) (MovingDomain.fibre r.S a) :=
      (((h.record.lens a ha).book.rules (hm.form_good h ha)).reg σ).mono fun _ hx => hx.2
    have rf := (hf.source h σ).reg
    exact ⟨mv, hn, mv.haul_worldForm (mv.reg_momentumPrim star base rf)
      (fun _ => mv.dot_momentumPrim star base rf)⟩
  refine ⟨⟨fr, ?_⟩, law, start⟩
  rintro σ ⟨t, x⟩ ⟨ht, hx⟩ hv
  refine ⟨ht, ?_⟩
  by_contra miss
  exact hv ((law σ).silent h ha ht hx
    ((start σ x hx).trans ((hm.inside σ).eq_zero hx miss))
    (fun s hs => (hf.inside σ).eq_zero ⟨hs, hx⟩ fun he => miss he.2))

lemma cargo_curl (h : r.Ready Y χ Z) :
    Cargo r Z (fun σ => MovingDomain.curlY (Y σ) (MovingDomain.dot (Y σ))) :=
  ⟨Fresh.motion_curl (fresh_inv h) ((h.record.book.rules h.fresh).cd (1, 0)) h.record,
    h.vortex⟩

/-! ## Weighted gauge on momenta -/

structure Weight (r : Room) (w : 𝓡 → ℝ) : Prop where
  nonneg : ∀ t ∈ r.time, 0 ≤ w t
  unit : ∀ t ∈ r.time, w t ≤ 1

abbrev Worth (r : Room) (w : 𝓡 → ℝ) (u : Vec) (C : ℝ) : Prop :=
  Appraised r.clock r.W u (fun t => C * w t)

structure Load (r : Room) (Z : ℝ) (w : 𝓡 → ℝ) (n : Film) (C : ℝ) : Prop
    extends Cargo r Z n where
  nonneg : 0 ≤ C
  price (σ) : Worth r w (n σ) C

section
omit [Return.Baseline]

lemma Cargo.zero : Cargo r Z 0 := ⟨.const _, fun _ => .zero⟩

lemma Cargo.add (hf : Cargo r Z f) (hg : Cargo r Z g) :
    Cargo r Z (f + g) :=
  ⟨hf.fresh.add hg.fresh, fun σ => (hf.inside σ).add (hg.inside σ)⟩

lemma Cargo.sub (hf : Cargo r Z f) (hg : Cargo r Z g) :
    Cargo r Z (f - g) :=
  ⟨hf.fresh.sub hg.fresh, fun σ => (hf.inside σ).sub (hg.inside σ)⟩

omit [RP.BannerID] in
lemma Worth.timely {u} (hu : Worth r w u C) (Z)
    (hw : Weight r w) (hc : 0 ≤ C) : MovingDomain.Timely (r.book Z) u C :=
  fun _ hp g hg => (hu _ hp.1 _ hp.2 g hg).mono (mul_le_of_le_one_right hc (hw.unit _ hp.1))

lemma Load.mono (hf : Load r Z w f C) (hw : Weight r w) (hc : C ≤ P) :
    Load r Z w f P :=
  ⟨hf.toCargo, hf.nonneg.trans hc, fun σ => (hf.price σ).mono fun t ht =>
    mul_le_mul_of_nonneg_right hc (hw.nonneg t ht)⟩

lemma Load.add (hf : Load r Z w f C) (hg : Load r Z w g C) :
    Load r Z w (f + g) C :=
  ⟨hf.toCargo.add hg.toCargo, hf.nonneg, fun σ => (hf.price σ).add (hg.price σ)⟩

lemma Load.sub (hf : Load r Z w f C) (hg : Load r Z w g C) :
    Load r Z w (f - g) C :=
  ⟨hf.toCargo.sub hg.toCargo, hf.nonneg, fun σ t ht x hx u hu =>
    (hf.price σ t ht x hx u hu).sub_same (hg.price σ t ht x hx u hu)⟩

end

lemma Load.bound (hf : Load r Z w f C) (hw : Weight r w) (h : r.Ready Y χ Z)
    (σ) {p} (hp : p ∈ r.S) : ‖f σ p‖ ≤ C :=
  ((hf.price σ).bound (clock_ok h) hp.1 hp.2).trans
    (mul_le_of_le_one_right hf.nonneg (hw.unit _ hp.1))

open Function Filter

private abbrev grid (r : Room) : Set (Pitch × ST) := Prod.snd ⁻¹' r.S

private lemma Load.closed (hw : Weight r w) (h : r.Ready Y χ Z)
    {g : ℕ → Film} (hg : ∀ n, Load r Z w (g n) C)
    (lim : TendstoUniformlyOn (fun n => uncurry (g n)) (uncurry f) atTop (grid r)) :
    Load r Z w f C := by
  have app (ε : ℝ) (he : 0 < ε) :
      ∃ n, ∀ σ, ∀ p ∈ r.S, ‖f σ p - g n σ p‖ ≤ ε := by
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp lim ε he).exists
    exact ⟨n, fun σ p hp => by rw [← dist_eq_norm]; exact (hn (σ, p) hp).le⟩
  have nn := (hg 0).nonneg
  exact {
    nonneg := nn
    fresh := Fresh.of_approx (A := C) h.record.turn fun ε he => by
      obtain ⟨n, hn⟩ := app ε he
      exact ⟨_, (hg n).fresh, fun σ => ((hg n).price σ).timely Z hw nn, hn⟩
    price σ := Appraised.of_approx (clock_ok h) fun ε he => by
      obtain ⟨n, hn⟩ := app ε he
      exact ⟨_, (hg n).price σ, hn σ⟩
    inside σ p hp hz := by
      by_contra he
      have step := lim.tendsto_at (x := (σ, p)) hp
      exact hz (tendsto_nhds_unique step (tendsto_const_nhds.congr fun n =>
        (((hg n).inside σ).eq_zero hp he).symm)) }

end Propagation

/-! ## Picard -/

section Picard

variable [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall]

/-- Smallness target for feedback vorticity. -/
abbrev small := (rate 356)⁻¹

/-- Propagation price target where feedback is active.
Its cube times `small` still gives a contraction. -/
abbrev sharp := rate 355.2

/-- The feedback term. -/
def echo (r : Room) (Y b n : Film) : Film :=
  fun σ p => r.lamp Y n σ p ⨯₃ b σ p

variable [RP.BannerID]

def Preserves (r : Room) (Y : Film) (Z : ℝ) (w : 𝓡 → ℝ) : Prop :=
  ∀ ⦃n C⦄, Load r Z w n C → ∀ σ, Worth r w (r.lamp Y n σ) C

variable [Return.Baseline]

/-- Hypotheses for the Picard step. P may be quite expensive
(for a single propagation and determining the weather bill).
For the contraction, it's only propagation where b is active
that has to be cheap. -/
structure Feedback (r : Room) (Y : Film) (χ : 𝓡 → 𝓡) (Z : ℝ)
    (w : 𝓡 → ℝ) (a : 𝓡) (b : Film) (P : ℝ) : Prop where
  ready : r.Ready Y χ Z
  weight : Weight r w
  mem : a ∈ r.time
  one : 1 ≤ P
  preserves : Preserves r Y Z w

  paths (σ) : ∀ x ∈ r.W, Paths r (Y σ) w a x P
  strain (σ) : MovingDomain.Timely (r.book Z) (MovingDomain.strainY (Y σ)) P

  vortex : Cargo r Z b
  cheap (σ) : MovingDomain.Timely (r.book Z) (b σ) small
  active (σ) : ∀ x ∈ r.W, Paths r (Y σ) w a x sharp ∨ ∀ t ∈ r.time, b σ (t, x) = 0

variable {r : Room} {Y : Film} {χ : 𝓡 → 𝓡} {Z : ℝ}
  {w : 𝓡 → ℝ} {a : 𝓡} {b : Film} {P : ℝ}

lemma preserves_of_keeps (keeps : ∀ σ, r.Keeps (Y σ)) (h : r.Ready Y χ Z)
    (hw : Weight r w) : Preserves r Y Z w := by
  intro n C hc σ t ht x hx u hu
  exact keeps σ (hc.source h σ).reg (hc.inside σ) t ht u hu _
    (mul_nonneg hc.nonneg (hw.nonneg t ht)) (fun y hy => hc.price σ t ht y hy u hu) x hx

omit [Return.Baseline] in
lemma preserves_of_trust (trusted : r.Trusted Y Z) :
    Preserves r Y Z (fun _ => 1) := by
  intro n C hc σ t ht x hx
  have tim := (hc.price σ).timely Z ⟨fun _ _ => zero_le_one, fun _ _ => le_rfl⟩ hc.nonneg
  simpa only [mul_one] using! trusted hc.fresh hc.inside σ C hc.nonneg tim (t, x) ⟨ht, hx⟩

lemma cargo_echo (h : r.Ready Y χ Z) {n} (hn : Cargo r Z n) (hb : Cargo r Z b) :
    Cargo r Z (echo r Y b n) where
  fresh := by
    unfold echo
    spool [h.project hn.fresh hn.inside, hb.fresh]
  inside σ p hp hz := by
    refine hb.inside σ hp (fun e => hz ?_)
    rw [echo, e, map_zero]

namespace Feedback

variable (h : Feedback r Y χ Z w a b P)
include h

variable {n f g : Film} {m : Start} {C : ℝ}

lemma positive : 0 < P := one_pos.trans_le h.one

lemma cost_echo (hn : Load r Z w n C) :
    Load r Z w (echo r Y b n) (C * small) := by
  refine ⟨cargo_echo h.ready hn.toCargo h.vortex, mul_nonneg hn.nonneg (by positivity), ?_⟩
  intro σ t ht x hx u hu
  have light := h.preserves hn σ t ht x hx u hu
  simpa only [mul_right_comm C (w t)] using! light.cross (h.cheap σ (t, x) ⟨ht, hx⟩ u hu)

/-- One application of the fixed-point map (right side). -/
def next (r : Room) (Y : Film) (a : 𝓡) (b : Film) (m : Start) (f : Film) (n : Film) :=
  gather Y a m (f + echo r Y b n)

lemma arrival (hm : Initial r Z m) (hf : Cargo r Z f) (hn : Cargo r Z n) :
    Arrival r Y Z a m (f + echo r Y b n) (next r Y a b m f n) :=
  arrival_gather h.ready h.mem hm (hf.add (cargo_echo h.ready hn h.vortex))

variable [NearlyInternal.ColKernelTheory]

lemma echo_sub (hf : Cargo r Z f) (hg : Cargo r Z g) :
    echo r Y b (f - g) = echo r Y b f - echo r Y b g := by
  funext σ p
  simp only [echo, Room.lamp, Pi.sub_apply]
  rw [(hf.source h.ready σ).light_sub (hg.source h.ready σ)
    (h.ready.move σ) h.ready.inlage, Pi.sub_apply, map_sub]
  rfl

lemma echo_zero : echo r Y b 0 = 0 := by
  simpa using h.echo_sub .zero .zero

lemma contracts (hm : Initial r Z m) (hf : Cargo r Z f)
    {u v} (hu : Cargo r Z u) (hv : Cargo r Z v)
    (hd : Load r Z w (u - v) C) :
    Load r Z w (next r Y a b m f u - next r Y a b m f v) (C * (sharp ^ 3 * small)) := by
  let d := next r Y a b m f u - next r Y a b m f v
  have left := h.arrival hm hf hu
  have right := h.arrival hm hf hv
  have cost := h.cost_echo hd
  refine ⟨left.toCargo.sub right.toCargo, mul_nonneg hd.nonneg (by positivity), fun σ => ?_⟩
  have law : Hauls r.S (Y σ) (d σ) (echo r Y b (u - v) σ) := by
    have eq : (f + echo r Y b u) σ - (f + echo r Y b v) σ = echo r Y b (u - v) σ := by
      rw [h.echo_sub hu hv, Pi.sub_apply, Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]
    exact eq ▸ (left.law σ).sub (right.law σ)
  have zero : ∀ x ∈ r.W, d σ (a, x) = 0 := by
    intro x hx
    exact sub_eq_zero.mpr ((left.value σ x hx).trans (right.value σ x hx).symm)

  rw [mul_left_comm]
  refine law.propagate h.ready h.mem (by positivity) cost.nonneg
    (fun x hx => ?_) (cost.price σ) (fun x hx => ?_)
  · rw [zero x hx, norm_zero]
    exact mul_nonneg cost.nonneg (h.weight.nonneg a h.mem)
  · refine (h.active σ x hx).imp_right (fun z => ⟨zero x hx, fun s hs => ?_⟩)
    rw [echo, z s hs, map_zero]

open Function

lemma picard [HarmonicTransfer.FarApart] (hm : Initial r Z m) (hf : Load r Z w f C)
    (hb : ∀ σ, ∀ x ∈ r.W, ‖m σ x‖ ≤ C * w a) :
    ∃ n, Arrival r Y Z a m (f + echo r Y b n) n ∧
      Load r Z w n (P ^ 3 * C) := by
  have pos := mul_nonneg (pow_nonneg h.positive.le 3) hf.nonneg
  have first : Load r Z w (next r Y a b m f 0) (P ^ 3 * C) := by
    have step := h.arrival hm hf.toCargo Cargo.zero
    rw [h.echo_zero, add_zero] at step
    refine ⟨step.toCargo, pos, fun σ => ?_⟩
    exact (step.law σ).propagate h.ready h.mem h.positive.le hf.nonneg
      (fun x hx => by rw [step.value σ x hx]; exact hb σ x hx)
      (hf.price σ) (fun x hx => .inl (h.paths σ x hx))

  -- Iterate. Regard all angles and points at once as a single
  -- field on the grid, so limits are uniform over the angles.
  let T := next r Y a b m f
  obtain ⟨u, _, hn, he⟩ := raw_contraction
    (F := fun x => uncurry (T (curry x))) (B := fun x => Load r Z w (curry x))
    (P := fun x => Cargo r Z (curry x)) (C := 1) (D := grid r)
    (fun _ _ _ _ f g le => f.sub (g.mono h.weight le))
    (fun _ _ _ f p hp => by rw [one_mul]; exact f.bound h.weight h.ready p.1 hp)
    (fun _ _ _ f hl => Load.closed h.weight h.ready f hl)
    Cargo.zero
    (fun _ x => (h.arrival hm hf.toCargo x).toCargo)
    (by
      intro _ _ f _ x hl
      exact (Load.closed (f := curry x) h.weight h.ready f hl).toCargo)
    pos first (by positivity) (by tfast)
    (fun _ _ _ x y _ d => h.contracts hm hf.toCargo x y d)
  let n := curry u
  change Load _ _ _ n _ at hn
  have he (σ) : EqOn (n σ) (T n σ) r.S := fun p hp => (he (x := (σ, p)) hp).symm
  have step := h.arrival hm hf.toCargo hn.toCargo
  refine ⟨n, ⟨hn.toCargo, fun σ => ?_, ?_⟩, hn⟩
  · have mv := h.ready.move σ
    refine ⟨mv, (hn.source h.ready σ).reg, fun p hp => ?_⟩
    rw [← (step.law σ).law hp, MovingDomain.haul, MovingDomain.haul, he σ hp,
      MovingDomain.dot_congr ((he σ).eventuallyEq_of_mem (mv.nhds hp))]
  · exact fun σ x hx => (he σ ⟨h.mem, hx⟩).trans (step.value σ x hx)

end Feedback

/-! ## Weather -/

lemma Load.screened {n C} (hn : Load r Z w n C) (h : r.Ready Y χ Z) (hw : Weight r w) (σ) :
    MovingDomain.LineExtensionBound (screen r.clock r.S) (n σ) C :=
  Loan.of_screen (clock_ok h) (fun _ hp => hp.1) hn.nonneg (hn.source h σ).reg.ni
    (fun _ _ => (hn.price σ).timely Z hw hn.nonneg _)

abbrev weather := tariff Room.spotCost * rate 300

namespace Feedback

variable (h : Feedback r Y χ Z w a b P)
include h

lemma bill [Exposures] {f n C}
    (hf : Load r Z w f C) (hn : Load r Z w n C)
    (σ) (law : Hauls r.S (Y σ) (n σ) (f σ)) :
    Cash RP.D (emit (expose .leray r.S (Y σ) (n σ) χ)) (weather * (P * C)) := by
  have k := h.ready
  have v := hn.screened k h.weight σ
  have mat : MovingDomain.LineExtensionBound (screen r.clock r.S) (MovingDomain.strainY (Y σ)) P :=
    Loan.of_screen (clock_ok k) (fun _ hp => hp.1) h.positive.le (k.move σ).reg_strainY.ni
      (fun _ _ => h.strain σ _)
  have le : C ≤ P * C := le_mul_of_one_le_left hn.nonneg h.one
  have rates := Exposures.rates k.dial (k.spot σ) (k.safe σ) .leray k.shutter
  refine (rates.direct (hn.source k σ) (v.mono le) ?_).cash
  refine (((hf.screened k h.weight σ).mono le).sub_same (mat.transpose.mulVec v)).congr ?_
  exact fun _ hp => eq_sub_of_add_eq (law.law hp)

/-- Solve and pay for the emission too. Cost through sharp temporal
prices (with weights), for both the momentum and its light, is
`P^3*C`; for emission pay an extra P and the fixed `weather` price.
-/
theorem solve [NearlyInternal.ColKernelTheory] [HarmonicTransfer.FarApart] [Exposures] {m f C}
    (hm : Initial r Z m) (hf : Load r Z w f C)
    (hb : ∀ σ, ∀ x ∈ r.W, ‖m σ x‖ ≤ C * w a) :
    ∃ n, Arrival r Y Z a m (f + echo r Y b n) n ∧
      Load r Z w n (P ^ 3 * C) ∧
      ∀ σ, Cash RP.D (emit (expose .leray r.S (Y σ) (n σ) χ))
        (weather * (P * (P ^ 3 * C))) := by
  obtain ⟨n, ha, hn⟩ := h.picard hm hf hb
  refine ⟨n, ha, hn, fun σ => h.bill ?_ hn σ (ha.law σ)⟩
  exact (hf.mono h.weight (le_mul_of_one_le_left hf.nonneg (one_le_pow₀ h.one))).add
    ((h.cost_echo hn).mono h.weight (mul_le_of_le_one_right hn.nonneg (by tfast)))

end Feedback
end Picard

/-! ## Overlap uniqueness

No angular classes needed. A shorter real-time price argument on
the homogeneous equation gives uniqueness:
only compact containment on compact time intervals.
-/

variable {S K : Set ST} {U : Set 𝓡} {Y n : Vec} {a : 𝓡} {w : 𝓡 → ℝ}

lemma light_bound [NearlyInternal.ColKernelTheory] (h : MovingDomain.Move S Y)
    (i : MovingDomain.Inlage U S K) (hn : Source S K n)
    {p : ST} {C} (hc : 0 ≤ C) (hb : ∀ x ∈ MovingDomain.fibre S p.1, ‖n (p.1, x)‖ ≤ C) :
    ‖light S Y n p‖ ≤ C := by
  rw [light_eq, leray_eq h]
  exact NearlyInternal.cLeray_op.contraction (hn.regular_put h i _)
    (hn.supp_put h i _) (MovingDomain.put_norm_le hc hb) _

private theorem weighted_bound (hn : Source S K n) (i : MovingDomain.Inlage U S K)
    {I} (hi : I ⊆ U) (kc : KSet I)
    {e} (pos : 0 < e) (he : ∀ t ∈ U, e ≤ w t) :
    ∃ C : ℝ, ∀ p ∈ S, p.1 ∈ I → ‖n p‖ ≤ C * w p.1 := by
  obtain ⟨_, k, sub, on⟩ := i.inner kc hi
  obtain ⟨C, hc, hb⟩ := (k.image (hn.reg.ni.mono on)).isBounded.exists_pos_norm_le
  refine ⟨C / e, fun p hp ht => ?_⟩
  have budget : C ≤ C / e * w p.1 :=
    (div_mul_cancel₀ _ pos.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (he _ (hi ht)) (by positivity))
  apply le_trans _ budget
  by_cases hz : n p = 0
  · simpa [hz] using hc.le
  · exact hb _ (mem_image_of_mem _ (sub ⟨hn.inside hp hz, ht, trivial⟩))

theorem uniqueness [Params] [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory] {b : Vec}
    (mv : MovingDomain.Move S Y) (i : MovingDomain.Inlage U S K)
    (star : MovingDomain.TimeStar S a) (dur : ∀ p ∈ S, ‖p.1 - a‖ ≤ 1)
    (hw : ∃ e > 0, ∀ t ∈ U, e ≤ w t)
    (hb : ∀ p ∈ S, ‖b p‖ ≤ small)
    (paths : ∀ p ∈ S, Carries Y w a p.1 p.2 sharp ∨
      (∀ s ∈ uIcc a p.1, b (s, p.2) = 0))
    (hn : Source S K n)
    (law : EqOn (MovingDomain.haul Y n) (fun p => light S Y n p ⨯₃ b p) S)
    (hz : ∀ x ∈ MovingDomain.fibre S a, n (a, x) = 0) :
    EqOn n 0 S := by
  have h : Hauls _ _ _ _ := ⟨mv, hn.reg, law⟩
  obtain ⟨e, pos, he⟩ := hw
  have δ : sharp * small < 1 := by tfast
  intro q hq
  have sub : uIcc a q.1 ⊆ U := fun _ hs => i.time (star hq _ hs)
  have wp {s} (hs : s ∈ uIcc a q.1) : 0 ≤ w s := pos.le.trans (he _ (sub hs))
  have test : AbsorptionTest (fun C => ∀ p ∈ S, p.1 ∈ uIcc a q.1 → ‖n p‖ ≤ C * w p.1) :=
    .all fun _ => .all fun _ => .all fun ht => (AbsorptionTest.bound _).scaleRight (wp ht)
  refine norm_le_zero_iff.mp ((test.absorb_zero δ (weighted_bound hn i sub kSet_uIcc pos he)
    ?_ q hq right_mem_uIcc).trans_eq (zero_mul _))
  intro C hc size
  have pay : 0 ≤ C * small := by positivity
  rintro ⟨t, x⟩ hp ht
  have start := hz x (star.base hp)
  rcases paths _ hp with path | quiet
  · rw [mul_right_comm sharp, mul_assoc sharp, mul_assoc sharp]
    refine h.carries (star hp) (dur _ hp) path pay ?_ (fun s hs => ?_)
    · rw [start, norm_zero]
      exact mul_nonneg pay (wp left_mem_uIcc)
    · have hs' := uIcc_subset_uIcc_left ht hs
      have bound : ‖light S Y n (s, x)‖ ≤ C * w s :=
        light_bound mv i hn (mul_nonneg hc.le (wp hs')) (fun _ hy => size _ hy hs')
      rw [mul_right_comm]
      exact (norm_crossProduct_le ..).trans (mul_le_mul bound (hb _ (star hp s hs))
        (norm_nonneg _) ((norm_nonneg _).trans bound))
  · have zero := h.vanishes (star hp) start (fun s hs => by rw [quiet s hs, map_zero]) (dur _ hp)
    rw [zero, norm_zero]
    exact mul_nonneg (by positivity) (wp ht)

end PressureFeedback.VorticityClearance.Spill

end

end OAI.MathematicalPhysics.NavierStokes
