module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhaseLifts
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symbol
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.Analysis.AsymptoticField.Offset

/-!
# Algebra and calculus of fat profiles

Includes `Broad` fields with shared estimates for fat and ordinary
atoms on wake sectors. And physical estimates after sampling: jet checks
are uniform because we can evaluate on support (where `z` and frequency
are bounded) with vanishing off support.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Support tubes and rate calculus -/

namespace HarmonicTransfer
open Analysis.AsymptoticField Set Filter Topology HarmonicTransfer.Frame
open Compact TrigonometricField
open scoped FastPack

variable [Scale]

namespace Wake
namespace Late
variable {a : 𝓡}

lemma big (ha : Late a) : ‖B‖ < ‖a‖ := lt_trans (by tfast) ha.1.1
lemma unit (ha : Late a) : 1 < ‖a‖ := Zone.bp.trans ha.big
lemma span (ha : Late a) : zSpan a = ‖a‖ := zSpan_eq ha.unit.le ha.2

end Late
end Wake

namespace Fat

section

variable {l : Line} {δ δ' : ℚ} {F G : Field}

def resonance (i : Label) : Sector where
  tune := fun q => ‖Width.wide.κ i * q - Label.ω i‖ ≤ 1
  shift {a b} ha hb := by
    rw [← sub_add_cancel b a, mul_add, add_sub_assoc]
    trop [ha, hb, Width.wide.norm_κ_le i]

variable {S : Sector}

lemma Tube.active {x : Coord} (h : Tube (activity l) x) : l.Active x.2 := h.2

namespace Tube
variable {x y : Coord}

theorem late (h : Tube S x) : Wake.Late (z x) := h.1

theorem pos (h : Tube S x) : 0 < z x := h.late.1.2

theorem normal (h : Tube S x) : normalRate .wide (z x) = 1 :=
  (normal_downstream h.late.2 h.pos.le).trans (max_eq_right (phase_small h.late.big).le)

theorem axial (h : Tube S x) : χ .wide x = 1 :=
  (x_downstream _ h.late.2 h.pos.le _).trans h.normal

theorem radial (h : Tube S x) : radialRate .wide (z x) = zSpan (z x) := by
  rw [← normal_pay _ h.late.2, h.normal, mul_one, h.late.span, max_eq_right h.late.unit.le]

theorem speed (h : Tube S x) : Rq .wide x = zSpan (z x) :=
  (q_downstream _ h.pos.le _).trans h.radial

theorem move (h : Tube S x) (hs : Same x y) (hq : ‖y.2 - x.2‖ ≤ ‖B‖⁻¹) :
    Tube S y :=
  ⟨⟨⟨by rw [hs.shell.norm h.late.unit.le]; exact h.late.1.1,
    (hs.shell.sign h.late.unit.le).mpr h.pos⟩,
   hs.shell.near.mpr h.late.2⟩, S.shift h.2 hq⟩

theorem outside (h : ¬ Tube S x) : ∀ᶠ y in 𝓝 x, ¬ Tube S y := by
  have hc : Continuous (fun y : Coord => ‖x.2 - y.2‖) :=
    (continuous_const.sub continuous_snd).norm
  have he : ‖x.2 - x.2‖ < ‖B‖⁻¹ := by simpa using Zone.bp'
  filter_upwards [Same.eventually x, (hc.tendsto x).eventually (gt_mem_nhds he)] with y hs hq hy
  exact h (hy.move hs.symm hq.le)

end Tube

namespace Supported
variable {x : Pt}

theorem out (h : Supported S F) (hx : x ∈ fatTile.dom) (he : ¬ Tube S x.1) :
    F =ᶠ[𝓝 x] 0 := by
  filter_upwards [fatTile.isOpen.mem_nhds hx,
    (continuous_fst.tendsto x).eventually (Tube.outside he)] with y hy hn
  exact not_not.mp (mt (h y hy) hn)

theorem off (h : Supported S F) (hx : x ∈ fatTile.dom) (he : ¬ Tube S x.1) (v n) :
    pdn v n F x = 0 := by
  have eq : F =ᶠ[𝓝 x] (0 : Field) := h.out hx he
  rw [pdn_congr_of_eventuallyEq hx hx eq, map_zero, TrigonometricField.zero_apply]

theorem pd (h : Supported S F) (v) : Supported S (pd v F) := by
  intro x hx hn
  by_contra he
  apply hn
  simpa only [pdn_one] using h.off hx he v 1

theorem rateOn (h : Supported S F) {A : ℝ} (hA : 0 ≤ A) {ρ : Pt → ℝ} {v}
    (hn : ∀ x, 0 ≤ ρ x)
    (hr : ∀ x ∈ fatTile.dom, Tube S x.1 → RateAt v (ρ x) F x A) :
    Rate v ρ F := by
  refine ⟨A, fun x hx => ?_⟩
  by_cases he : Tube S x.1
  · exact hr x hx he
  intro n
  rw [h.off hx he, norm_zero]
  exact mul_nonneg hA (pow_nonneg (hn x) _)

theorem switch (h : Supported S F) {ρ σ : Pt → ℝ} {v} (hr : Rate v ρ F)
    (hn : ∀ x, 0 ≤ σ x) (he : ∀ x, Tube S x.1 → σ x = ρ x) :
    Rate v σ F := by
  obtain ⟨A, hA⟩ := hr
  obtain ⟨x, hx⟩ := fatTile.nonempty
  refine h.rateOn (hA x hx).nonneg hn (fun y hy hs => ?_)
  rw [he y hs]; exact hA y hy

end Supported

theorem slice_rate {r : Coord → ℝ} {v}
    (h : Rate (v, 0) (r ∘ Prod.fst) F) : Rate v r (slice 0 F) :=
  h.slice trivial

/-- At zero phase this constructs a wide symbol for any label
resonant throughout the sector. -/
theorem Broad.symbol (h : Broad S F)
    {i} (hi : ∀ q, S.tune q → (resonance i).tune q) :
    Symbol .wide i (star (chirp i) * slice 0 F) := by
  refine Compact.beam (slice_rate h.time) (slice_rate ?_) (radial_of_rates (slice_rate ?_)
    (slice_rate ?_)) (fun x hx he => ?_)
  · refine h.support.switch h.axial
      (fun _ => le_min (env_pos ..).le (x_pos ..).le) (fun x ht => ?_)
    rw [Function.comp_apply, env_wide, min_eq_left ht.axial.ge]
  · exact h.support.switch h.axial (fun _ => (normal_pos ..).le) (fun _ ht => ht.normal)
  · exact h.support.switch h.speed (fun _ => (rad_pos ..).le) (fun _ ht => ht.radial)
  · rw [slice_apply F (show 0 ∈ φTile.dom from trivial) hx] at he
    have ht := h.support _ ⟨hx, trivial⟩ he
    rw [env_wide]
    exact ⟨fun _ => ht.late.2, hi _ ht.2⟩

/-- More mobile profiles: replace rates by the ones appropriate to
unchirped symbols and drop the support condition. -/
structure Mobile (l : Line) (δ : ℚ) (F : Field) : Prop where
  time : Rate et (fun _ => ‖Om‖) F
  axial : Rate ez (χ .wide ∘ Prod.fst) F
  speed : Rate eqSpeed (Rq .wide ∘ Prod.fst) F
  periodic : Periodic F
  cov : Covariant l δ F

theorem Profile.mobile (h : Profile l δ F) : Mobile l δ F :=
  ⟨h.time,
   h.support.switch h.axial (fun _ => (x_pos ..).le) (fun _ => Tube.axial),
   h.support.switch h.speed (fun _ => (q_pos ..).le) (fun _ => Tube.speed),
   h.periodic, h.cov⟩

theorem Mobile.broad (h : Mobile l δ F) (hs : Supported S F) : Broad S F :=
  ⟨hs, h.time,
   hs.switch h.axial (fun _ => zero_le_one) (fun _ t => t.axial.symm),
   hs.switch h.speed (fun _ => (zSpan_pos _).le) (fun _ t => t.speed.symm)⟩

theorem Mobile.profile (h : Mobile l δ F) (hs : Supported (activity l) F) : Profile l δ F :=
  ⟨h.broad hs, h.periodic, h.cov⟩

theorem Mobile.mul (h : Mobile l δ F) (g : Mobile l δ' G) :
    Mobile l (δ+δ') (F*G) := by
  refine ⟨h.time.mul g.time, h.axial.mul g.axial, h.speed.mul g.speed,
    fun x hx φ d hd => congrArg₂ (·*·) (h.periodic x hx φ d hd) (g.periodic x hx φ d hd),
    fun x hx φ d hd => ?_⟩
  rw [Rat.cast_add, add_mul, wave_add, mul_apply, mul_apply, mul_mul_mul_comm,
    h.cov x hx φ d hd, g.cov x hx φ d hd]

/-! ## Profiles before sampling -/

namespace Profile

theorem mul_mobile (h : Profile l δ F) (g : Mobile l δ' G) :
    Profile l (δ+δ') (F*G) :=
  (h.mobile.mul g).profile fun _ hx he => h.support _ hx (left_ne_zero_of_mul he)

theorem zero (l : Line) (δ) : Profile l δ 0 :=
  ⟨⟨fun _ _ hn => (hn rfl).elim, Rate.zero, Rate.zero, Rate.zero⟩,
   fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => mul_zero _⟩

theorem add (h : Profile l δ F) (g : Profile l δ G) : Profile l δ (F+G) := by
  refine ⟨⟨fun x hx hn => ?_, h.time.add g.time, h.axial.add g.axial, h.speed.add g.speed⟩,
    fun x hx φ d hd => congrArg₂ (·+·) (h.periodic x hx φ d hd) (g.periodic x hx φ d hd),
    fun x hx φ d hd => ?_⟩
  · obtain he|he := eq_or_ne (F x) 0
    · rw [TrigonometricField.add_apply, he, zero_add] at hn; exact g.support x hx hn
    · exact h.support x hx he
  · rw [TrigonometricField.add_apply, TrigonometricField.add_apply,
      mul_add, h.cov x hx φ d hd, g.cov x hx φ d hd]

theorem smul (h : Profile l δ F) (c : 𝓒) : Profile l δ (c • F) :=
  ⟨⟨fun _ hx hn => h.support _ hx (right_ne_zero_of_mul hn),
   h.time.smul _, h.axial.smul _, h.speed.smul _⟩,
   fun x hx φ d hd => congrArg (c * ·) (h.periodic x hx φ d hd),
   fun x hx φ d hd => (mul_left_comm ..).trans (congrArg (c * ·) (h.cov x hx φ d hd))⟩

theorem neg (h : Profile l δ F) : Profile l δ (-F) := by simpa using h.smul (-1)

theorem sub (h : Profile l δ F) (g : Profile l δ G) : Profile l δ (F-G) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem star (h : Profile l δ F) : Profile l (-δ) (star F) :=
  ⟨⟨fun _ hx hn => h.support _ hx (by simpa using hn),
   h.time.star, h.axial.star, h.speed.star⟩,
   fun x hx φ d hd => congrArg Star.star (h.periodic x hx φ d hd),
   fun x hx φ d hd => by
     rw [Rat.cast_neg, neg_mul, ← star_wave, star_apply, star_apply, ← star_mul', h.cov x hx φ d hd]⟩

end Profile

theorem pd_at (v) (F : Field) {x} (hx : x ∈ fatTile.dom) :
    HasRegularDerivAlongAt x v F (pd v F x) :=
  ⟨(F.jet hx).reg, (pd_apply _ _ hx).symm⟩

theorem cov_pd {a : 𝓡} {c : 𝓒}
    (h : ∀ x ∈ qSlab.dom, ∀ φ, c * F (x, φ+a) = F (x, φ)) (v) :
    ∀ x ∈ qSlab.dom, ∀ φ, c * pd v F (x, φ+a) = pd v F (x, φ) := by
  intro x hx φ
  have ht : HasRegularDerivAlongAt (x, φ) v (fun y => (y.1, y.2+a)) v :=
    HasRegularDerivAlongAt.id.fst.prod
      ((HasRegularDerivAlongAt.id.snd.add (HasRegularDerivAlongAt.const a)).of_eq (add_zero _))
  symm
  have mem : (x, φ) ∈ fatTile.dom := ⟨hx, trivial⟩
  refine (pd_germ mem ?_ _).trans ((((pd_at v F ⟨hx, trivial⟩).comp ht).const_mul c).eqn)
  filter_upwards [(continuous_fst.tendsto (x, φ)).eventually (qSlab.isOpen.mem_nhds hx)]
    with y hy using (h _ hy _).symm

theorem Profile.pd (h : Profile l δ F) (v) : Profile l δ (pd v F) :=
  ⟨⟨h.support.pd v, h.time.pd (Panel.rate_tRate .wide) v, h.axial.pd (Panel.rate_z one_pos) v,
   h.speed.pd okSpeed v⟩,
   fun x hx φ d hd => by
     rw [← one_mul (TrigonometricField.pd v F (x, φ+d))]
     exact cov_pd (fun _ hy _ => (one_mul _).trans (h.periodic _ hy _ d hd)) v x hx φ,
   fun x hx φ d hd => cov_pd (fun _ hy _ => h.cov _ hy _ d hd) v x hx φ⟩

theorem fst_eval (f : QFld) {x} (hx : x ∈ qSlab.dom) (φ) :
    (fst f : Field) (x, φ) = f x := fst_apply _ ⟨hx, trivial⟩

theorem tame_mobile {u : Coord → 𝓡} (hu : Tame u) : Mobile l 0 (fst (glaze u)) := by
  constructor
  · exact (hu.time .wide).fst
  · exact (hu.axial _).fst
  · apply Rate.fst
    refine hu.rate (fun _ => q_pos ..) ?_
    intro x _ s hs
    refine ⟨by simp [z_prod], ?_⟩
    have h : 1 < Rq .wide x := (rad_one ..).trans_le (radial_le_q ..)
    simpa using hs.trans (inv_lt_one_of_one_lt₀ h).le
  · intro x hx φ d hd; rw [fst_eval _ hx, fst_eval _ hx]
  · intro x hx φ d hd; rw [fst_eval _ hx, fst_eval _ hx]; simp

theorem Profile.times {u : Coord → 𝓡} (h : Profile l δ F) (hu : Tame u) :
    Profile l δ (F * fst (glaze u)) :=
  add_zero δ ▸ h.mul_mobile (tame_mobile hu)

end

/-! ## Algebra after sampling, including ordinary symbols -/

abbrev Space := ((((𝓡 × 𝓡) × 𝓡) × 𝓡) × 𝓡) × 𝓡

def shift (δ ε : ℚ) : Space →L[𝓡] 𝓡 := (δ : 𝓡) • deckQ.θ + (ε : 𝓡) • deckQ.ψ

def arg (l : Line) (x : Space) : Pt :=
  (deckQ.base x, l.phase (t x) (z x) x.2 (deckQ.θ x) (deckQ.ψ x))

def eval (l : Line) (δ ε : ℚ) (F : Field) (x : Space) : 𝓒 :=
  wave (shift δ ε x) * F (arg l x)

variable {l : Line} {δ ε : ℚ} {F G : Field} {x : Space} {f g : PhysQ}

theorem arg_mem (l : Line) (hx : x ∈ physQ.dom) : arg l x ∈ fatTile.dom :=
  ⟨deckQ.dom hx, trivial⟩

theorem shift_apply (δ ε x) :
    shift δ ε x = δ * deckQ.θ x + ε * deckQ.ψ x := rfl

theorem Emits.eval (h : Emits l δ ε F f) (hx : x ∈ physQ.dom) :
    f x = eval l δ ε F x := h x hx

theorem eval_mul (l : Line) (δ ε d e F G x) :
    eval l (δ+d) (ε+e) (F*G) x = eval l δ ε F x * eval l d e G x := by
  have hs : shift (δ+d) (ε+e) x = shift δ ε x + shift d e x := by
    simp only [shift_apply, Rat.cast_add, add_mul]
    exact add_add_add_comm ..
  rw [eval, hs, wave_add, mul_apply]
  exact mul_mul_mul_comm ..

theorem Profile.locate (hp : Profile l δ F) (ha : Emits l δ ε F f)
    (hx : x ∈ physQ.dom) (hn : f x ≠ 0) : Tube (activity l) (deckQ.base x) :=
  hp.support _ (arg_mem l hx) (right_ne_zero_of_mul (by rwa [ha x hx] at hn))

theorem support (hf : Fat f) (hx : x ∈ physQ.dom) (he : f x ≠ 0) :
    Wake.Late (z x) := by
  obtain ⟨_, _, _, _, hp, ha⟩ := hf
  exact (hp.locate ha hx he).late

theorem zero : Fat 0 :=
  ⟨0, 0, 0, 0, Profile.zero .., fun _ _ => (mul_zero _).symm⟩

theorem mul (hf : Fat f) (hg : Fat g) : Fat (f*g) := by
  obtain ⟨l, δ, ε, F, hp, ha⟩ := hf
  obtain ⟨l', d, e, G, hq, hb⟩ := hg
  obtain rfl|hne := eq_or_ne l l'
  · refine ⟨l, δ+d, ε+e, F*G, hp.mul_mobile hq.mobile, fun x hx => ?_⟩
    rw [mul_apply, ha.eval hx, hb.eval hx]
    exact (eval_mul ..).symm
  · suffices f*g = 0 from this ▸ zero
    ext x hx
    by_contra hn
    exact hne ((hp.locate ha hx (left_ne_zero_of_mul hn)).active.uniq
      (hq.locate hb hx (right_ne_zero_of_mul hn)).active)

theorem star (hf : Fat f) : Fat (star f) := by
  obtain ⟨l, δ, ε, F, hp, ha⟩ := hf
  refine ⟨l, -δ, -ε, Star.star F, hp.star, fun x hx => ?_⟩
  rw [star_apply, ha x hx, star_mul', star_apply, star_wave]
  simp only [Rat.cast_neg, neg_mul, neg_add]

section

private def offM (i : Label) (l : Line) : ℚ := Label.m i - Label.n i * l.m
private def offR (i : Label) (l : Line) : ℚ := i.2 - Label.n i * l.r

variable {i : Label} {u : QFld}

private theorem mobile_turn (hu : Symbol .wide i u) (l : Line) :
    Mobile l (offM i l) (turnLift i u) := by
  rw [turnLift_eq]
  refine ⟨rate_turn _ hu.unchirp_t, rate_turn _ hu.x, rate_turn _ hu.unchirp_q,
    fun x hx φ d hd => ?_, fun x hx φ d hd => ?_⟩
    <;> rw [turn_apply _ _ (show (x, _) ∈ fatTile.dom from ⟨hx, trivial⟩),
            turn_apply _ _ (show (x, _) ∈ fatTile.dom from ⟨hx, trivial⟩)]
  · simp only [mul_add, wave_add, wave_Z hd, mul_one]
  · have he : offM i l * d + Label.n i * (φ + l.m * d) = Label.m i * d + Label.n i * φ := by
      simp only [offM, Rat.cast_sub, Rat.cast_intCast, Rat.cast_mul]; ring
    rw [← mul_assoc, ← wave_add, he, wave_add, wave_Z hd, one_mul]

theorem played_note {x : Pt} (hx : x ∈ fatTile.dom) (he : turnLift i u x ≠ 0) :
    u x.1 ≠ 0 := by
  rw [turnLift_eq, turn_apply _ _ hx, mul_apply] at he
  exact right_ne_zero_of_mul (right_ne_zero_of_mul he)

theorem broad_turn (hu : Symbol .wide i u) {S} (hs : Supported S (turnLift i u)) :
    Broad S (turnLift i u) :=
  (mobile_turn hu 0).broad hs

theorem playing (hu : Symbol .wide i u) {x : Coord} (hx : x ∈ qSlab.dom)
    (he : u x ≠ 0) (hl : Wake.Late (z x)) : Tube (resonance i) x :=
  ⟨hl, (hu.overlap hx he).trans (max_le le_rfl (phase_small hl.big).le)⟩

private theorem eval_turn (hu : Symbol .wide i u) (hx : x ∈ physQ.dom)
    (hs : u (deckQ.base x) ≠ 0 → Tube (activity l) (deckQ.base x)) :
    deckQ.voice i u x = eval l (offM i l) (offR i l) (turnLift i u) x := by
  rw [Deck.voice_apply _ _ _ hx, eval, turnLift_eq, turn_apply _ _ (arg_mem l hx),
    show (arg l x).1 = deckQ.base x from rfl, hu.unchirp (deckQ.dom hx)]
  obtain h|h := eq_or_ne (u (deckQ.base x)) 0
  · simp [h]
  have hw := line_ω (hs h).active (playing hu (deckQ.dom hx) h (hs h).late).2
  have he : shift (offM i l) (offR i l) x + Label.n i * (arg l x).2 +
      -phase i (t x) (z x) x.2 = Label.m i * deckQ.θ x + i.2 * deckQ.ψ x := by
    simp only [shift_apply, offM, offR, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast,
      arg, Line.phase, phase, ← hw]
    ring
  rw [← he, wave_add, wave_add, mul_assoc, mul_assoc]
  rfl

theorem fat_tube (hu : Symbol .wide i u) (l : Line)
    (hs : ∀ x ∈ qSlab.dom, u x ≠ 0 → Tube (activity l) x) :
    ∃ δ ε, Profile l δ (turnLift i u) ∧ Emits l δ ε (turnLift i u) (deckQ.voice i u) := by
  refine ⟨_, _, (mobile_turn hu l).profile ?_,
    fun _ hx => eval_turn hu hx (hs _ (deckQ.dom hx))⟩
  intro x hx he
  exact hs _ hx.1 (played_note hx he)

theorem Profile.mul_voice (hp : Profile l δ F) (ha : Emits l δ ε F f)
    (hu : Symbol .wide i u) :
    ∃ d e, Profile l d (F * turnLift i u) ∧
      Emits l d e (F * turnLift i u) (f * deckQ.voice i u) := by
  refine ⟨δ+offM i l, ε+offR i l, hp.mul_mobile (mobile_turn hu l), fun x hx => ?_⟩
  change _ = eval l (δ + offM i l) (ε + offR i l) (F*turnLift i u) x
  rw [eval_mul, ← ha.eval hx, mul_apply]
  obtain h|h := eq_or_ne (f x) 0
  · simp [h]
  · rw [eval_turn hu hx (fun _ => hp.locate ha hx h)]

theorem mul_voice (hf : Fat f) (hu : Symbol .wide i u) : Fat (f * deckQ.voice i u) := by
  obtain ⟨_, _, _, _, hp, ha⟩ := hf
  obtain ⟨_, _, hp, ha⟩ := hp.mul_voice ha hu
  exact ⟨_, _, _, _, hp, ha⟩

end

/-! ## Sampling -/

/-- Field obtained by sampling. -/
def sample (l : Line) (δ ε : ℚ) (F : Field) : PhysQ :=
  build _ (eval l δ ε F)

private theorem arg_eq (l : Line) : arg l = fun x =>
    (deckQ.base x, l.ω * (z x / x.2 - t x) + shift l.m l.r x) := by
  ext x : 1; rw [arg, Line.phase, add_assoc]; rfl

private theorem arg_reg (l : Line) : RegularOn (arg l) physQ.dom := by
  have hz := RegularOn.id.clm (S := physQ.dom) z
  have hu := hz.div RegularOn.id.snd (fun _ hx => q_ne (deckQ.dom hx))
  rw [arg_eq]
  exact (RegularOn.id.clm _).prod
    (((RegularOn.const _).mul (hu.sub (RegularOn.id.clm t))).add (RegularOn.id.clm _))

private theorem eval_reg (l : Line) (δ ε F) : RegularOn (eval l δ ε F) physQ.dom :=
  (RegularOn.id.clm (shift δ ε)).wave.mul (F.reg.comp (arg_reg l) (fun _ => arg_mem l))

private abbrev rangeQ := {v : 𝓡 | ‖v‖ ≤ ‖physK‖⁻¹}

/-- Test directions: physical caps, with larger speed steps. -/
private abbrev test := physY.cap ×ˢ rangeQ
private abbrev target := (ySlab.cap ×ˢ rangeQ) ×ˢ φTile.cap

private theorem cap_test : physQ.cap ⊆ test := fun _ hv =>
  ⟨hv.1, (show ‖_‖ ≤ qBand.radius from hv.2).trans (by tfast)⟩

private theorem target_jet (h : Profile l δ F) {p} (hp : p ∈ fatTile.dom) :
    JetBound target F p ‖F‖ := by
  refine SafeDir.jet (S := fatTile.dom) ?_ (fun _ _ => norm_apply_le ..) hp hp
  rintro ⟨⟨u, r⟩, s⟩ ⟨⟨hu, hr⟩, hs⟩
  rw [show ((u, r), s) = ((u, 0), s) + r • eqSpeed by simp [eqSpeed]]
  refine .add (.cap subset_rfl ⟨⟨hu, qBand.tile.zero_mem_cap⟩, hs⟩ (fun _ _ _ _ => id))
    (.rate okSpeed h.speed subset_rfl (fun _ _ => ?_) (fun _ _ _ _ => id))
  exact le_trans hr (inv_anti₀ (zSpan_pos _) ((min_le_left ..).trans (by tfast)))

private theorem offset (L : Space →L[𝓡] 𝓡) (h : ∀ v ∈ test, ‖L v‖ ≤ ‖physK‖⁻¹) :
    CJetOffset test L x ‖physK‖⁻¹ :=
  (PositiveOrderJetBound.of_clm (Q := rangeQ) L
    ((norm_zero).trans_le pcap_pos.le) (h · ·)).toOffset pcap_pos.le

private theorem shift_offset (δ ε) : CJetOffset test (shift δ ε) x ‖physK‖⁻¹ := by
  apply offset
  intro v hv
  rw [shift_apply]
  exact um_add (um_mul_left (norm_ratCast_col_le _) hv.1.1.1.2)
    (um_mul_left (norm_ratCast_col_le _) hv.1.1.2)

private theorem arg_map (h : Tube (activity l) (deckQ.base x)) :
    PositiveOrderJetBound test (arg l) x target := by
  have hb : PositiveOrderJetBound test deckQ.base x (ySlab.cap ×ˢ rangeQ) :=
    .of_clm _ ⟨ySlab.zero_mem_cap, norm_zero.trans_le pcap_pos.le⟩
      (fun _ hv => ⟨deckY.cap hv.1, hv.2⟩)
  have hz := offset (x := x) z (fun _ hv => hv.1.1.1.1.2)
  have ht := offset (x := x) t (fun _ hv => hv.1.1.1.1.1)
  have hq : CJetOffset test Prod.snd x ‖physK‖⁻¹ := offset (.snd ..) (fun _ hv => hv.2)
  have h1 : ‖x.2‖ = 1 := h.active.norm_q
  have hi := hz.div hq (norm_pos_iff.mp (one_pos.trans_eq h1.symm)) (by rw [h1]; tfast)
  rw [arg_eq]
  refine hb.prod (((((hi.sub ht).const_mul l.ω).add (shift_offset _ _)).mono
    (B := ‖fatK‖⁻¹) ?_).toMap)
  trop [h1, h.active.valid.norm_le, show ‖z x‖ ≤ ‖emissionTimescale‖ from h.late.2]

private theorem eval_jet (h : Profile l δ F) (ε) (hx : x ∈ physQ.dom) :
    JetBound test (eval l δ ε F) x ‖F‖ := by
  have ha : JetBound test (fun y => F (arg l y)) x ‖F‖ := by
    have hp := arg_mem l hx
    by_cases hs : Tube (activity l) (deckQ.base x)
    · exact (target_jet h hp).comp (arg_map hs)
    refine (((JetBound.const 0).mono (by simp)).congr ?_)
    have hc : ContinuousAt (arg l) x :=
      ((arg_reg l).regAt (physQ.isOpen.mem_nhds hx)).diff.continuousAt
    exact hc.eventually (h.support.out hp hs)
  exact (((shift_offset δ ε).wave (by tfast)).mul ha).mono (one_mul _).le

theorem Profile.emit (h : Profile l δ F) (ε) : Emits l δ ε F (sample l δ ε F) :=
  fun _ hx => build_apply ⟨eval_reg l δ ε F, ‖F‖,
    fun _ hy => (eval_jet h ε hy).mono_set cap_test⟩ hx

theorem Profile.fat (h : Profile l δ F) (ε) : Fat (sample l δ ε F) :=
  ⟨l, δ, ε, F, h, h.emit ε⟩

theorem Profile.sample_norm (h : Profile l δ F) (ε) : ‖sample l δ ε F‖ ≤ ‖F‖ :=
  norm_le fun _ hx => by rw [(h.emit ε).eval hx]; exact (eval_jet h ε hx).norm

theorem Profile.unique (h : Profile l δ F) (ha : Emits l δ ε F f) : sample l δ ε F = f :=
  TrigonometricField.ext fun _ hx => ((h.emit ε).eval hx).trans (ha.eval hx).symm

theorem Profile.sample_add (h : Profile l δ F) (g : Profile l δ G) (ε) :
    sample l δ ε (F+G) = sample l δ ε F + sample l δ ε G :=
  (h.add g).unique fun x hx => by
    rw [TrigonometricField.add_apply, h.emit ε x hx,
      g.emit ε x hx, TrigonometricField.add_apply, mul_add]

theorem dqRate (hf : Fat f) : Rate (0, 1) (fun _ => ‖physK‖) f := by
  obtain ⟨l, δ, ε, F, hp, ha⟩ := hf
  refine ⟨‖F‖, fun x hx => rateAt_of_jet hx (by tfast)
    ((eval_jet hp ε hx).congr
      (Eventually.mono (eventually_mem_set.mpr (physQ.isOpen.mem_nhds hx)) ha))
    (fun s hs => ?_)⟩
  simpa only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    using (show ((0, s) : Space) ∈ test from ⟨physY.zero_mem_cap, hs⟩)

theorem periodic (hf : Fat f) (x) (hx : x ∈ physQ.dom) (d) (hd : wave d = 1) :
    f (x + ((((0, d), 0), 0), 0)) = f x := by
  obtain ⟨l, δ, ε, F, hp, ha⟩ := hf
  obtain ⟨⟨⟨⟨p, θ⟩, ψ⟩, y⟩, q⟩ := x
  simp only [Prod.mk_add_mk, add_zero]
  have hy : ((((p, θ+d), ψ), y), q) ∈ physQ.dom :=
    ⟨⟨⟨⟨hx.1.1.1.1, trivial⟩, trivial⟩, hx.1.2⟩, hx.2⟩
  rw [ha _ hy, ha _ hx]
  have he : l.phase p.1 p.2 q (θ+d) ψ = l.phase p.1 p.2 q θ ψ + l.m * d := by
    unfold Line.phase; ring
  have hm : ((p, y), q) ∈ qSlab.dom := deckQ.dom hx
  change wave (δ * (θ+d) + ε * ψ) * F (((p, y), q), l.phase p.1 p.2 q (θ+d) ψ) = _
  rw [he, mul_add, add_right_comm, wave_add, mul_assoc, hp.cov _ hm _ d hd]; rfl

/-! ## Differentiation -/

section
variable {u v : Coord → 𝓡}

theorem tame_const (a : 𝓡) : Tame (fun _ => a) := ⟨.const _, _, fun _ _ => .const _⟩

theorem tame_sub (h : Tame u) (g : Tame v) : Tame (fun x => u x - v x) := by
  obtain ⟨hu, A, h⟩ := h
  obtain ⟨hv, B, g⟩ := g
  exact ⟨hu.sub hv, _, fun x hx => (h x hx).sub (g x hx)⟩

theorem tame_mul (h : Tame u) (g : Tame v) : Tame (fun x => u x * v x) := by
  obtain ⟨hu, A, h⟩ := h
  obtain ⟨hv, B, g⟩ := g
  exact ⟨hu.mul hv, _, fun x hx => (h x hx).mul (g x hx)⟩
end

private def charge (l : Line) (v : Space) (z' q : 𝓡) :=
  l.ω * ((z v * q - z' * v.2) / q^2 - t v) + shift l.m l.r v

private theorem tame_charge (l : Line) (v : Space) :
    Tame (fun p => charge l v (zclip (z p)) p.2) := by
  simp only [charge, div_eq_mul_inv, sq, mul_inv]
  simp only [← sub_neg_eq_add]
  exact tame_sub (tame_mul (tame_const _)
    (tame_sub (tame_mul (tame_sub (tame_mul (tame_const _) tame_q)
      (tame_mul tame_z (tame_const _))) (tame_mul tame_inv tame_inv)) (tame_const _)))
      (tame_const _)

private theorem arg_cd (l : Line) (hx : x ∈ physQ.dom) (v) :
    HasRegularDerivAlongAt x v (arg l) ((deckQ.base v, 0) + charge l v (z x) x.2 • eφ) := by
  simp only [eφ, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk, zero_add, add_zero]
  rw [arg_eq]
  refine (HasRegularDerivAlongAt.id.clm _).prod ?_
  have hz := HasRegularDerivAlongAt.id.clm (x := x) (v := v) z
  have hu := (hz.div HasRegularDerivAlongAt.id.snd (q_ne (deckQ.dom hx))).sub
    (HasRegularDerivAlongAt.id.clm t)
  exact (hu.const_mul _).add (HasRegularDerivAlongAt.id.clm _)

private theorem sample_pd (ha : Emits l δ ε F f) (hx : x ∈ physQ.dom) (v) :
    pd v f x = wave (shift δ ε x) *
      ((cI * shift δ ε v) * F (arg l x) +
       (pd (deckQ.base v, 0) F (arg l x) + dφ F (arg l x) * charge l v (z x) x.2)) := by
  have hu := (pd_at _ F (arg_mem l hx)).comp (arg_cd l hx v)
  have hs := ((HasRegularDerivAlongAt.id.clm (shift δ ε)).wave.mul hu).eqn
  have he : f =ᶠ[𝓝 x] (fun x => wave (shift δ ε x) * F (arg l x)) := by
    filter_upwards [physQ.isOpen.mem_nhds hx] with x hx using ha.eval hx
  rw [pd_germ hx he, hs, pd_add_dir,
    TrigonometricField.add_apply, pd_smul_dir, TrigonometricField.smul_apply,
      Algebra.smul_def, mul_comm (algebraMap _ _ (charge ..)),
    mul_comm (cI * _) (wave _), mul_assoc (wave _), ← mul_add]

theorem Emits.speed (ha : Emits l δ ε F f) (hx : x ∈ physQ.dom) :
    pd (0, 1) f x = wave (shift δ ε x) *
      (dq F (arg l x) + dφ F (arg l x) * ((-l.ω * z x / x.2^2 : 𝓡) : 𝓒)) := by
  have he : charge l (0, 1) (z x) x.2 = -l.ω * z x / x.2^2 := by
    change l.ω * ((0 * x.2 - z x * 1) / x.2^2 - 0) + (_ * 0 + _ * 0) = _
    ring
  have hs : shift δ ε (0, 1) = 0 := by
    change (_ : 𝓡) * 0 + _ * 0 = 0; simp
  rw [sample_pd ha hx, hs, he, map_zero, mul_zero, zero_mul, zero_add]
  rfl

private theorem mul_charge (h : Profile l δ G) (hx : x ∈ physQ.dom) (v) :
    (G * (fst (glaze (fun p => charge l v (zclip (z p)) p.2)) : Field)) (arg l x)
      = G (arg l x) * charge l v (z x) x.2 := by
  have hp := arg_mem l hx
  rw [mul_apply, fst_apply _ hp, (tame_charge _ _).eqn hp.1]
  obtain he|he := eq_or_ne (G (arg l x)) 0
  · rw [he, zero_mul, zero_mul]
  · rw [Clip.exact_near (h.support _ hp he).late.2]; rfl

theorem pd (hf : Fat f) (v) : Fat (pd v f) := by
  obtain ⟨l, δ, ε, F, h, ha⟩ := hf
  refine ⟨l, δ, ε, _, (h.smul (cI * shift δ ε v)).add
    ((h.pd (deckQ.base v, 0)).add ((h.pd eφ).times (tame_charge l v))), fun x hx => ?_⟩
  rw [sample_pd ha hx v, ← mul_charge (h.pd eφ) hx v]
  rfl

theorem edge_zero (hf : Fat f) {q} (hq : q = qBand.lo ∨ q = qBand.hi) :
    slice q f = 0 := by
  obtain ⟨hm, hc⟩ : q ∈ qBand.dom ∧ ¬ Central q := by
    rcases hq with rfl | rfl
    · exact ⟨qBand.lo_mem, low_exterior⟩
    · exact ⟨qBand.hi_mem, high_exterior⟩
  obtain ⟨l, δ, ε, F, h, ha⟩ := hf
  ext x hx
  rw [slice_apply f hm hx, TrigonometricField.zero_apply]
  by_contra he
  exact hc (h.locate (x := (x, q)) ha ⟨hx, hm⟩ he).active.central

end Fat

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
