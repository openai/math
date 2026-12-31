module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press
public import OAI.Analysis.AsymptoticField.MovingDomain.RegularizedNewtonPotential
public import OAI.Analysis.AsymptoticField.InducedField
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.AwakeAPI
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Driver
public import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.ChangeOfChart
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.DifferentiatedBounds

/-!
# Compact impulses and their projected light

Basic current, illumination and prices; the latter on the global ledger
(including a single day). Then temporal cutoff for use in constructing
the impulse: affordable in particular with star illumination since just
one on an early prefix.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

lemma passage_day {L : MovingDomain.Ledger AsymptoticVector3} {D Y m G t} (h : L.Passage D Y m G)
    (ht : t ∈ L.clock.dom) : (L.day t).Passage D Y m G where
  ok := h.ok.day ht
  travel := h.travel
  fibre_eq _ hp := by
    rw [← h.fibre_eq hp.1]
    exact Subset.antisymm (fun _ hx => hx.1) fun _ hx => ⟨hx, hp.2⟩
  det _ hp := h.det _ hp.1
  slip _ _ _ hp hq := h.slip hp.1 hq.1
  nonneg := h.nonneg
  gain _ _ _ hp hq := h.gain hp.1 hq.1

namespace ProbeBudget

lemma swirl_B (d : ProbeBudget) (v : Vec) (p : ST) :
    MovingDomain.swirlDrive d.Y v p = d.B p *ᵥ v p :=
  MovingDomain.swirlDrive_eq.trans (Matrix.sub_mulVec _ _ _).symm

variable [Params] {d : ProbeBudget} {f : Vec} {t : 𝓡} {A : ℝ}

namespace Climate
variable (c : d.Climate)
include c

lemma pull_light (f : Vec) : d.light f = MovingDomain.pullOp NearlyInternal.cLeray d.D d.Y f := by
  unfold MovingDomain.pullOp MovingDomain.emitOp
  rw [c.move.denPush_eq]
  rfl

lemma port {s} (hs : s ∈ d.stars) : Awake.Port s d.D d.K d.Y where
  awake := c.ribbon.awake s hs
  stable := (c.fit hs).stable
  support := ⟨_, c.layout.inlage, c.epoch.period hs⟩
  travel := c.move.toTravel
  domain _ := c.sky_eq hs

lemma pass_zero : d.L.Passage d.D d.Y 0 1 :=
  pow_zero d.tier.G ▸ c.passage 0

end Climate

lemma Ship.lading
    {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
    {v : ST → E} (h : d.Ship v) (c : d.Climate) :
    MovingDomain.Lading d.U d.D v :=
  c.layout.inlage.lading (h.reg c) h.inside

lemma Ship.beam [NearlyInternal.ColKernelTheory] (h : d.Ship f) (c : d.Climate) :
    MovingDomain.Current d.D d.K d.Y (d.light f) (fun _ => 0) ∧
      MovingDomain.glow d.D d.Y (d.light f) = MovingDomain.emitOp NearlyInternal.cLeray d.D d.Y f ∧
      EqOn (MovingDomain.curlY d.Y (d.light f)) (MovingDomain.curlY d.Y f) d.D := by
  rw [c.pull_light]
  exact c.move.of_impulse c.layout.inlage.slice (h.lading c) (h.inside.curlY c.layout.complement)

variable [NearlyInternal.ColKernelTheory]

lemma Ship.light_day (h : d.Ship f) (c : d.Climate)
    (ht : t ∈ d.U) (hb : MovingDomain.LineExtensionBound (d.L.day t) f A) :
      MovingDomain.LineExtensionBound (d.L.day t) (d.light f) A := by
  rw [c.pull_light]
  simpa only [mul_one] using
    MovingDomain.door_cLeray.cargo.lineExtensionBound_pull
      (passage_day c.pass_zero ht) (h.lading c) hb

lemma Ship.light_bill (h : d.Ship f) (c : d.Climate)
    (hb : MovingDomain.LineExtensionBound d.L f A) :
      MovingDomain.LineExtensionBound d.L (d.light f) A := by
  rw [c.pull_light]
  simpa only [mul_one] using MovingDomain.door_cLeray.cargo.lineExtensionBound_pull c.pass_zero
    (h.lading c) hb

lemma Ship.light_glass [AwakeAPI] (h : d.Ship f) (c : d.Climate) : d.Glass (d.light f) := by
  refine ⟨(h.light_bill c h.glass.loan).filed, ?_⟩
  rw [c.pull_light]
  exact fun _ hs => (c.port hs).pullLeray (h.reg c) h.inside (h.lit _ hs)

end ProbeBudget

namespace ProbeBudget

/-! ## Slice-by-slice

For the renewal argument: algebra and contraction for compact impulses merely
regular on one slice, with no filed hypothesis. We use the definition of
`light` by put rather than pull operator (equal since volume preserving:
`Climate.pull_light`). -/

variable {d : ProbeBudget} {t : 𝓡} {f g : Vec} {A : ℝ}

/-- Slice after placement (input of Leray). -/
def showAt (d : ProbeBudget) (t : 𝓡) (f : Vec) := MovingDomain.put (MovingDomain.fibre d.D t)
    (MovingDomain.freeze d.Y t) (MovingDomain.freeze f t)

lemma light_at (x) : d.light f (t, x) = NearlyInternal.cLeray (d.showAt t f) (d.Y (t, x)) := rfl

/-- Compact impulse on a slice. -/
structure Boat (d : ProbeBudget) (t : 𝓡) (f : Vec) : Prop where
  reg : RegularOn (MovingDomain.freeze f t) (MovingDomain.fibre d.D t)
  inside : MovingDomain.Inside (MovingDomain.fibre d.D t)
    (MovingDomain.fibre d.K t) (MovingDomain.freeze f t)

lemma Boat.sub (h : d.Boat t f) (k : d.Boat t g) : d.Boat t (f - g) :=
  ⟨h.reg.sub k.reg, h.inside.sub k.inside⟩

variable [Params]

lemma Ship.boat (h : d.Ship f) (c : d.Climate) (t) : d.Boat t f :=
  ⟨(h.reg c).freeze t, h.inside.slice t⟩

lemma Boat.show_regular (h : d.Boat t f) (c : d.Climate) : Regular (d.showAt t f) :=
  (c.move.place t).regular_put (c.layout.inlage.slice t) h.reg h.inside

lemma Boat.show_compact (h : d.Boat t f) (c : d.Climate) :
    BoundedSupport (d.showAt t f) :=
  (c.move.place t).supp_put (c.layout.inlage.slice t) h.inside

namespace Climate
variable (c : d.Climate)
include c

lemma light_congr (x) (he : ∀ y ∈ MovingDomain.fibre d.D t, f (t, y) = g (t, y)) :
    d.light f (t, x) = d.light g (t, x) := by
  have hp : d.showAt t f = d.showAt t g :=
    (c.move.place t).put_congr (fun _ _ => rfl) fun y => he y
  rw [light_at, hp, light_at]

variable [NearlyInternal.ColKernelTheory]

lemma light_add (h : d.Boat t f) (k : d.Boat t g) (x) :
    d.light (f + g) (t, x) = d.light f (t, x) + d.light g (t, x) := by
  have he : d.showAt t (f + g) = d.showAt t f + d.showAt t g :=
    MovingDomain.put_add (f := MovingDomain.freeze f t) (g := MovingDomain.freeze g t)
  rw [light_at, he, NearlyInternal.cLeray_op.add (h.show_regular c) (k.show_regular c)
    (h.show_compact c) (k.show_compact c)]
  rfl

lemma light_sub (h : d.Boat t f) (k : d.Boat t g) (x) :
    d.light (f - g) (t, x) = d.light f (t, x) - d.light g (t, x) :=
  eq_sub_iff_add_eq.mpr (by rw [← c.light_add (h.sub k) k, sub_add_cancel])

lemma light_zero (he : ∀ y ∈ MovingDomain.fibre d.D t, f (t, y) = 0) (x) : d.light f (t, x) = 0 := by
  have hp : d.showAt t 0 = 0 := MovingDomain.put_zero _ _
  rw [c.light_congr (g := 0) x he, light_at, hp, NearlyInternal.cLeray_op.zero, Pi.zero_apply]

lemma light_le (h : d.Boat t f) (ha : 0 ≤ A)
    (hb : ∀ y ∈ MovingDomain.fibre d.D t, ‖f (t, y)‖ ≤ A) (x) : ‖d.light f (t, x)‖ ≤ A :=
  NearlyInternal.cLeray_op.contraction (h.show_regular c)
    (h.show_compact c) (MovingDomain.put_norm_le ha hb) _

end Climate
end ProbeBudget

/-! ## Taper -/

namespace Ink
variable {c : MovingDomain.Clock} {R A : ℝ} {f : 𝓡 → 𝓡}

lemma loan (hc : c.OK) (hs : ∀ t ∈ c.dom, c.span t < R) (hf : Regular f)
    (hj : ∀ t, JetBound {v | ‖v‖ ≤ R} f t A) :
    MovingDomain.LineExtensionBound c f A := by
  refine hc.sheet.of_cjet ?_ (hj 0).nonneg (hf.mono (subset_univ _)) (fun t _ => hj t)
  intro t ht v hv
  obtain ⟨d, hd, hv⟩ := MovingDomain.exists_dilator ((hc.norm_le ht hv).trans_lt (hs t ht))
  exact ⟨d, hd, (norm_smul ..).trans_le hv.le⟩

end Ink

namespace ProbeBudget.Climate
variable [Params] [HarmonicTransfer.FarApart] {d : ProbeBudget}

lemma tone (c : d.Climate) : ∃ χ, d.Tone χ := by
  let f t := 1 - cramp d.taperStart tick t
  have reg : Regular f := .sub (.const _) (cramp.reg _ _)
  have jet (t) : JetBound {v | ‖v‖ ≤ ‖tick‖} f t 1 :=
    ((JetBound.const _).sub (cramp.jetNorm le_rfl)).mono (by simp)
  have hs (t) (ht : t ∈ d.U) : d.clock.span t < ‖tick‖ :=
    (c.span ht).trans_lt (by ratify d.tier [])
  refine ⟨f, Ink.loan c.clock hs reg jet, ?_, fun t _ ht => ?_, fun t _ ht => ?_⟩
  · rw [← MovingDomain.dirDerivWithin_deriv]
    exact (Ink.loan c.clock hs (reg.cds_univ isOpen_univ [_])
      (fun t => (jet t).dirDerivWithin_of_smul_mem tick_pos.ne' (by simp))).mono (by ratify d.tier [])
  · unfold f; rw [cramp.left tick_pos ht, sub_zero]
  · have end_eq : d.taperStart + tick = d.done := by unfold taperStart done; ring
    unfold f; rw [cramp.right tick_pos (end_eq.trans_le ht), sub_self]

end ProbeBudget.Climate

namespace ProbeBudget

def tint (χ : 𝓡 → 𝓡) (p : ST) := χ p.1

namespace Tone

variable [Params] {d : ProbeBudget} {χ : 𝓡 → 𝓡} (h : d.Tone χ)
include h

lemma early {t} (ht : t ∈ d.U) (hn : t ∉ d.late) : χ t = 1 :=
  h.one t ht (le_of_not_ge fun he => hn (.inl he))

lemma prefix_one (c : d.Climate) {t} (ht : t ∈ d.U) (he : t ≤ d.pier) : χ t = 1 :=
  h.one t ht (le_trans (he.trans c.timing.pier_act.le) d.act_le_start)

lemma tint_lineExtensionBound (c : d.Climate) : MovingDomain.LineExtensionBound d.L (tint χ) 1 :=
  h.loan.comp c.ok.maps_clock

lemma tint_glass (c : d.Climate) : d.Glass (tint χ) := by
  have k := Glass.const (d := d) (1 : 𝓡)
  have f : d.Glass (fun p => tint χ p - 1) :=
    ⟨((h.tint_lineExtensionBound c).sub k.loan).filed,
      c.starry_zero fun _ hp he => sub_eq_zero.mpr (h.prefix_one c (c.time hp) he)⟩
  exact (f.add k).congr c fun _ _ => (sub_add_cancel ..).symm

lemma tint_post [HarmonicTransfer.FarApart] (c : d.Climate) :
    Post d.L (1, 0) 1 (tint χ) d.tier.G := by
  have p : Post d.L.clock 1 1 χ d.tier.G :=
    Post.make c.clock.sheet (h.loan.mono (by ratify d.tier []))
      (by rw [one_mul, MovingDomain.dirDerivWithin_deriv]; exact h.deriv)
  exact p.from_clock c.ok

end Tone
end ProbeBudget

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
