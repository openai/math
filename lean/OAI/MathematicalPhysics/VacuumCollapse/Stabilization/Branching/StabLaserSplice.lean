module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Band
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Playback through patching

The vector field on cusp slots and the playback depend on finitely many
derivatives of the metric along the tip. This applies also to their
variations (allowing motion of the tip).

Thus when we patch the chamber away from the tip, we need not reimpose
the slot law or build a new cusp there. Even if the patch only preserves
the tip jet through finite order, the **same cusp** still works: the
entire change goes into the remainder.

We prove the transport contracts for approximate stations.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

section
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching

open Set
open scoped SmoothBranching.FastInstances

namespace Cusp.Input
open SmoothBranching.Cusp SmoothBranching.Cusp.Input

open scoped SmoothBranching.Weyl.Fast Fast

variable {θ : Turf}

/-- Agreement along a curve. Used at the tip, also on the tangent inputs
(always along the base tip). Equality direction: new to old. -/
structure Twin (z : ℝ → V 4) (j i : Input θ) : Prop where
  rates : j.r = i.r
  slots : j.q = i.q
  jet (t : ℝ) : EqJet (buffer θ) j.g i.g (z t)

namespace Twin

variable {i j v w : Input θ} {z : ℝ → V 4} {cut P : ℝ}

lemma frame (h : Twin z j i) : j.frame = i.frame := by
  unfold Input.frame
  rw [h.slots]

lemma tip (h : Twin z j i) : j.tip = i.tip := by
  unfold Input.tip
  rw [h.frame]

lemma footprint (h : Twin z j i) : j.footprint = i.footprint := by
  unfold Input.footprint
  rw [h.frame]

lemma body (h : Twin z j i) (t : ℝ) : EqJet (buffer θ) j.u.uncurry i.u.uncurry (z t) :=
  (h.jet t).snd

variable (h : Twin i.tip j i) (hv : Twin i.tip w v) (hθ : θ.Valid)
include h

lemma view (t : ℝ) : j.view t = i.view t := by
  unfold Input.view
  rw [h.rates, h.slots, h.tip, (h.body t).value]

lemma well (hi : i.Well cut univ) : j.Well cut univ where
  bright := h.rates.symm ▸ hi.bright
  ok := h.frame.symm ▸ hi.ok
  good t ht := by rw [h.tip, (h.body t).value]; exact hi.good t ht
  pos := hi.pos
  small := h.footprint.symm ▸ hi.small

lemma lens (t : ℝ) : j.lens (depth θ) t = i.lens (depth θ) t := by
  have hn : depth θ ≤ buffer θ := by unfold depth buffer; omega
  unfold Input.lens
  rw [h.rates, h.slots, h.tip, ((h.jet t).of_le hn).jar_eq]

omit h in
include hθ in
private lemma bound : depth θ + 1 ≤ buffer θ := by
  unfold depth buffer N
  upar at hθ.tower

include hv hθ in
lemma dview (t : ℝ) : j.dview w t = i.dview v t := by
  have hn : 1 ≤ buffer θ := le_trans (Nat.succ_pos _) (bound hθ)
  dsimp only [Input.dview]
  rw [hv.rates, hv.slots, hv.frame, h.tip, (hv.body t).value, (h.body t).fderiv_eq hn]

include hv hθ in
lemma dlens (t : ℝ) : j.dlens w (depth θ) t = i.dlens v (depth θ) t := by
  dsimp only [Input.dlens]
  rw [hv.rates, hv.slots, hv.frame, h.tip, ((hv.jet t).of_le (Nat.le_of_lt (bound hθ))).jar_eq,
    ((h.jet t).of_le (bound hθ)).jar_eq]

variable [Engine]

lemma law [LocatorAPI] (hi : i.Law univ) : j.Law univ := by
  intro t ht
  rw [h.slots, LocatorAPI.field, h.lens, ← LocatorAPI.field]
  exact hi t ht

include hv hθ in
lemma dlaw [LocatorAPI] (hi : i.DLaw v univ) : j.DLaw w univ := by
  intro t ht
  have e := (hv.jet t).of_le (Nat.le_of_lt (bound hθ))
  have cw : ContDiffAt ℝ (depth θ) w.g (j.tip t) := by rw [h.tip]; exact e.left
  rw [hv.slots, LocatorAPI.dfield cw, h.lens, h.dlens hv hθ, ← LocatorAPI.dfield e.right]
  exact hi t ht

lemma play [EmitAPI] (p : ℤ → Page) : j.play cut P p = i.play cut P p := by
  funext t x
  rw [EmitAPI.play, EmitAPI.play, h.view]

include hv hθ in
lemma dplay [EmitAPI] (hP : 0 < P) (hi : i.Well cut univ) (p dp : ℤ → Page) :
    j.dplay w cut P p dp = i.dplay v cut P p dp := by
  funext t x
  rw [EmitAPI.dplay hθ hP p dp ((h.well hi).view (mem_univ t)),
    EmitAPI.dplay hθ hP p dp (hi.view (mem_univ t)), h.view, h.dview hv hθ]

end Twin
end Cusp.Input

/-! ## Application: patching the chamber -/

namespace Stab.Laser.Band
open scoped SmoothBranching.FilterAll
open SmoothBranching.Stab SmoothBranching.Stab.Laser

open Branching.Ultra SmoothBranching.Ultra Branching.Cusp SmoothBranching.Cusp Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.Weyl.Fast Cusp.Fast

variable {θ : Turf}

private lemma low (h : θ.Valid) : buffer θ + 1 ≤ θ.sound := by
  unfold buffer N Turf.sound
  upar at h.tower

section reg

variable {R : ℝ} {n n' : ℕ} {b c : Hy (Band θ)} {t : Hy (Take θ)}

private lemma ring (hb : Ringing R n b) (p : Patch t n' b c) (h : θ.sound ≤ n') :
    Ringing R n' c where
  per := p.per
  per_source := p.per_source
  source := p.source
  box := filter_all _ => (¡p.page).symm ▸ ¡hb.box
  page m := (hb.page m).congr (filter_all _ => (¡p.page).symm)
  slots := hb.slots.congr (filter_all _ => (¡p.slots).symm)
  u := (Ground.Iso_evValid.add (p.diff.iso_of_le h) hb.u).congr (filter_all _ => sub_add_cancel ..)

private lemma reg (hb : Ringing R n b) (hv : θ.Valid) :
    Ev (b.u.Class (buffer θ) univ) :=
  (hb.u.iso_of_le (low hv)).mem.mono fun ⟨_, hb⟩ => Ground.Iso_class hb isOpen_univ

end reg

section splice

private structure Splice (τ : Take θ) (b c : Band θ) : Prop where
  twin : Input.Twin (b.take τ).tip.tip (c.take τ).tip (b.take τ).tip
  well : (b.take τ).tip.Well τ.cut univ
  tape : c.tape = b.tape
  reg : (c.take τ).tip.Reg τ.cut univ

private lemma spliceOf {τ : Take θ} {b c : Band θ}
    (hb : (b.take τ).tip.Reg τ.cut univ)
    (hc : c.u.Class (buffer θ) univ) (hp : c.page = b.page) (hs : c.slots = b.slots)
    (ht : ∀ t, ∀ k ≤ buffer θ,
      iteratedFDeriv ℝ k c.u.uncurry ((b.take τ).tip.tip t) =
      iteratedFDeriv ℝ k b.u.uncurry ((b.take τ).tip.tip t)) :
    Splice τ b c :=
  have hw : Input.Twin (b.take τ).tip.tip (c.take τ).tip (b.take τ).tip :=
    ⟨rfl, hs, fun t => (EqJet.refl (hb.base.s.at (mem_univ _))).prodMk
      ⟨hc.at (mem_univ _), hb.base.u.at (mem_univ _), ht t⟩⟩
  ⟨hw, hb.toWell, by rw [tape_apply, tape_apply, hp],
    ⟨hw.well hb.toWell, hb.base.s, hc⟩⟩

variable {τ : Take θ} {b c : Band θ}

private lemma Splice.foot (s : Splice τ b c) (h : (b.take τ).Foot univ) :
    (c.take τ).Foot univ := by
  unfold Take.Foot
  rw [s.twin.footprint]
  exact h

variable [Engine]

private lemma Splice.cusp [EmitAPI] (s : Splice τ b c) :
    (c.take τ).cusp = (b.take τ).cusp := by
  change (c.take τ).tip.play τ.cut τ.P (fun _ => c.tape) = _
  rw [s.tape, s.twin.play]
  rfl

private structure Retain (τ : Take θ) (b c b₁ c₁ : Band θ) (p p' : ℤ → Page) : Prop where
  law : (c.take τ).tip.DLaw c₁.beat univ
  rem : c₁.u - b₁.u + b₁.drem (b.take τ) p = c₁.drem (c.take τ) p'

private lemma Splice.retain [EmitAPI] [LocatorAPI] (s : Splice τ b c)
    (hv : θ.Valid) (hp : 0 < τ.P)
    {b₁ c₁ : Band θ} {p p' : ℤ → Page} (e : p' = p)
    (hb : (b.take τ).tip.DLaw b₁.beat univ)
    (rb : b₁.u.Class (buffer θ) univ)
    (rc : c₁.u.Class (buffer θ) univ)
    (hs : c₁.slots = b₁.slots)
    (ht : ∀ t, ∀ k ≤ buffer θ,
      iteratedFDeriv ℝ k c₁.u.uncurry ((b.take τ).tip.tip t) =
      iteratedFDeriv ℝ k b₁.u.uncurry ((b.take τ).tip.tip t)) :
    Retain τ b c b₁ c₁ p p' := by
  have w : Input.Twin (b.take τ).tip.tip c₁.beat b₁.beat :=
    ⟨rfl, hs, fun t => (EqJet.refl contDiffAt_const).prodMk
      ⟨rc.at (mem_univ _), rb.at (mem_univ _), ht t⟩⟩
  have d : c₁.dcusp (c.take τ) p' = b₁.dcusp (b.take τ) p := by
    change (c.take τ).tip.dplay c₁.beat τ.cut τ.P (fun _ => c.tape) p' = _
    rw [s.tape, e, s.twin.dplay w hv hp s.well]; rfl
  exact ⟨s.twin.dlaw w hv hb, by
    unfold drem
    rw [d, ← add_sub_assoc, sub_add_cancel]⟩

end splice

variable [Engine]

private lemma splice {τ : Take θ} {R : ℝ} {n n' : ℕ} {b c : Hy (Band θ)}
    {z : Hy (Set (V 4))} (hb : Chair τ R n b z)
    (hv : θ.Valid) (h : θ.sound ≤ n') (p : Patch (b.take τ) n' b c) :
    Ev (Splice τ b c) :=
  have hc := reg (ring hb.toRinging p h) hv
  filter_all _ => spliceOf ¡hb.reg ¡hc ¡p.page ¡p.slots ¡p.tip

variable [LocatorAPI] [EmitAPI]

theorem makeChange : ChangeAPI where
  chair_change hb hv _ h h' p eqn :=
    have s := splice hb hv h p
    { toRinging := ring hb.toRinging p h
      reg := s.mono fun s => s.reg
      law := filter_all _ => (¡s).twin.law ¡hb.law
      foot := filter_all _ => (¡s).foot ¡hb.foot
      eqn := eqn
      rem := (Ground.Iso_evValid.add p.diff (hb.rem.iso_of_le h')).congr (s.mono fun s => by
        unfold Take.rem
        rw [s.cusp, ← add_sub_assoc]
        exact congrArg (· - _) (sub_add_cancel _ _)) }
  follow_change hb hb₁ hv hp h h' p p₁ ht eqn := by
    have r := ring hb₁.toRinging p₁ h
    have s := splice hb hv h p
    have e : Ev (Retain ..) :=
      filter_all _ => (¡s).retain hv hp ¡ht ¡hb₁.law ¡(reg hb₁.toRinging hv) ¡(reg r hv)
        ¡p₁.slots ¡p₁.tip
    exact
      { toRinging := r
        law := e.mono fun e => e.law
        rem := (Ground.Iso_evValid.add p₁.diff (hb₁.rem.iso_of_le h')).congr
          (e.mono fun e => e.rem)
        eqn := eqn }

theorem makeStint : StintAPI where
  chair_cusp hb hv _ h _ p := (splice hb hv h p).mono fun s => s.cusp
  stint_change hb hb₁ hv hp h h' p p₁ ht eqn := by
    have s := splice hb hv h p
    have hn := Nat.le_sub_one_of_lt (low hv)
    have e : Ev (Retain ..) :=
      filter_all _ => (¡s).retain hv hp ¡ht ¡hb₁.law ((¡hb₁.reg).of_le hn)
        ((¡p₁.reg).of_le hn) ¡p₁.slots ¡p₁.tip
    exact
      { per := p₁.per
        per_source := p₁.per_source
        box := filter_all _ => (¡p₁.page).symm ▸ ¡hb₁.box
        page := fun m => (hb₁.page m).congr (filter_all _ => (¡p₁.page).symm)
        source := p₁.source
        u := fun M => (Ground.Iso_evValid.add ((p₁.diff M).iso_of_le h) (hb₁.u M)).congr
          (filter_all _ => sub_add_cancel ..)
        slots := fun M => (hb₁.slots M).congr (filter_all _ => (¡p₁.slots).symm)
        reg := p₁.reg
        law := e.mono fun e => e.law
        rem := fun M => (Ground.Iso_evValid.add (p₁.diff M) ((hb₁.rem M).iso_of_le h')).congr
          (e.mono fun e => e.rem)
        eqn := eqn }

end Stab.Laser.Band
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Band.makeChange Stabilization.Branching.Stab.Laser.Band.makeStint

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
