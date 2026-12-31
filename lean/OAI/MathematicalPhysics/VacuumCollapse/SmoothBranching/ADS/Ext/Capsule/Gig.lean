module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Gig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Capsule.Film
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice

/-!
# Aperture for W and Z

User lemma for angular improvement of the compact reaction.
We apply the aperture theorem over the played theater of a gig at
a single or twin degree. See `Film` for the strategy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Capsule

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Pen
open Credit (Venue Item zone)
open WZ (Gig)

variable [Request] [Design] [Forecast] [Press] [Chief]

class GigTheory : Prop where
  /-- Canonical optical responses W, Z have priced extensions
  to a large angular domain. -/
  angles [Zoom] {e : Venue} {g : Gig e} {l w f} (h : g.Play l w f)
    (v θ) (t : Clock Tone.Tick) {i x z a d} :
    let p := g.snap v
    let fr := (p.stave.wing i).poseFrame p.nom d z a
    let wide := Wide p.scale fr (p.lamp g.key zone x fr)
    (p.stave.wing i).Places i (t 0) x z a →
    z ∈ g.gear.band (1 / 10) (9 / 10) →
    fr.Test g.gear.b →
    (∀ neg, wide (g.value w - WZ.Gig.fee e.y)
      (fun u => g.W f neg v θ t (x, u))) ∧
    (g.hot → wide (2 * g.value w - WZ.Gig.fee e.y)
      (fun u => g.Z f v θ t (x, u)))

omit [Request] [Design] [Forecast] [Press] [Chief] in
private theorem cheap [Zoom] {L f ok p q Y} (h : Wide L f ok p Y) (e : q ≤ p) :
    Wide L f ok q Y where
  extend δ hδ :=
    let ⟨U, l, a, r, k⟩ := h.extend δ hδ
    ⟨U, l, a, r.mono e, k⟩

open WZ.Gig (Theater cost fee)

theorem makeGigTheory [Theory] [WZ.GigTheory] : GigTheory where
  angles := by
    intro _ e g l w f h v θ t i x z a d p fr wide place band test

    -- Use the gig's played score, which looks just at this pen.
    obtain ⟨s, S⟩ := h.success.theater
    let b : Credit.Parcel.Case := (0, fun _ => v)
    let F : Film _ _ _ _ _ := {
      H := s.H
      L := s.L
      G := s.G
      k := s.k
      b := b
      τ := s.τ
      w := cost e
      key := g.key
      snaps := g.liberated
      r := g.gear
      hard := g.hard
      mask := g.mask
      tile := g.tileClock
      θ := g.atClocks θ t }
    have port : F.Y = zone := S.port b
    have play : F.Play := {
      played := S.played
      plan := S.price
      funds := S.funds b
      fee := by
        show e.y.pen g.cell 900000 ≤ cost e
        yearprice []
      lead := S.lead b
      illum := port.symm ▸ S.illum b
      wide := port.symm ▸ S.wide
      first := g.hard_first
      second := g.mask_second
      tile _ k := congrFun (k _ g.mask_tile) 0
      hard := S.hard
      mask := S.mask }

    -- Choose tile placement. The liberated snap in F changes
    -- warp guards but doesn't affect pose frame, slit or scale.
    have place' : (F.p.stave.wing i).Places i F.ct x z a := by
      rw [show F.ct = t 0 from congrFun (g.at_tile θ t) 0]
      exact ⟨place.lit, place.leaf, place.hit⟩

    -- Wide extension in either degree, charging the fee.
    have extend (n) (A : ℝ)
        (hn : n ≠ 0 ∧ n ∈ s.τ.D ∧ A - fee e.y / 2 ≤ s.τ.p n) :
        wide (A - fee e.y)
          (fun u => (g.score v).trailing (g.request f v) g.cut n
            (g.atClocks θ t, x, u)) := by
      have k := (Theory.wide play place' band (d := d) test n hn.2.1 hn.1).2
      rw [port, Film.trailing, show F.score = g.score v from S.score b,
          show F.ink = g.request f v from S.request b] at k
      apply cheap k
      show A - fee e.y ≤ s.τ.p n - 100 * cost e
      yearprice [hn.2.2]

    exact ⟨fun neg => extend _ _ (S.single neg), fun hot => extend _ _ (S.twin hot)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Capsule.makeGigTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Capsule
