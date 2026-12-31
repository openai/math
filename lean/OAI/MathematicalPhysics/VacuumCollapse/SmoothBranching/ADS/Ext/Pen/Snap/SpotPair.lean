module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkKit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Offset changes in a plain snapshot

See bchirp (badge, slotting, tile clock). Without tiling the offset
can still be varied. Here are some facts about readings in that case;
including invariance of the hard-phase representative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Snap

set_option autoImplicit false

@[expose] public section

noncomputable section

open DSL ZoomCalc

variable [Zoom] {s : Staff}

/-- When plain and untiled, change even the offset.
This can also be used with no change for any snapshot. -/
structure SpotPair (p : Snap s K) (q q' : Spot) : Prop where
  a : q.a = q'.a
  t : q.t = q'.t
  cases : q = q' ∨ (p.stave.tiled = false ∧ ∀ e, (p.wing e).Plain)

namespace SpotPair

theorem refl (p : Snap s K) (q : Spot) : p.SpotPair q q :=
  ⟨rfl, rfl, Or.inl rfl⟩

variable {p : Snap s K} {q q' : Spot} (h : p.SpotPair q q')
include h

theorem l : q.l = q'.l := congrArg Prod.fst h.a
theorem r : q.r = q'.r := congrArg Prod.snd h.a

theorem slide (t) : p.SpotPair (q.slide t) (q'.slide t) :=
  ⟨Prod.ext h.l rfl, h.t, h.cases.imp_left (congrArg (Spot.slide · t))⟩

private theorem offset : p.stave.offset q.z = p.stave.offset q'.z := by
  rcases h.cases with rfl | ⟨ht, -⟩
  · rfl
  · simp [Stave.offset, ht]

variable (e : Bool)

theorem face : p.face e q ↔ p.face e q' := by
  unfold Snap.face
  rw [h.a]
  constructor
  · exact fun f => ⟨⟨f.shine, h.offset ▸ f.offset⟩, f.canvas⟩
  · exact fun f => ⟨⟨f.shine, h.offset.symm ▸ f.offset⟩, f.canvas⟩

theorem stave_glow : p.stave.glow e q.z q.l = p.stave.glow e q'.z q'.l := by
  unfold Stave.glow
  rw [h.offset, h.l]

theorem wing_hit : (p.wing e).hit q.z q.a = (p.wing e).hit q'.z q'.a := by
  rcases h.cases with rfl | ⟨-, hg⟩
  · rfl
  · unfold Wing.hit Wing.enter
    rw [h.a, (hg e).skew]; rfl

theorem hit : p.hit e q = p.hit e q' := h.wing_hit e

theorem u : (p.wing e).u q.z q.l = (p.wing e).u q'.z q'.l := by
  rcases h.cases with rfl | ⟨-, hg⟩
  · rfl
  · rw [h.l, (hg e).u q.z, (hg e).u q'.z]

theorem clkM : p.clkM e q = p.clkM e q' := by
  unfold Snap.clkM Wing.mask
  rw [h.t, h.u e, h.l]

theorem w : (p.wing e).w q.z q.a = (p.wing e).w q'.z q'.a := by
  rcases h.cases with rfl | ⟨-, hg⟩
  · rfl
  · rw [h.a, (hg e).w q.z, (hg e).w q'.z]

theorem jac : (p.wing e).jac q.z q.a = (p.wing e).jac q'.z q'.a := by
  rcases h.cases with rfl | ⟨-, hg⟩
  · rfl
  · rw [h.a]
    unfold Wing.jac
    congr 1
    funext i j
    exact congrFun (difZ_congr_line (Filter.Eventually.of_forall (fun _ => by
      unfold Wing.hit Wing.enter
      rw [(hg e).skew]; rfl))) i

theorem opt : (p.wing e).opt q.z q.a = (p.wing e).opt q'.z q'.a := by
  rcases h.cases with rfl | ⟨-, hg⟩
  · rfl
  · rw [h.a]
    unfold Wing.opt
    funext i
    exact difZ_congr_line (Filter.Eventually.of_forall fun _ =>
      ((congrFun ((hg e).u _) _).trans (congrFun ((hg e).u _) _).symm))

theorem pol : (p.wing e).pol q.z q.a = (p.wing e).pol q'.z q'.a := by
  rcases h.cases with rfl | ⟨-, hg⟩
  · rfl
  · rw [h.a, (hg e).pol q.z, (hg e).pol q'.z]

theorem frame (δ) : (p.wing e).frame δ q.z q.a = (p.wing e).frame δ q'.z q'.a := by
  simp only [Wing.frame, Wing.adapt, h.jac, h.opt]

theorem screen (g δ) :
    (p.wing e).screen g δ q.z q.a = (p.wing e).screen g δ q'.z q'.a := by
  simp only [Wing.screen, Wing.metric, h.frame, h.wing_hit]

variable (i : s.Lane)

theorem l0 : (p.badge e i q).l0 = (p.badge e i q').l0 := by
  unfold badge; rw [h.l, h.t]; rfl
theorem v0 : (p.badge e i q).v0 = (p.badge e i q').v0 := by
  unfold badge; rw [h.l, h.t]; rfl
theorem badge_glow : (p.badge e i q).glow = (p.badge e i q').glow := by
  unfold badge; rw [h.l, h.t]; rfl

theorem live : p.live e i q ↔ p.live e i q' := by
  unfold Snap.live badge
  rw [h.face e, h.l, h.t]
  exact and_congr Iff.rfl
    ⟨fun g => ⟨g.trust, g.v, g.r⟩, fun g => ⟨g.trust, g.v, g.r⟩⟩

theorem mix : p.mix e i q = p.mix e i q' := by
  simp only [Snap.mix, h.l0, h.v0]

theorem travel (v) : p.travel e i v q = p.travel e i v q' := by
  rcases h.cases with rfl | ⟨-, hg⟩
  · rfl
  · simp only [Snap.travel, h.u, h.w]
    rw [(hg e).u (p.badge e i q).z0, (hg e).u (p.badge e i q').z0,
      h.l0, h.l]

theorem rep (m) : p.rep e i m q = p.rep e i m q' := by
  simp only [Snap.rep, copy, phase, phases, weights, h.mix, h.travel]

theorem sample_snd : (p.sample e i q).2 = (p.sample e i q').2 := by
  unfold sample
  dsimp only
  split
  · exact h.a
  · rw [h.l0, h.v0]

local notation "g" => p.record e i q
local notation "g'" => p.record e i q'

theorem leg : (g).leg = (g').leg := by simp only [record, h.l0, h.v0]
theorem psi : (g).psi = (g').psi := by
  change (p.badge e i q).psi = (p.badge e i q').psi
  unfold badge; rw [h.l, h.t]; rfl
theorem flare : (g).flare = (g').flare := by simp only [record, h.sample_snd]

private theorem ink {u : Ink K KC} (hu : p.Periodic u) (l : s.Lane) (b n) :
    u l b n (g).take = u l b n (g').take := by
  rcases h.cases with rfl | ⟨ht, -⟩
  · rfl
  · simp only [record, h.sample_snd, hu.plain _ _ _ _ _ ht]

theorem dial (f : Fog s) (hf : p.Periodic f.trial) (n d) :
    (g).dial f n d = (g').dial f n d := by
  simp only [Glyph.dial, Glyph.twist, Glyph.trial, Glyph.mark, h.flare,
    h.leg, h.psi, h.ink _ _ hf]

theorem extra (f : Fog s) (n) (u : Ink K KC) (hu : p.Periodic u) (j) :
    (g).extra f n u j = (g').extra f n u j := by
  simp only [Glyph.extra, Glyph.spot, Glyph.mark, h.flare, h.leg, h.psi,
    h.ink _ _ hu]

end SpotPair

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Snap
