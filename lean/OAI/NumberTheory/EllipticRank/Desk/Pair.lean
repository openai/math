module
public import OAI.NumberTheory.EllipticRank.Desk.Connection
public import OAI.NumberTheory.EllipticRank.Dense.Sleeve

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}

/-- Index set for tube outputs (and digit packing in guards). -/
@[implicit_reducible] def K := z.M.Ports
instance midK : View.mid.level.Small z.K :=
  Scale.small_hFin (by trop [z.ports_mod])
instance highK : View.high.level.Small z.K := midK z |>.mono (by trop)
abbrev sockets := z.line.pow z.K

theorem runs_jingle (i : z.K) :
    z.line.Runs z.box (z.H.jingle i) (z.M.jingle i) :=
  z.link_vx (z.H.parcel_pass z.upper.stage i)

attribute [local implicit_reducible] Params.ports Params.loft Plates.jingle Params.basic Params.bigger
theorem runs_parcel :
    z.sockets.Runs z.box (z.H.parcel z.H.ports) (z.M.parcel z.M.ports) := by
  unfold Plates.parcel
  exact Relay.Runs.copi (I := z.K) (p := z.line) (q := z.box)
    (a := fun i => z.H.jingle i) (b := fun i => z.M.jingle i) z.runs_jingle

theorem runs_unsay : z.box.Runs z.sockets z.upper.unsay z.lit.unsay :=
  z.runs_parcel.inverse (Hom.ext fun _ => by simp [Marquee.unsay]) (Hom.ext fun _ => by simp [Marquee.unsay])

theorem runs_choice (hs : z.M.Extra s) (tag : Hy (Fin 4)) (j : ℕˢ) :
    z.box.Runs (z.link (z.lit.matinee hs))
      (Marquee.branchChoice (z := z.H) z.ribbon s tag j)
      (Marquee.branchChoice (z := z.M) z.ribbon s tag j) := by
  unfold Marquee.branchChoice
  have h := z.link_ev hs z.lit.stage
  by_cases e : tag = std 3 ∧ z.M.Live s
  · rw [ite_eq_left (show tag = std 3 ∧ z.H.Live s from e), ite_eq_left e]
    exact (z.link_br e.2 (z.ribbon.gate_cheap j)).comp h
  · rw [ite_eq_right (show ¬(tag = std 3 ∧ z.H.Live s) from e), ite_eq_right e]
    exact h

theorem runs_pick (tag : Hy (Fin 4)) (pad : z.M.paddles) (j : ℕˢ) (s : Slot) (i : z.K) :
    z.line.Runs z.box (z.upper.pick z.ribbon tag pad j s i) (z.lit.pick z.ribbon tag pad j s i) := by
  unfold Marquee.pick
  by_cases h0 : tag = std 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    exact z.link_ad pad
  rw [ite_eq_right h0,ite_eq_right h0]
  by_cases h : tag ≠ std 1 ∧ z.M.Extra s
  · rw [ite_eq_left (show tag ≠ std 1 ∧ z.H.Extra s from h), ite_eq_left h]
    exact (z.link_vx (z.upper.session h.2)).comp ((z.runs_choice h.2 tag j).comp (z.runs_jingle i))
  · rw [ite_eq_right (show ¬(tag ≠ std 1 ∧ z.H.Extra s) from h), ite_eq_right h]
    exact z.link_vx (z.H.notch_pass z.upper.stage (by trop [z.H.toParams.ports_bounds]) j)

theorem runs_select (a : z.M.Selector notches rowCount) :
    z.line.Runs z.box
      (z.upper.select z.ribbon notches rowCount a)
      (z.lit.select z.ribbon notches rowCount a) :=
  z.runs_pick (ifst a) (ifst (isnd a)) (hval (ifst (isnd (isnd a))))
    (Bench.chair (ifst (isnd (isnd (isnd a))))) (isnd (isnd (isnd (isnd a))))

/-- Powered high guards transfer to middle guards. -/
theorem runs_guard (a : z.Guards) : z.line.Runs z.line (z.guard a) (z.shadow a) :=
  (Relay.Runs.eval z.line (I := z.K) (isnd a)).comp (z.runs_unsay.comp (z.runs_select (ifst a)))

attribute [local implicit_reducible] Params.cuff

variable {c : Quote} (h : z.M.Client c)

theorem upstairs : z.M.Client c → z.H.Client c := id

abbrev columnRel :=
  ((z.link (h.wide rfl).1.width).pow Quota).prod (z.link (h.wide rfl).2.width)
abbrev center := z.link h.live.mu
abbrev extra := z.link (z.lit.cuff_width h)
/-- Relay for the source of a tube. -/
abbrev loadRel : Relay z.chute Chorus (z.H.Load c) (z.M.Load c) :=
  (z.columnRel h).prod (z.extra h)

theorem runs_close : ((z.center h).prod (z.extra h)).Runs z.box (z.H.closeUp c) (z.M.closeUp c) :=
  (z.link_vx ((z.upstairs h).live.mu.pass z.upper.stage
    (by trop [(z.upstairs h).live.offstage.ports]))).copair
    (z.link_vx (z.H.pass_cursor (by trop) (z.upper.cuff_width (z.upstairs h)) z.upper.stage
      (show c.s.mu + z.H.cuff c ≤ₐ[_] _ from by unfold Params.cuff; trop)))

theorem runs_issue {f : z.M.Cart} (hf : z.M.Filled c f) :
    (z.columnRel h).Runs (z.center h) (z.H.issueCols c f) (z.M.issueCols c f) := by
  have nx := z.link_ev h.live.offstage (h.wide rfl).1.width
  have ny := z.link_ev h.live.offstage (h.wide rfl).2.width
  unfold Plates.issueCols Plates.emitCols
  refine (Relay.Runs.neg (Relay.Runs.copi (fun i => ?_) (by legal) (by legal))).copair ny
  exact (z.link_br h.live ((hf i).cheap h (h.wide rfl).2)).comp nx

/-- Powered high tubes transfer to middle tubes. -/
theorem runs_tube {f : z.M.Cart} (hf : z.M.Filled c f) :
    (z.loadRel h).Runs z.sockets (z.upper.tube c f) (z.lit.tube c f) := by
  unfold Marquee.tube
  exact z.runs_unsay.comp ((z.runs_close h).comp ((z.runs_issue h hf).prod
    (Relay.Runs.id (z.extra h))))

end Roost
end OAI.NumberTheory.EllipticRank.Desk
