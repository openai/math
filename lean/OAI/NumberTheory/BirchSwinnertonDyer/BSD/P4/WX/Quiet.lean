module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Spectator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG

/-!
# The quiet spectator criterion for boxes

Soundness of a rooted forest when every non-selected axis is quiet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat LegTwist

variable {C : Context} {W : WX C}
variable {g : Glass C.R} {leg : Bool}

namespace Box

/-- A quiet axis: away from cuts, incident to no seam, no leg twist,
with sufficient pole width for the margin. -/
structure Quiet (x : W.Box) (i : W.I) : Prop where
  away : Away x.ps i
  seam (j) : x.d.twist.seam i j = 0
  leg : x.d.leg i = 0
  width (a) : (x.w a).margin C.model.cost i ≤ mass (x.d.twist.pole i) a

variable {x : W.Box} {i : W.I}

lemma Quiet.cut (hq : x.Quiet i) {p : Cut W.T} (hp : i ∉ p.val.live 0) :
    (x.cut p).Quiet i :=
  ⟨Away.cons.mpr ⟨hp,hq.away⟩,hq.seam,hq.leg,hq.width⟩

lemma Quiet.shift (hq : x.Quiet i) {e : W.T} (he : i ∉ e.live 0) :
    (x.shift e).Quiet i := by
  obtain ⟨p,s,l⟩ := (notMem_live ..).mp he
  exact ⟨hq.away, by simp [hq.seam,s], by simp [hq.leg,l], by simpa [p] using hq.width⟩

lemma quiet_rectangle (X : W.Tray) (d : W.I → W.P) (ha : Away X.ps i)
    (hd : ∀ a, (X.w a).margin C.model.cost i ≤ mass (d i) a) :
    (X.box (rectangle d)).Quiet i :=
  ⟨ha,fun _ => rfl,rfl,hd⟩

lemma Quiet.margin (hq : x.Quiet i) (hw : W.Valid x.w)
    (l : W.I → W.L) (hl : l i = x.d.leg i) :
    W.margins hw l i ≤ x.d.twist.width i := by
  have wi : x.d.twist.width i = mass (x.d.twist.pole i) := by
    rw [Twist.width_def]
    simp [SeamTuple.offset,hq.seam]
  intro a
  simpa only [margins, Leg.sliceMargin_apply, hl, hq.leg, ClosedLeg.zero_apply, Leg.margin_zero,
    add_zero, wi] using hq.width a

end Box

variable {x : W.Box} {vs : List W.I}

/-- Upper forest bound counting selected axes as well as all quiet
axes. -/
lemma Loose.upper_quiet (hl : W.Loose g leg) (hw : W.Valid x.w)
    (f : W.Rooted leg x.ps vs) {U : Set W.I} (hq : ∀ i ∈ U, i ∉ vs → x.Quiet i) :
    ((KSlot (RΓ (W.XG g x.w)) x.ps).obj x.d).IsLE (Nat.card W.I - (U.ncard : ℤ)) :=
  (hl.flex hw).upper_away f _ (fun _ m n => (hq _ m n).away)
    (fun _ m n _ _ => (hq _ m n).seam _)
    (fun _ m n => (hq _ m n).margin hw)

/-- Soundness of the forest slot when all spectators are quiet. -/
lemma Loose.soundG_quiet (hl : W.Loose g leg) (hw : W.Valid x.w)
    (f : W.Rooted leg x.ps vs) (hq : ∀ i ∉ vs, x.Quiet i) :
    x.SoundG g := by
  have b : x.BlankG g := hl.blankG hw f.forest
  refine ⟨b,b.regular.concentrated_iff.mpr ?_⟩
  simpa using hl.upper_quiet hw f (U := Set.univ) (fun i _ => hq i)

lemma Box.sound_quiet (hw : W.Valid x.w)
    (f : W.Rooted false x.ps vs) (hq : ∀ i ∉ vs, x.Quiet i) :
    x.Sound :=
  (W.loose_ord _).soundG_quiet hw f hq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
