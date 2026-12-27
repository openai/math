module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Launch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Paint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.ImprintInk

/-!
# The global moves, writing their intended profiles
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

variable {C : Context}

namespace WX.Pose.Lays

open Ribbon

variable {W : WX C}
variable {p q : W.Pose} {X Y : W.α → Ribbon}
variable {hx : p.Lays X} {hy : q.Lays Y}
variable {r : W.α → Ration} {d} {f : Stem hx hy d}
variable {φ : ∀ i, (X i).Signal (Y i)}

namespace Produces

variable (h : hx.Produces hy r f φ)
include h

lemma writes (i) : Writes (send C (X i) (Y i) (φ i)) (φ i) := by
  obtain ⟨_,_,hp⟩ := h
  exact Writes.on_send (imprint_iff.mp (hp i))

lemma sail : hx.Sail hy r (fun i => send C (X i) (Y i) (φ i)) f := by
  obtain ⟨_,s,hp⟩ := h
  exact s.congr fun i => Writes.eq_send (imprint_iff.mp (hp i))

end Produces
end WX.Pose.Lays

namespace Ribbon
open WX

variable {X Y : Ribbon}

lemma Valid.in_pair {P : Prop} (hx : X.Valid C) (hy : Y.Valid C)
    (h : ∀ {W : WX C} [Nonempty W.α] [Subsingleton W.α] {p q : W.Pose},
      p.Lays (fun _ => X) → q.Lays (fun _ => Y) → P) : P := by
  obtain ⟨v,c,d⟩ := (hx.block.covers.and hy.block.covers).exists
  have : Nonempty v.w.α := ⟨v.i⟩
  have := c.one
  obtain ⟨_,x⟩ := c.lays hx
  obtain ⟨_,y⟩ := d.lays hy
  exact h x y

lemma Valid.in_one {P : Prop} (hx : X.Valid C)
    (h : ∀ {W : WX C} [Nonempty W.α] [Subsingleton W.α] {p : W.Pose},
      p.Lays (fun _ => X) → P) : P :=
  hx.in_pair hx fun x _ => h x

lemma Switch.manifest (s : X.Switch Y) (hx : X.Valid C) (hy : Y.Valid C)
    {f} (a : (Ration.switch X Y).Admits f) :
    Link C X Y ∧ (res C X Y).Fits f := by
  apply hx.in_pair hy
  intro _ _ _ _ _ x y
  have h := x.produce_go y (fun _ => s)
  exact ⟨(h.writes Classical.ofNonempty).link s.shape,h.sail.fits Classical.ofNonempty a⟩

lemma Switch.basic_manifest (s : X.Switch Y) (hx : X.Valid C) (hy : Y.Valid C) :
    Link C X Y ∧ (res C X Y).Fits (X.switchFee Y) :=
  s.manifest hx hy (Ration.switch X Y).spec

lemma Reset.manifest {v} (s : X.Reset Y v) (hx : X.Valid C) (hy : Y.Valid C) :
    Link C X Y ∧ (res C X Y).Fits (X.resetShift Y v) := by
  apply hx.in_pair hy
  intro _ _ _ _ _ x y
  have h := x.produce_reset y (Places.const _ v) (fun _ => s)
  exact ⟨(h.writes Classical.ofNonempty).link (by rw [s.coeff]),
    h.sail.fits Classical.ofNonempty (Ration.reset X Y v).spec⟩

lemma paints_manifest (hx : X.Valid C)
    {x y : Wrd Unit} {f} (h : Wrd.Unary x y f) :
    Paints C (X.tag x) (X.tag y) f := by
  apply hx.in_one
  intro W _ _ _ z
  have l : W.b.Light := Log.Budget.light_finite _
  have a := (z.tag (.const _ x) (.inl l)).produce_unary
    (z.tag (.const _ y) (.inl l))
    (fun _ => h) ((h.ctrl _).works l _)
  exact ⟨a.writes Classical.ofNonempty, a.sail.fits Classical.ofNonempty Ration.free.spec⟩

end Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
