module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Zip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Rig
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Lobby
public import OAI.NumberTheory.Langlands.LatticeModifications.TillLink

/-!
# Changing to paid headings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT _root_.CategoryTheory DG Lab Supply

variable {I D E ι κ : Type} {M : Machine I} [AddCommGroup D] [AddCommGroup E]
    {σ : Type}

def Pattern.idle (p : Pattern σ D) (E : Type) [AddCommGroup E] : Pattern σ E :=
  ⟨p.face, p.index, p.dim, p.width, fun _ => 0⟩

variable (X : Lobby M D ι) (Y : Lobby M E κ) (g : Grove M)

abbrev unlock (eff : Y.edict.head.eff 0) :
    (X.issue g).seeds.Map (Y.issue g).seeds :=
  (Graph.Map.id g.graph).box (relief.reindex 0 (fun _ _ => eff))

variable [Fintype σ]

/-- Same grove and ink, from the bare stencil to its paid counterpart. -/
structure Dart (p : Pattern σ D) where
  ink : ∀ i, Ink σ (M.R i)
  t : I → Print
  a : Allow M D
  b : Allow M E
  open_ : Y.edict.head.eff 0
  -- tie left parameters
  live {w d} : X.edict.head.live w d → Y.edict.head.live w 0


namespace Dart
variable {X Y} {p : Pattern σ D} (z : Dart X Y p)

abbrev login := unlock X Y g z.open_
abbrev left : Rig p (X.issue g) (X.issue g).seeds :=
  ⟨.id _,z.ink,z.t,z.a⟩
abbrev right : Rig (p.idle E) (Y.issue g) (X.issue g).seeds :=
  ⟨z.login g,z.ink,z.t,z.b⟩

private def zed (I D E : Type) [AddCommGroup D] [AddCommGroup E] :
    Entry I D →+ Entry I E where
  toFun e := ⟨e.width, e.year, 0⟩
  map_zero' := rfl
  map_add' _ _ := Entry.ext rfl rfl (zero_add _).symm

private lemma plate (x t) :
    zed I D E ((z.left g).leg.plate x t).tag = ((z.right g).leg.plate x t).tag := by
  simp only [Leg.plate, Abacus.plate, Abacus.start, Sheet.mul_tag, map_add]
  congr 1
  change zed I D E (Atlas.tag 0 (p.ray I) t.level) =
    Atlas.tag 0 ((p.idle E).ray I) t.level
  simp only [Atlas.tag, map_add, map_zero, map_sum]
  rfl

variable {z g}

private lemma thru {x t} (h : (z.left g).leg.roll.live x t) :
    (z.right g).leg.roll.live x t := by
  change Y.edict.head.Live ((z.right g).leg.plate x t).tag
  rw [← plate]
  exact z.live h


section Compare

variable (a : (z.left g).leg.Safe) (b : (z.right g).leg.Safe)
include a b

private lemma neighbors {x t} (h : (z.left g).leg.roll.live x t) :
    Neighbors (z.left g).leg.desk (z.right g).leg.desk
      ((z.left g).leg.plate x t) ((z.right g).leg.plate x t).tag :=
  let e := z.plate g x t
  ⟨congrArg Entry.yaw e.symm, congrArg Entry.width e, congrArg Entry.year e,
    a.ready _ _ h, b.ready _ _ (thru h)⟩

private theorem clears (j : Zip (z.left g).leg.desk (z.right g).leg.desk) :
    Roll.Faired X.reader.heart Y.reader.heart
      (z.left g).leg.roll (z.right g).leg.roll 1 1 1 := by
  refine ⟨_,_,_,_,_,j.scaleL,j.scaleR,one_pos,one_pos,⟨?_⟩,by simp⟩
  exact {
    live := thru
    iso _ _ h :=
      let w := j.iso (neighbors a b h)
      ⟨w.hom,w.inv,w.hom_inv,w.inv_hom⟩
    test x _ _ f hu hv := j.natural (neighbors a b hu) (neighbors a b hv)
      (a.nav x f hu hv) (b.nav x f (thru hu) (thru hv))
    edge e t hu hv := by
      have l := a.stroke e t hu hv
      have r := b.stroke e t (thru hu) (thru hv)
      cases e <;> exact j.natural (neighbors a b hu) (neighbors a b hv) l r
  }


end Compare
end Dart

namespace Rig
variable {p : Pattern σ D} {P : Playbill M D ι} {G : Graph}

abbrev stencil (_ : Rig p P G) := P.edict.stencil 0 (p.ray I)

/-- Ingredients to run at the final marker (no spanning assumption). -/
structure Fixed (r : Rig p P G) : Prop where
  stocked : ∃ n, P.Stocked n
  clutch : Clutch P r.allow
  funds : p.Funds P.edict r.ink
  slip : p.Slip P.edict r.t
  fit : Pass.Full P.edict.st r.marker

theorem Fixed.valid [Forge.DialLaw] {r : Rig p P G} (h : r.Fixed) :
    r.leg.count.Valid P r.stencil 1 r.seed := by
  obtain ⟨_, k⟩ := h.stocked
  have c := h.funds.calibrated h.slip.layout k.basic
  refine ⟨⟨one_pos,h.slip.scaled h.funds,fun t => ?_,fun x => ?_⟩, c⟩
  · have u := (c.accepts t).usage
    exact h.fit _ u.toAllowed u.spare
  · have u := (k.parcel (r.seed.obj x)).usage
    exact h.fit _ u.toAllowed u.spare

end Rig


namespace Dart
variable {X Y} {p : Pattern σ D} {g} {L : Lab ι}

theorem aim [Forge.DialLaw] (z : Dart X Y p)
    (a : (z.left g).Fixed) (b : (z.right g).Fixed)
    (full : (z.left g).stencil.Covers L)
    (entered : (z.left g).stencil.route.Enters (orthant σ) (X.issue g).test.cone)
    {r : Route ι κ}
    (route : ∀ w, (z.right g).stencil.route w = r ((z.left g).stencil.route w))
    (j : Zip (z.left g).leg.desk (z.right g).leg.desk) :
    Nonempty (TillLink (X.issue g) (Y.issue g) (z.login g) L r 1) := by
  obtain ⟨_, k⟩ := a.stocked
  exact ⟨{
    σ := σ
    d := p.dim
    s := (z.left g).stencil
    t := (z.right g).stencil
    route
    covers := full
    a := _
    b := _
    x := 1
    y := 1
    src := a.valid
    tgt := b.valid
    high := a.valid.high k entered
    faired := clears (a.clutch _ _ _ a.valid) (b.clutch _ _ _ b.valid) j
  }⟩

end Dart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
