module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Cable
public import OAI.NumberTheory.EllipticRank.Flux.OrePi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape
  FQ.Input.reg FQ.Input.many Performance.padWire Performance.rawWire
open scoped OAI.NumberTheory.EllipticRank.FQ

namespace Run
variable (z : Run) {R S T : z.Reg}

@[internal] def Cue (x : z.Pool R) : Prop := ℙᵖ(P.Cue x)

/-- Bundle of plain primitives obeying the size guard. -/
structure Feed (x : z.Pool R) : Prop where
  fine : z.feed.Fine x
  cue : z.Cue x

/-- Ingot of a bundle. -/
abbrev rc (x : z.Pool R) : z.C.Zone R := z.press.ingot x

abbrev combine (x : z.Pool R) (y : z.Pool S) : z.Pool (Knobs.prod (K := z.feed.knobs) R S) :=
  z.feed.prodOre x y

@[legal] theorem legal_combine : Legal (@combine z) := by unfold combine; legal

lemma feed_lot (k) : z.Feed (z.lot k) :=
  ⟨z.lot_fine k, by gstd; exact P.cue_lot F k⟩

@[internal] def Projects (x : z.Pool R) (y : z.Pool S) (f : z.Via R S) : Prop :=
  ★(FQ.Projects x y f)

lemma projects_id (x : z.Pool R) : z.Projects x x (Knobs.id (K := z.feed.knobs) R) := by
  standardize; exact FQ.Projects.refl x

lemma projects_fst (x : z.Pool R) (y : z.Pool S) :
    z.Projects (z.combine x y) x (Knobs.fst (K := z.feed.knobs) ..) := by
  standardize; exact FQ.Projects.fst x y

lemma projects_snd (x : z.Pool R) (y : z.Pool S) :
    z.Projects (z.combine x y) y (Knobs.snd (K := z.feed.knobs) ..) := by
  standardize; exact FQ.Projects.snd x y

section
variable {z} {x : z.Pool R} {y : z.Pool S}

lemma Feed.combine (h : z.Feed x) (g : z.Feed y) : z.Feed (z.combine x y) := by
  refine ⟨z.feed.fine_prodOre h.fine g.fine, ?_⟩
  have H := h.cue; have G := g.cue
  pstd with H G; exact P.cue_prod H G

lemma Projects.trans {w : z.Pool T} {f g}
    (a : z.Projects x y f) (b : z.Projects y w g) :
    z.Projects x w (g.comp f) := by
  standardize with a b; exact a.trans b

variable (z)

lemma rc_combine (h : z.Feed x) (g : z.Feed y) :
    z.rc (z.combine x y) = (z.rc x).prod (z.rc y) :=
  z.press.prod_ingot h.fine g.fine

lemma project {f} (h : z.Feed x) (a : z.Projects x y f) :
    (z.rc x).image f = z.rc y :=
  z.press.proj_ingot h.fine f (by standardize with a; exact a)

end

variable {I : NSA.Obj.{0}} [z.G.Small I] {W : I → z.Reg}

open Flux.Blend

abbrev gather (x : ∀ i, z.Pool (W i))
    (hw : Legal W := by legal) (hx : Legal x := by legal) :
    z.Pool (Knobs.pi (K := z.feed.knobs) W) :=
  orePi x hw hx

@[legal] theorem legal_gather :
    Legal (fun (W : I → z.Reg) (x : ∀ i, z.Pool (W i)) (hW : Legal W) (hx : Legal x) =>
      z.gather x hW hx) :=
  legal_orePi

lemma projects_eval (x : ∀ i, z.Pool (W i)) (i)
    (hw : Legal W := by legal) (hx : Legal x := by legal) :
    z.Projects (z.gather x hw hx) (x i) (Knobs.eval (K := z.feed.knobs) W i) := by
  have a := proj x i hw hx
  standardize with a; exact a

variable {x : ∀ i, z.Pool (W i)}

/-- Feeds pass to products (for `cue`, adapt `Blend.admits`). -/
lemma feed_gather (h : ∀ i, z.Feed (x i))
    (hw : Legal W := by legal) (hx : Legal x := by legal) :
    z.Feed (z.gather x hw hx) := by
  refine ⟨fine x (fun i => (h i).fine), ?_⟩
  have cue := fun i => (h i).cue
  obtain ⟨W,a,rfl⟩ := z.feed.unpack hw
  obtain ⟨x,e,rfl⟩ := hx.sections
  std_named [pw := z.feed.packs (z.feed.reg W a)] with cue
  rcases pw with ⟨_,rfl⟩
  rintro ⟨i,s⟩
  exact cue i s

lemma rc_gather (h : ∀ i, z.Feed (x i))
    (hw : Legal W := by legal) (hx : Legal x := by legal) :
    z.rc (z.gather x hw hx) = Zone.pi (fun i => z.rc (x i)) :=
  ingot x z.press.toMill (fun i => (h i).fine)

end Run

end OAI.NumberTheory.EllipticRank.Casting
