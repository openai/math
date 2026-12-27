module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MoreOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPlain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Category

/-!
# Ribbon peels

For `h : More C X D Y` (the ribbon Y is X with rectangle D adjoined)
the wide systems have peel isomorphisms `peelE` on sections and `peelB`
on bands with the common spectator factor `C.specs.obj D`.

* `More.tightE`, `More.overE`, `More.tightB`, `More.overB` are about
  the isomorphisms themselves.
* `More.Laws` states that the isomorphisms intertwine all operations.
* `More.Moves` is the analogous assertion for two arrows, allowing a
  map on the spectator factor too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon
open Log P2
variable (X : Ribbon) (C : Context) (D : C.R.Rect) (Y : Ribbon)

/-- Section peel on ribbons. -/
@[instance_reducible] def peelE (a) :
    Knot ((X.wide C).E a) (C.specs.obj D) ((Y.wide C).E a) :=
  Dress.peel ((X.wire C).dressE a) (C.plain D) ((Y.wire C).dressE a)

/-- Band peel on ribbons. -/
@[instance_reducible] def peelB (v k l) :
    Knot (((X.wide C).band v).B k l) (C.specs.obj D) (((Y.wide C).band v).B k l) :=
  Dress.peel ((X.wire C).dressB v k l) (C.plain D) ((Y.wire C).dressB v k l)

variable {X C D Y} {a : Wide.Pole (Place ℚ)}

namespace More
section
variable (h : More C X D Y)
include h

theorem high_iff : (Y.wide C).High a ↔ (X.wide C).High a := by
  rw [wide_high,wide_high,h.ceil]

theorem low_iff : (Y.wide C).Low a ↔ (X.wide C).Low a := by
  rw [wide_low,wide_low,h.floor]

theorem high (ha : (X.wide C).High a) : (Y.wide C).High a := h.high_iff.mpr ha

theorem PeelE (ha : (X.wide C).High a) :
    Dress.Peel ((X.wire C).dressE a) (C.plain D) ((Y.wire C).dressE a) :=
  ⟨h.src.dressE ha,h.plain.valid,h.tgt.dressE (h.high ha),h.disjoint,rfl,h.cellE _⟩

theorem PeelB (v k l) :
    Dress.Peel ((X.wire C).dressB v k l) (C.plain D) ((Y.wire C).dressB v k l) :=
  ⟨h.src.dressB ..,h.plain.valid,h.tgt.dressB ..,h.disjoint,rfl,h.cellB ..⟩

theorem tightE (ha : (X.wide C).High a) : (X.peelE C D Y a).Tight := (h.PeelE ha).tight

theorem tightB (v k l) : (X.peelB C D Y v k l).Tight := (h.PeelB ..).tight

theorem overE (ha : (X.wide C).High a) :
    (X.peelE C D Y a).Over (C.inBlock (Y.axes C)) :=
  (h.PeelE ha).over_of h.left h.right Set.Subset.rfl

theorem overB (v k l) :
    (X.peelB C D Y v k l).Over (C.inBlock (Y.axes C)) :=
  (h.PeelB ..).over_of h.left h.right Set.Subset.rfl

theorem cross : Cross (C.inBlock (X.axes C)) (C.inBlock D.live) (C.inBlock (Y.axes C)) := by
  rw [h.axes]
  exact (h.PeelB .two 0 0).cross

section
variable {E F : C.R.Rect} {Z : Ribbon}

theorem rotatesE (g : More C Y E Z) (p : D.Glue E F) (ha : (X.wide C).High a) :
    Knot.Rotates (X.peelE C D Y a) (Dress.peel (C.plain D) (C.plain E) (C.plain F))
      (Y.peelE C E Z a) (X.peelE C F Z a) :=
  (h.PeelE ha).rotates (h.plain.peel g.plain p) (g.PeelE (h.high ha))
    ((h.trans g p).PeelE ha) (g.disjoint.mono_left h.left)

theorem rotatesB (g : More C Y E Z) (p : D.Glue E F) (v k l) :
    Knot.Rotates (X.peelB C D Y v k l) (Dress.peel (C.plain D) (C.plain E) (C.plain F))
      (Y.peelB C E Z v k l) (X.peelB C F Z v k l) :=
  (h.PeelB ..).rotates (h.plain.peel g.plain p) (g.PeelB ..)
    ((h.trans g p).PeelB ..) (g.disjoint.mono_left h.left)

end

/-- Exterior formulas for the wire operations. -/
structure Laws (h : More C X D Y) : Prop where
  inc {a b} (ha : (X.wide C).High a) (hab : a ≤ b) :
    (X.peelE C D Y a).map (X.peelE C D Y b) ((X.wide C).inc ha hab) (𝟙 _) =
      (Y.wide C).inc (h.high ha) hab
  tr (v) {k l k' l'} (hk : k' ≤ k) (hl : l' ≤ l) :
    (X.peelB C D Y v k l).map (X.peelB C D Y v k' l')
      (((X.wide C).band v).tr hk hl) (𝟙 _) = ((Y.wide C).band v).tr hk hl
  read (v) {k} (l) {a} (ha : (X.wide C).High a) (hk : k ≤ -a v) :
    (X.peelE C D Y a).map (X.peelB C D Y v k l)
      ((X.wide C).read v l ha hk) (𝟙 _) = (Y.wide C).read v l (h.high ha) hk

end
variable {X' Y' : Ribbon} {D' : C.R.Rect} {v : Place ℚ}

/-- A band map `n` is the exterior product of `m` and `f` in peeled coordinates. -/
structure BMoves (_h : More C X D Y) (_h' : More C X' D' Y') (f : C.specs.obj D ⟶ C.specs.obj D')
    (m : (X.wide C).band v ⟶ (X'.wide C).band v)
    (n : (Y.wide C).band v ⟶ (Y'.wide C).band v) : Prop where
  allows {k k'} (hk : m.Allows k k') : n.Allows k k'
  app {k l k' l'} (hk : m.Allows k k') (hl : m.Allows l l') :
    (X.peelB C D Y v k l).map (X'.peelB C D' Y' v k' l') (m.app hk hl) f =
      n.app (allows hk) (allows hl)

/-- A wide move `n` is the exterior product of `m` and `f` in peeled coordinates. -/
structure Moves (h : More C X D Y) (h' : More C X' D' Y') (f : C.specs.obj D ⟶ C.specs.obj D')
    (m : X.wide C ⟶ X'.wide C) (n : Y.wide C ⟶ Y'.wide C) : Prop where
  band (v : Place ℚ) : h.BMoves h' f (m.localMap v) (n.localMap v)
  onE {a b} (ha : (X.wide C).High a) (hb : (X'.wide C).High b) (hab : m.Allows a b) :
    (X.peelE C D Y a).map (X'.peelE C D' Y' b) (m.onE ha hb hab) f =
      n.onE (h.high ha) (h'.high hb) (fun v => (band v).allows (hab v))

variable {h : More C X D Y} {h' : More C X' D' Y'} {f : C.specs.obj D ⟶ C.specs.obj D'}

namespace BMoves
variable {m : (X.wide C).band v ⟶ (X'.wide C).band v}
    {n p : (Y.wide C).band v ⟶ (Y'.wide C).band v}

theorem fits (w : h.BMoves h' f m n) {t} (hm : m.Fits t) : n.Fits t :=
  fun _ => w.allows (hm _)

theorem unique (w : h.BMoves h' f m n) (w' : h.BMoves h' f m p) : n = p := by
  obtain ⟨_,e⟩ := m.fits
  exact Wide.Band.Hom.ext_fits (w.fits e) (w'.fits e) (fun k l =>
    (w.app (e k) (e l)).symm.trans (w'.app (e k) (e l)))

end BMoves

namespace Moves
variable {m : X.wide C ⟶ X'.wide C} {n p : Y.wide C ⟶ Y'.wide C}

theorem allows (w : h.Moves h' f m n) {a b} (hm : m.Allows a b) : n.Allows a b :=
  fun v => (w.band v).allows (hm v)

theorem fits (w : h.Moves h' f m n) {t} (hm : m.Fits t) : n.Fits t :=
  fun v => (w.band v).fits (hm v)

theorem unique (w : h.Moves h' f m n) (w' : h.Moves h' f m p) : n = p :=
  Wide.Hom.ext_local _ _ .two ((w.band _).unique (w'.band _))

end Moves
end More
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
