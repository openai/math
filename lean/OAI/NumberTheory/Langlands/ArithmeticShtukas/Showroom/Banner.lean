module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Visit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Sight.SightAlgebra

/-!
# Flying a banner at all endpoints

This is the robust-through-width notion used for the lift.
Representatives on the right are actual through arrows;
match at this and smaller widths. Robust means
also preserving range at the given width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
open scoped Ac WindowOp
open Low Display

variable [Wires.ExtensionKit.{0,0}]
variable [Serre.Available.{0}] [Brew] [Blend]
  {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D}
  {U : UFrame I} {P : Pod B D} {W : UFrame J} {L : Slide S a}
  {R : Stage B}

abbrev Scroll (B : Cloud) [B.Central] (U : UFrame I) (D : DiskChart) (X Y) :=
  ∀ i, D.Pt → B.op.W.Mat (room B U i X) (room B U i Y)

abbrev Pennant (B : Cloud) [B.Central] (U : UFrame I) (D : DiskChart) (X Y) :=
  ∀ i, D.Pt → Mid B.op (room B U i X) (room B U i Y)

namespace Theater.Back

variable [U.CI] {T : Theater L R} (k : T.Back) (h : L.Valid P)
  {X Y : (L.rig U).actor.op.N}

structure Banner (d : ℝ) (f : (L.rig U).actor.op.W.Mat X Y)
    (fs : Scroll B U D X Y) : Prop where
  print {J : Type} {W : UFrame J} [W.CI] (r : W.Reindex U) (z : a.Ends J) :
    (k.sight h r z).MatchesMat d f (fun j => fs (r j) (z j))
  cover {J : Type} {W : UFrame J} [W.CI] (r : W.Reindex U) (z : a.Ends J) :
    (k.train h r z).s.Covers d ((L.rig U).actor.op.W.coeff f d)

def BannerMid (d : ℝ) (f : Mid (L.rig U).actor.op X Y) (fs : Pennant B U D X Y) : Prop :=
  k.Banner h d (midMat f) (fun i z => midMat (fs i z))

namespace BannerMid

variable {k h} {d : ℝ} {f : Mid (L.rig U).actor.op X Y} {fs : Pennant B U D X Y}
  (m : k.BannerMid h d f fs) [W.CI] (r : W.Reindex U) (z : a.Ends J)

include m

lemma banner : k.Banner h d (midMat f) (fun i z => midMat (fs i z)) := m

lemma print :
    (k.sight h r z).MatchesArrow d f (fun j => fs (r j) (z j)) :=
  m.banner.print r z

lemma cover :
    (k.train h r z).s.Covers d (stepMid d f) :=
  m.banner.cover r z

lemma lower {c} (le : c ≤ d) :
    (k.sight h r z).MatchesArrow c f (fun j => fs (r j) (z j)) :=
  (m.print r z).down le

lemma range (hd : 0 < d) :
    (k.sight h r z).Matches hd
      ((k.scene U).act.minus.edge d f).range
      (fun j => (k.raw.minus.edge d (fs (r j) (z j))).range) :=
  ((m.print r z).range hd).mpr (m.cover r z)

lemma ker (hd : 0 < d) :
    (k.sight h r z).Matches hd
      ((k.scene U).act.minus.edge d f).ker
      (fun j => (k.raw.minus.edge d (fs (r j) (z j))).ker) :=
  ((m.print r z).ker hd).mpr (m.cover r z)

end BannerMid
end Theater.Back
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
