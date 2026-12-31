module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Live
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album.Library
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Parcel
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Slope

/-!
# The live album's library

Book uses binary-cut locality (to be supplied separately).
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Live

open Studio Album

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} {J : Spine S}
variable {M N O : Coef} {X Y T : Test}
variable (h : J.Live)
include h

lemma illustrated : J.affix.Illustrated := J.illustrated h.market.dapper h.op.toBasic

lemma brokers : J.affix.Brokers := J.brokers h.market h.chord

lemma library : J.album.Library where
  toOperates := h.op
  sw_disk := by
    intro M a P B c g v n D F d _ p
    exact h.market.sw_disk h.op.toBasic c g n d (Fan.test_mono p)

variable {P : Finset VPlace} {B : ℝ} {a : Dye M}

private lemma guard {v R d t u} (g : a.Good P)
    (w : J.Route a B v R d t u) :
    (h.library.vault B g.toAction v).Guard R d t u := by
  intro X Y p ne ht loc
  exact w (Fan.test_mono p) ne (X.prop _ (turn_leaf (Fan.test_mono p) ne)) ht loc

lemma chapter (c : Scene P B) (g : a.Good P)
    (x : (h.library.compact c g).Local)
    (y : ∀ v, (h.library.laurent B g.toAction v).Local)
    (z : ∀ {v} (hv : v ∉ P), (h.library.disk c g hv).Local) :
    h.library.Chapter c g where
  compact := x
  laurent := y
  disk := z
  forward v _ n t :=
    let ⟨_,w⟩ := J.route_forward h.market h.op.toBasic (h.chord M) g.toAction c.pos v n.le t
    ⟨_,guard h g w⟩
  backward v _ n t :=
    let ⟨_,w⟩ := J.route_back h.market h.op.toBasic (h.chord M) g.toAction c.pos v n.le t
    ⟨_,guard h g w⟩
  lift v _ n :=
    let ⟨_,w⟩ := J.route_lift h.market h.op.toBasic (h.chord M) g.toAction c.pos v n.le
    ⟨_,fun t => (w t).mono (fun _ q => guard h g q)⟩
  finite D _ _ d := J.pane_length P h.r M D.test d

lemma book
    (ch : ∀ {P B} {M : Coef} {a : Dye M} (c : Scene P B) (g : a.Good P), h.library.Chapter c g) :
    h.library.Book where
  p_stone P M D := J.parcel_stone P h.r M D.test
  tailStone M D := J.air_stone h.r M D.test
  chapter := ch

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Live
