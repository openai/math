module

public import OAI.NumberTheory.BSD.C12.Diag.Full
public import OAI.NumberTheory.BSD.C12.Test.Degree
public import OAI.NumberTheory.BSD.C12.BLex.Tensor
public import OAI.NumberTheory.BSD.C12.Gram.Defs
public import OAI.NumberTheory.BSD.C12.QBasis

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.Deck.Screen

variable {G : PhaseGroup} {D : Deck G} {I : Type} {E : Geo}

/-- Quaternionic probes with through-rotation diagram decorations. -/
def Flagged (s : D.Screen I) (P : Probes E s.B.N) : Prop :=
  ∀ f t, Nonempty (s.Flag f (P.oneB t))

open scoped RealInnerProductSpace

/-- The output/alignment data.

`H`orizontal families for all divided E-axes, with real orthonormal basis
labels in quaternionic `a`-space. `V`ertical families rotate: each
quaternionic axis, with a quaternion label prescribed by the rotation.

Score pairing at zero width on a product of two horizontal families,
measured via the quaternionic probes, is the quaternionic pairing of
labels. On a vertical/horizontal pair we retain the real mixed datum
at every vertical rotation. The axes must be distinct, but the labels
may agree. -/
structure Align (s : D.Screen I) (a : ℕ) (P : Probes E s.B.N) where
  H (i : Axis) (c : i.color = .E) (d : i.div = true) (k : Fin a) (m : Fin 4) :
    s.Full (widthChart E {i}) .hor
  V (i : Axis) (c : i.color = .E) (d : i.div = true) (k : Fin a) :
    s.Full (widthChart E {i}) .ver
  h_line (i c d k m) : ((H i c d k m).eval 1).IsLine s.k
  h_score (i c d k m) : ((H i c d k m).eval 1).pair i.row i.row = 1
  v_line (i c d k z) : ((V i c d k).eval z).IsLine s.k
  v_score (i c d k z) :
    ((V i c d k).eval z).pair i.row i.row = (z.lim s.u).freq
  v_semi (i c d k z W) :
    GoodWidthIn {i} W → ∃ t, (((V i c d k).eval z).eval W).Semistable t
  hh_pair (i c d k m) (j c' d' k' m') (hne : i ≠ j) :
    P.pair ((H i c d k m).eval 1) ((H j c' d' k' m').eval 1) =
      if k = k' then qb m * star (qb m') else 0
  vh_pair (i c d k z) (j c' d' k' m') (hne : i ≠ j) :
    (((V i c d k).eval z).box ({i} ∪ {j}) ((H j c' d' k' m').eval 1)).pair i.row j.row =
      if k = k' then ⟪(z.lim s.u).mark, qb m'⟫ else 0

/-- Availability of aligned data for good flagged probes. -/
def Goal (s : D.Screen I) (E : Geo) (a : ℕ) : Prop :=
  ∀ P : Probes E s.B.N, P.Good s.k.N → s.Flagged P → Nonempty (s.Align a P)

end OAI.NumberTheory.BSD.Deck.Screen

namespace OAI.NumberTheory.BSD.C12

open RankCircuits.EC
open scoped Quaternion

/-! ## Curve change -/

class ChangeAPI : Prop where
  link {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
      {E : Geo} {P : Probes E s.B.N}
      (hp : P.Good s.k.N) (flag : s.Flagged P)
      {x : Axis} (cx : x.color = .M) (dx : x.div = true)
      (L : s.Full (widthChart E {x}) f)
      (line : ∀ z, (L.eval z).IsLine s.k)
      (semi : ∀ z W, GoodWidthIn {x} W → ∃ t, ((L.eval z).eval W).Semistable t)
      (q : UQuat) (b : Axis) (cb : b.color = .E) (db : b.div = true) :
    ∃ Y : s.Full (widthChart E {b}) f, ∃ S : Scope,
      (∀ z, (Y.eval z).IsLine s.k) ∧
      (∀ z, (Y.eval z).score b.sq = (L.eval z).score x.sq) ∧
      ∀ z y, y ∉ S → y.div = true → ∀ H : BLex (widthChart E {y}) s.B,
        H.IsLine s.k → P.pair (Y.eval z) H = (q : ℍ) * P.pair (L.eval z) H

end OAI.NumberTheory.BSD.C12
