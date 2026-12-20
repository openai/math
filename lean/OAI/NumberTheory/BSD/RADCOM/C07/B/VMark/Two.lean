module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Cuts
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Valid
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Shape
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

namespace Cones

/-- A bound on a pair: some cone involving that pair is propositionally
entailed by this event. -/
def Event.Binds (e : Event) (i : ℕ) : Prop :=
  ∃ t : Test, i ∈ t.s ∧ Atom.cone t ∈ e.vars ∧
    ∀ p : Atom → Prop, e.interpret p → p (.cone t)

end Cones

namespace VMark

open Cones

class TwoPair : Prop where
  vanish {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] [W.Scaled] {Ps : GoodSet} [W.RRegular Ps]
    {h : Color} {v : VMark T h W Ps}
    {m : Pairing (h.curve T.E).dyadic} {B : Box} {e : Event}
    {y z : Finset ℕ} {c K : ℝ}
    (hv : v.Strong y c K)
    (good : ∀ p ∈ Ps, T.E.Good p) (room : Room h y z)
    (valid : m.Valid y z) (signed : m.Signed) (he : e.Valid B m.s)
    {i k : ℕ} (hi : e.Binds i) (hk : e.Binds k)
    (hne : i ≠ k) (color : OAI.NumberTheory.BSD.RADCOM.color i = OAI.NumberTheory.BSD.RADCOM.color k)
    (tagi : ∀ g, m.tag i g = g) (tagk : ∀ g, m.tag k g = g)
    {D : HMat ℕ} (hD : D ∈ e.tail (y ∪ z) B m)
    {a : ℤ} (ha : a = 1 ∨ a = -1)
    {r s : ℚ} (hr : 0 < r) (hs : 0 < s)
    (w : ℝ) :
    let f := fun A => ((v.eventQ z B w m e).obj A).rk
    let dy := r • (QMat.unitRow i + a • QMat.unitRow k).sq
    let dz := s • (QMat.unitRow (m.j i) + a • QMat.unitRow (m.j k)).sq
    f (D+dy+dz) - f (D+dy) - f (D+dz) + f D = 0

end VMark

end OAI.NumberTheory.BSD.RADCOM
