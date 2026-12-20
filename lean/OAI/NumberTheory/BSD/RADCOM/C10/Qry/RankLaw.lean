module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Term
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Geo
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet OAI.NumberTheory.HeckeWeil.AR

/-- Leading principal determinant of the first `n` indices, in an
arbitrary order. -/
def leadDet {J : Type} [Fintype J] (S : HMat J) (n : ℕ) : ℝ :=
  let s := Finset.univ.filter fun j : J => (Fintype.equivFin J j).val < n
  (S.select (fun j : s => (j : J))).det

/-- Critical pin exit parameters: the successive pivots. Only used
for `0 < S ≤ 1`. Any order works. -/
def pivots {J : Type} [Fintype J] (S : HMat J) (j : J) : ℝ :=
  let i := (Fintype.equivFin J j).val
  leadDet S (i+1) / leadDet S i

/-- Covariance seen from anchors embedded by `f`. -/
def Desk.seen (d : Desk) {I : Type} [Finite I] (f : I ↪ d.I) : HMat I :=
  d.P.floor.select f

namespace Kit

/-- Atom ranks and pin critical kernels. -/
class RankLaw (s : Kit) : Prop where
  len_core (d : Desk) (h : d.P.base.PosDef) :
    len (d.core s) = d.P.base.det ^ s.a
  len_joint {d : Desk} {I : Type} [Fintype I] {f : I ↪ d.I} {B A}
      (j : d.Joint f B A) (h : d.P.base.PosDef) :
    len (s.atom d.shade A) =
      len (d.core s) * s.vol B.bg (B.res s.a (d.seen f))
  locallyLipschitz_vol {J K : Type} [Fintype J] [Fintype K] (bg : C09.Edges K C09.Packet) :
    LocallyLipschitz (s.vol (J := J) bg)
  critical {d : Desk} {I : Type} [Fintype I]
      {f : I ↪ d.I} {R : Pins I} {t A}
      (j : d.Joint f (R.atom t) A) (h : d.P.base.PosDef)
      (hp : (R.res (d.seen f)).PosDef) :
    let r := pivots (R.res (d.seen f))
    let g := (d.board s).id * s.pinProject R t r
    s.atom d.shade A ⊓ g.ker = ⊥ ∧
      g.map (s.atom d.shade A) =
        d.core s * (s.pinWindows R t r).full

export RankLaw (len_core len_joint locallyLipschitz_vol critical)

end Kit

end OAI.NumberTheory.BSD.RADCOM.C10
