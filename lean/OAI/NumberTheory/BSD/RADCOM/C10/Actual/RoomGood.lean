module
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.MatrixLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomLaws
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Calib
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Star
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets

/-!
# The Kit realization theory

`Room.TrialLaw`: pressure at one finite system, expressed through
adding an individual and imposing exit restrictions. This interface
uses the neutral sheet directly, not PP terms.

`Room.Good`: combined assumptions on a system; intended input to
higher-level calculations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet OAI.NumberTheory.HeckeWeil.AR

/-- Add an individual to an atom; no new background. -/
structure Atom.Grow {I : Type} [Finite I] (A B : Atom I) (v : Ind I) (k : ℕ) where
  e : AtomEmb (.refl _) A B
  pos : B.K
  pres : e.Preserving
  spr : Function.Surjective e.spr
  ne (i) : e.ind i ≠ pos
  image (j) : j = pos ∨ j ∈ Set.range e.ind
  ind : B.ind pos = v
  ink : B.ink pos = k
  bg (j) : B.bg pos j = 0

/-- A trial on `X * Y * s.full v k`, with `X` the old board, `Y` a spectator.

`C` constrains `X` with the individual slot, the targets constrain `X * Y`. -/
def Kit.trial (s : Kit) [s.N.Complete] {ι I : Type} [Fintype I] (X Y : s.N.Ob)
    (v : Ind I) (k : ℕ) (C : s.N.Cut) (p : Pens ι s.N.Cut) (lo : ι → ℝ) : s.N.Cut :=
  meets ((X.id * (s.full v k).swap Y).map (C * Y.full)) fun i =>
    (X.id * Y.id * s.project v k (lo i) (lo i + p.w i)).comap
      (p.tgt i * (s.window v k (lo i) (lo i + p.w i)).full)

namespace Room
variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}

class TrialLaw (r : Room W G a) : Prop where
  /-- Pressure on queried atom with spectator, at the individual's actual width:
  rank of trial in the augmented atom. -/
  query_pressure {ι I : Type} [Fintype ι] [Fintype I]
      (x) (t : I ↪ ℕ) {A B : Atom I} {v : Ind I} {k : ℕ} (g : A.Grow B v k)
      (q : I → Pulse) (hq : ∀ i, (v.ask i).val x = q i)
      (Y : W.N.Ob) (p : Pens ι W.N.Cut)
      (ht : ∀ i, p.tgt i ≤ ((r.kit x).board t A * Y).full)
      {lo : ι → ℝ} (h : Fits lo p.w v.h) :
    ((W.D ((r.kit x).board t A * Y).widen).restrict
        (· ≤ r.query x t A q * (W.νη.ob Y).full)).P
        (p.map W.νη.cut) (v.b + r.due x q) =
      len ((r.kit x).trial ((r.kit x).board t A) Y v k ((r.kit x).atom t B) p lo)

export TrialLaw (query_pressure)

variable [UPTheory]

class Good (r : Room W G a) : Prop extends QueryLaw r, TrialLaw r, Secants r where
  skyLaw : r.sky.MatrixLaw
  atomLaw : r.limit.AtomLaw
  calib : r.limit.Calib

attribute [instance] Good.skyLaw Good.atomLaw Good.calib

end Room
end OAI.NumberTheory.BSD.RADCOM.C10
