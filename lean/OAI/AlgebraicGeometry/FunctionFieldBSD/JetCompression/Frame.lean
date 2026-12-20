module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Point
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Operations

/-!
# Frames and transition coefficients

Memory is the common source space of two frames at opposite sets of points.
The letters are the Y-point local transition coefficients in x,y.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier

abbrev Letters (d h l : ℕ) := Fin d × Fin h × Fin l

variable {k : Type} [Field k] {d h l : ℕ} (P : Panel k d) {M : Type} [Fintype M] [DecidableEq M]

/-- Transition polynomial evaluated in x,y. -/
def transition (T : Letters d h l → Matrix M M k) (i : Fin d) :
    Matrix M M (P.D h).R0 :=
  let x := (P.D h).rawR0 ((P.ι h).rawMap P.F.x)
  let y := (P.D h).rawR0 ((P.ι h).rawMap P.F.y)
  ∑ a, ∑ b, (x^a.val * y^b.val) • (T (i,a,b)).map (P.ι h ≫ P.π).spR0

/-- A frame at the Y or W points by global sections of a twisted bundle. -/
structure Frame (hh : 0 < h) (E : (P.D h).TB M) (side : BFlag.Side)
    (V : Matrix M M (P.D h).R0) : Prop where
  reg (j) : (E.twist (P.HD h ^ (h+6))).Reg (V.col j)
  unit (i : Fin d) (p : (P.D h).GeomPt) (hp : p.center = P.pointD hh (side, i)) :
    IsUnit (V.map p.r0)

/-- The letters of the framed carrier are the Y expansions of H in V,
omitting terms beyond the h-by-l rectangle.

The low-degree vanishing condition enforces a better horizontal frame
after allowing x/y. -/
structure Transition (hh : 0 < h) (E : (P.D h).TB M)
    (T : Letters d h l → Matrix M M k) (H V : Matrix M M (P.D h).R0) : Prop where
  horizontal : Frame P hh E .W H
  vertical : Frame P hh E .Y V
  vanishing (i : Fin d) (a : Fin h) (b : Fin l) (hab : a.val + b.val < h) :
    T (i,a,b) = 0
  expansion (i : Fin d) (p : (P.D h).GeomPt) (hp : p.center = P.pointD hh (.Y,i)) (j j') :
    p.r0 ((P.D h).rawR0 ((P.ι h).rawMap P.F.y)) ^ l ∣
      p.r0 ((H - V * transition P T i) j j')

def Framed (hh : 0 < h) (E : (P.D h).TB M) (T : Letters d h l → Matrix M M k) : Prop :=
  ∃ H V, Transition P hh E T H V

end OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier
