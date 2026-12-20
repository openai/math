module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Cuts
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Shows
public import OAI.NumberTheory.BSD.Central.Point.Good

/-!
# Display of coupled cuts

`CoupledCutsAPI`: on suitable diagonal widths, cuts are good,
evaluate to Board cuts, and specialize cleanly. We use intrinsic
depth for vertical packets. For diagonal cuts and many-pair cones
the threshold cap is the harmonic width on each pair (no factor loss).

In particular, no selection hypothesis on paired vertical variables is
needed if we **have** such a width, even though it is generally needed
to arrange cofinally large widths.

Proof strategy: Lex cut construction on a grid. The slot and single
packet cuts have exact pencil reflection by shorter-width laws; their
Good domains follow from lengths. This is repeated after reduction to
get cleanness. Rectangles then follow via join: the pointwise sup has
separately affine length on the relevant region, as do its constituents,
so the inf is acyclic there and hence the pointwise sup computes the
sup there. Then cones via inf and length. All such computations are
paired, before and after reduction, with the same length laws.
-/

public section
noncomputable section

open OrderDual
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed]
variable {S : ArithSys} {E G : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable (C : Coupled S E G cv ch κ η Y Z J)

namespace Coupled


/-- Evaluation, goodness, and cleanness at a diagonal width. -/
abbrev Display (a : κ → ℚ) (c : η → ℚ) :=
  C.F.Shows (fun P => P.Good (S.goodEnv G).place) (C.splitMap a c)

structure CutLaw (a : κ → ℚ) (c : η → ℚ) : Prop where
  slot (b) : C.Display a c (C.slot b) ((C.board a c).slot b)
  v (i g) {d} (hd : d ≤ (a i : ℝ)) :
    C.Display a c (C.v i g d) ((C.board a c).v (.axis i) g d)
  h (j g) {k} (hk : k ≤ (c j : ℝ)) :
    C.Display a c (C.h j g k) ((C.board a c).h j g k)
  rect (i j τ g) {d k} (hd : d ≤ (a i : ℝ)) (hk : k ≤ (c j : ℝ)) :
    C.Display a c (C.rect i j τ g d k)
      ((C.board a c).rect (.axis i) j τ g d k)
  diag (i j τ) {l e} (hl : C.B.band.upper ≤ l) (he : e ≤ C.cap a c i j) :
    C.Display a c (C.diag i j τ l e) ((C.board a c).diag (.axis i) j τ l e)
  diags {ι : Type} [Finite ι] {i : ι → κ} {j : ι → η}
    (hi : Function.Injective i) (hj : Function.Injective j)
    (τ) {l e : ι → ℝ} (hl : ∀ t, C.B.band.upper ≤ l t)
    (he : ∀ t, e t ≤ C.cap a c (i t) (j t)) :
    C.Display a c (C.diags i j τ l e)
      ((C.board a c).diags (fun t => .axis (i t)) j τ l e)
  corner {ι : Type} [Fintype ι] {i : ι → κ} {j : ι → η}
    (hi : Function.Injective i) (hj : Function.Injective j)
    (τ : ι → Dyad) {l e} (hl : C.B.band.upper ≤ l)
    (he : ∀ t, e ≤ C.cap a c (i t) (j t))
    (p : ConeIdx ι Dyad C.B l e) :
    C.Display a c (C.corner i j τ p)
      ((C.board a c).slot p.b ⊓ ⨅ t,
        (C.board a c).rect (.axis (i t)) (j t) (τ t) (p.g t) (p.d t) (p.k t))
  cone {ι : Type} [Fintype ι] [Nonempty ι] {i : ι → κ} {j : ι → η}
    (hi : Function.Injective i) (hj : Function.Injective j)
    (τ) {l e} (hl : C.B.band.upper ≤ l)
    (he : ∀ t, e ≤ C.cap a c (i t) (j t)) :
    C.Display a c (C.cone i j τ l e)
      ((C.board a c).cone (fun t => .axis (i t)) j τ l e)

end Coupled

class CoupledCutsAPI : Prop where
  cuts {S : ArithSys} {E G : Geo} {cv ch : Color}
    {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
    {C : Coupled S E G cv ch κ η Y Z J} (h : C.Valid)
    {a c} (hf : C.Fit a c) :
    C.CutLaw a c

alias Coupled.Valid.cuts := CoupledCutsAPI.cuts

namespace Coupled

variable [AmbientAPI] [LexRedAPI]
variable {C} (h : C.Valid) {a : κ → ℚ} {c : η → ℚ}

@[expose] def Valid.splitAt (P : S.A.Point) (hf : C.Fit a c) :
    (C.F.red P).eval (C.wt a c) ≅ₒ P.obj (C.board a c).obj :=
  C.F.compareTo P (h.good hf) (h.split hf)

variable {X : C.F.gen.Cut} {U : (C.board a c).obj.DCut} {P : S.A.Point}

theorem Display.splitAt_cut (hX : C.Display a c X U) (hf : C.Fit a c)
    (hp : P.Good (S.goodEnv G).place) :
    (h.splitAt P hf).cut ((C.F.specCut P X).eval (C.wt a c)) =
      ofDual (P.dspec (C.board a c).obj U) :=
  hX.redCut hp

end Coupled
end OAI.NumberTheory.BSD.C07
