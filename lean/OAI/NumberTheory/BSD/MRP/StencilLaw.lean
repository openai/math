module

public import OAI.NumberTheory.BSD.MRP.Stencil
public import OAI.NumberTheory.BSD.C05.Flags.Basic
public import OAI.NumberTheory.BSD.C05.Sep.PermCost

/-!
# Interface: grading by a stencil

Exact identities and inequalities (including bit permutation cost),
and formulation of two error bounds. The latter are only established under
additional hypotheses for the record stencil, in `Recording`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR
open scoped Real

namespace OAI.NumberTheory.BSD.MRP

section Means
variable {C : Stage} [C.Full] {S : Type} [Fintype S] {X : S → C.Obj}

/-- Fixed order on sectors, used to choose sector means. -/
@[implicit_reducible]
def sectorOrder (S : Type) [Finite S] : LinearOrder S :=
  LinearOrder.lift' (Finite.equivFin S) (Finite.equivFin S).injective

/-- Mean after grading by sectors only (no pair factors or records).
The zero-volume convention does not affect weighted sums. -/
def sectorMean (F : (C.pi X).Flt) (s : S) : ℝ :=
  letI := sectorOrder S
  len ((eval X s).mapF ((sectors X).grF F)) / (X s).vol

end Means

namespace Stencil

section
variable {C : Stage} [C.Full] [C.Tensor]
  {R S : Type} [Fintype R] [LinearOrder R]
  {Y : C.Obj} {ok : R → S → Prop}

/-- Identities and inequalities from exact compatibility and contraction.
In particular, `mask` preserves any shift bound for a sector projector;
apply with `s = {a | π a i = j}`. -/
structure Laws [Finite S] (D : Stencil Y ok) (X : S → C.Obj) : Prop where
  valid : (D.span X).Valid
  cut_grade (F : (C.pi X).Flt) (r : R) (t : ℝ) :
    cut (D.grade F r) t = D.gradeCut (cut F t) r
  gradeCut_bot (r : R) :
    D.gradeCut (X := X) ⊥ r = ⊥
  gradeCut_top (r : R) :
    D.gradeCut (X := X) ⊤ r = ⊤
  sum_len_gradeCut (U : (C.pi X).Cut) :
    ∑ r, len (D.gradeCut U r) = Y.vol * len U
  sum_len_grade (F : (C.pi X).Flt) :
    ∑ r, len (D.grade F r) = Y.vol * len F
  sum_size_sq_grade (F : (C.pi X).Flt) :
    ∑ r, size (D.grade F r) ^ 2 = Y.vol * size F ^ 2
  mask (s : Set S) {U V : (C.pi X).Cut} (h : (maskHom X s).map U ≤ V)
      (r : R) :
    (maskHom (D.lanes X r) {a | a.val ∈ s}).map (D.gradeCut U r) ≤ D.gradeCut V r
  perm {κ : Type} [Finite κ] (ρ : S → Equiv.Perm κ) (F : (C.pi X).Flt) :
    ∑ r, permCost (ρ ∘ Subtype.val) (D.grade F r) ≤ Y.vol * permCost ρ F
  gradeCut_mono {U V : (C.pi X).Cut} (h : U ≤ V) (r : R) :
    D.gradeCut U r ≤ D.gradeCut V r
  gradeCut_pi (U : ∀ s, (X s).Cut) (r : R) :
    D.gradeCut (Cut.pi U) r = Cut.pi (fun a => (D.target r a).tensRight.cut (U a.val))
  grade_pi (F : ∀ s, (X s).Flt) (r : R) :
    D.grade (Flt.pi F) r =
      Flt.pi (fun a => pushF (D.target r a).tensRight.cut (F a.val))


/-- The two error bounds: width for sector charges, mean for record charges.
Here `e` measures error in root mean square units. In the record stencil,
the term with `sectorMean` corresponds to the model with independent local
pair outcomes given the sector (the lane volumes are exactly products).
All quantities are in absolute length units. -/
structure Bounds [Fintype S] [∀ r s, Decidable (ok r s)]
    (D : Stencil Y ok) {X : S → C.Obj}
    (F : (C.pi X).Flt) (e : ℝ) : Prop where
  width (c : S → ℝ) :
    |Y.vol * (sectors X).width F c -
      ∑ r, (sectors (D.lanes X r)).width (D.grade F r) (c ∘ Subtype.val)| ≤
    e * Y.vol * √((C.pi X).vol * ∑ s, c s ^ 2 * (X s).vol)
  mean (z : R → ℝ) :
    |(∑ r, z r * len (D.grade F r)) -
      ∑ r, ∑ a : {s // ok r s}, z r * sectorMean F a * (D.lanes X r a).vol| ≤
    e * √((C.pi X).vol * Y.vol * ∑ r, z r ^ 2 * (C.pi (D.lanes X r)).vol)

end

class Grading : Prop where
  laws {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol]
    {R S : Type} [Fintype R] [LinearOrder R] [Finite S]
    {Y : C.Obj} {ok : R → S → Prop} {D : Stencil Y ok}
    (h : D.Valid) (X : S → C.Obj) : D.Laws X

end Stencil
end OAI.NumberTheory.BSD.MRP
