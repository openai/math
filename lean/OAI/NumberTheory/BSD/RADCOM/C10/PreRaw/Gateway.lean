module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Grown
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Display
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Raw
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Spectates
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.TensorDefs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet C11 OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace

namespace Reading
variable {D : Type} {L : Type*} [ValLat L]

/-- Dual variational inequality on an interval after centering, for a
specified correction. Here `a` is the coefficient in the dual inequality
(typically the analytic rank). -/
def DualOn (R : Reading D L) (a : ℝ) (lo hi : L) (g : HMat D)
    (e : QEuler D) : Prop :=
  DualVar a (fun x Y => e x.cov Y)
    (fun Y => ((R.v Y).shift (-⟪g, Y⟫)).restrict fun U => lo ≤ U ∧ U ≤ hi)
    (fun x => ((R.h x).shift (-g.quad x)).restrict fun U => lo ≤ U ∧ U ≤ hi)
    lo hi

end Reading

namespace Slots

variable {N G : Sheet} {Φ : N.Map G} [G.Tensor] [G.Length]
variable (S : Slots Φ)

variable {C D : Type} [Fintype C]

/-- Slot injection on words, letterwise. -/
def tileEmbed (I : Type) {D C : Type} (a : D ↪ C) : (I × D) ↪ I × C :=
  (Function.Embedding.refl I).prodMap a

@[simp] theorem tileEmbed_apply {I D C : Type} (a : D ↪ C) (p : I × D) :
    tileEmbed I a p = (p.1, a p.2) := rfl

/-- Entry condition for using a slot interval as a letter, with active
slots given by `a`. -/
structure Entry (β : Beta) [Finite D] (W : G.Ob) (a : D ↪ C) (y : Φ.Link)
    (s : G.Slice) (g : HMat D) : Prop where
  slice : s.Valid
  host : s.host = S.host C y
  obj : s.obj = W
  rk : W.rk = 1
  lo : (S.read a y).OK s.lo
  hi : (S.read a y).OK s.hi
  mean : (S.read a y).q s.hi - (S.read a y).q s.lo = g
  lower (x) : ((((S.read a y).h x).interval s.lo s.hi).slope).Lower 0
  upper (x) : ((((S.read a y).h x).interval s.lo s.hi).slope).Upper (β.val⁻¹ * ‖x‖ ^ 2)

variable [G.Rectangle] [N.Tensor] [Φ.Sym] [G.Complete] [G.Linear KB]

/-- Output at a letter. -/
structure Pass (β : Beta) (gd : Guard G) [Fintype D] [DecidableEq D]
    (a : D ↪ C) (y : Φ.Link) (s : G.Slice) (g : HMat D)
    {W : G.Ob} {w : Quat W D} (d : w.Display) : Prop where
  law : w.Law
  base : d.Base
  fit : d.Fit β
  finish (e) : d.Success β e →
    (Raw.mk w e).Valid β ∧ gd.Holds (Raw.mk w e)
  reg (U) :
    w.letter.row.Reg U ↔ U ≤ W.full ∧ (S.read a y).OK (s.pull U)
  degree {U} : w.letter.row.Reg U →
    w.letter.row.deg U =
      (S.read a y).q (s.pull U) - (S.read a y).q s.lo - len U • g
  slope (x) :
    (d.h W.oneCol.asWord (combine fun _ => x)).slope =
      (((S.read a y).h x).interval s.lo s.hi).slope.shift (-g.quad x)
  slope_one (x) :
    ((d.one Unit).h x).slope = (d.h W.oneCol.asWord x).slope
  integral {f : N.Arr} {p : G.Arr} :
    (f :ₒ y.src ⟶ y.src) → s.Over s (S.M.withCoeff C (y.arr y f)) p →
      ∀ x, (w.words.letter x).Integral W.oneCol W.oneCol p
  spectates {z u : Φ.Link} {t : G.Slice} {X} :
    y = z * u → t.Valid → t.host = S.host C z → t.obj = X →
    s = t * u.tgt.whole → w.words.Spectates X u
  dual {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      (A : (W.word I).Col) :
    ∃ z E, Grown C S.M y ⟨s.lo, s.hi⟩ I z E ∧
    ∃ u : Φ.Link, u.tgt.rk = Nat.card A.I ∧
    ∀ e,
      (S.read (tileEmbed I a) (z * u)).DualOn β.val⁻¹
        (E.amp u.tgt).lo (E.amp u.tgt).hi (HMat.blockDiag fun _ => g) e →
      (d.cell A).Dual β e

/-- Bridge from slot interval candidates to raw-system displays. -/
structure Gateway (β : Beta) (gd : Guard G) : Prop where
  split : S.SplitSlope
  letter {C D : Type} [Fintype C] [Fintype D] [DecidableEq D] [Nonempty C] [Nonempty D]
      {W : G.Ob} {a : D ↪ C} {y : Φ.Link} {s : G.Slice} {g : HMat D} :
    S.Entry β W a y s g →
      ∃ (w : Quat W D) (d : w.Display), S.Pass β gd a y s g d

end Slots
end OAI.NumberTheory.BSD.RADCOM.C10
