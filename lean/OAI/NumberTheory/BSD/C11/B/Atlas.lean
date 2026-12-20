module

public import OAI.NumberTheory.BSD.C11.Script.Defs
public import OAI.NumberTheory.BSD.C11.B.Box
public import OAI.NumberTheory.BSD.C11.B.Patch
public import OAI.NumberTheory.BSD.C10.Variation.Dual
public import OAI.NumberTheory.BSD.Prob.Degree.LawDefs
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11
open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj C10
open scoped Matrix.Norms.Frobenius

variable {G : Stage} [G.Tensor] [G.Full]

/-- Vertical script with horizontal pressure and slope laws.
Pressure on all sheets; law only on the base sheet. -/
structure Atlas (X : G.Obj) (ι : Type) extends Script X ι where
  W (w : Word X ι) (s : Sheet w.obj) : QCol w.axis → ℝ → Penalty s.obj.Cut → ℝ
  bLaw (w : Word X ι) : QCol w.axis → w.obj.Cut → w.obj.Cut → Law

namespace Atlas

variable {X : G.Obj} {ι : Type} (A : Atlas X ι)

structure Base : Prop where
  box (w : Word X ι) (s : Sheet w.obj) :
    C10.BoxBase ((A.col w).d s) (A.W w s)
  model (w : Word X ι) (x : QCol w.axis) :
    ∃ (M : Type 1) (_ : RankLat M) (i : w.obj.Cut → M) (h : Degree M),
      C10.Horizontal (A.col w).base (A.W w (.one _)) x i h ∧
      ∀ a b, (A.col w).base.reg a → (A.col w).base.reg b → a ≤ b →
        A.bLaw w x a b = h.lawBetween (i a) (i b)
  perm (w v : Word X ι) (e : w.idx ≃ v.idx) (x : QCol v.axis)
      {a b : w.obj.Cut} :
    (A.col w).base.reg a → (A.col w).base.reg b → a ≤ b →
    A.bLaw w (x.submatrix (w.permAxis v e) id) a b =
      A.bLaw v x ((w.permObj v e).cut a) ((w.permObj v e).cut b)
  tensor (w v : Word X ι) (x : QCol w.axis) (y : QCol v.axis)
      {a b : w.obj.Cut} {c d : v.obj.Cut} :
    (A.col w).base.reg a → (A.col w).base.reg b → a ≤ b →
    (A.col v).base.reg c → (A.col v).base.reg d → c ≤ d →
    A.bLaw (w.add v) (Matrix.fromRows x y)
        ((a ⊗ₛ d) ⊔ (b ⊗ₛ c)) (b ⊗ₛ d) =
      A.bLaw w x a b * A.bLaw v y c d

structure Width (a : ℝ) : Prop where
  pos : 0 < a
  width (w : Word X ι) (s : Sheet w.obj) (x : QCol w.axis) :
    A.W w s x (-(a * ‖x‖^2)) 0 = 0 ∧
    A.W w s x (a * ‖x‖^2) 0 = a * ‖x‖^2 * total s.obj.Cut

lemma Base.boxField {A : Atlas X ι} (b : A.Base) {a : ℝ} (hw : A.Width a)
    (w : Word X ι) (s : Sheet w.obj) :
    C10.BoxField a ((A.col w).d s) (A.W w s) where
  toBoxBase := b.box w s
  pos := hw.pos
  width := hw.width w s

def Dual (a : ℝ) (e : (w : Word X ι) → Biform w.axis) : Prop :=
  ∀ (w : Word X ι) (s : Sheet w.obj),
    DualVariation a ((A.col w).d s) (A.W w s)
      ((Nat.card s.idx : ℝ) • e w)

/-- Dual variation with raw error, uniformly over all words and sheets. -/
abbrev DualRaw {pos row : Type} [Fintype pos] [DecidableEq pos]
    (A : Atlas X (pos × Bool)) (a : ℝ) (P : C10.Patch) (S : Schedule pos row) : Prop :=
  A.Dual a (fun w => P.raw a S w.coord)

end Atlas
end OAI.NumberTheory.BSD.C11
