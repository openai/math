module

public import OAI.NumberTheory.BSD.C11.A.Twin.Easel
public import OAI.NumberTheory.BSD.C11.A.Twin.Prefix
public import OAI.NumberTheory.BSD.C11.A.Twin.Copies
public import OAI.NumberTheory.BSD.C11.A.Bridge.Defs
public import OAI.NumberTheory.BSD.C11.Script.Defs
public import OAI.NumberTheory.BSD.C12.Diag.Neutral
public import OAI.NumberTheory.BSD.C12.Diag.Tensor
public import OAI.NumberTheory.BSD.Central.Nearest.Def
public import OAI.NumberTheory.BSD.C09.Quaternion.MulRight
public import OAI.NumberTheory.BSD.C10.Reactor.D

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness Stage Obj

variable {G : PhaseGroup} {D : Deck G} {I : Type}

/-- Simultaneous outer deck diagrams for both facets and every probe. -/
structure Twin (b : Bool) (E : D.Shop I) (ι : Type) (X : E.M.Obj) extends Easel b E X where
  pic (f : Facet) (x : QCol ι) : E.toScreen.Rep f y

/-- Such diagrams for every word. -/
structure Twins (b : Bool) (E : D.Shop I) (ι : Type) (X : E.M.Obj) where
  atWord (w : Word X ι) : Twin b E w.axis w.obj

variable {b : Bool} {E : D.Shop I} {ι : Type} {X : E.M.Obj}

def Easel.neut (e : Easel b E X) (f : Facet) : E.toScreen.Rep f e.y :=
  (E.toEnv.neut f e.n).rebase e.gen.iso

/-- Include the neutral diagram on either facet as well. -/
def Twin.rep (t : Twin b E ι X) (f : Facet) : Option (QCol ι) → E.toScreen.Rep f t.y
  | some x => t.pic f x
  | none => t.neut f

namespace Twin

variable {f : Facet}
variable (u : Ultrafilter I)

open scoped Quaternion

/-- Probe value for the variant diagram at rotation z. -/
def probe (x : Option (QCol ι)) (z : f.Zs I G) : QCol ι :=
  QCol.mulRight (x.getD 0) (z.lim u).mark

theorem probe_none (z : f.Zs I G) :
    probe u (none : Option (QCol ι)) z = 0 :=
  QCol.zero_mulRight _

theorem probe_some (x : QCol ι) (z : f.Zs I G) :
    probe u (some x) z = QCol.mulRight x (z.lim u).mark := rfl

theorem probe_one (x : Option (QCol ι)) :
    probe u x (1 : f.Zs I G) = x.getD 0 := by
  simp [probe]

theorem probe_some_one (x : QCol ι) : probe u (some x) (1 : f.Zs I G) = x :=
  probe_one u (some x)

theorem probe_map_mul {κ : Type} [Fintype ι]
    (A : Matrix κ ι ℍ) (x : Option (QCol ι)) (z : f.Zs I G) :
    probe u (x.map (A * ·)) z = A * probe u x z := by
  cases x <;> simp only [Option.map_none, probe_none, Matrix.mul_zero, Option.map_some,
    probe_some, QCol.mul_mulRight]

end Twin

namespace Twins

variable (T : Twins b E ι X) (S : Script X ι)

/-- Test a scalar degree-level property at every word and every pair. -/
structure Check (T : Twins b E ι X) (P : (w : Word X ι) → (s : Sheet w.obj) → QCol w.axis →
    {y : E.B.G.Obj} → (s.obj.Cut → y.Cut) → Degree y.Cut → Prop) : Prop where
  unary (w s f x z) :
    P w s (Twin.probe E.u x z)
      ((T.atWord w).sheet s).image
      (((T.atWord w).rep f x).form z |>.copies s.idx |>.D)
  binary (w v : Word X ι) (s f x z f' x' z') :
    P (w.add v) s (Matrix.fromRows (Twin.probe E.u x z) (Twin.probe E.u x' z'))
      (((T.atWord w).tens (T.atWord v).toEasel).sheet s).image
      ((((T.atWord w).rep f x).form z).tens (((T.atWord v).rep f' x').form z') |>.copies s.idx |>.D)

/-- Alignment with arithmetic columns. -/
structure Good (T : Twins b E ι X) (S : Script X ι) : Prop where
  valid (w f x) : ∃ a, ((T.atWord w).rep f x).Valid a
  fit : T.Check (fun w s x {_} i h => Matches i (((S.col w).d s).probe x) h)
  wit (w s f x U) : ((S.col w).d s).reg U →
    (Deck.Screen.Rep.pi (fun _ : s.idx => (T.atWord w).rep f x)).Witness
      (((T.atWord w).sheet s).image U)
  pairWit (w v : Word X ι) (s f x x' U) : ((S.col (w.add v)).d s).reg U →
    (Deck.Screen.Rep.pi (fun _ : s.idx =>
      ((T.atWord w).rep f x).tens ((T.atWord v).rep f x'))).Witness
      ((((T.atWord w).tens (T.atWord v).toEasel).sheet s).image U)

/-- Prefix estimate during finite stage manipulations. -/
def Claims : Prop :=
  ∀ w s x, Sketch ((S.col w).d s).reg
    ((T.atWord w).sheet s).image
    ((T.atWord w).sheet s).gen.defect
    (((T.atWord w).pic .hor x).form 1 |>.copies s.idx |>.D)
    (((T.atWord w).pic .ver x).form 1 |>.copies s.idx |>.D)

/-- Bridge estimate during finite stage manipulations. -/
def Weaves (β : ℝ) (fee : (w : Word X ι) → Sheet w.obj → QCol w.axis → ℝ) : Prop :=
  T.Check (fun w s x {_} i h =>
    Bridge i ((S.col w).d s).reg (((S.col w).d s).probe x) h β (fee w s x))

/-- Final properties needed. -/
structure Final (T : Twins b E ι X) (S : Script X ι) : Prop extends T.Good S where
  neutral : T.Check (fun _ _ _ {_} _ h => h.Neutral)
  prefixBound (w s x) : Recognize (((S.col w).d s).probe x)
    ((T.atWord w).sheet s).image
    ((T.atWord w).sheet s).gen.defect
    (((T.atWord w).pic .hor x).form 1 |>.copies s.idx |>.D)
    (((T.atWord w).pic .ver x).form 1 |>.copies s.idx |>.D)

end Twins
end OAI.NumberTheory.BSD.C11
