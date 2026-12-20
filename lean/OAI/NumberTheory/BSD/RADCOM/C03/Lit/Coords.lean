module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Lit
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zonal
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- Compatibility with places, projectors and scalars. -/
structure Lit.Agrees {W : Coh} [W.Zonal] [W.Linear KB] (L : W.Lit ⊤) : Prop where
  line (r : RP) (t : ℝ) : L.line (t • Bill.atRP r) = (W.place r).line t
  project {r : RP} (S : Zone r) {h : ℝ} : 0 ≤ h →
    (W.project S ((W.place r).tape h)).im =
      W.bandCut ((W.place r).line (-h)) 1 (L.line ((-h) • (Sᶜ).bill))
  scalar (x : KB) : L.map (Mold.num (fun _ => x)) = (1 : W.G.Ob).sca x

class Coords (W : Coh) extends W.Zonal, W.Linear KB where
  coords : W.Lit ⊤
  agrees : @Lit.Agrees W toZonal toLinear coords

variable (W : Coh) [W.Coords]

abbrev lit : W.Lit ⊤ := Coords.coords

lemma lit_agrees : W.lit.Agrees := Coords.agrees

lemma lit_line (r : RP) (t : ℝ) : W.lit.line (t • Bill.atRP r) = (W.place r).line t :=
  W.lit_agrees.line r t

lemma lit_scalar (x : KB) :
    W.lit.map (Mold.num (fun _ => x)) = (1 : W.G.Ob).sca x :=
  W.lit_agrees.scalar x

namespace Map
variable {W} {V : Coh} [V.Coords]

class Coords (F : W.Map V) : Prop extends F.Zonal, F.Linear KB where
  lit : F.PreservesLit W.lit V.lit

variable (F : W.Map V) [F.Coords]

lemma lit : F.PreservesLit W.lit V.lit :=
  Coords.lit

lemma lit_obj {X : Mold} (h : X.Good ⊤) :
    F.c.ob (W.lit.obj X) = V.lit.obj X :=
  F.lit.obj h

lemma lit_map {X Y : Mold} {A : X.Mat Y} (h : A.Global ⊤) :
    F.g.arr (W.lit.map A) = V.lit.map A :=
  F.lit.map h

lemma lit_line (d : Bill) :
    F.c.ob (W.lit.line d) = V.lit.line d :=
  F.lit.line (by simp)

end Map
end OAI.NumberTheory.BSD.RADCOM.Coh
