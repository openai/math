module

public import OAI.NumberTheory.Langlands.AR.Ladder
public import OAI.NumberTheory.Langlands.AR.Cylinder
public import OAI.NumberTheory.Langlands.AR.Register
public import OAI.NumberTheory.Langlands.AR.Hom.HomSat
public import OAI.NumberTheory.Langlands.Sq.Sq
public import OAI.NumberTheory.Langlands.Panel.Law.CanonicalLaw

/-!
# Target: building passive transitions

Given a ladder of arithmetic systems equipped with cylinders extending by a
register P (and P equipped with a Gaussian Book), construct passive panel
operators on the left transitions. The row categories are saturated first,
but on the level of additive functors the transitions are fixed throughout:
they are simply the left cylinders (extended to saturation).

The output includes compatibility on passive row extensions:
* range of a threshold projector = right cylinder of the corresponding
  cut in the register (or of its specialization, on windows);
* panel symmetry operators agree with cylinder action of register gates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

variable {I Ω : Type} {n : I → ℝ}

structure Builder {I : Type} (n : I → ℝ) (Ω : Type) where
  T : AR n
  t_flat : T.Flat
  P : T.C
  reg : Register Ω P
  R : ℕ → AR n
  flat i : (R i).Flat
  gen_dense i (Z : (R i).G) : ∃ X, Nonempty (Sq ((R i).gen X) Z)
  loc_dense i v (Z : (R i).L v) : ∃ X a b, Nonempty (Sq ((R i).win v X a b) Z)
  clock i : (R i).Stationary
  cyl i : Cylinder P (R i) (R (i+1))
  valid i : (cyl i).Valid
  clocks i : (cyl i).left.Clocks (clock i) (clock (i+1))
  swap i : (cyl i).CanSwap (cyl (i+1))

namespace Builder

variable [SatAPI] (b : Builder n Ω)

abbrev hom (i : ℕ) : Hom (b.R i).sat (b.R (i+1)).sat :=
  (b.cyl i).left.sat (b.valid i).scales
    ((b.cyl i).left.exactTop 1 (b.flat i) (b.flat _))

@[instance_reducible]
def toLadder
    (op : ∀ i, Panel.Gen Ω → (b.hom i).Cell (b.hom i)) :
    Ladder n Ω where
  R i := (b.R i).sat
  clock i := (b.clock i).sat
  step i := ⟨b.hom i, op i⟩

structure Output where
  op : ∀ i, Panel.Gen Ω → (b.hom i).Cell (b.hom i)
  good : (b.toLadder op).Good (.canonical Ω b.reg.book.rate)
  gate i e (X : (b.R i).C) :
    (op i (.gate e)).row.app ((b.R i).fill X) =
      (b.R (i+1)).fill.map (((b.cyl i).gate (b.reg.gate e)).row.app X)
  proj_gen i {ι : Type} [Fintype ι] (p : Page Ω ι) x t (X : (b.R i).C) :
    ((b.R (i+1)).sat.gen.map
      ((op i (.proj p x t)).row.app ((b.R i).fill X))).range =
      (b.cyl i).right X ((b.reg.book (p.point x)).ge t)
  proj_win i v {ι : Type} [Fintype ι] (p : Page Ω ι) x t (X : (b.R i).C) l r :
    ((((b.R (i+1)).sat.win v).map
      ((op i (.proj p x t)).row.app ((b.R i).fill X))).seg l r).range =
      (b.cyl i).rightWin v X (b.T.sp v ((b.reg.book (p.point x)).ge t) l r)

variable {b}

abbrev Output.ladder (o : b.Output) := b.toLadder o.op

end Builder

class BuilderAPI : Prop where
  builds {I Ω : Type} {n : I → ℝ} [SatAPI] [Finite Ω] [Nonempty Ω] (b : Builder n Ω) :
    Nonempty b.Output

opaque Builder.build [BuilderAPI] [SatAPI] [Finite Ω] [Nonempty Ω] (b : Builder n Ω) :
    b.Output :=
  (BuilderAPI.builds b).some

end OAI.NumberTheory.Langlands.AR
