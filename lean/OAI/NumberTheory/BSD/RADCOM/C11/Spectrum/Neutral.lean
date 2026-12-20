module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.SubEI
public import OAI.NumberTheory.BSD.RADCOM.C11.World.TestLaw

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

open Energy OAI.NumberTheory.HeckeWeil.AR

def prize {L : Type*} [Min L] [Len L] (D : Deg L ℝ) (x : L) (r t : ℝ) (y : L) : ℝ :=
  D.score t y + r * len (x ⊓ y)

/-- Greatest maximizer of the charged score. -/
structure Best {L : Type*} [LE L] [Min L] [Len L] (D : Deg L ℝ) (x : L) (r t : ℝ) (y : L) : Prop where
  reg : D.Reg y
  max {w} : D.Reg w → prize D x r t w ≤ prize D x r t y
  greatest {w} : D.Reg w → prize D x r t y ≤ prize D x r t w → w ≤ y

section

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] {S : Shell C}
variable {b : Blocks} {v : Dims b}

structure Setup (c : Chart S (Form v)) (q : S.Shapes) : Prop where
  law : c.MatrixLaw
  strict : q.Strict
  full {X} : 0 ≤ X → (c.test X).Full q
  closed {X : Form v} : X.PD → (c.test X).Closed
  bdd {X A} : 0 ≤ X → S.Ok A → ∃ B, ∀ U, c.Reg A U → (c.test X).deg A U ≤ B

structure Neutral (c : Chart S (Form v)) (A : S.F) : Prop where
  ok : S.Ok A
  total : c.d A = 0
  nonpos {x} : c.Reg A x → c.deg A x ≤ 0
  ei : (c.lat A).EIGood 0

structure Strong (c : Chart S (Form v)) (A : S.F) : Prop extends Neutral c A where
  amp {ι : Type} [Fintype ι] {s : C.Stack ι} {B} :
    (c.test 1).Stable s (fun _ => A) B → Neutral c B

end

local macro "aux " C:ident S:ident v:ident c:ident q:ident ", " p:term : term =>
  `(∀ {$C : Sheet} [Sheet.Ab $C] [Sheet.Length $C] [Sheet.Complete $C] {$S : Shell $C}
    {b : Blocks} {$v : Dims b} {$c : Chart $S (Form $v)} {$q : Shell.Shapes $S}, $p)

class StrongTheory : Prop where
  sub : aux C S v c q,
    ∀ {A}, Setup c q → Strong c A →
    ∀ {x}, c.Reg A x → c.deg A x = 0 → Strong c (q.sub A x) ∧ Strong c (q.quot A x)
  plane {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Tensor] [C.Rectangle] [C.Linear KB]
    {W : C.Ob} {β : Beta} {w : Plane β W} (hw : w.Valid)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (q : I → UQuat) :
    Setup (w.phase q).free ((W.word I).columnShell.freeShapes (w.phase q).Reg) ∧
    Strong (w.phase q).free ((W.word I).columnShell.embed (W.word I).oneCol)

class TransparencyTheorem : Prop where
  common : aux C S v c q,
    Setup c q →
    ∀ {X X' Y : Form v}, 0 ≤ X → 0 ≤ X' → 0 ≤ Y →
    (X + Y).PD → (X' + Y).PD →
    (∀ D : Form v, D ≤ 0 → Y.dot D = 0 → X.dot D = X'.dot D) →
    ∀ {A B F : S.F} {f g : C.Arr}, Neutral c A →
    (c.test 1).Tight B A f → f.Mono → (c.test 1).Tight B F g → g.Epi →
    (c.test Y).d B = 0 → (c.test Y).d F = 0 →
    ∀ {K}, c.Reg F K → (c.test Y).deg F K = 0 → ∀ {r}, 0 ≤ r → ∀ t,
    ∃ U, Best ((c.test X).D F) K r t U ∧ Best ((c.test X').D F) K r t U ∧
      (c.test Y).deg F U = 0

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
