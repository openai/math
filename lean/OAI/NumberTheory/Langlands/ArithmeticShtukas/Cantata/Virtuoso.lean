module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cantata.Frets
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod.Warm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod.Sunrise
public import OAI.NumberTheory.Langlands.Low.Dock

/-! # Output for the guitar pod -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cantata

open CategoryTheory.Langlands

open FundamentalCurve Cyc
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  {A : Cloud} {G : TFun B.R.N A.N} {F : TFun A.N (FB C)}
  {d : Donor T.K} (f : Cantata d (G.seq F))

local notation "S" => T.atLevel d.joined
local notation "ev" t => AF.seq (AF.seq G.toAF F.toAF) (win t)

variable [Subsingleton (Eval C)] [A.Central] [Wires.ExtensionKit.{0,0}]

/-- The desired properties of the pod constructed on the moving horizontal cuts. -/
structure Virtuoso (L : Low.Dock A F) : Prop extends Fingered f where
  /-- Horizontal graphs yield primitives. It's enough to check graph property
  at a single point through all durations. -/
  tables {X Y} (x : (S).sys.pred (bip X Y)) (z : Pt d.p) :
    (∀ t, 0 < t → ∃ m, (ev t).graphSb m = f.cut z.val t x) → ∃ u, f.Table x u
  /-- All dynamic cuts at the given level realized exactly by polynomial
  idempotents through all durations. -/
  split (n : ℕ) {X} (x : (S).sys.pred X) (hx : (T.atLevel (d.rung n)).mem ((S).incl x)) :
    ∃ m : Pt d.p → A.W.Mat (G X) (G X),
      (f.guitar toFingered).pod.At n m ∧
      ∀ z, m z ≫ₐ m z = m z ∧ ∀ t (ht : 0 < t),
        (A.W.coeff (m z) t).range = L.cut ht (f.cut z.val t x)
  warm : (f.guitar toFingered).pod.Warm
  separates : (f.guitar toFingered).pod.Separates

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cantata
