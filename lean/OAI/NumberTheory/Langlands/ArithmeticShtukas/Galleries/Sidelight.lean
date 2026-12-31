module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Panels.Backside
public import OAI.NumberTheory.Langlands.UFrame.Spool

/-!
# Single-width literal prescription

At full repeat pin the Panels, so also the literal fixed-width
category recipe, on both sides. Componentwise wire semantics and
lengths. Any local sample `U.lowSpool`.

Window-wire nomenclature on spool wires need not agree with an
actor's PA wire names; `j` translates, tensor-compatible over all
widths at once.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open CategoryTheory.Langlands

open scoped Ac Topology
open MeasureTheory Filter

variable [Serre.Available.{0}] [LocalLimitsKit.{0,0}]
variable {I : Type} (U : UFrame I)
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] (e : Eval C)
variable {K : Ac.{0}} [Tensor K] (S : SpoolData K) (F : TFun K (FB C))
  (h : ∀ X, evlen e (win 1 (F X)) = S.mass X)

local notation "R" => U.repeating (Measure.dirac e)
local notation "P" => LocalRecipe.plan R
local notation "D" => U.evalLimit e
local notation "N" => U.spool (fun _ => S)
local notation "cast" => U.lowSpool e S F h
local notation "pick" => U.spoolEval (fun _ => S)


include h in
/-- Fixed width panels on the spool wires. -/
def sidelight (d : ℝ) : Panels P N where
  glass i := (U.lowSingle S F i).toAF.seq (win d)
  ok X := (P).ok_rep (win d (cast X))

structure Daylight : Prop where
  weight (i : I) (X : C) : (P).weight i X = ENNReal.ofReal (evlen e X)
  length (X : D) : Tendsto (fun i => evlen e (X.rep i)) U.f (𝓝 (len D X))
  tick (d : ℝ) (X : D) :
    tau d X = (P).map X X (fun i => tau d (X.rep i))
  tail {X X' Y Y' : D} (f : ∀ i, Mor (X.rep i) (X'.rep i)) (g : ∀ i, Mor (Y.rep i) (Y'.rep i)) :
    ((P).map X X' f) ⊗ₐ ((P).map Y Y' g) =
      (P).map _ _ (fun i => (f i) ⊗ₐ (g i))
  component (d : ℝ) (X : N) (i : I) :
    (win d (cast X)).rep i = win d (F (X.1 i))
  wire (d : ℝ) (X : N) :
    win d (cast X) = (sidelight U e S F h d).glassObj X
  arrow (d : ℝ) {X Y : N} (f : Mor X Y) :
    (win d).map ((cast).map f) =
      (P).map _ _ (fun i => (win d).map (F.map ((pick i).map f)))
  tensor (d : ℝ) (X Y : N) :
    (win d).map ((cast).mul X Y).hom =
      (P).map _ _ (fun i => (win d).map (F.mul (X.1 i) (Y.1 i)).hom)
  unit (d : ℝ) :
    (win d).map ((cast).unit.hom) =
      (P).map _ _ (fun _ => (win d).map F.unit.hom)
  downwards {a b} (hab : a ≤ b) (X : N) :
    down (cast X) hab =
      (P).map _ _ (fun i => down (F (X.1 i)) hab)
  upwards {a b} (hab : a ≤ b) (X : N) :
    up (cast X) hab =
      (P).map _ _ (fun i => up (F (X.1 i)) hab)

theorem daylight : Daylight U e S F h where
  weight i X := by
    change ENNReal.ofReal (∫ z, evlen z X / 1 ∂Measure.dirac e) = _
    simp
  length X := by
    refine ((R).transfers X).congr fun i => ?_
    change (∫ z, evlen z (X.rep i) / 1 ∂Measure.dirac e) = _
    simp
  tick _ _ := rfl
  tail f g := ((P).map_tensor _ _ _ _ f g).symm
  component _ _ _ := rfl
  wire _ _ := rfl
  arrow _ _ _ _ := rfl
  tensor _ _ _ := rfl
  unit _ := rfl
  downwards _ _ := rfl
  upwards hab X := (R).up_zoom _ (U.lowZoomOK e S F h X) hab

variable {A : Ac.{0}} [Tensor A]

/-- At each width the passive category of subquotients of the
actor-window wires is exactly the band category inside D. -/
def Fixed (G : TFun A (FB D)) : Prop :=
  ∀ d (x : D),
    (∃ y, Nonempty (IsoA ((sidelight U e S F h d).push y) x)) ↔
      ∃ X : A, Panels.Subq (win d (G X)) x

theorem fixed
    (G : TFun A (FB D)) (j : TFun N A)
    (surj : Function.Surjective j.obj)
    (hc : j.seq G = cast) :
    Fixed U e S F h G := by
  intro d x
  rw [(sidelight U e S F h d).transparent.image]
  simp_rw [← (daylight U e S F h).wire]
  rw [← hc]
  symm
  exact surj.exists

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
