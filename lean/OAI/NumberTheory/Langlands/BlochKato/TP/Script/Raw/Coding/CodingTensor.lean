module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding.CodingCol
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridTensor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.RawTensor
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
public import OAI.NumberTheory.Langlands.ULPlan.ShapeColumns
import OAI.NumberTheory.Langlands.ULPlan.ConsoleTransfer

/-!
# Tensor product coding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open Filter

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{0}] {α P V : Type}
variable [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]
variable [SemilatticeSup P] [Nonempty P]

namespace Raw.Coding

variable (s : Shape) (e : s.pos ≃ α)
  {g : α → Grid (U.ranked C).cat P} {a : α → ∀ i, Raw (C i) P}
  (c : ∀ k, Coding (a k) (g k))

def combine : Coding (fun i => Raw.tensor s e (fun k => a k i)) (Grid.tensor s e g) where
  out p i := (U.ranked C).boxOut s (fun k => (g (e k)).obj (p (e k)))
    (fun k => (c (e k)).out (p (e k)) i)
  onto p := by
    filter_upwards [eventually_all.mpr (fun k => (c (e k)).onto (p (e k)))] with i hi
    refine ⟨(U.ranked C).monic_boxOut _ _ _ (fun k => (hi k).1), ?_⟩
    exact ((U.ranked C).range_boxOut _ _ _).trans (congrArg s.box (funext fun k => (hi k).2))
  map {p q} h := by
    let X (p : α → P) k := (g (e k)).obj (p (e k))
    choose f hf he using fun k => (c (e k)).map (h (e k))
    refine ⟨fun i => (U.ranked C).boxArr s (X p) (X q) i (fun k => f k i), ?_, ?_⟩
    · exact ((U.ranked C).map_boxArr _ _ _ _).trans (congrArg s.map (funext hf))
    · filter_upwards [eventually_all.mpr he] with i hi
      exact ((U.ranked C).boxSeq _ _ _ _ _).trans (congrArg _ (funext hi))

theorem combine_cols {J : Type*} [Finite J] (p : α → P)
    (k : s.pos) (D : ∀ i, Sb (copies J (a (e k) i).Y)) :
    s.column (fun k => (g (e k)).obj (p (e k))) k ((c (e k)).cols (p (e k)) D) =
      (combine s e c).cols p (fun i => s.column (fun k => (a (e k) i).Y) k (D i)) := by
  unfold cols
  rw [← (U.ranked C).columns_boxColumn]
  apply ULPlan.Console.take_congr_ae
  filter_upwards [eventually_all.mpr (fun k => (c (e k)).onto (p (e k)))] with i hi
  exact (U.ranked C).boxColumn_pull _ _ _ (fun k => (hi k).1) _ _

end Raw.Coding

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
