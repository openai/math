module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Palette
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Shimmer

/-!
# Recoloring the shimmer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG

open DG.Brand Filter

variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R} {Y : Type}
variable {A C : DGCat.{0}} {x : Y → K → A.Obj}
variable {P : Press.Plate K Y} {r : P.graph.Rep A.Obj}
variable {j : Enh A C}

@[instance_reducible] def Hue.recolor (t : Hue V x j)
    (e : ∀ ⦃X Z⦄, V.arr X Z → V.arr X Z) : Hue V x j :=
  ⟨fun y _ _ f => t.act y (e f)⟩

variable {I : Type} {l : Filter I}
  {t u : Hue V (leaf r) j}

lemma Shimmer.recolor (s : Shimmer l t.rep u.rep) (e) :
    Shimmer l (t.recolor e).rep (u.recolor e).rep := by
  obtain ⟨w,h⟩ := s
  refine ⟨w, ?_⟩
  intro a b f
  induction f with
  | base f =>
    simpa only [Hue.base] using! h (.base f)
  | aux y f =>
    simpa only [Hue.aux] using! h (.aux y (e f))
  | seq _ _ h k =>
    refine (h.and k).mono (fun i ht => ?_)
    obtain ⟨hi,ki⟩ := ht
    rw [Hue.seq,Hue.seq,Category.assoc,ki,← Category.assoc,hi,Category.assoc]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
