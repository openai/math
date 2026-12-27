module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Slate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Sys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Fast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectQuick
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalControl

/-!
# Price for using the slates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Furnace

open _root_.CategoryTheory CategoryTheory P2 P3 Vol BSD.Bound

variable (R : Realization) {I : Type} {b : Log.Budget I} {D : I → R.Rect}

private abbrev cmp (d : R.Rect) := R.rep.native.compare (Lat.rawFrame R.W.actA) d

private lemma tame_cmp (fast : Box.Fast b D) :
    Lat.ScaledTame b (fun i => (cmp R (D i)).hom) ∧
    Lat.ScaledTame b (fun i => (cmp R (D i)).inv) := by
  let J := Σ i, (D i).Index
  let X := fun i => R.rectW.obj (D i)
  have fast' := fast.comp (fun j : J => j.1)
  constructor
  · change Lat.ScaledTame b (fun i => ∑ j : (D i).Index,
      Lat.evalProj R.W.actA (X i) j ≫ 𝟙 _ ≫ Box.d R.VDiagram (D i) j)
    simp only [Category.id_comp]
    refine .sum fast.card ?_
    exact Lat.ScaledTame.comp (Lat.scaledTame_evalProj _) (R.scaled_d fast' _)
  · change Lat.ScaledTame b (fun i => ∑ j : (D i).Index,
      Box.c R.VDiagram (D i) j ≫ 𝟙 _ ≫ Lat.evalIncl R.W.actA (X i) j)
    simp only [Category.id_comp]
    refine .sum fast.card ?_
    exact (R.scaled_c fast' _).comp (Lat.scaledTame_evalIncl _ (R.quick_impl.obj fast'))

variable {C : Context} {u : I → ℝ} {E : I → Raw.Sheet C}
  {X Y : I → Log.Raw C.R.A}

private lemma priced {f : ∀ i, X i ⟶ Y i} (hf : C.tame.GoodMap u f) :
    Weight u (fun _ => 0) (fun i => (C.R.evalLat.map (f i)).arch) := by
  obtain ⟨p,h⟩ := (Lat.scaledTame_evalRaw
    (hf.good (Subtype.val (p := fun i => f i ≠ 0)) Subtype.property)).weight
  refine ⟨p,fun i t ht => ?_⟩
  by_cases e : f i = 0
  · simp [e]
  exact h ⟨i,e⟩ t ht

private lemma comp {X Y Z : I → Ban ℝ C.R.sat} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    (hf : Weight u (fun _ => 0) f) (hg : Weight u (fun _ => 0) g) : Weight u (fun _ => 0) (fun i => f i ≫ g i) := by
  simpa using hf.comp hg

lemma stroke_price {f : ∀ i, (E i).lamp ⟶ X i}
    (fast : Box.Fast (.basic u) (fun i => (E i).rect)) (hf : C.tame.GoodMap u f) :
    (board C ℝ).Weigh u (fun _ => 0) (fun i => (stroke (E i) (f i)).arch) :=
  (weigh_iff C).mpr (comp (tame_cmp C.R fast).2.weight (priced hf))

lemma back_price {f : ∀ i, X i ⟶ (E i).lamp}
    (fast : Box.Fast (.basic u) (fun i => (E i).rect)) (hf : C.tame.GoodMap u f) :
    (board C ℝ).Weigh u (fun _ => 0) (fun i => (back (E i) (f i)).arch) :=
  (weigh_iff C).mpr (comp (priced hf) (tame_cmp C.R fast).1.weight)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Furnace
