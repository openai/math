module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.CoinSky
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Descent.DescentAF
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Cuts.CohExact
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! Descent of an arrow displayed on a positive observation. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications

open scoped Ac

namespace Descent

variable {A B : Metal} {F : A.C ⟶ B.C} {r : ℝ}
variable (d : F.Shows A.price B.price r)
variable (a : A.Good) (b : B.Good)

abbrev enter (d : F.Shows A.price B.price r) : AF A.heart B.heart :=
  Cuts.heartAF F.h (fun _ h => ⟨d.high h.1,d.low h.2⟩)

theorem scales_enter :
    letI := a.integral.iMeasured
    letI := b.integral.iMeasured
    (enter d).Scales r := by
  let := a.integral.iMeasured
  let := b.integral.iMeasured
  refine ⟨Cuts.heartAF_exact F.exact _,fun X => ?_,d.pos.le⟩
  rw [b.integral.iMeasured_length, a.integral.iMeasured_length]
  exact d.mass X.1

variable {Y : A.C.Obj}
include d

theorem reflect {X : A.heart} (i : F.h.obj Y ≅ F.h.obj X.1) :
    A.price.Ioc (-1/2) (-1/2+1) Y :=
  ⟨d.high_iff.mp (B.price.high_iso (d.high X.2.1) i.symm),
   d.low_iff.mp (B.price.low_iso (d.low X.2.2) i.symm)⟩

theorem reflectIso {X} (f : Y ⟶ X)
    {g : F.h.obj Y ⟶ F.h.obj X} [IsIso g] (h : F.h.map f = g) :
    IsIso f :=
  haveI := d.reflectsIsomorphisms
  haveI : IsIso (F.h.map f) := by rw [h]; infer_instance
  isIso_of_reflects_iso _ F.h

include a b

variable {X V : A.heart}

theorem recede_pin {p : Mor X V} (hp : p.Monic)
    {u : Y ⟶ V.1} (i : F.h.obj Y ≅ F.h.obj X.1)
    (h : i.hom ≫ F.h.map p.unheart = F.h.map u) :
    ∃ j : Y ≅ X.1, j.hom ≫ p.unheart = u ∧ F.h.map j.hom = i.hom := by
  let := a.integral.iMeasured
  let := b.integral.iMeasured
  have s := scales_enter d a b
  let Z : A.heart := ⟨Y,reflect d i⟩
  obtain ⟨f,hf,hg⟩ := pin (s.faithful d.pos) s.exact hp (X := Z) (a := .heart u)
    (.heart i.hom) h
  have := reflectIso d f.unheart (g := i.hom) hg
  exact ⟨asIso f.unheart,hf,hg⟩

theorem recede_epi {q : Mor V X} (hq : q.Epic)
    {u : V.1 ⟶ Y} (i : F.h.obj X.1 ≅ F.h.obj Y)
    (h : F.h.map q.unheart ≫ i.hom = F.h.map u) :
    ∃ j : X.1 ≅ Y, q.unheart ≫ j.hom = u ∧ F.h.map j.hom = i.hom := by
  let := a.integral.iMeasured
  let := b.integral.iMeasured
  have s := scales_enter d a b
  let Z : A.heart := ⟨Y,reflect d i.symm⟩
  obtain ⟨f,hf,hg⟩ := epi (s.faithful d.pos) s.exact hq (Y := Z) (a := .heart u)
    (.heart i.hom) h
  have := reflectIso d f.unheart (g := i.hom) hg
  exact ⟨asIso f.unheart,hf,hg⟩

theorem recede_cash {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M} {K : M → Sb V} {μ}
    {q : M → Mor V X} {u : M → (V.1 ⟶ Y)}
    (i : F.h.obj X.1 ≅ F.h.obj Y)
    (h : ∀ m, F.h.map (q m).unheart ≫ i.hom = F.h.map (u m)) :
    letI := a.integral.iMeasured
    LengthComplete A.heart → Assembly Ω K μ q →
    ∃ j : X.1 ≅ Y, (∀ m, (q m).unheart ≫ j.hom = u m) ∧ F.h.map j.hom = i.hom := by
  let := a.integral.iMeasured
  let := b.integral.iMeasured
  intro _ g
  have s := scales_enter d a b
  let Z : A.heart := ⟨Y,reflect d i.symm⟩
  obtain ⟨f,hf,hg⟩ := cash (s.faithful d.pos) s g (Y := Z) (a := fun m => .heart (u m))
    (.heart i.hom) h
  have := reflectIso d f.unheart (g := i.hom) hg
  exact ⟨asIso f.unheart,hf,hg⟩

end Descent
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
