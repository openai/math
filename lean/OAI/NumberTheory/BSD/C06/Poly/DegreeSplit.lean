module

public import OAI.NumberTheory.BSD.C06.Poly.DegreeMore
public import OAI.NumberTheory.BSD.C06.Poly.Many
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.FParts
import OAI.NumberTheory.BSD.C06.Poly.EulerSplit
import OAI.NumberTheory.BSD.C06.XP.Split
import OAI.NumberTheory.BSD.C03.NaryStrict

/-!
# Rank and degree Euler polynomial at split inputs

For external products: rank polynomials multiply and degree
polynomials satisfy Leibniz.
-/

set_option autoImplicit false

public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC (Geo)
open Filter

namespace OAI.NumberTheory.BSD.BLex
open EP

variable [EulerAPI] [AG.stage.GradeAPI] {E : Geo} {A : AC} [A.Tensor]

section
variable {s t u : Scope} {F : BLex (widthChart E s) A}
    {G : BLex (widthChart E t) A} {H : BLex (widthChart E u) A}

theorem XP₂.rankEuler (x : IsBox₂ F G H) (h : FParts₂ s t u)
    (hf : F.HasGood) (hg : G.HasGood) (hh : H.HasGood) :
    Split s t H.rankEuler F.rankEuler G.rankEuler :=
  x.gen.volEuler h hf.gen hg.gen hh.gen

theorem XP₂.degreeEuler (x : IsBox₂ F G H) (h : FParts₂ s t u)
    (hf : F.HasGood) (hg : G.HasGood) (hh : H.HasGood) :
    Leibniz s t H.degreeEuler F.degreeEuler F.rankEuler G.degreeEuler G.rankEuler := by
  apply Leibniz.of_tail
  filter_upwards [h.eventually_tail_add hh.eventually_degreeEuler, hf.eventually_good] with U ht hu
  filter_upwards [ht, hg.eventually_good] with V ht hv
  rw [ht, F.degreeEuler_eval hu, F.rankEuler_eval hu, G.degreeEuler_eval hv,
    G.rankEuler_eval hv, ← AC.Bundle.mass_tens]
  exact AdditiveInvariant.degree.iso (x.over.split h U V hu.valid hv.valid)

end

section
variable {ι : Type} [Fintype ι] {s : ι → Scope} {t : Scope}
variable {F : ∀ i, BLex (widthChart E (s i)) A} {G : BLex (widthChart E t) A}

theorem XP.rankEuler (x : IsBox F G) (h : FParts s t)
    (hf : ∀ i, (F i).HasGood) (hg : G.HasGood) :
    SplitMany s G.rankEuler (fun i => (F i).rankEuler) :=
  x.gen.volEuler h (fun i => (hf i).gen) hg.gen

theorem XP.degreeEuler [DecidableEq ι] (x : IsBox F G) (h : FParts s t)
    (hf : ∀ i, (F i).HasGood) (hg : G.HasGood) :
    LeibnizMany s G.degreeEuler (fun i => (F i).degreeEuler) (fun i => (F i).rankEuler) := by
  apply LeibnizMany.of_tail
  filter_upwards [h.eventually_tail_sum hg.eventually_degreeEuler,
    eventually_pi_tail (fun i => (hf i).eventually_good)] with W ht hw
  simp only [ht, fun i => (F i).degreeEuler_eval (hw i), fun i => (F i).rankEuler_eval (hw i)]
  rw [← AC.Bundle.mass_tensor (fun i => (F i).eval (W i))]
  exact AdditiveInvariant.degree.iso (x.over.split h W (fun i => (hw i).valid))

end
end OAI.NumberTheory.BSD.BLex
