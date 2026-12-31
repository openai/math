module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LocalSingularAPI
public import OAI.Probability.Langlands.CappedBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
public import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Strict signals sustain singular laws
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith
open scoped Ac

namespace Sustain

open Probability.Langlands

variable {R : Arith} (v : R.Place) [v.Central]
variable {X Y : R.B} (f : Mor X Y)

lemma epi (h : (R.obj.map f).Epic) (d : ℝ) :
    ((win d).map (v.formalF.map f)).Epic := by
  have s : ShortExactA _ (R.obj.map f) :=
    ⟨Sb.incl_monic _,(R.obj.map f).exact_ker,h⟩
  exact (v.short_reduce (-d) 0 s).epic

lemma sat (h : (R.obj.map f).SatMono) (d : ℝ) :
    ((win d).map (v.formalF.map f)).Monic := by
  have b := h.bundle
  have s : ShortExactA (R.obj.map f) _ :=
    ⟨h.monic,(R.obj.map f).exact_range,Sb.proj_epic _⟩
  exact (v.short_reduce (-d) 0 s).monic

variable [LocalSingAPI R] (e : v.Eval) {P Q : v.L}

private lemma capped (g : Mor P Q) : Capped (v.singLaw e g) := by
  obtain ⟨t,h⟩ := v.exists_hasBound g
  exact ⟨inferInstance,t,v.singLaw_ceiling e h⟩

private lemma call (g : Mor P Q) (t : ℝ)
    (u : Mor (v.formalF (v.ofL P)) (v.formalF (v.ofL Q)))
    (h : (bd v.Tors).map u = v.bounded.map g ≫ₐ (tauIso t _).hom)
    (x : ℝ) :
    callPayoff (v.singLaw e g) x = e.length.rk ((win (t-x)).map u) := by
  have b : v.HasBound g t := ⟨u,h⟩
  rw [← (BF.Bound.lift_eq b u).mpr h]
  exact v.singCall_win e b x

lemma pre (h : (R.obj.map f).Epic) (g : Mor (v.atL Y) Q) :
    v.singLaw e (v.atL.map f ≫ₐ g) = v.singLaw e g := by
  refine Capped.ext (capped ..) (capped ..) fun x => ?_
  obtain ⟨t,u,hu⟩ := v.exists_hasBound g
  rw [call v e _ t (v.formalF.map f ≫ₐ u), call v e _ t u hu,
    AF.map_seq, e.length.rk_epic_seq (epi v f h _)]
  erw [AF.map_seq,hu,AF.map_seq,Mor.seq_assoc]
  rfl

lemma post (h : (R.obj.map f).SatMono) (g : Mor P (v.atL X)) :
    v.singLaw e (g ≫ₐ v.atL.map f) = v.singLaw e g := by
  refine Capped.ext (capped ..) (capped ..) fun x => ?_
  obtain ⟨t,u,hu⟩ := v.exists_hasBound g
  rw [call v e _ t (u ≫ₐ v.formalF.map f), call v e _ t u hu,
    AF.map_seq, e.length.rk_seq_monic _ (sat v f h _)]
  erw [AF.map_seq,hu,AF.map_seq,Mor.seq_assoc,Mor.seq_assoc,tauIso_nat]
  rfl

end Sustain
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
