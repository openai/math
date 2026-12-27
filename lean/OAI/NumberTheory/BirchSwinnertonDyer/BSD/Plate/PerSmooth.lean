module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Alg.PerComparison

/-!
# Comparing periods via smooth forms

For proving an algebraic period equals the smooth de Rham period on
particular cycles: compare images in smooth de Rham hypercohomology
(or compare cycles, vertexwise).

All smooth terms here are taken after extending the base to ℂ, via
`Alg.stage r`. The underlying stage of a base-changed space is
definitionally also the stage of the original space at the given
complex point, though matching that via unification can be expensive.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

open Sing

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {D E K : Dia (QP R)} {k l : ℤ}
variable {C C' : Dia (SNC R)} {X Y Z : QP R} {P Q : SNC R}
variable {r s : R →+* ℂ}

namespace Dia

variable (D) (r : R →+* ℂ)

theorem per_eq (x) :
    D.per r x = (D.map (Alg.stage r)).smPer ((Alg.toSmooth r).ev D x) :=
  congrArg (fun g => g.ev D x) (Alg.period_eq r)

/-- Two classes have the same period iff they coincide in smooth hypercohomology. -/
theorem per_eq_glob_iff (x) (y : (D.map (Alg.stage r)).ev Glob) :
    D.per r x = (D.map (Alg.stage r)).globPer y ↔
      (Alg.toSmooth r).ev D x = Sm.fromGlob.ev (D.map (Alg.stage r)) y := by
  rw [per_eq, ← smPer_fromGlob]
  exact (smPer_bijective _).injective.eq_iff

theorem per_glob {x y}
    (hx : (D.eval (Alg R)).Cycle x) (hy : ((D.map (Alg.stage r)).eval Glob).Cycle y)
    (e : (Alg.toSmooth r).eval D x = Sm.fromGlob.eval (D.map (Alg.stage r)) y) :
    D.per r ((D.eval (Alg R)).cl x hx) =
      (D.map (Alg.stage r)).globPer (((D.map (Alg.stage r)).eval Glob).cl y hy) := by
  rw [per_eq_glob_iff, Theory.Hom.ev_cl, Theory.Hom.ev_cl]
  exact DG.cl_congr e

theorem per_glob_vertex {x y}
    (hx : (D.eval (Alg R)).Cycle x) (hy : ((D.map (Alg.stage r)).eval Glob).Cycle y)
    (e : ∀ i, (Alg.toSmooth r).app (D.X i) (D.get (Alg R) x i) =
      Sm.fromGlob.app ((Alg.stage r).obj (D.X i)) ((D.map _).get Glob y i)) :
    D.per r ((D.eval (Alg R)).cl x hx) =
      (D.map (Alg.stage r)).globPer (((D.map (Alg.stage r)).eval Glob).cl y hy) :=
  D.per_glob r hx hy (eval_ext fun i =>
    ((Alg.toSmooth r).get_eval₀ D x i).trans
      ((e i).trans (Sm.fromGlob.get_eval₀ (D.map (Alg.stage r)) y i).symm))

end Dia

namespace QP

open scoped BSD.Common.Analytic

variable (X) (r : R →+* ℂ)

theorem per_eq (x) :
    X.per r x = ((X.bc r).scene (.id ℂ)).smPer (((Alg.toSmooth r).app X).H x) :=
  (Dia.of X).per_eq r x

/-- Two classes have the same period iff they coincide in smooth hypercohomology. -/
theorem per_eq_glob_iff (x) (y : ((X.bc r).scene (.id ℂ)).dR.H) :
    X.per r x = ((X.bc r).scene (.id ℂ)).per y ↔
      ((Alg.toSmooth r).app X).H x = ((X.bc r).scene (.id ℂ)).dRToRΓ.H y :=
  (Dia.of X).per_eq_glob_iff r x y

theorem per_glob {x y}
    (hx : ((Alg R).obj X).Cycle x)
    (hy : ((X.bc r).scene (.id ℂ)).dR.Cycle y)
    (e : (Alg.toSmooth r).app X x = ((X.bc r).scene (.id ℂ)).dRToRΓ y) :
    X.per r (((Alg R).obj X).cl x hx) =
      ((X.bc r).scene (.id ℂ)).per (((X.bc r).scene (.id ℂ)).dR.cl y hy) := by
  rw [per_eq_glob_iff, DG.Hom.H_cl, DG.Hom.H_cl]
  exact DG.cl_congr e

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
