module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Plume
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Specialization of a finite flag as both a join and a meet
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith

namespace Plume

variable {R : Arith} {v : R.Place} (σ : Specialization v)

section

variable [LengthComplete R.G] (A : R.Bundle) (f : Plume A.Cut)

abbrev join :=
  Finset.univ.sup' Finset.univ_nonempty fun i =>
    σ.strip (f.level 0) (f.level i) A (f.ge i)

abbrev meet :=
  Finset.univ.inf' Finset.univ_nonempty fun i =>
    σ.strip (f.level i) (f.level f.last) A (f.gt i)

end

variable [LengthComplete R.G] (A : Row R.B) (f : Plume A.bdl.Cut)

abbrev old := A.ofScore ⟨f.F, f.limits.l2⟩

variable [LMS.CompletionTheory.{0}] [σ.Good]

theorem lattice :
    (f.join σ A.bdl).pt = σ.app (f.old A) ∧ f.meet σ A.bdl = f.join σ A.bdl := by
  let u : LatticeHom (v.Lat A.bdl) (v.Total A) :=
    { toFun := fun x => ⟨x.pt⟩
      map_sup' := fun x y => Weight.ext (Place.Lat.pt_sup x y)
      map_inf' := fun x y => Weight.ext (Place.Lat.pt_inf x y) }
  have h : (σ.prismSystem A).Sends f.F ⟨σ.app (f.old A)⟩ := by
    have s := σ.sends_app (f.old A)
    rw [old, Row.toScore_ofScore] at s
    exact s
  have := BTMetric.rankCC (v.Total A)
  obtain ⟨a,b⟩ := f.captured (σ.prismSystem A) h
  have floor : u (f.join σ A.bdl) = f.floor (σ.prismSystem A) := by
    rw [join, Finset.apply_sup'_eq_sup'_comp _ _ (map_sup u)]
    exact Finset.sup'_congr _ rfl (fun i _ => Weight.ext
      (σ.strip_prismSystem _ (f.first i) _).symm)
  have ceiling : u (f.meet σ A.bdl) = f.ceiling (σ.prismSystem A) := by
    rw [meet, Finset.apply_inf'_eq_inf'_comp _ _ (map_inf u)]
    exact Finset.inf'_congr _ rfl (fun i _ => Weight.ext
      (σ.strip_prismSystem _ (f.final i) _).symm)
  rw [← floor] at a
  rw [← ceiling] at b
  exact ⟨congrArg Weight.val a, Place.Lat.pt_injective (A := A) <|
    congrArg Weight.val (b.trans a.symm)⟩

end Plume
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
