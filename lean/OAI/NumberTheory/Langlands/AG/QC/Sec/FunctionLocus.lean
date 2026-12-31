module

public import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions

import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul
import OAI.NumberTheory.Langlands.AG.SpaceNear

/-!
# Units and nonvanishing for functions
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.QC.Sec

open Space

variable {k : Type} [CommRing k] {X Y : Space k}
  {A : CommAlgCat.{0} k} (s : (unit X).Sec)

lemma isUnit_iff_eval :
    IsUnit s ↔ ∀ {A} (x : X A), IsUnit (s.eval x : A) := by
  constructor
  · exact fun h _ x => h.map (evalAlgHom x)
  · intro h
    let t : (unit X).Sec := {
      eval {A} x := (↑(h x).unit⁻¹ : A)
      naturality {B C x y} φ e := by
        change φ.hom _ = _
        apply (h y).mul_left_cancel
        rw [IsUnit.mul_val_inv, ← s.naturality_unit φ e]
        change φ.hom _ * φ.hom _ = 1
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
    }
    exact isUnit_iff_exists_inv.mpr ⟨t, ext fun _ _ => IsUnit.mul_val_inv _⟩

lemma point_mem_nonvanishing_function (x : X A) (p : PrimeSpectrum A) :
    point x p ∈ s.nonvanishing ↔ s.eval x ∉ p.asIdeal :=
  point_mem_nonvanishing_frame s (Line.Frame.one x) p

lemma away_mem_function (x : X A) :
    s.away.mem x ↔ IsUnit (s.eval x : A) := by
  rw [isUnit_iff_primes]
  exact forall_congr' fun p => s.point_mem_nonvanishing_function _ p

lemma nonvanishing_function_univ :
    s.nonvanishing = Set.univ ↔ IsUnit s := by
  rw [isUnit_iff_eval]
  constructor
  · intro h _ x
    rw [← s.away_mem_function]
    exact fun _ => h.ge (Set.mem_univ _)
  · intro h
    refine Set.eq_univ_of_forall fun p => ?_
    cases p with
    | point A x p => exact (s.away_mem_function x).mpr (h x) p

lemma nonvanishing_pullAlgHom (f : Y ⟶ X) :
    (pullAlgHom f s).nonvanishing = ptMap f ⁻¹' s.nonvanishing :=
  s.nonvanishing_pull (Line.one X).isLine.isBundle f

lemma isUnit_pullAlgHom (f : Y ⟶ X) :
    IsUnit (pullAlgHom f s) ↔ Set.range (ptMap f) ⊆ s.nonvanishing := by
  rw [← nonvanishing_function_univ, nonvanishing_pullAlgHom, Set.preimage_eq_univ_iff]

end OAI.NumberTheory.Langlands.AG.QC.Sec
