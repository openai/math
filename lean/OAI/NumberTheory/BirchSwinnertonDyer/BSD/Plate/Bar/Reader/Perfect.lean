module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Scope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Pairing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Probe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Sounding
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BCoeffs

/-!
# The perfect pairing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory


namespace Bar.Reader

open Sing Function
open Common TruncPath
open scoped TensorProduct

variable {B B' X : TopCat.{0}} {S : Reader B X} {S' : Reader B' X}
  {T : Reader X X} {x y : X} {K : Type} [Field K] {d : ℕ}


lemma ft (S : Reader B X) (b : FiniteType B) (a : FiniteType X) (d : ℕ) :
    (S.W d).FiniteType :=
  fun _ => S.step_induction (P := fun Z => FiniteType Z)
    (fun e h => h.homotopyEquiv (TopCat.homeoOfIso e).toHomotopyEquiv) b
    (fun _ h => h.prod a) _

namespace Ends

variable (s : S.Ends x y) [PathConnectedSpace X] (a : FiniteType X)
include s a

def pZero (d : ℕ) (K : Type) [Field K] :
    ((S.W d).B K).slice 0 →ₗ[K] P K d x y →ₗ[K] K :=
  (s.pair d K).comp (((S.W d).B K).sliceSubmodule K 0).subtype

lemma pZero_left : Bijective (s.pZero d K) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr (fun c e => Subtype.ext (s.detected a c.2 e)), ?_⟩
  intro f
  obtain ⟨v,hv,e⟩ := s.hears f
  exact ⟨⟨v,hv⟩,e⟩



lemma paths_finite : Module.Finite K (P K d x y) := by
  have := s.dot.uniq
  have := (S.ft (.subsingleton _) a d).finite_self K
  have : Module.Finite K (((S.W d).B K).slice 0) :=
    inferInstanceAs (Module.Finite K (((S.W d).B K).sliceSubmodule K 0))
  have : Module.Finite K (Module.Dual K (P K d x y)) :=
    Module.Finite.of_surjective _ (s.pZero_left (d := d) (K := K) a).2
  exact Module.Finite.of_injective (Module.Dual.eval K _) (Module.Free.chooseBasis K _).eval_injective

lemma pZero_perfect : (s.pZero d K).IsPerfPair :=
  have := s.paths_finite (K := K) (d := d) a
  .of_bijective _ (s.pZero_left a)

lemma pZero_right : Bijective (s.pZero d K).flip :=
  letI := s.pZero_perfect (d := d) (K := K) a
  LinearMap.IsPerfPair.bijective_right _


end Ends

namespace Ends

variable (s : S.Ends x y) (K)

theorem perfect (h : Rose X) (d : ℕ) : (s.pair d K).IsPerfPair := by
  have := h.connected
  have := s.paths_finite (K := K) (d := d) h.bouquet.finiteType
  refine .of_bijective _ ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · exact fun u => s.detected h.bouquet.finiteType (s.single K h d u)
  · intro f
    obtain ⟨u,-,e⟩ := s.hears f
    exact ⟨u,e⟩

theorem left (h : Rose X) (d : ℕ) : Bijective (s.pair d K) :=
  letI := s.perfect K h d
  LinearMap.IsPerfPair.bijective_left _

theorem right (h : Rose X) (d : ℕ) : Bijective (s.pair d K).flip :=
  letI := s.perfect K h d
  LinearMap.IsPerfPair.bijective_right _

lemma pair_part (u) :
    s.pair d K (((S.W d).B K).part 0 u) = s.pair d K u := by
  ext p
  rw [pair_cls, pair_cls, evArc_eq, evArc_eq, mark_eq, mark_eq, DG.Hom.map_part,
    DG.Hom.map_part, DG.Hom.map_part]
  congr 1
  exact root_dot_single (stands x x).dot _ _

end Ends
end Bar.Reader
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
