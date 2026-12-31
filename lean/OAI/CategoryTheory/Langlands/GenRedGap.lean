module

public import OAI.CategoryTheory.Langlands.ReductionTail
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.RankMono.RankMono
import OAI.NumberTheory.Langlands.Length.WindowRank
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Gaps of generic reductions

Widths d. Directed subobject gaps on reductions of generic cuts,
divided by d, increase to the gap on generic cuts. Similarly for
failure of an arrow to carry one cut into another.
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands
open scoped Ac Topology
open Filter

theorem gap_range_ker {C : Ac} [Abel C] [Measured C] {X Y Z : C}
    (f : Mor X Y) (g : Mor Y Z) :
    gap f.range g.ker = (len C).rk (f ≫ₐ g) := by
  rw [gap, Sb.rk_eq, Sb.rk_eq, sub_eq_iff_eq_add]
  exact ((len C).rk_seq_add f g).symm

universe u
variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {A B : FB C}

def genRedMono (d : ℝ) (A : FB C) : RankMono (Sb (gen C A)) (Sb (win d A)) where
  toFun := genRed d
  monotone := genRed_mono d
  map_top := genRed_top d
  map_bot := genRed_bot d
  scale := max d 0
  scale_nonneg := le_max_right ..
  rk_apply := rk_genRed d

@[simp] theorem genRedMono_apply (d : ℝ) (S : Sb (gen C A)) :
    genRedMono d A S = genRed d S := rfl

@[simp] theorem genRedMono_scale (d : ℝ) :
    (genRedMono d A).scale = max d 0 := rfl

theorem exists_arrow_gap_genRed (f : Mor A B) (S : Sb (gen C A)) (T : Sb (gen C B)) :
    ∃ (X Y : FB C) (g : Mor X Y),
      gap (((gen C).map f).push S) T = (len (FG C)).rk ((gen C).map g) ∧
      ∀ d, gap (((win d).map f).push (genRed d S)) (genRed d T) =
        (len C).rk ((win d).map g) := by
  obtain ⟨_,_,i,_,s,rfl⟩ := gen_lift_cut S
  obtain ⟨_,_,_,p,t,rfl⟩ := gen_lift_cut T
  rw [t.gen.exact.range]
  refine ⟨_,_,(i ≫ₐ f) ≫ₐ p,?_,fun d ↦ ?_⟩
  · rw [← Mor.range_seq,gap_range_ker,AF.map_seq,AF.map_seq]
  · rw [genRed_range s.mono,genRed_ker t.epi, ← Mor.range_seq,
      gap_range_ker,AF.map_seq,AF.map_seq]

section
variable (f : Mor A B) (S : Sb (gen C A)) (T : Sb (gen C B))

theorem tendsto_gap_push_genRed :
    Tendsto (fun d ↦ gap (((win d).map f).push (genRed d S)) (genRed d T) / d)
      atTop (𝓝 (gap (((gen C).map f).push S) T)) := by
  obtain ⟨_,_,g,e,k⟩ := exists_arrow_gap_genRed f S T
  simpa only [e,k] using tendsto_gen_rank g

theorem mono_gap_push_genRed :
    Monotone (fun d ↦ gap (((win d).map f).push (genRed d S)) (genRed d T) / d) := by
  obtain ⟨_,_,g,e,k⟩ := exists_arrow_gap_genRed f S T
  simp_rw [k]
  exact (len C).mono_wr g

theorem gap_push_genRed_le (d : ℝ) :
    gap (((win d).map f).push (genRed d S)) (genRed d T) ≤
      max d 0 * gap (((gen C).map f).push S) T := by
  exact (gap_mono_left (push_genRed_le d S f) _).trans ((genRedMono d B).gap_le _ _)

end
variable (S T : Sb (gen C A))

theorem tendsto_gap_genRed :
    Tendsto (fun d ↦ gap (genRed d S) (genRed d T) / d)
      atTop (𝓝 (gap S T)) := by simpa using tendsto_gap_push_genRed (aid A) S T

theorem mono_gap_genRed :
    Monotone (fun d ↦ gap (genRed d S) (genRed d T) / d) := by
  simpa using mono_gap_push_genRed (aid A) S T

theorem tendsto_rdist_genRed :
    Tendsto (fun d ↦ rdist (genRed d S) (genRed d T) / d)
      atTop (𝓝 (rdist S T)) := by
  simp_rw [rdist,add_div]
  exact (tendsto_gap_genRed S T).add (tendsto_gap_genRed T S)

theorem mono_rdist_genRed :
    Monotone (fun d ↦ rdist (genRed d S) (genRed d T) / d) := by
  simp_rw [rdist,add_div]
  exact fun _ _ h ↦ add_le_add (mono_gap_genRed S T h) (mono_gap_genRed T S h)

end OAI.CategoryTheory.Langlands
