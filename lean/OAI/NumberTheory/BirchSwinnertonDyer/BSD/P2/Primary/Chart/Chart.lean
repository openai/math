module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Flat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Chart

/-!
# Simplex families on a common flat
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Chart

open SharedCat Score Set

variable {ι : Type} [Fintype ι] {I : Ink ι}
variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {g : Layout I X} {W : ℝ}
variable {tint : Finset I.Color} {B : FreqBox} (C : Chart g W tint B)

@[expose] def flat : Set X := insert ⊤ {x | ∃ s, C.R x s}

variable [CompleteSpace X]

theorem isFlatSet : IsFlatSet C.flat := by
  apply isFlatSet_insert_top
  · exact ⟨_,.bot⟩
  · rintro _ ⟨_,h⟩ _ ⟨_,k⟩
    exact ⟨_,h.inf k⟩
  · rintro _ ⟨_,h⟩ _ ⟨_,k⟩
    exact ⟨_,h.sup k⟩
  · rintro _ ⟨_,h⟩ _ ⟨_,k⟩ _ ⟨_,l⟩
    refine (h.inf (k.sup l)).eq ((h.inf k).sup (h.inf l)) ?_
    rw [inter_union_distrib_left]

omit [CompleteSpace X]
theorem runs_simplex' {a : Blob I} (hk : 0 ≤ a.k)
    (he : a.tint = tint) (hb : a.B ≤ B) (d : ι → Bool)
    (hp : a.paint = C.paint d) :
    RunsIn C.flat (g.simplex a) := by
  intro t
  rcases lt_or_ge 0 t with ht|ht
  · exact mem_insert_of_mem _ ⟨_,C.R_level hk hb he d hp ht⟩
  · have e : (g.simplex a).level t = ⊤ :=
      top_unique (le_trans (by simp [ht]) (g.simplex_nonneg a t))
    rw [e]
    exact mem_insert ..

theorem runs_simplex {a : Blob I} (ha : a.OK W)
    (he : a.tint = tint) (hb : a.B ≤ B) (hp : a.paint = C.P) :
    RunsIn C.flat (g.simplex a) :=
  C.runs_simplex' ha.nn he hb (fun _ => false) hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Chart
