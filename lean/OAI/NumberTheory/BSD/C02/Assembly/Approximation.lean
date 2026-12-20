module
public import OAI.NumberTheory.BSD.C02.Assembly.Orchestra
public import OAI.NumberTheory.BSD.C02.Entropy.Request

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

/-- Simultaneous structure with absolute parameters `C` and `D`. -/
structure Simultaneous (C : ℝ) (D : Sep.Schedule) (s : Scale) (F : NF)
    extends Orchestra D s.ent F where
  tower : ∀ v : F.Pl, Tower v
  pictures : Pictures (diorama s tower) M
  accurate (v : F.Pl) : (diorama s tower v).Accurate (pictures v)
  answers (r) : r ∈ targets C s tower → ∃ x, r.Answer pictures Set.univ x

class Approximation : Prop where
  exists_simultaneous : ∃ C : ℝ, 0 < C ∧ ∃ D : Sep.Schedule,
    ∀ (s : Scale) (F : NF), Nonempty (Simultaneous C D s F)

end OAI.NumberTheory.BSD.C02
