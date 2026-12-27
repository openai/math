module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Grid

/-!
# Law interface
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
open MeasureTheory SharedCat Set

theorem ext_real_Ici {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a, μ.real (Ici a) = ν.real (Ici a)) :
    μ = ν := by exact LawBase.ext_real_Ici h

theorem ext_real_rect {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) :
    μ = ν := by exact LawBase.ext_real_rect h

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    (f g : Score L)

@[simp] theorem law_Ici (a) : f.law.real (Ici a) = size (f.level a) := by exact LawBase.law_Ici f a

@[simp] theorem law_Ioi (a) : f.law.real (Ioi a) = size (f.strict a) := by exact LawBase.law_Ioi f a

@[simp] theorem law_univ : f.law.real univ = size (⊤ : L) := by exact LawBase.law_univ f

@[simp] theorem pair_rect (a b) :
    (f.pair g).real (Ici a ×ˢ Ici b) = size (f.level a ⊓ g.level b) := by exact LawBase.pair_rect f g a b

@[simp] theorem pair_fst : (f.pair g).map Prod.fst = f.law := by exact LawBase.pair_fst f g

@[simp] theorem pair_snd : (f.pair g).map Prod.snd = g.law := by exact LawBase.pair_snd f g

theorem pair_op :
    f.op.pair g.op = (f.pair g).map (fun z => (-z.1, -z.2)) := by exact LawBase.pair_op f g

theorem law_add : (f + g).law = (f.pair g).map (fun z => z.1 + z.2) := by exact LawBase.law_add f g

theorem law_sup : (f ⊔ g).law = (f.pair g).map (fun z => max z.1 z.2) := by exact LawBase.law_sup f g

theorem law_inf : (f ⊓ g).law = (f.pair g).map (fun z => min z.1 z.2) := by exact LawBase.law_inf f g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
