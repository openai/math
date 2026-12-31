module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Job
import OAI.NumberTheory.Langlands.BlochKato.Cart.Valid.TempFrame
import OAI.NumberTheory.Langlands.BinStep

/-!
# Existence of clipping jobs
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open Section Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit}
  [StabilizeAPI] [SiteAPI] {K : Kit F}

lemma Basic.exists_job (h : K.Basic) (w : Place A) :
    ∃ J : K.Job A, J.Valid w ∧ J.Exact w := by
  choose out ok lim using fun i p x =>
    (h.small i p).dense ((h.far i p).mem w x)
  let J : K.Job A := fun n =>
    ⟨fun _ t => (K.temp w t).binApprox n, fun i p x => out i p x n⟩
  have he : J.Exact w := by
    intro n d _ t _
    exact ⟨Score.finiteStep_binStep _ _, _, Score.monotone_roundDown n, rfl⟩
  exact ⟨J, {
    valid n := ⟨fun hd _ ht => h.toValid.temp_frame w ht (he n hd ht),
      fun i p x => ok i p x n⟩
    clip _ _ _ := Score2.tendsto_binApprox _
    out := lim
  }, he⟩

end OAI.NumberTheory.Langlands.BlochKato.Kit
