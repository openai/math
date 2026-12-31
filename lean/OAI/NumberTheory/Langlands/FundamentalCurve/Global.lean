module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Glue
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Glues.GlueLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Push.PushBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Dense
import OAI.NumberTheory.Langlands.Cyl

/-! Global wave theorem (§9). -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections TimeGroup

variable [HaveLevelWave]

namespace Tower

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid]

lemma wave_glues : Wave.Glues T.waveLie T.wave :=
  Wave.glues_limit (Wave.exists_glues (fun _ => Wave.Laws.basic.finite) push_le)

lemma wave_proj
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion B.P G} {π : T.K →ₜ* G}
    (hm : m.IsLevel) (hp : T.Proj m (map π)) :
    Wave.Pushes T.wave m.toWave π := by
  obtain ⟨q, u, ht, e⟩ := hp
  have hs := ht.compactPart_surjective (hm.transition_surjective ht)
  have ec : (compactPart u).comp q.proj = π := congrArg compactPart e
  have eu : u = map (compactPart u) := by
    refine DFunLike.ext _ _ fun z => ?_
    obtain ⟨x, rfl⟩ := map_surjective q.proj_surjective z
    exact (DFunLike.congr_fun e x).trans (Prod.ext rfl (DFunLike.congr_fun ec x.2).symm)
  rw [eu] at ht
  rw [← ec]
  let := m.toWave
  have h : Wave.Push (compactPart u) :=
    HaveLevelWave.transition (Valid.level _) hm ht
  exact h.comp (T.wave_glues.push q) hs

lemma wave_tower {L M : T.Level} (h : L ≤ M) : Wave.Push (Level.projOfLE h) := by
  cases L <;> cases M
  · exact push_le (Level.lie_le_lie.mp h)
  · exact T.wave_glues.push _
  · exact (Level.not_full_le_lie h).elim
  · exact Wave.Push.identity T.wave_glues.finite

end Tower

theorem haveWave_of [HaveSC] : HaveWave where
  laws T := T.wave_glues.laws (fun _ => inferInstance)
    (fun q => (Tower.motion_wave q).toIsCentralDistribution)
  proj := Tower.wave_proj _
  tower := Tower.wave_tower _

end OAI.NumberTheory.Langlands.FundamentalCurve
