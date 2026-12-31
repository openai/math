module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI

/-!
# Transport of atlases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections

open TapeMap Arith

theorem atlasMapAPI [PhaseAPI] [∀ (B : Base) [B.Valid], Ambient B.R]
    (hp : ∀ (B : Base) [B.Valid], B.P.Valid) : AtlasMapAPI := by
  have match' {B B' : Base} [B.Valid] [B'.Valid] {m : Map B.R B'.R}
      (hm : m.Strong) (h : B.Preserves B' m) {s} : m.Matches B.P B'.P s :=
    ⟨hm, (hp B).mono (Set.subset_univ _), (hp B').mono (Set.subset_univ _),
      fun _ => h.place _ _⟩
  exact {
    atlas_valid A _ _ hm h := {
      uses := A.uses
      tape := TapeAPI.valid_map (match' hm h) A.tapeValid
      full := TapeAPI.full_map (match' hm h) A.full
      label := (LabelAPI.map (match' hm h) A.tapeValid A.labelValid).valid
      phase q := PhaseAPI.phase_map (match' hm h) (A.phase q)
    }
    atlas_kernel A _ _ hm h := (LabelAPI.map (match' hm h) A.tapeValid A.labelValid).kernel
  }

end OAI.NumberTheory.Langlands.FundamentalCurve
