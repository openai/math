module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tensor

/-!
# Atlas amplification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections

/-- Any all-prime tape (of the nominal bandwidth) admits simultaneous
marking after amplification by a rank one neutral bundle. -/
class AtlasAmplifyAPI : Prop extends HaveAtlas where
  amplify {B : Base} [B.Valid] (T : Tower B) [T.Valid] {t : Tape B.P (1/50)}
    (ht : t.Valid) (hf : t.Full) (hu : t.uses = Set.univ) :
    ∃ (C : B.R.Bundle) (l : (t.amplify C).Label T.K),
    C.Neutral ∧ C.rank = 1 ∧ (⟨_, l⟩ : T.Atlas).Valid

namespace Tower

theorem amplify [AtlasAmplifyAPI] {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    {t : Tape B.P (1/50)} (ht : t.Valid) (hf : t.Full) (hu : t.uses = Set.univ)
    (hm : t.mult = 1) :
    ∃ (C : B.R.Bundle) (l : (t.amplify C).Label T.K),
    C.Neutral ∧ C.rank = 1 ∧ (⟨_, l⟩ : T.Atlas).Valid ∧ (⟨_, l⟩ : T.Atlas).Unit := by
  obtain ⟨C, l, hn, hr, hv⟩ := AtlasAmplifyAPI.amplify T ht hf hu
  refine ⟨C,l,hn,hr,hv,⟨?_⟩⟩
  change C.rank * t.mult = _
  rw [hr, hm, one_mul]

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
