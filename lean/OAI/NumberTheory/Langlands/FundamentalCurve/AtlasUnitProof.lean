module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAmplify
public import OAI.NumberTheory.Langlands.FundamentalCurve.Simultaneous
public import OAI.NumberTheory.Langlands.ArtinWitness
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.TapeAPI
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI

/-!
# Normalizing an all-prime tape and amplifying
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections


open Tower TapeMap Transverse

variable [HaveSimultaneous] [Base.HaveArtinLabel] [Arith.HaveTiltTrick] [TapeAPI]
  [BaseStrongAPI]

theorem atlasAmplifyAPI : AtlasAmplifyAPI where
  valid {B} _ T _ := by
    obtain ⟨t,_,ht⟩ := Base.HaveArtinLabel.exists_tape B ⊥
    obtain ⟨X,hX⟩ := (BaseStrongAPI.strong B).all_sizes _ (inv_pos.mpr ht.tape.mult_pos).le
    let Y := B.R.ofN X
    have hr : Y.rank = t.mult⁻¹ := hX
    have hp : 0 < Y.rank := hr.symm ▸ inv_pos.mpr ht.tape.mult_pos
    have hn := B.R.neutral_ofN X
    obtain ⟨C, _, cr, l, hl⟩ := HaveSimultaneous.amplify T (t.amplify Y)
      (TapeAPI.valid_amplify hn hp ht.tape)
      (TapeAPI.full_amplify hn hp ht.full) ht.uses
    refine ⟨⟨_,l⟩, (Atlas.simultaneous_iff _).mp hl, ⟨?_⟩⟩
    change C.rank * (Y.rank * t.mult) = 1
    rw [cr,one_mul,hr,inv_mul_cancel₀ ht.tape.mult_pos.ne']
  amplify {_} _ T _ {_} ht hf hu := by
    obtain ⟨C,cn,cr,l,hl⟩ := HaveSimultaneous.amplify T _ ht hf hu
    exact ⟨C,l,cn,cr,(Atlas.simultaneous_iff _).mp hl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
