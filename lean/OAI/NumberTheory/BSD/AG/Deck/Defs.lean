module
public import OAI.NumberTheory.BSD.AG.Marks.Encode
public import OAI.NumberTheory.BSD.AG.Grade.Defs
public import OAI.NumberTheory.BSD.AG.Deck.Shift

noncomputable section
set_option autoImplicit false

-- For performance of Kalg instance synthesis, as in Marks.Encode
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo Pt)
open AG

public section

namespace AG

variable {E : Geo} {J : Scope}

private def shiftLinear (E : Geo) (J : Scope) (T : Axis → Pt) :
    Val (stage E Kalg false J) →ₗ[Kalg] Val (stage E Kalg false J) where
  toFun := (stage.shift E ShaFiniteness.alg J T).val
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := rfl

/-- Operator induced on markers by shifting sections of a given
line (when the shift preserves the line on the nose). -/
def shiftM (L : Line (stage E Kalg false J)) (T : Axis → Pt) : MarkVal →ₗ[Kalg] MarkVal :=
  encode L ∘ₗ shiftLinear E J T ∘ₗ decode L

theorem shiftM_apply (L : Line (stage E Kalg false J)) (T : Axis → Pt) (s : MarkVal) :
    shiftM L T s = encode L ((stage.shift E ShaFiniteness.alg J T).val (decode L s)) := by rfl

/-- Line `[k]^* L(W)` preserved strictly by shifts by `k`-torsion points. -/
@[expose] def deckLine (E : Geo) (J : Scope) (k : ℕ) (W : Width) :
    Line (stage E Kalg false J) :=
  (stage.line E Kalg.I false J W).pull (stage.mul E Kalg false J k)

theorem deckLine_shift (E : Geo) (J : Scope) {k : ℕ} {T : Axis → Pt} (h : k • T = 0)
    (W : Width) :
    (deckLine E J k W).pull (stage.shift E ShaFiniteness.alg J T) = deckLine E J k W := by
  rw [deckLine, ← Line.pull_comp, stage.mul_comp_shift E ShaFiniteness.alg J h]

end AG

/-- Translate ordinary markers by the torsion shift `T`. Canonical in width `V` when
`V = k^2 • W` with `RawWidth false W`, `k : ℕ` nonzero, and `k • T = 0`. -/
def deck (E : Geo) (V : Width) (T : Axis → Pt) : MarkVal →ₗ[Kalg] MarkVal :=
  let k := addOrderOf T
  shiftM (deckLine E V.exists_in.choose k (((k:ℚ)^2)⁻¹ • V)) T

/-- Internal implementation lemma. -/
theorem AG.deck_impl (E : Geo) (V : Width) (T : Axis → Pt) :
    ∃ J, V.In J ∧ deck E V T = shiftM
      (deckLine E J (addOrderOf T) ((((addOrderOf T):ℚ)^2)⁻¹ • V)) T :=
  ⟨_, V.exists_in.choose_spec, rfl⟩

end

end OAI.NumberTheory.BSD
