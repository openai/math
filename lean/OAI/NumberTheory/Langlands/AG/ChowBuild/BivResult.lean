module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.QOps
public import OAI.NumberTheory.Langlands.AG.ChowBuild.ChargeScale

/-!
# Assembling ordinary charge and flat operations
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

variable [ChowField k] [ChowBM k] [BMLibrary k]
local notation "p" => ringChar k

inductive Input : ∀ {X Y : Space k} {f : Y ⟶ X}, Raw f → Option ℤ → Prop where
  | charge {X Y : Space k} [QP X] [QP Y] {i : Y ⟶ X} {s}
      (hi : Holds i s) (x : WK s) {α} (h : Extends α (chargeG i x)) : Input α none
  | flat {X Y : Space k} [QP X] [QP Y] {i : Y ⟶ X} {d}
      (hf : Flat i) (hd : FibersPureDim i d) {α}
      (h : Extends α (flatG i)) : Input α (some (-d))

variable (k) [GPushAPI k] [GBasic k] [CapAPI k] [CapProjectionAPI k] [GChargeScale k]
variable [Refinement k] [ProperPE k] [SoberAPI k]

def inputs : FilteredInputs (Space k) where
  w := G.weight k
  hw := GSplitAPI.weight_injective
  ok := Input
  valid ha := by
    cases ha with
    | charge _ _ h | flat _ _ h => exact ⟨BMLaws.rep_good _,h.nat⟩
  comm ha hb := by
    cases ha with
    | charge hi x h =>
      cases hb with
      | charge hj y g => exact h.commutes g (hi.chargeG_comm hj x y)
      | flat hf _ g => exact h.commutes g (hi.chargeG_flat x hf)
    | flat hf _ h =>
      cases hb with
      | charge hj y g => exact (g.commutes h (hj.chargeG_flat y hf)).symm
      | flat hg _ g => exact h.commutes g (flatG_comm hf hg)
  filt ha := by
    cases ha with
    | flat hf hd h => exact h.flat_filt hf hd
  scale ha := by
    cases ha with
    | charge hi x h =>
      obtain ⟨β,g⟩ := (hi.chargeG_nat (WK.frobPull p x)).extends_op
      exact ⟨β,.charge hi _ g,part_scale hi h g⟩

theorem exists_biv : ∃ _ : Biv (Space k), HomogeneousSeeds (Space k) ∧ QOps k := by
  obtain ⟨_, seeds, h1, h2⟩ := (inputs k).exists_biv
  refine ⟨inferInstance,seeds,?_⟩
  constructor
  · intro _ _ _ _ _ _ hi x
    obtain ⟨α,h⟩ := (hi.chargeG_nat x).extends_op
    refine ⟨Op.mk _ (h1 (Input.charge hi x h)), ?_⟩
    rwa [Op.raw_mk]
  · intro _ _ _ _ _ d hf hd
    obtain ⟨α,h⟩ := (flatG_nat hf).extends_op
    refine ⟨Op.mk _ (h2 (Input.flat hf hd h)), ?_⟩
    rw [Op.raw_mk]
    exact h.part (-d)

end ChowBuild
end OAI.NumberTheory.Langlands.AG
