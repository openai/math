module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Covariance

/-! # Local validity predicate and detection -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
open P3.Paired CategoryTheory

variable {P : Config}
variable {C : Type*} [Category* C] [Preadditive C]

lemma Config.cellShrink (P : Config) {l k : ℕ} (le : k ≤ l) (n : ℤ) (i : Center n) :
    (P.cell l n i).Shrink (P.cell k n i) := P.endpoint_shrink _ _ le

namespace Script

/-- The assertions local to a realization of the script,
without mentioning a formal-face completion. -/
structure Sound (s : Script P) (X : Sys P C) : Prop where
  supports : s.Supports X
  initial :
    X.run (s.readNew 1) first first =
      X.arr (P.cellShrink (Nat.zero_le 1) 1 first).le
  isDiff {R : ℤ → C} (L : Lines X R) : L.Fits → IsDiff (s.blocks L)

variable {X : Sys P C} {s : Script P}
variable {R : ℤ → C} {L : Lines X R}

/-- Package the endpoint complex. -/
@[instance_reducible]
def Sound.pair (h : s.Sound X) (fit : L.Fits) : Pair C ℤ where
  R := R
  blocks := s.blocks L
  isDiff := h.isDiff L fit

lemma Sound.realizes (h : s.Sound X) (fit : L.Fits) :
    s.Realizes (h.pair fit) L := ⟨fit,rfl⟩


variable {D : Type*} [Category* D] [Preadditive D]
variable (F : C ⥤ D) [F.Additive] [F.Faithful]

lemma Supports.of_map (h : s.Supports (X.map F)) : s.Supports X := by
  constructor
  all_goals
    intros
    refine F.map_injective ?_
    rw [F.map_comp]
    first | rewrite [X.map_active] | rewrite [X.map_zone]
    rewrite [X.map_run]
  · exact h.pre_delta ..
  · exact h.delta_post ..
  · exact h.pre_readOld ..
  · exact h.readOld_post ..
  · exact h.pre_readNew ..
  · exact h.readNew_post ..
  · exact h.pre_spotOld ..
  · exact h.spotOld_post ..
  · exact h.pre_spotNew ..
  · exact h.spotNew_post ..

lemma Sound.of_map (h : s.Sound (X.map F)) : s.Sound X where
  supports := h.supports.of_map F
  initial := by
    apply F.map_injective
    rewrite [X.map_run]
    exact h.initial
  isDiff L fit := by
    apply (isDiff_map_iff F).mp
    rw [s.map_blocks F]
    exact h.isDiff _ (fit.map _)

end Script
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
