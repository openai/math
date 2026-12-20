module

public import OAI.NumberTheory.BSD.C14.Product
public import OAI.NumberTheory.BSD.C13.Change.Tab
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs
import OAI.NumberTheory.BSD.C14.Table

/-!
# Row sector decomposition

The same blocks work at every good prime and duration.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Row
open ShaFiniteness
open scoped HeckeWeil.AR.DualLen

variable [C13.TabAPI] {X : Case} {S : ArithSys} {u : Param} (r : Row X u) (F : Mixed.Bank X S)

theorem neutral_Z : (r.Z F).Neutral :=
  F.neutral_turn _ _ _ (Nat.cast_pos.mpr u.wid_pos)

theorem rank_pos_Z : 0 < (r.Z F).rank := by
  rw [Z, F.rank_turn _ _ _ (Nat.cast_pos.mpr u.wid_pos)]
  exact pow_pos (Rat.cast_pos.mpr (Nat.cast_pos.mpr u.wid_pos)) _

theorem sectors [AC.BarePlace.EvalGap] :
    ∃ b : Blocks (r.Z F).DCut (Key u),
      r.Tabbed F b ∧
      (∀ σ, (r.Z F).DGood (b.block σ)) ∧
      ∀ p, X.E.Good p → ∀ t, 0 < t →
        (⨆ σ, (S.place p).dspec t (r.Z F) (b.block σ)) = ⊤ := by
  have h : (0 : ℚ) < u.wid := Nat.cast_pos.mpr u.wid_pos
  let tab i g := F.tab r.dir r.z r.b u.wid i (u.asDyad g)
    ((u.wid : ℝ) / Fintype.card u.Γ)
  refine (table_blocks (r.Z F) tab
    (G := Dyad) ⟨u.asDyad, u.asDyad_injective⟩
    (fun p : {p // X.E.Good p} => S.place p) ?_ ?_).elim
      fun b h => ⟨b, h.1, h.2.1, fun p hp => h.2.2 ⟨p,hp⟩⟩
  · intro P hP
    refine ⟨F.tab_panel r.dir r.z r.b h P hP,
      fun _ _ => F.tab_panel_comm r.dir r.z r.b h P hP, fun i g => ?_⟩
    change P.dspec _ (F.tab _ _ _ _ _ _ (((u.wid : ℚ) : ℝ) / Fintype.card u.Γ)) = _
    rw [Rat.cast_natCast]
    rfl
  · intro i g
    have ht := F.tab_dgood r.dir r.z r.b h i (u.asDyad g) (u.wid / Fintype.card u.Γ)
    push_cast at ht
    exact ht

end OAI.NumberTheory.BSD.C14.Row
