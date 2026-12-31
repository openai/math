module

public import OAI.NumberTheory.Langlands.PrismStrip
public import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Finite generic flag and its specialization: abstract join/meet calculation

This and PlumeLattice: variant on `../Decks/Fill` (mesh argument),
here an exact formula.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

/-- Flag presented with a finite list containing all the levels. -/
structure Plume (L : Type) [CompleteLattice L] where
  F : Score L
  n : ℕ
  level : Fin (n+1) → ℝ
  increasing : StrictMono level
  limits : F.InRange (level 0) (level (Fin.last n))
  jump (i : Fin n) : F.gt (level i.castSucc) = F.ge (level i.succ)

namespace Plume

variable {L : Type} [CompleteLattice L] (f : Plume L)

abbrev I := Fin (f.n+1)
abbrev last := Fin.last f.n

abbrev ge (i) := f.F.ge (f.level i)
abbrev gt (i) := f.F.gt (f.level i)

lemma ge_zero : f.ge 0 = ⊤ := f.limits.ge_eq_top le_rfl

lemma gt_last : f.gt f.last = ⊥ :=
  bot_unique <| iSup₂_le fun _ h => (f.limits.ge_eq_bot h).le

lemma first (i) : f.level 0 ≤ f.level i :=
  f.increasing.monotone (Fin.zero_le _)

lemma final (i) : f.level i ≤ f.level f.last :=
  f.increasing.monotone (Fin.le_last _)

variable {X : Type} [Lattice X] [Ranked X] [BT X] {o : X}
  [Ranked L] (P : Prism L o)

abbrev floor :=
  Finset.univ.sup' Finset.univ_nonempty fun i => P.strip (f.level 0) (f.level i) (f.ge i)

abbrev ceiling :=
  Finset.univ.inf' Finset.univ_nonempty fun i => P.strip (f.level i) (f.level f.last) (f.gt i)

variable [RankCC X] [CutOK L]

theorem captured {x : X} (hx : P.Sends f.F x) :
    f.floor P = x ∧ f.ceiling P = x := by
  obtain ⟨low, high⟩ := hx.bounds f.limits
  have a : f.floor P ≤ x := Finset.sup'_le _ _ fun _ _ =>
    (hx.strip_le ..).trans (sup_le le_rfl low)
  have b : x ≤ f.ceiling P := Finset.le_inf' _ _ fun i _ =>
    (le_inf le_sup_left high).trans (hx.clip_le (f.final i))
  have c : f.ceiling P ≤ f.floor P := by
    have lo (i) : P.strip (f.level 0) (f.level i) (f.ge i) ≤ f.floor P :=
      Finset.le_sup' (fun i => P.strip (f.level 0) (f.level i) (f.ge i)) (Finset.mem_univ i)
    have hi (i) : f.ceiling P ≤ P.strip (f.level i) (f.level f.last) (f.gt i) :=
      Finset.inf'_le (fun i => P.strip (f.level i) (f.level f.last) (f.gt i)) (Finset.mem_univ i)
    have each (i) : f.ceiling P ≤ f.floor P ⊔ shift o (f.level i) := by
      induction i using Fin.reverseInduction with
      | last =>
        exact (hi _).trans ((P.strip_le le_rfl _).trans le_sup_right)
      | cast i ih =>
        refine (le_inf ih (hi i.castSucc)).trans ?_
        rw [sup_inf_assoc_of_le _ (a.trans (b.trans (hi i.castSucc))),
          inf_comm (shift o (f.level i.succ)),
          P.inf_strip_right (f.increasing Fin.castSucc_lt_succ).le (f.final _),
          ← P.sup_strip_left (f.first i.castSucc), gt, f.jump]
        exact sup_le le_sup_left (sup_le ((lo i.succ).trans le_sup_left) le_sup_right)
    exact (each 0).trans (sup_le le_rfl ((P.le_strip ..).trans (lo 0)))
  exact ⟨a.antisymm (b.trans c), (c.trans a).antisymm b⟩

end Plume
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
