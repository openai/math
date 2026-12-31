module

public import OAI.NumberTheory.Langlands.AG.GAPI
public import OAI.NumberTheory.Langlands.AG.SplitAPI
public import OAI.NumberTheory.Langlands.AG.FiniteType
public import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Flat pull is filtered on G
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


open Space

variable {k : Type} [Field k]
variable {X Y : Space k}


variable (k) in
class SoberAPI : Prop where
  sober (X : Space k) [IsScheme X] : QuasiSober X.Pt

variable [SoberAPI k]

lemma FibersPureDim.iDim_le [FTSep X] [FTSep Y] {f : X ⟶ Y} {d : ℕ}
    (h : FibersPureDim f d) (x : X.Pt) : iDim x ≤ iDim (ptMap f x) + d := by
  have hX := (FTSep.finiteType X).locallyFiniteType
  have hY := (FTSep.finiteType Y).locallyFiniteType
  have hf : LocallyFiniteType f := .of_comp ((show f ≫ toPt Y = toPt X from
    Subsingleton.elim ..) ▸ hX) hY.representable
  generalize hy : ptMap f x = y
  obtain ⟨z,rfl⟩ := fiber.exists_pt f y x hy
  have := SoberAPI.sober (AG.fiber f y)
  have dz : dimCl z ≤ d := (h.fiber y).dimCl_le z
  have dz' : dimCl z ≠ ⊤ := dz.trans_lt (by simp) |>.ne
  unfold iDim
  rw [hf.locallyFiniteExpansion.dimCl_formula hX.locallyFiniteExpansion hY.locallyFiniteExpansion]
  by_cases ht : dimCl y = ⊤
  · simp [ht]
  · rw [ENat.toNat_add ht dz',Nat.cast_add,add_le_add_iff_left]
    exact_mod_cast show (dimCl z).toNat ≤ d from by
      simpa using ENat.toNat_le_toNat dz (by simp)

lemma FibersPureDim.dim [FTSep X] [FTSep Y] {f : X ⟶ Y} {d : ℕ}
    (h : FibersPureDim f d) (i : ℤ) :
    ptMap f ⁻¹' dimLE Y i ⊆ dimLE X (i + d) :=
  fun x hx => (h.iDim_le x).trans (by gcongr; exact hx)

namespace G

lemma filt_pull [GBasic k] [GSplitAPI k] [QP X] [QP Y] {f : X ⟶ Y}
    (hf : Flat f) {d : ℕ} (h : FibersPureDim f d) :
    FiltMap (grading Y) (grading X) (-d) (pull f _ _) := by
  intro i y hy
  rw [← incl_range] at hy
  obtain ⟨z,rfl⟩ := hy
  rw [sub_neg_eq_add, pull_incl hf (Set.subset_univ _) (Set.subset_univ _),
    ← incl_pull hf (h.dim i) (Set.subset_univ _)]
  exact incl_le _

end G
end OAI.NumberTheory.Langlands.AG
