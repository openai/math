module

public import OAI.NumberTheory.Langlands.LatticeModifications.CostumeCore
public import OAI.NumberTheory.Langlands.AF.SubquotDense
import OAI.NumberTheory.Langlands.Sq.SqBasic

/-!
# Spanning input for mist dispatches on years

Here we get subquotient density for wire evaluation using
the armor property. In particular, this holds for Icarus
`tagPort` (without `Staffed`).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
open LatticeModifications
open scoped Ac

variable {K : Ac.{0}} [Tensor K]

theorem exists_tall {B : Bench} (f : TFun K B.N) (r : ℝ) :
    ∃ X, r ≤ B.rank (f X) := by
  obtain ⟨n,hn⟩ := exists_nat_ge r
  have aux (m : ℕ) : ∃ X, (m : ℝ) ≤ B.rank (f X) := by
    induction m with
    | zero => exact ⟨0, by rw [Nat.cast_zero]; exact B.rank_nonneg _⟩
    | succ m ih =>
      obtain ⟨X,hX⟩ := ih
      use bip X (tUnit K)
      have one : B.rank (f (tUnit K)) = 1 :=
        (B.rank_eq (B.F.iso f.unit.symm)).trans B.rank_unit
      rw [B.rank_eq (B.F.iso (f.toAF.bipIso ..)), B.rank_bip, one, Nat.cast_succ]
      exact add_le_add_left hX 1
  obtain ⟨X,hX⟩ := aux n
  exact ⟨X,hn.trans hX⟩

theorem stow {B : Bench} (f : TFun K B.N) {H : Heart} (e : B.Eye H) (Y : B.N) :
    ∃ (X : K) (i : Mor (e.eval Y) (e.eval (f X))), i.Monic := by
  obtain ⟨X,hX⟩ := exists_tall f (B.rank Y)
  obtain ⟨Z,hZ⟩ := B.has_rank _ (sub_nonneg.mpr hX)
  have h : B.rank (bip Y Z) = B.rank (f X) := by
    rw [B.rank_bip, hZ, add_sub_cancel]
  obtain ⟨d⟩ := B.iso h
  let c := (e.eval.bipIso Y Z).symm.trans (e.view.iso d)
  have hi : (bip.inl : Mor (e.eval Y) (bip _ (e.eval Z))).Monic := by
    apply Mor.Monic.of_seq (g := bip.fst)
    rw [bip.inl_fst]
    exact (IsoA.refl _).hom_monic
  exact ⟨X,_,hi.seq c.hom_monic⟩

theorem armor_dense (a : Armor) (v : a.View) (f : TFun K a.B.N) :
    (f.toAF.seq (a.eye v).eval).SubquotDense := by
  intro W
  obtain ⟨Y,⟨q⟩⟩ := (a.backlit v).spans W
  obtain ⟨X,i,hi⟩ := stow f (a.eye v) Y
  exact ⟨X,_,_,_,q.hi.incl_monic.seq hi,q.proj_epic⟩

theorem tagPort_dense {E : Costumer K} {S : Script} (x : Costume E S) (v : x.View) :
    (x.wire.toAF.seq (x.eye v).eval).SubquotDense :=
  armor_dense x.a v x.wire

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
