module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.WouldMeet.Meet
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathFerry

/-!
# Meeting through a bridge

Horizontal comparison core, TP.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Studio DC Function


namespace Path

open Fabric Fabric.Op

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F : Fabric R D} {K : Set D} {t a b r s u v : D}
variable {J L : Type} [Fintype J] [Fintype L]


omit [Fintype J] in
theorem relay_mat {f : Op F F K r} (hf : f.Relay a) (hm : F.Monic K b)
    (price : a ≤ r+b) (M : Matrix J L (Op F F K s)) (i : ℤ) :
    (op f i).pow L ≫ₛ mat M i = mat M i ≫ₛ (op f i).pow J :=
  ((table_mat ..).right _).eq ((table_mat ..).left _) (add_comm ..)
    fun _ _ => relay_op _ hf hf hm price i

theorem mat_comp {T : Type} {G H : Fabric R D}
    (N : Matrix T J (G.Op H K s)) (M : Matrix J L (F.Op G K r))
    {a} (e : r+s = a) (i : ℤ) :
    mat (mcompPay N M e.le) i = mat M i ≫ₛ mat N i := by
  subst a
  rw [mcompPay, mpay_refl, mat_mcomp]

theorem mat_square {N : Matrix J J (Op F F K r)} {M : Matrix L L (Op F F K r)}
    {C : Matrix J L (Op F F K 0)}
    (h : mcompPay N C (zero_add r).le = mcompPay C M (add_zero r).le)
    (i : ℤ) :
    mat M i ≫ₛ mat C i = mat C i ≫ₛ mat N i := by
  rw [← mat_comp _ _ (add_zero r), ← h, mat_comp]

  exact zero_add _

theorem WouldMeet.bridge {N : Matrix J J (Op F F K r)} {M : Matrix L L (Op F F K r)}
    {C : Matrix J L (Op F F ∅ 0)} {f : Op F F K s} {i : ℤ}
    {α : L → (F.slot ∅ u).H i} {β : L → (F.slot ∅ v).H i}
    (p : WouldMeet ((cut F (Set.empty_subset K) i).pow L)
      ((cut F (Set.empty_subset K) i).pow L ≫ₛ (op f i).pow L ≫ₛ mat M i) t α β)
    (hf : f.Relay a) (hm : F.Monic K b) (price : a ≤ s+b)
    (h : mcompPay N (mcut C (Set.empty_subset K)) (zero_add r).le =
      mcompPay (mcut C (Set.empty_subset K)) M (add_zero r).le) :
    WouldMeet ((cut F (Set.empty_subset K) i).pow J)
      ((cut F (Set.empty_subset K) i).pow J ≫ₛ (op f i).pow J ≫ₛ mat N i) t
      (mh C i (add_zero _).le α) (mh C i (add_zero _).le β) := by
  refine p.map ((mat_runs ..).lands _) ((mat_runs ..).lands _) (cut_mat ..).le ?_ (add_zero _)
  rw [seq_assoc, seq_assoc, mat_square h, ← seq_assoc ((op f i).pow L),
    relay_mat hf hm price, seq_assoc, ← seq_assoc, cut_mat, seq_assoc]

end Path


end OAI.NumberTheory.Langlands.BlochKato.TP.CX
