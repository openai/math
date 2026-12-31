module

public import OAI.CategoryTheory.Langlands.Prolongation.Limit
public import OAI.CategoryTheory.Langlands.ProlongationTensor
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Tensor respects exact direct limits
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Prolongation

open NumberTheory.Langlands

open scoped Ac

universe u

open SeqA Double

variable [Serre.Available.{u}] {C : Ac.{u}} [Abel C] [Measured C] [Tensor C] [TensorMeasured C]

def diagTensor (X Y : Double C) :
    IsoA (diag C (X ⊗ₒ Y)) ((diag C X) ⊗ₒ (diag C Y)) :=
  pointIso (fun _ => IsoA.refl _) fun i => by
    have : step2 (X ⊗ₒ Y) (Nat.le_succ i) (Nat.le_succ i) =
        step2 X (Nat.le_succ i) (Nat.le_succ i) ⊗ₐ step2 Y (Nat.le_succ i) (Nat.le_succ i) := by
      unfold step2
      simp only [tr_step, tMap_seq]
      rfl
    exact (Mor.aid_seq _).trans (this.symm.trans (Mor.seq_aid _).symm)

def mapTensor (X Y : Double C) :
    IsoA (map (Q C) (X ⊗ₒ Y)) (map (Q C) X ⊗ₒ map (Q C) Y) :=
  pointIso (fun _ => IsoA.refl _) fun i =>
    (Mor.aid_seq _).trans ((Q_map_tensor (step X i) (step Y i)).symm.trans
      (Mor.seq_aid _).symm)


local notation "L" => ExactLimit.F (limit C)

theorem length_limit_tensor (X Y : SeqA (Prolongation C)) :
    length C (L (X ⊗ₒ Y)) = length C (L X) * length C (L Y) := by
  obtain ⟨U,⟨e⟩⟩ := lift_row X
  obtain ⟨V,⟨f⟩⟩ := lift_row Y
  let g := (mapTensor U V).trans (((tRight _).iso e).trans ((tLeft _).iso f))
  have h {Z W} (j : IsoA (map (Q C) Z) W) :
      length C (L W) = length C (Q C (diag C Z)) :=
    (length C).iso (((L).iso j.symm).trans ((limit_diag C).app Z))
  rw [h e,h f,h (W := X ⊗ₒ Y) g,(length C).iso ((Q C).iso (diagTensor U V))]
  exact length_tensor _ _

omit [Tensor C] [TensorMeasured C] in
private theorem inverts {G} (he : AF.Exact (C := SeqA (Prolongation C))
    (D := SeqA (Prolongation C)) G) (h : ∀ X, IsZeroA (L X) → IsZeroA (L (G X)))
    {X Y} (f : Mor X Y) (hf : ((L).map f).IsIso) : ((L).map (G.map f)).IsIso := by
  have h₁ := (limit C).exact
  have h₂ := he.seq h₁
  exact ((Serre.map_monic h₂ f).mpr (h _ ((Serre.map_monic h₁ f).mp hf.monic))).isIso
    ((Serre.map_epic h₂ f).mpr (h _ ((Serre.map_epic h₁ f).mp hf.epic)))


def constTensor (A B : Prolongation C) :
    IsoA (const _ A ⊗ₒ const _ B) (const _ (A ⊗ₒ B)) :=
  pointIso (fun _ => IsoA.refl _) fun _ =>
    (Mor.aid_seq _).trans ((tMap_aid A B).symm.trans (Mor.seq_aid _).symm)

/-- Tensor of colimiting cocones is colimiting. -/
theorem tensor_colimit {X Y : SeqA (Prolongation C)} {A B}
    {f : Mor X (const _ A)} {g : Mor Y (const _ B)}
    (hf : IsColimit f) (hg : IsColimit g) :
    IsColimit (f ⊗ₐ g ≫ₐ (constTensor A B).hom) := by
  rw [(limit C).isColimit_iff] at hf hg ⊢
  rw [← wr_seq_wl, AF.map_seq, AF.map_seq]
  refine ((inverts (tRight_exact Y) ?_ f hf).seq
    (inverts (tLeft_exact _) ?_ g hg)).seq ((L).map_isIso (constTensor A B).hom_isIso)
  · intro Z h
    refine (faithful C).eq_zero.mp ?_
    change length C (L (Z ⊗ₒ _)) = 0
    rw [length_limit_tensor,(length C).isZero h,zero_mul]
  · intro Z h
    refine (faithful C).eq_zero.mp ?_
    change length C (L (_ ⊗ₒ Z)) = 0
    rw [length_limit_tensor,(length C).isZero h,mul_zero]

end OAI.CategoryTheory.Langlands.Prolongation
