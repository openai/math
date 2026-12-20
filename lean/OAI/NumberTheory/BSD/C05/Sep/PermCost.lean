module

public import OAI.NumberTheory.BSD.C05.Sep.Bits
public import OAI.NumberTheory.BSD.C05.Sep.StageFlag
public import OAI.NumberTheory.BSD.Cat.Mat.Mask

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage}
variable {S : Type} [Finite S] (X : S → C.Obj)
variable {I J K : Type} [Finite I] [Finite J] [Finite K]

def ctrlReindexHom (f : S → I ≃ J) :
    C.copies I (C.pi X) ⟶ₒ C.copies J (C.pi X) :=
  Hom.pi fun j => Hom.pi fun s => (eval X s).comp (eval _ ((f s).symm j))

lemma ctrlReindexHom_inv (f : S → I ≃ J) (x : C.copies I (C.pi X)) :
    ctrlReindexHom X (fun s => (f s).symm) (ctrlReindexHom X f x) = x := by
  funext i s
  simp [ctrlReindexHom]

/-- Change of register along a sectorwise equivalence of indices. -/
def ctrlReindex (f : S → I ≃ J) :
    C.copies I (C.pi X) ≅ₒ C.copies J (C.pi X) :=
  ⟨ctrlReindexHom X f,
    (Equiv.mk _ _ (ctrlReindexHom_inv X f)
      (ctrlReindexHom_inv X (fun s => (f s).symm))).bijective⟩

@[simp] lemma ctrlReindex_apply (f : S → I ≃ J) (x : C.copies I (C.pi X)) (j s) :
    ctrlReindex X f x j s = x ((f s).symm j) s := rfl

lemma ctrlReindex_symm (f : S → I ≃ J) :
    ctrlReindex X (fun s => (f s).symm) = (ctrlReindex X f).symm := by
  ext y
  obtain ⟨x,rfl⟩ := (ctrlReindex X f).surjective y
  rw [Iso.symm_apply_apply]
  exact ctrlReindexHom_inv X f x

lemma ctrlReindex_trans (f : S → I ≃ J) (g : S → J ≃ K) :
    ctrlReindex X (fun s => (f s).trans (g s)) =
      (ctrlReindex X f).trans (ctrlReindex X g) := rfl

lemma entry_ctrlReindex (f : S → I ≃ J) (j i) :
    (ctrlReindex X f).hom.entry j i = maskHom X {s | f s i = j} := by
  classical
  ext x
  rw [Hom.entry_apply, Iso.hom_apply]
  funext s
  rw [ctrlReindex_apply]
  by_cases h : f s i = j
  · subst j
    rw [Equiv.symm_apply_apply]
    simp
  · have h' : (f s).symm j ≠ i := fun e => h (by rw [← e]; simp)
    simp [h, h']
    rfl

variable {ι : Type} [Finite ι] (π : S → Equiv.Perm ι)

/-- Sector-controlled permutation of external bits. -/
def bitPerm :
    C.copies (Bits ι) (C.pi X) ≅ₒ C.copies (Bits ι) (C.pi X) :=
  ctrlReindex X fun s => Bits.reindex (π s)

@[simp] lemma bitPerm_apply (x : C.copies (Bits ι) (C.pi X)) (b s) :
    bitPerm X π x b s = x (b ∘ π s) s := rfl

lemma bitPerm_inv : bitPerm X π⁻¹ = (bitPerm X π).symm :=
  ctrlReindex_symm X (fun s => Bits.reindex (π s))

lemma bitPerm_mul (τ : S → Equiv.Perm ι) :
    bitPerm X (π * τ) = (bitPerm X τ).trans (bitPerm X π) := rfl

lemma bitPerm_one :
    bitPerm X (1 : S → Equiv.Perm ι) = .refl _ := rfl

lemma entry_bitPerm (a b) :
    (bitPerm X π).hom.entry a b = maskHom X {s | a ∘ π s = b} := by
  unfold bitPerm
  rw [entry_ctrlReindex]
  congr 1
  ext s
  change (Bits.reindex (π s)) b = a ↔ (Bits.reindex (π s)).symm a = b
  rw [Equiv.symm_apply_eq, eq_comm]

variable {X} [C.Full]

/-- Cost: squared displacement divided by external register size. -/
def permCost (F : (C.pi X).Flt) : ℝ :=
  dist (Flt.copies (Bits ι) F)
      ((bitPerm X π).mapF (Flt.copies (Bits ι) F)) ^ 2 / Nat.card (Bits ι)

lemma permCost_nonneg (F : (C.pi X).Flt) : 0 ≤ permCost π F := by
  unfold permCost
  positivity

lemma dist_sq_bitPerm (F : (C.pi X).Flt) :
    dist (Flt.copies (Bits ι) F)
      ((bitPerm X π).mapF (Flt.copies (Bits ι) F)) ^ 2 =
      Nat.card (Bits ι) * permCost π F := by
  unfold permCost
  have h : 0 < Nat.card (Bits ι) := Nat.card_pos
  rw [mul_div_cancel₀ _ (by positivity)]

lemma dist_bitPerm (F : (C.pi X).Flt) :
    dist (Flt.copies (Bits ι) F)
      ((bitPerm X π).mapF (Flt.copies (Bits ι) F)) =
      Real.sqrt (Nat.card (Bits ι)) * Real.sqrt (permCost π F) := by
  rw [← Real.sqrt_mul (by positivity), ← dist_sq_bitPerm, Real.sqrt_sq dist_nonneg]

@[simp] lemma permCost_inv (F : (C.pi X).Flt) :
    permCost π⁻¹ F = permCost π F := by
  unfold permCost
  rw [bitPerm_inv, ← (bitPerm X π).dist_mapF, Iso.mapF_symm_mapF, dist_comm]

@[simp] lemma permCost_one (F : (C.pi X).Flt) :
    permCost (1 : S → Equiv.Perm ι) F = 0 := by
  simp [permCost, bitPerm_one, Iso.mapF_refl]

lemma sqrt_permCost_mul_le (τ : S → Equiv.Perm ι) (F : (C.pi X).Flt) :
    Real.sqrt (permCost (π * τ) F) ≤
      Real.sqrt (permCost π F) + Real.sqrt (permCost τ F) := by
  have h' : 0 < Nat.card (Bits ι) := Nat.card_pos
  have h : 0 < Real.sqrt (Nat.card (Bits ι)) := by positivity
  rw [← mul_le_mul_iff_right₀ h, mul_add, ← dist_bitPerm, ← dist_bitPerm, ← dist_bitPerm,
    bitPerm_mul, Iso.mapF_trans]
  exact (dist_triangle _ ((bitPerm X π).mapF _) _).trans (by rw [Iso.dist_mapF])

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
