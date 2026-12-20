module
public import OAI.NumberTheory.HeckeWeil.EN.Shear

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR Equiv

namespace OneTable

variable {G : Geo .single} {A B C : Reg .single}

/-- Workspace table of permutations, indexed by controller value. -/
abbrev Table (B C : Reg .single) : Reg .single :=
  @Reg.of (B () → Perm (C ())) (Reg.anyGroup _) inferInstance

/-- Workspace: offset and table. -/
abbrev Pad (B C : Reg .single) := B ×ₑ Table B C

/-- Full circuit space: source, target, workspace. -/
abbrev All (A B C : Reg .single) := A ×ₑ C ×ₑ Pad B C

/-- Reindex table by offset. -/
def encode (B C : Reg .single) : Gate (C ×ₑ Pad B C) (C ×ₑ Pad B C) := fun _ => {
  toFun := fun (c, z, k) => (c, z, fun b => k (b - z))
  invFun := fun (c, z, k) => (c, z, fun b => k (b + z))
  left_inv := by intro; simp
  right_inv := by intro; simp
}

/-- Apply entry indexed by the current offset. -/
def readZ (B C : Reg .single) : Gate (C ×ₑ Pad B C) (C ×ₑ Pad B C) := fun _ => {
  toFun := fun (c, z, k) => (k z c, z, k)
  invFun := fun (c, z, k) => ((k z).symm c, z, k)
  left_inv := by intro; simp
  right_inv := by intro; simp
}

/-- Update table by postcomposition with fixed permutations. -/
def update (p : B () → Perm (C ())) : Gate (C ×ₑ Pad B C) (C ×ₑ Pad B C) := fun _ => {
  toFun := fun (c, z, k) => (c, z, fun b => p b * k b)
  invFun := fun (c, z, k) => (c, z, fun b => (p b)⁻¹ * k b)
  left_inv := by intro; simp
  right_inv := by intro; simp
}

/-- Apply entry indexed by controller value. -/
def readU (u : Value A B) : Gate (All A B C) (All A B C) := fun i => {
  toFun := fun (a, c, z, k) => (a, k (u i a) c, z, k)
  invFun := fun (a, c, z, k) => (a, (k (u i a)).symm c, z, k)
  left_inv := by intro; simp
  right_inv := by intro; simp
}

lemma read (C : Reg .single) (x : G A) (u : Value A B) (t : ℝ) :
    Trip (x ⊗ₑ anchor t) (readU (C := C) u) (x ⊗ₑ anchor t) (2 * disp x u (anchor t)) := by
  let v := Value.inr C _ ∘ₑ (Value.inl _ (Table B C) ∘ₑ u)
  have cost : disp x v (anchor t) = disp x u (anchor t) := by
    dsimp [v]
    rw [← tensor_anchor, disp_inr, anch, ← tensor_anchor, disp_inl]
  have e := (Trip.anchor (encode B C) t).right x ≫ₑ .shear x v (anchor t)
  apply (e ≫ₑ (Trip.anchor (readZ B C) t).right x ≫ₑ e.symm).finish
  · rw [cost]; exact le_of_eq (by ring)
  · apply Gate.ext
    simp [v, encode, readZ, readU]

lemma control (x : G A) (u : Value A B)
    (p : ∀ i, B i → Perm (C i)) (t : ℝ) :
    (Gate.ctrl (fun i a => p i (u i a))).disp (x ⊗ₑ anchor t) ≤ 4 * disp x u (anchor t) := by
  apply Trip.strip (anch G (Pad B C) t)
  have r := read C x u t
  have advance := (Trip.anchor (update (B := B) (C := C) (p ())) t).right x
  have h := r.symm ≫ₑ advance ≫ₑ r ≫ₑ advance.symm
  unfold anch at h
  rw [← tensor_anchor] at h
  apply (.assoc ≫ₑ h ≫ₑ .assoc').finish
  · exact le_of_eq (by ring)
  · apply Gate.ext
    rintro ⟨⟩
    simp [readU, update]

end OneTable

/-- Control principle (EA) on single-scale labels. -/
instance (G : Geo .single) : EA G where
  bound x f p t := (OneTable.control x f p t).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (disp_nonneg ..))

end OAI.NumberTheory.HeckeWeil.Ent
