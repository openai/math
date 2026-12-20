module

public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs
public import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

variable {ι κ ν C : Type}

namespace QMat

/-- Matrix with given blocks on diagonal, zero elsewhere. Outer index first. -/
def blockDiag [Finite C] [Finite ι] [Finite κ] (f : C → QMat ι κ) :
    QMat (C × ι) (C × κ) :=
  open scoped Classical in
  .ofMatrix (Matrix.of fun i j => if i.1 = j.1 then f i.1 i.2 j.2 else 0)

abbrev slot (ι : Type) [Finite ι] (c : C) : QMat ι (C × ι) :=
  select (Prod.mk c)

theorem ext_slot [Finite ι] {A B : QMat (C × ι) κ}
    (h : ∀ c : C, slot ι c * A = slot ι c * B) : A = B := by
  apply ext
  rintro ⟨c, i⟩ j
  have := congrArg (fun M => M.toMatrix i j) (h c)
  simpa [slot] using this

section Blocks
variable [Finite C] [Finite ι] [Finite κ]

theorem blockDiag_apply [DecidableEq C] (f : C → QMat ι κ) (i j) :
    blockDiag f i j = if i.1 = j.1 then f i.1 i.2 j.2 else 0 := by
  simp [blockDiag, ofMatrix_apply]

@[simp] theorem blockDiag_apply_self (f : C → QMat ι κ) (c i j) :
    blockDiag f (c,i) (c,j) = f c i j := by
  classical
  simp [blockDiag_apply]

@[simp] theorem adj_blockDiag (f : C → QMat ι κ) :
    (blockDiag f).adj = blockDiag fun c => (f c).adj := by
  classical
  apply ext
  rintro ⟨c,i⟩ ⟨d,j⟩
  by_cases h : c = d
  · subst d; simp
  · simp [blockDiag_apply, h, Ne.symm h]

theorem slot_mul_blockDiag (c : C) (f : C → QMat ι κ) :
    slot ι c * blockDiag f = f c * slot κ c := by
  classical
  let := Fintype.ofFinite κ
  apply ext
  rintro i ⟨d,j⟩
  rw [slot, select_mul_apply, blockDiag_apply, mul_apply_fintype]
  by_cases h : c = d
  · subst d; simp [slot, select_apply]
  · simp [slot, select_apply, h]

theorem blockDiag_mul_slot_adj (f : C → QMat ι κ) (c : C) :
    blockDiag f * (slot κ c).adj = (slot ι c).adj * f c := by
  apply adjLinearEquiv.injective
  simp [slot_mul_blockDiag]

omit [Finite C] in
theorem slot_mul_slot_adj [DecidableEq C] (c d : C) :
    slot ι c * (slot ι d).adj = if c = d then 1 else (0 : QMat ι ι) := by
  classical
  apply ext
  intro i j
  rw [slot, slot, mul_adj_select_apply, select_apply]
  by_cases h : c = d <;> simp [h, one_apply]

omit [Finite C] in
@[simp] theorem slot_mul_slot_adj_self (c : C) :
    slot ι c * (slot ι c).adj = (1 : QMat ι ι) := by
  classical
  simp [slot_mul_slot_adj]

@[simp] theorem blockDiag_zero :
    blockDiag (fun _ : C => (0 : QMat ι κ)) = 0 :=
  ext_slot fun c => by simp [slot_mul_blockDiag]

@[simp] theorem blockDiag_one :
    blockDiag (fun _ : C => (1 : QMat ι ι)) = 1 :=
  ext_slot fun c => by simp [slot_mul_blockDiag]

theorem blockDiag_add (f g : C → QMat ι κ) :
    blockDiag (fun c => f c + g c) = blockDiag f + blockDiag g :=
  ext_slot fun c => by rw [slot_mul_blockDiag, add_mul, mul_add,
    slot_mul_blockDiag, slot_mul_blockDiag]

theorem blockDiag_neg (f : C → QMat ι κ) :
    blockDiag (fun c => -f c) = -blockDiag f :=
  ext_slot fun c => by simp [slot_mul_blockDiag]

theorem blockDiag_sub (f g : C → QMat ι κ) :
    blockDiag (fun c => f c - g c) = blockDiag f - blockDiag g := by
  simp [sub_eq_add_neg, blockDiag_add, blockDiag_neg]

theorem blockDiag_smul (r : ℝ) (f : C → QMat ι κ) :
    blockDiag (fun c => r • f c) = r • blockDiag f :=
  ext_slot fun c => by simp [slot_mul_blockDiag]

theorem blockDiag_mul [Finite ν] (f : C → QMat ι κ) (g : C → QMat κ ν) :
    blockDiag (fun c => f c * g c) = blockDiag f * blockDiag g :=
  ext_slot fun c => by
    rw [← mul_assoc, slot_mul_blockDiag, slot_mul_blockDiag,
      mul_assoc, mul_assoc, slot_mul_blockDiag]

theorem blockDiag_select (f : C → ι → κ) :
    blockDiag (fun c => select (f c)) = select (fun p => (p.1, f p.1 p.2)) :=
  ext_slot fun c => by rw [slot_mul_blockDiag, slot, slot, select_mul, select_mul]; rfl
theorem blockDiag_blockDiag {D : Type} [Finite D] (f : C → D → QMat ι κ) :
    blockDiag (fun c => blockDiag (f c)) =
      select (Equiv.prodAssoc C D ι).symm * blockDiag (Function.uncurry f) *
      (select (Equiv.prodAssoc C D κ).symm).adj := by
  classical
  apply ext
  rintro ⟨c,d,i⟩ ⟨c',d',j⟩
  simp [blockDiag_apply, ← ite_and, Function.uncurry]

end Blocks

theorem blockDiag_eq_sum [Fintype C] [Finite ι] [Finite κ] (f : C → QMat ι κ) :
    blockDiag f = ∑ c, (slot ι c).adj * f c * slot κ c := by
  classical
  apply ext_slot
  intro c
  rw [slot_mul_blockDiag, mul_sum]
  rw [Finset.sum_eq_single c]
  · simp [← mul_assoc]
  · intro d _ h
    rw [← mul_assoc, ← mul_assoc, slot_mul_slot_adj, ite_eq_right (Ne.symm h), zero_mul, zero_mul]
  · simp

theorem sum_slot_sq [Fintype C] [Finite ι] :
    ∑ c : C, (slot ι c).adj * slot ι c = 1 := by
  simpa using (blockDiag_eq_sum (fun _ : C => (1 : QMat ι ι))).symm

end QMat
namespace HMat

section Blocks
variable [Finite C] [Finite ι] [Finite κ]

/-- Block diagonal matrix. -/
def blockDiag (f : C → HMat ι) : HMat (C × ι) :=
  ⟨QMat.blockDiag fun c => (f c).mat, by simp⟩

@[simp] theorem mat_blockDiag (f : C → HMat ι) :
    (blockDiag f).mat = QMat.blockDiag (fun c => (f c).mat) := rfl

theorem blockDiag_apply [DecidableEq C] (f : C → HMat ι) (i j) :
    blockDiag f i j = if i.1 = j.1 then f i.1 i.2 j.2 else 0 :=
  QMat.blockDiag_apply (fun c => (f c).mat) i j

@[simp] theorem blockDiag_zero : blockDiag (fun _ : C => (0 : HMat ι)) = 0 :=
  ext QMat.blockDiag_zero

@[simp] theorem blockDiag_one : blockDiag (fun _ : C => (1 : HMat ι)) = 1 :=
  ext QMat.blockDiag_one

theorem blockDiag_add (f g : C → HMat ι) :
    blockDiag (fun c => f c + g c) = blockDiag f + blockDiag g :=
  ext (QMat.blockDiag_add (fun c => (f c).mat) (fun c => (g c).mat))

theorem blockDiag_sub (f g : C → HMat ι) :
    blockDiag (fun c => f c - g c) = blockDiag f - blockDiag g :=
  ext (QMat.blockDiag_sub (fun c => (f c).mat) (fun c => (g c).mat))
theorem blockDiag_neg (f : C → HMat ι) :
    blockDiag (fun c => -f c) = -blockDiag f :=
  ext (QMat.blockDiag_neg (fun c => (f c).mat))

theorem blockDiag_smul (r : ℝ) (f : C → HMat ι) :
    blockDiag (fun c => r • f c) = r • blockDiag f :=
  ext (QMat.blockDiag_smul r (fun c => (f c).mat))

theorem blockDiag_pull (f : C → HMat ι) (g : C → QMat ι κ) :
    blockDiag (fun c => (f c).pull (g c)) = (blockDiag f).pull (QMat.blockDiag g) := by
  apply ext; simp [QMat.blockDiag_mul]

theorem blockDiag_push (f : C → HMat ι) (g : C → QMat κ ι) :
    blockDiag (fun c => (f c).push (g c)) = (blockDiag f).push (QMat.blockDiag g) := by
  apply ext; simp [QMat.blockDiag_mul]

theorem blockDiag_cov (f : C → QMat ι κ) :
    blockDiag (fun c => (f c).cov) = (QMat.blockDiag f).cov := by
  apply ext; simp [QMat.blockDiag_mul]

theorem blockDiag_sq (f : C → QMat ι κ) :
    blockDiag (fun c => (f c).sq) = (QMat.blockDiag f).sq := by
  apply ext; simp [QMat.blockDiag_mul]

@[simp] theorem blockDiag_push_slot (f : C → HMat ι) (c : C) :
    (blockDiag f).push (QMat.slot ι c) = f c := by
  apply ext
  simp [QMat.slot_mul_blockDiag, QMat.mul_assoc]

@[simp] theorem blockDiag_select_slot (f : C → HMat ι) (c : C) :
    (blockDiag f).select (Prod.mk c) = f c :=
  blockDiag_push_slot f c

theorem blockDiag_select (f : C → HMat ι) (g : C → κ → ι) :
    blockDiag (fun c => (f c).select (g c)) =
      (blockDiag f).select (fun p => (p.1, g p.1 p.2)) := by
  simp [select, blockDiag_push, QMat.blockDiag_select]

theorem blockDiag_blockDiag {D : Type} [Finite D] (f : C → D → HMat ι) :
    blockDiag (fun c => blockDiag (f c)) =
      (blockDiag (Function.uncurry f)).select (Equiv.prodAssoc C D ι).symm :=
  ext (QMat.blockDiag_blockDiag (fun c d => (f c d).mat))

end Blocks

variable [Finite ι]

theorem blockDiag_eq_sum [Fintype C] (f : C → HMat ι) :
    blockDiag f = ∑ c, (f c).pull (QMat.slot ι c) := by
  apply ext; simp [QMat.blockDiag_eq_sum]
theorem quad_blockDiag [Fintype C] (f : C → HMat ι) (x : QCol (C × ι)) :
    (blockDiag f).quad x = ∑ c, (f c).quad (QMat.slot ι c * x) := by
  simp [quad, QMat.blockDiag_eq_sum, QMat.mul_sum, QMat.sum_mul, QMat.mul_assoc]

variable [Finite C] {f g : C → HMat ι}

private theorem quad_slot (f : C → HMat ι) (c : C) (x : QCol ι) :
    (blockDiag f).quad ((QMat.slot ι c).adj * x) = (f c).quad x := by
  conv_rhs => rw [← blockDiag_push_slot f c]
  simp only [quad, QMat.mul_assoc, mat_push, QMat.adj_mul, QMat.adj_adj]

theorem blockDiag_le_iff : blockDiag f ≤ blockDiag g ↔ ∀ c, f c ≤ g c := by
  constructor
  · intro h c
    refine le_iff.mpr fun x => ?_
    rw [← quad_slot f, ← quad_slot g]
    exact (le_iff.mp h) _
  · intro h
    let := Fintype.ofFinite C
    refine le_iff.mpr fun x => ?_
    rw [quad_blockDiag, quad_blockDiag]
    exact Finset.sum_le_sum fun c _ => (le_iff.mp (h c)) _

theorem blockDiag_nonneg_iff : 0 ≤ blockDiag f ↔ ∀ c, 0 ≤ f c := by
  simpa using (blockDiag_le_iff (f := fun _ => 0) (g := f))
theorem blockDiag_posDef_iff : (blockDiag f).PosDef ↔ ∀ c, (f c).PosDef := by
  constructor
  · intro h c x hx
    rw [← quad_slot f]
    apply h
    intro hz
    apply hx
    have : QMat.slot ι c * ((QMat.slot ι c).adj * x) = 0 := by rw [hz, QMat.mul_zero]
    simpa only [← QMat.mul_assoc, QMat.slot_mul_slot_adj_self, QMat.one_mul] using this
  · intro h x hx
    let := Fintype.ofFinite C
    rw [quad_blockDiag]
    obtain ⟨c, hc⟩ : ∃ c : C, QMat.slot ι c * x ≠ 0 := by
      by_contra! e
      exact hx (QMat.ext_slot fun c => by rw [QMat.mul_zero, e])
    exact Finset.sum_pos' (fun i _ => quad_nonneg (h i).nonneg _)
      ⟨c, Finset.mem_univ c, h c hc⟩

end HMat
end OAI.NumberTheory.BSD.RADCOM
