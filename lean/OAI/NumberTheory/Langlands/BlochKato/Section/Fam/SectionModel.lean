module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Boundary

/-!
# Models

A model is a boundary-saturated family between scalar bounds. No
finiteness condition on χ is built in.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Fam

variable {D : DivSys} (F : Fam D)

@[ext] structure Model where
  val : F
  closed : F.bd val = val
  small : F.Small val
  large : F.Large val

namespace Model

attribute [simp] closed

variable {F}

theorem val_injective : Function.Injective (val (F := F)) := fun _ _ => Model.ext

instance : PartialOrder F.Model := PartialOrder.lift val val_injective

theorem le_def (M N : F.Model) : M ≤ N ↔ M.val ≤ N.val := Iff.rfl

theorem bd_le_iff {M : F.Model} {x} : F.bd x ≤ M.val ↔ x ≤ M.val :=
  (F.bd.isClosed_iff.mpr M.closed).closure_le_iff

def of (x) (hs : F.Small x) (hl : F.Large x) : F.Model :=
  ⟨F.bd x, F.bd.idempotent _, F.small_bd hs, hl.mono (F.le_bd x)⟩

@[simp] theorem val_of {x hs hl} : (of (F := F) x hs hl).val = F.bd x := rfl

instance : SemilatticeSup F.Model where
  sup M N := of (M.val ⊔ N.val) (M.small.sup N.small) (M.large.mono le_sup_left)
  le_sup_left _ _ := (le_def ..).mpr (le_sup_left.trans (F.le_bd _))
  le_sup_right _ _ := (le_def ..).mpr (le_sup_right.trans (F.le_bd _))
  sup_le _ _ _ h k := (le_def ..).mpr (bd_le_iff.mpr (sup_le h k))

instance : Lattice F.Model where
  inf M N := ⟨M.val ⊓ N.val, by rw [bd_inf, closed, closed],
    M.small.mono inf_le_left, M.large.inf N.large⟩
  inf_le_left _ _ := (le_def ..).mpr inf_le_left
  inf_le_right _ _ := (le_def ..).mpr inf_le_right
  le_inf _ _ _ h k := (le_def ..).mpr (le_inf h k)

@[simp] theorem val_inf (M N : F.Model) : (M ⊓ N).val = M.val ⊓ N.val := rfl

@[simp] theorem val_sup (M N : F.Model) : (M ⊔ N).val = F.bd (M.val ⊔ N.val) := rfl

instance : IsModularLattice F.Model where
  sup_inf_le_assoc_of_le {x} y {z} h := by
    change x.val ≤ z.val at h
    apply (le_def ..).mpr
    rw [val_inf, val_sup, val_sup, val_inf, ← sup_inf_assoc_of_le _ h, bd_inf, closed]

end Model

/-- Scalar model; positive twist orientation. -/
def line (d : D) : F.Model :=
  ⟨F.scalar (-d), F.bd_scalar _, F.small_scalar _, F.large_scalar _⟩

@[simp] theorem val_line (d) : (F.line d).val = F.scalar (-d) := rfl

theorem line_mono : Monotone F.line := fun _ _ h => F.scalar_anti (neg_le_neg h)

/-- Free model. -/
def free : F.Model := F.line 0

@[simp] theorem line_zero : F.line 0 = F.free := rfl

@[simp] theorem val_free : F.free.val = F.scalar 0 := by rw [free, val_line, neg_zero]

instance : Inhabited F.Model := ⟨F.free⟩

variable {F}

theorem Model.bounds (M : F.Model) :
    ∃ p : D.pr, 0 ≤ p ∧ F.line (-p : D) ≤ M ∧ M ≤ F.line p := by
  obtain ⟨s, hs⟩ := M.small
  obtain ⟨t, ht⟩ := M.large
  obtain ⟨p,hp⟩ := D.exists_ge (0 ⊔ (-(s:D) ⊔ t))
  obtain ⟨hp,hps,hpt⟩ := (by simpa only [sup_le_iff] using hp :
    (0 : D) ≤ p ∧ -(s : D) ≤ p ∧ (t : D) ≤ p)
  refine ⟨p,hp,(Model.le_def ..).mpr ?_,hs.trans (F.scalar_anti (neg_le.mp hps))⟩
  rw [val_line,neg_neg]
  exact (F.scalar_anti hpt).trans ht

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
