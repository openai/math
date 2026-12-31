module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ModelTwist
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope
public import OAI.NumberTheory.Langlands.BlochKato.Section.Sections

/-!
# Ordinary windows

Ordinary local geometry: an observation of models near an origin along a
divisor d, measuring height by a signed length. Scalar line by twisting.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Fam

variable {D : DivSys} {F : Fam D}

namespace Model

/-- Specialization of an actual generic cut through a model window. -/
def spec (M N : F.Model) (x : F.Generic) : F.Model :=
  of (M.val ⊔ (N.val ⊓ F.rep x)) (M.small.sup (N.small.mono inf_le_left))
    (M.large.mono le_sup_left)

variable (M N : F.Model) (x : F.Generic)

@[simp] theorem val_spec : (M.spec N x).val = F.bd (M.val ⊔ (N.val ⊓ F.rep x)) := rfl

theorem le_spec : M ≤ M.spec N x :=
  (le_def ..).mpr (le_sup_left.trans (F.le_bd _))

variable {M N x}

theorem spec_le_iff {P} : M.spec N x ≤ P ↔ M ≤ P ∧ N.val ⊓ F.rep x ≤ P.val := by
  rw [le_def,val_spec,bd_le_iff,sup_le_iff]; rfl

theorem inf_rep_le_spec : N.val ⊓ F.rep x ≤ (M.spec N x).val :=
  (spec_le_iff.mp le_rfl).2

theorem spec_le (h : M ≤ N) : M.spec N x ≤ N := spec_le_iff.mpr ⟨h,inf_le_left⟩

theorem spec_mono {P Q y} (h : M ≤ P) (k : N ≤ Q) (l : x ≤ y) :
    M.spec N x ≤ P.spec Q y :=
  spec_le_iff.mpr ⟨h.trans (le_spec ..), (inf_le_inf ((le_def ..).mp k) (F.rep_mono l)).trans inf_rep_le_spec⟩

theorem spec_left {P} (h : M ≤ P) :
    P ⊔ M.spec N x = P.spec N x := by
  apply eq_of_forall_ge_iff
  intro Q
  rw [sup_le_iff, spec_le_iff, spec_le_iff]
  exact and_congr_right fun k => and_iff_right (h.trans k)

theorem spec_right {P} (h : M ≤ P) :
    M.spec N x ⊓ P = M.spec (N ⊓ P) x := by
  apply Model.ext
  rw [val_inf,val_spec,val_spec,val_inf,inf_right_comm N.val P.val,
      ← sup_inf_assoc_of_le _ ((le_def ..).mp h),bd_inf,P.closed]

theorem spec_clip {P Q} (h : M ≤ P) (k : P ≤ Q) (l : Q ≤ N) :
    P ⊔ (M.spec N x ⊓ Q) = P.spec Q x := by
  rw [spec_right (h.trans k), inf_eq_right.mpr l, spec_left h]

end Model

variable (F)

/-- Ordinary scope at unit d, origin o, with chosen height H. -/
def ordinary (d : D) (o : F.Model) (H : F.Model → ℝ) : Scope F.Generic F.Model where
  base a := twist (a • d) o
  slide M t := twist (t • d) M
  strip a b := (twist (a • d) o).spec (twist (b • d) o)
  Good := F.Actual
  Sees := Near d o
  height := H

/-- The normalized height from one axis degree. -/
def axisHeight (d : D) (o : F.Model) (i : Bool) (M : F.Model) :=
  (M.charges i - o.charges i) / D.deg d i

/-- Observation in the axis length normalized to unit speed. -/
abbrev axisScope (d : D) (o : F.Model) (i : Bool) := F.ordinary d o (F.axisHeight d o i)

/-- Laws for ordinary heights. -/
structure IsHeight (d : D) (o : F.Model) (H : F.Model → ℝ) : Prop where
  nonneg : 0 ≤ d
  origin : H o = 0
  mono {M N} : Near d o M → Near d o N → M ≤ N → H M ≤ H N
  mod_add {M N} : Near d o M → Near d o N → H (M ⊔ N) + H (M ⊓ N) = H M + H N
  spec {M} : Near d o M → ∀ {t : ℝ}, 0 ≤ t → ∀ {x}, F.Actual x →
    H (M.spec (twist (t • d) M) x) = H M + t * rk x

@[simp] theorem sees_ordinary (d o H) : (F.ordinary d o H).Sees = Near d o := rfl
@[simp] theorem good_ordinary (d o H) : (F.ordinary d o H).Good = F.Actual := rfl
@[simp] theorem height_ordinary (d o H) : (F.ordinary d o H).height = H := rfl
@[simp] theorem base_ordinary (d o H t) : (F.ordinary d o H).base t = twist (t • d) o := rfl
@[simp] theorem slide_ordinary (d o H M t) :
    (F.ordinary d o H).slide M t = twist (t • d) M := rfl
@[simp] theorem strip_ordinary (d o H a b) :
    (F.ordinary d o H).strip a b = (twist (a • d) o).spec (twist (b • d) o) := rfl

/-- Ordinary scope seeing all models (for pointwise local heights). -/
def totalScope (d : D) (o : F.Model) (H : F.Model → ℝ) :
    Scope F.Generic F.Model :=
  { F.ordinary d o H with Sees := fun _ => True }

/-- Laws for global observations. -/
structure IsGlobalHeight (d : D) (o : F.Model) (H : F.Model → ℝ) : Prop where
  nonneg : 0 ≤ d
  origin : H o = 0
  mono : Monotone H
  mod_add (M N) : H (M ⊔ N) + H (M ⊓ N) = H M + H N
  spec (M) {t : ℝ} (ht : 0 ≤ t) {x} (hx : F.Actual x) :
    H (M.spec (twist (t • d) M) x) = H M + t * rk x
  lower (M) : ∃ t : ℝ, H (twist (t • d) o) = H (twist (t • d) o ⊓ M)
  upper (M) : ∃ t : ℝ, H M = H (M ⊓ twist (t • d) o)

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
