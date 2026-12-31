module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CohomBasic
import OAI.CategoryTheory.Langlands.ProlongationEmbedding

/-!
# Reading sections of subobjects of horizontals
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {V : Ac.{0}} [Tensor V] [Abel V]
  {i : TFun H V} {t : CohomTape H} (c : Cohom i t)

variable {A : H}

/-- Sections read on the width tape. Designed for positive widths,
good cohomology data and horizontal category with complete subobject lattices. -/
@[expose] def cut {w : ℝ} (hw : 0 < w) (S : Sb (i A)) : Sb (t.T hw ⊗ₒ A) :=
  Function.invFun (inc H).sub
    ((c.lift hw A).pull (((c.Γ w).seq src).sub S))

theorem cut_sub [LengthComplete H] {w : ℝ} (hw : 0 < w) (S : Sb (i A)) :
    (inc H).sub (c.cut hw S) = (c.lift hw A).pull (((c.Γ w).seq src).sub S) :=
  Function.rightInverse_invFun inc_sub_surj _

namespace Good

open CategoryTheory.Langlands

variable {c} {used : Set Nat.Primes} (hc : c.Good used) {w : ℝ}

include hc

/-- Identification of horizontal sections with tape. -/
def read (hw : 0 < w) (A : H) : IsoA (inc H (t.T hw ⊗ₒ A)) (c.H0 w (i A)) :=
  (hc.lift_monic hw A).iso (inc_monic _) (by rw [(hc.lift_exact hw A).range,(exact_inc _).range])

@[simp] theorem read_inc (hw : 0 < w) (A : H) :
    (hc.read hw A).hom ≫ₐ Arrow.inc _ = c.lift hw A :=
  Mor.Monic.iso_hom ..

theorem read_natural (hw : 0 < w) {B : H} (f : Mor A B) :
    (inc H).map (t.T hw ◁ₐ f) ≫ₐ (hc.read hw B).hom =
      (hc.read hw A).hom ≫ₐ (c.H0 w).map (i.map f) := by
  apply (inc_monic _).cancel.mp
  change _ = ((hc.read _ _).hom ≫ₐ ker.map _) ≫ₐ _
  rw [Mor.seq_assoc, read_inc, Mor.seq_assoc, ker_map_inc, ← Mor.seq_assoc, read_inc]
  exact hc.lift_natural hw f

theorem read_rad {p u} (hp : p ∈ used) (hu : 0 < u) (h : u ≤ w) (A : H) :
    (inc H).map ((t.rad p hu (hu.trans_le h)) ▷ₐ A) ≫ₐ (hc.read (hu.trans_le h) A).hom =
      (hc.read hu A).hom ≫ₐ (c.rad0 p u w).app (i A) := by
  apply (inc_monic _).cancel.mp
  change _ = ((hc.read _ _).hom ≫ₐ ker.map _) ≫ₐ _
  rw [Mor.seq_assoc, read_inc, Mor.seq_assoc, ker_map_inc, ← Mor.seq_assoc, read_inc]
  exact hc.lift_rad hp hu h A

theorem cut_read [LengthComplete H] (hw : 0 < w) (S : Sb (i A)) :
    (inc H).sub (c.cut hw S) = (hc.read hw A).hom.pull ((c.H0 w).sub S) := by
  rw [cut_sub, ← hc.read_inc hw, Mor.seq_pull]
  congr 1
  have h := (shape.eval_exact true).map_monic ((hc.exact w).map_monic S.incl_monic)
  let f := (c.Γ w).map S.incl
  change (tgt.map f).Monic at h
  apply Sb.ext
  intro x
  change (∃ y, src.map f y = (Arrow.inc _).act x) ↔ ∃ z, ker.map f z = x
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (exact_inc _ y).mp (h (by rw [← comm_apply, hy]; simp))
    exact ⟨z, inc_monic _ (by rw [ker_map_inc_apply,hy])⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,(ker_map_inc_apply f z).symm⟩

end Good
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
