module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Loss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap

/-!
# Local lengths

In the local comparisons we will usually be bounding colengths in a
fixed reduced tape, rather than explicitly splitting maps into many
components.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.H
open SharedCat

variable {A : Arith} {X Y Z : A.C}

section Colength
variable [Torsion X] [Torsion Y] {S T : Subobject X}

def colen (S : Subobject X) : ℝ := dirDist ⊤ S

theorem colen_nonneg (S : Subobject X) : 0 ≤ colen S := dirDist_nonneg ..

theorem colen_anti (h : S ≤ T) : colen T ≤ colen S := dirDist_mono le_rfl h

@[simp] theorem colen_top : colen (⊤ : Subobject X) = 0 := dirDist_self _

theorem colen_eq (S : Subobject X) : colen S = size (⊤ : Subobject X) - size S :=
  dirDist_top_left _

theorem colen_eq' (S : Subobject X) : colen S = deg X - size S := by
  rw [colen_eq, size_eq_subdeg, subdeg_top]

@[simp] theorem colen_bot : colen (⊥ : Subobject X) = deg X := by rw [colen_eq', size_bot, sub_zero]

omit [Torsion X] in
theorem colen_image (f : X ⟶ Y) : colen (imageSubobject f) = deg (cokernel f) := by
  rw [colen_eq', size_eq_subdeg, deg_cokernel]

theorem colen_modular (S T : Subobject X) :
    colen (S ⊔ T) + colen (S ⊓ T) = colen S + colen T := by
  simp only [colen_eq]
  linarith only [size_inf_add_size_sup S T]

theorem colen_inf (h : S ⊔ T = ⊤) : colen (S ⊓ T) = colen S + colen T := by
  simpa [h] using colen_modular S T

theorem colen_inf_le (S T : Subobject X) : colen (S ⊓ T) ≤ colen S + colen T :=
  (le_add_of_nonneg_left (colen_nonneg (S ⊔ T))).trans_eq (colen_modular S T)

theorem colen_inf_sub (S T : Subobject X) :
    colen (S ⊓ T) - colen S = dirDist S T := by
  rw [colen_eq, colen_eq, dirDist]; ring

theorem colen_eq_iff (h : S ≤ T) : colen S = colen T ↔ S = T := by
  refine ⟨fun e => eq_of_le_of_size_eq h ?_, fun e => e ▸ rfl⟩
  rw [colen_eq, colen_eq] at e
  exact sub_right_inj.mp e

theorem colen_pull (f : X ⟶ Y) [Epi f] (S : Subobject Y) : colen (S.pull f) = colen S := by
  simpa only [colen, Subobject.pull_top] using Torsion.dirDist_pull_epi f ⊤ S

theorem colen_push (f : X ⟶ Y) [Epi f] (S : Subobject X) :
    colen (S.push f) = colen (kernelSubobject f ⊔ S) := by
  rw [← colen_pull f, Subobject.pull_push]

theorem dirDist_le_push_add (f : X ⟶ Y) (S T : Subobject X) :
    dirDist S T ≤ dirDist (S.push f) (T.push f) + size (kernelSubobject f) := by
  rw [Torsion.dirDist_push, Subobject.pull_push]
  refine (dirDist_triangle _ _ _).trans (add_le_add le_rfl ?_)
  simpa using (dirDist_sup_right_le (kernelSubobject f) ⊥ T)

end Colength

namespace Depth
variable (d : Depth A) {s t : Cut X}

theorem colen_spec [Bundle X] (hs : Rational s) :
    colen (d.spec s) = (mass X - size s) * d.cost := by
  rw [colen_eq, size_top_red, size_spec _ hs, sub_mul]

theorem spec_le_iff :
    d.spec s ≤ d.spec t ↔ sat s ≤ sat t ⊔ d.down X := by
  rw [spec, spec, Subobject.push_le_iff_le_pull, Subobject.pull_push, kernel_π, sup_comm]

theorem sup_spec_eq_top_iff :
    d.spec s ⊔ d.spec t = ⊤ ↔ sat s ⊔ sat t ⊔ d.down X = ⊤ := by
  rw [spec, spec, ← Subobject.push_sup]
  have : ∀ U : Subobject (d.red X), U = ⊤ ↔ U.pull (d.π X) = ⊤ :=
    fun _ => by simpa using ((Subobject.pull_injective (d.π X)).eq_iff (b := ⊤)).symm
  rw [this, Subobject.pull_push, kernel_π, sup_comm]

theorem spec_le_of_le {d e : Depth A} (h : d ≤ e) (hle : e.spec s ≤ e.spec t) :
    d.spec s ≤ d.spec t := by
  rw [← proj_spec h, ← proj_spec h]; exact Subobject.push_mono _ hle

theorem sup_spec_eq_top_of_le {d e : Depth A} (h : d ≤ e) (htop : e.spec s ⊔ e.spec t = ⊤) :
    d.spec s ⊔ d.spec t = ⊤ := by
  rw [sup_spec_eq_top_iff] at *
  exact top_unique (htop.symm.trans_le (sup_le_sup_left (down_mono h X) _))

theorem colen_sup_spec_mono {d e : Depth A} (h : d ≤ e) (s t : Cut X) :
    colen (d.spec s ⊔ d.spec t) ≤ colen (e.spec s ⊔ e.spec t) := by
  rw [← proj_spec h, ← proj_spec h, ← Subobject.push_sup, colen_push]
  exact colen_anti le_sup_right

theorem spec_inf [Bundle X] (hs : Rational s) (ht : Rational t) (h : d.spec s ⊔ d.spec t = ⊤) :
    d.spec (s ⊓ t) = d.spec s ⊓ d.spec t := by
  apply eq_of_le_of_size_le (spec_inf_le _ hs ht)
  have ha := size_inf_add_size_sup (d.spec s) (d.spec t)
  rw [h, size_top_red, size_spec _ hs, size_spec _ ht] at ha
  have hb : size s + size t ≤ size (s ⊓ t) + mass X := by
    rw [← size_inf_add_size_sup]; exact add_le_add le_rfl (size_cut_le _)
  rw [size_spec _ (hs.inf ht)]
  apply le_of_add_le_add_right
  rw [ha, ← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right hb d.cost_nonneg

/-- Kernel length on reduction. -/
def defect (f : X ⟶ Y) : ℝ := size (kernelSubobject (d.redMap f))

theorem defect_nonneg (f : X ⟶ Y) : 0 ≤ d.defect f := size_nonneg _

theorem defect_eq (f : X ⟶ Y) :
    d.defect f = deg (kernel (d.redMap f)) := by
  rw [defect, size_eq_subdeg, subdeg_kernelSubobject]

theorem defect_le_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    d.defect f ≤ d.defect (f ≫ g) := by
  unfold defect
  simp only [redMap_comp, Subobject.kernel_comp]
  exact size_mono (Subobject.kernel_le_pull ..)

section
variable [Bundle X] [Bundle Y] (f : X ⟶ Y) (hm : mass X = mass Y)
include hm

theorem defect_eq_colen :
    d.defect f = colen (imageSubobject (d.redMap f)) := by
  rw [colen_image, defect_eq, kernel_eq_cokernel d f hm]

theorem defect_mono {d e : Depth A} (h : d ≤ e) :
    d.defect f ≤ e.defect f := by
  rw [defect_eq, defect_eq, kernel_eq_cokernel d f hm, kernel_eq_cokernel e f hm,
    ← gap_cokernel, ← gap_cokernel]
  exact gap_mono _ _ h

theorem defect_add {d e : Depth A} (h : d.Coprm e) :
    (d+e).defect f = d.defect f + e.defect f := by
  simp only [defect_eq, kernel_eq_cokernel _ f hm, ← gap_cokernel]
  exact h.gap_add _ _

theorem defect_sum {ι : Type*} {D : ι → Depth A} {s : Finset ι}
    (h : (s : Set ι).Pairwise (fun i j => (D i).Coprm (D j))) :
    (∑ i ∈ s, D i).defect f = ∑ i ∈ s, (D i).defect f := by
  simp only [defect_eq, kernel_eq_cokernel _ f hm, ← gap_cokernel]
  exact gap_sum _ _ h

end

theorem defect_le [Bundle X] [Bundle Y] (f : X ⟶ Y) [IsIso (A.η.map f)] :
    d.defect f ≤ deg Y - deg X := by
  rw [defect_eq]; exact isogeny_loss _ _

end Depth

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
