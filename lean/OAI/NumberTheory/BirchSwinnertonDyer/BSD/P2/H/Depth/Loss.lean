module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.P2.H

universe u

variable {A : Arith.{u}}

namespace Depth

variable {X Y Z : A.C}

open BSD.SharedCat Subobject

/-- Degree gap visible in the reduction. -/
def gap (d : Depth A) (S T : Subobject X) : ℝ :=
  dirDist (S.push (d.π X)) (T.push (d.π X))

variable (d e : Depth A) (S T : Subobject X)

theorem gap_nonneg : 0 ≤ d.gap S T := dirDist_nonneg ..

theorem gap_eq :
    d.gap S T = subdeg S - subdeg (S ⊓ (d.down X ⊔ T)) := by
  rw [gap, dirDist_eq_size_sup_sub, size_eq_subdeg, size_eq_subdeg]
  have h := subdeg_exchange (d.π X) S (T.push (d.π X))
  rw [pull_push, kernel_π] at h
  linarith

theorem gap_eq' :
    d.gap S T =
      subdeg (d.down X ⊔ (S ⊔ T)) - subdeg (d.down X ⊔ T) := by
  rw [gap_eq, sup_left_comm]
  linarith [subdeg_modular S (d.down X ⊔ T)]

theorem gap_eq_zero :
    d.gap S T = 0 ↔ S ≤ d.down X ⊔ T := by
  rw [gap, dirDist_eq_zero, push_le_iff_le_pull, pull_push, kernel_π]

@[simp] theorem zero_gap : (0 : Depth A).gap S T = 0 := by
  rw [gap_eq_zero, zero_down, top_sup_eq]
  exact le_top

theorem gap_le (h : liftCut S ≤ liftCut T) :
    d.gap S T ≤ subdeg (S ⊔ T) - subdeg T := by
  have h' : subdeg (S ⊓ T) ≤ subdeg (S ⊓ (d.down X ⊔ T)) := by
    apply subdeg_le (inf_le_inf le_rfl le_sup_right)
    rw [liftCut_inf, liftCut_inf, liftCut_sup, liftCut_down, top_sup_eq, inf_top_eq,
      inf_eq_left.mpr h]
  rw [gap_eq]
  linarith [subdeg_modular S T]

variable {d e}

theorem gap_mono (h : d ≤ e) : d.gap S T ≤ e.gap S T := by
  rw [gap_eq, gap_eq]
  apply sub_le_sub le_rfl
  apply subdeg_le (inf_le_inf le_rfl (sup_le_sup (down_mono h _) le_rfl))
  simp [liftCut_inf, liftCut_sup]

theorem Coprm.gap_add (h : d.Coprm e) :
    (d+e).gap S T = d.gap S T + e.gap S T := by
  have key (U : Subobject X) :
      subdeg ((d+e).down X ⊔ U) + subdeg (⊤ : Subobject X) =
          subdeg (d.down X ⊔ U) + subdeg (e.down X ⊔ U) := by
    have h' : (d.down X ⊔ U) ⊔ (e.down X ⊔ U) = ⊤ :=
      top_le_iff.mp ((h.down_sup _).ge.trans (sup_le_sup le_sup_left le_sup_left))
    rw [h.crt, ← h']
    linarith [subdeg_modular (d.down X ⊔ U) (e.down X ⊔ U)]
  rw [gap_eq', gap_eq', gap_eq']
  linarith [key (S ⊔ T), key T]

variable {ι : Type*} {s : Finset ι} {D : ι → Depth A}

theorem gap_sum (h : (s : Set ι).Pairwise (fun i j => (D i).Coprm (D j))) :
    (∑ i ∈ s, D i).gap S T = ∑ i ∈ s, (D i).gap S T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc : (D i).Coprm (∑ j ∈ s, D j) := coprm_sum_right (fun j hj =>
      h (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) (by aesop))
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hc.gap_add, ih (h.mono (by simp))]

theorem sum_gap_le (h : (s : Set ι).Pairwise (fun i j => (D i).Coprm (D j)))
    (h' : liftCut S ≤ liftCut T) :
    ∑ i ∈ s, (D i).gap S T ≤ subdeg (S ⊔ T) - subdeg T := by
  rw [← gap_sum _ _ h]
  exact gap_le _ _ _ h'

theorem loss_le (d : Depth A) :
    dirDist (d.spec (liftCut S)) (S.push (d.π X)) ≤ cutDeg (liftCut S) - subdeg S := by
  have h := gap_le d (sat (liftCut S)) S (by rw [(rational_liftCut _).liftCut_sat])
  rw [sup_eq_left.mpr (le_sat_liftCut _)] at h
  exact h

theorem sum_loss_le (h : (s : Set ι).Pairwise (fun i j => (D i).Coprm (D j))) :
    ∑ i ∈ s, dirDist ((D i).spec (liftCut S)) (S.push ((D i).π X)) ≤
      cutDeg (liftCut S) - subdeg S := by
  change ∑ i ∈ s, (D i).gap (sat (liftCut S)) S ≤ _
  rw [← gap_sum _ _ h]
  exact loss_le _ _

theorem sum_image_loss_le (f : X ⟶ Y)
    (h : (s : Set ι).Pairwise (fun i j => (D i).Coprm (D j))) :
    ∑ i ∈ s, dirDist ((D i).spec (liftCut (imageSubobject f)))
        (imageSubobject ((D i).redMap f)) ≤
      cutDeg (liftCut (imageSubobject f)) - subdeg (imageSubobject f) := by
  simp only [redMap_image]
  exact sum_loss_le _ h

section Isogeny

theorem gap_cokernel (d : Depth A) (f : X ⟶ Y) :
    d.gap ⊤ (imageSubobject f) = deg (cokernel (d.redMap f)) := by
  rw [gap, ← redMap_image, push_top, image_eq_top_iff.mpr inferInstance,
    dirDist_eq_size_sup_sub, top_sup_eq, size_eq_subdeg, subdeg_top, size_eq_subdeg,
    deg_cokernel (d.redMap f)]

theorem cokernel_loss_le (d : Depth A) (f : X ⟶ Y) [Epi (A.η.map f)] :
    deg (cokernel (d.redMap f)) ≤ deg (cokernel f) := by
  rw [← gap_cokernel, deg_cokernel, ← subdeg_top]
  exact (gap_le d ⊤ (imageSubobject f)
    (by rw [liftCut_image, image_eq_top_iff.mpr inferInstance]; exact le_top)).trans
      (by rw [top_sup_eq])

variable [Bundle X] [Bundle Y]

theorem kernel_eq_cokernel (d : Depth A) (f : X ⟶ Y) (h : mass X = mass Y) :
    deg (kernel (d.redMap f)) = deg (cokernel (d.redMap f)) := by
  rw [deg_kernel, deg_cokernel (d.redMap f), deg_red, deg_red, h]

theorem isogeny_loss (d : Depth A) (f : X ⟶ Y) [IsIso (A.η.map f)] :
    deg (kernel (d.redMap f)) ≤ deg Y - deg X := by
  have : Mono f := (mono_generic_iff f).mp inferInstance
  rw [kernel_eq_cokernel d f (len_iso (asIso (A.η.map f)))]
  refine (cokernel_loss_le d f).trans ?_
  rw [deg_cokernel, imageSubobject_mono, subdeg_mk]

theorem isogeny_loss_coker (d : Depth A) (f : X ⟶ Y) [IsIso (A.η.map f)] :
    deg (cokernel (d.redMap f)) ≤ deg Y - deg X := by
  rw [← kernel_eq_cokernel d f (len_iso (asIso (A.η.map f)))]
  exact isogeny_loss d f

theorem sum_isogeny_loss (f : X ⟶ Y) [IsIso (A.η.map f)]
    (h : (s : Set ι).Pairwise (fun i j => (D i).Coprm (D j))) :
    ∑ i ∈ s, deg (kernel ((D i).redMap f)) ≤ deg Y - deg X := by
  simp only [kernel_eq_cokernel _ f (show mass X = mass Y from
    len_iso (asIso (A.η.map f))), ← gap_cokernel]
  rw [← gap_sum _ _ h, gap_cokernel]
  exact isogeny_loss_coker _ f

end Isogeny

section Intersection
variable [Bundle X] {U V : Cut X}

theorem intersection_excess (d : Depth A) (hu : Rational U) (hv : Rational V) :
    size (d.spec U ⊓ d.spec V) - size (U ⊓ V) * d.cost =
      dirDist (d.spec (U ⊔ V)) (d.spec U ⊔ d.spec V) := by
  rw [dirDist_eq_size_sup_sub, sup_eq_left.mpr (d.sup_spec_le hu hv),
      d.size_spec (hu.sup hv)]
  have h := size_inf_add_size_sup (d.spec U) (d.spec V)
  rw [d.size_spec hu, d.size_spec hv, ← add_mul, ← size_inf_add_size_sup U V, add_mul] at h
  linarith

theorem intersection_gap (d : Depth A) (hu : Rational U) (hv : Rational V) :
    size (d.spec U ⊓ d.spec V) - size (U ⊓ V) * d.cost =
      d.gap (sat (U ⊔ V)) (sat U ⊔ sat V) := by
  rw [d.intersection_excess hu hv, gap, push_sup]
  rfl

theorem intersection_loss (d : Depth A) (hu : Rational U) (hv : Rational V) :
    size (d.spec U ⊓ d.spec V) - size (U ⊓ V) * d.cost ≤
      cutDeg (U ⊔ V) + cutDeg (U ⊓ V) - cutDeg U - cutDeg V := by
  rw [d.intersection_gap hu hv]
  apply le_trans (gap_le _ _ _ ?_)
  · rw [sup_eq_left.mpr (hu.sup_sat_le hv), ← subdeg_sat, ← subdeg_sat,
      ← subdeg_sat, ← subdeg_sat, hu.sat_inf hv]
    linarith [subdeg_modular (sat U) (sat V)]
  · rw [liftCut_sup, hu.liftCut_sat, hv.liftCut_sat, (hu.sup hv).liftCut_sat]

theorem sum_intersection_loss (hu : Rational U) (hv : Rational V)
    (h : (s : Set ι).Pairwise (fun i j => (D i).Coprm (D j))) :
    ∑ i ∈ s, (size ((D i).spec U ⊓ (D i).spec V) - size (U ⊓ V) * (D i).cost) ≤
      cutDeg (U ⊔ V) + cutDeg (U ⊓ V) - cutDeg U - cutDeg V := by
  simp only [intersection_gap _ hu hv]
  rw [← gap_sum _ _ h, ← intersection_gap _ hu hv]
  exact intersection_loss _ hu hv

end Intersection

end Depth

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
