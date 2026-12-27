module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Subobject
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut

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
variable (d e : Depth A)

@[simp] theorem mass_obj : mass d.obj = 1 :=
  calc
    _ = mass (𝟙_ A.C) := len_iso (asIso (A.η.map d.ι))
    _ = _ := mass_unit

theorem deg_obj : deg d.obj = -d.cost := (neg_neg _).symm

theorem cost_nonneg : 0 ≤ d.cost :=
  neg_nonneg.mpr (Neutral.deg_sub d.sub)

@[simp] theorem cost_zero : (0 : Depth A).cost = 0 := by
  simp [cost, obj, Neutral.deg_zero]

theorem cost_strictMono : StrictMono (cost (A := A)) := by
  intro d e h
  by_contra! h'
  have le : e.sub ≤ d.sub := h.le
  let f := e.sub.ofLE _ le
  have hd : deg d.obj ≤ deg e.obj := neg_le_neg_iff.mp h'
  have : IsIso f := isIso_of_mono_of_deg_le _ (e.mass_obj.trans d.mass_obj.symm) hd
  exact h.ne (eq_of_iso e d (asIso f) (Subobject.ofLE_arrow le)).symm

theorem cost_mono {d e : Depth A} (h : d ≤ e) : d.cost ≤ e.cost :=
  cost_strictMono.monotone h

theorem eq_of_cost {d e : Depth A} (h : d ≤ e) (h' : e.cost ≤ d.cost) : d = e := by
  by_contra hne
  exact h'.not_gt (cost_strictMono (lt_of_le_of_ne h hne))

theorem cost_eq_zero : d.cost = 0 ↔ d = 0 :=
  ⟨fun h => (eq_of_cost d.nonneg (by rw [h, cost_zero])).symm, fun h => by rw [h, cost_zero]⟩

@[simp] theorem mass_tensor_obj (X : A.C) : mass (X ⊗ d.obj) = mass X := by simp

theorem deg_tensor_obj (X : A.C) :
    deg (X ⊗ d.obj) = deg X - mass X * d.cost := by
  rw [deg_tensor_right, mass_obj, deg_obj]
  ring

@[simp] theorem cost_add : (d+e).cost = d.cost + e.cost := by
  calc
    _ = -deg (d.obj ⊗ e.obj) := congrArg Neg.neg (deg_iso (addIso d e))
    _ = _ := by rw [deg_tensor_obj, mass_obj, deg_obj]; ring

/-- The additive functional of degree costs. -/
def costHom : Depth A →+ ℝ where
  toFun := cost
  map_zero' := cost_zero
  map_add' := cost_add

theorem cost_sum {ι : Type*} (s : Finset ι) (f : ι → Depth A) :
    (∑ i ∈ s, f i).cost = ∑ i ∈ s, (f i).cost :=
  map_sum costHom _ _

instance : IsIso (A.η.map (d.tr X)) := by
  unfold tr
  rw [Functor.map_comp, Functor.Monoidal.map_whiskerLeft]
  infer_instance

@[simp] theorem liftCut_down (X : A.C) : liftCut (d.down X) = ⊤ := by
  rw [down, liftCut_image, image_eq_top_iff]
  infer_instance

@[simp] theorem liftCut_onSub (S : Subobject X) : liftCut (d.onSub S) = liftCut S := by
  rw [onSub, liftCut_push, liftCut_down, pushCut_arrow_top]

instance : Torsion (d.red X) := (liftCut_eq_top _).mp (d.liftCut_down X)

theorem Kills.torsion {d : Depth A} (h : d.Kills X) : Torsion X := by
  have := d.liftCut_down X
  rw [d.kills_iff_down.mp h, liftCut_bot] at this
  rw [← mass_eq_zero, ← size_cut_top, ←this, size_bot]

theorem mass_down (X : A.C) : mass (d.down X : A.C) = mass X := by
  rw [← size_liftCut, liftCut_down, size_cut_top]

theorem mass_onSub (S : Subobject X) : mass (d.onSub S : A.C) = mass (S : A.C) := by
  rw [← size_liftCut, liftCut_onSub, size_liftCut]

theorem subdeg_down (X : A.C) [Bundle X] :
    subdeg (d.down X) = deg X - mass X * d.cost :=
  (deg_iso (asIso (d.lift X)).symm).trans (d.deg_tensor_obj X)

theorem subdeg_onSub [Bundle X] (S : Subobject X) :
    subdeg (d.onSub S) = subdeg S - mass (S : A.C) * d.cost := by
  rw [onSub, subdeg_push_mono, subdeg_down]

theorem deg_red (X : A.C) [Bundle X] :
    deg (d.red X) = mass X * d.cost := by
  rw [red, deg_quot, subdeg_down]
  ring

theorem size_push_π (S : Subobject X) :
    size (S.push (d.π X)) = subdeg S - subdeg (S ⊓ d.down X) := by
  rw [size_eq_subdeg, subdeg_push, kernel_π]

theorem size_push_π_sat [Bundle X] {S : Subobject X} (hs : Saturated S) :
    size (S.push (d.π X)) = mass (S : A.C) * d.cost := by
  rw [size_push_π, inf_comm, ← onSub_of_saturated _ _ hs, subdeg_onSub]
  ring

theorem size_top_red [Bundle X] :
    size (⊤ : Subobject (d.red X)) = mass X * d.cost := by
  rw [size_eq_subdeg, subdeg_top, deg_red]

theorem redMap_pull (f : X ⟶ Y) (h : Saturated (imageSubobject f)) :
    (d.down Y).pull f = kernelSubobject f ⊔ d.down X := by
  have key : (d.down X).push f = (imageSubobject f) ⊓ d.down Y := by
    rw [← onSub_top, ← onSub_push, push_top, onSub_of_saturated _ _ h, inf_comm]
  rw [← pull_push, key, ← push_pull, pull_push]
  exact (sup_eq_right.mpr (by rw [← pull_bot]; exact pull_mono _ bot_le)).symm

theorem redMap_kernel (f : X ⟶ Y) (h : Saturated (imageSubobject f)) :
    kernelSubobject (d.redMap f) = (kernelSubobject f).push (d.π X) := by
  apply pull_injective (d.π X)
  rw [redMap_pull_kernel, d.redMap_pull f h, pull_push, kernel_π, sup_comm]

theorem mono_redMap (f : X ⟶ Y) [Mono f] (h : Saturated (imageSubobject f)) :
    Mono (d.redMap f) := by
  rw [← kernel_eq_bot_iff, redMap_kernel _ _ h, kernel_eq_bot_iff.mpr inferInstance, push_bot]

theorem mono_redMap_arrow {S : Subobject X} (h : Saturated S) :
    Mono (d.redMap S.arrow) :=
  mono_redMap d _ (by rw [imageSubobject_mono, mk_arrow]; exact h)

theorem image_redMap_arrow (S : Subobject X) :
    imageSubobject (d.redMap S.arrow) = S.push (d.π X) := by
  rw [redMap_image, imageSubobject_mono, mk_arrow]

theorem π_push_redMap (f : X ⟶ Y) (S : Subobject X) :
    (S.push (d.π X)).push (d.redMap f) = (S.push f).push (d.π Y) := by
  rw [← push_comp, π_redMap, push_comp]

theorem π_pull_redMap (f : X ⟶ Y) [Epi f] (S : Subobject Y) :
    (S.push (d.π Y)).pull (d.redMap f) = (S.pull f).push (d.π X) := by
  apply pull_injective (d.π X)
  rw [← pull_comp, π_redMap, pull_comp, pull_push, pull_push, kernel_π, kernel_π]
  rw [sup_comm, ← push_down_of_epi d f, pull_sup_push, sup_comm]


variable {S T : Cut X}

@[simp] theorem spec_top : d.spec (⊤ : Cut X) = ⊤ := by
  rw [spec, sat_top, push_top, image_eq_top_iff]
  infer_instance

@[simp] theorem spec_bot [Bundle X] : d.spec (⊥ : Cut X) = ⊥ := by
  rw [spec, sat_bot, push_bot]

theorem spec_mono (hs : Rational S) (ht : Rational T) (h : S ≤ T) :
    d.spec S ≤ d.spec T :=
  push_mono _ (hs.sat_mono ht h)

theorem spec_inf_le (hs : Rational S) (ht : Rational T) :
    d.spec (S ⊓ T) ≤ d.spec S ⊓ d.spec T :=
  le_inf (d.spec_mono (hs.inf ht) hs inf_le_left) (d.spec_mono (hs.inf ht) ht inf_le_right)

theorem sup_spec_le (hs : Rational S) (ht : Rational T) :
    d.spec S ⊔ d.spec T ≤ d.spec (S ⊔ T) :=
  sup_le (d.spec_mono hs (hs.sup ht) le_sup_left) (d.spec_mono ht (hs.sup ht) le_sup_right)

theorem spec_push_le (hs : Rational S) (f : X ⟶ Y) :
    (d.spec S).push (d.redMap f) ≤ d.spec (pushCut f S) := by
  rw [spec, spec, π_push_redMap]
  exact push_mono _ (hs.push_sat_le _)

theorem spec_pull_epi (f : X ⟶ Y) [Epi f] {U : Cut Y} (hu : Rational U) :
    (d.spec U).pull (d.redMap f) = d.spec (pullCut f U) := by
  rw [spec, spec, π_pull_redMap, hu.sat_pull]

theorem spec_push_mono (f : X ⟶ Y) [Mono f] (h : Saturated (imageSubobject f))
    (hs : Rational S) :
    (d.spec S).push (d.redMap f) = d.spec (pushCut f S) := by
  rw [spec, spec, π_push_redMap, hs.sat_push_mono f h]

theorem size_spec [Bundle X] (hs : Rational S) :
    size (d.spec S) = size S * d.cost := by
  rw [spec, size_push_π_sat _ hs.saturated, hs.mass_sat]

theorem dirDist_spec_le [Bundle X] (hs : Rational S) (ht : Rational T) :
    dirDist (d.spec S) (d.spec T) ≤ dirDist S T * d.cost := by
  rw [dirDist_eq_size_sup_sub, dirDist_eq_size_sup_sub, sub_mul, d.size_spec ht,
      ← d.size_spec (hs.sup ht)]
  exact sub_le_sub (size_mono (d.sup_spec_le hs ht)) le_rfl

theorem dist_spec_le [Bundle X] (hs : Rational S) (ht : Rational T) :
    dist (d.spec S) (d.spec T) ≤ d.cost * dist S T := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add, mul_comm, add_mul]
  exact add_le_add (d.dirDist_spec_le hs ht) (d.dirDist_spec_le ht hs)

theorem spec_liftCut {U : Subobject X} (hu : Saturated U) :
    d.spec (liftCut U) = U.push (d.π X) := by
  rw [spec, hu.sat_liftCut]

theorem band_pull [Bundle X] (S : Subobject X) :
    (S.push ((d+e).π X)).pull (band d e X) =
        (S.pull (d.tr X)).push (e.π _) := by
  apply pull_injective (e.π _)
  rw [← pull_comp, π_band, pull_comp, pull_push, kernel_π, pull_push, kernel_π]
  have key : (d+e).down X = (e.down _).push (d.tr X) := by
    rw [add_down, down, onSub_image, image_comp]
    rfl
  rw [key, sup_comm, pull_sup_push, sup_comm]

theorem band_spec [Bundle X] (hs : Rational S) :
    ((d+e).spec S).pull (band d e X) = e.spec (pullCut (d.tr X) S) := by
  rw [spec, spec, band_pull, hs.sat_pull]

end Depth

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
