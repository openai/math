module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut

/-!
# Degree gaps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped ZeroObject

universe u
variable {A : Arith.{u}} {X Y Z : A.C}

/-- Directed degree gap, intended when the first generic cut is contained
in the second. It's the torsion length of the first modulo intersection. -/
def dgap (S T : Subobject X) : ℝ := subdeg (S ⊔ T) - subdeg T

/-- `S ≤ T` up to torsion of length at most `r`. -/
structure GapLE (S T : Subobject X) (r : ℝ) : Prop where
  lift : liftCut S ≤ liftCut T
  le : dgap S T ≤ r

variable {S T U S' T' : Subobject X} {r s : ℝ}

theorem dgap_eq (S T : Subobject X) :
    dgap S T = subdeg S - subdeg (S ⊓ T) :=
  sub_eq_sub_iff_add_eq_add.mpr (subdeg_modular S T)

theorem dgap_zero (h : S ≤ T) : dgap S T = 0 := by simp [dgap, sup_eq_right.mpr h]

@[simp] theorem dgap_self (S : Subobject X) : dgap S S = 0 := dgap_zero le_rfl

theorem dgap_of_le (h : S ≤ T) :
    dgap T S = subdeg T - subdeg S := by simp [dgap, sup_eq_left.mpr h]

theorem subdeg_sub (S T : Subobject X) :
    subdeg S - subdeg T = dgap S T - dgap T S := by
  simp [dgap_eq, inf_comm]

theorem dgap_nonneg (h : liftCut S ≤ liftCut T) : 0 ≤ dgap S T :=
  sub_nonneg.mpr (subdeg_le le_sup_right (by rw [liftCut_sup, sup_eq_right.mpr h]))

theorem subdeg_sub_le (h : liftCut T ≤ liftCut S) :
    subdeg S - subdeg T ≤ dgap S T := by
  rw [subdeg_sub]; exact sub_le_self _ (dgap_nonneg h)

theorem dgap_nonpos_iff (h : liftCut S ≤ liftCut T) :
    dgap S T ≤ 0 ↔ S ≤ T := by
  refine ⟨fun hd => sup_eq_right.mp (eq_of_subdeg_le le_sup_right ?_ (sub_nonpos.mp hd)).symm,
      fun hd => (dgap_zero hd).le⟩
  rw [liftCut_sup, sup_eq_right.mpr h]

theorem dgap_mono (h : liftCut S ≤ liftCut T) (hs : S' ≤ S) (ht : T ≤ T') :
    dgap S' T' ≤ dgap S T := by
  calc
    _ ≤ dgap S' T := by
      rw [dgap_eq, dgap_eq]
      refine sub_le_sub_left (subdeg_le (inf_le_inf_left _ ht) ?_) _
      have h₀ := (liftCut_mono hs).trans h
      rw [liftCut_inf, liftCut_inf, inf_eq_left.mpr h₀,
          inf_eq_left.mpr (h₀.trans (liftCut_mono ht))]
    _ ≤ _ := sub_le_sub_right (subdeg_le (sup_le_sup_right hs _) (by
      rw [liftCut_sup, liftCut_sup, sup_eq_right.mpr h,
          sup_eq_right.mpr ((liftCut_mono hs).trans h)])) _

@[simp] theorem dgap_sup (S T : Subobject X) : dgap (S ⊔ T) T = dgap S T := by simp [dgap]
@[simp] theorem dgap_inf (S T : Subobject X) : dgap S (S ⊓ T) = dgap S T := by simp [dgap_eq]

theorem dgap_triangle (h : liftCut S ≤ liftCut T) (h' : liftCut T ≤ liftCut U) :
    dgap S U ≤ dgap S T + dgap T U := by
  calc
    _ ≤ dgap (S ⊔ T) U := dgap_mono (by rw [liftCut_sup, sup_eq_right.mpr h]; exact h')
      le_sup_left le_rfl
    _ = dgap S (T ⊔ U) + dgap T U := by simp [dgap, sup_assoc]
    _ ≤ _ := add_le_add_left (dgap_mono h le_rfl le_sup_left) _

theorem dgap_push (f : X ⟶ Y) (S : Subobject X) (T : Subobject Y) :
    dgap (S.push f) T = dgap S (T.pull f) :=
  (sub_eq_sub_iff_add_eq_add.mpr (subdeg_exchange f S T)).trans (dgap_eq ..).symm

theorem dgap_push_mono (f : X ⟶ Y) [Mono f] (S T : Subobject X) :
    dgap (S.push f) (T.push f) = dgap S T := by
  rw [dgap_push, Subobject.pull_push_of_mono]

theorem dgap_pull_epi (f : Y ⟶ X) [Epi f] (S T : Subobject X) :
    dgap (S.pull f) (T.pull f) = dgap S T := by
  rw [← dgap_push, Subobject.push_pull_of_epi]

theorem dgap_le (h : liftCut S ≤ liftCut T) : GapLE S T (dgap S T) := ⟨h,le_rfl⟩

theorem gapLE_iff (h : liftCut S ≤ liftCut T) : GapLE S T r ↔ dgap S T ≤ r :=
  ⟨GapLE.le, GapLE.mk h⟩

theorem gapLE_def : GapLE S T r ↔ liftCut S ≤ liftCut T ∧ dgap S T ≤ r :=
  ⟨fun h => ⟨h.lift,h.le⟩, fun ⟨h₁,h₂⟩ => ⟨h₁,h₂⟩⟩

theorem gapLE_push_iff (f : X ⟶ Y) {T : Subobject Y} :
    GapLE (S.push f) T r ↔ GapLE S (T.pull f) r := by
  rw [gapLE_def, gapLE_def, dgap_push, liftCut_push, liftCut_pull, pushCut_le_iff]

@[simp] theorem gapLE_zero_iff : GapLE S T 0 ↔ S ≤ T :=
  ⟨fun h => (dgap_nonpos_iff h.lift).1 h.le,
    fun h => ⟨liftCut_mono h,(dgap_zero h).le⟩⟩

namespace GapLE

theorem of_le (h : S ≤ T) : GapLE S T 0 := gapLE_zero_iff.2 h
theorem refl (S : Subobject X) : GapLE S S 0 := of_le le_rfl

theorem mono (h : GapLE S T r) (hs : S' ≤ S) (ht : T ≤ T') : GapLE S' T' r :=
  ⟨(liftCut_mono hs).trans (h.lift.trans (liftCut_mono ht)),
    (dgap_mono h.lift hs ht).trans h.le⟩

theorem weaken (h : GapLE S T r) (hs : r ≤ s) : GapLE S T s := ⟨h.lift,h.le.trans hs⟩

theorem trans (h : GapLE S T r) (h' : GapLE T U s) : GapLE S U (r+s) :=
  ⟨h.lift.trans h'.lift, (dgap_triangle h.lift h'.lift).trans (add_le_add h.le h'.le)⟩

theorem nonneg (h : GapLE S T r) : 0 ≤ r := (dgap_nonneg h.lift).trans h.le

theorem sup_right (h : GapLE S T r) (U : Subobject X) :
    GapLE (S ⊔ U) (T ⊔ U) r := by
  have h' := h.mono le_rfl (le_sup_left (b := U))
  refine ⟨?_, ?_⟩
  · rw [liftCut_sup, liftCut_sup]; exact sup_le_sup_right h.lift _
  · unfold dgap
    rw [sup_assoc, sup_of_le_right le_sup_right]
    exact h'.le

theorem inf_right (h : GapLE S T r) (U : Subobject X) :
    GapLE (S ⊓ U) (T ⊓ U) r := by
  have h' := (h.mono (inf_le_left (b := U)) le_rfl).le
  refine ⟨?_, ?_⟩
  · rw [liftCut_inf, liftCut_inf]; exact inf_le_inf_right _ h.lift
  · rw [dgap_eq] at h' ⊢
    rw [inf_comm T U, ← inf_assoc, inf_eq_left.mpr inf_le_right]
    exact h'

theorem sup_left (h : GapLE S T r) (U : Subobject X) :
    GapLE (U ⊔ S) (U ⊔ T) r := sup_comm S U ▸ sup_comm T U ▸ h.sup_right U

theorem inf_left (h : GapLE S T r) (U : Subobject X) :
    GapLE (U ⊓ S) (U ⊓ T) r := inf_comm S U ▸ inf_comm T U ▸ h.inf_right U

theorem sup (h : GapLE S T r) (h' : GapLE S' T' s) :
    GapLE (S ⊔ S') (T ⊔ T') (r+s) :=
  (h.sup_right _).trans (h'.sup_left _)

theorem inf (h : GapLE S T r) (h' : GapLE S' T' s) :
    GapLE (S ⊓ S') (T ⊓ T') (r+s) :=
  (h.inf_right _).trans (h'.inf_left _)

theorem push (h : GapLE S T r) (f : X ⟶ Y) :
    GapLE (S.push f) (T.push f) r :=
  (gapLE_push_iff f).mpr (h.mono le_rfl (Subobject.push_le_iff_le_pull.mp le_rfl))

theorem pull (h : GapLE S T r) (f : Y ⟶ X) :
    GapLE (S.pull f) (T.pull f) r :=
  (gapLE_push_iff f).mp (h.mono (Subobject.push_le_iff_le_pull.mpr le_rfl) le_rfl)

end GapLE

theorem le_of_gapLE_eps (h : ∀ ε > 0, GapLE S T ε) : S ≤ T :=
  (dgap_nonpos_iff (h _ one_pos).lift).mp
  (le_of_forall_pos_le_add (fun ε hε => by simpa only [zero_add] using (h ε hε).le))

theorem gapLE_of_forall_pos (h : ∀ ε > 0, GapLE S T (r+ε)) : GapLE S T r :=
  ⟨(h _ one_pos).lift, le_of_forall_pos_le_add fun ε hε => (h ε hε).le⟩

theorem gapLE_push_mono_iff (f : X ⟶ Y) [Mono f] :
    GapLE (S.push f) (T.push f) r ↔ GapLE S T r := by
  rw [gapLE_push_iff, Subobject.pull_push_of_mono]

theorem gapLE_pull_epi_iff (f : Y ⟶ X) [Epi f] :
    GapLE (S.pull f) (T.pull f) r ↔ GapLE S T r := by
  rw [← gapLE_push_iff, Subobject.push_pull_of_epi]

theorem dgap_push_le (f : X ⟶ Y) (h : liftCut S ≤ liftCut T) :
    dgap (S.push f) (T.push f) ≤ dgap S T := ((dgap_le h).push f).le

theorem dgap_pull_le (f : Y ⟶ X) (h : liftCut S ≤ liftCut T) :
    dgap (S.pull f) (T.pull f) ≤ dgap S T := ((dgap_le h).pull f).le

theorem dgap_bot_right (S : Subobject X) : dgap S ⊥ = subdeg S := by simp [dgap]

theorem dgap_proj (S T : Subobject X) :
    subdeg (S.push T.proj) = dgap S T := by
  rw [← dgap_bot_right, dgap_push, Subobject.pull_proj_bot]

theorem dgap_proj_sup (S T U : Subobject X) :
    dgap (S.push U.proj) (T.push U.proj) = dgap S (T ⊔ U) := by
  rw [dgap_push,Subobject.pull_push, ← Subobject.pull_bot,
      Subobject.pull_proj_bot,sup_comm U T]

theorem dgap_eq_dirDist [Torsion X] (S T : Subobject X) :
    dgap S T = dirDist S T := (dirDist_eq_size_sup_sub S T).symm

/-- Two-sided approximation in degree, implying equal generic cut. -/
structure DNear (S T : Subobject X) (r : ℝ) : Prop where
  fwd : GapLE S T r
  bwd : GapLE T S r

namespace DNear

theorem refl (S : Subobject X) : DNear S S 0 := ⟨.refl S,.refl S⟩
theorem symm (h : DNear S T r) : DNear T S r := ⟨h.bwd,h.fwd⟩

theorem trans (h : DNear S T r) (h' : DNear T U s) : DNear S U (r+s) :=
  ⟨h.fwd.trans h'.fwd,add_comm s r ▸ h'.bwd.trans h.bwd⟩

theorem lift (h : DNear S T r) : liftCut S = liftCut T := le_antisymm h.fwd.lift h.bwd.lift
theorem nonneg (h : DNear S T r) : 0 ≤ r := h.fwd.nonneg

theorem weaken (h : DNear S T r) (hs : r ≤ s) : DNear S T s :=
  ⟨h.fwd.weaken hs,h.bwd.weaken hs⟩

theorem subdeg_sub_le (h : DNear S T r) : subdeg S - subdeg T ≤ r :=
  (H.subdeg_sub_le h.bwd.lift).trans h.fwd.le

theorem abs_subdeg_sub_le (h : DNear S T r) : |subdeg S - subdeg T| ≤ r :=
  abs_sub_le_iff.mpr ⟨h.subdeg_sub_le,h.symm.subdeg_sub_le⟩

theorem push (h : DNear S T r) (f : X ⟶ Y) :
    DNear (S.push f) (T.push f) r := ⟨h.fwd.push f,h.bwd.push f⟩

theorem pull (h : DNear S T r) (f : Y ⟶ X) :
    DNear (S.pull f) (T.pull f) r := ⟨h.fwd.pull f,h.bwd.pull f⟩

theorem inf (h : DNear S T r) (h' : DNear S' T' s) :
    DNear (S ⊓ S') (T ⊓ T') (r+s) := ⟨h.fwd.inf h'.fwd,h.bwd.inf h'.bwd⟩

theorem inf_right (h : DNear S T r) (U : Subobject X) :
    DNear (S ⊓ U) (T ⊓ U) r := ⟨h.fwd.inf_right _,h.bwd.inf_right _⟩

theorem inf_left (h : DNear S T r) (U : Subobject X) :
    DNear (U ⊓ S) (U ⊓ T) r := ⟨h.fwd.inf_left _,h.bwd.inf_left _⟩

end DNear

namespace Torsion
variable [Torsion X] [Torsion Y]

theorem dirDist_push (f : X ⟶ Y) (S : Subobject X) (T : Subobject Y) :
    dirDist (S.push f) T = dirDist S (T.pull f) := by
  rw [← dgap_eq_dirDist, ← dgap_eq_dirDist, dgap_push]

theorem dirDist_push_le (f : X ⟶ Y) (S T : Subobject X) :
    dirDist (S.push f) (T.push f) ≤ dirDist S T := by
  rw [dirDist_push, Subobject.pull_push]
  exact dirDist_mono le_rfl le_sup_right

theorem dirDist_pull_le (f : X ⟶ Y) (S T : Subobject Y) :
    dirDist (S.pull f) (T.pull f) ≤ dirDist S T := by
  rw [← dirDist_push, Subobject.push_pull]
  exact dirDist_mono inf_le_right le_rfl

theorem dirDist_push_mono (f : X ⟶ Y) [Mono f] (S T : Subobject X) :
    dirDist (S.push f) (T.push f) = dirDist S T := by
  rw [← dgap_eq_dirDist, ← dgap_eq_dirDist, dgap_push_mono]

theorem dist_push_le (f : X ⟶ Y) (S T : Subobject X) :
    dist (S.push f) (T.push f) ≤ dist S T := by
  rw [dist_eq_dirDist_add,dist_eq_dirDist_add S T]
  exact add_le_add (dirDist_push_le ..) (dirDist_push_le ..)

theorem dirDist_pull_epi (f : X ⟶ Y) [Epi f] (S T : Subobject Y) :
    dirDist (S.pull f) (T.pull f) = dirDist S T := by
  rw [← dgap_eq_dirDist, ← dgap_eq_dirDist, dgap_pull_epi]

theorem dist_pull_le (f : X ⟶ Y) (S T : Subobject Y) :
    dist (S.pull f) (T.pull f) ≤ dist S T := by
  rw [dist_eq_dirDist_add,dist_eq_dirDist_add S T]
  exact add_le_add (dirDist_pull_le ..) (dirDist_pull_le ..)

theorem lipschitz_push (f : X ⟶ Y) : LipschitzWith 1 (Subobject.push f) :=
  .of_dist_le_mul fun S T => by simpa using dist_push_le f S T

theorem continuous_push (f : X ⟶ Y) : Continuous (Subobject.push f) :=
  (lipschitz_push f).continuous

theorem isometry_push (f : X ⟶ Y) [Mono f] : Isometry (Subobject.push f) :=
  .of_dist_eq fun S T => by rw [dist_eq_dirDist_add, dirDist_push_mono,
    dirDist_push_mono, ← dist_eq_dirDist_add]

theorem lipschitz_pull (f : X ⟶ Y) : LipschitzWith 1 (Subobject.pull f) :=
  .of_dist_le_mul fun S T => by simpa using dist_pull_le f S T

theorem continuous_pull (f : X ⟶ Y) : Continuous (Subobject.pull f) :=
  (lipschitz_pull f).continuous

theorem isometry_pull (f : X ⟶ Y) [Epi f] : Isometry (Subobject.pull f) :=
  .of_dist_eq fun S T => by rw [dist_eq_dirDist_add, dirDist_pull_epi,
    dirDist_pull_epi, ← dist_eq_dirDist_add]

end Torsion

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
