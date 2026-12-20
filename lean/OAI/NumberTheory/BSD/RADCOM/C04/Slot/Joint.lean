module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Tail
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.LawMap
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.MapTotal
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Wt

/-!
# Joint slot targets, eval and restriction identities

Raw-diagrammatic (no rank/length conditions).
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr

variable {C D : Sheet} {ι : Type*} [Finite ι]

namespace Stack

variable (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}

theorem epi_lift_iff (hf : ∀ i, f i :ₒ X ⟶ s.part i) :
    (s.lift X f).Epi ↔
      ∀ y : ι → C.El, (∀ i, y i ∈ (s.part i).full) → ∃ x ∈ X.full, ∀ i, f i x = y i := by
  constructor
  · intro h y hy
    obtain ⟨x,hx,e⟩ := h.surj (s.pack_mem y)
    exact ⟨x,hx,fun i ↦ by rw [← s.pr_lift_apply hf, e, pr_pack, Ob.id_apply (hy i)]⟩
  · intro h
    apply epi_iff.mpr
    intro y hy
    obtain ⟨x,hx,e⟩ := h (fun i ↦ s.pr i y) fun i ↦ (s.pr_on i).apply_mem y
    exact ⟨x,hx,s.el_ext ((s.lift_on X f).apply_mem x) hy fun i ↦ by rw [pr_lift_apply s hf, e]⟩

theorem ker_lift_iff (hf : ∀ i, f i :ₒ X ⟶ s.part i) {U : C.Cut} :
    U ≤ (s.lift X f).ker ↔ U ≤ X.full ∧ ∀ i, U ≤ (f i).ker := by
  constructor
  · intro h
    refine ⟨h.trans (ker_le_full _), fun i ↦ ?_⟩
    rw [← s.pr_lift hf i]
    exact h.trans (ker_le_ker_comp ..)
  · rintro ⟨h,h'⟩ x hx
    refine mem_ker.mpr ⟨h hx, ?_⟩
    apply s.el_ext ((s.lift_on X f).apply_mem x) (s.total.full.zero_mem)
    intro i
    rw [map_zero, s.pr_lift_apply hf]
    exact (mem_ker.mp (h' i hx)).2

theorem epi_arr_lift_iff (φ : C.Map D) [φ.Total] (hf : ∀ i, f i :ₒ X ⟶ s.part i) :
    (φ.arr (s.lift X f)).Epi ↔
      ∀ y : ι → D.El, (∀ i, y i ∈ (φ.ob (s.part i)).full) →
        ∃ x ∈ (φ.ob X).full, ∀ i, φ.arr (f i) x = y i := by
  rw [φ.arr_liftT s hf]
  exact epi_lift_iff _ (fun i ↦ φ.arr_on (hf i))

theorem ker_arr_lift_iff (φ : C.Map D) [φ.Total] (hf : ∀ i, f i :ₒ X ⟶ s.part i) {U : D.Cut} :
    U ≤ (φ.arr (s.lift X f)).ker ↔ U ≤ (φ.ob X).full ∧ ∀ i, U ≤ (φ.arr (f i)).ker := by
  rw [φ.arr_liftT s hf]
  exact ker_lift_iff _ (fun i ↦ φ.arr_on (hf i))

end Stack

namespace Table

/-- Slot stack radial diagram. -/
@[expose] def slotsRadial (F : C.RF) (A : ι → Box) : C.Radial where
  obj w := (F.slots A w).total
  arr e := (F.slots A e.src).diag (F.slots A e.tgt) (fun i ↦ (F.slot (A i)).arr e)

@[wt] theorem valid_slotsRadial (F : C.RF) (A : ι → Box) : (F.slotsRadial A).Valid :=
  fun _ ↦ Stack.diag_on ..

@[simp, wt] theorem obj_slotsRadial (F : C.RF) (A : ι → Box) (w) :
    (F.slotsRadial A).obj w = (F.slots A w).total := rfl

theorem rad_slotsRadial (F : C.RF) (A : ι → Box) (p) (u v) :
    (F.slotsRadial A).rad p u v =
      (F.slots A u).diag (F.slots A v) (fun i ↦ (F.slot (A i)).rad p u v) := rfl

attribute [wt] slots_part

variable {F : C.RF} {P : GoodSet}

namespace Valid

variable (h : F.Valid)
include h

theorem pr_joint (A : ι → Box) (w) (i : ι) :
    (F.slots A w).pr i ⊚ F.joint A w = F.eval (A i) w :=
  Stack.pr_lift _ (fun _ ↦ h.eval _ _) _

theorem pr_jointRes (B : Box) (A : ι → Box) (w) (i : ι) :
    (F.slots A w).pr i ⊚ F.jointRes B A w = F.res B (A i) w :=
  Stack.pr_lift _ (fun _ ↦ h.res ..) _

theorem epi_arr_joint_iff (φ : C.Map D) [φ.Total] (A : ι → Box) (w) :
    (φ.arr (F.joint A w)).Epi ↔
      ∀ y : ι → D.El, (∀ i, y i ∈ (φ.ob (F.S (A i) w)).full) →
        ∃ x ∈ (φ.ob (F.T w)).full, ∀ i, φ.arr (F.eval (A i) w) x = y i :=
  (F.slots A w).epi_arr_lift_iff φ (fun _ ↦ h.eval ..)

theorem epi_arr_joint_sub (φ : C.Map D) [φ.Total] {κ : Type*} [Finite κ]
    {A : ι → Box} {w} (he : (φ.arr (F.joint A w)).Epi)
    (j : κ → ι) (inj : Function.Injective j) :
    (φ.arr (F.joint (fun k ↦ A (j k)) w)).Epi := by
  classical
  rw [h.epi_arr_joint_iff] at he ⊢
  intro y hy
  obtain ⟨x,hx,e⟩ := he (Function.extend j y (fun _ ↦ 0)) (by
    intro i
    by_cases hi : ∃ k, j k = i
    · obtain ⟨k,rfl⟩ := hi
      rw [inj.extend_apply]
      exact hy k
    · rw [Function.extend_apply' _ _ _ hi]
      exact Cut.zero_mem _)
  exact ⟨x,hx,fun k ↦ (e (j k)).trans (inj.extend_apply ..)⟩

theorem epi_arr_eval (φ : C.Map D) [φ.Total] {A : ι → Box} {w}
    (he : (φ.arr (F.joint A w)).Epi) (i : ι) :
    (φ.arr (F.eval (A i) w)).Epi := by
  rwₒ [← h.pr_joint A w i, φ.arr_comp]
  exact (((F.slots A w).map φ).epi_pr i).comp he (by wt)

theorem ker_arr_joint_iff (φ : C.Map D) [φ.Total] (A : ι → Box) (w) (U : D.Cut) :
    U ≤ (φ.arr (F.joint A w)).ker ↔
      U ≤ (φ.ob (F.T w)).full ∧ ∀ i, U ≤ (φ.arr (F.eval (A i) w)).ker :=
  (F.slots A w).ker_arr_lift_iff φ (fun _ ↦ h.eval ..)

theorem ker_arr_jointRes_iff (φ : C.Map D) [φ.Total] (B : Box) (A : ι → Box) (w) (U : D.Cut) :
    U ≤ (φ.arr (F.jointRes B A w)).ker ↔
      U ≤ (φ.ob (F.S B w)).full ∧ ∀ i, U ≤ (φ.arr (F.res B (A i) w)).ker :=
  (F.slots A w).ker_arr_lift_iff φ (fun _ ↦ h.res ..)

theorem slots_isoRad (φ : C.Map D) [φ.Total] (A : ι → Box) (p : Nat.Primes)
    (hp : ∀ i, (φ.table (F.slot (A i))).IsoRad p) :
    (φ.table (F.slotsRadial A)).IsoRad p := by
  intro u v huv
  rwₒ [rad_table, rad_slotsRadial, φ.arr_diagT]
  exact Stack.iso_diag _ _ (by wt) (fun i ↦ hp i huv)

end Valid

namespace RFLaws
variable (h : F.RFLaws P)
include h

theorem joint_hom (A : ι → Box) :
    F.tape.IsHom (F.slotsRadial A) (F.joint A) := by
  refine isHom_radial (by wt) ?_
  intro p u v
  unfold joint
  rwₒ [Stack.lift_comp _ (h.tape_laws.valid.rad ..), rad_slotsRadial, Stack.diag_lift]
  exact congrArg _ (funext fun i ↦ (h.eval_hom (A i)).rad p u v)

theorem jointRes_hom (B : Box) (A : ι → Box) :
    (F.slot B).IsHom (F.slotsRadial A) (F.jointRes B A) := by
  refine isHom_radial (by wt) ?_
  intro p u v
  unfold jointRes
  rwₒ [Stack.lift_comp _ ((h.slot_laws B).valid.rad ..), rad_slotsRadial, Stack.diag_lift]
  exact congrArg _ (funext fun i ↦ (h.res_hom B (A i)).rad p u v)

theorem jointRes_eval {B : Box} {A : ι → Box} (ha : ∀ i, A i ≤ B) (w) :
    F.jointRes B A w ⊚ F.eval B w = F.joint A w := by
  unfold jointRes joint
  rw [Stack.lift_comp _ (h.valid.eval ..)]
  exact congrArg _ (funext fun i ↦ h.res_eval (ha i) w)

end RFLaws

end Table
end OAI.NumberTheory.BSD.RADCOM.Sheet
