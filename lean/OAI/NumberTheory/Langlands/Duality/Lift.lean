module

public import OAI.NumberTheory.Langlands.Duality.System
public import OAI.NumberTheory.Langlands.FRep.SelmerMap
import OAI.GroupTheory.Langlands.GC.GMod.LowMap

/-!
# Integral reductions and rational comparison for degree-one cohomology
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open GroupTheory.Langlands.GC (GMod)
open Function

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section

variable (A : GMod G)

/-- Class of a continuous cocycle. -/
def classOne : cocEq.sol A →+ A.H 1 :=
  (A.cx.π 1).comp (cycleEquiv A).symm.toAddMonoidHom

theorem classOne_surj : Surjective (classOne A) :=
  (A.cx.π_surjective 1).comp (cycleEquiv A).symm.surjective

theorem classOne_cycle (x : A.cx.cycles 1) :
    classOne A (cycleEquiv A x) = A.cx.cls x.val := by
  rw [A.cx.cls_val, classOne]
  simp

theorem classOne_zero (z) :
    classOne A z = 0 ↔ ∃ a, ∀ g, A.ρ g a - a = z.val g := by
  obtain ⟨x,rfl⟩ := (cycleEquiv A).surjective z
  rw [classOne_cycle]
  exact A.cls1_eq_zero x.prop

variable {A}

theorem classOne_map {B} (h : GMod.Hom A B)
    (x : cocEq.sol A) (y : cocEq.sol B)
    (eq : ∀ g, h.f (x.val g) = y.val g) :
    h.H 1 (classOne A x) = classOne B y := by
  obtain ⟨x,rfl⟩ := (cycleEquiv A).surjective x
  rw [classOne_cycle]
  change h.map.h 1 _ = _
  rw [h.map.h_cls x.prop]
  let y' := cycleEquiv B ⟨_, h.map.cycle x.prop⟩
  have e : y' = y := Subtype.ext (funext eq)
  rw [← e]
  unfold y'
  rw [classOne_cycle]

theorem classOne_res
    {J : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    (r : J →ₜ* G) (x : cocEq.sol A) (y : cocEq.sol (A.res r))
    (eq : ∀ g, x.val (r g) = y.val g) :
    A.resH r 1 (classOne A x) = classOne _ y := by
  obtain ⟨x,rfl⟩ := (cycleEquiv A).surjective x
  rw [classOne_cycle]
  change (A.restrict r).h 1 _ = _
  rw [(A.restrict r).h_cls x.prop]
  let y' := cycleEquiv _ ⟨_, (A.restrict r).cycle x.prop⟩
  have e : y' = y := Subtype.ext (funext fun g =>
    (A.eval1_restrict ..).trans (eq g))
  rw [← e]
  unfold y'
  rw [classOne_cycle]

end

variable {X : FRep ℚ_[p] G}

def solOne (hX : X.IsContinuous) : X.Z1 →+ cocEq.sol (QMod hX) :=
  AddMonoidHom.mk' (fun z => ⟨z, (cocEq_QMod ..).mpr ⟨z,rfl⟩⟩) fun _ _ => rfl

theorem classOne_sol_zero (hX : X.IsContinuous) (z) :
    classOne _ (solOne hX z) = 0 ↔ X.mkH1 z = 0 := by
  rw [classOne_zero, FRep.mkH1_eq_zero]
  exact exists_congr fun _ => forall_congr' fun _ => eq_comm

/-- Comparison from FRep H1 to GC. -/
def toOne (hX : X.IsContinuous) : X.H1 →+ (QMod hX).H 1 :=
  X.mkH1.toAddMonoidHom.liftOfSurjective X.mkH1_surjective
    ⟨(classOne _).comp (solOne hX), fun z => (classOne_sol_zero hX z).mpr⟩

theorem toOne_mk (hX : X.IsContinuous) (z) :
    toOne hX (X.mkH1 z) = classOne _ (solOne hX z) := by
  unfold toOne AddMonoidHom.liftOfSurjective
  rw [show X.mkH1 z = X.mkH1.toAddMonoidHom z from rfl]
  rw [AddMonoidHom.liftOfRightInverse_comp_apply]
  rfl

theorem toOne_bijective (hX : X.IsContinuous) : Bijective (toOne hX) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · rintro z
    obtain ⟨z,rfl⟩ := X.mkH1_surjective z
    rw [toOne_mk, classOne_sol_zero]; exact id

  · intro y
    obtain ⟨x,rfl⟩ := classOne_surj _ y
    obtain ⟨z,hz⟩ := (cocEq_QMod ..).mp x.prop
    exact ⟨X.mkH1 z, by rw [toOne_mk, show solOne hX z = x from Subtype.ext hz]⟩

theorem toOne_res (hX : X.IsContinuous)
    {J : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    (r : J →ₜ* G) (x) :
    (QMod hX).resH r 1 (toOne hX x) =
      toOne (hX.comp _ (map_continuous r)) (X.resH1 _ (map_continuous r) x) := by
  obtain ⟨z,rfl⟩ := X.mkH1_surjective x
  rw [FRep.resH1_mkH1, toOne_mk, toOne_mk]
  exact classOne_res r _ _ (fun _ => rfl)

namespace Lat

variable {I : Type} [Finite I] (L : Lat X I)

theorem lift_reduction (fin : ∀ n, Finite ((L.red n).H 1)) :
    ∃ k : ℕ, ∀ n (x : (L.red n).H 1), ∃ y, (L.reduction n).H 1 y = p^k • x := by
  obtain ⟨k,h⟩ := cocEq.lift_after L (fun n => finite_cocEq _ (fin n))
  refine ⟨k, fun n x => ?_⟩
  obtain ⟨x,rfl⟩ := classOne_surj _ x
  obtain ⟨y,hy,e⟩ := h n _ x.prop
  rw [← map_nsmul]
  exact ⟨_,classOne_map (L.reduction n) ⟨y,hy⟩ _ (congrFun e)⟩

open scoped Space in
theorem lift_rational [CompactSpace G]
    (x : (QMod L.cont).H 1) :
    ∃ k : ℕ, ∃ y, L.inclusion.H 1 y = p^k • x := by
  obtain ⟨x,rfl⟩ := classOne_surj _ x
  obtain ⟨k,y,h⟩ := L.scale_into x.prop.1
  let x' := p^k • x
  have hy : y ∈ cocEq.sol L.full :=
    (cocEq.map_sol_iff L.inclusion L.inc_embedding y).mp
      (show L.inc ∘ y ∈ _ from (show L.inc ∘ y = x'.val from funext h).symm ▸ x'.prop)
  exact ⟨k,_,(classOne_map L.inclusion ⟨y,hy⟩ x' h).trans (map_nsmul ..)⟩

theorem full_ext (z : L.full.H 1)
    (hz : ∀ n, (L.reduction n).H 1 z = 0) : z = 0 := by
  obtain ⟨x,rfl⟩ := classOne_surj _ z
  let t (n : ℕ) : Set (Vec p I) :=
    {a | ∀ g, reduce p I n (L.full.ρ g a - a - x.val g) = 0}
  have ne n : (t n).Nonempty := by
    let y := (⟨_,cocEq.map_sol (L.reduction n) x.prop⟩ : cocEq.sol (L.red n))
    obtain ⟨a,h⟩ := (classOne_zero _ y).mp
      ((classOne_map (L.reduction n) x y (fun _ => rfl)).symm.trans (hz n))
    obtain ⟨a,rfl⟩ := reduce_surjective a
    refine ⟨a,fun g => ?_⟩
    rw [map_sub, map_sub, L.reduce_act, sub_eq_zero]
    exact h g
  have mono n : t (n+1) ⊆ t n := fun _ ha g => reduce_of_le (Nat.le_succ _) (ha g)
  have cl n : IsClosed (t n) := by
    rw [show t n = _ from Set.ofPred_forall ..]
    exact isClosed_iInter fun g => isClosed_eq (continuous_reduce.comp
      (((L.full.continuous_act_const g).sub continuous_id).sub continuous_const)) continuous_const
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t mono ne (cl 0).isCompact cl
  rw [classOne_zero]
  refine ⟨a, fun g => sub_eq_zero.mp (ext_reduce fun n => ?_)⟩
  rw [map_zero]
  exact Set.mem_iInter.mp ha n g

end Lat
end OAI.NumberTheory.Langlands.Duality
