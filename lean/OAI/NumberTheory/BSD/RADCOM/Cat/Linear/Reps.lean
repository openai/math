module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.RepsDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.TensorComp
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

/-!
# Extending scalars in ultraproducts

For compatible linearity, scalar representatives induce extension
of scalars in a rank ultraproduct, also pushed along a symmetric
map. Includes that links transport scalar multiples (both for
constant scalars and for representative sequences).
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Filter

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

namespace ScalarReps

variable [∀ i, (C i).Reg] [∀ i, (C i).Linear k]

theorem compatible_const [D.Linear k] (F : (UP U C).Map D) [F.Linear k] :
    (const U k).Compatible F where
  sca l a := .sca l a

variable (R : ScalarReps U k K)

private theorem exists_base :
    ∃ _ : (UP U C).Linear K,
      ∀ {X : ∀ i, (C i).Ob}, UP.Fits U X → ∀ a : K,
        UP.arr U (fun i => (X i).sca (R.rep a i)) = (UP.ob U X).sca a := by
  let f : K → ∀ i, (C i).Center := fun a i => (C i).scalar k (R.rep a i)
  let s : K →+* (UP U C).Center := {
    toFun := fun a => UP.center U C (f a)
    map_one' := by
      rw [← map_one (UP.center U C)]
      exact UP.center_congr (R.one.mono fun i hi => by simp [f, hi])
    map_zero' := by
      rw [← map_zero (UP.center U C)]
      exact UP.center_congr (R.zero.mono fun i hi => by simp [f, hi])
    map_add' a b := by
      rw [← map_add]
      exact UP.center_congr ((R.add a b).mono fun i hi => by simp [f, hi])
    map_mul' a b := by
      rw [← map_mul]
      exact UP.center_congr ((R.mul a b).mono fun i hi => by simp [f, hi])
  }
  exact ⟨Linear.ofScalar s, fun hx a => UP.arr_center hx (f a)⟩

theorem exists_compatible [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
    [∀ i, (C i).ProductLength] [∀ i, (C i).Compatible k]
    [D.Tensor] [D.UnitStable] (F : (UP U C).Map D) [F.Sym] :
    ∃ _ : D.Linear K, D.Compatible K ∧ R.Compatible F := by
  obtain ⟨lin, sca⟩ := R.exists_base (C := C)
  have : (UP U C).Compatible K := by
    refine ⟨fun x y a => ?_⟩
    obtain ⟨X, hx, rfl⟩ := UP.ob_lift x
    obtain ⟨Y, hy, rfl⟩ := UP.ob_lift y
    rw [← UP.ob_mul hx hy, ← sca (hx.mul hy), ← sca hx, ← UP.arr_id hy,
      ← UP.arr_mul (.of_on hx hx (.of_forall fun _ => by wt)) hy.id]
    exact UP.arr_congr (.of_forall fun _ => Sheet.Compatible.tensor ..)
  let := F.pushLinear K
  have := F.linear_push K
  refine ⟨inferInstance, F.compatible_push K, ⟨fun l a => ?_⟩⟩
  refine Map.UPLink.arr_of _ _ (.of_forall fun _ => by wt) ?_
  rw [sca l.fits]
  exact l.toLink.arr_sca a

variable {R}

/-- Compatibility implies the tower relation over constants. -/
theorem Compatible.tower [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
    [∀ i, (C i).ProductLength]
    [D.Tensor] [D.Linear k] [D.Compatible k] [D.Linear K] [D.Compatible K]
    {F : (UP U C).Map D} [F.Sym] [F.Linear k] (h : R.Compatible F) :
    D.Tower k K := by
  refine .of_unit fun a => ?_
  let l : F.UPLink := 1
  change l.tgt.sca _ = l.tgt.sca _
  exact ((h.sca l _).congr ((R.base a).mono fun i hi => by rw [hi])).unique (.sca l a)

-- API to avoid repeating the existential and tower construction.
section
variable {k₀ : Type} [Field k₀] [Countable k₀] [IsAlgClosed k₀] [Algebra k₀ ℂ]

theorem exists_complex_compatible [FreeUl U]
    [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
    [∀ i, (C i).ProductLength]
    [∀ i, (C i).Linear k₀] [∀ i, (C i).Compatible k₀]
    [D.Tensor] [D.UnitStable] [D.Linear k₀] [D.Compatible k₀]
    (F : (UP U C).Map D) [F.Sym] [F.Linear k₀] :
    ∃ (R : ScalarReps U k₀ ℂ) (_ : D.Linear ℂ),
      D.Compatible ℂ ∧ D.Tower k₀ ℂ ∧ R.Compatible F := by
  obtain ⟨R⟩ := exists_complex (U := U) (k := k₀) FreeUl.exists_tendsto
  obtain ⟨lin, hp, h⟩ := R.exists_compatible F
  exact ⟨R, lin, hp, h.tower, h⟩

end
end ScalarReps

open Sheet.Ob Sheet.Arr

theorem Sheet.Map.UPLink.Arr.smul_rep
    [∀ i, (C i).Linear k] [D.Linear K]
    {F : (UP U C).Map D} {R : ScalarReps U k K}
    {l m : F.UPLink} {f g} (h : l.Arr m f g)
    (hc : R.Compatible F) (a : K) :
    l.Arr m (fun i => R.rep a i • f i) (a • g) := by
  have z := (hc.sca m a).comp h
  rw [sca_comp a h.on.tgt] at z
  exact z.congr (h.host.mono fun _ hi => sca_comp _ hi.tgt)

end OAI.NumberTheory.BSD.RADCOM
