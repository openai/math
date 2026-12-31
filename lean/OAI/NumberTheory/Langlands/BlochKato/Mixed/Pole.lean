module

public import OAI.NumberTheory.Langlands.NormalizationAPI
public import OAI.NumberTheory.Langlands.DualityAPI
public import OAI.NumberTheory.Langlands.CrisAPI
import OAI.NumberTheory.Langlands.WD.WDEuler
import OAI.NumberTheory.Langlands.WD.FssBasic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero
import OAI.NumberTheory.Langlands.LocalWeil.Dense
public import OAI.NumberTheory.Langlands.FRep.Invariants
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# WD invariants and Euler poles

Use `D.eulerPart.h0` to count invariants of the WD pair. Identify
this with local `poleDim`; when Frobenius semisimple it counts the
multiplicity of 1.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed

open ArithmeticGeometry.Langlands

open Module FRep

private theorem fixed {k G : Type} [Field k] [Group G]
    (X : FRep k G) (N : Subgroup G) [N.Normal] : (X.fixed N).h0 = X.h0 := by
  let e : (X.fixed N).ρ.invariants ≃ₗ[k] X.ρ.invariants := {
    toFun x := ⟨x.val.val, fun g => congrArg Subtype.val (x.prop g)⟩
    invFun x := ⟨⟨x.val,fun g => x.prop g⟩,fun g => Subtype.ext (x.prop g)⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  rw [h0, h0, homDim_one, homDim_one, e.finrank_eq]

public theorem dense_fix {k G H : Type} [Field k] [TopologicalSpace k] [T2Space k]
    [Group G] [TopologicalSpace G]
    {X : FRep k G} (h : X.IsContinuous)
    {f : H → G} (hf : DenseRange f) (x : X)
    (hx : ∀ a, X.ρ (f a) x = x) (g : G) : X.ρ g x = x := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro L
  rw [map_sub, sub_eq_zero]
  exact hf.induction_on g (isClosed_eq (h x L) continuous_const) (fun a => congrArg L (hx a))

private theorem dense {k G H : Type} [Field k] [TopologicalSpace k] [T2Space k]
    [Group G] [TopologicalSpace G] [Group H]
    {X : FRep k G} (h : X.IsContinuous) (f : H →* G) (hf : DenseRange f) :
    (X.comp f).h0 = X.h0 := by
  have eq : ((X.comp f).ρ.invariants : Submodule k X) = X.ρ.invariants :=
    le_antisymm (fun x hx => dense_fix h hf x hx) (fun _ hx a => hx (f a))
  rw [h0, h0, homDim_one, homDim_one]
  exact congrArg (fun V : Submodule k X => finrank k V) eq


section WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W]
  [WeilDegree W] (D : WD k W)

private theorem euler_inv (x : D.eulerPart)
    (hx : D.eulerPart.ρ (frob W) x = x) :
    x ∈ D.eulerPart.ρ.invariants := by
  intro g
  rw [D.ρ_eulerPart_eq (b := frob W ^ deg g) (by simp)]
  generalize deg g = n
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, map_mul, Module.End.mul_apply, hx, ih]
  | pred n ih =>
    have h : D.eulerPart.ρ (frob W)⁻¹ x = x := by
      calc
        _ = D.eulerPart.ρ (frob W)⁻¹ (D.eulerPart.ρ (frob W) x) := by rw [hx]
        _ = x := by rw [← Module.End.mul_apply, ← map_mul]; simp
    rw [zpow_sub, zpow_one, map_mul, Module.End.mul_apply, h, ih]

public theorem euler_fixed :
    LinearMap.ker (D.eulerPart.ρ (frob W) - LinearMap.id) = D.eulerPart.ρ.invariants := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  exact ⟨euler_inv D x, fun h => h _⟩

public theorem euler_ss (h : D.Fss) : D.eulerPart.Semisimple :=
  (h.semisimple.sub D.kerSub).sub _

private theorem euler_count (h : D.Fss) [DecidableEq k] :
    D.eulerRoots.count 1 = D.eulerPart.h0 := by
  have op : D.eulerPart.OpenKer := (D.openKer.sub D.kerSub).sub _
  have ss := End.isFinitelySemisimple_iff_isSemisimple.mpr
    ((euler_ss D h).ρ_weil op (frob W)⁻¹)
  rw [WD.eulerRoots, roots, charpoly, Polynomial.count_roots,
    ← LinearMap.finrank_maxGenEigenspace_eq, ss.maxGenEigenspace_eq_eigenspace, h0, homDim_one]
  apply congrArg (fun V : Submodule k D.eulerPart => finrank k V)
  ext x
  rw [End.mem_eigenspace_iff, one_smul]
  refine ⟨fun hx => euler_inv D x ?_, fun hx => hx _⟩
  calc
    _ = D.eulerPart.ρ (frob W) (D.eulerPart.ρ (frob W)⁻¹ x) := by rw [hx]
    _ = x := by rw [← Module.End.mul_apply, ← map_mul]; simp

public theorem euler_dim :
    D.eulerPart.h0 = finrank k ↥(D.r.ρ.invariants ⊓ LinearMap.ker D.N) := by
  rw [WD.eulerPart, fixed, h0, homDim_one]
  let e : D.ker.ρ.invariants ≃ₗ[k] ↥(D.r.ρ.invariants ⊓ LinearMap.ker D.N) := {
    toFun x := ⟨x.val.val,fun g => congrArg Subtype.val (x.prop g), x.val.prop⟩
    invFun x := ⟨⟨x.val,x.prop.2⟩,fun g => Subtype.ext (x.prop.1 g)⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  exact e.finrank_eq

public theorem euler_iso {D E : WD k W} (i : D.Iso E) :
    D.eulerPart.h0 = E.eulerPart.h0 := i.eulerPart.h0

end WD

variable [LocalWDData] {p : ℕ} [Fact p.Prime]

public theorem one_count {F : Type} [Field F] [NumberField F]
    {X : FRep (QpBar p) (AbsGal F)} {v} (ss : (X.wd v).Fss) :
    X.oneCount v = (X.wd v).eulerPart.h0 := by
  classical
  unfold oneCount
  exact euler_count _ ss

public theorem pole [PeriodRings] [PeriodRingFacts] [LocalWDCrisAPI] [LocalWDTheory]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep (QpBar p) (AbsGal K)} (h : X.LocalGeometric) :
    X.poleDim = X.localWD.eulerPart.h0 := by
  by_cases hp : (resChar K).val = p
  · obtain ⟨e⟩ := (h.localWDCris _ (isometry_pClosure K p hp)).fixed
    rw [X.poleDim_at hp, h0, homDim_one, ← euler_fixed]
    exact e.finrank_eq
  · have c : (X.fixed (AbsGal.inertia K)).IsContinuous := h.isContinuous.sub _
    rw [X.poleDim_away hp, (h.localWD_eulerPart hp).h0, dense c _ (LocalWeil.denseRange_toGalois K),
      fixed]

end OAI.NumberTheory.Langlands.BlochKato.Mixed
