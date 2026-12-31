module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import OAI.NumberTheory.Langlands.SymmetricPower.Basis
public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Symmetric powers of finite-dimensional representations
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep
open scoped TensorProduct

variable {k : Type} {G : Type*} [Field k] [Group G]
variable (X Y : FRep k G) (n : ℕ)

/-- n'th symmetric power, via Mathlib's tensor-power quotient. -/
@[instance_reducible]
def sym : FRep k G := of (W := Sym[k]^n X) {
  toFun g := SymmetricPower.map (Fin n) (X.ρ g)
  map_one' := by
    rw [map_one]
    exact SymmetricPower.map_id
  map_mul' g h := by
    rw [map_mul]
    exact SymmetricPower.map_comp _ _
}

theorem ρ_sym (g : G) : (X.sym n).ρ g = SymmetricPower.map (Fin n) (X.ρ g) := rfl

@[simp] theorem dim_sym : (X.sym n).dim = X.dim.multichoose n :=
  SymmetricPower.finrank_symmetricPower k X n

theorem comp_sym {H : Type*} [Group H] (f : H →* G) :
    (X.sym n).comp f = (X.comp f).sym n := rfl

variable {X Y}

/-- Apply an intertwiner to each factor. -/
def Hom.sym (f : X.Hom Y) : (X.sym n).Hom (Y.sym n) :=
  ⟨SymmetricPower.map (Fin n) f.toLinearMap, fun g => by
    rw [ρ_sym, ρ_sym, ← SymmetricPower.map_comp, ← SymmetricPower.map_comp]
    exact congrArg (SymmetricPower.map (Fin n)) (f.isIntertwining' g)⟩

def Equiv.sym (e : X.Equiv Y) : (X.sym n).Equiv (Y.sym n) :=
  Representation.Equiv.mk (SymmetricPower.congr (Fin n) e.toLinearEquiv)
    (Hom.sym n e.toIntertwiningMap).isIntertwining'

theorem Iso.sym : X.Iso Y → (X.sym n).Iso (Y.sym n)
  | ⟨e⟩ => ⟨Equiv.sym n e⟩

variable [TopologicalSpace G] [TopologicalSpace k] [IsTopologicalRing k]

theorem IsContinuous.multilinear {ι : Type*} [Finite ι] (h : X.IsContinuous)
    (f : MultilinearMap k (fun _ : ι => X) k) (x : ι → X) :
    Continuous (fun g => f (fun i => X.ρ g (x i))) := by
  classical
  let := Fintype.ofFinite ι
  let b := Module.finBasis k X
  have hc : Continuous fun g =>
      ∑ r : ι → Fin X.dim, (∏ i, b.coord (r i) (X.ρ g (x i))) * f (b ∘ r) :=
    continuous_finsetSum _ fun _ _ =>
      (continuous_finsetProd _ fun _ _ => h _ _).mul continuous_const
  apply hc.congr
  intro g
  have hx : (fun i => X.ρ g (x i)) =
      fun i => ∑ j, b.coord j (X.ρ g (x i)) • b j :=
    funext (fun _ => (b.sum_repr _).symm)
  rw [hx, MultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun r _ => (f.map_smul_univ _ (b ∘ r)).symm

theorem IsContinuous.sym (h : X.IsContinuous) : (X.sym n).IsContinuous := by
  intro x f
  change Sym[k]^n X at x
  change Sym[k]^n X →ₗ[k] k at f
  change Continuous (fun g => f (SymmetricPower.map (Fin n) (X.ρ g) x))
  have hx : x ∈ Submodule.span k (Set.range (SymmetricPower.tprod k)) := by
    rw [SymmetricPower.span_tprod_eq_top]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    simp only [SymmetricPower.map_tprod]
    exact h.multilinear (f.compMultilinearMap (SymmetricPower.tprod k)) v
  | zero =>
    simp only [map_zero]
    exact continuous_const
  | add _ _ _ _ hx hy =>
    simp only [map_add]
    exact hx.add hy
  | smul r _ _ hx =>
    simp only [map_smul, smul_eq_mul]
    exact continuous_const.mul hx

end OAI.NumberTheory.Langlands.FRep
