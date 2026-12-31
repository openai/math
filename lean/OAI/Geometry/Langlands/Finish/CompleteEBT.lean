module

public import OAI.NumberTheory.Langlands.EBT.Extended
public import OAI.Geometry.Langlands.Finish

/-! The d₁ completion is an EBT. -/

@[expose] public section
noncomputable section

open scoped ENNReal
namespace OAI.Geometry.Langlands.Finish

open NumberTheory.Langlands

open EBT
variable {X : Type*} [Lattice X] [EMetricSpace X] [EBT X]

instance {X : Type*} [Lattice X] [EMetricSpace X] [EBT X] : Max (Finish X) := ⟨map₂ (· ⊔ ·)⟩
instance {X : Type*} [Lattice X] [EMetricSpace X] [EBT X] : Min (Finish X) := ⟨map₂ (· ⊓ ·)⟩

@[simp] theorem sup_mk (x y : X) : mk x ⊔ mk y = mk (x ⊔ y) :=
  map₂_mk uniform_sup _ _

@[simp] theorem inf_mk (x y : X) : mk x ⊓ mk y = mk (x ⊓ y) :=
  map₂_mk uniform_inf _ _

section
variable {Y : Type*} [TopologicalSpace Y] {f g : Y → Finish X}

@[local fun_prop] theorem sup_cont (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ f x ⊔ g x) := continuous_map₂ _ hf hg

@[local fun_prop] theorem inf_cont (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ f x ⊓ g x) := continuous_map₂ _ hf hg

instance : Lattice (Finish X) := Lattice.mk'
  (by
    intro a b
    refine ind₂ a b (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    simp [sup_comm])
  (by
    intro a b c
    refine ind₃ a b c (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    simp [sup_assoc])
  (by
    intro a b
    refine ind₂ a b (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    simp [inf_comm])
  (by
    intro a b c
    refine ind₃ a b c (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    simp [inf_assoc])
  (by
    intro a b
    refine ind₂ a b (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    simp)
  (by
    intro a b
    refine ind₂ a b (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    simp)

instance : TopologicalLattice (Finish X) where
  continuous_inf := inf_cont continuous_fst continuous_snd
  continuous_sup := sup_cont continuous_fst continuous_snd

end

@[simp] theorem mk_le (x y : X) : mk x ≤ mk y ↔ x ≤ y := by
  rw [← inf_eq_left, inf_mk, isometry_mk.injective.eq_iff, inf_eq_left]

@[elab_as_elim]
theorem ind_le {p : Finish X → Finish X → Prop} {x y : Finish X} (le : x ≤ y)
    (cl : IsClosed {x : Finish X × Finish X | p x.1 x.2})
    (mk : ∀ x y, x ≤ y → p (mk x) (mk y)) : p x y := by
  rw [← inf_eq_left.mpr le]
  refine ind₂ x y ?_ ?_
  · exact cl.preimage ((continuous_fst.inf continuous_snd).prodMk continuous_snd)
  · simp_rw [inf_mk]
    exact fun _ _ ↦ mk _ _ inf_le_right

namespace Aux

def m (x : Finish X) (t : ℝ) := map (fun x ↦ eshift x t) x

theorem m_mk (x : X) (t : ℝ) : m (mk x) t = mk (eshift x t) :=
  map_mk (isometry_eshift t).uniformContinuous x

def g (x y : Finish X) := edist x (x ⊓ y)

theorem g_mk (x y : X) : g (mk x) (mk y) = egap x y := by
  simp [g, egap_eq_edist]

@[local fun_prop] theorem m_cont {Y : Type*} [TopologicalSpace Y] {f : Y → Finish X}
    (hf : Continuous f) (t : ℝ) : Continuous (fun x ↦ m (f x) t) :=
  (continuous_map _).comp hf

@[local fun_prop] theorem g_cont {Y : Type*} [TopologicalSpace Y] {f f' : Y → Finish X}
    (hf : Continuous f) (hf' : Continuous f') : Continuous (fun x ↦ g (f x) (f' x)) :=
  hf.edist (hf.inf hf')

instance : EBT (Finish X) where
  egap := g
  mass := mass X
  eshift := m
  egap_zero := by simp [g, eq_comm (b := _ ⊓ _)]
  egap_inf x y := by simp [g]
  egap_sup x y := by
    refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    simp [g_mk]
  egap_triangle x y z := by
    refine ind₃ x y z (isClosed_le (by fun_prop) (by fun_prop)) ?_
    simp [g_mk, egap_triangle]
  egap_chain {x y z} h k := by
    rw [← inf_eq_left.mpr h, ← sup_eq_right.mpr k]
    refine ind₃ x y z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro _ _ _
    simp only [inf_mk, sup_mk, g_mk]
    exact egap_chain inf_le_right le_sup_left
  edist_eq x y := by
    refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro _ _
    rw [edist_mk, g_mk, g_mk, edist_eq]
  eshift_zero x := by
    refine ind x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    simp [m_mk]
  eshift_add x s t := by
    refine ind x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    simp [m_mk]
  egap_eshift x y t := by
    refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    simp [m_mk, g_mk]
  egap_orbit x t := by
    refine ind x (isClosed_eq (by fun_prop) continuous_const) ?_
    simp [m_mk, g_mk, egap_orbit]

end Aux

instance : OrderClosedTopology (Finish X) := orderClosed _

@[simp] theorem mass_finish : mass (Finish X) = mass X := rfl

@[simp] theorem egap_mk (x y : X) : egap (mk x) (mk y) = egap x y :=
  Aux.g_mk x y

@[simp] theorem eshift_mk (x : X) (t : ℝ) : eshift (mk x) t = mk (eshift x t) :=
  Aux.m_mk x t

end OAI.Geometry.Langlands.Finish
