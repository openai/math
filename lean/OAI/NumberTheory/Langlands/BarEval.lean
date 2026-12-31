module

public import OAI.NumberTheory.Langlands.TensorBase
public import OAI.NumberTheory.Langlands.PeriodMatrix
public import OAI.NumberTheory.Langlands.BdR.Filtration
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Coordinates, evaluation and de Rham filtration
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime]

section

variable {A : Type} [CommRing A] [Algebra ℚ_[p] A] [Algebra (QpBar p) A]
    [IsScalarTower ℚ_[p] (QpBar p) A]

variable (A) in
/-- Evaluation at an embedding. -/
def barEval (σ : Gp p) : QpBar p ⊗[ℚ_[p]] A →ₐ[ℚ_[p]] A :=
  Algebra.TensorProduct.lift
    ((IsScalarTower.toAlgHom ℚ_[p] (QpBar p) A).comp σ.toAlgHom)
    (AlgHom.id ..) (fun _ _ => .all ..)

@[simp] theorem barEval_tmul (σ : Gp p) (x : QpBar p) (y : A) :
    barEval A σ (x ⊗ₜ[ℚ_[p]] y) = algebraMap (QpBar p) A (σ x) * y := rfl

@[simp] theorem barEval_algebraMap (σ : Gp p) (x : QpBar p) :
    barEval A σ (algebraMap (QpBar p) _ x) = algebraMap (QpBar p) A (σ x) :=
  (barEval_tmul σ x 1).trans (mul_one _)

theorem barEval_smul (σ : Gp p) (e : QpBar p) (x : QpBar p ⊗[ℚ_[p]] A) :
    barEval A σ (e • x) = algebraMap (QpBar p) A (σ e) * barEval A σ x := by
  rw [Algebra.smul_def, map_mul, barEval_algebraMap]

theorem mem_baseChange_iff_barEval {P : Submodule ℚ_[p] A}
    (h : ∀ e, ∀ a ∈ P, algebraMap (QpBar p) A e * a ∈ P)
    {x : QpBar p ⊗[ℚ_[p]] A} :
    x ∈ P.baseChange (QpBar p) ↔ ∀ σ, barEval A σ x ∈ P := by
  constructor
  · rintro ⟨y, rfl⟩ σ
    induction y using TensorProduct.inductionOn with
    | add _ _ ih ih' => rw [map_add, map_add]; exact P.add_mem ih ih'
    | tmul _ a => exact h _ _ a.property
  · intro hx
    let S : Submodule (QpBar p) (QpBar p ⊗[ℚ_[p]] A) := {
      carrier := {x | ∀ σ, barEval A σ x ∈ P}
      zero_mem' σ := by simp
      add_mem' ha hb σ := by rw [map_add]; exact P.add_mem (ha σ) (hb σ)
      smul_mem' _ _ ha σ := by rw [barEval_smul]; exact h _ _ (ha σ)
    }
    refine TensorBase.descends (fun σ : Gp p => σ.toAlgHom) ?_ (S := S) ?_ ?_ hx
    · exact fun a ha => (InfiniteGalois.mem_bot_iff_fixed a).mpr ha
    · intro σ y hy τ
      rw [show barEval A τ (σ.toAlgHom.toLinearMap.rTensor A y) = barEval A (τ * σ) y from ?_]
      · exact hy _
      clear hy
      induction y using TensorProduct.inductionOn with
      | add _ _ ih ih' => rw [map_add, map_add, map_add, ih, ih']
      | tmul _ _ => rfl
    · intro a ha
      simpa using ha 1

theorem barEval_ext {x y : QpBar p ⊗[ℚ_[p]] A}
    (h : ∀ σ, barEval A σ x = barEval A σ y) : x = y := by
  have hmem : x - y ∈ (⊥ : Submodule ℚ_[p] A).baseChange (QpBar p) := by
    rw [mem_baseChange_iff_barEval (by simp)]
    simp only [map_sub, h, sub_self, Submodule.zero_mem, implies_true]
  simpa [sub_eq_zero] using hmem

end

variable [PeriodRings]

namespace PT

variable {E X : Type} [Field E] [Algebra ℚ_[p] E]
    [AddCommGroup X] [Module E X] {n : ℤ}

theorem tmul_mem_fil (x : X) {a : BdR p} (ha : a ∈ BdR.fil p n) :
    tmul ℚ_[p] E x a ∈ fil p E X n :=
  ⟨tmul _ _ x ⟨a, ha⟩, rfl⟩

/-- Induction in a filtration lattice. -/
@[elab_as_elim] theorem fil_induction {C : PT ℚ_[p] E X (BdR p) → Prop} (zero : C 0)
    (tmul : ∀ x, ∀ a ∈ BdR.fil p n, C (tmul ℚ_[p] E x a))
    (add : ∀ x ∈ fil p E X n, ∀ y ∈ fil p E X n, C x → C y → C (x + y))
    (x) (hx : x ∈ fil p E X n) : C x := by
  rcases hx with ⟨x, rfl⟩
  induction x using PT.induction_on with
  | zero => rw [map_zero]; exact zero
  | tmul _ a => exact tmul _ _ a.prop
  | add _ _ h h' => rw [map_add]; exact add _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ h h'

theorem outer_mem_fil {s : E ⊗[ℚ_[p]] BdR p} (hs : s ∈ (BdR.fil p n).baseChange E) (x : X) :
    s ⊗ₜ[E] x ∈ fil p E X n := by
  rcases hs with ⟨t, rfl⟩
  exact ⟨t ⊗ₜ[E] x, rfl⟩

theorem mem_fil_coords {ι : Type} [Fintype ι] (b : Module.Basis ι E X)
    {x : PT ℚ_[p] E X (BdR p)} :
    x ∈ fil p E X n ↔ ∀ i, coords b x i ∈ (BdR.fil p n).baseChange E := by
  constructor
  · refine fun h i => fil_induction ?_ ?_ ?_ x h
    · simp
    · intro y a ha
      rw [coords_tmul]
      exact TensorBase.tmul_mem_baseChange _ ha
    · intro y _ z _ hy hz
      rw [map_add, Pi.add_apply]
      exact Submodule.add_mem _ hy hz
  · intro h
    rw [← (coords b).symm_apply_apply x, coords_symm_apply]
    exact Submodule.sum_mem _ fun i _ => outer_mem_fil (h i) _

end PT

variable [PeriodRingModel]

theorem BdR.mem_fil_baseChange_iff {x : QpBar p ⊗[ℚ_[p]] BdR p} {n : ℤ} :
    x ∈ (fil p n).baseChange (QpBar p) ↔ ∀ σ, barEval (BdR p) σ x ∈ fil p n :=
  mem_baseChange_iff_barEval fun e _ ha => by
    simpa only [zero_add] using mul_mem_fil (bar_mem_fil e) ha

theorem PT.mem_fil_eval {X : Type} [AddCommGroup X] [Module (QpBar p) X]
    {ι : Type} [Fintype ι] (b : Module.Basis ι (QpBar p) X)
    {x : PT ℚ_[p] (QpBar p) X (BdR p)} {n : ℤ} :
    x ∈ fil p (QpBar p) X n ↔ ∀ i σ, barEval (BdR p) σ (coords b x i) ∈ BdR.fil p n := by
  simp only [mem_fil_coords b, BdR.mem_fil_baseChange_iff]

end OAI.NumberTheory.Langlands
