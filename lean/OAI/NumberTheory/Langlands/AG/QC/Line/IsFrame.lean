module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
import OAI.NumberTheory.Langlands.AG.QC.Line.Eval
import OAI.NumberTheory.Langlands.AG.QC.LocalTest

/-!
# Generators of a line
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Line

variable {k : Type} [CommRing k] {X : Space k} {A B : CommAlgCat.{0} k}
  {x : X A} {y : X B}

/-- A vector generates the line. -/
def IsFrame (L : Line X) (m : L.sheaf.obj x) : Prop :=
  ∃ e : L.Frame x, e.vec = m

variable {L : Line X} {m : L.sheaf.obj x}

lemma Frame.isFrame (e : L.Frame x) : L.IsFrame e.vec := ⟨e, rfl⟩

/-- Convert a generator into a frame. -/
def IsFrame.frame (h : L.IsFrame m) : L.Frame x :=
  h.choose

@[simp] lemma IsFrame.vec_frame (h : L.IsFrame m) : h.frame.vec = m :=
  h.choose_spec

lemma IsFrame.map (hm : L.IsFrame m) (φ : A ⟶ B) (h : X.map φ x = y) :
    L.IsFrame (L.sheaf.map φ h m) := by
  obtain ⟨e, rfl⟩ := hm
  rw [← e.vec_map]
  exact Frame.isFrame _

lemma isFrame_iff_coeff (e : L.Frame x) :
    L.IsFrame m ↔ IsUnit (e.coeff m) := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨e.ratio d, rfl⟩
  · rintro ⟨a, ha⟩
    refine ⟨e.scale a, ?_⟩
    rw [Frame.vec_scale, ha, Frame.coeff_smul_vec]

private lemma exchange_aux (e : L.Frame x) (d : L.sheaf.obj x →ₗ[A] A)
    (m n : L.sheaf.obj x) : d m • n = d n • m := by
  rw [← e.coeff_smul_vec m, ← e.coeff_smul_vec n, d.map_smul, d.map_smul,
    smul_eq_mul, smul_eq_mul, smul_smul, smul_smul]
  congr 1
  ac_rfl

lemma exchange (L : Line X) (d : L.sheaf.obj x →ₗ[A] A)
    (m n : L.sheaf.obj x) : d m • n = d n • m := by
  apply eq_of_map_local
  intro B _ φ
  obtain ⟨e⟩ := Frame.nonempty L (X.map φ x)
  have hb := L.sheaf.isBC (x := x) φ rfl
  let g := (φ.hom : A →+* B).toSemilinearMap.comp d
  have hg (r) : hb.lift g (L.sheaf.map φ rfl r) = φ (d r) := hb.lift_apply g r
  rw [QC.map_smul', QC.map_smul', ← hg m, ← hg n]
  exact exchange_aux e (hb.lift g) _ _

lemma IsFrame.of_pair (d : L.sheaf.obj x →ₗ[A] A) (h : d m = 1) : L.IsFrame m := by
  let e : L.Frame x := { coeffL := {
    d with
    invFun := fun a => a • m
    left_inv := fun n => by
      change d n • m = n
      rw [exchange L d, h, one_smul]
    right_inv := fun a => by simp [h]
  } }
  exact ⟨e, one_smul A m⟩

lemma IsFrame.of_pair_unit (d : L.sheaf.obj x →ₗ[A] A) (h : IsUnit (d m)) :
    L.IsFrame m :=
  IsFrame.of_pair ((↑h.unit⁻¹ : A) • d) (by simp)

lemma isFrame_iff_pair :
    L.IsFrame m ↔ ∃ d : L.sheaf.obj x →ₗ[A] A, d m = 1 :=
  ⟨by rintro ⟨e, rfl⟩; exact ⟨e.coeffL.toLinearMap, e.coeff_vec⟩,
    fun ⟨d, h⟩ => IsFrame.of_pair d h⟩

/-- The contractions generate the unit ideal: to prove an additive
predicate on 1 it suffices to prove it on contractions. -/
lemma pair_induction_one (L : Line X) (x : X A) (P : A → Prop)
    (pair : ∀ (d : L.sheaf.obj x →ₗ[A] A) (m : L.sheaf.obj x), P (d m))
    (add : ∀ a b, P a → P b → P (a + b)) : P 1 := by
  obtain ⟨t, ht⟩ := (L.eval.app_bijective x).2 (1 : A)
  rw [← ht]
  clear ht
  change (L.dual.sheaf.tensor L.sheaf).obj x at t
  induction t using tensor_induction with
  | zero =>
    rw [QC.Hom.app_zero]
    exact pair 0 0
  | tmul => exact pair _ _
  | add _ _ ha hb =>
    rw [QC.Hom.app_add]
    exact add _ _ ha hb

lemma exists_pair_notMem (L : Line X) (x : X A) (I : Ideal A) (h : I ≠ ⊤) :
    ∃ (m : L.sheaf.obj x) (d : L.sheaf.obj x →ₗ[A] A), d m ∉ I := by
  by_contra! e
  have : (1 : A) ∈ I :=
    pair_induction_one L x (· ∈ I) (fun d m => e m d)
      (fun _ _ => I.add_mem)
  exact h ((Ideal.eq_top_iff_one _).mpr this)

lemma isFrame_iff_smul :
    L.IsFrame m ↔ ∀ n : L.sheaf.obj x, ∃ a : A, a • m = n := by
  constructor
  · rintro ⟨e, rfl⟩ n
    exact ⟨_, e.coeff_smul_vec n⟩
  · intro h
    rw [isFrame_iff_pair]
    refine pair_induction_one L x (fun b => ∃ d : L.sheaf.obj x →ₗ[A] A, d m = b) ?_ ?_
    · intro d n
      obtain ⟨a, rfl⟩ := h n
      exact ⟨a • d, (d.map_smul a m).symm⟩
    · rintro _ _ ⟨d, rfl⟩ ⟨e, rfl⟩
      exact ⟨d + e, rfl⟩

lemma isFrame_iff_span :
    L.IsFrame m ↔ Submodule.span A {m} = ⊤ := by
  rw [isFrame_iff_smul, Submodule.eq_top_iff']
  simp only [Submodule.mem_span_singleton]

lemma isFrame_map_of_pair (L : Line X) (m : L.sheaf.obj x)
    (d : L.sheaf.obj x →ₗ[A] A)
    (φ : A ⟶ B) (h : X.map φ x = y) (hd : IsUnit (φ (d m))) :
    L.IsFrame (L.sheaf.map φ h m) := by
  have hb := L.sheaf.isBC φ h
  let g := (φ.hom : A →+* B).toSemilinearMap.comp d
  apply IsFrame.of_pair_unit (hb.lift g)
  erw [hb.lift_apply]
  exact hd

end QC.Line
end OAI.NumberTheory.Langlands.AG
