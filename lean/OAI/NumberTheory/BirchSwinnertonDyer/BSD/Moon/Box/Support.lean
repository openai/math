module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ThinH
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EtBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LeftH

/-!
# Cohomological support
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box
open Limits

variable {X Y : Land} {A A' : Box X} {f : Y ⟶ X} {B : Box Y}
  {S T : Set X.Pt} {i : ℤ} {u : A ⟶ A'}

/-- Cohomological support contained in a set. -/
def Supported (A : Box X) (S : Set X.Pt) : Prop :=
  ∀ x, x ∉ S → ∀ t : A.H.stalk x, t = 0

theorem Supported.mono (h : A.Supported S) (sub : S ⊆ T) : A.Supported T :=
  fun x p ↦ h x (mt (@sub x) p)

theorem supported_univ (A : Box X) : A.Supported Set.univ :=
  fun _ p ↦ False.elim (p trivial)

theorem Supported.pull (h : A.Supported S) (f : Y ⟶ X) :
    (pull f A).Supported (f ⁻¹' S) :=
  fun y ↦ h (f y)

theorem Supported.inter (h : A.Supported S) (k : A.Supported T) :
    A.Supported (S ∩ T) := by
  intro x p
  by_cases a : x ∈ S
  · exact k x (p ⟨a,·⟩)
  · exact h x a

theorem supported_equiv (u : A ⟶ A') [IsIso u] : A.Supported S ↔ A'.Supported S := by
  constructor
  · intro h x p t
    obtain ⟨s,rfl⟩ := (bij_Hmap u x).2 t
    rw [h x p s,map_zero]
  · exact fun h x p _ ↦ (bij_Hmap u x).1 ((h x p _).trans (map_zero _).symm)

theorem supported_iff : A.Supported S ↔ ∀ x, x ∉ S → (A.stalk x).Acyclic :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ DG.acyclic_iff.symm

theorem supported_empty : A.Supported ∅ ↔ IsZero A := by
  rw [supported_iff,isZero_iff]; simp

theorem supported_compl_range : A.Supported (Set.range f)ᶜ ↔ IsZero (pull f A) := by
  rw [supported_iff,isZero_iff]
  simp only [Set.notMem_compl_iff, Set.forall_mem_range]
  rfl

theorem Deg.isIso_supported (d : Deg i u)
    (a : A.Supported (Set.range f)) (a' : A'.Supported (Set.range f))
    (h : IsIso (Box.pb f u)) : IsIso u := by
  refine d.iso_of_Hmap (fun x ↦ ?_)
  by_cases p : x ∈ Set.range f
  · obtain ⟨y,rfl⟩ := p
    have m := bij_Hmap (Box.pb f u) y
    rw [Hmap_pb] at m; exact m
  · exact ⟨fun _ _ _ ↦ (a x p _).trans (a x p _).symm,
      fun t ↦ ⟨0,(map_zero _).trans (a' x p t).symm⟩⟩

theorem supported_R_thin (hf : Thin f) (B : Box Y) :
    (R f B).Supported (Set.range f) :=
  fun _ ↦ (cartR f B).empty_thin hf

theorem supported_left (hf : Et f) (B : Box Y) :
    (left hf B).Supported (Set.range f) :=
  fun _ ↦ left_empty_H hf

theorem supported_R_cl (hf : Cl f) (B : Box Y) :
    (R f B).Supported (Set.range f) :=
  supported_R_thin hf.thin B

theorem Cart.isIso_cl {e : pull f A ⟶ B} (k : Cart f e i) (hf : Cl f) : IsIso e :=
  k.isIso_thin hf.thin hf.injective

theorem isIso_rev_cl (hf : Cl f) (B : Box Y) : IsIso (rev f B) :=
  (cartR f B).isIso_cl hf

theorem isIso_pb_runit (f : Y ⟶ X) (A : Box X) (h : IsIso (rev f (pull f A))) :
    IsIso (pb f (runit f A)) := by
  rw [IsIso.eq_inv_of_inv_hom_id (pb_runit_rev f A)]
  infer_instance

theorem isIso_pb_runit_cl (hf : Cl f) (A : Box X) : IsIso (pb f (runit f A)) :=
  isIso_pb_runit f A (isIso_rev_cl hf _)

theorem isIso_pb_runit_op (hf : Op f) (A : Box X) : IsIso (pb f (runit f A)) :=
  isIso_pb_runit f A (isIso_rev_op hf _)

theorem isIso_pb_lev (hf : Op f) (A : Box X) : IsIso (pb f (lev hf.et A)) := by
  have := isIso_lunit_op hf (pull f A)
  rw [IsIso.eq_inv_of_hom_inv_id (lunit_pb_lev hf.et A)]
  infer_instance

theorem Supported.isIso_runit (h : A.Supported (Set.range f)) (hf : Cl f) :
    IsIso (runit f A) :=
  (deg_runit ..).isIso_supported h (supported_R_cl hf _) (isIso_pb_runit_cl hf A)

theorem Supported.isIso_lev (h : A.Supported (Set.range f)) (hf : Op f) :
    IsIso (lev hf.et A) :=
  (deg_lev ..).isIso_supported (supported_left hf.et _) h (isIso_pb_lev hf A)

theorem cart_cl_iff {e : pull f A ⟶ B} (d : Deg i e) (hf : Cl f) :
    Cart f e i ↔ IsIso e ∧ A.Supported (Set.range f) := by
  constructor
  · exact fun k ↦ ⟨k.isIso_cl hf,fun _ ↦ k.empty_thin hf.thin⟩
  · rintro ⟨m,h⟩
    have := h.isIso_runit hf
    rw [cart_iff_adj d,adj_unit]; infer_instance

theorem cocart_op_iff {e : B ⟶ pull f A} (d : Deg i e) (hf : Op f) :
    Cocart f e i ↔ IsIso e ∧ A.Supported (Set.range f) := by
  constructor
  · intro k
    have := k.isIso_ladj hf.et
    exact ⟨k.isIso_op hf,(supported_equiv (ladj hf.et e)).mp (supported_left hf.et B)⟩
  · rintro ⟨m,h⟩
    have := h.isIso_lev hf
    rw [cocart_iff_ladj hf.et d,ladj_ev]; infer_instance

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
