module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base

/-!
# Open loci
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

variable {X Y : Land}

/-- Largest open locus of a predicate on geometric points. -/
def openLocus (P : X.Pt → Prop) : X.scm.Opens :=
  ⨆ (U : X.scm.Opens) (_ : ∀ x : X.Pt, x.top ∈ U → P x), U

namespace openLocus

variable {P Q : X.Pt → Prop} {x : X.Pt}

theorem of_mem (m : x.top ∈ openLocus P) : P x := by
  simp only [openLocus, TopologicalSpace.Opens.mem_iSup] at m
  obtain ⟨_, h, m⟩ := m
  exact h x m

theorem le {U : X.scm.Opens} (h : ∀ x : X.Pt, x.top ∈ U → P x) :
    U ≤ openLocus P := le_iSup₂_of_le U h le_rfl

theorem mono (h : ∀ x, P x → Q x) : openLocus P ≤ openLocus Q :=
  le fun x m ↦ h x (of_mem m)

theorem et {f : Y ⟶ X} (e : Et f) (p : ∀ y, P (f y)) :
    ∀ y, (f y).top ∈ openLocus P := by
  obtain ⟨U,h⟩ := e.locus
  have m (x : X.Pt) : x.top ∈ U ↔ x ∈ Set.range f := h ▸ Iff.rfl
  have g : U ≤ openLocus P := le fun x mx ↦ by
    obtain ⟨y,rfl⟩ := (m x).mp mx
    exact p y
  exact fun y ↦ g ((m _).mpr ⟨y,rfl⟩)

theorem directed {I : Type*} [Nonempty I] {F : I → X.Pt → Prop}
    (d : Directed (· ≤ ·) F) :
    ∃ i, ∀ j, openLocus (F j) ≤ openLocus (F i) := by
  obtain ⟨i, _, m⟩ := exists_maximalFor_of_wellFoundedGT (fun _ ↦ True)
    (fun i ↦ openLocus (F i)) ⟨Classical.ofNonempty, trivial⟩
  refine ⟨i, fun j ↦ ?_⟩
  obtain ⟨k,u,v⟩ := d i j
  exact le_trans (mono v) (m trivial (mono u))

end openLocus

theorem et_bound_directed {I : Type*} [Nonempty I] (P : I → X.Pt → Prop)
    (d : Directed (· ≤ ·) P)
    (cover : ∀ R : X.Pt → Prop, (∀ ⦃Y⦄ (f : Y ⟶ X), Et f →
      ∀ i, (∀ y, P i (f y)) → ∀ y, R (f y)) → ∀ x, R x) :
    ∃ i, ∀ x, P i x := by
  obtain ⟨i,m⟩ := openLocus.directed d
  exact ⟨i, cover _ (fun _ _ e j p y ↦ openLocus.of_mem (m j (openLocus.et e p y)))⟩

/-- If étale locally there is an upper bound, there is an upper bound globally. -/
theorem et_bound {I : Type*} [SemilatticeSup I] [Nonempty I] (P : I → X.Pt → Prop)
    (mono : ∀ ⦃i j⦄, i ≤ j → ∀ x, P i x → P j x)
    (cover : ∀ R : X.Pt → Prop, (∀ ⦃Y⦄ (f : Y ⟶ X), Et f →
      ∀ i, (∀ y, P i (f y)) → ∀ y, R (f y)) → ∀ x, R x) :
    ∃ i, ∀ x, P i x :=
  et_bound_directed P (fun i j ↦ ⟨i ⊔ j, mono le_sup_left, mono le_sup_right⟩) cover

namespace Box

variable {A : Box X} {f : Y ⟶ X} {s t : ∀ y, A.stalk (f y)}

theorem Gl.locus (hs : A.Gl f s) (y) :
    y.top ∈ openLocus (fun y ↦ s y = 0) ↔ s y = 0 :=
  ⟨openLocus.of_mem,
    hs.sep (fun y ↦ y.top ∈ openLocus (fun z ↦ s z = 0))
      (fun _ _ e z ↦ openLocus.et e z) y⟩

theorem Gl.eq_locus (hs : A.Gl f s) (ht : A.Gl f t) (y) :
    y.top ∈ openLocus (fun y ↦ s y = t y) ↔ s y = t y :=
  ⟨openLocus.of_mem,
    hs.sep_eq ht (fun y ↦ y.top ∈ openLocus (fun z ↦ s z = t z))
      (fun _ _ e z ↦ openLocus.et e z) y⟩

theorem Sub.locus (S : A.Sub) (hs : A.Gl f s) (y) :
    y.top ∈ openLocus (fun y ↦ s y ∈ S (f y)) ↔ s y ∈ S (f y) :=
  ⟨openLocus.of_mem,
    S.persist hs (fun y ↦ y.top ∈ openLocus (fun z ↦ s z ∈ S (f z)))
      (fun _ _ e z ↦ openLocus.et e z) y⟩

theorem Gl.eq_of_top (hs : A.Gl f s) (ht : A.Gl f t)
    {y z : Y.Pt} (e : y.top = z.top) :
    s y = t y ↔ s z = t z := by
  rw [← hs.eq_locus ht, ← hs.eq_locus ht z, e]

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
