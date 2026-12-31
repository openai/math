module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Defs
public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Sets on a point
-/

@[expose] public section

open scoped ENNReal
open Set

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

variable {E : Point} {X Y Z : Type} [MulAction E.M X] [MulAction E.M Y] [MulAction E.M Z]

theorem Equivar.id (E : Point) (X : Type) [MulAction E.M X] : E.Equivar (id : X → X) :=
  fun _ _ => rfl

theorem Equivar.comp {f : X → Y} {g : Y → Z} (hg : E.Equivar g) (hf : E.Equivar f) :
    E.Equivar (g ∘ f) := by
  intro _ _
  rw [Function.comp_apply, hf, hg, Function.comp_apply]

theorem Equivar.prodMk {f : X → Y} {g : X → Z} (hf : E.Equivar f) (hg : E.Equivar g) :
    E.Equivar (fun x => (f x, g x)) :=
  fun m x => Prod.ext (hf m x) (hg m x)

theorem equivar_fst : E.Equivar (Prod.fst : X × Y → X) := fun _ _ => rfl
theorem equivar_snd : E.Equivar (Prod.snd : X × Y → Y) := fun _ _ => rfl

theorem Equivar.of_comp {f : X → Y} {g : Y → Z} (h : E.Equivar (g ∘ f))
    (hg : E.Equivar g) (hi : Function.Injective g) : E.Equivar f :=
  fun m x => hi ((h m x).trans (hg m (f x)).symm)

section Stable

variable {A B : Set X}

theorem stable_univ : E.Stable (univ : Set X) := fun _ _ _ => trivial

theorem stable_empty : E.Stable (∅ : Set X) := fun _ _ h => h.elim

theorem stable_orbit (x : X) : E.Stable (MulAction.orbit E.M x) := by
  rintro m _ ⟨n, rfl⟩
  exact ⟨_, mul_smul m n x⟩

theorem Stable.inter (a : E.Stable A) (b : E.Stable B) : E.Stable (A ∩ B) :=
  fun m _ h => ⟨a m h.1, b m h.2⟩

theorem Stable.prod {B : Set Y} (a : E.Stable A) (b : E.Stable B) : E.Stable (A ×ˢ B) :=
  fun m _ h => ⟨a m h.1, b m h.2⟩

theorem Stable.preimage {f : Y → X} (a : E.Stable A) (hf : E.Equivar f) : E.Stable (f ⁻¹' A) :=
  fun m x h => show f (m • x) ∈ A from (hf m x).symm ▸ a m h

theorem Stable.image {f : X → Y} (a : E.Stable A) (hf : E.Equivar f) : E.Stable (f '' A) := by
  rintro m _ ⟨x, hx, rfl⟩
  exact ⟨_, a m hx, hf m x⟩

theorem Equivar.stable_range {f : X → Y} (hf : E.Equivar f) : E.Stable (range f) :=
  image_univ (f := f) ▸ stable_univ.image hf

/-- Bundle. -/
abbrev Stable.sub (a : E.Stable A) : SubMulAction E.M X :=
  ⟨A, a⟩

theorem stable_sub (s : SubMulAction E.M X) : E.Stable (s : Set X) := fun m _ h => s.smul_mem m h

end Stable

variable (E)

variable {A A' B B' : Set X}

theorem h_le {c : ℝ≥0∞} :
    E.h A B ≤ c ↔ ∀ x ∈ A, E.cost {m | m • x ∈ B} ≤ c :=
  iSup₂_le_iff

theorem le_h {x : X} (hx : x ∈ A) (B : Set X) : E.cost {m | m • x ∈ B} ≤ E.h A B :=
  E.h_le.mp le_rfl x hx

theorem h_mono (ha : A ⊆ A') (hb : B' ⊆ B) : E.h A B ≤ E.h A' B' :=
  E.h_le.mpr fun _ hx => le_trans (E.valid.anti fun _ hm => hb hm) (E.le_h (ha hx) B')

@[simp] theorem h_empty_left (B : Set X) : E.h ∅ B = 0 :=
  le_antisymm (E.h_le.mpr fun _ hx => hx.elim) bot_le

theorem h_empty_right (ha : A.Nonempty) : E.h A ∅ = ⊤ := by
  obtain ⟨x, hx⟩ := ha
  exact top_unique (le_trans (le_of_eq E.valid.empty.symm) (E.le_h hx ∅))

@[simp] theorem h_univ (A : Set X) : E.h A univ = 0 :=
  le_antisymm (E.h_le.mpr fun _ _ => le_of_eq E.valid.univ) bot_le

theorem h_iUnion {ι : Sort*} (A : ι → Set X) (B : Set X) :
    E.h (⋃ i, A i) B = ⨆ i, E.h (A i) B := by
  refine le_antisymm (E.h_le.mpr ?_) (iSup_le fun i => E.h_mono (subset_iUnion A i) Subset.rfl)
  intro x hx
  obtain ⟨i, hx⟩ := mem_iUnion.mp hx
  exact le_iSup_of_le i (E.le_h hx B)

theorem h_orbit (x : X) (B : Set X) :
    E.h (MulAction.orbit E.M x) B = E.cost {m | m • x ∈ B} := by
  refine le_antisymm (E.h_le.mpr ?_) (E.le_h (MulAction.mem_orbit_self x) B)
  rintro _ ⟨p, rfl⟩
  refine le_trans (E.valid.anti ?_) (E.valid.residual p _)
  intro m
  change (m * p) • x ∈ B → m • p • x ∈ B
  rw [mul_smul]
  exact id

variable {E}

theorem Equivar.h_preimage {f : X → Y} (hf : E.Equivar f) (A : Set X) (B : Set Y) :
    E.h A (f ⁻¹' B) = E.h (f '' A) B := by
  simp only [h, iSup_image, mem_preimage, hf _ _]

theorem Equivar.h_image_le {f : X → Y} (hf : E.Equivar f) (A B : Set X) :
    E.h (f '' A) (f '' B) ≤ E.h A B := by
  rw [← hf.h_preimage]
  exact E.h_mono Subset.rfl (subset_preimage_image _ _)

theorem Equivar.h_preimage_le {f : X → Y} (hf : E.Equivar f) (A B : Set Y) :
    E.h (f ⁻¹' A) (f ⁻¹' B) ≤ E.h A B := by
  rw [hf.h_preimage]
  exact E.h_mono (image_preimage_subset _ _) Subset.rfl

namespace Stable

theorem h_local (a : E.Stable A) (B : Set X) : E.h A (A ∩ B) = E.h A B :=
  le_antisymm (E.h_le.mpr fun _ hx =>
    le_trans (E.valid.anti fun m hm => ⟨a m hx, hm⟩) (E.le_h hx B))
    (E.h_mono Subset.rfl inter_subset_right)

theorem h_self (a : E.Stable A) : E.h A A = 0 := by simpa using a.h_local univ

theorem h_subset (a : E.Stable A) (hab : A ⊆ B) : E.h A B = 0 :=
  le_antisymm (le_trans (E.h_mono Subset.rfl hab) (le_of_eq a.h_self)) bot_le

theorem h_inter (a : E.Stable A) (B C : Set X) :
    E.h A (B ∩ C) ≤ E.h A B + E.h (A ∩ B) C := by
  refine E.h_le.mpr fun x hx => le_trans (E.valid.trans {m | m • x ∈ B} {m | m • x ∈ C}) ?_
  refine add_le_add (E.le_h hx B) (iSup₂_le fun m hm => ?_)
  simp only [mem_ofPred_eq, mul_smul]
  exact E.le_h (A := A ∩ B) ⟨a m hx, hm⟩ C

theorem h_triangle (a : E.Stable A) (B C : Set X) : E.h A C ≤ E.h A B + E.h B C :=
  (E.h_mono Subset.rfl inter_subset_right).trans ((a.h_inter B C).trans
    (add_le_add le_rfl (E.h_mono inter_subset_right Subset.rfl)))

theorem h_chain {B : Set Y} (a : E.Stable A) (b : E.Stable B)
    (na : A.Nonempty) (nb : B.Nonempty) (T : Set (X × Y)) {U : Set X} (hu : E.h A U ≠ ⊤) :
    E.h A (Prod.fst '' T) + E.h B (Prod.snd '' (T ∩ Prod.fst ⁻¹' U)) ≤ E.h (A ×ˢ B) T :=
  E.valid.chain a b na nb T hu

theorem h_prod {B : Set Y} (a : E.Stable A) (b : E.Stable B)
    (na : A.Nonempty) (nb : B.Nonempty) (C : Set X) (D : Set Y) :
    E.h (A ×ˢ B) (C ×ˢ D) = E.h A C + E.h B D := by
  apply le_antisymm
  · refine le_trans ((a.prod b).h_inter (Prod.fst ⁻¹' C) (Prod.snd ⁻¹' D)) ?_
    rw [equivar_fst.h_preimage, equivar_snd.h_preimage]
    refine add_le_add (E.h_mono ?_ Subset.rfl) (E.h_mono ?_ Subset.rfl)
    · rintro _ ⟨p, hp, rfl⟩; exact hp.1
    · rintro _ ⟨p, hp, rfl⟩; exact hp.1.2
  · refine le_trans ?_ (a.h_chain b na nb (C ×ˢ D) (U := A) (by simp [a.h_self]))
    refine add_le_add (E.h_mono Subset.rfl ?_) (E.h_mono Subset.rfl ?_)
    · rintro _ ⟨p, hp, rfl⟩; exact hp.1
    · rintro _ ⟨p, hp, rfl⟩; exact hp.1.2

end Stable

/-- Entropy of an additive object: cost of vanishing. -/
def length (E : Point) (X : Type) [MulAction E.M X] [Zero X] : ℝ≥0∞ :=
  E.h univ ({0} : Set X)

end OAI.NumberTheory.Langlands.BlochKato.TP.Point
