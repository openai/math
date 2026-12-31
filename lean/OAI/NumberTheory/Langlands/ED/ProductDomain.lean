module

public import OAI.NumberTheory.Langlands.ED.ProductDefs
public import OAI.NumberTheory.Langlands.ED.DomainBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-! # The joint domain -/

public section

namespace OAI.NumberTheory.Langlands.ED

open Width

variable {d e : Type} {D D' : Set (Width d)} {E E' : Set (Width e)}
variable {W : Width d} {V : Width e}

theorem sum_mem_split (hW : W ∈ D) (hV : V ∈ E) : W.sum V ∈ split D E :=
  ⟨W,hW,V,hV,rfl⟩

theorem split_subset_joint : split D E ⊆ joint D E := subset_completed

theorem sum_mem_joint (hW : W ∈ D) (hV : V ∈ E) : W.sum V ∈ joint D E :=
  split_subset_joint (sum_mem_split hW hV)

theorem zero_mem_joint (hW : 0 ∈ D) (hV : 0 ∈ E) : 0 ∈ joint D E := by
  simpa using sum_mem_joint hW hV

theorem joint_mono (h : D ⊆ D') (k : E ⊆ E') : joint D E ⊆ joint D' E' :=
  completed_mono (by
    rintro _ ⟨W,hW,V,hV,rfl⟩
    exact sum_mem_split (h hW) (k hV))

theorem diag_blocks (x : d ⊕ e → ℚ) :
    diag x = (diag (x ∘ Sum.inl)).sum (diag (x ∘ Sum.inr)) := by
  classical
  apply Width.ext
  rintro (_|_) (_|_) <;> simp [diag_val, Matrix.diagonal_apply]

theorem IsDomain.split (h : IsDomain D) (k : IsDomain E) : IsDomain (split D E) where
  nonempty := by
    obtain ⟨W,hW⟩ := h.nonempty
    obtain ⟨V,hV⟩ := k.nonempty
    exact ⟨_,sum_mem_split hW hV⟩
  add_diag := by
    rintro _ ⟨W,hW,V,hV,rfl⟩ x hx
    rw [diag_blocks, ← sum_add]
    exact sum_mem_split
      (h.add_diag hW _ (fun _ => hx _))
      (k.add_diag hV _ (fun _ => hx _))

theorem IsDomain.joint (h : IsDomain D) (k : IsDomain E) : IsDomain (joint D E) :=
  (h.split k).completed

variable [Fintype d] [Fintype e]

theorem Upper.joint (h : Upper D) (k : Upper E) : Upper (joint D E) := by
  apply of_down (h.domain.split k.domain).nonempty
  rintro _ ⟨W,hW,V,hV,rfl⟩
  obtain ⟨W',hW',p⟩ := h.down hW
  obtain ⟨V',hV',q⟩ := k.down hV
  refine ⟨_,sum_mem_split hW' hV',?_⟩
  rw [← sum_sub]
  exact p.sum q

/-- Upper domains: joint iff dominates a split width. -/
theorem Upper.mem_joint (h : Upper D) (k : Upper E) (X : Width (d ⊕ e)) :
    X ∈ ED.joint D E ↔ ∃ W ∈ D, ∃ V ∈ E, Width.Nonneg (X - W.sum V) := by
  constructor
  · rintro (⟨W,hW,V,hV,rfl⟩ | ⟨_,⟨W,hW,V,hV,rfl⟩,p⟩)
    · exact ⟨W,hW,V,hV,by simpa using (nonneg_zero (d := d ⊕ e))⟩
    · exact ⟨W,hW,V,hV,p.nonneg⟩
  · rintro ⟨W,hW,V,hV,p⟩
    exact (h.joint k).up (sum_mem_joint hW hV) p

@[simp]
theorem joint_univ : joint (d := d) (e := e) Set.univ Set.univ = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro X
  rw [Upper.univ.mem_joint Upper.univ]
  obtain ⟨q,p⟩ := (positive_one.eventually_smul_sub (-X)).exists
  refine ⟨-q • 1,Set.mem_univ _,-q • 1,Set.mem_univ _,?_⟩
  rw [sum_smul, sum_one]
  simpa [add_comm] using p.nonneg

end OAI.NumberTheory.Langlands.ED
