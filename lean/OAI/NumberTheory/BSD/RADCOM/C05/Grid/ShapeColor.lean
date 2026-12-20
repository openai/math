module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Shape
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Mask

/-! # Projecting a shape to one kind; pairings -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open scoped Classical

namespace Shape

variable {k : Kinds} (s t : Shape k)

/-- Equal underlying region: just a change of reference. -/
def Same : Prop := s.Fits t ∧ t.Fits s

/-- Component shape on axes of one kind. -/
def part (c : Bool) : Shape k where
  I := s.I.onSet (k ⁻¹' {c})
  nonneg := HMat.onSet_nonneg _ s.nonneg
  width := s.width.onSet _

/-- Shape confined to one kind. -/
def Mono (c : Bool) : Prop := s.part c = s

/-- Off-diagonal pairing in the shape (as Hermitian form). -/
structure Pairing (P : HMat ℕ) : Prop where
  rowLE : P.mat.RowLE s.I.mat
  onSet_eq_zero (c : Bool) : P.onSet (k ⁻¹' {c}) = 0

@[simp] theorem I_part (c : Bool) : (s.part c).I = s.I.onSet (k ⁻¹' {c}) := rfl

@[simp] theorem part_zero (c : Bool) : (0 : Shape k).part c = 0 :=
  I_injective (HMat.onSet_zero _)

@[simp] theorem part_add (c : Bool) : (s + t).part c = s.part c + t.part c :=
  I_injective (HMat.onSet_add ..)

theorem part_add_part : s.part false + s.part true = s :=
  I_injective s.width.add_onSet_bool

theorem part_add_part_not (c : Bool) : s.part c + s.part (!c) = s := by
  cases c
  · exact part_add_part _
  · exact (add_comm ..).trans (part_add_part _)

@[simp] theorem part_idem (c : Bool) : (s.part c).part c = s.part c :=
  I_injective (HMat.onSet_idem ..)

@[simp] theorem mono_part (c : Bool) : (s.part c).Mono c :=
  part_idem ..

@[simp] theorem mono_zero (c : Bool) : (0 : Shape k).Mono c :=
  part_zero ..

variable {s t} {c d : Bool}

theorem Mono.part_eq (h : s.Mono c) : s.part c = s := h

theorem Mono.add (h : s.Mono c) (g : t.Mono c) : (s + t).Mono c := by
  rw [Mono, part_add, h.part_eq, g.part_eq]

theorem Mono.part_of_ne (h : s.Mono c) (hne : c ≠ d) : s.part d = 0 := by
  have he : (k ⁻¹' {c}) ∩ (k ⁻¹' {d}) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun i hi =>
      hne ((show k i = c from hi.1).symm.trans hi.2)
  rw [← h.part_eq]
  apply I_injective
  rw [I_part, I_part, HMat.onSet_onSet, he, HMat.onSet_empty, I_zero]

theorem Mono.part_not (h : s.Mono c) : s.part (!c) = 0 :=
  h.part_of_ne (by cases c <;> decide)

end Shape

namespace Kinds

variable (k : Kinds)

/-- Kind of a valid ray. Defaults to true for zero rows and false for mixed ones. -/
def rayKind (v : QRow ℕ) : Bool :=
  decide (v.colsOn (k ⁻¹' {true}) = v)

/-- Walls of a face in one kind. -/
def facePart (c : Bool) (F : Face) : Face := F.filter fun p => k.rayKind p.v = c

variable (c : Bool)

@[simp] theorem mem_facePart (p : Wall ℤ) (F : Face) :
    p ∈ k.facePart c F ↔ p ∈ F ∧ k.rayKind p.v = c :=
  Finset.mem_filter

theorem facePart_subset (F : Face) : k.facePart c F ⊆ F :=
  Finset.filter_subset ..

theorem facePart_mono {F G : Face} (h : F ⊆ G) :
    k.facePart c F ⊆ k.facePart c G :=
  Finset.filter_subset_filter _ h

theorem facePart_disjoint (F G : Face) :
    Disjoint (k.facePart c F) (k.facePart (!c) G) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hp hp'
  have e := ((mem_facePart ..).mp hp).2.symm.trans ((mem_facePart ..).mp hp').2
  cases c <;> contradiction

@[simp] theorem facePart_empty : k.facePart c ∅ = ∅ := Finset.filter_empty _

@[simp] theorem facePart_idem (F : Face) :
    k.facePart c (k.facePart c F) = k.facePart c F := by
  ext; simp

theorem facePart_eq_self (F : Face) :
    k.facePart c F = F ↔ ∀ p ∈ F, k.rayKind p.v = c :=
  Finset.filter_eq_self

theorem facePart_refines {F G : Face} (h : G.Refines F) :
    (k.facePart c G).Refines (k.facePart c F) := by
  intro p hp
  obtain ⟨hp, e⟩ := (mem_facePart ..).mp hp
  obtain ⟨q,hq,g⟩ := h hp
  exact ⟨q, (mem_facePart ..).mpr ⟨hq, g.1.symm ▸ e⟩, g⟩

section

variable [DecidableEq (Wall ℤ)]

@[simp] theorem facePart_union (F G : Face) :
    k.facePart c (F ∪ G) = k.facePart c F ∪ k.facePart c G :=
  Finset.filter_union ..

theorem facePart_union_facePart (F : Face) :
    k.facePart c F ∪ k.facePart (!c) F = F := by
  ext p
  cases c <;> cases h : k.rayKind p.v <;> simp [h]

end

variable {k c} {v : QRow ℕ}

theorem rayKind_eq (hne : v ≠ 0) (h : v.colsOn (k ⁻¹' {c}) = v) : k.rayKind v = c := by
  cases c
  · rw [rayKind, decide_eq_false_iff_not]
    intro g
    have hh := v.add_colsOn_bool k
    rw [h, g, add_eq_left] at hh
    exact hne hh
  · exact decide_eq_true h

theorem Ray.rayKind_graded (h : k.Ray v) :
    v.Graded (fun _ => qRat) (fun _ => k.rayKind v) k := by
  obtain ⟨hne,c,hc⟩ := h
  rwa [rayKind_eq hne ((QMat.colored_const_left_iff_colsOn ..).mp hc.colored)]

theorem Ray.colsOn_rayKind (h : k.Ray v) : v.colsOn (k ⁻¹' {k.rayKind v}) = v :=
  (QMat.colored_const_left_iff_colsOn ..).mp h.rayKind_graded.colored

end Kinds

end OAI.NumberTheory.BSD.RADCOM.C05
