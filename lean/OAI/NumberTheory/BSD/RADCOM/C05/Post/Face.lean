module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Defs
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Defs
set_option autoImplicit false


/-!
# Faces of wall systems

A face is a finite set of thickness-bearing walls. We use unbundled
predicates for independence and validity. An arrow F → G goes to
a refinement G: each wall of F must still be present in G, possibly
shrunk on the same label. G can have more walls.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

abbrev Face := Finset (Wall ℤ)

def Face.cost (F : Face) : HMat ℕ := ∑ p ∈ F, p.wt

/-- All thicknesses are rational. -/
def Face.Rational (F : Face) : Prop := ∀ ⦃p : Wall ℤ⦄, p ∈ F → RatReal p.t

/-- Valid independent face for a wall domain. -/
structure WallDom.IsFace (D : WallDom) (F : Face) : Prop where
  step ⦃p : Wall ℤ⦄ : p ∈ F → D.Step p
  pos ⦃p : Wall ℤ⦄ : p ∈ F → 0 < p.t
  rank : F.cost.mat.rank = F.card

/-- Shrinking at the same label. -/
def Wall.Thinner (p q : Wall ℤ) : Prop := p.v = q.v ∧ p.j = q.j ∧ p.t ≤ q.t

def Face.Refines (G F : Face) : Prop := ∀ ⦃p : Wall ℤ⦄, p ∈ F → ∃ q ∈ G, q.Thinner p

variable {F G H F' G' : Face}

@[refl] theorem Wall.Thinner.refl (p : Wall ℤ) : p.Thinner p := ⟨rfl, rfl, le_rfl⟩

theorem Wall.Thinner.trans {p q r : Wall ℤ} (h : p.Thinner q) (g : q.Thinner r) : p.Thinner r :=
  ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.trans g.2.2⟩

namespace Face

theorem Refines.of_subset (h : F ⊆ G) : G.Refines F :=
  fun p hp => ⟨p, h hp, .refl _⟩

@[refl] theorem Refines.refl (F : Face) : F.Refines F := .of_subset le_rfl

theorem Refines.trans (h : H.Refines G) (g : G.Refines F) : H.Refines F := by
  intro p hp
  obtain ⟨q, hq, e⟩ := g hp
  obtain ⟨r, hr, f⟩ := h hq
  exact ⟨r, hr, f.trans e⟩

@[simp] theorem refines_empty (F : Face) : F.Refines ∅ := .of_subset (Finset.empty_subset _)

@[simp] theorem rational_empty : Rational ∅ := by simp [Rational]

theorem Rational.subset (h : G.Rational) (hs : F ⊆ G) : F.Rational :=
  fun _ hp => h (hs hp)

@[simp] theorem cost_empty : cost ∅ = 0 := Finset.sum_empty

@[simp] theorem cost_singleton (p : Wall ℤ) : cost {p} = p.wt := Finset.sum_singleton _ _

variable [DecidableEq (Wall ℤ)]

theorem refines_insert (p : Wall ℤ) (F : Face) : Refines (insert p F) F :=
  .of_subset (Finset.subset_insert _ _)

theorem Refines.insert {p q : Wall ℤ} (h : G.Refines F) (ht : q.Thinner p) :
    Refines (insert q G) (insert p F) := by
  intro r hr
  rcases Finset.mem_insert.mp hr with rfl | hr
  · exact ⟨q, Finset.mem_insert_self .., ht⟩
  · obtain ⟨s, hs, g⟩ := h hr
    exact ⟨s, Finset.mem_insert_of_mem hs, g⟩

theorem Refines.union (h : G.Refines F) (h' : G'.Refines F') :
    Refines (G ∪ G') (F ∪ F') := by
  intro r hr
  rcases Finset.mem_union.mp hr with hr | hr
  · obtain ⟨s, hs, g⟩ := h hr
    exact ⟨s, Finset.mem_union_left _ hs, g⟩
  · obtain ⟨s, hs, g⟩ := h' hr
    exact ⟨s, Finset.mem_union_right _ hs, g⟩

@[simp] theorem rational_insert_iff {p : Wall ℤ} :
    Rational (insert p F) ↔ RatReal p.t ∧ F.Rational := by
  simp [Rational]

@[simp] theorem rational_union_iff :
    Rational (F ∪ G) ↔ F.Rational ∧ G.Rational := by
  simp [Rational, or_imp, forall_and]

theorem cost_insert {p : Wall ℤ} (h : p ∉ F) :
    cost (insert p F) = p.wt + F.cost := Finset.sum_insert h

theorem cost_union (h : Disjoint F G) : cost (F ∪ G) = F.cost + G.cost :=
  Finset.sum_union h

end Face

end OAI.NumberTheory.BSD.RADCOM
