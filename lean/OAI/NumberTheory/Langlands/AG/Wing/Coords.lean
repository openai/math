module

public import OAI.NumberTheory.Langlands.AG.ProjSpace.Lift
public import OAI.NumberTheory.Langlands.AG.QC.Sec.SecLinear

/-!
# Coordinates for ratios

Spanning section tuples, equivalence and extension/drop of a zero coordinate.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Wing
open QC

variable {k : Type} [CommRing k] {X Y Z : Space k} {ι : Type}

/-- Spanning tuple. -/
structure Coords (X : Space k) (ι : Type) where
  L : Line X
  v : ι → L.sheaf.Sec
  span : ∀ ⦃A⦄ (x : X A), Submodule.span A (Set.range fun i => (v i).eval x) = ⊤

namespace Coords

variable (a b : Coords X ι)

/-- Two tuples are isomorphic. -/
def Same : Prop := ∃ e : a.L.sheaf ≅ b.L.sheaf, ∀ i, Sec.map e.hom (a.v i) = b.v i

@[refl] lemma Same.refl : a.Same a := ⟨.refl _,fun _ => rfl⟩

variable {a b} in
@[symm] lemma Same.symm (h : a.Same b) : b.Same a := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.symm,fun i => by rw [← he]; exact Sec.map_inv_hom ..⟩

variable {a b} in
lemma Same.trans {c} (h : a.Same b) (h' : b.Same c) : a.Same c := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := h'
  exact ⟨e ≪≫ f,fun i => by rw [Iso.trans_hom, Sec.map_comp, he, hf]⟩

def pull (f : Y ⟶ X) : Coords Y ι where
  L := a.L.pull f
  v i := (a.v i).pull f
  span _ x := a.span (f.app x)

variable {a b} in
lemma Same.pull (h : a.Same b) (f : Y ⟶ X) : (a.pull f).Same (b.pull f) := by
  obtain ⟨e,he⟩ := h
  exact ⟨(QC.pull f).mapIso e,fun i => congrArg (Sec.pull f) (he i)⟩

def map (f : X ⟶ Y) : X ⟶ ProjSpace Y ι :=
  ProjSpace.lift f a.L a.v a.span

@[reassoc (attr := simp)] lemma map_π (f : X ⟶ Y) : a.map f ≫ ProjSpace.π Y ι = f := rfl

def univ (X : Space k) (ι : Type) : Coords (ProjSpace X ι) ι where
  L := ProjSpace.O1 X ι
  v := ProjSpace.coord X
  span _ x := ProjSpace.span_coord x

lemma univ_map (f : X ⟶ Y) : ((univ Y ι).pull (a.map f)).Same a :=
  ⟨ProjSpace.liftIso f a.L a.v a.span, ProjSpace.liftIso_hom_coord f a.L a.v a.span⟩

lemma ext {f g : Y ⟶ ProjSpace X ι} (h : f ≫ ProjSpace.π X ι = g ≫ ProjSpace.π X ι)
    (hv : ((univ X ι).pull f).Same ((univ X ι).pull g)) : f = g :=
  hv.elim (ProjSpace.hom_ext h)

/-- Add a zero coordinate. -/
def pad : Coords X (Option ι) where
  L := a.L
  v i := i.elim 0 a.v
  span _ x := top_unique <| a.span x ▸ Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨some i,rfl⟩)

lemma pad_pull (f : Y ⟶ X) : (a.pad.pull f).Same (a.pull f).pad :=
  ⟨.refl _,by rintro (_|_) <;> rfl⟩

variable {a b}

lemma Same.pad (h : a.Same b) : a.pad.Same b.pad := by
  obtain ⟨e,he⟩ := h
  refine ⟨e, ?_⟩
  rintro (_|i)
  · exact Sec.map_zero_sec _
  · exact he i

lemma Same.of_pad (h : a.pad.Same b.pad) : a.Same b := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun i => he (some i)⟩

lemma Same.eq_zero (h : a.Same b) {i : ι} (hv : a.v i = 0) : b.v i = 0 := by
  obtain ⟨e,he⟩ := h
  rw [← he, hv, Sec.map_zero_sec]

variable (c : Coords X (Option ι))

/-- Drop a zero coordinate. -/
def drop (h : c.v none = 0) : Coords X ι where
  L := c.L
  v i := c.v (some i)
  span _ x := by
    apply top_unique
    rw [← c.span x, Submodule.span_le]
    rintro _ ⟨_|i,rfl⟩
    · dsimp only
      rw [h]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨i,rfl⟩

lemma drop_pad (h : c.v none = 0) : (c.drop h).pad.Same c :=
  ⟨.refl _,by rintro (_|i); exact h.symm; rfl⟩

end Coords
end OAI.NumberTheory.Langlands.AG.Wing
