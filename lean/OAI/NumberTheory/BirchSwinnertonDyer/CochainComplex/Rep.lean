module
public import OAI.NumberTheory.BirchSwinnertonDyer.ClassesHom

/-!
# Representatives of cohomology classes through a functor

`K.IsRep F i x c` says that `x : W ⟶ F(Kⁱ)` represents
`c : W ⟶ F(Hⁱ K)`. We use this when F is exact
(some properties make sense for any F). Advantage over
`clsHom` on the complex mapped by F: no homology conversion
iso juggling.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CochainComplex
open _root_.CategoryTheory CategoryTheory Category Limits Preadditive _root_.HomologicalComplex HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  (K : CochainComplex C ℤ) (F : C ⥤ D) (i : ℤ) {W W' : D}

def IsRep (x : W ⟶ F.obj (K.X i)) (c : W ⟶ F.obj (K.homology i)) : Prop :=
  x ≫ F.map (K.pOpcycles i) = c ≫ F.map (K.homologyι i)

lemma isRep_clsHom {S : C} (a : S ⟶ K.X i) (ha : a ≫ K.d i (i+1) = 0) :
    K.IsRep F i (F.map a) (F.map (K.clsHom i a ha)) := by
  rw [IsRep, ← F.map_comp, ← F.map_comp, clsHom_homologyι]

lemma isRep_cycles :
    K.IsRep F i (F.map (K.iCycles i)) (F.map (K.homologyπ i)) := by
  simp [IsRep, ← Functor.map_comp]

variable {K F i} {L : CochainComplex C ℤ}

variable {x y : W ⟶ F.obj (K.X i)} {c d : W ⟶ F.obj (K.homology i)}

namespace IsRep

@[reassoc] lemma eq (h : K.IsRep F i x c) :
    x ≫ F.map (K.pOpcycles i) = c ≫ F.map (K.homologyι i) := h

lemma comp (h : K.IsRep F i x c) (a : W' ⟶ W) :
    K.IsRep F i (a ≫ x) (a ≫ c) := by
  rw [IsRep, assoc, h.eq, assoc]

lemma of_epi (a : W' ⟶ W) [Epi a] (h : K.IsRep F i (a ≫ x) (a ≫ c)) :
    K.IsRep F i x c := by
  rw [IsRep, ← cancel_epi a, ← assoc, h.eq, assoc]

lemma map (h : K.IsRep F i x c) (f : K ⟶ L) :
    L.IsRep F i (x ≫ F.map (f.f i)) (c ≫ F.map (homologyMap f i)) := by
  rw [IsRep, assoc, assoc, ← F.map_comp, ← F.map_comp, ← p_opcyclesMap,
    homologyι_naturality, F.map_comp, F.map_comp, h.eq_assoc]

lemma natural (h : K.IsRep F i x c) {G : C ⥤ D} (α : F ⟶ G) :
    K.IsRep G i (x ≫ α.app _) (c ≫ α.app _) := by
  rw [IsRep, assoc, assoc, ← α.naturality, ← α.naturality, h.eq_assoc]

lemma unique [F.PreservesMonomorphisms] (h : K.IsRep F i x c) (k : K.IsRep F i x d) :
    c = d := by
  rw [← cancel_mono (F.map (K.homologyι i)), ← h.eq, ← k.eq]

section
variable [Preadditive D]

lemma zero : K.IsRep F i (0 : W ⟶ _) 0 := by simp [IsRep]

lemma add (h : K.IsRep F i x c) (k : K.IsRep F i y d) :
    K.IsRep F i (x+y) (c+d) := by simp [IsRep, h.eq, k.eq]

lemma neg (h : K.IsRep F i x c) : K.IsRep F i (-x) (-c) := by simp [IsRep, h.eq]

lemma sub (h : K.IsRep F i x c) (k : K.IsRep F i y d) :
    K.IsRep F i (x-y) (c-d) := by simp [IsRep, h.eq, k.eq]

lemma smul {R : Type*} [Semiring R] [Linear R D] (h : K.IsRep F i x c) (r : R) :
    K.IsRep F i (r • x) (r • c) := by simp [IsRep, h.eq]

lemma sum {ι : Type*} (s : Finset ι)
    {x : ι → (W ⟶ F.obj (K.X i))} {c : ι → (W ⟶ F.obj (K.homology i))}
    (h : ∀ j ∈ s, K.IsRep F i (x j) (c j)) :
    K.IsRep F i (∑ j ∈ s, x j) (∑ j ∈ s, c j) := by
  rw [IsRep, sum_comp, sum_comp]
  exact Finset.sum_congr rfl fun j hj => (h j hj).eq

variable [F.PreservesZeroMorphisms]

lemma closed (h : K.IsRep F i x c) (j : ℤ) :
    x ≫ F.map (K.d i j) = 0 := by
  rw [← K.p_fromOpcycles i j, F.map_comp, h.eq_assoc, ← F.map_comp]
  simp

lemma boundary (j : ℤ) (z : W ⟶ F.obj (K.X j)) :
    K.IsRep F i (z ≫ F.map (K.d j i)) 0 := by
  simp [IsRep, ← F.map_comp]

lemma add_boundary (h : K.IsRep F i x c) (j : ℤ) (z : W ⟶ F.obj (K.X j)) :
    K.IsRep F i (x + z ≫ F.map (K.d j i)) c := by
  simpa using h.add (boundary j z)

lemma sub_boundary (h : K.IsRep F i x c) (j : ℤ) (z : W ⟶ F.obj (K.X j)) :
    K.IsRep F i (x - z ≫ F.map (K.d j i)) c := by
  simpa using h.sub (boundary j z)

end
end IsRep

section lifts
variable [Preadditive D] [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]

lemma exists_cycle_rep (hx : x ≫ F.map (K.d i (i+1)) = 0) :
    ∃ a : W ⟶ F.obj (K.cycles i), a ≫ F.map (K.iCycles i) = x := by
  obtain ⟨a, e⟩ := KernelFork.IsLimit.lift'
    (isLimitForkMapOfIsLimit' F _ (K.cyclesIsKernel i (i+1) (by simp))) x hx
  exact ⟨a, e⟩

lemma exists_isRep (hx : x ≫ F.map (K.d i (i+1)) = 0) :
    ∃ c, K.IsRep F i x c := by
  obtain ⟨a, rfl⟩ := exists_cycle_rep hx
  exact ⟨_, (K.isRep_cycles F i).comp a⟩

lemma IsRep.factors (h : K.IsRep F i x c) :
    ∃ a : W ⟶ F.obj (K.cycles i),
      a ≫ F.map (K.iCycles i) = x ∧ a ≫ F.map (K.homologyπ i) = c := by
  obtain ⟨a, rfl⟩ := exists_cycle_rep (h.closed (i+1))
  exact ⟨a, rfl, ((K.isRep_cycles F i).comp a).unique h⟩

lemma IsRep.of_map (f : K ⟶ L) [Mono (F.map (homologyMap f i))]
    (hx : x ≫ F.map (K.d i (i+1)) = 0)
    (h : L.IsRep F i (x ≫ F.map (f.f i)) (c ≫ F.map (homologyMap f i))) :
    K.IsRep F i x c := by
  obtain ⟨b, hb⟩ := exists_isRep hx
  rw [← (cancel_mono _).mp ((hb.map f).unique h)]
  exact hb

lemma IsRep.of_mono (f : K ⟶ L) [Mono (F.map (homologyMap f i))]
    [Mono (F.map (f.f (i+1)))]
    (h : L.IsRep F i (x ≫ F.map (f.f i)) (c ≫ F.map (homologyMap f i))) :
    K.IsRep F i x c := by
  refine h.of_map f ?_
  rw [← cancel_mono (F.map (f.f (i+1))), assoc, ← F.map_comp, ← f.comm, F.map_comp,
    ← assoc, h.closed, zero_comp]

end lifts

variable [Abelian D]

lemma exists_rep [F.PreservesEpimorphisms] (c : W ⟶ F.obj (K.homology i)) :
    ∃ (A : D) (e : A ⟶ W) (_ : Epi e) (x : A ⟶ F.obj (K.X i)),
      K.IsRep F i x (e ≫ c) := by
  obtain ⟨A, e, he, a, ha⟩ := surjective_up_to_refinements_of_epi (F.map (K.homologyπ i)) c
  exact ⟨A, e, he, _, ha.symm ▸ (K.isRep_cycles F i).comp a⟩

lemma IsRep.exists_boundary [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : K.IsRep F i x 0) (j : ℤ) (eji : j+1=i) :
    ∃ (A : D) (e : A ⟶ W) (_ : Epi e) (z : A ⟶ F.obj (K.X j)),
      e ≫ x = z ≫ F.map (K.d j i) := by
  have e : ExactPair (K.d j i) (K.pOpcycles i) :=
    .of_isCokernel _ (K.opcyclesIsCokernel j i ((ComplexShape.up ℤ).prev_eq' eji))
  exact (e.map F).exact.exact_up_to_refinements x (h.eq.trans zero_comp)

end OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex
