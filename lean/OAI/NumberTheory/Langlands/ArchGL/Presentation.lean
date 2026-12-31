module

public import OAI.NumberTheory.Langlands.ArchGLBasic
public import OAI.NumberTheory.Langlands.ArchGL.BinaryInd
import OAI.NumberTheory.Langlands.ArchGL.Block
import OAI.NumberTheory.Langlands.HilbRep.Basic

/-!
# Ordered presentations

Convenience for handling one chosen order of the blocks.
Composition (via induction in stages) and singleton lemmas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL

variable {n : ℕ} (K : Type) [NontriviallyNormedField K]

/-- An ordered presentation of a bounded parameter. -/
structure Presentation (n : ℕ) where
  idx : Type
  [fin : Fintype idx]
  [ord : LinearOrder idx]
  b : idx → ArchBlock
  degree : ∀ i, (b i).degree = absDegree K
  unitary : ∀ i, (b i).Unitary
  dim : ∑ i, (b i).dim = n

attribute [instance] Presentation.fin Presentation.ord

variable {K}

namespace Presentation

variable (x : Presentation K n)

abbrev parts := shape x.b x.dim

def labels := Finset.univ.val.map x.b

@[simp] lemma mem_labels (b : ArchBlock) : b ∈ x.labels ↔ ∃ i, x.b i = b := by simp [labels]

lemma labels_eq : x.labels = ∑ i, ({x.b i} : Multiset ArchBlock) := by
  unfold labels Finset.sum
  rw [← Multiset.sum_map_singleton (s := Finset.univ.val.map x.b), Multiset.map_map]
  rfl

variable [LocalFld K] [IsArch K]

abbrev blocks (i : x.idx) := (x.b i).rep K
abbrev rep := x.parts.parInd x.blocks

lemma of_rep : Of x.rep x.labels := of_induce x.b x.dim x.degree x.unitary

end Presentation

section Join

variable {ι : Type} [Fintype ι] [LinearOrder ι]
  (s : Blocks n ι) (x : ∀ i, Presentation K (s.size i))

abbrev join : Presentation K n where
  idx := Blocks.RefIdx (fun i => (x i).idx)
  b j := (x j.1).b j.2
  degree j := (x j.1).degree j.2
  unitary j := (x j.1).unitary j.2
  dim := (s.refine (fun i => (x i).parts)).total

lemma labels_join : (join s x).labels = ∑ i, (x i).labels := by
  simp_rw [Presentation.labels_eq]
  exact Blocks.RefIdx.sum_eq _

lemma iso_join [LocalFld K] [IsArch K] [HasArchTower] :
    (s.parInd fun i => (x i).rep).IsIso (join s x).rep :=
  (s.towerProps K).parInd_stages (fun i => (x i).parts) (fun i => (x i).blocks)

end Join

variable [LocalFld K] [IsArch K]

lemma Of.presentation {π : Rep K n} {A} (h : Of π A) :
    ∃ x : Presentation K n, x.labels = A ∧ π.IsIso x.rep := by
  obtain ⟨hv, ι, _, _, b, hd, rfl, hi⟩ := h
  change π.IsIso ((shape b hd).parInd fun i => (b i).rep K) at hi
  exact ⟨⟨ι, b, fun i => hv.degree _ (by simp), fun i => hv.unitary _ (by simp), hd⟩, rfl, hi⟩

lemma presentation {π : Rep K n} (h : π.ArchTempered) :
    ∃ x : Presentation K n, π.IsIso x.rep := by
  obtain ⟨_, h⟩ := h
  obtain ⟨x, -, hi⟩ := h.presentation
  exact ⟨_, hi⟩

variable [HasArchTower]

/-- Tempered parameters combine by induction. -/
lemma parInd_of {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
    {π : ∀ i, Rep K (s.size i)} {A : ι → Multiset ArchBlock}
    (h : ∀ i, Of (π i) (A i)) : Of (s.parInd π) (∑ i, A i) := by
  choose x hx hi using fun i => (h i).presentation
  have e := ((s.towerProps K).parInd_iso _ _ hi).trans (iso_join s x)
  have he : (join s x).labels = ∑ i, A i := (labels_join s x).trans (by simp only [hx])
  rw [← he]
  exact (join s x).of_rep.congr e.symm

lemma of_block (b : ArchBlock) (hd : b.degree = absDegree K) (hu : b.Unitary) :
    Of (b.rep K) {b} := by
  let x : Presentation K b.dim := ⟨Unit, fun _ => b, fun _ => hd, fun _ => hu, by simp⟩
  have : x.labels = {b} := by simp [Presentation.labels_eq, x]
  rw [← this]
  exact x.of_rep.congr (single_iso (b.rep K) (block_unitary _ hd hu))

lemma Of.iso_block {b : ArchBlock} {π : Rep K b.dim} (h : Of π {b}) :
    π.IsIso (b.rep K) := by
  have hu := block_unitary b (h.valid.degree _ (by simp)) (h.valid.unitary _ (by simp))
  obtain ⟨x, hx, h⟩ := h.presentation
  have hc := congrArg Multiset.card hx
  simp [Presentation.labels] at hc
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hc
  refine h.trans ((x.parts.towerProps K).parInd_singleton _ _ (fun i => ?_) (fun k => hu k))
  have hb : x.b i ∈ x.labels := by simp
  rw [hx, Multiset.mem_singleton] at hb
  exact congrArg (fun b : ArchBlock => graded (b.rep K)) hb

end OAI.NumberTheory.Langlands.ArchGL
