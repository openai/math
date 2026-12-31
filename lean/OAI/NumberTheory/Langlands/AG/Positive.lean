module

public import OAI.NumberTheory.Langlands.AG.AffineLocus
public import OAI.NumberTheory.Langlands.AG.QC.Spans

/-!
# Elementary positivity
-/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space QC

variable {k : Type} [CommRing k] {X Y : Space k} {ξ η : Pic X} {L M : Line X}
variable {n : ℤ}

namespace Pic

/-- Generated class. -/
def Free (ξ : Pic X) : Prop := ∀ p : X.Pt, ∃ U, ξ.Cut U ∧ p ∈ U

/-- Locally positive: covered by affine cuts by positive powers.
Does not assume qc or scheme. -/
def Positive (ξ : Pic X) : Prop :=
  ∀ p : X.Pt, ∃ U, ξ.PCut U ∧ p ∈ U ∧ AffineLocus U

/-- Ample class. -/
structure IsAmple (ξ : Pic X) : Prop where
  scheme : IsScheme X
  compact : CompactSpace X.Pt
  positive : ξ.Positive

lemma free_cls : Free L.cls ↔ L.sheaf.Generated := by
  rw [L.generated_iff]
  constructor
  · intro h p
    obtain ⟨U, hu, hp⟩ := h p
    obtain ⟨s, rfl⟩ := cut_cls.mp hu
    exact ⟨s, hp⟩
  · intro h p
    obtain ⟨s, hp⟩ := h p
    exact ⟨_, s.cut, hp⟩

lemma Free.add (h : ξ.Free) (h' : η.Free) : (ξ + η).Free := by
  intro p
  obtain ⟨_, hu, hp⟩ := h p
  obtain ⟨_, hv, hp'⟩ := h' p
  exact ⟨_, hu.add hv, hp, hp'⟩

lemma Free.pull (h : ξ.Free) (f : Y ⟶ X) : Free (Pic.pull f ξ) := by
  intro p
  obtain ⟨_, hu, hp⟩ := h (ptMap f p)
  exact ⟨_, hu.pull f, hp⟩

lemma free_affine (hx : IsAffine X) (ξ : Pic X) : ξ.Free := by
  induction ξ
  exact free_cls.mpr (generated_affine hx _)

lemma free_zero : Free (0 : Pic X) :=
  (show (0 : Pic (Spec (CommAlgCat.of k k))).Free from free_affine (.spec _) _).pull
    (toPt X ≫ (ptIso k).hom)

lemma isAmple_cls : IsAmple L.cls ↔ Ample L := by
  constructor
  · intro h
    refine ⟨h.scheme, h.compact, fun p ↦ ?_⟩
    obtain ⟨U, hu, hp, ha⟩ := h.positive p
    obtain ⟨n, s, hn, rfl⟩ := pCut_cls.mp hu
    exact ⟨n, s, hn, hp, ha.affine⟩
  · intro h
    refine ⟨h.isScheme, h.compact, fun p ↦ ?_⟩
    obtain ⟨n, s, hn, hp, ha⟩ := h.cover p
    have hu := pCut_cls.mpr ⟨n, s, hn, rfl⟩
    exact ⟨_, hu, hp, hu.isOpen, ha⟩

lemma positive_pos_iff (hn : 0 < n) : Positive (n • ξ) ↔ Positive ξ := by
  simp only [Positive, PCut.pos_iff hn]

lemma isAmple_pos_iff (hn : 0 < n) : IsAmple (n • ξ) ↔ IsAmple ξ :=
  ⟨fun h ↦ ⟨h.scheme, h.compact, (positive_pos_iff hn).mp h.positive⟩,
   fun h ↦ ⟨h.scheme, h.compact, (positive_pos_iff hn).mpr h.positive⟩⟩

lemma Positive.pull_affine (h : ξ.Positive) {f : Y ⟶ X} (hf : Affine f) :
    Positive (Pic.pull f ξ) := by
  intro p
  obtain ⟨_, hu, hp, ha⟩ := h (ptMap f p)
  exact ⟨_, hu.pull f, hp, ha.preimage hf⟩

section

variable [TargetLocal (k := k) Affine]

lemma Positive.add_of_cover (h : ξ.Positive) (h' : ∀ p : X.Pt, ∃ U, η.PCut U ∧ p ∈ U) :
    Positive (ξ + η) := by
  intro p
  obtain ⟨_, hu, hp, ha⟩ := h p
  obtain ⟨_, hv, hp'⟩ := h' p
  exact ⟨_, hu.add hv, ⟨hp, hp'⟩, ha.inter_pCut hv⟩

lemma Positive.add (h : ξ.Positive) (h' : η.Positive) : Positive (ξ + η) :=
  h.add_of_cover fun p ↦ (h' p).imp fun _ h ↦ ⟨h.1, h.2.1⟩

lemma Positive.add_free (h : ξ.Positive) (h' : η.Free) : Positive (ξ + η) :=
  h.add_of_cover fun p ↦ (h' p).imp fun _ h ↦ ⟨h.1.pCut, h.2⟩

lemma IsAmple.add (h : ξ.IsAmple) (h' : η.IsAmple) : IsAmple (ξ + η) :=
  ⟨h.scheme, h.compact, h.positive.add h'.positive⟩

lemma IsAmple.add_free (h : ξ.IsAmple) (h' : η.Free) : IsAmple (ξ + η) :=
  ⟨h.scheme, h.compact, h.positive.add_free h'⟩

lemma isAmple_affine (hx : IsAffine X) (ξ : Pic X) : ξ.IsAmple := by
  refine ⟨hx.scheme, ⟨(AffineLocus.univ.mpr hx).isCompact⟩, fun p ↦ ?_⟩
  obtain ⟨_, hu, hp⟩ := free_affine hx ξ p
  exact ⟨_, hu.pCut, hp, hu.pCut.affineLocus hx⟩

end
end Pic

lemma compact_dom_of_cover [CompactSpace X.Pt] (f : Y ⟶ X)
    (h : ∀ p : X.Pt, ∃ U : Set X.Pt, IsOpen U ∧ p ∈ U ∧ IsCompact (ptMap f ⁻¹' U)) :
    CompactSpace Y.Pt := by
  choose U ho hp hc using h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hp p⟩)
  have := s.finite_toSet.isCompact_biUnion (fun p _ ↦ hc p)
  simp only [Finset.mem_coe] at this
  rw [← Set.preimage_iUnion₂, Set.univ_subset_iff.mp hs, Set.preimage_univ] at this
  exact ⟨this⟩

lemma Pic.IsAmple.pull_affine (h : ξ.IsAmple) {f : Y ⟶ X} (hf : Affine f) :
    (Pic.pull f ξ).IsAmple := by
  have := h.scheme
  have := h.compact
  have hr : Representable f := fun _ _ _ _ _ sq ↦ (hf sq).scheme
  refine ⟨hr.scheme, compact_dom_of_cover f fun p ↦ ?_, h.positive.pull_affine hf⟩
  obtain ⟨_, hu, hp, ha⟩ := h.positive p
  exact ⟨_, hu.isOpen, hp, (ha.preimage hf).isCompact⟩

/-- Compactness for a local criterion stable under multiples of the degree. -/
lemma uniform_positive_degree {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {P : ℤ → α → Prop}
    (local_good : ∀ p, ∃ (m : ℤ) (U : Set α), 0 < m ∧ IsOpen U ∧ p ∈ U ∧
      ∀ n : ℤ, 0 < n → m ∣ n → ∀ x ∈ U, P n x) :
    ∃ n, 0 < n ∧ ∀ x, P n x := by
  choose m U hm ho hp h using local_good
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hp p⟩)
  have hn := Finset.prod_pos (s := s) (fun p _ ↦ hm p)
  refine ⟨_, hn, fun x ↦ ?_⟩
  obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact h p _ hn (Finset.dvd_prod_of_mem m hp) x hx

lemma Pic.IsAmple.uniform (h : ξ.IsAmple) :
    ∃ n : ℤ, 0 < n ∧ ∀ p : X.Pt, ∃ U, (n • ξ).Cut U ∧ p ∈ U ∧ AffineLocus U := by
  have := h.compact
  apply uniform_positive_degree
  intro p
  obtain ⟨U, ⟨m, hm, hu⟩, hp, ha⟩ := h.positive p
  exact ⟨m, U, hm, hu.isOpen, hp, fun _ hn hd _ hx ↦ ⟨U, hu.dvd hm hn hd, hx, ha⟩⟩

lemma Ample.exists_cover (h : Ample L) :
    ∃ (n : ℤ) (d : ℕ) (s : Fin d → (L.pow n).sheaf.Sec),
      0 < n ∧ Generates s ∧ ∀ i, IsAffine (s i).away.space := by
  have := h.compact
  obtain ⟨n, hn, h'⟩ := (Pic.isAmple_cls.mpr h).uniform
  rw [← L.cls_pow] at h'
  choose U hu hp ha using h'
  choose s hs using (fun p ↦ Pic.cut_cls.mp (hu p))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun p ↦ (hu p).isOpen)
    (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hp p⟩)
  have hg : Generates (fun p : t ↦ s p) := by
    rw [Line.generates_iff]
    intro x
    obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact ⟨⟨p, hp⟩, (hs p).symm ▸ hx⟩
  refine ⟨n, _, _, hn, hg.reindex _ (Fintype.equivFin t).symm.surjective, fun _ ↦ ?_⟩
  rw [Sec.away, hs]
  exact (ha _).affine

lemma ample_iso (h : Ample L) (e : L.sheaf ≅ M.sheaf) : Ample M := by
  rwa [← Pic.isAmple_cls, ← Line.cls_eq e, Pic.isAmple_cls]

lemma ample_pow_iff (hn : 0 < n) : Ample (L.pow n) ↔ Ample L := by
  rw [← Pic.isAmple_cls, L.cls_pow, Pic.isAmple_pos_iff hn, Pic.isAmple_cls]

end OAI.NumberTheory.Langlands.AG
