module

public import OAI.NumberTheory.Langlands.AG.QC.Generated
public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.AG.QC.LocalTest
public import OAI.NumberTheory.Langlands.AG.QC.Spec
public import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# Generation: local criteria and finite subfamilies
-/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.QC

open Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k} {M : QC X}
variable {ι κ : Type*} {s : ι → M.Sec} {x : X A}

/-- Spanning an affine point. -/
def Spans (s : ι → M.Sec) (x : X A) : Prop :=
  Submodule.span A (Set.range fun i ↦ (s i).eval x) = ⊤

lemma Generates.spans (h : Generates s) (x : X A) : Spans s x := h x

namespace Spans

lemma of_mem {t : κ → M.Sec} (h : Spans s x)
    (hst : ∀ i, (s i).eval x ∈ Submodule.span A (Set.range fun j ↦ (t j).eval x)) :
    Spans t x :=
  top_unique (h.ge.trans (Submodule.span_le.mpr (Set.range_subset_iff.mpr hst)))

lemma mono {t : κ → M.Sec} (h : Spans s x) (hst : Set.range s ⊆ Set.range t) :
    Spans t x := by
  apply h.of_mem
  intro i
  obtain ⟨j, hj⟩ := hst (Set.mem_range_self i)
  rw [← hj]
  exact Submodule.subset_span ⟨j, rfl⟩

lemma map (h : Spans s x) (φ : A ⟶ B) : Spans s (X.map φ x) := by
  unfold Spans
  let S := Submodule.span B (Set.range fun i ↦ (s i).eval (X.map φ x))
  have hle : ⊤ ≤ S.comap (M.mapL φ (x := x) rfl) := by
    apply h.ge.trans
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change M.map φ rfl _ ∈ S
    rw [(s i).naturality]
    exact Submodule.subset_span ⟨i, rfl⟩
  apply top_unique
  rintro m -
  induction m using (M.isBC φ rfl).inductionOn with
  | mem => exact hle (Submodule.mem_top)
  | add _ _ ha hb => exact S.add_mem ha hb
  | smul _ _ ha => exact S.smul_mem _ ha

lemma of_local (h : ∀ (B : CommAlgCat.{0} k) [IsLocalRing B] (φ : A ⟶ B),
    Spans s (X.map φ x)) : Spans s x := by
  let S := Submodule.span A (Set.range fun i ↦ (s i).eval x)
  apply top_unique
  rintro m -
  suffices S.mkQ m = 0 from (Submodule.Quotient.mk_eq_zero S).mp this
  apply eq_of_local_test (A := A)
  intro B _ φ Q _ _ g
  let l := (M.isBC (x := x) φ rfl).lift (g.comp S.mkQ)
  have hl m : l (M.map φ rfl m) = g (S.mkQ m) :=
    (M.isBC φ rfl).lift_apply (g.comp S.mkQ) m
  have hz : ⊤ ≤ LinearMap.ker l := by
    apply (h B φ).ge.trans
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change l ((s i).eval (X.map φ x)) = 0
    have hi : S.mkQ ((s i).eval x) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨i, rfl⟩)
    rw [← (s i).naturality φ rfl, hl, hi, map_zero]
  rw [← hl, map_zero]
  exact hz Submodule.mem_top

lemma generates (h : Spans s x) :
    Generates (fun i ↦ (s i).pull (ofPoint x)) :=
  fun _ φ ↦ h.map φ

lemma finite (h : Spans s x) (hm : M.IsFinite) :
    ∃ t : Set ι, t.Finite ∧ Spans (fun i : t ↦ s i) x := by
  unfold Spans at h
  obtain ⟨u, hu, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (h.symm ▸ (hm x).fg_top)
  choose i hi using (show ∀ m : u, ∃ i, (s i).eval x = m from fun m ↦ hu m.property)
  refine ⟨_, Set.finite_range i, top_unique ((e.symm.trans h).ge.trans
    (Submodule.span_mono ?_))⟩
  intro m hm
  exact ⟨⟨_, Set.mem_range_self (f := i) ⟨m, hm⟩⟩, hi ⟨m, hm⟩⟩

end Spans

namespace Generates

lemma of_local (h : ∀ (A : CommAlgCat.{0} k) [IsLocalRing A] (x : X A), Spans s x) :
    Generates s :=
  fun _ _ ↦ Spans.of_local (fun _ _ _ ↦ h _ _)

lemma of_open (h : ∀ p : X.Pt, ∃ (Z : Space k) (j : Z ⟶ X),
    OpenImm j ∧ p ∈ Set.range (ptMap j) ∧ Generates (fun i ↦ (s i).pull j)) :
    Generates s := by
  apply of_local
  intro A _ x
  obtain ⟨Z, j, hj, hx, hg⟩ := h (point x (IsLocalRing.closedPoint A))
  obtain ⟨z, rfl⟩ := hj.exists_lift_localRing x hx
  exact hg z

lemma of_chart (h : ∀ p : X.Pt, ∃ c : Chart X, p ∈ c.range ∧ Spans s c.x) :
    Generates s := by
  apply of_open
  intro p
  obtain ⟨c, hp, hc⟩ := h p
  exact ⟨_, c.ι, c.openImm, by rwa [c.range_ptMap], hc.generates⟩

lemma finite_subset [IsScheme X] [CompactSpace X.Pt] (h : Generates s) (hm : M.IsFinite) :
    ∃ t : Set ι, t.Finite ∧ Generates (fun i : t ↦ s i) := by
  obtain ⟨cs, hcs⟩ := isCompact_univ.elim_finite_subcover Chart.range Chart.isOpen_range
    (fun p _ ↦ Set.mem_iUnion.mpr (Chart.cover (X := X) p))
  choose t ht ht' using fun c : Chart X ↦ (h.spans c.x).finite hm
  refine ⟨_, cs.finite_toSet.biUnion (fun c _ ↦ ht c), of_chart fun p ↦ ?_⟩
  obtain ⟨c, hc, hp⟩ := Set.mem_iUnion₂.mp (hcs (Set.mem_univ p))
  refine ⟨c, hp, (ht' c).mono ?_⟩
  rintro _ ⟨⟨i, hi⟩, rfl⟩
  exact ⟨⟨i, Set.mem_iUnion₂.mpr ⟨c, hc, hi⟩⟩, rfl⟩

lemma reindex (h : Generates s) (f : κ → ι) (hf : Function.Surjective f) :
    Generates (fun i ↦ s (f i)) := by
  apply h.mono
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, rfl⟩ := hf i
  exact ⟨j, rfl⟩

end Generates

lemma Generated.exists_finite [IsScheme X] [CompactSpace X.Pt]
    (h : M.Generated) (hm : M.IsFinite) :
    ∃ (d : ℕ) (s : Fin d → M.Sec), Generates s := by
  obtain ⟨t, ht, hg⟩ := h.generates.finite_subset hm
  let := ht.fintype
  exact ⟨_, _, hg.reindex _ (Fintype.equivFin t).symm.surjective⟩

lemma generated_spec (M : QC (Spec A)) : M.Generated := by
  have h : Spans (id : M.Sec → M.Sec) (𝟙 A) := by
    apply top_unique
    rintro m -
    exact Submodule.subset_span ⟨specSec m, M.specMap_id m⟩
  intro B x
  have := h.map x
  change Spans (M := M) (A := B) id (𝟙 A ≫ x) at this
  erw [Category.id_comp] at this
  exact this

lemma generated_affine (hx : IsAffine X) (M : QC X) : M.Generated := by
  obtain ⟨A, ⟨e⟩⟩ := hx
  have h : ((pull (e.inv ≫ e.hom)).obj M).Generated :=
    (generated_spec ((pull e.hom).obj M)).pull e.inv
  rw [e.inv_hom_id] at h
  exact h

end OAI.NumberTheory.Langlands.AG.QC
