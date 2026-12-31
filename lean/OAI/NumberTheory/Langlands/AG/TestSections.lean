module

public import OAI.NumberTheory.Langlands.AG.MoreEmbedding
public import OAI.NumberTheory.Langlands.AG.Probe

/-!
# Finite tests by section ratios

A criterion ensuring that sufficiently inclusive finite linear systems
give immersions.
-/

@[expose] public section

open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.AG

open QC Space

variable {k : Type} [CommRing k] {X Y U : Space k} {f : X ⟶ Y} {D : Space k → Prop}
  {L M : Line X}

lemma QC.Sec.bijective_coeff (s : L.sheaf.Sec) {i : U ⟶ X}
    (hs : Set.range (ptMap i) ⊆ s.nonvanishing) :
    Function.Bijective (Sec.map (s.pull i).hom) := by
  have h : (s.pull i).nonvanishing = Set.univ := by
    rw [Sec.nonvanishing_pull _ L.isLine.isBundle, Set.preimage_eq_univ_iff]
    exact hs
  have : IsIso (s.pull i).hom := Sec.isIso_hom_of_univ (L := L.pull i) _ h
  exact Sec.bijective_map _

namespace Tests

/-- The ratios with denominator `s` detect immersions: on any sub-open of
`s ≠ 0`, a morphism into a test affine through which all the ratios
factor is an immersion. -/
def Test (f : X ⟶ Y) (D : Space k → Prop) (L : Line X) (S : Set L.sheaf.Sec)
    (s : L.sheaf.Sec) : Prop :=
  ∀ ⦃T V : Space k⦄ (i : T ⟶ X) (a : T ⟶ V) (b : V ⟶ Y),
    OpenImm i → Set.range (ptMap i) ⊆ s.nonvanishing →
    IsAffine V → D V → a ≫ b = i ≫ f →
    (∀ t ∈ S, ∃ g, (Sec.pullAlgHom a g).map (s.pull i).hom = t.pull i) →
    Immersion a

def locus (f : X ⟶ Y) (D : Space k → Prop) (L : Line X) (S : Set L.sheaf.Sec) : Set X.Pt :=
  {p | ∃ s ∈ S, Test f D L S s ∧ p ∈ s.nonvanishing}

def Works (f : X ⟶ Y) (D : Space k → Prop) (L : Line X) (p : X.Pt) : Prop :=
  ∃ S, S.Finite ∧ p ∈ locus f D L S

lemma locus_mono : Monotone (locus f D L) := by
  rintro S T h p ⟨s, hs, ht, hp⟩
  refine ⟨s, h hs, ?_, hp⟩
  exact fun _ _ i a b hi hr hv hd he hg =>
    ht i a b hi hr hv hd he (fun _ hu => hg _ (h hu))

lemma isOpen_locus (S) : IsOpen (locus f D L S) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨s, hs, ht, hp⟩
  exact ⟨_, fun _ h => ⟨s, hs, ht, h⟩, s.isOpen_nonvanishing L.isLine.isBundle, hp⟩

lemma exists_tests [CompactSpace X.Pt] (h : ∀ p, Works f D L p) :
    ∃ (d : ℕ) (s : Fin d → L.sheaf.Sec), ∀ p, p ∈ locus f D L (Set.range s) := by
  choose S hfin hl using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p => locus f D L (S p)) (fun p => isOpen_locus _)
    (fun p _ => Set.mem_iUnion.mpr ⟨p, hl p⟩)
  have hu : (⋃ p ∈ t, S p).Finite := t.finite_toSet.biUnion (fun p _ => hfin p)
  have := hu.fintype
  obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥(⋃ p ∈ t, S p)
  refine ⟨d, Subtype.val ∘ e.symm, fun p => ?_⟩
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe]
  obtain ⟨q, hq, hp⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  exact locus_mono (Set.subset_biUnion_of_mem hq) hp

def Denominator (j : U ⟶ X) {ι : Type} (g : ι → (unit U).Sec) (L : Line X)
    (W : Set X.Pt) : Prop :=
  ∃ s : L.sheaf.Sec, W ⊆ s.nonvanishing ∧ s.nonvanishing ⊆ Set.range (ptMap j) ∧
    ∀ r, ∃ t : L.sheaf.Sec, (g r).map (s.pull j).hom = t.pull j

/-- Sufficient ratios on a probing open give tests. -/
lemma works_probe {j : U ⟶ X} (hj : OpenImm j) (hp : HasProbe (j ≫ f) D) :
    ∃ (ι : Type) (_ : Finite ι) (g : ι → (unit U).Sec), ∀ L p,
      Denominator j g L {p} → Works f D L p := by
  obtain ⟨ι, hι, g, hg⟩ := hp
  refine ⟨ι, hι, g, ?_⟩
  rintro L p ⟨s, hp, hs, ht⟩
  choose t ht using ht
  refine ⟨_, (Set.finite_range t).insert s, s, Set.mem_insert .., ?_, hp rfl⟩
  intro T V i a b hi hr hv hd he hlift
  obtain ⟨l, rfl⟩ := hj.exists_lift i (hr.trans hs)
  have := hj.mono
  apply hg l a b hi.of_comp hv hd (he.trans (Category.assoc ..))
  intro r
  obtain ⟨w, hw⟩ := hlift (t r) (Set.mem_insert_of_mem _ (Set.mem_range_self _))
  refine ⟨w, (s.bijective_coeff hr).injective ?_⟩
  exact (congrArg (Sec.pull l) (ht r)).trans hw.symm

variable {j : U ⟶ X} {ι : Type} {g : ι → (unit U).Sec}

lemma Denominator.grow (h : Denominator j g L (Set.range (ptMap j)))
    {p : X.Pt} (hp : p ∈ Set.range (ptMap j)) {v : M.sheaf.Sec} (hv : p ∈ v.nonvanishing)
    {N : Line X} (e : L.sheaf.tensor M.sheaf ≅ N.sheaf) :
    Denominator j g N {p} := by
  obtain ⟨s, hs, hs', ht⟩ := h
  let a := v.right _ ≫ e.hom
  refine ⟨s.map a, ?_⟩
  have he : (s.map a).nonvanishing = s.nonvanishing ∩ v.nonvanishing := by
    rw [Sec.map_comp, Sec.nonvanishing_map_iso, Sec.map_right,
      Sec.nonvanishing_tensor _ _ M.isLine.isBundle]
  rw [he]
  refine ⟨Set.singleton_subset_iff.mpr ⟨hs hp, hv⟩, Set.inter_subset_left.trans hs', fun r => ?_⟩
  obtain ⟨t, ht⟩ := ht r
  refine ⟨t.map a, Sec.ext fun A x => ?_⟩
  change ((g r).eval x : A) • a.app (j.app x) (s.eval _) = a.app _ _
  refine (a.app_smul (j.app x) (show A from (g r).eval x) (s.eval _)).symm.trans ?_
  exact congrArg (a.app _) (congrArg (fun z => z.eval x) ht)

lemma denominator_cut [Finite ι] (se : SectionExtension X) (hj : OpenImm j)
    (hc : L.cls.Cut (Set.range (ptMap j))) (g : ι → (unit U).Sec) :
    ∃ n, Denominator j g (L.pow n) (Set.range (ptMap j)) := by
  obtain ⟨s, hs⟩ := se hj hc
  suffices ∀ᶠ n in atTop, Denominator j g (L.pow n) (Set.range (ptMap j)) from this.exists
  filter_upwards [hs.away, eventually_all.mpr (fun r => hs.extend (F := unit X) (g r))]
    with n hn he
  refine ⟨s n, hn.ge, hn.le, fun r => ?_⟩
  obtain ⟨v, hv⟩ := he r
  let a := (tensorLid (L.pow n).sheaf).hom
  refine ⟨Sec.map a v, Sec.ext fun A x =>
    (tensorLid_hom_tmul (x := j.app x) ((g r).eval x) ((s n).eval _)).symm.trans ?_⟩
  exact congrArg (a.app _) (congrArg (fun z => z.eval x) hv.symm)

variable [AmpleAPI]

lemma eventually_works_cut (ha : Ample L)
    (hj : OpenImm j) (hc : M.cls.Cut (Set.range (ptMap j))) (hp : HasProbe (j ≫ f) D) :
    ∀ᶠ n in atTop, ∀ p ∈ Set.range (ptMap j), Works f D (L.pow n) p := by
  have := ha.qcSepScheme
  obtain ⟨ι, hι, g, hg⟩ := works_probe hj hp
  obtain ⟨m, hm⟩ := denominator_cut (sectionExtension X) hj hc g
  let P := M.pow m
  have hf : P.dual.sheaf.IsFinite := fun _ x => (P.dual.isLine x).finite
  filter_upwards [SectionExtension.eventually_generated (sectionExtension X) ha hf] with n hn p hp
  let Q := P.dual.mul (L.pow n)
  have hq : Q.sheaf.Generated := hn
  obtain ⟨v, hv⟩ := hq.generates.exists_nonvanishing p
  have he : (P.mul Q).cls = (L.pow n).cls := by
    rw [Line.cls_mul, Line.cls_mul, Line.cls_dual, add_neg_cancel_left]
  obtain ⟨e⟩ := (Line.cls_eq_iff _ _).mp he
  exact hg _ _ (hm.grow hp hv e)

lemma eventually_tests (ha : Ample L)
    (hp : ∀ ⦃U : Space k⦄ (j : U ⟶ X), OpenImm j → IsAffine U → HasProbe (j ≫ f) D) :
    ∀ᶠ n in atTop, ∃ (d : ℕ) (s : Fin d → (L.pow n).sheaf.Sec),
      ∀ p, p ∈ locus f D (L.pow n) (Set.range s) := by
  have := ha.compact
  suffices ∀ᶠ n in atTop, ∀ p, Works f D (L.pow n) p from this.mono fun _ h => exists_tests h
  refine eventually_forall_compact fun p => ?_
  obtain ⟨m, t, _, ht, ha'⟩ := ha.cover p
  let j := t.away.ι
  have hj : OpenImm j := Sec.awayOpenImm t
  have e : t.nonvanishing = Set.range (ptMap j) := (range_ptMap_onSet _).symm
  exact ⟨_, hj.isOpen, e.subset ht, eventually_works_cut ha hj (Pic.cut_cls.mpr ⟨t, e⟩)
    (hp j hj ha')⟩

end Tests

end OAI.NumberTheory.Langlands.AG
