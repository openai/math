module

public import OAI.NumberTheory.Langlands.AG.Positive

/-!
# Clearing denominators for loci

Composition/perturbation without fixing tensor identifications.
-/

@[expose] public section

open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.AG

open Space QC

lemma eventually_forall_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {β : Type*} {l : Filter β} {P : β → α → Prop}
    (h : ∀ p, ∃ U : Set α, IsOpen U ∧ p ∈ U ∧ ∀ᶠ n in l, ∀ x ∈ U, P n x) :
    ∀ᶠ n in l, ∀ x, P n x := by
  choose U ho hp he using h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hp p⟩)
  have he' : ∀ᶠ n in l, ∀ p : s, ∀ x ∈ U p, P n x :=
    eventually_all.mpr fun p ↦ he p
  refine he'.mono fun n hn x ↦ ?_
  obtain ⟨p, hps, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact hn ⟨p, hps⟩ x hx

variable {k : Type} [CommRing k] {X Y : Space k}

namespace Pic

/-- Extension property for cuts (on qc separated schemes). -/
def ClearsCuts (X : Space k) : Prop :=
  ∀ {Y : Space k} {j : Y ⟶ X} {ξ η : Pic X} {V : Set Y.Pt},
    OpenImm j → ξ.Cut (Set.range (ptMap j)) → (pull j η).Cut V →
      ∀ᶠ n : ℤ in atTop, (η + n • ξ).Cut (ptMap j '' V)

namespace ClearsCuts

variable {ξ η : Pic X} {j : Y ⟶ X} (hc : ClearsCuts X)

include hc

lemma pCut {V : Set Y.Pt} (hj : OpenImm j) (hu : ξ.PCut (Set.range (ptMap j)))
    (hv : (pull j η).PCut V) :
    ∀ᶠ n : ℤ in atTop, (η + n • ξ).PCut (ptMap j '' V) := by
  obtain ⟨d, hd, hu⟩ := hu
  obtain ⟨m, hm, hv⟩ := hv
  have hv' : (pull j ((d*m) • η)).Cut V := by
    rw [map_zsmul, mul_smul]
    exact hv.pos hd
  have ht : Tendsto (fun n : ℤ ↦ m*n) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    exact (eventually_ge_atTop 0).mono fun _ hn ↦ le_mul_of_one_le_left hn (by omega)
  refine (ht.eventually (hc hj hu hv')).mono fun n h ↦ ⟨_, mul_pos hd hm, ?_⟩
  rwa [smul_add, ← mul_smul, mul_assoc, mul_comm d (m*n), mul_smul (m*n)]

lemma eventually_isAmple [IsScheme X] [CompactSpace X.Pt]
    (h : ∀ p : X.Pt, ∃ (Y : Space k) (j : Y ⟶ X),
      OpenImm j ∧ p ∈ Set.range (ptMap j) ∧ ξ.PCut (Set.range (ptMap j)) ∧
      (pull j η).Positive) :
    ∀ᶠ n : ℤ in atTop, (η + n • ξ).IsAmple := by
  suffices ∀ᶠ n : ℤ in atTop, (η + n • ξ).Positive from
    this.mono fun _ hp ↦ ⟨inferInstance, inferInstance, hp⟩
  apply eventually_forall_compact
  intro p
  obtain ⟨Y, j, hj, ⟨p, rfl⟩, hu, hη⟩ := h p
  obtain ⟨V, hv, hp, ha⟩ := hη p
  have ha' := ha.image hj
  refine ⟨_, ha'.isOpen, Set.mem_image_of_mem _ hp, ?_⟩
  exact (hc.pCut hj hu hv).mono fun n hn x hx ↦ ⟨_, hn, hx, ha'⟩

lemma perturb [TargetLocal (k := k) Affine] (h : ξ.IsAmple) (η : Pic X) :
    ∀ᶠ n : ℤ in atTop, (η + n • ξ).IsAmple := by
  have := h.scheme
  have := h.compact
  apply hc.eventually_isAmple
  intro p
  obtain ⟨U, hu, hp, ha⟩ := h.positive p
  refine ⟨_, _, ha.openImm, ?_, ?_, (isAmple_affine ha.affine _).positive⟩
  · rwa [range_ptMap_onSet]
  · rwa [range_ptMap_onSet]

lemma of_cover [IsScheme X] [CompactSpace X.Pt]
    (h : ∀ p : X.Pt, ∃ (Y : Space k) (j : Y ⟶ X),
      OpenImm j ∧ p ∈ Set.range (ptMap j) ∧ ξ.PCut (Set.range (ptMap j)) ∧
      Positive (0 : Pic Y)) :
    ξ.IsAmple := by
  have he : ∀ᶠ n : ℤ in atTop, (0 + n • ξ).IsAmple :=
    hc.eventually_isAmple fun p ↦ by simpa only [map_zero] using h p
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and he).exists
  rwa [zero_add, isAmple_pos_iff hn] at he

lemma of_local [IsScheme X] [CompactSpace X.Pt]
    (h : ∀ p : X.Pt, ∃ (Y : Space k) (j : Y ⟶ X),
      OpenImm j ∧ p ∈ Set.range (ptMap j) ∧ PCut 0 (Set.range (ptMap j)) ∧
      (pull j η).Positive) :
    η.IsAmple := by
  obtain ⟨n, hn⟩ := (hc.eventually_isAmple h).exists
  rwa [smul_zero, add_zero] at hn

end ClearsCuts

variable {A : CommAlgCat.{0} k}

lemma cut_basicOpen (a : A) :
    Cut 0 (ptSpec A ⁻¹' (PrimeSpectrum.basicOpen a : Set _)) := by
  let L := Line.one (Spec A)
  let s : L.sheaf.Sec := specSec a
  let e : L.Frame (𝟙 A) := ⟨LinearEquiv.refl A A⟩
  have ha : e.coeff (s.eval (𝟙 A)) = a := L.sheaf.specMap_id a
  refine ⟨L, s, rfl, ?_⟩
  ext p
  obtain ⟨q, rfl⟩ := (ptSpec A).symm.surjective p
  rw [Set.mem_preimage, Homeomorph.apply_symm_apply, ptSpec_symm_apply,
    s.point_mem_nonvanishing_frame e, ha]
  rfl

lemma cut_basis {U : Set (Spec A).Pt} {p : (Spec A).Pt} (ho : IsOpen U) (hp : p ∈ U) :
    ∃ V, Cut 0 V ∧ p ∈ V ∧ V ⊆ U ∧ AffineLocus V := by
  obtain ⟨_, ⟨a, rfl⟩, hpa, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show ptSpec A p ∈ (ptSpec A).symm ⁻¹' U by simpa)
      (ho.preimage (ptSpec A).symm.continuous)
  refine ⟨_, cut_basicOpen a, hpa, fun x hx ↦ ?_, .basicOpen a⟩
  simpa using hsub (show ptSpec A x ∈ _ from hx)

variable {ξ : Pic X}

lemma ClearsCuts.basis (hc : ClearsCuts X) (h : ξ.Positive)
    {U : Set X.Pt} {p : X.Pt} (ho : IsOpen U) (hp : p ∈ U) :
    ∃ V, ξ.PCut V ∧ p ∈ V ∧ V ⊆ U ∧ AffineLocus V := by
  obtain ⟨W, hw, hpw, ha⟩ := h p
  obtain ⟨c, rfl⟩ := ha.exists_chart
  rw [← c.range_ptMap] at hw hpw
  obtain ⟨q, rfl⟩ := hpw
  obtain ⟨V, hv, hq, hsub, ha⟩ := cut_basis
    (ho.preimage (continuous_ptMap c.ι)) (show q ∈ _ from hp)
  have he := hc.pCut (η := 0) c.openImm hw (by rw [map_zero]; exact hv.pCut)
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and he).exists
  rw [zero_add, PCut.pos_iff hn] at he
  exact ⟨_, he, Set.mem_image_of_mem _ hq, Set.image_subset_iff.mpr hsub, ha.image c.openImm⟩

lemma ClearsCuts.pull_open (hc : ClearsCuts X) (h : ξ.Positive)
    {j : Y ⟶ X} (hj : OpenImm j) :
    (pull j ξ).Positive := by
  intro p
  obtain ⟨V, hv, hp, hsub, ha⟩ := hc.basis h hj.isOpen (Set.mem_range_self p)
  exact ⟨_, hv.pull j, hp, (AffineLocus.preimage_iff hj hsub).mpr ha⟩

end Pic
end OAI.NumberTheory.Langlands.AG
