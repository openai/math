module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.MONComponent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Haar
import Mathlib.RingTheory.FiniteType

/-!
# Components as counted by Haar probability

A compact group monitoring a reductive group: Zariski dense image,
pullbacks of algebraic closed sets closed (continuity not required).
Then we get the same component count from Haar probability, and
proper algebraic subsets of a component have probability zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Density

open BSDSpec.Trace Matrix Set Filter MeasureTheory
open scoped Classical Topology ENNReal

open Monodromy

variable {n : Type} [Fintype n] [DecidableEq n] {M : Subgroup (GL n ℂ)}

abbrev neutral (M : Subgroup (GL n ℂ)) := (component M).subgroupOf M

instance : (neutral M).Normal := by
  constructor
  intro x hx g
  refine mem_component.mpr ⟨(g*x*g⁻¹).property, ?_⟩
  intro A B hA hB hc hd h
  let f (y : GL n ℂ) := g.val * y * g.val⁻¹
  have hf y (hy : y ∈ M) : f y ∈ M := M.mul_mem (M.mul_mem g.prop hy) (M.inv_mem g.prop)
  exact (mem_component.mp hx).2 (f ⁻¹' A) (f ⁻¹' B)
    ((hA.preimage_mul_right _).preimage_mul_left _)
    ((hB.preimage_mul_right _).preimage_mul_left _)
    (fun _ hy ↦ hc (hf _ hy)) (fun _ hy ↦ hd _ (hf _ hy))
    (show f 1 ∈ A by simpa [f])

abbrev Components (M : Subgroup (GL n ℂ)) := M ⧸ neutral M
abbrev sector : M →* Components M := QuotientGroup.mk' _

def slice (c : Components M) : Set (GL n ℂ) := Subtype.val '' (sector ⁻¹' {c})

lemma mem_slice (x : M) (c) : x.val ∈ slice c ↔ sector x = c :=
  Subtype.val_injective.mem_set_image

private def vanish (S : Set (GL n ℂ)) : Ideal (regGL n) :=
  ⨅ x ∈ S, RingHom.ker ((Pi.evalRingHom _ x).comp (regGL n).val.toRingHom)

private lemma vanish_anti : Antitone (vanish (n := n)) :=
  fun _ _ h ↦ le_iInf₂ fun x hx ↦ iInf₂_le x (h hx)

private lemma of_vanish {S T : Set (GL n ℂ)} (hc : ZClosed T)
    (h : vanish T ≤ vanish S) : S ⊆ T := by
  intro x hx
  refine hc (fun f hf ht ↦ ?_)
  have hmem : (⟨f,hf⟩ : regGL n) ∈ vanish S :=
    h (Ideal.mem_iInf.mpr fun y ↦ Ideal.mem_iInf.mpr fun hy ↦ ht y hy)
  exact Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hmem x) hx

private lemma vanish_wf : WellFounded (InvImage (· > ·) (vanish (n := n))) := by
  -- See the [finite generation argument](../../../../../BSDSpec/Trace/CompactKit/Adjoint.lean).
  have : Algebra.FiniteType ℂ (regGL n) := by
    rw [← Subalgebra.fg_iff_finiteType, Subalgebra.fg_def]
    unfold regGL regAlong
    exact ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩
  exact InvImage.wf _ (IsNoetherian.wf (Algebra.FiniteType.isNoetherianRing ℂ _))

-- Clopen as witnessed by the minimum Zariski cut through 1.
lemma component_cut (h : ZClosed (M : Set (GL n ℂ))) : Cut M (component M) := by
  let U : Set (Set (GL n ℂ)) := {S | ZClosed S ∧ 1 ∈ S ∧ S ⊆ M ∧
    ∃ T, ZClosed T ∧ (M : Set (GL n ℂ)) ⊆ S ∪ T ∧ Disjoint S T}
  obtain ⟨S,⟨hS,h1,sub,T,hT,hc,hd⟩,hmin⟩ := vanish_wf.has_min U
    ⟨M,h,M.one_mem,Subset.rfl,∅,ZClosed.empty,subset_union_left,disjoint_empty _⟩
  have eq : (component M : Set (GL n ℂ)) = S := by
    refine Subset.antisymm (fun x hx ↦ (mem_component.mp hx).2 S T hS hT hc
      (fun _ _ hy ↦ disjoint_left.mp hd hy) h1) ?_
    intro x hx
    refine mem_component.mpr ⟨sub hx,fun A B hA hB c d ha ↦ ?_⟩
    have hu : S ∩ A ∈ U :=
      ⟨hS.inter hA,⟨h1,ha⟩,inter_subset_left.trans sub,T ∪ B,hT.union hB,
        fun y hy ↦ by
          rcases hc hy with hs|ht
          · exact (c hy).imp (fun ha ↦ ⟨hs,ha⟩) Or.inr
          exact Or.inr (Or.inl ht),
        disjoint_left.mpr fun _ hy ↦ Or.rec (disjoint_left.mp hd hy.1) (d _ (sub hy.1) hy.2)⟩
    exact (of_vanish (hS.inter hA) (by
      by_contra hn
      exact hmin _ hu (lt_of_le_not_ge (vanish_anti inter_subset_left) hn)) hx).2
  unfold Cut
  rw [eq]
  exact ⟨hS,T,hT,hc,hd⟩

lemma slices (h : IsReductive M) (c : Components M) :
    ZClosed (slice c) ∧ ∃ T : Set (GL n ℂ), ZClosed T ∧ ∀ x : M, x.val ∈ T ↔ sector x ≠ c := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (neutral M) c
  obtain ⟨hA,B,hB,hc,hd⟩ := component_cut h.zclosed
  have key (x : M) : g.val⁻¹ * x.val ∈ component M ↔ sector x = sector g :=
    (show g⁻¹ * x ∈ neutral M ↔ sector g = sector x from QuotientGroup.eq.symm).trans eq_comm
  have : slice (sector g) =
      M.carrier ∩ ((g.val⁻¹ * ·) ⁻¹' (component M : Set (GL n ℂ))) :=
    Set.ext fun x ↦ ⟨by rintro ⟨x,hx,rfl⟩; exact ⟨x.prop,(key x).mpr hx⟩,
      fun hx ↦ ⟨⟨x,hx.1⟩,(key _).mp hx.2,rfl⟩⟩
  refine ⟨this ▸ h.zclosed.inter (hA.preimage_mul_left _),_,hB.preimage_mul_left g.val⁻¹,
    fun x ↦ ⟨fun hx he ↦ Set.disjoint_left.mp hd ((key _).mpr he) hx, fun hx ↦ ?_⟩⟩
  exact (hc (g⁻¹*x).prop).resolve_left fun hx' ↦ hx ((key _).mp hx')

variable {G : Type} [Group G] [TopologicalSpace G] {d : G →* M}

structure Monitor (d : G →* M) : Prop where
  red : IsReductive M
  dense : ZDense M (Set.range d)
  closed : ∀ {S : Set (GL n ℂ)}, ZClosed S → IsClosed {g | (d g).val ∈ S}

namespace Monitor

abbrev visit (d : G →* M) := sector.comp d

variable (h : Monitor d)
include h

lemma open_visit (A : Set (Components M)) : IsOpen (visit d ⁻¹' A) := by
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  obtain ⟨-,T,hT,hT'⟩ := slices h.red (visit d g)
  refine ⟨_,fun x hx ↦ ?_,(h.closed hT).isOpen_compl,fun he ↦ (hT' _).mp he rfl⟩
  exact show sector (d x) ∈ A from (not_ne_iff.mp (mt (hT' _).mpr hx)).symm ▸ hg

lemma clopen (A : Set (Components M)) : IsClopen (visit d ⁻¹' A) :=
  ⟨isOpen_compl_iff.mp (h.open_visit Aᶜ),h.open_visit _⟩

lemma surj : Function.Surjective (visit d) := by
  intro c
  obtain ⟨-,T,hT,hT'⟩ := slices h.red c
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (neutral M) c
  by_contra! hc
  exact (hT' x).mp (zclosure_minimal (Set.range_subset_iff.mpr fun g ↦ (hT' _).mpr (hc g)) hT
    (zdense_range_iff.mp h.dense x.prop)) hx

variable [CompactSpace G]

lemma finite : Finite (Components M) := by
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _
    (fun c ↦ h.open_visit {c}) (fun _ _ ↦ Set.mem_iUnion.mpr ⟨_,rfl⟩)
  refine Set.finite_univ_iff.mp (t.finite_toSet.subset (fun c _ ↦ ?_))
  obtain ⟨g,rfl⟩ := h.surj c
  obtain ⟨_,hc,(rfl : visit d g = _)⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ g))
  exact hc

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

lemma measure (A : Set (Components M)) :
    (haarProb G).real (visit d ⁻¹' A) = A.ncard / (Nat.card (Components M) : ℝ) := by
  have := h.finite
  let S (c : Components M) := visit d ⁻¹' {c}
  have hs c : haarProb G (S c) = haarProb G (S 1) := by
    obtain ⟨g,rfl⟩ := h.surj c
    rw [← measure_preimage_mul _ g]
    congr 1
    ext x
    change (visit d (g*x) = _) ↔ visit d x = 1
    simp
  have key (A) : (haarProb G).real (visit d ⁻¹' A) =
      A.ncard * (haarProb G).real (S 1) := by
    let hA := Set.toFinite A
    have : visit d ⁻¹' A = ⋃ c ∈ hA.toFinset, S c := by ext; simp [S]
    rw [this, measureReal_biUnion_finset (μ := haarProb G) (f := S) ?_
      (fun _ _ ↦ (h.open_visit _).measurableSet)]
    · simp [Measure.real, hs, Set.ncard_eq_toFinset_card A]
    exact fun _ _ _ _ e ↦ Set.disjoint_left.mpr fun _ ha hb ↦ e (ha.symm.trans hb)
  rw [key, eq_div_iff (by exact_mod_cast (Nat.card_pos (α := Components M)).ne')]
  have z := key Set.univ
  rw [Set.preimage_univ, probReal_univ, Set.ncard_univ] at z
  rw [mul_assoc, mul_comm ((haarProb G).real _), ← z, mul_one]

end Monitor

/-! ## Haar-positive forces a component -/

variable [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

private lemma overlap {K : Set G} (hc : IsClosed K) (hp : 0 < haarProb G K) :
    ∀ᶠ g in 𝓝 (1 : G), 0 < haarProb G (K ∩ (g * ·) ⁻¹' K) := by
  have hi : Tendsto (Inv.inv : G → G) (𝓝 1) (𝓝 1) := by
    simpa [ContinuousAt] using continuousAt_inv (G := G) (x := 1)
  filter_upwards [hi.eventually (eventually_nhds_one_measure_smul_sdiff_lt
    (μ := haarProb G) hc.isCompact hc hp.ne')] with g hg
  rw [← Set.preimage_smul] at hg
  rw [Set.inter_comm]
  have h := measure_inter_add_sdiff (μ := haarProb G) ((g * ·) ⁻¹' K) hc.measurableSet
  rw [measure_preimage_mul] at h
  exact pos_of_lt_add_left (hg.trans_eq h.symm)

omit [MeasurableSpace G] [BorelSpace G] in
private lemma Monitor.invariant (h : Monitor d) {S : Set (GL n ℂ)} (hc : ZClosed S)
    (hp : ∀ᶠ g in 𝓝 (1 : G), ∀ x ∈ S, (d g).val * x ∈ S)
    (x) (hx : x ∈ S) (a) (ha : a ∈ component M) : a*x ∈ S := by
  let H : Subgroup G := {
    carrier := {g | ∀ y, (d g).val * y ∈ S ↔ y ∈ S}
    one_mem' := by simp
    mul_mem' := fun {g k} hg hk y ↦ by
      simpa [mul_assoc] using (hg ((d k).val * y)).trans (hk y)
    inv_mem' := fun {g} hg y ↦ by simpa using (hg ((d g⁻¹).val * y)).symm
  }
  have ho : IsOpen (H : Set G) := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hi : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by
      simpa using! ((continuous_const (y := g⁻¹)).mul continuous_id').tendsto g
    filter_upwards [hi.eventually hp, (by simpa using hi.inv : Tendsto
      (fun t ↦ (g⁻¹*t)⁻¹) (𝓝 g) (𝓝 1)).eventually hp] with t ht hi'
    have : g⁻¹*t ∈ H := fun y ↦ ⟨fun hy ↦ by simpa [mul_assoc] using hi' _ hy, ht y⟩
    simpa using H.mul_mem hg this
  change a ∈ (· * x) ⁻¹' S
  refine zclosure_minimal ?_ (hc.preimage_mul_right x) (mem_zcl.mp
    ((cut_of_dense (M.subtype.comp d) (zdense_range_iff.mp h.dense) H ho).le ha))
  rintro _ ⟨g,hg,rfl⟩
  exact (hg x).mpr hx

lemma Monitor.full (h : Monitor d) {S : Set (GL n ℂ)} (hc : ZClosed S)
    {q : Components M} (hs : S ⊆ slice q)
    (hp : 0 < haarProb G {g | (d g).val ∈ S}) : slice q ⊆ S := by
  induction S using vanish_wf.induction with
  | h S ih =>
  by_contra hne
  have hv : ∀ᶠ g in 𝓝 (1 : G), ∀ x ∈ S, (d g).val * x ∈ S := by
    filter_upwards [overlap (h.closed hc) hp] with g hg
    let T := S ∩ ((d g).val * ·) ⁻¹' S
    have hT := hc.inter (hc.preimage_mul_left (d g).val)
    by_cases hz : vanish T ≤ vanish S
    · exact fun x hx ↦ (of_vanish hT hz hx).2
    have hT' : 0 < haarProb G {k | (d k).val ∈ T} :=
      lt_of_lt_of_le hg (measure_mono fun k hk ↦
        ⟨hk.1,by
          change (d g).val * (d k).val ∈ S
          simpa using (show (d (g*k)).val ∈ S from hk.2)⟩)
    exact False.elim (hne ((ih T (lt_of_le_not_ge
      (vanish_anti inter_subset_left) hz) hT (inter_subset_left.trans hs) hT').trans
      inter_subset_left))
  obtain ⟨g,hg⟩ := nonempty_of_measure_ne_zero hp.ne'
  apply hne
  rintro _ ⟨x,(hx : sector x = q),rfl⟩
  have hy := (mem_slice (d g) q).mp (hs hg)
  have ha : x * (d g)⁻¹ ∈ neutral M := by
    rw [← QuotientGroup.eq_one_iff]
    change sector _ = 1
    rw [map_mul, map_inv, hx, hy, mul_inv_cancel]
  simpa using h.invariant hc hv _ hg _ ha

lemma Monitor.ae (h : Monitor d) {A : Set M}
    (hc : ZClosed (Subtype.val '' A)) :
    ∀ᵐ g ∂haarProb G, d g ∈ A → ∀ x, sector x = visit d g → x ∈ A := by
  have := h.finite
  suffices hh : ∀ᵐ g ∂haarProb G, ∀ q, visit d g = q → d g ∈ A →
      ∀ x, sector x = q → x ∈ A from hh.mono fun g hg ↦ hg _ rfl
  refine ae_all_iff.mpr fun q ↦ ?_
  let S := slice q ∩ (Subtype.val '' A)
  by_cases hp : 0 < haarProb G {g | (d g).val ∈ S}
  · have hfull := h.full ((slices h.red q).1.inter hc) inter_subset_left hp
    exact Eventually.of_forall fun _ _ _ x hx ↦ Subtype.val_injective.mem_set_image.mp
      (hfull ((mem_slice x q).mpr hx)).2
  · have : ∀ᵐ g ∂haarProb G, (d g).val ∉ S := by
      simpa only [ae_iff, not_not] using nonpos_iff_eq_zero.mp (not_lt.mp hp)
    exact this.mono fun g hg he ha ↦ False.elim (hg ⟨(mem_slice _ _).mpr he,_,ha,rfl⟩)

omit [MeasurableSpace G] [BorelSpace G] in
lemma Monitor.ker_dense (h : Monitor d) :
    (component M : Set (GL n ℂ)) ⊆
    zclosure ({x | x ∈ (visit d).ker}.image fun g ↦ (d g).val) := by
  exact fun x hx ↦ mem_zcl.mp ((cut_of_dense (M.subtype.comp d)
    (zdense_range_iff.mp h.dense) (visit d).ker (h.open_visit {1})).le hx)

omit [MeasurableSpace G] [BorelSpace G] in
lemma Monitor.on_neutral (h : Monitor d) {A : Set M}
    (hc : ZClosed (Subtype.val '' A))
    (ha : ∀ g ∈ (visit d).ker, d g ∈ A) (x : M) (hx : x ∈ neutral M) : x ∈ A :=
  Subtype.val_injective.mem_set_image.mp (zclosure_minimal
    (by rintro _ ⟨g,hg,rfl⟩; exact ⟨_,ha _ hg,rfl⟩)
    hc (h.ker_dense hx))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Density
