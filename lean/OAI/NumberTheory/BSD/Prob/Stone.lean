module
public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import Mathlib.Order.Sublattice
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import OAI.NumberTheory.HeckeWeil.AR.PatchLaw
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Truth space of a distributive context

A distributive sublattice need not be metrically closed, and need not have complements.
Its prime filters form a truth space, with cylinder sigma algebra, on which all its
elements are interpreted as events. There is a unique finite measure assigning each
such event its absolute rank. We build on the filter model of
`OAI.NumberTheory.HeckeWeil.AR.PatchLaw`, restricting to points where all lattice relations hold
simultaneously by regularization on a compact space.
-/

open Set Filter MeasureTheory OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

/-- A distributive context in a rank lattice. -/
structure Stone (L : Type*) [RankLat L] extends Sublattice L where
  bot_mem : ⊥ ∈ carrier
  top_mem : ⊤ ∈ carrier
  distrib {x y z : L} : x ∈ carrier → y ∈ carrier → z ∈ carrier →
    x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z

namespace Stone

variable {L : Type*} [RankLat L] (D : Stone L)

instance : SetLike (Stone L) L where
  coe D := D.carrier
  coe_injective := by rintro ⟨⟨_,_,_⟩,_⟩ ⟨⟨_,_,_⟩,_⟩ rfl; rfl

lemma inf_mem {x y : L} (hx : x ∈ D) (hy : y ∈ D) : x ⊓ y ∈ D := D.infClosed' hx hy
lemma sup_mem {x y : L} (hx : x ∈ D) (hy : y ∈ D) : x ⊔ y ∈ D := D.supClosed' hx hy

@[ext] lemma ext {D E : Stone L} (h : ∀ x, x ∈ D ↔ x ∈ E) : D = E := SetLike.ext h

/-- Worlds are prime filters. -/
@[ext] structure Ω where
  trueAt : L → Prop
  mem {x} : trueAt x → x ∈ D
  bot : ¬ trueAt ⊥
  top : trueAt ⊤
  inf {x y} : x ∈ D → y ∈ D → (trueAt (x ⊓ y) ↔ trueAt x ∧ trueAt y)
  sup {x y} : x ∈ D → y ∈ D → (trueAt (x ⊔ y) ↔ trueAt x ∨ trueAt y)

/-- Events for the elements, empty outside D. -/
def truth (x : L) : Set D.Ω := {p | p.trueAt x}

lemma truth_mem {x : L} {p : D.Ω} (h : p ∈ D.truth x) : x ∈ D := p.mem h

@[simp] lemma truth_bot : D.truth ⊥ = ∅ := eq_empty_iff_forall_notMem.mpr Ω.bot

@[simp] lemma truth_top : D.truth ⊤ = univ := eq_univ_of_forall Ω.top

lemma truth_inf {x y : L} (hx : x ∈ D) (hy : y ∈ D) :
    D.truth (x ⊓ y) = D.truth x ∩ D.truth y := Set.ext fun p ↦ p.inf hx hy

lemma truth_sup {x y : L} (hx : x ∈ D) (hy : y ∈ D) :
    D.truth (x ⊔ y) = D.truth x ∪ D.truth y := Set.ext fun p ↦ p.sup hx hy

lemma truth_mono {x y : L} (hy : y ∈ D) (h : x ≤ y) : D.truth x ⊆ D.truth y := by
  intro p hp
  exact ((p.inf (p.mem hp) hy).mp ((inf_of_le_left h).symm ▸ hp)).2

def events : Set (Set D.Ω) := D.truth '' D

lemma events_pi : IsPiSystem D.events := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ -
  exact ⟨_, D.inf_mem hx hy, D.truth_inf hx hy⟩

instance : MeasurableSpace D.Ω := .generateFrom D.events

lemma generate : (inferInstance : MeasurableSpace D.Ω) =
    MeasurableSpace.generateFrom D.events := rfl

lemma truth_of_notMem {x : L} (hx : x ∉ D) : D.truth x = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hp ↦ hx (D.truth_mem hp)

lemma truth_meas (x : L) : MeasurableSet (D.truth x) := by
  by_cases h : x ∈ D
  · exact MeasurableSpace.measurableSet_generateFrom (s := D.events) ⟨_, h, rfl⟩
  · rw [D.truth_of_notMem h]
    exact MeasurableSet.empty

lemma measurable {α : Type*} [MeasurableSpace α] {f : α → D.Ω}
    (h : ∀ x ∈ D, MeasurableSet (f ⁻¹' D.truth x)) : Measurable f := by
  apply measurable_generateFrom (s := D.events)
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

lemma event_induction {P : Set D.Ω → Prop}
    (truth : ∀ x ∈ D, P (D.truth x))
    (compl : ∀ s, MeasurableSet s → P s → P sᶜ)
    (iUnion : ∀ s : ℕ → Set D.Ω, (∀ n, MeasurableSet (s n)) → (∀ n, P (s n)) → P (⋃ n, s n)) :
    ∀ s, MeasurableSet s → P s := by
  apply MeasurableSpace.induction_on_inter (C := fun s _ ↦ P s) D.generate D.events_pi
  · simpa using truth ⊥ D.bot_mem
  · rintro _ ⟨x,hx,rfl⟩
    exact truth x hx
  · exact compl
  · exact fun s _ ↦ iUnion s

lemma measure_ext {μ ν : Measure D.Ω} [IsFiniteMeasure μ]
    (h : ∀ x ∈ D, μ (D.truth x) = ν (D.truth x)) : μ = ν := by
  apply Measure.ext_of_generateFrom_of_iUnion _ (fun _ ↦ univ) D.generate D.events_pi
    (iUnion_const _) (fun _ ↦ ⟨⊤, D.top_mem, D.truth_top⟩) (fun _ ↦ measure_ne_top _ _)
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

section

open HeckeWeil.AR.Stone

private lemma ae_forall_closed {α ι : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} [μ.Regular] {E : ι → Set α} (hc : ∀ i, IsClosed (E i))
    (h : ∀ i, ∀ᵐ x ∂μ, x ∈ E i) :
    ∀ᵐ x ∂μ, ∀ i, x ∈ E i := by
  let U (i : ι) := (E i)ᶜ
  have hU : ∀ i, IsOpen (U i) := fun i ↦ (hc i).isOpen_compl
  rw [ae_iff]
  simp only [not_forall, ofPred_exists]
  by_contra hn
  obtain ⟨K, hsub, hk, hkpos⟩ := (isOpen_iUnion hU).exists_lt_isCompact
    (pos_iff_ne_zero.mpr hn)
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover U hU hsub
  have hs : K ⊆ ⋃ i : s, U i.1 :=
    hs.trans (iUnion₂_subset fun i hi ↦ subset_iUnion (fun i : s ↦ U i.1) ⟨i, hi⟩)
  exact hkpos.ne' (measure_mono_null hs (measure_iUnion_null fun i ↦ ae_iff.mp (h i.1)))

private lemma regular_model :
    ∃ ν : Measure (World L), ν.Regular ∧ Model (D : Set L) ν 1 := by
  have hd : Patch (D : Set L) :=
    ⟨D.bot_mem, D.top_mem, D.inf_mem, D.sup_mem, D.distrib⟩
  obtain ⟨μ, hμ⟩ := law hd
  obtain ⟨ν, hreg, hfin, hh⟩ := μ.toMeasure.exists_regular_eq_of_compactSpace
  refine ⟨ν, hreg, hd, zero_le_one, hfin, ?_⟩
  intro x hx
  let f : C(World L, ℝ) :=
    ⟨(holds x).indicator (fun _ ↦ 1), (clopen x).continuous_indicator continuous_const⟩
  specialize hh (BoundedContinuousFunction.mkOfCompact f)
  change ∫ w, (holds x).indicator (fun _ ↦ (1 : ℝ)) w ∂μ.toMeasure =
    ∫ w, (holds x).indicator (fun _ ↦ (1 : ℝ)) w ∂ν at hh
  simpa [integral_indicator (meas x), hμ x hx] using hh.symm

lemma exists_mass : ∃ μ : Measure D.Ω, ∀ x ∈ D, μ (D.truth x) = ENNReal.ofReal (len x) := by
  obtain ⟨ν, hreg, hm⟩ := D.regular_model
  have := hm.finite
  let E (i : D × D) : Set (World L) :=
    (holds (i.1.1 ⊔ i.2.1))ᶜ ∪ (holds i.1.1 ∪ holds i.2.1)
  have ec (i) : IsClosed (E i) :=
    ((clopen _).compl.union ((clopen _).union (clopen _))).isClosed
  have ea : ∀ᵐ w ∂ν, ∀ i, w ∈ E i := by
    refine ae_forall_closed ec fun i ↦ ?_
    filter_upwards [hm.ae_sup i.1.2 i.2.2] with w hw
    have h : w ∈ holds (i.1.1 ⊔ i.2.1) → w ∈ holds i.1.1 ∪ holds i.2.1 := hw.mp
    exact not_or_of_imp h
  let S := (holds (⊥ : L))ᶜ ∩ ⋂ i, E i
  have hs : MeasurableSet S :=
    ((clopen _).compl.isClosed.inter (isClosed_iInter ec)).measurableSet
  have hs' : ∀ᵐ w ∂ν, w ∈ S := by
    filter_upwards [hm.ae_bot, ea] with w h₁ h₂ using ⟨h₁, mem_iInter.mpr h₂⟩

  let f (w : S) : D.Ω := {
    trueAt x := x ∈ D ∧ w.1 ∈ holds x
    mem := fun h ↦ h.1
    bot := fun h ↦ w.2.1 h.2
    top := ⟨D.top_mem, by rw [holds_top]; trivial⟩
    inf := by
      intro x y hx hy
      simp [hx,hy,D.inf_mem hx hy,holds_inf]
    sup := by
      intro x y hx hy
      simp only [hx,hy,D.sup_mem hx hy,true_and]
      refine ⟨fun h ↦ ?_, Or.rec (fun hx ↦ mono_holds le_sup_left hx)
        (fun hy ↦ mono_holds le_sup_right hy)⟩
      exact (mem_iInter.mp w.2.2 (⟨x,hx⟩,⟨y,hy⟩)).resolve_left (not_not_intro h) }
  have pre (x : L) (hx : x ∈ D) : f ⁻¹' D.truth x = Subtype.val ⁻¹' holds x :=
    Set.ext fun _ ↦ and_iff_right hx
  have hf : Measurable f := by
    apply D.measurable
    intro x hx
    rw [pre x hx]
    exact (meas x).preimage measurable_subtype_coe
  refine ⟨(ν.comap Subtype.val).map f, fun x hx ↦ ?_⟩
  rw [Measure.map_apply hf (D.truth_meas x), pre x hx,
    ← Measure.map_apply measurable_subtype_coe (meas x),
    map_comap_subtype_coe hs, Measure.restrict_eq_self_of_ae_mem hs',
    ← ofReal_measureReal, hm.seen hx, one_mul]

end

/-- Canonical finite measure in absolute rank units. -/
def mass : Measure D.Ω := D.exists_mass.choose

lemma mass_truth {x : L} (hx : x ∈ D) :
    D.mass (D.truth x) = ENNReal.ofReal (len x) := D.exists_mass.choose_spec x hx

@[simp] lemma mass_univ : D.mass univ = ENNReal.ofReal (total L) := by
  rw [← D.truth_top, D.mass_truth D.top_mem]
  rfl

instance : IsFiniteMeasure D.mass where
  measure_univ_lt_top := by simp

lemma mass_real_truth {x : L} (hx : x ∈ D) :
    D.mass.real (D.truth x) = len x := by
  rw [measureReal_def, D.mass_truth hx, ENNReal.toReal_ofReal (len_nonneg _)]

@[simp] lemma mass_real_univ : D.mass.real univ = total L := by
  rw [measureReal_def, D.mass_univ, ENNReal.toReal_ofReal (total_nonneg _)]

end Stone
end OAI.NumberTheory.BSD
