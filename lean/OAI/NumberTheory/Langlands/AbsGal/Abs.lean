module

public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.NumberTheory.Langlands.LocalFieldFinite
public import OAI.NumberTheory.Langlands.Ram.Upper
public import Mathlib.FieldTheory.Galois.GaloisClosure
import OAI.NumberTheory.Langlands.InertiaAction
import Mathlib.FieldTheory.Galois.Profinite

/-!
# Absolute upper ramification groups

`AbsGal.upper K r` uses left-continuous numbering, taking the value
inertia for all nonpositive `r`. `AbsGal.upperPlus K r` is defined as
the **closure** of the union of the upper groups at larger indices.

This file proves basic properties. Compatibility (Herbrand's theorem)
comes later.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AbsGal

open FiniteGaloisIntermediateField

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Absolute upper ramification group. -/
def upper (r : ℝ) : Subgroup (AbsGal K) :=
  ⨅ L : FiniteGaloisIntermediateField K (AlgClosure K),
    Subgroup.comap (AlgEquiv.restrictNormalHom L) (Ram.upper K L r)

lemma mem_upper (r : ℝ) (σ : AbsGal K) :
    σ ∈ upper K r ↔ ∀ L : FiniteGaloisIntermediateField K (AlgClosure K),
      σ.restrictNormal L ∈ Ram.upper K L r := by
  rw [upper, Subgroup.mem_iInf]
  rfl

instance (r : ℝ) : (upper K r).Normal := by
  unfold upper
  exact Subgroup.normal_iInf_normal fun _ ↦ Subgroup.normal_comap _

lemma upper_isClosed (r : ℝ) : IsClosed (upper K r : Set (AbsGal K)) := by
  rw [upper, Subgroup.coe_iInf]
  apply isClosed_iInter
  intro L
  have h : IsClosed (Ram.upper K L r : Set Gal(L/K)) := Set.toFinite _ |>.isClosed
  exact h.preimage (InfiniteGalois.restrictNormalHom_continuous L.toIntermediateField)

instance (r : ℝ) : CompactSpace (upper K r) :=
  isCompact_iff_compactSpace.mp (upper_isClosed K r).isCompact

lemma upper_antitone : Antitone (upper K) := by
  intro r s h σ hs
  rw [mem_upper] at *
  exact fun L ↦ Ram.upper_antitone K L h (hs L)

lemma upper_of_nonpos {r : ℝ} (h : r ≤ 0) : upper K r = inertia K := by
  ext σ
  rw [mem_upper, mem_inertia_iff]
  simp_rw [Ram.upper_of_nonpos _ _ h, Ram.mem_inertia_iff]
  have he (L : FiniteGaloisIntermediateField K (AlgClosure K)) (x : integers L) :
      ‖σ.restrictNormal L x - x‖ =
        ‖σ ((x : L) : AlgClosure K) - ((x : L) : AlgClosure K)‖ :=
    congrArg (fun z : AlgClosure K ↦ ‖z - (x : L)‖)
      (σ.restrictNormal_commutes L (x : L))
  simp_rw [he]
  constructor
  · intro H y
    let L := adjoin K {(y : AlgClosure K)}
    exact H L ⟨⟨y, subset_adjoin K _ (Set.mem_singleton _)⟩, y.prop⟩
  · exact fun H L x ↦ H ⟨(x : L), x.prop⟩

@[simp] lemma upper_zero : upper K 0 = inertia K :=
  upper_of_nonpos K le_rfl

lemma upper_le_inertia (r : ℝ) : upper K r ≤ inertia K := by
  rcases le_total r 0 with h | h
  · exact (upper_of_nonpos K h).le
  · rw [← upper_zero]
    exact upper_antitone K h

lemma mem_upper_left {σ : AbsGal K} {r : ℝ}
    (h : ∀ s < r, σ ∈ upper K s) : σ ∈ upper K r :=
  (mem_upper ..).mpr fun L ↦
    Ram.mem_upper_left K L fun s hs ↦ (mem_upper ..).mp (h s hs) L

lemma iInf_lt_upper (r : ℝ) : ⨅ s, ⨅ _ : s < r, upper K s = upper K r := by
  ext σ
  simp only [Subgroup.mem_iInf]
  exact ⟨mem_upper_left K, fun h s hs ↦ upper_antitone K hs.le h⟩

lemma iInf_upper : ⨅ r, upper K r = ⊥ := by
  refine le_bot_iff.mp fun σ hσ ↦ Subgroup.mem_bot.mpr ?_
  ext x
  let L := adjoin K {x}
  have h : σ.restrictNormal L = 1 := by
    rw [← Subgroup.mem_bot, ← Ram.iInf_upper, Subgroup.mem_iInf]
    exact fun r ↦ (mem_upper ..).mp (Subgroup.mem_iInf.mp hσ r) L
  let y : L := ⟨x, subset_adjoin K _ (Set.mem_singleton _)⟩
  have e := σ.restrictNormal_commutes L y
  rw [h] at e
  exact e.symm

/-- Absolute strict right limit subgroup. -/
@[expose] def upperPlus (r : ℝ) : Subgroup (AbsGal K) :=
  (⨆ s : Set.Ioi r, upper K s).topologicalClosure

/-- Absolute wild inertia. -/
@[expose] def wild : Subgroup (AbsGal K) := upperPlus K 0

instance (r : ℝ) : (upperPlus K r).Normal := by
  unfold upperPlus
  have : (⨆ s : Set.Ioi r, upper K s).Normal := Subgroup.iSup_normal _
  exact Subgroup.is_normal_topologicalClosure _

instance : (wild K).Normal := by unfold wild; infer_instance

lemma upperPlus_isClosed (r : ℝ) : IsClosed (upperPlus K r : Set (AbsGal K)) :=
  Subgroup.isClosed_topologicalClosure _

instance (r : ℝ) : CompactSpace (upperPlus K r) :=
  isCompact_iff_compactSpace.mp (upperPlus_isClosed K r).isCompact

instance : CompactSpace (wild K) := by unfold wild; infer_instance

lemma upper_le_upperPlus {r s : ℝ} (h : r < s) :
    upper K s ≤ upperPlus K r :=
  le_trans (le_iSup (fun t : Set.Ioi r => upper K t) ⟨s, h⟩)
    (Subgroup.le_topologicalClosure _)

lemma upperPlus_le {r : ℝ} {H : Subgroup (AbsGal K)} (hc : IsClosed (H : Set (AbsGal K)))
    (h : ∀ s > r, upper K s ≤ H) : upperPlus K r ≤ H :=
  Subgroup.topologicalClosure_minimal _ (iSup_le fun s ↦ h _ s.prop) hc

lemma upperPlus_le_upper (r : ℝ) : upperPlus K r ≤ upper K r :=
  upperPlus_le K (upper_isClosed ..) fun _ hs ↦ upper_antitone K hs.le

lemma upperPlus_le_inertia (r : ℝ) : upperPlus K r ≤ inertia K :=
  (upperPlus_le_upper ..).trans (upper_le_inertia ..)

lemma wild_le_inertia : wild K ≤ inertia K := upperPlus_le_inertia ..

lemma upperPlus_antitone : Antitone (upperPlus K) := by
  intro r s h
  exact upperPlus_le K (upperPlus_isClosed ..) fun _ ht ↦
    upper_le_upperPlus K (lt_of_le_of_lt h ht)

lemma upperPlus_of_neg {r : ℝ} (h : r < 0) : upperPlus K r = inertia K :=
  le_antisymm (upperPlus_le_inertia ..) (upper_zero K ▸ upper_le_upperPlus K h)

end OAI.NumberTheory.Langlands.AbsGal
