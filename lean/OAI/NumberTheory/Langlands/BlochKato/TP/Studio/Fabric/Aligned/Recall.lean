module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.LooseMesh.Spray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Perch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom

/-!
# Lifting a zero tail relation
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Aligned

open Horizontal Scale
open Y hiding badge

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R] {I : Batch}
variable {F : Fabric R (HD I K)}
variable {A : Aura K} (al : F.Aligned (A.hbar I).bed)
variable {x : ℕ} {S : Finset (Place ℚ)} {v : Place ℚ} {h : HB I}

include al

/-- As in `Chevrons.waive_pun`, on this weaker interface. -/
lemma mesh : F.LooseMesh x berth where
  aside := berth_ne
  waive {v w _ _} ne hh hk := by
    apply (al.covered _ _).waive
    simpa [HP.stamp] using HP.tag_inf_stamp (K := K) (fun _ _ => w) {v}
      (Filter.Eventually.of_forall fun _ _ => by simpa using ne.symm) hk hh

lemma perched (bx : A.b x = 1) :
    F.W (perch x berth v h - pun x v h) = ⊥ := by
  have cold : (A.hbar I).bed.Cold (({x} : Finset ℕ) : Set ℕ)
      (perch x berth v h - pun x v h) := by
    refine ⟨0, ⟨le_rfl, ?_⟩, ?_⟩
    · rw [show (perch x berth v h - pun x v h : HD I K).2 = 0 from sub_self _]
      exact fun _ _ => al.ok.free
    · intro i hi
      rw [show i = x by simpa using hi, A.perch_width bx, Bed.due_zero]
      simp [Aura.hbar]
  rw [eq_bot_iff]
  intro z hz
  have e : (⟨z,hz⟩ : F.W (perch x berth v h - pun x v h)) = 0 := by
    apply (F.Wcycles _).injective
    rw [map_zero]
    exact (al.pos.w _).cycle_zero (al.lower {x} cold 0 (by simp)) _
  exact congrArg Subtype.val e

lemma recall {ι : Type} [Fintype ι] {n : ι → Needle F S berth x}
    (fit : ∀ i, (n i).Fits)
    (bx : A.b x = 1) (hh : 1 ≤ h) (hv : v ∈ S)
    {a : pun x v h ≤ (badge S x h : HD I K)}
    (zero : (F.up ∅ (neg_le_neg a)).H 1 (∑ i, (n i).tail h) = 0) :
    ∃ w : F.W 0, F.Wup (perch_nonneg hh) w = ∑ i, (n i).pivot v h := by
  have s (i) : F.Sight ((n i).jet h) (pun x v h) ((n i).pivot v h) :=
    (fit i).match_pivot hh hv
  rw [show _ = _ from (map_sum (barb F _) (fun i => (n i).jet h) Finset.univ).symm] at zero
  obtain ⟨w,e⟩ := (Sight.sum s).lift al.pos (pun_nonneg (zero_le_one.trans hh))
    a (perch_nonneg hh) (al.perched bx) zero
  exact ⟨w,Subtype.ext e⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Aligned
