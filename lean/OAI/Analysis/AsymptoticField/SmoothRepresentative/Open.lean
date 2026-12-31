module

public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.Saturation

/-!
# Countably presentable open sets

For a set `S` in a model, `OpenRep S` means that the representatives of
its points form an open set in the presentability sense (`NOpen`). This
implies ordinary (valuation) openness by saturation: if arbitrarily close
to a point of `S` there were a point outside `S`, the closed condition
"not representing a point of `S`" could even be met at rapid distance.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public section
namespace SmoothRepresentative

open Set Metric

variable {X Y : Type} {E F : ℕ → Type} [Model X E] [Model Y F]

def Reps (S : Set X) (x : ∀ i, E i) : Prop :=
  ∃ z ∈ S, Represents x z

/-- Representatives form a countable union of internal sets. -/
def OpenRep (S : Set X) : Prop :=
  NOpen (Reps S)

variable {S T : Set X}

theorem Rep.mem_iff {x : ∀ i, E i} {z : X} (hx : Represents x z) :
    z ∈ S ↔ Reps S x :=
  ⟨fun h ↦ ⟨z, h, hx⟩, by
    rintro ⟨w, hw, hw'⟩
    exact (hx.eq hw') ▸ hw⟩

theorem OpenRep.nOpen (hs : OpenRep S) : NOpen (Reps S) := hs

theorem OpenRep.empty : OpenRep (∅ : Set X) :=
  (NOpen.const False).congr fun _ ↦ by simp [Reps]

theorem OpenRep.of_rel (hs : OpenRep S) {P : (∀ i, E i) → Prop} (hP : NOpen P)
    (h : ∀ {x} {z : X}, Represents x z → (z ∈ T ↔ z ∈ S ∧ P x)) : OpenRep T :=
  (hs.nOpen.and hP).congr fun _ ↦ by
    rw [Reps, Reps, ← exists_and_right]
    refine exists_congr fun _ ↦ ?_
    rw [and_right_comm]
    exact and_congr_left fun hx ↦ (h hx).symm

theorem OpenRep.inter (hs : OpenRep S) (ht : OpenRep T) : OpenRep (S ∩ T) :=
  hs.of_rel ht fun hx ↦ and_congr_right' (Rep.mem_iff hx)

theorem OpenRep.union (hs : OpenRep S) (ht : OpenRep T) : OpenRep (S ∪ T) :=
  (hs.nOpen.or ht).congr fun _ ↦ by simp [Reps, or_and_right, exists_or]

theorem OpenRep.iUnion {ι : Type*} [Countable ι] {s : ι → Set X}
    (hs : ∀ j, OpenRep (s j)) : OpenRep (⋃ j, s j) :=
  (NOpen.exists_countable (fun j ↦ (hs j).nOpen)).congr fun _ ↦ by
    simp only [Reps, mem_iUnion, ← exists_and_right]
    exact exists_comm

theorem OpenRep.prod {U : Set Y} (hs : OpenRep S) (hu : OpenRep U) : OpenRep (S ×ˢ U) :=
  ((hs.nOpen.comp (fun _ ↦ Prod.fst)).and (hu.nOpen.comp (fun _ ↦ Prod.snd))).congr fun _ ↦ by
    constructor
    · rintro ⟨⟨z, hz, hx⟩, ⟨w, hw, hy⟩⟩
      exact ⟨(z, w), ⟨hz, hw⟩, hx.prod hy⟩
    rintro ⟨_, ⟨hz, hw⟩, hx⟩
    exact ⟨⟨_, hz, hx.fst⟩, _, hw, hx.snd⟩

theorem OpenRep.inter_preimage {U : Set Y} {f : X → Y}
    (hs : OpenRep S) (hf : NearlyInternalOn f S) (hu : OpenRep U) :
    OpenRep (S ∩ f ⁻¹' U) := by
  obtain ⟨g, hg⟩ := hf
  exact hs.of_rel (hu.nOpen.comp g) fun hx ↦ and_congr_right fun hz ↦ (Rep.mem_iff (hg hz hx))

variable [Scale]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X E]

theorem OpenRep.univ : OpenRep (univ : Set X) := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := E)
  exact (show NOpen (fun x : ∀ i, E i ↦ PolyGrowth x) by ns_closed).congr fun _ ↦ by
    simpa [Reps] using poly_iff_represents (X := X)

theorem OpenRep.preimage {U : Set Y} {f : X → Y}
    (hu : OpenRep U) (hf : NearlyInternal f) : OpenRep (f ⁻¹' U) := by
  simpa using OpenRep.univ.inter_preimage hf hu

theorem OpenRep.of_represents {P : (∀ i, E i) → Prop} (hP : NOpen P)
    (h : ∀ {x} {z : X}, Represents x z → (z ∈ S ↔ P x)) : OpenRep S :=
  OpenRep.univ.of_rel hP fun hx ↦ by simpa using h hx

theorem OpenRep.ball (z : X) (r : ℝ) : OpenRep (ball z r) := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := E)
  rcases le_or_gt r 0 with h | h
  · rw [ball_eq_empty.mpr h]
    exact OpenRep.empty
  obtain ⟨x, hx⟩ := exists_represents z
  refine OpenRep.of_represents (P := fun y ↦ (fun i ↦ y i - x i) ≺ scalePower (Real.log r))
    (by ns_closed) fun hy ↦ ?_
  rw [mem_ball_iff_norm, ← (hy.sub hx).norm_lt_exp_iff, Real.exp_log h]

theorem OpenRep.compl_singleton (z : X) : OpenRep ({z}ᶜ) := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := E)
  obtain ⟨x, hx⟩ := exists_represents z
  exact OpenRep.of_represents (P := fun y ↦ ¬ Rapid (y - x)) (by ns_closed)
    fun hy ↦ not_congr (hy.eq_iff hx)

theorem OpenRep.Ioi (a : 𝓡) : OpenRep (Ioi a) := by
  have h : NearlyInternal (max a) :=
    ⟨fun i ↦ max (reprSeq a i), fun _ _ _ hx ↦ (represents_reprSeq _).max hx⟩
  have e : Set.Ioi a = max a ⁻¹' {a}ᶜ := by ext; simp
  exact e ▸ (OpenRep.compl_singleton _).preimage h

theorem OpenRep.Iio (a : 𝓡) : OpenRep (Iio a) := by
  have h : NearlyInternal (min a) :=
    ⟨fun i ↦ min (reprSeq a i), fun _ _ _ hx ↦ (represents_reprSeq _).min hx⟩
  have e : Set.Iio a = min a ⁻¹' {a}ᶜ := by ext; simp
  exact e ▸ (OpenRep.compl_singleton _).preimage h

theorem OpenRep.Ioo (a b : 𝓡) : OpenRep (Ioo a b) :=
  (OpenRep.Ioi a).inter (OpenRep.Iio b)

/-- Overspill down the scale yields a positive rapid parameter. -/
theorem NClosed.saturateRapid {P : RepresentativeSequence ℝ → Prop}
    (hc : NClosed P) (h : ∀ k : ℕ, P (scalePower (-(k : ℝ)))) :
    ∃ r : RepresentativeSequence ℝ, (∀ i, 0 < r i) ∧ Rapid r ∧ P r := by
  obtain ⟨K, hK, h⟩ := overspill (hc.comp (fun i (k : ℕ) ↦ scalePower (-(k : ℝ)) i)) h
  refine ⟨_, fun i ↦ scalePower_pos .., rapid_iff_le_scalePower.mpr fun a ↦ ?_, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (-a)
  refine (hK k).mono fun i hi ↦ ?_
  rw [Real.norm_eq_abs, abs_scalePower]
  exact scalePower_mono (neg_le.mp (hk.le.trans (by exact_mod_cast hi))) _

include E in
theorem OpenRep.isOpen (hs : OpenRep S) : IsOpen S := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := E)
  refine Metric.isOpen_iff.mpr fun z hz ↦ ?_
  obtain ⟨x, hx⟩ := exists_represents z
  by_contra! hn
  have hc : NClosed (fun r : RepresentativeSequence ℝ ↦ ∃ y, ¬ Reps S y ∧ y - x ≼ r) :=
    NClosed.exists_seq ((hs.nOpen.not.comp (fun _ ↦ Prod.snd)).and (by ns_closed))
  obtain ⟨r, _, hr, y, hy, h⟩ := NClosed.saturateRapid hc fun n ↦ by
    obtain ⟨w, hw, hn⟩ := not_subset.mp (hn _ (Real.exp_pos (-(n : ℝ))))
    obtain ⟨y, hy⟩ := exists_represents w
    exact ⟨y, (Rep.mem_iff hy).not.mp hn,
      (hy.sub hx).norm_le_exp_iff.mp (mem_ball_iff_norm.mp hw).le⟩
  exact hy ⟨z, hz, hx.congr_rapid fun a ↦ h.trans (hr a)⟩

end SmoothRepresentative

end

end OAI.Analysis.AsymptoticField
