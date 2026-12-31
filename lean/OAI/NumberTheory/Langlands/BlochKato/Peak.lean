module

public import OAI.NumberTheory.Langlands.BlochKato.PhaseScript

/-!
# Peak normalization

Scripts admit finite presentations by unit-sup temperature patterns,
with sum of depth slots equal to peak. In particular there is no
redundant depth usage if desired.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato

open Section Lab

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {A : Lab finiteKit}

namespace Surface

lemma eq_read {x y : B.D} (h : ∀ z, B.readRel z x = B.readRel z y)
    (g : ∀ i p z, B.readAxis i p z x = B.readAxis i p z y) : x = y := by
  apply B.extDiv
  · ext z; exact h z
  · intro i
    apply B.axis_ext
    intro p
    ext z
    exact g i p z

lemma eq_by {x y : B.D} (h : ∀ v : LHom B.D ℝ, v x = v y) : x = y :=
  eq_read (fun z => h (B.readRel z)) (fun i p z => h (B.readAxis i p z))

end Surface

namespace Tone

/-- Maximum absolute entry. -/
def amplitude (t : Tone A) : ℝ :=
  letI := Fintype.ofFinite A
  Finset.univ.sup' Finset.univ_nonempty (fun ab : A × A => |t ab.1 ab.2|)

lemma amplitude_le (t : Tone A) {c : ℝ} : t.amplitude ≤ c ↔ ∀ a b, |t a b| ≤ c := by
  let := Fintype.ofFinite A
  simp [amplitude]

lemma abs_le_amplitude (t : Tone A) (a b) : |t a b| ≤ t.amplitude :=
  (amplitude_le t).mp le_rfl a b

lemma amplitude_nonneg (t : Tone A) : 0 ≤ t.amplitude :=
  (abs_nonneg _).trans (t.abs_le_amplitude Classical.ofNonempty Classical.ofNonempty)

@[simp] lemma amplitude_zero : (0 : Tone A).amplitude = 0 :=
  le_antisymm (by simp [amplitude_le]) (amplitude_nonneg _)

@[simp] lemma amplitude_eq_zero (t : Tone A) : t.amplitude = 0 ↔ t = 0 := by
  constructor
  · intro h
    ext a b
    simpa using (t.amplitude_le.mp h.le a b)
  · rintro rfl; simp

lemma amplitude_smul {c : ℝ} (hc : 0 ≤ c) (t : Tone A) :
    (c • t).amplitude = c * t.amplitude := by
  let := Fintype.ofFinite A
  obtain ⟨⟨a,b⟩,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun ab : A × A => |t ab.1 ab.2|)
  change t.amplitude = |t a b| at e
  refine le_antisymm ?_ ?_
  · refine (amplitude_le _).mpr fun i j => ?_
    simpa [abs_mul, abs_of_nonneg hc] using
      mul_le_mul_of_nonneg_left (t.abs_le_amplitude i j) hc
  · rw [e]
    simpa [abs_mul, abs_of_nonneg hc] using abs_le_amplitude (c • t) a b

end Tone

namespace Script

open Analysis.Langlands

lemma eq_read {s t : Script B.D A} (h : ∀ z, s.rel z = t.rel z)
    (g : ∀ i p z, s.axis i p z = t.axis i p z) : s = t := by
  funext a b
  exact Surface.eq_read (fun z => congrFun (congrFun (h z) a) b)
    (fun i p z => congrFun (congrFun (g i p z) a) b)

lemma eq_see {s t : Script B.D A} (h : ∀ v, s.see v = t.see v) : s = t :=
  eq_read (fun z => h (B.readRel z)) (fun i p z => h (B.readAxis i p z))

lemma peak_see {D : DivSys} (s : Script D A) (v : LHom D ℝ) :
    v s.peak = (s.see v).amplitude :=
  eq_of_forall_ge_iff fun _ => by rw [see_peak_le, Tone.amplitude_le]

@[simp] lemma peak_zero : (0 : Script B.D A).peak = 0 :=
  Surface.eq_by (by simp [peak_see])

lemma Good.peak {ι : Type} [Fintype ι] {d : ι → B.D} {t : ι → Tone A} (h : Good d t) :
    (chart d t).peak = ∑ j, (t j).amplitude • d j := by
  apply Surface.eq_by
  intro v
  rw [peak_see, h.see_map v _ Tone.amplitude_zero, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [see_single, Tone.amplitude_smul (v.nonneg (h.nonneg j)), map_smul, smul_eq_mul, mul_comm]

namespace Chart

variable (C : Chart B A)

/-- Scale temperatures to unit amplitude (unless zero); depth changes
by the amplitude. -/
@[instance_reducible]
def normalized : Chart B A where
  ι := C.ι

  d j := (C.t j).amplitude • C.d j
  t j := (C.t j).amplitude⁻¹ • C.t j

lemma normalized_d (j) : C.normalized.d j = (C.t j).amplitude • C.d j := rfl

lemma normalized_amplitude_one (j) (h : C.normalized.d j ≠ 0) :
    (C.normalized.t j).amplitude = 1 := by
  have h' : (C.t j).amplitude ≠ 0 := fun e => h (by rw [normalized_d, e, zero_smul])
  exact (Tone.amplitude_smul (inv_nonneg.mpr (C.t j).amplitude_nonneg) _).trans
    (inv_mul_cancel₀ h')

lemma normalized_amplitude_le_one (j) :
    (C.normalized.t j).amplitude ≤ 1 := by
  change Tone.amplitude ((C.t j).amplitude⁻¹ • _) ≤ _
  by_cases h : (C.t j).amplitude = 0
  · simp [h]
  · rw [Tone.amplitude_smul (inv_nonneg.mpr (C.t j).amplitude_nonneg), inv_mul_cancel₀ h]

@[simp] lemma normalized_script : C.normalized.script = C.script := by
  simp only [normalized, script, chart]
  refine Finset.sum_congr rfl fun j _ => ?_
  funext a b
  simp only [single, Pi.smul_apply, smul_eq_mul, smul_smul]
  by_cases h : (C.t j).amplitude = 0
  · simp [(Tone.amplitude_eq_zero _).mp h]
  · rw [mul_comm _ (C.t j a b), mul_assoc, inv_mul_cancel₀ h, mul_one]

variable {C}

lemma Good.normalized (hc : C.Good) : C.normalized.Good where
  slot j := (hc.slot j).smul (C.t j).amplitude_nonneg
  tone j := (hc.tone j).smul (inv_nonneg.mpr (C.t j).amplitude_nonneg)
  sep := by
    intro j k h
    have hj := ((hc.slot j).smul (C.t j).amplitude_nonneg).nonneg
    have hk := ((hc.slot k).smul (C.t k).amplitude_nonneg).nonneg
    apply Surface.eq_by
    intro v
    rw [map_inf, map_zero]
    refine le_antisymm ?_ (le_inf (v.nonneg hj) (v.nonneg hk))
    rw [normalized_d, normalized_d, map_smul, map_smul]
    by_cases e : v (C.d k) = 0
    · rw [e, smul_zero]; exact inf_le_right
    · rw [hc.alone v e h, smul_zero]; exact inf_le_left

lemma Presents.normalized {s} (hc : C.Presents s) : C.normalized.Presents s :=
  ⟨hc.1.normalized, C.normalized_script.trans hc.2⟩

lemma Presents.normalized_total {s} (hc : C.Presents s) :
    C.normalized.total = s.peak := by
  rw [← hc.2]; exact hc.1.peak.symm

end Chart

lemma Valid.peak_chart {s : Script B.D A} (h : s.Valid) :
    ∃ C : Chart B A, C.Presents s ∧ C.total = s.peak := by
  obtain ⟨C, hc⟩ := h.exists_chart
  exact ⟨C.normalized, hc.normalized, hc.normalized_total⟩

section

variable {A' : Lab finiteKit}

/-- Disjoint depth supports (pointwise). -/
def Apart (s : Script B.D A) (t : Script B.D A') : Prop :=
  s.peak ⊓ t.peak = 0

variable {s : Script B.D A} {t : Script B.D A'}

lemma Apart.symm (h : s.Apart t) : t.Apart s := (inf_comm ..).trans h

lemma Apart.or_see (h : s.Apart t) (v) : s.see v = 0 ∨ t.see v = 0 := by
  have e : v (s.peak ⊓ t.peak) = 0 := by rw [h, map_zero]
  rw [map_inf, peak_see, peak_see] at e
  rcases min_choice (s.see v).amplitude (t.see v).amplitude with a|b
  · exact .inl ((Tone.amplitude_eq_zero _).mp (a.symm.trans e))
  · exact .inr ((Tone.amplitude_eq_zero _).mp (b.symm.trans e))

lemma apart_of_read (h : ∀ z, s.rel z = 0 ∨ t.rel z = 0)
    (g : ∀ i p z, s.axis i p z = 0 ∨ t.axis i p z = 0) : s.Apart t := by
  have e (v) (hv : s.see v = 0 ∨ t.see v = 0) : v (s.peak ⊓ t.peak) = v 0 := by
    rw [map_inf, map_zero]
    refine le_antisymm ?_ (le_inf (v.nonneg s.peak_nonneg) (v.nonneg t.peak_nonneg))
    rcases hv with hv|hv
    · rw [s.peak_see, hv, Tone.amplitude_zero]; exact inf_le_left
    · rw [t.peak_see, hv, Tone.amplitude_zero]; exact inf_le_right
  exact Surface.eq_read (fun z => e _ (h z)) (fun i p z => e _ (g i p z))

lemma apart_single_rel (s : Script B.D A) (f : Age G) (u : Tone A')
    (h : ∀ z, f z ≠ 0 → s.rel z = 0) : s.Apart (single (B.rel f) u) := by
  apply apart_of_read
  · intro z
    by_cases e : f z = 0
    · right
      rw [← see_readRel, see_single, Surface.readRel_apply]
      simp [e]
    · exact .inl (h z e)
  · intro i p z; right
    rw [← see_readAxis, see_single, Surface.readAxis_apply]
    simp

lemma Valid.add {t : Script B.D A} (hs : s.Valid) (ht : t.Valid) (h : s.Apart t) :
    (s + t).Valid := by
  obtain ⟨C, hc, ce⟩ := hs.peak_chart
  obtain ⟨D, hd, de⟩ := ht.peak_chart
  exact (hc.plus hd (by unfold Chart.Apart; rw [ce, de]; exact h)).valid

end

end Script
end OAI.NumberTheory.Langlands.BlochKato
