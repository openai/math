module

public import OAI.NumberTheory.Langlands.BlochKato.Script.Chart
public import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Script readings

Slot temperatures at individual phases. Charts give unambiguous local
formulas, also useful on the exceptional rays.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Lab Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {A : Lab finiteKit}

namespace Surface

variable (B)

/-- Depth functional at a relative phase. -/
def readRel (z : TimeGroup G) : LHom B.D ℝ where
  toFun d := B.age d z
  map_add' := by intros; simp
  map_smul' := by intros; simp
  map_inf' := by intros; simp
  map_sup' := by intros; simp

/-- Depth functional at an axis phase. -/
def readAxis (i : Bool) (p) (z : Phase G p) : LHom B.D ℝ where
  toFun d := B.depth p (B.side i d) z
  map_add' := by intros; simp
  map_smul' := by intros; simp
  map_inf' := by intros; simp
  map_sup' := by intros; simp

lemma readRel_apply (z d) : B.readRel z d = B.age d z := rfl

lemma readAxis_apply (i p z d) : B.readAxis i p z d = B.depth p (B.side i d) z := rfl

variable {B}

lemma Slot.depth_bad {d} (hd : B.Slot d) (i) {p} (hp : p ∉ B.good) :
    B.depth p (B.side i d) = 0 := by
  cases hd with
  | rel => simp
  | @axis j q hq =>
    have ne : p ≠ q := fun e => hp (e.symm ▸ hq)
    by_cases h : i = j
    · simpa [h] using B.depth_prime_ne ne _
    · simp [h]

end Surface

namespace Script

open Analysis.Langlands

section

variable {D : DivSys} (s : Script D A) (v : LHom D ℝ)

/-- Temperature pattern as seen by a depth functional. -/
def see : Tone A := fun a b => v (s a b)

/-- Maximum absolute temperature. -/
def peak : D :=
  letI := Fintype.ofFinite A
  Finset.univ.sup' Finset.univ_nonempty fun ab : A × A => |s ab.1 ab.2|

lemma peak_le {d : D} : s.peak ≤ d ↔ ∀ a b, |s a b| ≤ d := by
  let := Fintype.ofFinite A
  simp [peak]

lemma abs_le_peak (a b) : |s a b| ≤ s.peak := (s.peak_le.mp le_rfl) a b

lemma peak_nonneg : 0 ≤ s.peak :=
  (abs_nonneg _).trans (s.abs_le_peak Classical.ofNonempty Classical.ofNonempty)

lemma see_peak_le {c : ℝ} : v s.peak ≤ c ↔ ∀ a b, |s.see v a b| ≤ c := by
  let := Fintype.ofFinite A
  have hv (x) : v |x| = |v x| := by
    change v (x ⊔ -x) = v x ⊔ -v x
    rw [map_sup, map_neg]
  simp [peak, map_finset_sup', see, hv]

lemma abs_see_le_peak (a b) : |s.see v a b| ≤ v s.peak :=
  s.see_peak_le v |>.mp le_rfl a b

@[simp] lemma see_zero : (0 : Script D A).see v = 0 := by ext a b; simp [see]
@[simp] lemma see_add (s') : (s + s').see v = s.see v + s'.see v := by ext a b; simp [see]

lemma see_single (d : D) (t : Tone A) : (single d t).see v = v d • t := by
  ext a b; simp [see, single, mul_comm]

lemma see_chart {ι : Type} [Fintype ι] (d : ι → D) (t : ι → Tone A) :
    (chart d t).see v = ∑ j, v (d j) • t j := by
  ext a b; simp [see, chart, single, mul_comm]

end

@[simp] lemma see_readRel (s : Script B.D A) (z) :
    s.see (B.readRel z) = s.rel z := rfl

@[simp] lemma see_readAxis (s : Script B.D A) (i p z) :
    s.see (B.readAxis i p z) = s.axis i p z := rfl

lemma measurable_rel (s : Script B.D A) : Measurable s.rel :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => Age.measurable _

lemma measurable_axis (s : Script B.D A) (i p) : Measurable (s.axis i p) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
    (Mask.measurable _).mono (B.m_le p) le_rfl

namespace Good

variable {ι : Type} {d : ι → B.D} {t : ι → Tone A}

lemma nonneg (h : Good d t) (i) : 0 ≤ d i := (h.slot i).nonneg

lemma alone (h : Good d t) (v : LHom B.D ℝ) {i}
    (hi : v (d i) ≠ 0) {j} (hne : j ≠ i) : v (d j) = 0 := by
  have e := congrArg v (h.sep hne)
  rw [map_inf, map_zero] at e
  rcases min_choice (v (d j)) (v (d i)) with a|b
  · exact a.symm.trans e
  · exact (hi (b.symm.trans e)).elim

variable [Fintype ι]

lemma see_eq (h : Good d t) (v : LHom B.D ℝ) {i}
    (hi : v (d i) ≠ 0) : (chart d t).see v = v (d i) • t i := by
  rw [see_chart]
  exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hne => by
    rw [h.alone v hi hne, zero_smul]

lemma see_good (h : Good d t) (v : LHom B.D ℝ) : ((chart d t).see v).Good := by
  by_cases hv : ∀ i, v (d i) = 0
  · simpa [see_chart, hv] using (Tone.good_zero (A := A))
  · obtain ⟨i, hi⟩ := not_forall.mp hv
    rw [h.see_eq v hi]
    exact (h.tone i).smul (v.nonneg (h.nonneg i))

/-- Additivity for a function of local readings, requiring only that
the function vanish on zero. Used for interaction and warmth formulas. -/
lemma see_map (h : Good d t) (v : LHom B.D ℝ)
    {M : Type*} [AddCommMonoid M] (f : Tone A → M) (hf : f 0 = 0) :
    f ((chart d t).see v) = ∑ i, f ((single (d i) (t i)).see v) := by
  by_cases hv : ∀ i, v (d i) = 0
  · simp [see_chart, see_single, hv, hf]
  obtain ⟨i, hi⟩ := not_forall.mp hv
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), h.see_eq v hi, see_single]
  exact fun j _ hne => by rw [see_single, h.alone v hi hne, zero_smul, hf]

end Good

variable {s : Script B.D A}

lemma Valid.see_good (h : s.Valid) (v) : (s.see v).Good := by
  obtain ⟨_, _, _, _, h, rfl⟩ := h; exact h.see_good v

lemma Valid.rel_good (h : s.Valid) (z) : (s.rel z).Good := h.see_good (B.readRel z)

lemma Valid.axis_good (h : s.Valid) (i p z) : (s.axis i p z).Good :=
  h.see_good (B.readAxis i p z)

/-- Prime support on an axis. -/
def primes (s : Script B.D A) (i : Bool) := B.supp (B.side i s.peak)

lemma axis_of_notMem (s : Script B.D A) (i) {p} (hp : p ∉ s.primes i) (z) : s.axis i p z = 0 := by
  ext a b
  have h := s.abs_see_le_peak (B.readAxis i p z) a b
  rw [see_readAxis, Surface.readAxis_apply] at h
  rw [primes, B.mem_supp, not_ne_iff] at hp
  simpa [hp] using h

lemma Valid.good_prime (h : s.Valid) (i) {p} (hp : p ∈ s.primes i) : p ∈ B.good := by
  by_contra hn
  rw [primes, B.mem_supp] at hp
  apply hp
  ext z
  change B.readAxis i p z s.peak = 0
  apply le_antisymm _ ((B.readAxis i p z).nonneg s.peak_nonneg)
  rw [see_peak_le]
  obtain ⟨ι,f,d,t,h,rfl⟩ := h
  have hd (j) : B.readAxis i p z (d j) = 0 := by
    rw [Surface.readAxis_apply, (h.slot j).depth_bad i hn]; rfl
  rw [see_chart]
  simp [hd]

end Script
end OAI.NumberTheory.Langlands.BlochKato
