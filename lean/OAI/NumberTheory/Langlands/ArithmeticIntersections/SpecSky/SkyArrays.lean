module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.Sky
public import OAI.NumberTheory.Langlands.FourierDefs

/-!
# Summation envelopes for spectral arrays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace SpecSky

open scoped Analysis.Langlands.Frobenius Matrix Real Topology

abbrev StarIndex (G : Type*) [Group G] [TopologicalSpace G] := UDual G × ℝ
abbrev Grid (G : Type*) [Group G] [TopologicalSpace G] := (p : StarIndex G) → p.1.Mat

def Mild (a : Grid G) : Prop :=
  ∃ c : UDual G → ℝ, ∀ p, ‖a p‖ ≤ c p.1

variable {a b : Grid G}

lemma Mild.star (ha : Mild a) : Mild (star a) := by simpa [Mild] using ha

lemma Mild.add (ha : Mild a) (hb : Mild b) : Mild (a+b) := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨d,hd⟩ := hb
  exact ⟨c+d, fun p ↦ (norm_add_le _ _).trans (add_le_add (hc p) (hd p))⟩

lemma Mild.one : Mild (G := G) 1 := ⟨fun X ↦ ‖(1:X.Mat)‖, fun _ ↦ le_rfl⟩

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
variable (s : SpecSky E S h)

def wt (p : StarIndex G) : ℝ := 1/(4*π) * p.1.dim * (s.M p.1).real {p.2}

lemma wt_nonneg (p) : 0 ≤ s.wt p := by unfold wt; positivity

/-- Envelope for summation against spectral weights.
The arbitrary dimension factor here avoids dependence on norm conventions.
In practice our envelopes are supported in finitely many modes. -/
structure Fades (f : StarIndex G → ℝ) : Prop where
  nn : 0 ≤ f
  mild : ∃ c : UDual G → ℝ, ∀ p, f p ≤ c p.1
  sum (r : UDual G → ℝ) (hr : 0 ≤ r) : Summable fun p ↦ s.wt p * (r p.1 * f p)

def Fast (a : Grid G) : Prop := s.Fades (fun p ↦ ‖a p‖)

variable {s} {f g : StarIndex G → ℝ}

lemma Fades.mono (hf : s.Fades f) (hg : 0 ≤ g) (h : g ≤ f) : s.Fades g := by
  obtain ⟨c,hc⟩ := hf.mild
  refine ⟨hg,⟨c,fun p ↦ (h p).trans (hc p)⟩,fun r hr ↦
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (s.wt_nonneg _) (mul_nonneg (hr _) (hg p))) ?_
      (hf.sum r hr)⟩
  exact fun p ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h p) (hr _))
    (s.wt_nonneg _)

lemma Fades.fast (hf : s.Fades f) (ha : ∀ p, ‖a p‖ ≤ f p) : s.Fast a :=
  hf.mono (fun _ ↦ norm_nonneg _) ha

lemma Fades.add (hf : s.Fades f) (hg : s.Fades g) : s.Fades (f+g) := by
  obtain ⟨c,hc⟩ := hf.mild
  obtain ⟨d,hd⟩ := hg.mild
  refine ⟨add_nonneg hf.nn hg.nn,⟨c+d,fun p ↦ add_le_add (hc p) (hd p)⟩, ?_⟩
  intro r hr
  simpa [mul_add] using (hf.sum r hr).add (hg.sum r hr)

lemma Fades.scale (hf : s.Fades f) (c : UDual G → ℝ) :
    s.Fades (fun p ↦ |c p.1| * f p) := by
  obtain ⟨d,hd⟩ := hf.mild
  refine ⟨fun p ↦ mul_nonneg (abs_nonneg _) (hf.nn p),⟨fun X ↦ |c X| * d X,
    fun p ↦ mul_le_mul_of_nonneg_left (hd p) (abs_nonneg _)⟩, ?_⟩
  intro r hr
  simpa only [mul_assoc] using hf.sum (fun X ↦ r X * |c X|)
    (fun X ↦ mul_nonneg (hr X) (abs_nonneg _))

lemma Fast.fades (ha : s.Fast a) : s.Fades (fun p ↦ ‖a p‖) := ha

lemma Fast.mild (ha : s.Fast a) : Mild a := ha.fades.mild

lemma fast_zero (s : SpecSky E S h) : s.Fast 0 := by
  simp [Fast]
  exact ⟨le_rfl, ⟨0,fun _ ↦ le_rfl⟩, by simp⟩

lemma Fast.star (ha : s.Fast a) : s.Fast (star a) := by simpa [Fast] using ha

lemma Fast.add (ha : s.Fast a) (hb : s.Fast b) : s.Fast (a+b) :=
  (ha.fades.add hb.fades).fast fun _ ↦ norm_add_le _ _

lemma Fast.smul (ha : s.Fast a) (c : ℂ) : s.Fast (c • a) := by
  simpa [Fast, norm_smul] using ha.fades.scale (fun _ ↦ ‖c‖)

lemma Fast.real_smul (ha : s.Fast a) (c : ℝ) : s.Fast (c • a) := by
  simpa using ha.smul c

lemma Fast.mul_left (hb : s.Fast b) (ha : Mild a) : s.Fast (a*b) := by
  obtain ⟨c,hc⟩ := ha
  exact (hb.fades.scale c).fast fun p ↦ (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ((hc p).trans (le_abs_self _)) (norm_nonneg _))

lemma Fast.mul_right (ha : s.Fast a) (hb : Mild b) : s.Fast (a*b) := by
  simpa using (ha.star.mul_left hb.star).star

variable {ι : Type*} {l : Filter ι} {A B : ι → Grid G}

/-- Pointwise convergence on atoms with a common bound for each mode. -/
structure Drifts (s : SpecSky E S h) (l : Filter ι) (A : ι → Grid G) (a : Grid G) : Prop where
  point (p) : s.wt p ≠ 0 → Tendsto (fun i ↦ A i p) l (𝓝 (a p))
  bound : ∃ c : UDual G → ℝ, ∀ᶠ i in l, ∀ p, ‖A i p‖ ≤ c p.1

/-- Pointwise convergence on atoms with an envelope. -/
structure Melts (s : SpecSky E S h) (l : Filter ι) (A : ι → Grid G) (a : Grid G) : Prop where
  point (p) : s.wt p ≠ 0 → Tendsto (fun i ↦ A i p) l (𝓝 (a p))
  envelope : ∃ f, s.Fades f ∧ ∀ᶠ i in l, ∀ p, ‖A i p‖ ≤ f p

lemma Melts.drifts (ha : s.Melts l A a) : s.Drifts l A a := by
  obtain ⟨_,hf,he⟩ := ha.envelope
  obtain ⟨c,hc⟩ := hf.mild
  exact ⟨ha.point,c,he.mono fun _ hi p ↦ (hi p).trans (hc p)⟩

lemma Mild.drifts (ha : Mild a) : s.Drifts l (fun _ ↦ a) a := by
  obtain ⟨c,hc⟩ := ha
  exact ⟨fun _ _ ↦ tendsto_const_nhds,c,Eventually.of_forall fun _ ↦ hc⟩

lemma Fast.melts (ha : s.Fast a) : s.Melts l (fun _ ↦ a) a :=
  ⟨fun _ _ ↦ tendsto_const_nhds,_,ha.fades,Eventually.of_forall fun _ _ ↦ le_rfl⟩

lemma Melts.add (ha : s.Melts l A a) (hb : s.Melts l B b) :
    s.Melts l (fun i ↦ A i + B i) (a+b) := by
  obtain ⟨_,hf,hA⟩ := ha.envelope
  obtain ⟨_,hg,hB⟩ := hb.envelope
  refine ⟨fun p h ↦ (ha.point p h).add (hb.point p h), _, hf.add hg, ?_⟩
  filter_upwards [hA,hB] with i hi hj p
  exact (norm_add_le _ _).trans (add_le_add (hi p) (hj p))

lemma Melts.star (ha : s.Melts l A a) : s.Melts l (fun i ↦ star (A i)) (star a) :=
  ⟨fun p h ↦ (ha.point p h).star, by simpa using ha.envelope⟩

lemma Drifts.star (ha : s.Drifts l A a) : s.Drifts l (fun i ↦ star (A i)) (star a) :=
  ⟨fun p h ↦ (ha.point p h).star, by simpa using ha.bound⟩

lemma Melts.mul_left (hb : s.Melts l B b) (ha : s.Drifts l A a) :
    s.Melts l (fun i ↦ A i * B i) (a*b) := by
  obtain ⟨c,hA⟩ := ha.bound
  obtain ⟨_,hf,hB⟩ := hb.envelope
  refine ⟨fun p h ↦ (ha.point p h).mul (hb.point p h), _, hf.scale c, ?_⟩
  filter_upwards [hA,hB] with i hi hj p
  exact (norm_mul_le _ _).trans
    (mul_le_mul ((hi p).trans (le_abs_self _)) (hj p) (norm_nonneg _) (abs_nonneg _))

lemma Melts.mul_right (ha : s.Melts l A a) (hb : s.Drifts l B b) :
    s.Melts l (fun i ↦ A i * B i) (a*b) := by
  simpa using (ha.star.mul_left hb.star).star

lemma Melts.congr (ha : s.Melts l A a) (he : ∀ p, s.wt p ≠ 0 → a p = b p) :
    s.Melts l A b :=
  ⟨fun p h ↦ he p h ▸ ha.point p h, ha.envelope⟩

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
