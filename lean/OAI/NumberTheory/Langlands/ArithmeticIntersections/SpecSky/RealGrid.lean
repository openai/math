module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.SkySmooth
public import OAI.NumberTheory.Langlands.UOpsDual
import OAI.Analysis.Langlands.Integral
import OAI.NumberTheory.Langlands.CompactFourierBasic

/-!
# Real arrays and the selector criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate



namespace SpecSky

open Analysis.Langlands

open scoped Frobenius Topology
open scoped Classical

variable {G : Type*} [Group G] [TopologicalSpace G]

def mate (p : StarIndex G) : StarIndex G := (p.1.dual, -p.2)

@[simp] lemma mate_mate (p : StarIndex G) : mate (mate p) = p := by simp [mate]

lemma mate_char (p : StarIndex G) (g) : (mate p).1.char g = conj (p.1.char g) := by
  rw [mate, UDual.char_dual]
  change (p.1.ρ g⁻¹).trace = conj (p.1.ρ g).trace
  rw [p.1.urep.ρ_inv, Matrix.trace_conjTranspose]
  rfl

lemma mate_dim (p : StarIndex G) : (mate p).1.dim = p.1.dim := p.1.dim_dual

def RealGrid (a : Grid G) : Prop :=
  ∀ p g, (mate p).1.poly (a (mate p)) g = conj (p.1.poly (a p) g)

def closedSet (S : Finset (StarIndex G)) : Prop := ∀ p, mate p ∈ S ↔ p ∈ S

def close (S : Finset (StarIndex G)) : Finset (StarIndex G) := S ∪ S.image mate

lemma subset_close (S : Finset (StarIndex G)) : S ⊆ close S := Finset.subset_union_left

lemma closed_close (S : Finset (StarIndex G)) : closedSet (close S) := by
  have h (p) (hp : p ∈ close S) : mate p ∈ close S := by
    simp only [close, Finset.mem_union, Finset.mem_image] at *
    rcases hp with hp | ⟨q,hq,rfl⟩
    · exact Or.inr ⟨_,hp,rfl⟩
    · exact Or.inl (by simpa)
  exact fun p ↦ ⟨fun hp ↦ by simpa using h _ hp, h p⟩

def Supported (a : Grid G) (S : Finset (StarIndex G)) : Prop := ∀ p ∉ S, a p = 0

def challenge (a : Grid G) (S : Finset (StarIndex G)) : Grid G :=
  fun p ↦ if p ∈ S then -a p else 0

lemma challenge_supported (a : Grid G) (S) : Supported (challenge a S) S :=
  fun _ hp ↦ ite_eq_right hp

variable {a : Grid G} {T : Finset (StarIndex G)}

lemma RealGrid.challenge_real (ha : RealGrid a) (h : closedSet T) :
    RealGrid (challenge a T) := by
  intro p g
  by_cases hp : p ∈ T
  · simpa [challenge, h p, hp, UDual.poly_apply] using ha p g
  · simp [challenge, h p, hp, UDual.poly_zero]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma poly_spec (f : Profile G) (p : StarIndex G) (g) :
    p.1.poly (spec f p) g = p.1.dim *
      ∫ z, (f z:ℂ) * timeChar p.2 z.1 * p.1.char (z.2⁻¹*g) ∂kappa G := by
  have hi := (TimeMode.urep p).integrable_fourier (color_signal f |>.integrable (μ := kappa G))
  rw [UDual.poly_apply]
  change _ * (sample (color f) _ _ * _).trace = _
  rw [sample_eq_integral (color_signal f).integrable, ← integral_matrix_mul_right hi,
    ← integral_matrix_trace]
  · congr 1
    apply integral_congr_ae
    filter_upwards with z
    change (color f z • TimeMode.ρ p z⁻¹ * p.1.ρ g).trace = _ * (p.1.ρ _).trace
    erw [TimeMode.ρ_apply, Prod.fst_inv, Prod.snd_inv, timeChar_inv, neg_neg,
      smul_smul, smul_mul_assoc, Matrix.trace_smul, map_mul, color_apply]
    rfl
  · exact hi.mul_const _

lemma spec_real (f : Profile G) : RealGrid (spec f) := by
  intro p g
  rw [poly_spec, poly_spec, mate_dim, map_mul, ← integral_conj]
  simp [mate_char, show (mate p).2 = -p.2 from rfl]

variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
variable (s : SpecSky E S h)

lemma Supported.sum_q (ha : Supported a T) : s.q a = ∑ p ∈ T, s.term a p := by
  rw [q, cross, mul_div_cancel_left₀ _ (by norm_num), L, tsum_eq_sum (s := T),
    Complex.re_sum]
  · apply Finset.sum_congr rfl
    intro p _
    simp [Pi.mul_apply, Matrix.star_eq_conjTranspose, trace_square, term]
    simp [sq]
  · intro p hp; simp [ha p hp]

lemma q_challenge (a : Grid G) (T) : s.q (challenge a T) = ∑ p ∈ T, s.term a p := by
  rw [(challenge_supported a T).sum_q]
  exact Finset.sum_congr rfl fun p hp ↦ by simp [term, challenge, hp]

lemma cross_challenge (a : Grid G) (T) : s.cross a (challenge a T) = -(2 * s.q (challenge a T)) := by
  have he : challenge a T * star a = (-1:ℂ) • (challenge a T * star (challenge a T)) := by
    funext p
    by_cases hp : p ∈ T <;> simp [challenge, hp]
  rw [cross, he, L_smul, q, cross, neg_one_mul, Complex.neg_re]
  ring

/-- Selector property, to be proved by long-time smooth windows. -/
def Selects : Prop :=
  ∀ (a : Grid G) (T), RealGrid a → Supported a T → closedSet T → s.Achievable a

variable {s}

lemma Selects.challenge (hs : s.Selects) (f : Profile G) (T) :
    s.Achievable (SpecSky.challenge (spec f) (close T)) :=
  hs _ _ ((spec_real f).challenge_real (closed_close T)) (challenge_supported _ _) (closed_close T)

variable [T2Space G] [SecondCountableTopology G]

lemma Selects.lower (hs : s.Selects) : s.Lower := by
  intro f
  by_cases he : E f = ⊤
  · simp [he]
  rw [Q, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T ↦ (Finset.sum_le_sum_of_subset (subset_close T)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ s.term_nonneg _ p),
    ENNReal.ofReal_le_iff_le_toReal he]
  have h := (hs.challenge f T).dual f he
  rw [cross_challenge, q_challenge] at h
  linarith

omit [T2Space G] [SecondCountableTopology G] in
lemma challenge_tail (ha : s.Fast a) :
    s.Melts atTop (fun T ↦ a + challenge a (close T)) 0 where
  point p _ := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({p} : Finset _)] with T h
    simp [challenge, subset_close T (show p ∈ T from h (by simp))]
  envelope := ⟨_,ha.fades, Eventually.of_forall fun T p ↦ by
    by_cases h : p ∈ close T <;> simp [challenge, h]⟩

lemma Selects.cancels (hs : s.Selects) : s.Cancels := by
  intro f hf ε he
  have ha := hf.fast s
  have ht := (challenge_tail ha).q
  rw [q_zero] at ht
  obtain ⟨T,hT⟩ := (ht.eventually (gt_mem_nhds he)).exists
  obtain ⟨g,hg,ge,hm⟩ := (hs.challenge f T).regularize
  obtain ⟨n,hn⟩ := ((ha.melts.add hm).q.eventually (gt_mem_nhds hT)).exists
  exact ⟨g n, hg n, ge n, le_of_lt hn⟩

lemma Selects.exact (hs : s.Selects) : s.Exact :=
  of_lower_cancels hs.lower hs.cancels

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
