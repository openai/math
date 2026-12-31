module

public import OAI.AlgebraicGeometry.Langlands.Betti.KData.Harmonic
public import OAI.AlgebraicGeometry.Langlands.Betti.Analytic
public import OAI.AlgebraicGeometry.Langlands.Betti.CuspData.Tame

/-!
Opposition, Hard Lefschetz and Hodge-Riemann from harmonic theory.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Form.Both

variable {X : Type} [TopologicalSpace X] [PlotSpace X] {k p q : ℕ} {a : Form X}

/-- The only possible type is (q,p), modulo painted exact forms. -/
lemma defect (h : Both k p q a) (f : ℕ → ℕ → ℂ) (r : ℂ)
    (hf : ∀ i j, i+j=k → p ≤ j → q ≤ i → f i j = r) :
    ∃ (g : ℕ → ℕ → ℂ) (t : Form X), paint f (cc a) - r • cc a = paint g (d t) := by
  obtain ⟨b,hb,t,ht⟩ := h.also
  let g := fun i j => if q ≤ i then 0 else f i j - r
  have hz := mem_band'.mp hb g (fun i j hi => ite_eq_left hi)
  have hs : cc a ∈ band X (fun i j => i+j=k ∧ p ≤ j) :=
    band_and (cc_mem_grade h.grade)
      (cc_mem_band (Q := fun _ j => p ≤ j) h.fil (fun _ _ hp => hp)) fun _ _ => And.intro
  refine ⟨g,t,?_⟩
  rw [ht, map_sub, hz, sub_zero, sub_eq_iff_eq_add, ← paint_const, ← paint_add]
  apply paint_congr hs
  intro i j h
  by_cases hi : q ≤ i
  · simp [g, hi, hf _ _ h.1 h.2 hi]
  · simp [g, hi]

lemma high (h : Both k p q a) (hk : k < p+q) :
    ∃ (g : ℕ → ℕ → ℂ) (t : Form X), cc a = paint g (d t) := by
  simpa [paint_const] using h.defect (fun _ _ => 1) 0 (by intros; omega)

lemma phase_piece (h : Both k p q a) (hk : p+q=k) :
    ∃ (g : ℕ → ℕ → ℂ) (t : Form X),
      Ci (cc a) - (-1 : ℂ)^k • phase q p • cc a = paint g (d t) := by
  rw [smul_smul]
  apply h.defect
  intro i j hij hp hq
  rw [show j=p by omega, show i=q by omega, ← hk, ← phase_sq, mul_assoc, phase_inverse, mul_one]

end Form.Both

namespace KData
open Form Filter Topology _root_.MeasureTheory
open scoped ComplexConjugate

variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ} [PureDim X n]
  [Nice X] [MeasurableSpace X] [BorelSpace X] (s : KData X n)


variable {k p q : ℕ} {a b : Form X}

lemma pair_grade (hg : a ∈ grade X k) (ha : s.Sq (cc a)) (hd : d a = 0)
    (hb : s.Sq b) (hd' : d b = 0) :
    revSign k * total n (a * b) = inner ℂ (s.j (s.project (cc a))) (s.project b) := by
  rw [← s.pair_project ha (by rw [d_cc, hd, map_zero]) hb hd', cc_cc, rev_grade hg,
    smul_mul_assoc, total_smul, smul_eq_mul]

lemma annihilate (hg : a ∈ grade X k) (hd : d a = 0) (ha : cc a ∈ s.nullSq)
    (hb : s.Sq b) (hd' : d b = 0) : total n (a*b) = 0 := by
  obtain ⟨ha,h⟩ := s.mem_nullSq.mp ha
  rw [← one_mul (total ..), ← revSign_sq k, mul_assoc, s.pair_grade hg ha hd hb hd',
    h, map_zero, inner_zero_left, mul_zero]

omit [Nice X] [MeasurableSpace X] [BorelSpace X] in
lemma comm_pow (a) (r : ℕ) : s.Ω^r * a = a * s.Ω^r :=
  (Commute.pow_left (s.K.comm a : Commute s.Ω a) r).eq

variable [CompactSpace X]

lemma radical (hg : a ∈ grade X k) (hd : d a = 0) (h : s.project (cc a) = 0) :
    Radical (totalLinear X n) a :=
  fun _ hd' => s.annihilate hg hd (s.mem_nullSq.mpr ⟨s.sq_all _,h⟩) (s.sq_all _) hd'

include s in
lemma opposite (hk : k < p+q) (ha : Both k p q a) : Radical (totalLinear X n) a := by
  obtain ⟨g,t,he⟩ := ha.high hk
  obtain ⟨c⟩ := (s.K.tame n).cutoffs
  intro b hb
  apply s.annihilate ha.grade ha.closed _ (s.sq_all b) hb
  rw [he]
  exact s.null_paint c g (s.null_exact c (s.sq_all _) (s.sq_all _))

lemma cc_primitive {r : ℕ} (hp : a * s.Ω^r ∈ LinearMap.range d) :
    s.Ω^r * cc a ∈ s.nullSq := by
  obtain ⟨c⟩ := (s.K.tame n).cutoffs
  obtain ⟨t,ht⟩ := hp
  have h : d (cc t) ∈ s.nullSq := s.null_exact c (s.sq_all _) (s.sq_all _)
  rw [d_cc, ht, ← s.comm_pow, map_mul, map_pow, s.K.real] at h
  exact h

lemma hard (hk : k ≤ n) (hg : a ∈ grade X k) (hd : d a = 0)
    (he : a * s.Ω^(n-k) ∈ LinearMap.range d) : Radical (totalLinear X n) a := by
  obtain ⟨c⟩ := (s.K.tame n).cutoffs
  exact s.radical hg hd (s.project_zero_of_lefschetz c (Nat.add_sub_of_le hk)
    (s.sq_all _) (cc_mem_grade hg) (s.cc_primitive he))

lemma null_phase (hk : p+q=k) (ha : Both k p q a) :
    Ci (cc a) - (-1 : ℂ)^k • phase q p • cc a ∈ s.nullSq := by
  obtain ⟨c⟩ := (s.K.tame n).cutoffs
  obtain ⟨g,t,h⟩ := ha.phase_piece hk
  rw [h]
  exact s.null_paint c g (s.null_exact c (s.sq_all _) (s.sq_all _))

open scoped ComplexOrder

lemma positive_primitive {r : ℕ} (hk : k+r=n) (hg : a ∈ grade X k) (hd : d a = 0)
    (hb : d b = 0) (hw : Ci (cc a) - b ∈ s.nullSq)
    (hp : a * s.Ω^(r+1) ∈ LinearMap.range d)
    (hne : ¬ Radical (totalLinear X n) a) :
    0 < revSign k * total n (a * b * s.Ω^r) := by
  obtain ⟨c⟩ := (s.K.tame n).cutoffs
  have he : s.project (s.Ω^r * Ci (cc a)) = s.project (s.Ω^r * b) := by
    apply s.project_eq; rw [← mul_sub]
    exact s.null_omega_pow c r hw
  have ne : s.project (cc a) ≠ 0 := fun h => hne (s.radical hg hd h)
  have hb' : d (s.Ω^r * b) = 0 := by rw [s.K.d_pow_mul, hb, mul_zero]
  rw [mul_assoc, ← s.comm_pow, s.pair_grade hg (s.sq_all _) hd (s.sq_all _) hb',
    ← he, s.project_primitive c hk (s.sq_all _) (cc_mem_grade hg) (s.cc_primitive hp),
    inner_smul_right, s.inner_j, inner_self_eq_norm_sq_to_K]
  have : 0 < (r.factorial : ℝ) * ‖s.project (cc a)‖^2 :=
    mul_pos (by exact_mod_cast Nat.factorial_pos _) (pow_pos (norm_pos_iff.mpr ne) _)
  simpa using Complex.zero_lt_real.mpr this

lemma hr (hk : k ≤ n)
    (f : Fin (k+1) → Form X) (hf : ∀ p, Both k p.val (k-p.val) (f p))
    (a w : Form X) (ha : a = ∑ p, f p)
    (hw : w = ∑ p : Fin (k+1), phase (k-p.val) p.val • cc (f p))
    (hp : a * s.Ω^(n-k+1) ∈ LinearMap.range d)
    (hne : ¬ Radical (totalLinear X n) a) :
    0 < revSign (k+1) * total n (a * w * s.Ω^(n-k)) := by
  have hg : a ∈ grade X k := by
    rw [ha]; exact Submodule.sum_mem _ fun p _ => (hf p).grade
  have hd : d a = 0 := by simp [ha, fun p => (hf p).closed]
  have hb : d ((-1 : ℂ)^k • w) = 0 := by simp [hw, d_cc, fun p => (hf p).closed]
  have hm : Ci (cc a) - (-1 : ℂ)^k • w ∈ s.nullSq := by
    rw [ha, hw, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun p _ => s.null_phase (by omega) (hf p)
  have pos := s.positive_primitive (Nat.add_sub_of_le hk) hg hd hb hm hp hne
  rw [mul_smul_comm, smul_mul_assoc, total_smul, smul_eq_mul, ← mul_assoc] at pos
  rwa [revSign_succ, mul_comm _ (revSign k)]

end KData

open Form

variable {X : Type} [TopologicalSpace X] [PlotSpace X] [Nice X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} [PureDim X n]

lemma Cusp.opposite (h : Cusp X n)
    {k p q : ℕ} (hk : k < p+q) {a} (ha : Both k p q a) :
    Radical (totalLinear X n) a := by
  obtain ⟨U,_,_,f,ι,_,g,h⟩ := h
  have := h.nice
  have := h.iso.pureDim n
  borelize U
  let := Fintype.ofFinite ι
  have ht := h.tame
  let s : KData U n := ⟨h.metric,ht.toKaehler⟩
  have hf := h.iso.holo
  obtain ⟨c⟩ := ht.cutoffs
  have sq (b) : s.Sq (pull hf b) := s.sq_bounded ht (h.bounded_pull b)
  have hnull : cc (pull hf a) ∈ s.nullSq := by
    obtain ⟨r,t,he⟩ := ha.high hk
    rw [← pull_cc, he, pull_paint, pull_d]
    exact s.null_paint c _ (s.null_exact c (sq t) (by rw [← pull_d]; exact sq _))
  intro b hb
  change total n (a*b) = 0
  rw [← (conull_transfer n h.iso h.injective h.null _).2, map_mul]
  exact s.annihilate (pull_mem_grade hf ha.grade) (by rw [← pull_d, ha.closed, map_zero])
    hnull (sq b) (by rw [← pull_d, hb, map_zero])

theorem Form.total_output : AnalyticOutput n (totalLinear X n) where
  stokes a := stokes n (compactly_all a)
  top a := total_proj n a
  conj a := total_cc n a
  nonzero _ := totalLinear_ne X n
  positive a := total_pos (lOne_all n a)
  opposite h _ _ _ hk _ ha := by
    rcases h with h | ⟨ω,h⟩
    · exact h.opposite hk ha
    · exact KData.opposite ⟨ω,h⟩ hk ha
  hard hω _ hk _ ha hd he := KData.hard ⟨_,hω⟩ hk ha hd he
  hr hω _ hk _ f hf a w ha hw hp hne := KData.hr ⟨_,hω⟩ hk f hf a w ha hw hp hne

theorem analytic_solution : AnalyticClaim := by
  intro Y _ _ _ _ m _
  borelize Y
  exact ⟨_,Form.total_output⟩

end OAI.AlgebraicGeometry.Langlands.Betti
