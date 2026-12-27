module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Freq

/-!
# Time bands for patching

For slope ratio hi/lo < 1.01, two sufficiently narrow time bands admit
at most one aligning relative Frobenius offset. We use actual alignments.
Cutoff matching ensures inequalities of cutoff frequencies in aligned
bands taken to have constant frequencies at the relevant cutoffs.

A day is a measurable time band in the fundamental interval
with a phase witnessing membership.
A calendar partitions into days respecting a given finite set of cutoffs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid
open P3 Set MeasureTheory

structure Day (p : Nat.Primes) where
  times : Set ℝ
  sample : Phase p
  meas : MeasurableSet times
  sub : times ⊆ Ico 0 (Phase.period p)
  mem : sample.time ∈ times
  diam : ∀ t ∈ times, ∀ s ∈ times, t - s ≤ Phase.period p / 4

namespace Day

variable {p : Nat.Primes} {J : Slope} {U V : Day p}

lemma bounded (U : Day p) : Bornology.IsBounded U.times :=
  isCompact_Icc.isBounded.subset (U.sub.trans Ico_subset_Icc_self)

/-- Frequency at the sample phase. -/
def index (U : Day p) (c : ℝ) := freq p c U.sample

/-- Frequency is constant on this day. -/
def Clear (U : Day p) (c : ℝ) : Prop :=
  ∀ q : Phase p, q.time ∈ U.times → freq p c q = U.index c

lemma log_two (p : Nat.Primes) : Real.log 2 ≤ Phase.period p :=
  Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)

lemma log_gap (h : J.hi < 1.01 * J.lo) :
    Real.log J.hi < Real.log J.lo + Real.log 2 / 4 := by
  have l := Real.log_lt_log (by norm_num) (show (1.01:ℝ)^4 < 2 by norm_num)
  rw [Real.log_pow] at l
  norm_num only [Nat.cast_ofNat] at l
  have lt := Real.log_lt_log J.hi_pos h
  rw [Real.log_mul (by norm_num) J.pos.ne'] at lt
  linarith

def Meets (J : Slope) (U V : Day p) (j : ℤ) : Prop :=
  Align p J U.times V.times j

lemma Meets.certified (narrow : J.hi < 1.01 * J.lo)
    {j : ℤ} (h : Meets J U V j) :
    Certified p J U.times V.times (some j) := by
  have le {a b : ℤ} (ha : Meets J U V a) (hb : Meets J U V b) : a ≤ b := by
    obtain ⟨θ,hθ,t,ht,s,hs,e⟩ := ha
    obtain ⟨θ',hθ',t',ht',s',hs',e'⟩ := hb
    have lt : (a : ℝ) < (b : ℝ) + 1 := by
      rw [← mul_lt_mul_iff_left₀ (Phase.period_pos p)]
      linarith only [e,e',U.diam _ ht' _ ht, V.diam _ hs _ hs', log_gap narrow, log_two p,
        Real.log_le_log (J.pos_of_mem hθ) hθ.2, Real.log_le_log J.pos hθ'.1, Phase.period_pos p]
    exact Int.le_of_lt_add_one (by exact_mod_cast lt)
  exact fun g hg => congrArg some (le_antisymm (le h hg) (le hg h))

lemma certified_or (J : Slope) (U V : Day p) :
    Certified p J U.times V.times none ∨ ∃ j, Meets J U V j := by
  by_cases h : ∃ j, Meets J U V j
  · exact .inr h
  · exact .inl (fun j hj => (h ⟨j,hj⟩).elim)

variable {c c' t : ℝ} {j : ℤ}

private def phase (p : Nat.Primes) (t : ℝ) : Phase p := Phase.of p ⟨t,1⟩

private lemma time_phase (ht : t ∈ Ico 0 (Phase.period p)) :
    (phase p t).time = t :=
  Phase.time_of_eq ht

lemma Clear.bound (h : U.Clear c) (ht : t ∈ U.times) :
    U.index c * Phase.period p - t ∈ Ico c (c + Phase.period p) := by
  have eq := time_phase (U.sub ht)
  have mem := freqVal_mem (phase p t) c
  rw [h _ (eq.symm ▸ ht), freqVal, eq] at mem
  exact mem

private lemma period_test {i j : ℤ}
    (h : i * Phase.period p < j * Phase.period p + Phase.period p) : i ≤ j := by
  have lt : (i : ℝ) < (j : ℝ) + 1 := by
    rwa [← mul_lt_mul_iff_left₀ (Phase.period_pos p), add_mul, one_mul]
  exact Int.le_of_lt_add_one (by exact_mod_cast lt)

lemma Meets.forward (h : Meets J U V j)
    (u : U.Clear c) (v : V.Clear c') (hc : c + Real.log J.hi ≤ c') :
    U.index c + j ≤ V.index c' := by
  obtain ⟨θ,hθ,t,ht,s,hs,e⟩ := h
  apply period_test (p:=p)
  rw [Int.cast_add]
  linarith only [hc, e, (u.bound ht).2, (v.bound hs).1, Real.log_le_log (J.pos_of_mem hθ) hθ.2]

lemma Meets.backward (h : Meets J U V j)
    (u : U.Clear c) (v : V.Clear c') (hc : c' ≤ c + Real.log J.lo) :
    V.index c' ≤ U.index c + j := by
  obtain ⟨θ,hθ,t,ht,s,hs,e⟩ := h
  apply period_test (p:=p)
  rw [Int.cast_add]
  linarith only [hc, e, (u.bound ht).1, (v.bound hs).2, Real.log_le_log J.pos hθ.1]

/-! ## Leg intervals -/

/-- There's a frequency in the leg on this day (assuming endpoints clear). -/
def Ringing (U : Day p) (a b : ℝ) : Prop := U.index a < U.index b

variable {a b a' b' : ℝ}

lemma Meets.rings (h : Meets J U V j)
    (ua : U.Clear a) (ub : U.Clear b) (va : V.Clear a') (vb : V.Clear b')
    (ha : a + Real.log J.hi ≤ a') (hb : b' ≤ b + Real.log J.lo)
    (r : V.Ringing a' b') : U.Ringing a b :=
  lt_of_add_lt_add_right
    ((h.forward ua va ha).trans_lt (lt_of_lt_of_le r (h.backward ub vb hb)))

lemma short (U : Day p) (h : b ≤ a + Real.log 2) :
    U.index b ≤ U.index a + 1 :=
  (freq_mono _ (h.trans (add_le_add le_rfl (log_two p)))).trans_eq (freq_add_period ..)

lemma Meets.rung (h : Meets J U V j)
    (ua : U.Clear a) (ub : U.Clear b) (va : V.Clear a') (vb : V.Clear b')
    (ha : a + Real.log J.hi ≤ a') (hb : b' ≤ b + Real.log J.lo)
    (r : V.Ringing a' b') (hs : b ≤ a + Real.log 2) :
    V.index a' = U.index a + j ∧ V.index b' = U.index b + j := by
  have := h.forward ua va ha
  have := h.backward ub vb hb
  have := U.short hs
  unfold Ringing at r
  omega

lemma Ringing.succ (r : U.Ringing a b) (h : b ≤ a + Real.log 2) :
    U.index b = U.index a + 1 :=
  le_antisymm (U.short h) (Int.add_one_le_of_lt r)

lemma Ringing.after (r : U.Ringing a b) (h : b ≤ c) (hc : c ≤ a + Real.log 2) :
    U.index c = U.index a + 1 :=
  le_antisymm (U.short hc) ((Int.add_one_le_of_lt r).trans (freq_mono _ h))

end Day

/-- A finite partition of the time fundamental domain. -/
structure Calendar (p : Nat.Primes) where
  ι : Type
  [finite : Fintype ι]
  day : ι → Day p
  disj : Pairwise (Function.onFun Disjoint (fun i => (day i).times))
  cover : ⋃ i, (day i).times = Ico 0 (Phase.period p)

namespace Calendar

attribute [instance] finite

variable {p : Nat.Primes}

def Clear (K : Calendar p) (c : ℝ) : Prop := ∀ i, (K.day i).Clear c

theorem exists_clear (p : Nat.Primes) (cuts : Finset ℝ) :
    ∃ K : Calendar p, ∀ c ∈ cuts, K.Clear c := by
  let D := Ico 0 (Phase.period p)
  let d := Phase.period p / 4
  have hd : 0 < d := by dsimp [d]; exact div_pos (Phase.period_pos p) (by norm_num)
  let code (t : ℝ) : ℤ × (cuts → ℤ) :=
    (⌊t / d⌋, fun c => freq p c (Day.phase p t))
  have m : Measurable code := by
    have mp : Measurable (Day.phase p) :=
      (Phase.measurable_of).comp
        (P2.TimeType.continuous_mk continuous_id continuous_const).measurable
    exact (Int.floor_mono.measurable.comp (measurable_id'.div_const d)).prodMk
      (_root_.Measurable.of_eval (fun c : cuts => (freq p c).measurable.comp mp))
  have fin : (code '' D).Finite := by
    apply ((finite_Ico 0 4).prod (Set.Finite.pi' (fun c : cuts => (freq p c).finite_range))).subset
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨?_,fun c => mem_range_self _⟩
    change ⌊t/d⌋ ∈ Ico 0 4
    refine ⟨Int.floor_nonneg.mpr (div_nonneg ht.1 hd.le), ?_⟩
    rw [Int.floor_lt, div_lt_iff₀ hd]
    exact ht.2.trans_eq (by dsimp [d]; norm_num; ring)
  let ι := ↥(code '' D)
  let band (i : ι) := D ∩ code ⁻¹' {i.1}
  choose t ht et using fun i : ι => i.2
  let day (i : ι) : Day p :=
    { times := band i
      sample := Day.phase p (t i)
      meas := measurableSet_Ico.inter (m (measurableSet_singleton _))
      sub := inter_subset_left
      mem := by rw [Day.time_phase (ht i)]; exact ⟨ht i,et i⟩
      diam := by
        have h : band i ⊆ Icc (i.1.1 * d) ((i.1.1+1:ℝ) * d) := by
          intro x hx
          have e : code x = i.1 := hx.2
          rw [← e]
          exact ⟨(le_div_iff₀ hd).mp (Int.floor_le (x/d)),
            ((div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x/d))).le⟩
        intro x hx y hy
        change x - y ≤ d
        linarith only [(h hx).2, (h hy).1] }
  let K : Calendar p :=
    { ι := ι
      finite := fin.fintype
      day := day
      disj := fun i j hij => disjoint_left.mpr fun x hx hy =>
        hij (Subtype.ext (Eq.trans (show code x = i.1 from hx.2).symm hy.2))
      cover := Subset.antisymm (iUnion_subset (fun i => (day i).sub))
        (fun x hx => mem_iUnion.mpr ⟨(⟨code x, x, hx, rfl⟩ : ι), hx,rfl⟩) }
  refine ⟨K,fun c hc i q hq => ?_⟩
  change ι at i
  have e : code q.time = code (t i) := Eq.trans hq.2 (et i).symm
  have eq : freq p c (Day.phase p q.time) = freq p c (Day.phase p (t i)) :=
    congrFun (congrArg Prod.snd e) ⟨c,hc⟩
  exact (show freq p c q = freq p c (Day.phase p q.time) by
    rw [freq_apply, freq_apply, Day.time_phase q.time_mem]).trans eq

end Calendar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid
