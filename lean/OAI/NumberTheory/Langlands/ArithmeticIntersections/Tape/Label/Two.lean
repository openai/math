module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Bill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# Two translated bands

The arithmetic intersection price `B(max)-B(f)-B(g)+B(min)` for
bands translated by j log p.
-/

public section
noncomputable section
-- Standard ambient assumptions.
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open MeasureTheory.Langlands

open Profile TimeGroup Arith Set _root_.MeasureTheory
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable [SecondCountableTopology G]
variable (μ : Measure G) [IsFiniteMeasure μ]
variable {c d : Set G}

lemma measurable_matchVolume (mc : MeasurableSet c) (md : MeasurableSet d) (j : ℕ+) :
    Measurable (matchVolume c d j) := by
  have m : MeasurableSet {x : G × G | x.2 ∈ c ∧ x.2 * x.1 ^ j.val ∈ d} :=
    (mc.preimage measurable_snd).inter (md.preimage (by fun_prop))
  exact (measurable_measure_prodMk_left (ν := haarProb G) m).ennreal_toReal

lemma integrable_matchVolume (mc : MeasurableSet c) (md : MeasurableSet d) (j : ℕ+) :
    Integrable (matchVolume c d j) μ :=
  .of_bound (measurable_matchVolume mc md j).aestronglyMeasurable 1
    (.of_forall fun h => by
      rw [matchVolume,Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)

lemma matchVolume_eq {j : ℕ+} {h : G} (maps : MapsTo (· * h ^ j.val) c d) :
    matchVolume c d j h = (haarProb G).real c :=
  congrArg _ (inter_eq_left.mpr maps)

open Multiplicative

private lemma two_rate (p : Nat.Primes) (x y : ℝ)
    (xy : x < y) (len : y-x ≤ logPrime p)
    (j : ℕ+) (mc : MeasurableSet c) (md : MeasurableSet d)
    {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (h : G) :
    let s := (j.val:ℝ) * logPrime p
    let f := bar x y mc a
    let g := bar (x+s) (y+s) md b
    contact p h (f ⊔ g) =
        a*b*logPrime p * (Real.exp y - Real.exp x) * matchVolume c d j h ∧
      contact p h f = 0 ∧ contact p h g = 0 ∧ contact p h (f ⊓ g) = 0 := by
  intro s f g
  let r : TimeGroup G := (ofAdd (logPrime p), h)
  let t (z : TimeGroup G) := z.1.toAdd
  have time (z) (i : ℕ+) : t (z * r ^ i.val) = t z + (i.val:ℝ)*logPrime p := by
    simp [t,r]
  have per (i : ℕ+) : logPrime p ≤ (i.val:ℝ)*logPrime p :=
    le_mul_of_one_le_left (logPrime_pos p).le (by exact_mod_cast i.pos)
  have sep : y ≤ x+s := by linarith [show logPrime p ≤ s from per j]
  have ft (z) (hz : f z ≠ 0) : x < t z ∧ t z ≤ y := by
    have : z ∈ rect x y c := by_contra fun m => hz (bar_notMem _ _ m)
    exact this.1
  have gt (z) (hz : g z ≠ 0) : x+s < t z ∧ t z ≤ y+s := by
    have : z ∈ rect (x+s) (y+s) d := by_contra fun m => hz (bar_notMem _ _ m)
    exact this.1
  have dis (z) : f z = 0 ∨ g z = 0 := or_iff_not_imp_left.mpr fun nf => by
    by_contra ng
    linarith [(ft z nf).2, (gt z ng).1]
  have val (z) : (f ⊔ g) z = f z + g z := by rcases dis z with e|e <;> simp [e]
  have min0 (z) : (f ⊓ g) z = 0 := by rcases dis z with e|e <;> simp [e]
  have late (z) (i : ℕ+) (nz : f z ≠ 0 ∨ g z ≠ 0) : f (z * r ^ i.val) = 0 := by
    have lt : x < t z := nz.elim (fun h => (ft z h).1)
      (fun h => xy.trans_le sep |>.trans (gt z h).1)
    by_contra ne
    linarith [(ft _ ne).2,time z i,per i]
  have self' (z) (i : ℕ+) (nz : g z ≠ 0) : g (z * r ^ i.val) = 0 := by
    by_contra ne
    linarith [(gt z nz).1, (gt _ ne).2,time z i,per i]
  have zero (v : Profile G) (van : ∀ z i, v z ≠ 0 → v (z * r ^ (i:ℕ+).val) = 0) :
      contact p h v = 0 := by
    change logPrime p * ∑' i : ℕ+, ∫ z, scale z * v z * v (z * r ^ i.val) ∂kappa G = 0
    have point (z) (i : ℕ+) : scale z * v z * v (z * r ^ i.val) = 0 := by
      by_cases hz : v z = 0
      · simp [hz]
      · simp [van z i hz]
    simp [point]
  refine ⟨?_,zero f (fun z i nz => late z i (.inl nz)), zero g self',
    zero _ (fun _ _ _ => min0 _)⟩
  have point (z) (i : ℕ+) :
      scale z * (f ⊔ g) z * (f ⊔ g) (z * r ^ i.val) =
        scale z * f z * g (z * r ^ i.val) := by
    rw [val,val]
    by_cases ng : g z = 0
    · by_cases nf : f z = 0
      · simp [ng,nf]
      · rw [late z i (.inl nf),ng]; ring
    · simp [late z i (.inr ng),self' z i ng]
  change logPrime p * ∑' i : ℕ+, (∫ z, scale z * (f ⊔ g) z * (f ⊔ g) (z * r ^ i.val)
    ∂kappa G) = _
  simp_rw [point]
  rw [tsum_eq_single j]
  swap
  · intro i ne
    refine (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)).trans (integral_zero ..)
    by_cases nf : f z = 0
    · simp [nf]
    apply mul_eq_zero_of_right
    by_contra ng
    obtain ⟨lo,hi⟩ := ft z nf
    obtain ⟨lo',hi'⟩ := gt _ ng
    dsimp only [s] at lo' hi'
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => ne (Subtype.ext e)) with l|l
    · have : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast l
      linarith [time z i,mul_le_mul_of_nonneg_right this (logPrime_pos p).le]
    · have : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast l
      linarith [time z i,mul_le_mul_of_nonneg_right this (logPrime_pos p).le]
  let w := c ∩ (fun k => k * h ^ j.val) ⁻¹' d
  have mw : MeasurableSet w := mc.inter (md.preimage (by fun_prop))
  let box : Box (logPrime p) := ⟨⟨x,y,xy,len⟩,1,one_pos⟩
  have aligned (z) :
      scale z * f z * g (z * r ^ j.val) = a*b * (scale z * box.bar mw z) := by
    change scale z * bar x y mc a z * bar (x+s) (y+s) md b _ =
      a*b * (scale z * bar x y mw 1 z)
    have iff' : z ∈ rect x y w ↔ z ∈ rect x y c ∧ z * r ^ j.val ∈ rect (x+s) (y+s) d := by
      rw [mem_rect,mem_rect,mem_rect,
        show (z * r ^ j.val).1.toAdd = z.1.toAdd + s from time z j]
      simp [w,r,mem_Ioc]
      tauto
    by_cases inW : z ∈ rect x y w
    · obtain ⟨i,k⟩ := iff'.mp inW
      rw [bar_mem _ _ i, bar_mem _ _ k, bar_mem _ _ inW, max_eq_left a0, max_eq_left b0,
        max_eq_left (show (0:ℝ) ≤ 1 from zero_le_one)]
      ring
    rw [bar_notMem _ _ inW,mul_zero,mul_zero]
    rcases not_and_or.mp (iff'.not.mp inW) with i|k
    · rw [bar_notMem _ _ i,mul_zero,zero_mul]
    · rw [bar_notMem _ _ k,mul_zero]
  simp_rw [aligned]
  rw [integral_const_mul]
  change logPrime p * (a*b * (box.bar mw).moment) = _
  rw [Box.moment_bar]
  change logPrime p * (a*b * ((1 * (Real.exp y - Real.exp x)) * matchVolume c d j h)) = _
  ring

/-- Local price for any two pitch-width rectangles. In particular
applies to bands of a tape, whose width is smaller. -/
theorem bill_two (p : Nat.Primes) (x y : ℝ)
    (xy : x < y) (len : y-x ≤ logPrime p)
    (j : ℕ+) (mc : MeasurableSet c) (md : MeasurableSet d)
    {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    let s := (j.val:ℝ) * logPrime p
    let f := bar x y mc a
    let g := bar (x+s) (y+s) md b
    bill p μ (f ⊔ g) - bill p μ f - bill p μ g + bill p μ (f ⊓ g) =
      a*b*logPrime p * (Real.exp y - Real.exp x) * ∫ h, matchVolume c d j h ∂μ := by
  dsimp only
  have i := two_rate p x y xy len j mc md a0 b0
  simp only [bill_eq,contactLaw,(i _).1,(i _).2.1,(i _).2.2.1,(i _).2.2.2,
    integral_zero,integral_const_mul,sub_zero,add_zero]

/-- If returns carry c into d deterministically. -/
lemma match_average_eq (j : ℕ+) (prob : IsProbabilityMeasure μ)
    (maps : ∀ᵐ h ∂μ, MapsTo (· * h ^ j.val) c d) :
    (∫ h, matchVolume c d j h ∂μ) = (haarProb G).real c := by
  rw [integral_congr_ae (maps.mono fun h hh => matchVolume_eq hh)]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
