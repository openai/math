module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spectrum.Detect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraBasic

/-!
# Advancing two records at no cost given extra tail tests
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace ResidueTube

open scoped RealInnerProductSpace
variable [VerticalSystem]
variable {p : ℕ} [Fact p.Prime] {N L X : Type} [Nontrivial N]
variable [Finite X] [Finite L] [Nonempty L]

/-- Digit reading for an individual letter indicator. -/
def lamp (p : ℕ) [Fact p.Prime] (i : X) : Reading p X :=
  Reading.digit 1 (({i} : Set X).indicator 1)

variable [SaveAPI] [DigitLaws]
variable (w : Window p N) {S : w.State L} {x : L → X} {a : Apt N} {t : ℝ}

lemma held_of_lamps (hx : w.Held S (0,t) x)
    {v s : Plane} (hs : s ≠ 0) {R : ℝ} (hR : 0 < R)
    (h : ∀ i, ∀ q ∈ slab s R (p*R), ENNReal.ofReal ⟪v,q⟫ ≤
      (w.spectrum S).profile a t x (lamp p i) q) :
    w.Held S (a.atTime t v) x := by
  classical
  intro f
  let y : X → ℤ := f.indicator 1
  have hit : w.Held S (a.atTime t v) (fun l => (y (x l) : ZMod (p^1))) := by
    apply w.copy_mod hx hs hR
    apply Filter.Eventually.of_forall
    intro q hq
    have he : (fun i => (y i : AinfC p)) =
        ∑ i ∈ f.toFinite.toFinset, ({i} : Set X).indicator 1 := by
      funext i
      simp [y, Finset.sum_apply, Set.indicator]
    rw [he, (w.spectrum S).profile_digit, map_sum]
    apply ((w.spectrum S).cutData t a).le_digitProfile_sum
    intro i _
    exact ((w.spectrum S).profile_digit ..).le.trans' (h i q hq)
  rw [pow_one] at hit
  convert hit {1} using 1
  ext l
  simp only [Set.mem_preimage, Set.mem_singleton_iff, y]
  by_cases hmem : x l ∈ f <;> simp [hmem]

omit [DigitLaws] in
lemma held_hull (hx : w.Held S (0,t) x)
    {v₀ v₁ v : Plane} (h₀ : w.Held S (a.atTime t v₀) x)
    (h₁ : w.Held S (a.atTime t v₁) x)
    (h : ∀ q : Plane, ⟪v,q⟫ ≤ max ⟪v₀,q⟫ ⟪v₁,q⟫) :
    w.Held S (a.atTime t v) x := by
  refine ((w.spectrum S).bits_iff hx ..).mpr fun y q => ?_
  rcases le_max_iff.mp (h q) with hh|hh
  · exact (ENNReal.ofReal_le_ofReal hh).trans (((w.spectrum S).bits_iff hx ..).mp h₀ y q)
  · exact (ENNReal.ofReal_le_ofReal hh).trans (((w.spectrum S).bits_iff hx ..).mp h₁ y q)

omit [VerticalSystem] [SaveAPI] [DigitLaws] in
lemma smul_le_pos {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (v q : Plane) :
    ⟪c • v,q⟫ ≤ ⟪v,q⟫⁺ := by
  rw [real_inner_smul_left]
  exact (mul_le_mul_of_nonneg_left (le_posPart _) hc.1).trans
    (mul_le_of_le_one_left (posPart_nonneg _) hc.2)

omit [DigitLaws] in
lemma held_between (hx : w.Held S (0,t) x)
    {v z : Plane} {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
    (h₀ : w.Held S (a.atTime t z) x)
    (h₁ : w.Held S (a.atTime t (v+z)) x) :
    w.Held S (a.atTime t (b • v + z)) x :=
  held_hull w hx h₀ h₁ fun q => by
    rw [inner_add_left, inner_add_left]
    exact (add_le_add (smul_le_pos hb v q) le_rfl).trans (by
      change max ⟪v,q⟫ 0 + _ ≤ _
      rw [← max_add_add_right, zero_add, max_comm])

omit [VerticalSystem] [SaveAPI] [DigitLaws] in
private lemma steps (P : ℝ → Prop) {e : ℝ} (he : 0 < e) (h₀ : P 0)
    (h : ∀ b c, b ∈ Set.Icc (0:ℝ) 1 → c ∈ Set.Icc (0:ℝ) 1 → b ≤ c →
      c-b ≤ e → P b → P c) : P 1 := by
  have hs (n : ℕ) : P (min (n*e) 1) := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      refine h _ _ ⟨by positivity,min_le_right ..⟩ ⟨by positivity,min_le_right ..⟩
        (min_le_min_right _ (by linarith only [he])) ?_ ih
      rw [sub_le_iff_le_add, add_min, add_comm e]
      exact min_le_min_left _ (by linarith only [he])
  obtain ⟨n,hn⟩ := exists_nat_gt (1/e)
  simpa only [min_eq_right ((div_lt_iff₀ he).mp hn).le] using hs n

/-- Joint records at 0 and s. Side records at both ends with guard
displacements; physical and tail bounds supplied on the spectrum at S. -/
lemma advance
    (hx : w.Held S (0,t) x) {v s : Plane} (hs : s ≠ 0)
    (hjoint : w.Held S (a.atTime t s) x)
    {C : Type} [Finite C] {side : X → C}
    (hside : ∀ z, z = -s ∨ z = s+s →
      w.Held S (a.atTime t z) (side ∘ x) ∧
      w.Held S (a.atTime t (v+z)) (side ∘ x))
    {u : X → AinfC p} {y : X → unitBall (Cp p)}
    (huy : ∀ i, Ainf.theta p (Cp p) (u i) = y i)
    {M : ℕ} (hcard : ∀ c, Nat.card {i // side i = c} ≤ M)
    (hsep : ∀ i j, side i = side j → i ≠ j → IsUnit (u i - u j))
    {r T d : ℝ} (hr : 0 < r) (hd : 0 < d) (hT : 0 < T) (ht : M*r ≤ T-d)
    (hb : T+d ≤ Real.log p)
    (hp : ∀ q, r ≤ |⟪s,q⟫| → |⟪s,q⟫| < T+d →
      ENNReal.ofReal (⟪v,q⟫⁺ + ⟪s,q⟫⁺ + (T+d)) ≤
        (w.spectrum S).profile a t x (.physical y) q)
    {B : ℝ} (hB : 0 < B)
    (htail : ∀ i, ∀ q ∈ slab s (T/p) T, B < ⟪v,q⟫ →
      ENNReal.ofReal (⟪v,q⟫⁺ + ⟪s,q⟫⁺) ≤
        (w.spectrum S).profile a t x (lamp p i) q) :
    w.Held S (a.atTime t v) x := by
  have ppos : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let P (b : ℝ) := w.Held S (a.atTime t (b • v)) x ∧ w.Held S (a.atTime t (b • v+s)) x
  suffices P 1 from (one_smul ℝ v) ▸ this.1
  apply steps P (div_pos (div_pos hd ppos) hB)
  · dsimp only [P]
    have eq : a.atTime t 0 = (0,t) := by simp [Apt.atTime]
    rw [zero_smul, zero_add, eq]; exact ⟨hx,hjoint⟩
  intro b c hb₁ hc₁ hbc hcb H
  have sideAt (z) (hz : z = -s ∨ z = s+s) :
      w.Held S (a.atTime t (b • v + z)) (side ∘ x) :=
    held_between w (Bits.comp hx side) hb₁ (hside z hz).1 (hside z hz).2

  have hit (i : X) (q) (hq : q ∈ slab s (T/p) (p*(T/p))) :
      ENNReal.ofReal (⟪c • v,q⟫ + ⟪s,q⟫⁺) ≤
        (w.spectrum S).profile a t x (lamp p i) q := by
    rw [mul_div_cancel₀ _ ppos.ne'] at hq
    rcases lt_or_ge B ⟪v,q⟫ with hlt | hle
    · exact (ENNReal.ofReal_le_ofReal (add_le_add (smul_le_pos hc₁ v q) le_rfl)).trans
        (htail i q hq hlt)
    have hdq : ⟪c • v,q⟫ ≤ ⟪b • v,q⟫ + d/p := by
      rw [real_inner_smul_left,real_inner_smul_left,add_comm,← sub_le_iff_le_add,← sub_mul]
      exact (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hbc)).trans
        ((le_div_iff₀ hB).mp hcb)

    change |⟪s,q⟫| ∈ Set.Ioo _ _ at hq
    rcases le_total 0 ⟪s,q⟫ with h|h
    · rw [abs_of_nonneg h] at hq
      refine (ENNReal.ofReal_le_ofReal ?_).trans
        ((w.spectrum S).detect hx H.2 (s := s) (by rw [add_sub_cancel_right]; exact H.1)
          (by rw [add_assoc]; exact sideAt _ (.inr rfl))
          huy hcard hsep hr hd.le ht hb ?_ i ⟨hq.1.le,hq.2.le⟩)
      · rw [inner_add_left, posPart_eq_self.mpr h]; linarith only [hdq]
      · intro r' hr' hdt
        have eq := abs_of_pos (hr.trans_le hr')
        rw [inner_add_left]
        exact (ENNReal.ofReal_le_ofReal (add_le_add
          (add_le_add (smul_le_pos hb₁ v r') (le_posPart _)) le_rfl)).trans
          (hp r' (by rwa [eq]) (by rwa [eq]))
    · rw [abs_of_nonpos h, ← inner_neg_left] at hq
      rw [posPart_eq_zero.mpr h, add_zero]
      refine (ENNReal.ofReal_le_ofReal hdq).trans
        ((w.spectrum S).detect hx H.1 (s := -s) (by rw [sub_neg_eq_add]; exact H.2)
          (sideAt _ (.inl rfl))
          huy hcard hsep hr hd.le ht hb ?_ i ⟨hq.1.le,hq.2.le⟩)
      intro r' hr' hdt
      have eq : |⟪s,r'⟫| = ⟪-s,r'⟫ := by
        rw [← abs_neg, ← inner_neg_left, abs_of_pos (hr.trans_le hr')]
      exact (ENNReal.ofReal_le_ofReal (add_le_add
        ((smul_le_pos hb₁ v r').trans (le_add_of_nonneg_right (posPart_nonneg _))) le_rfl)).trans
        (hp r' (by rwa [eq]) (by rwa [eq]))

  constructor
  · exact held_of_lamps w hx hs (div_pos hT ppos) fun i q hq =>
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (posPart_nonneg _))).trans (hit i q hq)
  · apply held_of_lamps w hx hs (div_pos hT ppos)
    intro i q hq
    rw [inner_add_left]
    exact (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (le_posPart _))).trans (hit i q hq)

end ResidueTube
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
