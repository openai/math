module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rect
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeLemmas

/-!
# The scalar radius: sum, exact reduction, division

Pulse estimates for Ibex (TP §§Y4,6).
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.InkProof

set_option autoImplicit false

private lemma floor_cost {t n : ℤ} (hn : 0 < n) {r : ℝ} (h : |(t : ℝ)| ≤ n * r) :
    |((t / n : ℤ) : ℝ)| ≤ r + 1 := by
  have h' : |n * (t / n)| ≤ |t| + n := by
    rw [eq_sub_iff_add_eq'.mpr (Int.emod_add_mul_ediv t n)]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (Int.emod_nonneg _ hn.ne')]
      gcongr
      exact (Int.emod_lt_of_pos _ hn).le)
  rw [abs_mul, abs_of_pos hn] at h'
  apply le_of_mul_le_mul_left _ (Int.cast_pos.mpr hn : (0 : ℝ) < n)
  rw [mul_add, mul_one]
  refine le_trans ?_ (add_le_add_left h _)
  exact_mod_cast h'

variable {m n : ℕ}

private lemma floor_factor (hn : (n : ℤ) ≠ 0) :
    ∃ f : ZMod (n * m) → ZMod m, ∀ t : ℤ, f t = ((t / n : ℤ) : ZMod m) := by
  choose lift hlift using (ZMod.intCast_surjective (n := n * m))
  refine ⟨fun x => ((lift x / n : ℤ) : ZMod m), fun t => ?_⟩
  obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (hlift (t : ZMod (n * m))).symm
  rw [Nat.cast_mul, mul_assoc, sub_eq_iff_eq_add'] at ha
  dsimp only
  rw [ha, Int.add_mul_ediv_left _ _ hn]
  simp

open Color
variable {R : Type} [CommRing R] {Q : Subring R}

-- Pointwise rounding-down carries representatives of n • x to (reduced) x.
private lemma div_rep (hn : (n : ℤ) ≠ 0)
    {x : Color Q (ZMod (n * m))} {t : Label R ℤ}
    (ht : of Q (t.map Int.cast) = n • x)
    (g : ZMod (n * m) →+* ZMod m) :
    of Q ((t.map (· / (n : ℤ))).map Int.cast) = map Q g.toAddMonoidHom x := by
  obtain ⟨f, hf⟩ := floor_factor (m := m) hn
  obtain ⟨μ, rfl⟩ := of_surjective Q x
  rw [← map_nsmul, Color.of_eq] at ht
  rw [map_of, Color.of_eq]
  convert ht.map f using 1
  apply LocallyConstant.ext
  intro p
  change (((t p / n : ℤ) : ZMod m) - g (μ p)) = f (↑(t p) - n • μ p)
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (μ p)
  rw [← hz, map_intCast, nsmul_eq_mul,
    ← show ((n : ℤ) : ZMod (n * m)) = n from Int.cast_natCast _,
    ← Int.cast_mul, ← Int.cast_sub (t p)]
  rw [hf, Int.sub_mul_ediv_left _ _ hn, Int.cast_sub]

private lemma reduce_intOf (hd : m ∣ n) (t : Label R ℤ) :
    Color.map Q (bellCast hd) (intOf Q n t) = intOf Q m t := by
  rw [intOf_apply, map_of, intOf_apply]
  exact congrArg _ (LocallyConstant.ext fun p => map_intCast (ZMod.castHom hd _) (t p))

variable {U : Type} [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {a : U} {r : ℝ}

theorem bounded_sum {k : ℕ} {x : Fin k → Pulse B (ZMod m)} (h : ∀ i, B.Bounded a r (x i)) :
    B.Bounded a (k * r) (∑ i, x i) := by
  suffices ∀ s : Finset (Fin k), B.Bounded a (s.card * r) (∑ i ∈ s, x i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty]
    exact Budget.Bounded.zero le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add_one,
      add_comm _ (1 : ℝ), add_mul, one_mul]
    exact (h i).add ih

theorem bounded_red (hd : m ∣ n) {x : Pulse B (ZMod n)} (h : B.Bounded a r x) :
    B.Bounded a r (Color.map B.quiet (bellCast hd) x) := by
  obtain ⟨t, ht, hr, rfl⟩ := h
  exact ⟨t, ht, hr, (reduce_intOf hd t).symm⟩

theorem bounded_lift (hd : m ∣ n) {x : Pulse B (ZMod m)} (h : B.Bounded a r x) :
    ∃ y : Pulse B (ZMod n), B.Bounded a r y ∧ Color.map B.quiet (bellCast hd) y = x := by
  obtain ⟨t, ht, hr, rfl⟩ := h
  exact ⟨_, ⟨t, ht, hr, rfl⟩, reduce_intOf hd t⟩

theorem bounded_div [NeZero n] {x : Pulse B (ZMod (n * m))}
    (h : B.Bounded a (n * r) (n • x)) :
    B.Bounded a (r + 1) (Color.map B.quiet (bellCast (dvd_mul_left m n)) x) := by
  obtain ⟨t, ht, hr, hx⟩ := h
  have hn : 0 < (n : ℤ) := by exact_mod_cast NeZero.pos n
  refine ⟨_, ht.map _, fun p => ?_, div_rep hn.ne' hx _⟩
  exact floor_cost hn (by simpa using hr p)

end OAI.NumberTheory.Langlands.BlochKato.TP.InkProof
