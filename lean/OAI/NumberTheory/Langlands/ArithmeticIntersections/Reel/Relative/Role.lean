module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative.Error
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# The relative tensor certificate

For each allowable center context, ticket for the actual tail, **not**
the crop. Issued at the limiting tail even through the perturbation;
this is why the strict mass bounds suffice on the nose.

Context rate k. Payment at least baseline B times height minus
2kc times height, in limit. Vertex bills at most the same baseline times
height plus kc times height. Also vertex restoration errors, certified
by `Terminal` (works for **every** allowable vertex context, so we
can feed in exactly the one arising from the other vertex proxy).

Tensor multiplies rates and applies Leibniz to error coefficients.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative

open BLine Set Filter Topology MeasureTheory Theater

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
  {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}


structure Role (s : Stage K S) (h : s.Site → ℝ) (p c : ℝ) (r E : s.Site → S A)
    (R : ℕ × K → S A) : Prop where
  tail (q) : Pose (s.H q) (h q) p (r q) (E q)
  issue {k} {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Context (s.H none) (h none) k μ →
    ∃ (W : ℕ → Set K) (u : ℕ × K → S A) (m : ℕ × K → ℝ) (pay : ℕ → ℝ) (b : ℝ),
      s.Reaches W ∧
      (∀ n, (s.T n).TicketOn (W n) s.x μ (r none) (E none) (pay n)
        (fun z => u (n, z)) (fun z => m (n, z))) ∧
      High atTop (fun n => -pay n) (-((b - 2 * k * c) * s.H none)) ∧
      (∀ v, High (s.readout v) m ((b + k * c) * s.H (some v))) ∧
      ∀ v, Terminal (s.readout v) (s.H (some v)) (h (some v)) p c (r (some v)) (E (some v)) R u

private lemma shrink {T : Theater K S} {W W' x μ} {r e : S A} {q u m}
    (t : T.TicketOn W x μ r e q u m) (h : W' ⊆ W) : T.TicketOn W' x μ r e q u m where
  lit := t.lit
  bill := t.bill
  approx a b e u i ε p := by
    obtain ⟨_, o, j, k, _, g⟩ := t.approx a b e u i ε p
    exact ⟨_, o, j, k, _, fun H hH => g H (hH.trans h)⟩

variable {s : Stage K S} (g : s.Good)
  {h j : s.Site → ℝ} {p c p' c' : ℝ}
  {r E : s.Site → S A} {r' E' : s.Site → S B}
  {R : ℕ × K → S A} {R' : ℕ × K → S B}

include g

lemma Role.tensor (x : Role s h p c r E R) (y : Role s j p' c' r' E' R') :
    Role s (h + j) (p * p') (c * p' + p * c')
      (fun q => S.mul (r q) (r' q)) (fun q => S.mul (E q) (E' q))
      (fun i => S.mul (R i) (R' i)) where
  tail q := (x.tail q).tensor (g.valid 0).conv (y.tail q)
  issue l := by
    rw [Pi.add_apply] at l
    obtain ⟨W, u, m, pay, b, w, t, a, d, z⟩ := x.issue (l.first (y.tail none))
    obtain ⟨W', u', m', pay', b', w', t', a', d', z'⟩ := y.issue (l.second (x.tail none))
    refine ⟨fun n => W n ∩ W' n, fun i => S.mul (u i) (u' i), m + m', pay + pay', b + b',
      fun v => (w v).and (w' v), fun n => ?_, ?_, fun v => ?_, fun v => ?_⟩
    · exact (g.pass n).tensor (shrink (t n) inter_subset_left) (shrink (t' n) inter_subset_right)
    · simp only [Pi.add_apply, neg_add]
      exact (a.add a').le (le_of_eq (by ring))
    · exact ((d v).add (d' v)).le (le_of_eq (by ring))
    · exact (z v).tensor (g.valid 0).conv (z' v)


/-- Varying comparison background, positive with harmonic valuation.
Returns at center (from above in the sense of upper **bounds**) and
positive-height vertices (lower bound). -/
structure Backdrop (s : Stage K S) (F : s.Site → S A) (G : ℕ × K → S A) : Prop where
  pos (n) : (s.T n).Pos (fun z => G (n, z))
  harm (n) : HarmOn (s.T n).U (fun z => rk (G (n, z)))
  center : Close atTop (fun n => G (n, s.x)) (fun _ => F none)
  bd (v) : 0 < s.H (some v) → Close (s.readout v) (fun _ => F (some v)) G

theorem Role.compare (x : Role s s.H p c r E R)
    {F G} (bg : Backdrop s F G) (hr : ∀ q, r q ≤ F q) (hr' : ∀ i, R i ≤ G i) :
    gap (E none) (F none) ≤
      s.mean (fun v => gap (E (some v)) (F (some v))) + 4 * c * s.H none := by
  obtain ⟨W, u, m, pay, b, w, t, a, d, z⟩ := x.issue (Context.final _)
  have h := g.snapshot
    (f := fun v => gap (E (some v)) (F (some v)) + (b + 2 * c) * s.H (some v))
    w t (hr none) bg.pos bg.harm a bg.center (fun v =>
      (((z v).final (g.height _) (hr _) hr' (bg.bd v)).add (d v)).le (le_of_eq (by ring)))
  rw [Stage.mean_add, Stage.mean_const_mul, g.harmonic] at h
  linarith only [h]


lemma Role.passive
    (tail : ∀ q, Pose (s.H q) (h q) p 0 (E q))
    {u : ℕ × K → S A}
    (lit : ∀ n, (s.T n).Lit (fun z => u (n, z)))
    (pos : ∀ n, (s.T n).Pos (fun z => u (n, z)))
    (center : Close atTop (fun _ => E none) (fun n => u (n, s.x)))
    (vertices : ∀ v, Close (s.readout v) u (fun _ => E (some v))) :
    Role s h p 0 0 E 0 where
  tail := tail
  issue _ := by
    refine ⟨fun _ => univ, u, 0, fun n => -gap (E none) (u (n, s.x)), 0,
      fun _ => Eventually.of_forall (fun _ => trivial), fun n => (g.pass n).pass (lit n) (pos n),
      ?_, fun _ => ?_, fun v => ?_⟩
    · simpa only [mul_zero, sub_zero, zero_mul, neg_zero, neg_neg] using center
    · rw [mul_zero, add_zero, zero_mul]
      exact .const _
    · exact ⟨fun _ => ⟨_, Error.self (tail _), vertices v⟩,
        fun _ => (vertices v).mono (fun _ => gap_anti_right (tail _).upper _)⟩

lemma Role.cropped
    (tail : ∀ q, Pose (s.H q) (h q) p (r q) (E q))
    {W : ℕ → Set K} {u : ℕ × K → S A} {m : ℕ × K → ℝ} {b : ℝ}
    (lit : ∀ n, (s.T n).Lit (fun z => u (n,z)))
    (crop : ∀ n, (s.T n).Take (W n) (fun z => u (n, z)) (fun z => m (n, z)))
    (reaches : s.Reaches W)
    (pay : High atTop (fun n => -m (n, s.x)) (-((b - c) * s.H none)))
    (bill : ∀ v, High (s.readout v) m ((b + c) * s.H (some v)))
    (center : High atTop (fun n => gap (E none) (u (n, s.x))) (c * s.H none))
    (term : ∀ v, Terminal (s.readout v) (s.H (some v)) (h (some v)) p c
      (r (some v)) (E (some v)) R u) :
    Role s h p c r E R := by
  refine ⟨tail, ?_⟩
  intro k μ _ l
  refine ⟨W, u, fun i => k * m i, _, k * b, reaches,
    fun n => g.film n (lit n) (crop n) (tail none).upper l.mass, ?_, fun v => ?_, term⟩
  · simp only [← mul_neg, neg_sub]
    simp only [sub_eq_add_neg]
    exact ((center.add pay).const_mul l.rate_nonneg).le (le_of_eq (by ring))
  · exact ((bill v).const_mul l.rate_nonneg).le (le_of_eq (by ring))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative
