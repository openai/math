module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.MosaicAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic.Bus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Reader.Law.Retie

/-!
# Mosaic: move the ends of the fresh oscillator

An interface to instantaneous literal reader moves (`retie_*`) at
fixed times on grade-one ports. `Cable` only goes from the old port to a
chair port; it doesn't matter whether the ports are inputs or outputs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic

open OC Oscillator Literal

set_option autoImplicit false

open Salon Filter

variable {p : ℕ} [Fact p.Prime] {N L : Type} {c : LocalScene p N}
  {A B X : Bundle c.s} {T : Tag N}

abbrev seat {s : Scale} (t : ℝ) : Bundle s := .leaf seats t

variable [Finite L]

/-- Paid (relative to benchmark `P`). -/
def Fare (c : LocalScene p N) {A B : Bundle c.s} (P : Probe c.D.data L)
    (G : Entries (QpBar p) L A B T) (fee : ℝ) : Prop :=
  Valid c.budget A B T G ∧ c.reader.read A B T G ≤ P.shift fee

/-- Either end. -/
structure Cable (c : LocalScene p N) (X : Bundle c.s) (t : ℝ)
    (m : Block (QpBar p) X (seat t)) (fee : ℝ) : Prop where
  spot : X.At t
  adm : Allowed c.budget X (seat t) m
  cost : ∀ d > fee, ∀ᶠ i in c.s.U, ∀ x k,
    c.budget.le i (m i k x) (d + X.score i x - (seat t).score i k)

variable {t fee add : ℝ} {m : Block (QpBar p) X (seat t)}
  {P : Probe c.D.data L}

lemma Fare.pre {G : Entries (QpBar p) L (A ⊗ᵦ X) B T} (h : Fare c P G fee)
    (k : Cable c X t m add)
    {G' : Entries (QpBar p) L (A ⊗ᵦ seat t) B T}
    (e : ∀ l v, ∀ᶠ i in c.s.U, ∀ b a j,
      G' l v i b (a, j) = ∑ᶠ x, m i j x * G l v i b (a, x)) :
    Fare c P G' (fee + add) := by
  have tr : Allowed c.budget (seat t) X (fun i x j => m i j x) :=
    ⟨k.adm.grade.symm, c.budget.adm_mono k.adm.adm
      (.of_forall fun _ _ ⟨x, j, he⟩ => ⟨j, x, he⟩)⟩
  obtain ⟨v, le⟩ := c.readerLaw.retie_pre h.1 _ tr _ _ k.spot (fun _ => rfl) k.cost e
  refine ⟨v, ?_⟩
  rw [EReal.coe_add, ← Probe.shift_shift]
  exact le.trans (Probe.shift_mono h.2 le_rfl)

lemma Fare.post {G : Entries (QpBar p) L A (B ⊗ᵦ X) T} (h : Fare c P G fee)
    (k : Cable c X t m add)
    {G' : Entries (QpBar p) L A (B ⊗ᵦ seat t) T}
    (e : ∀ l v, ∀ᶠ i in c.s.U, ∀ b a j,
      G' l v i (b, j) a = ∑ᶠ x, m i j x * G l v i (b, x) a) :
    Fare c P G' (fee + add) := by
  obtain ⟨v, le⟩ := c.readerLaw.retie_post h.1 _ k.adm _ _ k.spot (fun _ => rfl) k.cost e
  refine ⟨v, ?_⟩
  rw [EReal.coe_add, ← Probe.shift_shift]
  exact le.trans (Probe.shift_mono h.2 le_rfl)

lemma seat_free {s : Scale} (t : ℝ) (i : s.ι) (j) : (seat t).score i j = 0 := by
  rw [Bundle.score_leaf]; rfl

lemma cable (ht : X.At t) (hg : X.grade = 1)
    (fixed : ∀ᶠ E in stages p, ∀ᶠ i in c.s.U, ∀ j x, m i j x ∈ E)
    (cost : ∀ᶠ i in c.s.U, ∀ j x, Grade (m i j x) (-fee * c.frame.k i))
    (lb : ∀ᶠ i in c.s.U, ∀ x, -add ≤ X.score i x) :
    Cable c X t m (fee + add) where
  spot := ht
  adm := by
    refine ⟨by rw [hg, Bundle.grade_leaf], ?_⟩
    refine ⟨?_, |fee|, ?_⟩
    · filter_upwards [fixed] with E h
      exact h.mono fun _ hi _ ⟨j, x, e⟩ => e.symm ▸ hi j x
    · filter_upwards [cost] with i hi v
      rintro ⟨j, x, rfl⟩
      apply (hi j x).mono
      simp only [neg_mul, neg_le_neg_iff]
      exact mul_le_mul (le_abs_self _) (by exact_mod_cast c.frame.k_le i)
        (Nat.cast_nonneg _) (abs_nonneg _)
  cost d hd := by
    filter_upwards [cost, lb] with i hi hb x j
    rw [seat_free]
    apply c.budget.le_mono (a := fee) (hi j x)
    linarith [hb x]

lemma sound_cable {g : Post c.s (QpBar p)} {a : ℝ} (t : ℝ)
    (h : Post.Sound c.frame g a) :
    Cable c (seat t) t g (1 - a) := by
  rw [← add_zero (1-a)]
  refine cable (fun _ => rfl) (by rw [Bundle.grade_leaf]) h.fixed ?_
    (.of_forall fun i j => by rw [seat_free, neg_zero])
  rw [neg_sub]
  exact h.cost _ zero_lt_one

private lemma endpoint_lb (c : LocalScene p N) (r : Port) (n : ℕ) (low : Bool) :
    ∃ add, ∀ᶠ i in c.s.U, ∀ x, -add ≤ (endLeaf c.frame r n low).score i x := by
  obtain ⟨D, bd⟩ := ((endLeaf c.frame r n low).scores ()).bound
  refine ⟨D, bd.mono fun i hi x => ?_⟩
  rw [Bundle.score_leaf]
  exact (abs_le.mp (hi x)).1

lemma lag_cable (c : LocalScene p N) (g : Grid p) (r : Port) (ht : r.time true = t) :
    ∃ fee, Cable c (endLeaf c.frame r c.frame.m true) t (fun _ j x => g.lag j x.val) fee := by
  obtain ⟨add, lb⟩ := endpoint_lb c r c.frame.m true
  refine ⟨g.fee c.frame + add, cable (fun _ => ht) (by rw [Bundle.grade_leaf])
    ?_ ?_ lb⟩
  · exact g.fixed.mono fun _ h => .of_forall fun _ j x => (h j).2 x.val
  · exact (g.grade c.frame).mono fun _ h j x => h j x.val

lemma eval_cable (c : LocalScene p N) (g : Grid p) (r : Port) (n : ℕ)
    (ht : r.time false = t) :
    ∃ fee, Cable c (endLeaf c.frame r n false) t (fun _ j x => g.point j ^ x.val) fee := by
  obtain ⟨add, lb⟩ := endpoint_lb c r n false
  refine ⟨0 + add, cable (fun _ => ht) (by rw [Bundle.grade_leaf])
    ?_ ?_ lb⟩
  · exact g.fixed.mono fun _ h => .of_forall fun _ j x => pow_mem (h j).1 x.val
  · exact .of_forall fun _ j x => by simpa using (g.integral j).pow x.val

variable {g : Grid p} {r : Port} {s α β a b : ℝ} {n : ℕ}

/-- Given priced coefficients on a fresh oscillator, move to a wire,
running a chair-dependent expression, packed between launch/land
matrices. -/
theorem Fare.send {G : Entries (QpBar p) L
      (A ⊗ᵦ endLeaf c.frame r c.frame.m true)
      (B ⊗ᵦ endLeaf c.frame r n false) T}
    (hf : Fare c P G fee)
    (inlet : Cable c (endLeaf c.frame r c.frame.m true) s (fun _ j x => g.lag j x.val) α)
    (outlet : Cable c (endLeaf c.frame r n false) t (fun _ j x => g.point j ^ x.val) β)
    {launch land : Post c.s (QpBar p)}
    (h₁ : Post.Sound c.frame launch a) (h₂ : Post.Sound c.frame land b)
    (e : L → T.Val → (i : c.s.ι) → B.Row i → A.Row i → Chair i → QpBar p)
    (eval : ∀ l v, ∀ᶠ i in c.s.U, ∀ y x u j,
      ∑ᶠ k, g.point j ^ k.val * G l v i (y, k) (x, u) =
        g.point j ^ u.val * e l v i y x j) :
    Fare c P ((fun l v i y x => ∑ j, (land i y.2 j * launch i x.2 j) * e l v i y.1 x.1 j) :
        Entries (QpBar p) L (A ⊗ᵦ seat s) (B ⊗ᵦ seat t) T)
      (fee + β + α + 2 - a - b) := by
  -- Move outlet: evaluating G gives proposed expression e,
  -- times the still-open inlet power.
  let wave : Entries (QpBar p) L (A ⊗ᵦ endLeaf c.frame r c.frame.m true)
      (B ⊗ᵦ seat t) T :=
    fun l v i y x => g.point y.2 ^ x.2.val * e l v i y.1 x.1 y.2
  have wave_paid : Fare c P wave (fee + β) :=
    hf.post outlet fun l v => (eval l v).mono fun _ h y x j => (h y x.1 x.2 j).symm

  -- Move inlet by inverse grid matrix; true diagonal!
  let diag : Entries (QpBar p) L (A ⊗ᵦ seat s) (B ⊗ᵦ seat t) T :=
    fun l v i y x => if (x.2 : Chair i) = y.2 then e l v i y.1 x.1 y.2 else 0
  have diag_paid : Fare c P diag (fee + β + α) :=
    wave_paid.pre inlet fun _ _ => c.frame.mul_k.mono fun _ h y _ j =>
      g.decode h j y.2 _

  let sent : Entries (QpBar p) L (A ⊗ᵦ seat s) (B ⊗ᵦ seat t) T :=
    fun l v i y x => launch i x.2 y.2 * e l v i y.1 x.1 y.2
  have sent_paid : Fare c P sent (fee + β + α + (1-a)) :=
    diag_paid.pre (sound_cable s h₁) fun _ _ => .of_forall fun _ _ _ _ => by
      simp [sent, diag, mul_ite, finsum_eq_sum_of_fintype]
  rw [show fee + β + α + 2 - a - b = fee + β + α + (1-a) + (1-b) by ring]
  refine sent_paid.post (sound_cable t h₂) fun l v => .of_forall fun i y x k => ?_
  change _ = ∑ᶠ j : Chair i, land i k j * sent l v i (y, j) x
  simp only [finsum_eq_sum_of_fintype, sent, mul_assoc]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic
