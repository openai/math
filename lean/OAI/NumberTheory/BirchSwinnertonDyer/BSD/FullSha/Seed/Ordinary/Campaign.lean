module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Ordinary.Accounting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.FieldClose

/-!
# Scores, averaging and iteration
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Ordinary

open Filter
open Common P2

open MeasureTheory

variable {X : Surface} {P : X.Pool} (p : Plan P)

def Fail (b : X.Pt) (q : Nat.Primes) : Set (Above q) :=
  {u | ¬ X.Close u (p.r q) b (p.z q u)}

def score (b : X.Pt) : ℝ :=
  ∑ q ∈ p.W, (Above.μ q).real (Fail p b q)

variable {p}

lemma measurable_fail (b : X.Pt) {q} (hw : q ∈ p.W) :
    MeasurableSet (Fail p b q) :=
  (Above.measurableSet_close (IsLocallyConstant.const _ : IsLocallyConstant (fun _ => b))
     (Above.locallyConstant_of_eqv p.KF (p.eqv hw))).compl

lemma prob_le_score (b : X.Pt) {q} (hw : q ∈ p.W) :
    (Above.μ q).real (Fail p b q) ≤ score p b :=
  Finset.single_le_sum (fun _ _ => measureReal_nonneg) hw

lemma score_le (b : X.Pt) : score p b ≤ p.W.card := by
  unfold score
  simpa using Finset.sum_le_sum (s := p.W)
    (fun q _ => measureReal_le_one (μ := Above.μ q) (s := Fail p b q))

lemma improve {ι : Type} [Fintype ι] [Nonempty ι] (b : X.Pt) (f : ι → X.Pt)
    (cover : ∀ q ∈ p.W, ∀ u : Above q,
      (X.Close u (p.r q) b (p.z q u) → ∀ i, X.Close u (p.r q) (f i) (p.z q u)) ∧
      ∃ i, X.Close u (p.r q) (f i) (p.z q u))
    {n : ℝ} (bound : Fintype.card ι ≤ n) :
    ∃ i, score p (f i) ≤ (1 - n⁻¹) * score p b := by
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i => score p (f i))
  have h (q) (hw : q ∈ p.W) :
      (Above.μ q).real (Fail p b q) ≤
        ∑ j, ((Above.μ q).real (Fail p b q) - (Above.μ q).real (Fail p (f j) q)) := by
    have sub : Fail p b q ⊆ ⋃ j, Fail p b q \ Fail p (f j) q := by
      intro u hu
      obtain ⟨j, hj⟩ := (cover q hw u).2
      exact Set.mem_iUnion.mpr ⟨j, hu, fun h => h hj⟩
    refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le _).trans
      (Finset.sum_le_sum fun j _ => ?_))
    have le : Fail p (f j) q ⊆ Fail p b q := fun u h z => h ((cover q hw u).1 z j)
    exact (measureReal_sdiff le (measurable_fail _ hw)).le
  have hscore : 0 ≤ score p b := Finset.sum_nonneg (fun _ _ => measureReal_nonneg)
  have H : score p b ≤ (Fintype.card ι : ℝ) * (score p b - score p (f i)) := by
    refine (Finset.sum_le_sum h).trans ?_
    rw [Finset.sum_comm]
    apply le_trans _ (show (∑ _ : ι, (score p b - score p (f i))) = _ by simp [mul_sub]).le
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.sum_sub_distrib]
    exact sub_le_sub_left (hi _) _
  have cpos : 0 < (Fintype.card ι : ℝ) := by positivity
  have hdiff : 0 ≤ score p b - score p (f i) := nonneg_of_mul_nonneg_right (hscore.trans H) cpos
  have hfinal := H.trans (mul_le_mul_of_nonneg_right bound hdiff)
  refine ⟨i, ?_⟩
  rw [sub_mul, one_mul, inv_mul_eq_div, le_sub_comm, div_le_iff₀ (cpos.trans_le bound), mul_comm]
  exact hfinal

def Held (p : Plan P) (c : ℝ) (b : X.Pt) : Prop :=
  X.ht b ≤ c ∧ ∃ E : Region, Ledger p E c ∧ X.Over E b

lemma Held.mono {b : X.Pt} {c d : ℝ} (h : Held p c b) (le : c ≤ d) : Held p d b :=
  let ⟨ht, E, L, o⟩ := h
  ⟨ht.trans le, E, L.mono le, o⟩

structure Step (P : X.Pool) (A δ : ℝ) : Prop where
  one : 1 ≤ A
  nonneg : 0 ≤ δ
  lt : δ < 1
  run (p : Plan P) {c : ℝ} {b} : Held p c b → ∃ b', Held p (A*c) b' ∧ score p b' ≤ δ * score p b

variable {A δ : ℝ}

lemma Step.iter (s : Step P A δ) {c : ℝ} (h : Held p c 0) (n : ℕ) :
    ∃ b, Held p (A^n * c) b ∧ score p b ≤ δ^n * p.W.card := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, one_mul]
    exact ⟨0, h, score_le _⟩
  | succ n ih =>
    obtain ⟨b, hb, le⟩ := ih
    obtain ⟨b', hb', le'⟩ := s.run p hb
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact ⟨b', hb', le'.trans (mul_le_mul_of_nonneg_left le s.nonneg)⟩

lemma Step.amplify (s : Step P A δ) (b₀ d : ℕ) :
    ∃ B : ℕ, ∀ (p : Plan P) (t : ℝ), (∃ n : ℕ, t = 2^n) →
      p.W.card ≤ t → Held p (t^b₀) 0 →
      ∃ b, Held p (t^B) b ∧ score p b ≤ (t^d)⁻¹ := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ((2:ℝ)^(d+1))⁻¹ by positivity) s.lt
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (A^m) (show (1:ℝ) < 2 by norm_num)
  refine ⟨e + b₀, ?_⟩
  rintro p t ⟨n, rfl⟩ hw h
  obtain ⟨b, hb, hscore⟩ := s.iter h (m*n)
  refine ⟨b, hb.mono ?_, hscore.trans ?_⟩
  · rw [pow_mul, pow_add, pow_right_comm _ n e]
    have : 0 < A := zero_lt_one.trans_le s.one
    gcongr
  · refine le_trans (b := (((2:ℝ)^(d+1))⁻¹)^n * 2^n) ?_ ?_
    · rw [pow_mul]
      have := s.nonneg
      gcongr
    · rw [inv_pow, pow_right_comm, pow_succ]
      exact le_of_eq (by field_simp)



/-! ## The shot
Given bounded parameters w satisfying CRT conditions, construct a correction. -/

structure Shot (p : Plan P) (E : Region) (c : ℝ) (b : X.Pt)
    (w : Fin P.count → Qbar) : Prop where
  ledger : Ledger p E c
  ht : X.ht b ≤ c
  over : X.Over E b
  house (i) : House c (w i)
  mem (i) : w i ∈ E
  localize {q} : q ∈ p.W → ∀ u : Above q,
    (X.Close u (p.r q) b (p.z q u) → ∀ i, u.abs (w i) ≤ p.r q) ∧
    (u ∈ Fail p b q → ∃ v, P.Target u (p.z q u - b) v ∧
      (∀ i, u.abs (w i - v i) ≤ p.r q))
  ram {q} : q ∈ p.tame → ∀ u : Above q, Ram E u → ∀ i, u.abs (w i) < 1

section

variable {E : Region} {c : ℝ} {b : X.Pt} {w : Fin P.count → Qbar}

variable (P) in
def choices (w : Fin P.count → Qbar) := ∀ i, ↥(P.ans (w i))

def correction (f : choices P w) : X.Pt := ∑ i, P.val (f i)

instance : Nonempty (choices P w) :=
  ⟨fun i => ⟨_, (P.nonempty (w i)).choose_spec⟩⟩

instance : Fintype (choices P w) := by unfold choices; infer_instance

namespace Shot

variable (s : Shot p E c b w)

variable (P) in
def denom := P.cap ^ P.count + 1

lemma choices_le : Fintype.card (choices P w) ≤ denom P := by
  refine (Fintype.card_pi (α := fun i => ↥(P.ans (w i)))).le.trans ?_
  unfold denom
  simp only [Fintype.card_coe]
  refine le_trans (_root_.Finset.prod_le_prod (fun _ _ => P.card_le _)) ?_
  simp

include s

lemma best :
    ∃ f : choices P w, score p (b + correction f) ≤
      (1 - (denom P : ℝ)⁻¹) * score p b := by
  refine improve b _ ?_ (Nat.cast_le.mpr choices_le)
  intro q hw u
  obtain ⟨h, g⟩ := s.localize hw u
  obtain ⟨good, valid⟩ := (p.ok (.inl hw)).2.2
  obtain ⟨pos, lt⟩ := p.lt hw
  have all (ok : X.Close u (p.r q) b (p.z q u)) (f : choices P w) :
      X.Close u (p.r q) (b + correction f) (p.z q u) := by
    have each (i) : X.Close u (p.r q) (P.val (f i)) 0 :=
      (valid.zero ((h ok i).trans_lt lt) _ (f i).property).mono (h ok i)
    simpa [correction] using good.add ok (good.sum (s := Finset.univ) pos.le (fun i _ => each i))
  refine ⟨all, ?_⟩
  by_cases ok : X.Close u (p.r q) b (p.z q u)
  · exact ⟨_, all ok (Classical.ofNonempty)⟩
  obtain ⟨v, t, hv⟩ := g ok
  obtain ⟨y, hy, h⟩ := t.sol lt w hv
  exact ⟨fun i => ⟨_, hy i⟩, by simpa [correction] using good.add (.refl b pos.le) h.symm⟩

lemma clear {q} (ht : q ∈ p.tame) (u : Above q) (h : q ∈ p.W ∨ Ram E u) (i) :
    P.Clear u (w i) := by
  have valid := (p.ok (.inr ht)).2.2.2
  rcases h with hw | hm
  · have lt := (p.lt hw).2
    obtain ⟨h, g⟩ := s.localize hw u
    by_cases ok : X.Close u (p.r q) b (p.z q u)
    · exact valid.unram ((h ok i).trans_lt lt)
    obtain ⟨v, t, hv⟩ := g ok
    exact t.unram i ((hv i).trans_lt lt)
  · exact valid.unram (s.ram ht u hm i)

omit s
variable (P)

open Classical in
def seeds (w : Fin P.count → Qbar) : Finset Qbar :=
  Finset.univ.biUnion fun i => (P.ans (w i)).biUnion fun y => Finset.univ.image y

lemma cards :
    (seeds P w).card ≤ P.count * (P.cap * X.n) := by
  classical
  refine (Finset.card_biUnion_le_card_mul _ _ (P.cap * X.n) ?_).trans (by simp)
  intro i _
  refine (Finset.card_biUnion_le_card_mul _ _ X.n ?_).trans (Nat.mul_le_mul_right _ (P.card_le _))
  exact fun y _ => Finset.card_image_le.trans (by simp [Surface.I])

variable {P}

lemma seeds_mem (x) :
    x ∈ seeds P w ↔ ∃ i, ∃ y ∈ P.ans (w i), ∃ j, y j = x := by
  classical
  simp [seeds]

include s

lemma stable : Stable E (seeds P w) := by
  intro σ hσ x hx
  obtain ⟨i, y, hy, j, rfl⟩ := (seeds_mem _).mp hx
  have h := P.stable hy ⟨σ, s.ledger.fixK hσ⟩
  dsimp at h
  rw [mem_field_iff.mp (s.mem i) _ hσ] at h
  exact (seeds_mem _).mpr ⟨i, _, h, j, rfl⟩

lemma safe : Safe p E (seeds P w) := by
  intro q ht u σ hi hf x hx
  obtain ⟨i, y, hy, j, rfl⟩ := (seeds_mem _).mp hx
  have fixed := mem_field_iff.mp (s.mem i) _ hf
  let g : Gal X.K := ⟨σ, s.ledger.fixK hf⟩
  exact ⟨(p.ok (.inr ht)).2.2.2.square ((s.house i).above u) g hi fixed y hy j,
    fun h => s.clear ht u h i g hi fixed y hy j⟩

lemma over_grow (f : choices P w) :
    X.Over (grow E (seeds P w)) (b + correction f) :=
  (s.over.mono adjoinTuple.le).add (.sum fun i _ => .of_coords (P.coords (f i).property)
    fun j => mem_grow ((seeds_mem _).mpr ⟨i, _, (f i).property, j, rfl⟩))

omit s
variable (P)

def size := 2 * (1 + ((P.count:ℝ)^2+1) * (2*P.C))

lemma size_ge : 2*P.C ≤ size P := by
  have : 0 ≤ P.C := zero_le_one.trans P.one_le
  unfold size
  nlinarith [mul_nonneg (sq_nonneg (P.count:ℝ)) this]

lemma size_one : 1 ≤ size P := le_trans (by linarith [P.one_le]) (size_ge P)

def price := fee (P.count * (P.cap * X.n)) * size P

lemma price_one : 1 ≤ price P := one_le_mul_of_one_le_of_one_le (fee_one _) (size_one _)

include s
variable {P}

lemma ht_all (f : choices P w) : X.ht (b + correction f) ≤ size P * c := by
  have hc := s.ledger.nonneg
  have : 0 ≤ P.C := zero_le_one.trans P.one_le
  have each (i) : X.ht (P.val (f i)) ≤ 2 * P.C * c :=
    (P.height (f i).property hc (s.house i)).trans (by nlinarith [s.ledger.one])
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  refine (X.ht_add_le _ _).trans (le_trans
    (mul_le_mul_of_nonneg_left (add_le_add s.ht (X.ht_sum _ _)) (by norm_num)) ?_)
  rw [Finset.card_univ, Fintype.card_fin, size]
  nlinarith [mul_nonneg this hc, mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α:=ℝ) P.count)]

lemma held (f : choices P w) : Held p (price P * c) (b + correction f) := by
  have hc := s.ledger.nonneg
  have : 0 ≤ P.C := zero_le_one.trans P.one_le
  have le : c ≤ size P * c := le_mul_of_one_le_left hc (size_one _)
  rw [price, mul_assoc]
  refine ⟨(s.ht_all f).trans (le_mul_of_one_le_left (hc.trans le) (fee_one _)), _,
    (s.ledger.mono le).adjoin ?_ s.stable s.safe (cards P), s.over_grow f⟩
  intro x hx
  obtain ⟨i, y, hy, j, rfl⟩ := (seeds_mem _).mp hx
  refine (P.house hy hc (s.house i) j).mono
    (le_trans ?_ (mul_le_mul_of_nonneg_right (size_ge _) hc))
  nlinarith [s.ledger.one]

end Shot
end

lemma has_step (P : X.Pool) (A : ℝ) (ha : 1 ≤ A)
    (prep : ∀ (p : Plan P) (c : ℝ) (b), Held p c b → ∃ E w, Shot p E (A*c) b w) :
    ∃ B δ, Step P B δ := by
  have : 1 ≤ (Shot.denom P : ℝ) := by simp [Shot.denom]
  refine ⟨Shot.price P * A, 1 - (Shot.denom P : ℝ)⁻¹,
    one_le_mul_of_one_le_of_one_le (Shot.price_one _) ha,
    sub_nonneg.mpr (inv_le_one_of_one_le₀ this), sub_lt_self _ (by positivity), ?_⟩
  intro p c b hb
  obtain ⟨E, w, s⟩ := prep p c b hb
  obtain ⟨f, h⟩ := s.best
  rw [mul_assoc]
  exact ⟨_, s.held f, h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Ordinary
