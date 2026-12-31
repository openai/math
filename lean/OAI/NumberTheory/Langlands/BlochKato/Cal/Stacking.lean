module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Bisect

/-!
# Stacking saturations

Together with complementation, the core wiring rule.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Probability.Langlands

open Filter _root_.Matrix EN Cov


variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]

section
variable {R : Type} [CommRing R]

omit [Fintype k] in
lemma On.mul {M : Matrix n m R} {N : Matrix k n R} (hN : On N) (hM : On M) :
    On (N * M) := by
  intro y
  obtain ⟨z,rfl⟩ := hN y
  obtain ⟨x,rfl⟩ := hM z
  exact ⟨x,(mulVec_mulVec ..).symm⟩

omit [Fintype k] in
lemma Into.mul {M : Matrix n m R} {N : Matrix k n R} (hN : Into N) (hM : Into M) :
    Into (N * M) := by
  intro x y h
  exact hM (hN (by rw [mulVec_mulVec,h,mulVec_mulVec]))

lemma on_left [DecidableEq n] : On (fromCols (1 : Matrix n n R) (0 : Matrix n k R)) :=
  On.of_right (fromRows 1 0) (by simp [fromCols_mul_fromRows])

omit [Fintype k] in
lemma into_left [DecidableEq n] : Into (fromRows (1 : Matrix n n R) (0 : Matrix k n R)) :=
  into_cgraph _

end

variable {I : Type} {q : Filter I} [q.NeBot] {G : I → Geo finiteKit} {r : ℝ}
  {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {L : I → Lab finiteKit} {j : Reward L m} {p : Ports L m W}
  [DecidableEq m]

lemma SatHot.sub
    {A : ∀ i, Matrix n m (W i)} {M : Matrix n m ℂ} (h : SatHot j p A M)
    (hj : JLaw q G r j) (hr : WordRate q G r W)
    {B : ∀ i, Matrix k m (W i)} (hB : ∀ᶠ i in q, On (B i))
    (hA : ∀ᶠ i in q, ∃ C : Matrix n k (W i), On C ∧ A i = C * B i) (hM : On M)
    {a : ℝ} (ha : 0 ≤ a) (x : Point m) {s : ℝ} (hs : 0 ≤ s) :
    a*s*Fintype.card n ≤
    j (fun i ↦ heat (p i) (B i) a) (hot x M s) - j (fun i ↦ heat (p i) (B i) a) x := by
  rw [mul_comm a, mul_assoc]
  apply h.support hj hr _ hM (hr.moderate_heat p hB ha) _ x hs
  · filter_upwards [hA,hB] with i hi hbi
    obtain ⟨C,hC,e⟩ := hi; rw [e]; exact hC.mul hbi
  · intro b hb
    filter_upwards [hA,hB,hr.reg (n := n)] with i hi hbi hr'
    obtain ⟨C,hC,e⟩ := hi
    rw [e, ← mul_assoc, mul_assoc (b*a), ← hr']
    exact hbi.beam_mul (p i) hC hb ha

lemma SatCold.sub
    {A : ∀ i, Matrix m n (W i)} {M : Matrix m n ℂ} (h : SatCold j p A M)
    (hj : JLaw q G r j) (hr : WordRate q G r W)
    {B : ∀ i, Matrix m k (W i)} (hB : ∀ᶠ i in q, Into (B i))
    (hA : ∀ᶠ i in q, ∃ C : Matrix k n (W i), Into C ∧ A i = B i * C) (hM : Into M)
    {a : ℝ} (ha : 0 ≤ a) (x : Point m) {s : ℝ} (hs : 0 ≤ s) :
    a*s*Fintype.card n ≤
    j (fun i ↦ cool (p i) (B i) a) (cold x M s) - j (fun i ↦ cool (p i) (B i) a) x := by
  rw [mul_comm a, mul_assoc]
  apply h.support hj hr _ hM (hr.moderate_cool p hB ha) _ x hs
  · filter_upwards [hA,hB] with i hi hbi
    obtain ⟨C,hC,e⟩ := hi; rw [e]; exact hbi.mul hC
  · intro b hb
    filter_upwards [hA,hB,hr.reg (n := n)] with i hi hbi hr'
    obtain ⟨C,hC,e⟩ := hi
    rw [e, ← mul_assoc, mul_assoc (b*a), ← hr']
    exact hbi.beam_mul (p i) hC hb ha


lemma SatHot.stack
    {A : ∀ i, Matrix n m (W i)} {M : Matrix n m ℂ} (h : SatHot j p A M)
    {B : ∀ i, Matrix k m (W i)} {N : Matrix k m ℂ} (h' : SatHot j p B N)
    (hj : JLaw q G r j) (hr : WordRate q G r W)
    (hM : On M) (hN : On N)
    (hAB : ∀ᶠ i in q, On (fromRows (A i) (B i))) (hMN : On (fromRows M N)) :
    SatHot j p (fun i ↦ fromRows (A i) (B i)) (fromRows M N) := by
  classical
  obtain ⟨x,hx⟩ := hot_stack hMN
  apply SatHot.of_point hj hr hAB x
  intro a ha s hs
  have hs' : 0 ≤ 2*s := by positivity
  have h₁ := h.sub hj hr hAB (.of_forall fun i =>
    ⟨_,on_left,by simp [fromCols_mul_fromRows]⟩) hM ha x hs'
  have h₂ := h'.sub hj hr hAB (.of_forall fun i =>
    ⟨_,on_fromCols_one 0,by simp [fromCols_mul_fromRows]⟩) hN ha x hs'
  rw [Fintype.card_sum,Nat.cast_add,← hx]
  linarith only [h₁,h₂,hj.concave (hr.moderate_heat p hAB ha)
    (hot x M (2*s)) (hot x N (2*s)) (1/2) ⟨by norm_num,by norm_num⟩]

lemma SatCold.stack
    {A : ∀ i, Matrix m n (W i)} {M : Matrix m n ℂ} (h : SatCold j p A M)
    {B : ∀ i, Matrix m k (W i)} {N : Matrix m k ℂ} (h' : SatCold j p B N)
    (hj : JLaw q G r j) (hr : WordRate q G r W)
    (hM : Into M) (hN : Into N)
    (hAB : ∀ᶠ i in q, Into (fromCols (A i) (B i))) (hMN : Into (fromCols M N)) :
    SatCold j p (fun i ↦ fromCols (A i) (B i)) (fromCols M N) := by
  classical
  obtain ⟨x,hx⟩ := cold_stack hMN
  apply SatCold.of_point hj hr hAB x
  intro a ha s hs
  have hs' : 0 ≤ 2*s := by positivity
  have h₁ := h.sub hj hr hAB (.of_forall fun i =>
    ⟨_,into_left,by simp [fromCols_mul_fromRows]⟩) hM ha x hs'
  have h₂ := h'.sub hj hr hAB (.of_forall fun i =>
    ⟨_,into_fromRows_one 0,by simp [fromCols_mul_fromRows]⟩) hN ha x hs'
  rw [Fintype.card_sum,Nat.cast_add,← hx]
  linarith only [h₁,h₂,hj.concave (hr.moderate_cool p hAB ha)
    (cold x M (2*s)) (cold x N (2*s)) (1/2) ⟨by norm_num,by norm_num⟩]

/-!
### Paired support

A hot and a cold ray can also be added if orthogonal at identity.
-/

lemma paired_support
    {A : ∀ i, Matrix n m (W i)} {M : Matrix n m ℂ} (h : SatHot j p A M)
    {B : ∀ i, Matrix m k (W i)} {N : Matrix m k ℂ} (h' : SatCold j p B N)
    (hj : JLaw q G r j) (hr : WordRate q G r W)
    (hA : ∀ᶠ i in q, On (A i)) (hB : ∀ᶠ i in q, Into (B i))
    (hM : On M) (hN : Into N) (hMN : M * N = 0)
    {t : Probes L} (ht : Moderate q G t) {b c : ℝ}
    (hb : ∀ a, 0 ≤ a → ∀ᶠ i in q, Beam (G i) (heat (p i) (A i) a) (t i) (a*b*r))
    (hc : ∀ a, 0 ≤ a → ∀ᶠ i in q, Beam (G i) (cool (p i) (B i) a) (t i) (a*c*r))
    {s : ℝ} (hs : 0 ≤ s) :
    s*(b+c) ≤ j t (Cov.exp (-(s • (proj M - proj Nᴴ)))) := by
  have comm : Commute (-proj M).val (proj Nᴴ).val :=
    (commute_of_mul_zero (proj_mul_zero hMN)).neg_left
  have e : line (hot 1 M (2*s)) (cold 1 N (2*s)) (1/2) =
      Cov.exp (-(s • (proj M - proj Nᴴ))) := by
    conv_lhs => rw [show (1 : Point m) = (1 : Frame m) • 1 from (one_smul ..).symm,
      hot_frame,cold_frame]
    rw [Units.val_one,Matrix.mul_one, inv_one, Matrix.one_mul, bisect _ _ comm, ray, one_smul,
      ← smul_neg, sub_eq_add_neg, neg_add, neg_neg]
  rw [← e]
  have hs' : 0 ≤ 2*s := by positivity
  linarith only [h.support hj hr hA hM ht hb 1 hs', h'.support hj hr hB hN ht hc 1 hs',
    hj.concave ht (hot 1 M (2*s)) (cold 1 N (2*s)) (1/2) ⟨by norm_num,by norm_num⟩,
    hj.origin ht]

end OAI.NumberTheory.Langlands.BlochKato.Cal
