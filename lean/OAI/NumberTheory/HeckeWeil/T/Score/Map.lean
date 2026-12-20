module
public import OAI.NumberTheory.HeckeWeil.T.Score.Flux

/-!
# Common marginal cuts across placements
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft scaleBot)
open Filter
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

variable {X S : Type}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma pow_map (V : View S X) (f : S → E) (n : ℕ) :
    (V.map f).pow n = (V.pow n).map f := by ext; simp; grind

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma Box.map {V : View S X} {B} (h : Box V B) (f : S → E) :
    Box (V.map f) B := by
  intro x hx
  refine h x fun a => ?_
  obtain ⟨y, hy, r⟩ := hx (f a)
  exact ⟨y, hy, r a rfl⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma sep_map {V : View S X} (hv : V.Separates) (f : S → E) :
    (V.map f).Separates := fun _ _ h => hv fun a => h (f a) a rfl

namespace Price

variable (P : Price E C) [Finite X]
variable {V : View S X} {s : X → ℝ} {T : X → K} {n : ℕ}

/-- A marginal bid at specified placement. -/
def lot (T : X → K) (s : X → ℝ) (f : S → E) (m : Marginal V n) :=
  P.book.vval ((V.pow n).map f) (m.cut T) + ↑(m.mark s)

lemma lot_le (hn : 0 < n) (hs : V.Score s) (f : S → E) (T : X → K) (m : Marginal V n) :
    P.lot T s f m ≤ n • P.score (V.map f) s T := by
  rw [lot, ← pow_map]
  exact P.sector hn (by rw [pow_map]; exact m.box.map f) (m.mono hs _)

lemma lot_soft {u : Finset E} {w : ℝ} (h : Fold P.book u w) {f : S → E}
    (hv : (V.map f).supp ⊆ u) (hn : 0 < n) (hs : V.Score s) (T : X → K) :
    n • P.score (V.map f) s T ≤ soft w (fun m : Marginal V n => P.lot T s f m) := by
  refine (P.sc_nsmul_le _ _ _ hn).trans ?_
  unfold lot
  simp_rw [← pow_map]
  nth_rw 1 [← sum_cut V]
  exact P.sc_cover h (((V.map f).supp_pow n).trans hv) _ _ (fun m => m.mono hs _)

lemma le_of_lot (hs : V.Score s) {f : S → E} {r}
    (h : ∀ n : ℕ, 0 < n → ∀ m : Marginal V n, P.lot T s f m ≤ n • r) :
    P.score (V.map f) s T ≤ r := by
  obtain ⟨u, hu, hv⟩ := finite_cover (V.map f).fin
  refine le_of_thin fun ε he => ?_
  filter_upwards [eventually_gt_atTop 0, marginal_light V (P.fold hu).nonneg he] with n hn l
  exact (P.lot_soft (P.fold hu) hv hn hs T).trans (l.bound (P.fold hu).nonneg (h n hn))

/-- Interpolation. -/
def mix (a b : ℝ) (x y : WithBot ℝ) := scaleBot a x + scaleBot b y

lemma mix_mono {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x y u v}
    (hx : x ≤ u) (hy : y ≤ v) : mix a b x y ≤ mix a b u v :=
  add_le_add (OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono ha hx) (OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono hb hy)

lemma mix_add (a b : ℝ) (x y u v) :
    mix a b (x + u) (y + v) = mix a b x y + mix a b u v := by
  simp only [mix, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add]; ac_rfl

lemma mix_pair (a b x y : ℝ) : mix a b ↑x ↑y = ↑(a * x + b * y) := by
  rw [mix, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, WithBot.coe_add]

lemma mix_self {a b : ℝ} (hab : a + b = 1) (x) : mix a b x x = x := by
  cases x with
  | bot => simp [mix]
  | coe => rw [mix_pair, ← add_mul, hab, one_mul]

lemma mix_nsmul (a b : ℝ) (x y) (n : ℕ) :
    mix a b (n • x) (n • y) = n • mix a b x y := by
  induction n with
  | zero => simp [mix]
  | succ _ ih => rw [succ_nsmul, succ_nsmul, mix_add, ih, succ_nsmul]

lemma sc_interpolation {s t} (hs : V.Score s) (ht : V.Score t) (f g z : S → E)
    (T : X → K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ n (T' : (Fin n → X) → K), P.book.vval ((V.pow n).map z) T' ≤
      mix a b (P.book.vval ((V.pow n).map f) T') (P.book.vval ((V.pow n).map g) T')) :
    P.score (V.map z) (a • s + b • t) T ≤
      mix a b (P.score (V.map f) s T) (P.score (V.map g) t T) := by
  refine P.le_of_lot ((hs.smul a).plus (ht.smul b)) fun n hn m => ?_
  rw [← mix_nsmul]
  refine le_trans ?_ (mix_mono ha hb (P.lot_le hn hs f T m) (P.lot_le hn ht g T m))
  rw [lot, lot, lot, mix_add, mix_pair]
  refine add_le_add (h n _) (le_of_eq (congrArg _ ?_))
  simp [Marginal.mark, tsumScore, Finset.sum_add_distrib, Finset.mul_sum]

lemma real_interpolation (hv : V.Separates) {s t} (hs : V.Score s) (ht : V.Score t)
    (f g z : S → E) (T : X → K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ n (T' : (Fin n → X) → K), P.book.vval ((V.pow n).map z) T' ≤
      mix a b (P.book.vval ((V.pow n).map f) T') (P.book.vval ((V.pow n).map g) T')) :
    P.scoreReal (V.map z) (a • s + b • t) T ≤
      a * P.scoreReal (V.map f) s T + b * P.scoreReal (V.map g) t T := by
  by_cases hz : T = 0
  · simp [hz, P.scoreReal_zero]
  rw [← WithBot.coe_le_coe, ← mix_pair, P.coe_sc (sep_map hv _) _ hz,
    P.coe_sc (sep_map hv _) _ hz, P.coe_sc (sep_map hv _) _ hz]
  exact P.sc_interpolation hs ht f g z T ha hb h

lemma real_convex {V : View E X} (hv : V.Separates) {s t} (hs : V.Score s) (ht : V.Score t)
    (T : X → K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P.scoreReal V (a • s + b • t) T ≤ a * P.scoreReal V s T + b * P.scoreReal V t T := by
  simpa using P.real_interpolation hv hs ht id id id T ha hb (by simp [mix_self hab])

end Price

end OAI.NumberTheory.HeckeWeil.T
