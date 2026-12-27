module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Plume

/-!
# Local coefficient estimates on truncated power series
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open PowerSeries
local notation "Ω" => AlgebraicClosure ℚ

/-- Coefficient bounds up to order `N` inclusive, with slope `s` and
intercept `c`, possibly negative. -/
def Bud (v : Place ℚ) (g : GalAbs ℚ) (N : ℕ) (s : ℝ) (P : Ω⟦X⟧) (c : ℝ) : Prop :=
  ∀ n ≤ N, LB v g (coeff n P) (n*s+c)

namespace Bud
variable {v : Place ℚ} {g : GalAbs ℚ} {N : ℕ} {s t c d : ℝ} {P Q : Ω⟦X⟧}

lemma mono (h : Bud v g N s P c) (hc : c ≤ d) : Bud v g N s P d :=
  fun n hn => (h n hn).mono (by gcongr)

lemma widen (h : Bud v g N s P c) (hs : s ≤ t) : Bud v g N t P c :=
  fun n hn => (h n hn).mono (by gcongr)

lemma trade (h : Bud v g N s P c) (h0 : constantCoeff P = 0)
    (hs : s ≤ t) (hc : s + c ≤ t + d) : Bud v g N t P d := by
  rintro (_ | n) hn
  · rw [coeff_zero_eq_constantCoeff,h0]; exact .zero
  · apply (h _ hn).mono
    push_cast; nlinarith

lemma zero : Bud v g N s 0 c :=
  fun _ _ => by rw [map_zero]; exact .zero

lemma const {x : Ω} (h : LB v g x c) : Bud v g N s (C x) c := by
  intro n _
  rw [coeff_C]
  split
  · subst n; simpa
  · exact .zero

lemma one : Bud v g N s 1 0 := by rw [← map_one C]; exact const .one

lemma X : Bud v g N s PowerSeries.X (-s) := by
  intro n _
  rw [coeff_X]
  split
  · subst n; simp; exact .one
  · exact .zero

lemma neg (h : Bud v g N s P c) : Bud v g N s (-P) c :=
  fun n hn => by rw [map_neg]; exact (h n hn).neg

lemma add (h : Bud v g N s P c) (k : Bud v g N s Q c) :
    Bud v g N s (P+Q) (c + spike v) :=
  fun n hn => by rw [map_add, ← add_assoc]; exact (h n hn).add (k n hn)

lemma sub (h : Bud v g N s P c) (k : Bud v g N s Q c) :
    Bud v g N s (P-Q) (c + spike v) :=
  sub_eq_add_neg P Q ▸ add h k.neg

lemma sum {ι : Type*} {a : Finset ι} {f : ι → Ω⟦X⟧}
    (h : ∀ i ∈ a, Bud v g N s (f i) c) (hd : (a.card : ℝ) ≤ Real.exp d) :
    Bud v g N s (∑ i ∈ a, f i) (c + d * spike v) :=
  fun n hn => by rw [map_sum, ← add_assoc]; exact LB.sum (fun i hi => h i hi n hn) hd

/-- Allow overbooking the archimedean convolution cost. -/
lemma mul (h : Bud v g N s P c) (k : Bud v g N s Q d) {b : ℝ}
    (hb : Real.log (N+2) * spike v ≤ b) :
    Bud v g N s (P*Q) (c + d + b) := by
  intro n hn
  rw [coeff_mul]
  have he : ((Finset.antidiagonal n).card : ℝ) ≤ Real.exp (Real.log (N+2)) := by
    rw [Real.exp_log (by positivity)]
    simpa using (by exact_mod_cast (show n + 1 ≤ N + 2 by omega) : (n:ℝ) + 1 ≤ (N:ℝ)+2)
  refine (LB.sum (a := (n:ℝ)*s+c+d) ?_ he).mono (by linarith)
  rintro ⟨i,j⟩ hij
  obtain rfl : i+j=n := Finset.mem_antidiagonal.mp hij
  exact ((h i (by omega)).mul (k j (by omega))).mono (by push_cast; exact le_of_eq (by ring))

lemma pow (h : Bud v g N s P c) {b : ℝ} (hb : Real.log (N+2) * spike v ≤ b)
    (m : ℕ) : Bud v g N s (P^m) (m*(c+b)) := by
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact one
  | succ m ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul, ← add_assoc]
    exact ih.mul h hb

lemma subst (h : Bud v g N s P c) (k : Bud v g N t Q d)
    (h0 : constantCoeff Q = 0) {b : ℝ}
    (hb : Real.log (N+2) * spike v ≤ b) (hfit : s+d+b ≤ 0) :
    Bud v g N t (P.subst Q) (c + b) := by
  intro n hn
  rw [coeff_subst_range h0]
  have he : ((Finset.range (n+1)).card : ℝ) ≤ Real.exp (Real.log (N+2)) := by
    rw [Real.exp_log (by positivity),Finset.card_range]
    exact_mod_cast (show n + 1 ≤ N + 2 by omega)
  refine (LB.sum (a := (n:ℝ)*t+c) ?_ he).mono (by linarith)
  intro i hi
  rw [Finset.mem_range] at hi
  exact ((h i (by omega)).mul (k.pow hb i n hn)).mono (by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg i) hfit])

lemma deriv (h : Bud v g (N+1) s P c) :
    Bud v g N s (derivative P) (c + s + Real.log (N+2) * spike v) := by
  intro n hn
  rw [coeff_derivative, ← Nat.cast_add_one]
  refine ((h (n+1) (by omega)).mul (LB.natCast (b := Real.log (N+2)) ?_)).mono ?_
  · rw [Real.exp_log (by positivity)]
    exact_mod_cast (show n+1 ≤ N+2 by omega)
  · push_cast; linarith

end Bud

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
