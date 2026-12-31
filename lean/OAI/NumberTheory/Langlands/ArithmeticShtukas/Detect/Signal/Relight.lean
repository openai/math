module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Sun
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Altitude
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Gear
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Meter
public import OAI.NumberTheory.Langlands.Price.TangentDef
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.WeatherGrid
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Difference
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Grid
import OAI.NumberTheory.Langlands.RankBand
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.PriceCuts
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Recover visibility from visibility on positive iterates

For a fixed ray of operations satisfying a clutch estimate,
interchange and polynomiality. Lengthen the path by a fixed factor:
to control the increase in rank cost, use a factorization through a
further operation on the short-path "image". Then vary aperture along
the ray and polynomial differencing.

See lines 2496–2541.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

open CategoryTheory LatticeModifications.Sweep Mountain

variable {C : TriCat.{0}}

variable {P : ℝ → Price C} {g : ℕ}

/-- Rate to afford the normalization with loss 1/t. -/
def Fuel (P : ℝ → Price C) (a : Bow C) (w : ℝ) (g : ℕ) (R : ℝ) : Prop :=
  ∀ u, 1 ≤ u → ∀ t : ℝ, 1 ≤ t → R * t^g ≤ u →
    ∀ X, Drift (P u) (P u) w (1/t) X (a.T.obj X)

section

variable {a : Bow C} {f : C → ℂ} {w s R : ℝ}

/-- Reach any fixed multiplicity. -/
lemma lengthen (hs : 1/8 ≤ s) (hw : 0 ≤ w) (fuel : Fuel P a w g R)
    (pass : ∀ u, 1 ≤ u → (P u).Sends (P u) a.A 0)
    (h : PosLit P g a w f s) (n : ℕ) :
    ∃ N K, 0 < N ∧ 0 < K ∧ ∀ i, 0 < i → i ≤ n → Sun P g a w f s (i*N) K := by
  obtain ⟨N,c,hn,hc,sun⟩ := h
  let K := max (32*c) (max c R * (128*n)^g)
  refine ⟨N,K,hn,by unfold K; positivity, ?_⟩
  intro i hi small j hj u hu ok p X hx
  let t : ℝ := 128 * (j*i)
  have size : 1 ≤ (j:ℝ)*i := by exact_mod_cast (Nat.mul_pos hj hi)
  have tp : 1 ≤ t := by unfold t; linarith
  have tz : 0 < t := by positivity

  -- Budget for the original positive-iterate estimate, but lengthened,
  -- and for tightness and mass estimates out to this longer length
  have deal : max c R * t^g ≤ u := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)).trans ok)
    rw [mul_assoc, ← mul_pow, mul_assoc (128:ℝ), mul_comm (n:ℝ)]
    unfold t
    gcongr
  have early : c * (↑(j*i) : ℝ)^g ≤ u := by
    refine le_trans ?_ deal
    have : (↑(j*i) : ℝ) ≤ t := by push_cast; unfold t; linarith
    gcongr
    exact le_max_left ..
  have one := fuel u hu t tp
    ((mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)).trans deal)
  have mult (k : ℕ) (kl : k ≤ j*i) :
      Tight (P u) (a^k) ∧ ∀ Y, w^k * (P u).mass ((a^k).T.obj Y) ≤ 2 * (P u).mass Y := by
    have tiny : k*(1/t) ≤ 1/128 := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ tz (by norm_num), mul_comm, one_mul]
      unfold t
      gcongr
      exact_mod_cast kl
    obtain ⟨ph,m⟩ := iter_weight hw (Drift.sends one) (fun X => (one X).mass)
      (by positivity) (tiny.trans (by norm_num))
    exact ⟨⟨sends_source (pass u hu) _, ph.mono tiny⟩, fun Y =>
      (m Y).trans (mul_le_mul_of_nonneg_right (by linarith only [tiny]) ((P u).mass_nonneg Y))⟩
  -- Invoke the positive-iterate estimate and control weighted rank
  rw [← Nat.mul_assoc]
  refine (sun (j*i) (by positivity) u hu early hx).trans ?_
  have span : j ≤ j*i := Nat.le_mul_of_pos_right _ hi
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le span
  rw [e,pow_add,pow_add,← mul_assoc,mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    ((mult j span).1.long_weight (by positivity) (mult k (by omega)).2
      (hx.widen (by linarith) (by linarith))) (by positivity)).trans ?_
  rw [← mul_assoc, mul_comm _ (32:ℝ), ← mul_assoc]
  have := (P u).rk_nonneg p ((a^j).β.app X)
  gcongr
  exact le_max_left ..

/-- Recover the input. -/
lemma fromPositive (hs : 1/8 ≤ s) (hw : 0 ≤ w) (fuel : Fuel P a w g R)
    (pass : ∀ u, 1 ≤ u → (P u).Sends (P u) a.A 0)
    (h : PosLit P g a w f s) {G : Grid} (ready : G.ready P) (bd : (P 1).BddCharge f)
    (axis : ∀ π : ℂ →ₗ[ℝ] ℝ, Axis P a w (fun X => π (f X))) :
    ∃ M, 0 < M ∧ Glow.Lit P g a w f s M := by
  obtain ⟨L,lz,le⟩ := bd.bound
  let n := G.s+1+G.s
  obtain ⟨N,K,_,kp,sun⟩ := lengthen hs hw fuel pass h n
  let M := 2 * 3^n * K
  refine ⟨M,by unfold M; positivity, ?_⟩
  intro j hj u hu ok p X hx
  have cmp : K ≤ M := le_mul_of_one_le_left kp.le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
  let b := K * w^j * (P u).rk p ((a^j).β.app X)
  have bz : 0 ≤ b := mul_nonneg (by positivity) (Price.rk_nonneg ..)
  have coord (π : ℂ →ₗ[ℝ] ℝ) (proj : ∀ z, |π z| ≤ ‖z‖) :
      |π (f X)| ≤ 3^n * b := by
    refine difference ready (axis π) (by positivity : 0 < L+1) ?_ (j*N) X b bz ?_
    · exact fun Y => ((proj _).trans (le Y)).trans
        (mul_le_mul_of_nonneg_right (by linarith) ((P 1).mass_nonneg Y))
    · intro i hi short
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ w^(i*(j*N))), Nat.mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (proj _) (by positivity)).trans (sun i hi short j hj u hu
        ((mul_le_mul_of_nonneg_right cmp (by positivity)).trans ok) hx)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  refine (add_le_add (coord Complex.reLm Complex.abs_re_le_norm)
    (coord Complex.imLm Complex.abs_im_le_norm)).trans ?_
  unfold b M
  exact le_of_eq (by ring)

end

lemma commute_pow (a b : Bow C)
    (h : ∀ X, Nonempty (a.T.obj (b.T.obj X) ≅ b.T.obj (a.T.obj X)))
    (X : C) (i : ℕ) :
    Nonempty ((a^i).T.obj (b.T.obj X) ≅ b.T.obj ((a^i).T.obj X)) := by
  induction i with
  | zero => rw [pow_zero]; exact ⟨Iso.refl _⟩
  | succ i ih =>
    rw [pow_succ]
    exact ⟨a.T.mapIso ih.some ≪≫ (h _).some⟩

/-- Recover visibility from visibility after a positive block.
The rank payer is unchanged; the height exponent and phase margin
are unchanged (the constant may grow). -/
public theorem relit {D : Dial} {f : D.C.Obj → ℂ} {g d n : ℕ}
    {a : ∀ q : ℚ, 0 < q → Bow D.C.triCat}
    {w : ℚ → ℝ} {q₀ : ℚ} {s c : ℝ} {m : Meter}
    (h₀ : 0 < q₀) (hs : 1/8 ≤ s)
    (ok : m.OK) (hg : m.g ≤ g)
    (spin : D.Spins d) (bd : (D.price UpperHalfPlane.I).BddCharge f)
    (cl : ∀ q (h : 0 < q), m.Clutches D D (a q h).T.obj q (c*q) (w q))
    (wp : ∀ q, 0 < q → 0 < w q)
    (pass : ∀ u, 1 ≤ u → (heights D u).Sends (heights D u) (a q₀ h₀).A 0)
    (comm : ∀ q (h : 0 < q) v, Nonempty
      ((a q₀ h₀).T.obj ((a q h).T.obj v) ≅ (a q h).T.obj ((a q₀ h₀).T.obj v)))
    (poly : ∀ v (π : ℂ →ₗ[ℝ] ℝ), ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧
      p.eval 0 = π (f v) ∧ ∀ q (h : 0 < q), w q * π (f ((a q h).T.obj v)) = p.eval (q:ℝ))
    (pos : PosLit (heights D) g (a q₀ h₀) (w q₀) f s) :
    ∃ M, 0 < M ∧ Glow.Lit (heights D) g (a q₀ h₀) (w q₀) f s M := by
  obtain ⟨K,hK,ask⟩ := Meter.small_height ok |c|
  have fuel q (h : 0 < q) : Fuel (heights D) (a q h) (w q) g (K*q) := by
    intro u hu t ht budget
    have qp : 0 < (q:ℝ) := by exact_mod_cast h
    refine cl _ h _ _ (ask qp (by rw [abs_mul, abs_of_pos qp]) ht ?_)
    rw [imag_im (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) budget
    simpa using Real.rpow_le_rpow_of_exponent_le ht hg
  refine fromPositive hs (wp _ h₀).le (fuel _ h₀) pass pos (standardGrid_ready spin g)
    (by rw [heights_one]; exact bd) ?_
  -- Produce Axis data by varying aperture at integer multiples
  intro π
  let t (i : ℕ) := q₀ * i
  let T i := if h : 0 < t i then (a (t i) h).T.obj else id
  let r i := if 0 < t i then w (t i) else 1
  refine ⟨n,K*q₀,T,r,by positivity,?_,by simp [T,t],by simp [T,t,h₀],
    by simp [r,t],by simp [r,t,h₀], ?_, ?_⟩
  · intro i
    unfold r
    split
    · exact (wp _ ‹_›).le
    · exact zero_le_one
  · intro u hu i hi X
    unfold r T
    by_cases h : 0 < t i
    · rw [ite_eq_left h, dite_eq_left h]
      have run := fuel _ h u hu 1 le_rfl (by simpa [t, ← mul_assoc]) X
      norm_num at run
      simpa [one_add_one_eq_two] using run.mass
    · rw [ite_eq_right h, dite_eq_right h]
      exact mul_le_mul_of_nonneg_right (by norm_num) (Price.mass_nonneg ..)
  -- Polynomiality: commute that first transfer to the end
  · intro j X
    obtain ⟨p,hp,zero,atq⟩ := poly (((a q₀ h₀)^j).T.obj X) π
    refine ⟨p.comp (Polynomial.C (q₀:ℝ) * Polynomial.X),
      Polynomial.natDegree_comp_le.trans ?_, ?_⟩
    · simpa using Nat.mul_le_mul hp (Polynomial.natDegree_mul_le
        (p := Polynomial.C (q₀:ℝ)) (q := Polynomial.X))
    intro i
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · simpa [r,T,t] using zero
    · have h : 0 < t i := by unfold t; positivity
      unfold r T
      dsimp only
      rw [ite_eq_left h, dite_eq_left h, bd.charge.iso (commute_pow _ _ (comm _ h) X j).some, atq]
      simp [t]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
