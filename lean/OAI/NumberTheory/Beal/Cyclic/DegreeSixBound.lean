module

public import OAI.NumberTheory.Beal.Cyclic.DegreeSix
public import OAI.NumberTheory.Beal.Cyclic.Global
public import OAI.NumberTheory.Beal.Cyclic.Local
import OAI.NumberTheory.Beal.Cyclic.PrimeSum
import OAI.NumberTheory.Beal.Cyclic.Score
import OAI.NumberTheory.Beal.Cyclic.Shape
import OAI.NumberTheory.Beal.Jets.Peel
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Shape Real

namespace DegreeSix

variable {A J C a b : ℕ} {i j : ℝ} {p : Nat.Primes}

/-! ## Constants -/

def w (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0
def cap (p : Nat.Primes) := 2 / 3 * w p

lemma two (p : Nat.Primes) : VExact p.val ((2:ℕ) : PadicAlgCl p.val) (w p) :=
  VExact.prime Nat.prime_two

lemma w_bounds (p : Nat.Primes) : 0 ≤ w p ∧ w p ≤ 1 := by
  unfold w; split <;> norm_num

lemma wild_hex (p : Nat.Primes) : hex.wild p.val = 2 * hex.vd p.val := by
  rw [vd]; ring

/-- Rates allowable for multiplicity at least M. -/
def Rate (s : Bool) (M i : ℝ) : Prop :=
  4 ≤ M ∧ 2*i ≤ 1 - 2/M ∧ 2*i ≤ score 4 (hex.weightLog s) 1 (1 - 2/M)

lemma short (h : ShortWeight a i) : Rate true a i := by
  cases h <;> simp only [Rate, score, weightLog] <;> exact ⟨by beal_num, by beal_num, by beal_num⟩

lemma long (h : LongWeight b j) : Rate false b j := by
  cases h <;> simp only [Rate, score, weightLog] <;> exact ⟨by beal_num, by beal_num, by beal_num⟩

/-- Gain including common-factor correction. -/
def At (p : Nat.Primes) (r t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  hex.Local p 4 (r/t) (g - hex.vd p.val - hex.padMin r t) ∧ hex.padMin r t ≤ cap p

/-! ## Active primes -/

variable {s : Bool} {m M : ℝ}

/--
Conditioning in the wild case changes the depth from m/2 to m/2 − δ for
a shift δ. We try scaling the gain parameters of the tame case so as to
subtract δ from the jet parameter; the weight loss is paid from the wild
budget and extra content. If this would go negative, no weight is needed.
-/
lemma active {r t : PadicAlgCl p.val} (hM : Rate s M i) (hm : M ≤ m)
    (h : JBound (r/t - ε s) (m/2) (m/2 - 1))
    (hr : VExact p.val r 0) (ht : VExact p.val t 0) :
    At p r t (i*m) := by
  rw [At, padMin, hr.padVal, ht.padVal, min_self, mul_zero, sub_zero]
  refine ⟨?_, mul_nonneg (by norm_num) (w_bounds p).1⟩
  let d := 1 - 2/M
  have ⟨M4, hi, score⟩ := hM
  change 2*i ≤ d at hi
  have M0 : 0 < M := by linarith
  have m0 : 0 ≤ m := by linarith
  have d0 : 0 < d := sub_pos.mpr ((div_lt_one M0).mpr (by linarith))
  have d1 : d ≤ 1 := sub_le_self _ (by positivity)
  have dt : m/2 * d ≤ m/2 - 1 := by
    dsimp [d]
    linear_combination (one_le_div M0).mpr hm
  have ha : hex.vd p.val < m/2 - hex.wild p.val := by
    rw [vd, wild]
    split <;> linarith
  let δ := hex.vd p.val + 2 * hex.vf p.val s
  have hδ : 0 ≤ δ := by
    cases s <;> simp [δ, vf, vd, wild] <;> split <;> norm_num
  have hd : hex.depth p.val s (m/2) = m/2 - δ := by
    rw [depth, wild_hex]; dsimp [δ]; ring
  rcases le_total (m/2 * d) δ with lt | ge
  · refine .light s h ha ?_
    rw [hd, add_min]
    apply le_min <;> dsimp [δ] at * <;> linarith [mul_le_mul_of_nonneg_right hi m0]
  · refine Local.scaled s (m/2 - δ/d) d (2*i) h ha (sub_nonneg.mpr ((div_le_iff₀ d0).mpr ge))
      d0.le d1 ?_ ?_ score ?_
    · rw [hd]
      gcongr
      exact (le_div_iff₀ d0).mpr (mul_le_of_le_one_right hδ d1)
    · rw [hd, sub_mul, div_mul_cancel₀ _ d0.ne']
      linarith
    · have hpay : δ/d * (2*i) ≤ δ :=
        (mul_le_mul_of_nonneg_left hi (by positivity)).trans (div_mul_cancel₀ _ d0.ne').le
      dsimp [δ] at *
      linear_combination hpay

/-! ## Inactive primes -/

lemma inactive {x y : PadicAlgCl p.val} {α β D : ℝ}
    (h : JExact (x/y) (α-β) (α-β-D))
    (hx : VExact p.val x α) (hy : VExact p.val y β) (hD : 0 ≤ D)
    (hcost : 3 * D ≤ α + β)
    (h₀ : 0 ≤ min α β) (h₁ : min α β ≤ w p) :
    At p x y 0 := by
  rw [At, padMin, hx.padVal, hy.padVal, cap, show (hex.n : ℝ) = 3 by norm_num [n]]
  refine ⟨.inactive h hD ?_, by gcongr⟩
  rw [wild_hex, show (hex.n : ℝ) = 3 by norm_num [n]]
  refine le_min (by linarith) ?_
  have : (α + β - |α - β|) / 2 ≤ min α β := by
    apply le_min <;> linarith [le_abs_self (α - β), neg_le_abs (α - β)]
  linarith

lemma at_C {x y : PadicAlgCl p.val} (hm : 3 ≤ m) (hc : JExact (y^2 - x^2) m (m-1))
    (hx : JExact x 0 (0-1)) :
    At p (y+x) (y-x) 0 := by
  have := w_bounds p
  rcases hc.peel_sq hx (show VExact p.val 2 (w p) from VExact.two) (by linarith)
      (by linarith) with ⟨hb, ha⟩ | ⟨ha, hb⟩ <;>
    apply inactive (ha.div_loss hb) ha.val hb.val (by norm_num) (by linarith)
        (le_min (by linarith) (by linarith))
  · exact min_le_left ..
  · exact min_le_right ..

/-! ## Local calculations -/

variable {x y : PadicAlgCl p.val} {X Y : ℤ}

/-- Simultaneous coarse (integral) and fine (multiplicity) bounds on a square root. -/
structure Input (p : Nat.Primes) (x : PadicAlgCl p.val) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  jet : JExact x (m/2) (max 0 (m/2 - 1) - w p)

lemma Input.bound (h : Input p x m) : JBound x 0 (-w p) :=
  h.jet.bound.mono (by linarith [h.nonneg]) (by linarith [le_max_left (0:ℝ) (m/2-1)])

lemma Input.two_div (h : Input p x m) (hy : JExact y 0 (-w p)) :
    JBound (2*x/y) (m/2) (max 0 (m/2 - 1)) := by
  have h₂ := ((JBound.natCast (p:=p.val) 2).exact (two p))
  rw [Nat.cast_ofNat] at h₂
  have hm : max (0:ℝ) (m/2 - 1) ≤ m/2 := max_le (by linarith [h.nonneg]) (by linarith)
  apply ((h₂.mul h.jet).div hy).bound.mono (by linarith [w_bounds p])
  simp only [neg_zero, zero_add]
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

lemma int_exact (p : Nat.Primes) (hx : X.natAbs = A) (ha : 0 < A) :
    JExact (X : PadicAlgCl p.val) (A.factorization p.val) ((A.factorization p.val : ℝ) - 1) := by
  rw [Nat.factorization_def _ p.property, ← hx]
  exact JExact.intCast (by omega)

lemma input (hx : X.natAbs = A) (ha : 0 < A) (ha' : Full a A) (ha4 : (4:ℝ) ≤ a)
    (h : x^2 = X) :
    Input p x (A.factorization p.val) := by
  refine ⟨by positivity, ?_⟩
  have hh := int_exact p hx ha
  rw [← h] at hh
  by_cases hp : p.val ∣ A
  · have : (a:ℝ) ≤ A.factorization p.val := by exact_mod_cast ha' _ p.property hp
    rw [max_eq_right (by linarith)]
    simpa only [Nat.cast_ofNat] using hh.of_pow (two p)
  · rw [Nat.factorization_eq_zero_of_not_dvd hp, Nat.cast_zero] at hh ⊢
    have hu : JExact (x^2) 0 (0-0) := by
      rw [h] at hh ⊢
      rw [sub_zero]
      exact (JBound.intCast X).exact hh.val
    simpa using hu.of_pow (two p)

lemma unit_factors (h : VExact p.val (x*y) 0)
    (hx : VBound p.val x 0) (hy : VBound p.val y 0) :
    VExact p.val x 0 ∧ VExact p.val y 0 := by
  simp [VExact, VBound] at *
  exact ⟨hx.antisymm (h ▸ mul_le_of_le_one_right (norm_nonneg _) hy),
    hy.antisymm (h ▸ mul_le_of_le_one_left (norm_nonneg _) hx)⟩

lemma local_estimate (h : PrimitiveSum A J C) (hi : ShortWeight a i) (hj : LongWeight b j)
    (fa : Full a A) (fj : Full b J) (fc : Full 3 C)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y) :
    At p (y+x) (y-x) (i * A.factorization p.val + j * J.factorization p.val) := by
  have hs := short hi
  have hl := long hj
  have ha := input hX h.a_pos fa hs.1 hx
  have hb := input hY h.b_pos fj hl.1 hy
  have hc := int_exact p (X := Y-X) (by omega) h.c_pos
  rw [Int.cast_sub, ← hy, ← hx] at hc
  have zero {N K : ℕ} (hK : p.val ∣ K) (hp : K.Coprime N) : N.factorization p.val = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hn
    exact p.property.not_dvd_one (hp.gcd_eq_one ▸ Nat.dvd_gcd hK hn)
  by_cases pc : p.val ∣ C
  · rw [zero pc h.ac.symm, Nat.cast_zero] at ha ⊢
    rw [zero pc h.bc.symm, Nat.cast_zero, mul_zero, mul_zero, add_zero]
    apply at_C (by exact_mod_cast fc _ p.property pc) hc
    have hx' : VExact p.val x 0 := by simpa using ha.jet.val
    exact (ha.bound.exact hx').mono (by linarith [w_bounds p])
  -- Otherwise both factors are units.
  rw [Nat.factorization_eq_zero_of_not_dvd pc, Nat.cast_zero, sq_sub_sq] at hc
  have ht' := hb.bound.sub ha.bound
  obtain ⟨hr, ht⟩ := unit_factors hc.val (hb.bound.add ha.bound).val ht'.val
  have ht'' := ht'.exact ht
  -- Express the discrepancy from 1: suffices for both the short flag and unmarked case.
  have near := ha.two_div ht''
  rw [show 2*x/(y-x) = (y+x)/(y-x) - 1 by field_simp [ht.ne]; ring] at near
  by_cases pa : p.val ∣ A
  · rw [zero pa h.ab, Nat.cast_zero, mul_zero, add_zero]
    exact active hs (by exact_mod_cast fa _ p.property pa)
      (near.mono le_rfl (le_max_right ..)) hr ht
  by_cases pj : p.val ∣ J
  · rw [zero pj h.ab.symm, Nat.cast_zero, mul_zero, zero_add]
    apply active hl (by exact_mod_cast fj _ p.property pj) _ hr ht
    change JBound ((y+x)/(y-x) - -1) _ _
    rw [show (y+x)/(y-x) - -1 = 2*y/(y-x) by field_simp [ht.ne]; ring]
    exact (hb.two_div ht'').mono le_rfl (le_max_right ..)
  rw [Nat.factorization_eq_zero_of_not_dvd pa, Nat.cast_zero] at near ⊢
  rw [Nat.factorization_eq_zero_of_not_dvd pj, Nat.cast_zero, mul_zero, mul_zero, zero_add]
  apply inactive _ hr ht (le_refl (0:ℝ)) (by simp) (by simp) (by simpa using (w_bounds p).1)
  norm_num at near
  have jet := near.add JExact.one.bound
  rw [sub_add_cancel] at jet
  rw [sub_zero, sub_zero]
  exact jet.exact (by simpa using hr.div ht)

/-! ## Archimedean estimate -/

lemma arch (h : PrimitiveSum A J C) (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    {x y : ℂ} (hx : x^2 = X) (hy : y^2 = Y) :
    log (‖y+x‖ ^ ((2:ℝ)/hex.n) + ‖y-x‖ ^ ((2:ℝ)/hex.n)) ≤ log 2 + logHt A J C / 3 := by
  have hpx : ‖x‖^2 = A := by rw [← norm_pow, hx, ← hX]; simp
  have hpy : ‖y‖^2 = J := by rw [← norm_pow, hy, ← hY]; simp
  have hprod : ‖y+x‖ * ‖y-x‖ = C := by
    rw [← norm_mul, ← sq_sub_sq, hy, hx, ← Int.cast_sub, hd]
    simp
  have hpos : 0 < ‖y+x‖ :=
    pos_of_mul_pos_left (hprod ▸ (by exact_mod_cast h.c_pos : (0:ℝ) < C)) (norm_nonneg _)
  have hs : (1/2 * ‖y+x‖ + 1/2 * ‖y-x‖) ^ 2 = (max A (max J C) : ℕ) := by
    have he : (A:ℝ) + J + C = 2 * (max A (max J C) : ℕ) := by
      exact_mod_cast (by have := h.eqn; omega : A + J + C = 2 * max A (max J C))
    have hp := parallelogram_law_with_norm ℂ y x
    rw [hpx, hpy] at hp
    linear_combination hp / 4 + hprod / 2 + he / 2
  have hh := (concaveOn_rpow (p := (2:ℝ)/3) (by norm_num) (by norm_num)).2
    (Set.mem_Ici.mpr (norm_nonneg (y+x))) (Set.mem_Ici.mpr (norm_nonneg (y-x)))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show (hex.n : ℝ) = 3 by norm_num [n]]
  calc
    _ ≤ log (2 * ((1/2 * ‖y+x‖ + 1/2 * ‖y-x‖) ^ ((2:ℝ)/3))) :=
      log_le_log (by positivity) (by linear_combination 2 * hh)
    _ = _ := by
      rw [log_mul (by norm_num) (by positivity), log_rpow (by positivity), logHt,
        ← hs, log_pow, Nat.cast_ofNat]
      ring

/-! ## Envelope -/

lemma envelope {x y : Qbar} (ω : Qbar) (hx : x^2 = X) (hy : y^2 = Y)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hd : Y ≠ X) :
    ∃ R : Finset Qbar, R.card = 2 ∧ (y+x)/(y-x) ∈ R ∧ inverseStable ω R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) := by
  classical
  let t := (y+x)/(y-x)
  have hne : t ≠ t⁻¹ := by
    have hx0 : x ≠ 0 := by rintro rfl; exact hX (by simpa using hx.symm)
    have hy0 : y ≠ 0 := by rintro rfl; exact hY (by simpa using hy.symm)
    have hr : (y+x)*(y-x) ≠ 0 := by
      rw [← sq_sub_sq, hy, hx, sub_ne_zero]
      exact_mod_cast hd
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hr
    unfold t
    rw [Ne, inv_div, div_eq_div_iff hb ha]
    intro he
    exact mul_ne_zero hx0 hy0 (by linear_combination he / 4)
  refine ⟨{t, t⁻¹}, Finset.card_pair hne, Finset.mem_insert_self .., ?_, ?_⟩
  · intro z hz σ
    have fixed {u : Qbar} {U : ℤ} (h : u^2 = U) : σ u = u ∨ σ u = -u := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, h, map_intCast]
    have ht : σ t = t ∨ σ t = t⁻¹ := by
      unfold t
      rw [map_div₀, map_add, map_sub, inv_div]
      rcases fixed hx with ex | ex <;> rcases fixed hy with ey | ey <;> rw [ex, ey]
      · exact Or.inl rfl
      · right; rw [show -y+x = -(y-x) by ring, show -y-x = -(y+x) by ring, neg_div_neg_eq]
      · right; rw [sub_neg_eq_add, ← sub_eq_add_neg]
      · left; rw [← neg_add, neg_sub_neg, ← neg_sub y x, neg_div_neg_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl <;> rcases ht with ht | ht <;> simp [ht]
  · intro z hz
    have : z⁻¹ ≠ z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> rw [hz]
      · exact hne.symm
      · rwa [inv_inv]
    simpa [Ne, inv_eq_self₀, and_comm, and_left_comm, and_assoc] using this

lemma signed (h : PrimitiveSum A J C) :
    ∃ X Y : ℤ, X.natAbs = A ∧ Y.natAbs = J ∧ Y-X = C := by
  rcases h.eqn with h | h | h
  · exact ⟨-A, -J, by omega⟩
  · exact ⟨A, J, by omega⟩
  · exact ⟨-A, J, by omega⟩

lemma overhead :
    log 2 + hex.delta + max 0 (log 3 + budget 4) + log 3 / 2 ≤ 2.333 := by
  simp only [delta, e, budget]
  beal_num

end DegreeSix

open DegreeSix

public theorem degreeSix_of_global (hg : Global Shape.Local) : DegreeSix where
  bound {A J C a b i j} h hi hj fa fj fc := by
    obtain ⟨X, Y, hX, hY, hd⟩ := signed h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
    obtain ⟨ω, hω⟩ := hex.exists_root Qbar
    obtain ⟨R, card, mem, stable, avoid⟩ :=
      envelope ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
        (by have := h.c_pos; omega)
    let g (p : Nat.Primes) := i * A.factorization p.val + j * J.factorization p.val - hex.vd p.val
    have hs : HasPrimeSum g (i * log A + j * log J - log 3 / 2) :=
      (((HasPrimeSum.factorization A).const_mul i).add
        ((HasPrimeSum.factorization J).const_mul j)).sub (HasPrimeSum.three.div_const 2)
    have hc : HasPrimeSum cap (2/3 * log 2) := HasPrimeSum.two.const_mul _
    let L := max (logHt A J C / 3) 10
    have hb : primeSum g ≤
        log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ)*R.card/2) + budget 4) := by
      apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x) 4 _ g cap hω stable avoid
        (fun _ ↦ mem) (by norm_num) hs.fin hc.fin
      · intro _ σ
        rw [map_add, map_sub]
        exact (arch h hX hY hd (by rw [← map_pow, hx, map_intCast])
          (by rw [← map_pow, hy, map_intCast])).trans (add_le_add le_rfl (le_max_left ..))
      · intro p σ
        simp only [map_add, map_sub]
        refine ⟨fun _ ↦ g p - hex.padMin (σ y+σ x) (σ y-σ x), fun _ ↦ ?_, by simp⟩
        exact local_estimate h hi hj fa fj fc hX hY hd
          (by rw [← map_pow, hx, map_intCast]) (by rw [← map_pow, hy, map_intCast])
      · have : 10 ≤ L := le_max_right ..
        rw [hc.eq]
        linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
    rw [hs.eq, card, show (hex.n : ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [n]] at hb
    change _ ≤ L + _
    linear_combination hb + overhead

end OAI.NumberTheory.Beal.Cyclic
