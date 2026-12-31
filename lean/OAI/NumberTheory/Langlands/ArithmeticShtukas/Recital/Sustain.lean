module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Tone
public import OAI.NumberTheory.Langlands.Cyc.Sample
public import OAI.NumberTheory.Langlands.Cyc.Action

import OAI.NumberTheory.Langlands.Witt.Adic

/-! The observations coincide through any prescribed relative depth
on sufficiently close inputs (precision proportional to depth). -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
open Cyc Digit Fr LatticeModifications.Period

section
variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "emb" => algebraMap A R


variable {x y : K p} {d : ℝ}

theorem step_nat (x : K p) (n : ℕ) : step n x = x^(p^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_comm, step_add, step_one, ih, pow_succ, pow_mul]

theorem E_nat (hx : Disk x) (n : ℕ) : E (step n x) = E x ^ (p^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_comm, step_add, E_next (hx.step _), ih, pow_succ, pow_mul]

theorem E_of_coeff (hx : Disk x) (n i : ℕ) :
    E (step i x) = coeff n x ^ (p^(i+n)) := by
  rw [coeff, ← E_nat (hx.step _), ← step_add]
  simp

/-- Zeroth digit compared after rooting, then congruence upgraded. -/
theorem E_upgrade (hx : Disk x) (hy : Disk y) (L : Ideal A) (m : ℕ)
    (hp : (p:A)^m ∈ L) (hd : Cyc.ideal p d ≤ L) (h : ‖x-y‖ ≤ Real.exp (-d)) :
    E (step m x) - E (step m y) ∈ L := by
  let f := Ideal.Quotient.mk L
  let a := WittVector.teichmuller p (clip x - clip y)
  have ha : f a = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hd
    apply teich_mem.mpr
    change ‖(clip x).val - (clip y).val‖ ≤ _
    rwa [hx.clip_val, hy.clip_val]
  have hs : (p : A) ∣ E x - E y - a := by
    rw [Witt.p_dvd, map_sub, map_sub]
    simp [E, a]
  have hg : (p : A ⧸ L) ∣ f (E x) - f (E y) := by simpa [ha] using map_dvd f hs
  have pe : (p : A ⧸ L)^m = 0 := by
    simpa using (show f ((p:A)^m) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [E_nat hx, E_nat hy, map_sub, map_pow, map_pow]
  simpa only [pow_succ, pe, zero_mul, zero_dvd_iff] using dvd_sub_pow_of_dvd_sub hg m

theorem coeff_upgrade (hx : Disk x) (hy : Disk y) (L : Ideal A) (n m : ℕ)
    (hp : (p:A)^m ∈ L) (hd : Cyc.ideal p d ≤ L)
    (h : ‖x-y‖ ≤ Real.exp (- ((p : ℝ)^(m+n) * d))) :
    coeff n x - coeff n y ∈ L := by
  let k : ℤ := -↑(m+n)
  have h' : ‖step k x - step k y‖ ≤ Real.exp (-d) := by
    apply le_of_pow_le_pow_left₀ (n := p^(m+n)) (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)) (Real.exp_pos _).le
    rw [← norm_pow, ← step_nat, ← map_sub, ← step_add, show ↑(m+n) + k = 0 by omega,
      step_zero, ← Real.exp_nat_mul]
    simpa using h
  have e := E_upgrade (hx.step k) (hy.step k) L m hp hd h'
  rw [← step_add, ← step_add, show (m : ℤ) + k = -(n : ℤ) by omega] at e
  exact e

theorem modulus_sub (hx : Disk x) (hy : Disk y) (I : Finset ℕ)
    (L : Ideal A) (n : ℕ) (h : coeff n x - coeff n y ∈ L) :
    modulus I x - modulus I y ∈ L := by
  let f := Ideal.Quotient.mk L
  have he : f (coeff n x) = f (coeff n y) := Ideal.Quotient.eq.mpr h
  apply Ideal.Quotient.eq.mp
  change f _ = f _
  unfold modulus geom
  simp_rw [E_of_coeff hx n, E_of_coeff hy n, map_prod, map_sum, map_pow, he]

end

open EN ArithmeticIntersections.Meters

variable {p : Nat.Primes} {G : Geo finiteKit} {m : ℕ}

theorem Tone.sustain [Observation] [DegreeAPI p] {M : PhysicalModel p G} {w : ℝ}
    (r : Tone p m) (k : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Player M w) {s : ℝ} (hs : 0 < s) :
    ∃ C > 1, ∀ {x y}, Good y → Near (C * v y) x y →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ s * v y → r.Z M x t = r.Z M y t := by
  obtain ⟨l,hl⟩ := clear_uniform p r.I hs
  let P : ℝ := (p : ℕ)
  have pp : 0 < P := ppos p
  obtain ⟨C,hC⟩ := exists_gt (max 1 ((P-1)*P^(l+r.n)*s*P))
  obtain ⟨hc,hc'⟩ := max_lt_iff.mp hC
  refine ⟨C,hc,fun {x y} hy h {t} ht ht' => ?_⟩
  have hx := h.good hy (lt_mul_of_one_lt_left hy.vpos hc)
  apply r.Z_eq k hx hy ht
  refine r.β.sub_paint fun u hu => ?_
  have hu' := r.β.sub hu
  have hnorm : ‖x-y‖ ≤ Real.exp (- (P^(l+r.n) * (t*Real.exp (-u)))) := by
    rw [← dist_eq_norm]
    apply le_trans h
    change Real.exp (-(C * v y) / (P-1)) ≤ _
    rw [Real.exp_le_exp, div_le_iff₀ (psub p), neg_mul, neg_le_neg_iff]
    calc
      _ ≤ P^(l+r.n) * ((s * v y) * P) * (P-1) := by
        have hP : 0 < P-1 := psub p
        have := hy.vpos
        gcongr
        exact (exp_neg_bounds p hu').2.le
      _ = ((P-1)*P^(l+r.n)*s*P) * v y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc'.le hy.vpos.le
  have he := coeff_upgrade hx.disk hy.disk _ r.n l (hl l le_rfl hy ht' u hu') J_base hnorm
  apply row_sub (ok_modulus _ hx.disk) (ok_modulus _ hy.disk) _ he
  have hm := modulus_sub hx.disk hy.disk r.I _ _ he
  simpa using add_mem hm J_self

theorem Tone.rotate [Observation] [DegreeAPI p] {M : PhysicalModel p G} {w : ℝ}
    (r : Tone p m) (k : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Player M w) {s : ℝ} (hs : 0 < s) (a : ℤ_[p.val]ˣ) :
    ∃ n : ℕ, ∀ z, Good z → Good ((1+z)^n-1) ∧ v ((1+z)^n-1) = v z ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ s*v z → r.Z M ((1+z)^n-1) t = r.Z M (Cyc.pow a z) t := by
  obtain ⟨C,hc,h⟩ := r.sustain k hs
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt C (one_lt_p p)
  let n := (PadicInt.toZModPow l a.val).val
  refine ⟨n, fun z hz => ?_⟩
  have hy := hz.pow a
  have near : Near (C * v (Cyc.pow a z)) ((1+z)^n-1) (Cyc.pow a z) := by
    unfold Near
    rw [dist_comm, v_pow]
    apply (action_approx a.val hz.disk l n (by simp [n])).trans
    rw [← hz.rad]
    unfold BLine.Scale.rad
    rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (psub p).le
    rw [mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hl.le hz.vpos.le
  have lt := lt_mul_of_one_lt_left hy.vpos hc
  exact ⟨near.good hy lt, (near.v_eq hy lt).trans (v_pow ..),
    fun t ht htz => h hy near ht (by simpa using htz)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
