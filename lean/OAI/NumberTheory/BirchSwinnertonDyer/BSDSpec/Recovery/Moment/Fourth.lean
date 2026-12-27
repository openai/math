module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment.Peek

/-!
# Trimmed matrices

Entrywise disjointness gives squares. For fourth powers expand
through the Gram; the supports now determine quotients.
The two pairings survive. Bound one pairing by row control,
then the other reduces to the same via cyclicity and column control.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment
open Matrix Finset Real Kernel

variable {R L t : ℝ}

@[expose] public def Trimmed (t : ℝ) (s : Finset ℕ) (A : ℕ → Mat (Fin (d R L))) : Prop :=
  ∀ n ∈ s, ∀ i j, A n i j ≠ 0 → |gap R L t n i j| ≤ 1 / √R

public lemma pos_term {n : ℕ} (hn : n ∈ terms L) : 0 < n :=
  (mem_Icc.mp hn).1

public lemma le_term {n : ℕ} (hn : n ∈ terms L) : n ≤ exp (8*L) :=
  (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (exp_pos _).le)

namespace Scale

variable (h : Scale R L)
include h

public lemma exp50 : exp (50 * L) ≤ √R := by
  apply le_sqrt_of_sq_le
  rw [sq, ← exp_add, show 50*L+50*L = 100*L by ring]
  exact h.rad

public lemma exp8 : exp (8 * L) ≤ R :=
  (exp_le_exp.mpr (by linarith [h.len])).trans h.rad

private lemma separates {m n : ℕ} (mp : 0 < m) (np : 0 < n)
    (hm : m ≤ exp (16*L)) (hn : n ≤ exp (16*L))
    (eq : |log m - log n| ≤ 4 / √R) : m = n := by
  have hr := h.Rpos
  have slim : 4 / √R * exp (16*L) < 1 := by
    rw [div_mul_eq_mul_div,div_lt_one (by positivity)]
    refine lt_of_lt_of_le ?_ h.exp50
    rw [show 50*L = 34*L + 16*L by ring, exp_add]
    exact mul_lt_mul_of_pos_right (by linarith [add_one_le_exp (34*L),h.len]) (exp_pos _)
  have side (m n : ℕ) (mp : 0 < m) (np : 0 < n) (hm : m ≤ exp (16*L))
      (eq : log m - log n ≤ 4 / √R) : m ≤ n := by
    have s := log_le_sub_one_of_pos (show 0 < (n:ℝ) / m by positivity)
    rw [log_div (by positivity) (by positivity)] at s
    have a : 1 - 4 / √R ≤ (n:ℝ) / m := by linarith
    rw [le_div_iff₀ (by positivity)] at a
    have : m < n + 1 := by
      have hcost : 4 / √R * (m:ℝ) < 1 := lt_of_le_of_lt (by gcongr) slim
      exact_mod_cast (show (m:ℝ) < n + 1 by linarith)
    omega
  exact le_antisymm (side m n mp np hm (abs_le.mp eq).2)
    (side n m np mp hn (by linarith [(abs_le.mp eq).1]))

public lemma disjoint {m n : ℕ} {i j : Fin (d R L)} (hm : m ∈ terms L) (hn : n ∈ terms L)
    (hm' : |gap R L t m i j| ≤ 1 / √R) (hn' : |gap R L t n i j| ≤ 1 / √R) : m = n := by
  have le : exp (8*L) ≤ exp (16*L) := exp_le_exp.mpr (by linarith [h.len])
  refine h.separates (pos_term hm) (pos_term hn) ((le_term hm).trans le)
    ((le_term hn).trans le) ?_
  unfold gap at hm' hn'
  rw [abs_le] at hm' hn' ⊢
  simp only [div_eq_mul_inv] at hm' hn' ⊢
  constructor <;> linarith

variable {A : ℕ → Mat (Fin (d R L))} {s : Finset ℕ} (hs : s ⊆ terms L)
    (ht : Trimmed t s A)


include hs ht in
public lemma add_squares : Moment.hs (∑ n ∈ s, A n) = ∑ n ∈ s, Moment.hs (A n) := by
  unfold Moment.hs
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.sum_apply]
  by_cases e : ∃ n ∈ s, A n i j ≠ 0
  · obtain ⟨n,hn,hne⟩ := e
    have er m (hm : m ∈ s) (hneq : m ≠ n) : A m i j = 0 := by
      exact not_not.mp (fun hne' => hneq (h.disjoint (hs hm) (hs hn)
        (ht _ hm _ _ hne') (ht _ hn _ _ hne)))
    rw [sum_eq_single_of_mem n hn er, sum_eq_single_of_mem n hn
      (fun m hm hmn => by simp [er m hm hmn])]
  push Not at e
  rw [sum_eq_zero e,sum_eq_zero (fun m hm => by simp [e m hm])]
  simp

omit h in
private lemma price {m n : ℕ} (hm : m ∈ terms L) (hn : n ∈ terms L) :
    ((m * n : ℕ) : ℝ) ≤ exp (16 * L) := by
  rw [Nat.cast_mul,show 16 * L = 8*L + 8*L by ring, exp_add]
  exact mul_le_mul (le_term hm) (le_term hn) (by positivity) (by positivity)

omit h in
private lemma logprod {m n : ℕ} (hm : m ∈ terms L) (hn : n ∈ terms L) :
    log (m * n : ℕ) = log m + log n := by
  have := pos_term hm
  have := pos_term hn
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]

omit h in
include ht in
private lemma quotient {m n : ℕ} (hm : m ∈ s) (hn : n ∈ s)
    {i j} (ne : (A m * (A n)ᴴ) i j ≠ 0) :
    |log m - log n - (u R L i - u R L j)| ≤ 2 * (1 / √R) := by
  rw [Matrix.mul_apply] at ne
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero ne
  simp at hk
  have f := ht m hm i k hk.1
  have g := ht n hn j k hk.2
  unfold gap at f g
  rw [abs_le] at f g ⊢
  constructor <;> linarith

variable (hc : Set.Pairwise (s : Set ℕ) Nat.Coprime)
include hs ht hc

/-- An entry contributing off the diagonal pairing pins both labels. -/
private lemma pins {m n k l : ℕ} (hm : m ∈ s) (hn : n ∈ s) (hne : m ≠ n)
    (hk : k ∈ s) (hl : l ∈ s)
    {i j} (ne : (A m * (A n)ᴴ) i j ≠ 0) (ne' : (A k * (A l)ᴴ) i j ≠ 0) :
    m = k ∧ n = l := by
  have f := quotient ht hm hn ne
  have g := quotient ht hk hl ne'
  have mp := pos_term (hs hm)
  have np := pos_term (hs hn)
  have kp := pos_term (hs hk)
  have lp := pos_term (hs hl)
  have e : m*l = k*n := by
    refine h.separates (by positivity) (by positivity)
      (price (hs hm) (hs hl)) (price (hs hk) (hs hn)) ?_
    rw [logprod (hs hm) (hs hl),logprod (hs hk) (hs hn),
      show 4 / √R = 4 * (1 / √R) by ring]
    rw [abs_le] at f g ⊢
    constructor <;> linarith
  have he : k ≠ l := by
    rintro rfl
    rw [mul_comm] at e
    exact hne (mul_left_cancel₀ kp.ne' e)
  have em : m = k := by
    apply Nat.dvd_antisymm
    · exact (hc hm hn hne).dvd_of_dvd_mul_right (by rw [← e]; exact dvd_mul_right ..)
    · exact (hc hk hl he).dvd_of_dvd_mul_right (by rw [e]; exact dvd_mul_right ..)
  subst k
  exact ⟨rfl,mul_left_cancel₀ mp.ne' e.symm⟩

private lemma entry (i j) :
    let X := ∑ n ∈ s, A n
    ‖(X*Xᴴ) i j‖^2 ≤
    ‖(∑ n ∈ s, A n * (A n)ᴴ) i j‖^2 + ∑ m ∈ s, ∑ n ∈ s, ‖(A m * (A n)ᴴ) i j‖^2 := by
  dsimp
  rw [conjTranspose_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Matrix.sum_apply]
  by_cases e : ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ (A m * (A n)ᴴ) i j ≠ 0
  · obtain ⟨m,hm,n,hn,hne,ne⟩ := e
    rw [sum_eq_single_of_mem m hm (fun k hk hkm => sum_eq_zero fun l hl =>
      not_not.mp fun ne' => hkm (h.pins hs ht hc hm hn hne hk hl ne ne').1.symm),
      sum_eq_single_of_mem n hn (fun l hl hln =>
        not_not.mp fun ne' => hln (h.pins hs ht hc hm hn hne hm hl ne ne').2.symm)]
    refine le_add_of_nonneg_of_le (sq_nonneg _) (le_trans ?_
      (single_le_sum (fun _ _ => by positivity) hm))
    exact single_le_sum (fun n _ => sq_nonneg ‖(A m * (A n)ᴴ) i j‖) hn
  · push Not at e
    rw [sum_congr rfl (fun m hm => sum_eq_single_of_mem m hm (fun n hn hne =>
      e m hm n hn (Ne.symm hne)))]
    exact le_add_of_nonneg_right (by positivity)

omit h hs ht hc in
private lemma cyclic (s : Finset ℕ) (A : ℕ → Mat (Fin (d R L))) :
    (∑ m ∈ s, ∑ n ∈ s, Moment.hs (A m * (A n)ᴴ)) =
      Moment.hs (∑ n ∈ s, (A n)ᴴ * A n) := by
  apply Complex.ofReal_injective
  rw [← trace_hs, conjTranspose_sum, Finset.sum_mul]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Finset.mul_sum,trace_sum,
    mixed,Complex.ofReal_sum]

omit h hs ht hc in
private lemma cross (F : ℕ → ℕ → Fin (d R L) → Fin (d R L) → ℝ) :
    ∑ m ∈ s, ∑ n ∈ s, ∑ i, ∑ j, F m n i j = ∑ i, ∑ j, ∑ m ∈ s, ∑ n ∈ s, F m n i j := by
  rw [← sum_product', ← Fintype.sum_prod_type']
  simp_rw [← Fintype.sum_prod_type']
  rw [sum_comm]
  simp_rw [sum_product]

private lemma pairing :
    let X := ∑ n ∈ s, A n
    Moment.hs (X*Xᴴ) ≤ Moment.hs (∑ n ∈ s, A n * (A n)ᴴ) +
      Moment.hs (∑ n ∈ s, (A n)ᴴ * A n) := by
  dsimp
  rw [← cyclic]
  unfold Moment.hs
  rw [cross, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => h.entry hs ht hc i j

end Scale

section

variable {s : Finset ℕ} {A : ℕ → Mat (Fin (d R L))} {K : ℝ}
    {a b : ℕ → Fin (d R L) → ℝ}

/-- Second moment upper bound by row squares. -/
public lemma Scale.second (h : Scale R L)
    (ha : ∀ i, ∑ n ∈ s, a n i ≤ K) (hap : ∀ n ∈ s, ∀ i, 0 ≤ a n i)
    (hb : ∀ n ∈ s, ∀ i j, ‖A n i j‖^2 ≤ a n i * wave R L t n i j) :
    ∑ n ∈ s, hs (A n) ≤ d R L * (K * P) := by
  have hP := P_pos
  unfold hs
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => K * P) fun i _ => ?_) (by simp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) hP.le)
  rw [sum_mul]
  refine sum_le_sum fun n hn =>
    le_trans ?_ (mul_le_mul_of_nonneg_left (h.row t n i) (hap n hn i))
  rw [mul_sum]
  exact sum_le_sum fun j _ => hb n hn i j

/-- Bound a paired Gram energy, by rows. -/
private lemma gram (f : ℕ → Fin (d R L) → Fin (d R L) → ℝ)
    (fp : ∀ n i j, 0 ≤ f n i j) (fr : ∀ n i, ∑ j, f n i j ≤ P)
    (fc : ∀ n j, ∑ i, f n i j ≤ P)
    (hk : 0 ≤ K)
    (ha : ∀ i, ∑ n ∈ s, a n i ^ 2 ≤ K)
    (bd : ∀ n ∈ s, ∀ i j, ‖A n i j‖ ≤ a n i * f n i j) :
    hs (∑ n ∈ s, A n * (A n)ᴴ) ≤ d R L * (K^2 * P^4) := by
  have hP := P_pos
  let g n i j := ∑ k, f n i k * f n j k
  have gp n i j : 0 ≤ g n i j :=
    sum_nonneg fun _ _ => mul_nonneg (fp ..) (fp ..)
  have gr n i : ∑ j, g n i j ≤ P^2 := by
    unfold g
    rw [sum_comm,sq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (fr n i) hP.le)
    rw [sum_mul]
    simp_rw [← mul_sum]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (fc ..) (fp ..)
  have gr2 n i : ∑ j, g n i j ^ 2 ≤ P^4 := by
    rw [show P^4 = P^2 * P^2 by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (gr n i) (sq_nonneg _))
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      ((single_le_sum (fun j _ => gp n i j) (mem_univ j)).trans (gr n i)) (gp ..)
  have entry i j :
      ‖(∑ n ∈ s, A n * (A n)ᴴ) i j‖^2 ≤
        (∑ n ∈ s, (a n i * g n i j)^2) * K := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha j) (by positivity))
    refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq s (fun n => a n i * g n i j) (fun n => a n j))
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [Matrix.sum_apply]
    refine (norm_sum_le ..).trans (sum_le_sum fun n hn => ?_)
    rw [Matrix.mul_apply]
    unfold g
    rw [mul_sum,sum_mul]
    refine (norm_sum_le ..).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, conjTranspose_apply, norm_star]
    refine le_trans (mul_le_mul (bd n hn i k) (bd n hn j k) (norm_nonneg _)
      ((norm_nonneg _).trans (bd n hn i k))) ?_
    exact le_of_eq (by ring)
  unfold hs
  refine le_trans (sum_le_sum (g := fun _ => K^2 * P^4) fun i _ => ?_) (by simp)
  refine (sum_le_sum fun j _ => entry i j).trans ?_
  rw [← sum_mul,sum_comm, show K^2 * P^4 = K * P^4 * K by ring]
  apply mul_le_mul_of_nonneg_right _ hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) (by positivity))
  rw [sum_mul]
  simp_rw [mul_pow,← mul_sum]
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (gr2 n i) (sq_nonneg _)

public lemma Scale.fourth (h : Scale R L)
    (sub : s ⊆ terms L) (ht : Trimmed t s A)
    (hc : Set.Pairwise (s : Set ℕ) Nat.Coprime)
    (hk : 0 ≤ K)
    (ra : ∀ i, ∑ n ∈ s, a n i ^ 2 ≤ K)
    (rb : ∀ n ∈ s, ∀ i j, ‖A n i j‖ ≤ a n i * wave R L t n i j)
    (ca : ∀ j, ∑ n ∈ s, b n j ^ 2 ≤ K)
    (cb : ∀ n ∈ s, ∀ i j, ‖A n i j‖ ≤ b n j * wave R L t n i j) :
    let X := ∑ n ∈ s, A n
    hs (X*Xᴴ) ≤ 2 * (d R L * (K^2 * P^4)) := by
  refine (h.pairing sub ht hc).trans ?_
  rw [two_mul]
  refine add_le_add (gram (wave R L t) (fun _ _ _ => phi_nonneg _) (h.row t) (h.col t)
    hk ra rb) ?_
  simpa only [conjTranspose_conjTranspose] using gram (A := fun n => (A n)ᴴ)
    (fun n i j => wave R L t n j i) (fun _ _ _ => phi_nonneg _) (h.col t) (h.row t)
    hk ca (fun n hn i j => by rw [conjTranspose_apply,norm_star]; exact cb n hn j i)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment
