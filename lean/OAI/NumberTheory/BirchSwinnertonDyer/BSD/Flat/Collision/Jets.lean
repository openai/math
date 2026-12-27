module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

namespace Collision
open Finset Polynomial

/-!
Coefficient tools. We use polynomials in z with coefficients in integral
power series in the jet variables.
-/

abbrev Jet (ι : Type*) := MvPowerSeries ι ℤ
abbrev Poly (ι : Type*) := Polynomial (Jet ι)
abbrev Expn (ι : Type*) := ι →₀ ℕ

section Gap
variable {R : Type*} [CommRing R]

def readout (w : ℕ → ℤ) : R[X] →+ R where
  toFun P := P.sum fun j c => w j • c
  map_zero' := by simp
  map_add' _ _ := sum_add_index _ _ _ (fun _ => smul_zero _) (fun _ => smul_add _)

lemma readout_monomial (w : ℕ → ℤ) (i : ℕ) (c : R) :
    readout w (monomial i c) = w i • c :=
  sum_monomial_index _ _ (smul_zero _)

lemma readout_shift (w : ℕ → ℤ) (P : R[X]) (j : ℕ) (c : R) :
    readout w (P * monomial j c) = readout (fun i => w (i+j)) P * c := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]
  | monomial i b => rw [monomial_mul_monomial, readout_monomial, readout_monomial, smul_mul_assoc]

private def bin (a : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | d+1, j => ∑ i ∈ range j, bin a d i - ∑ i ∈ range a, bin a d i

private lemma bin_diff (a d j : ℕ) :
    bin a (d+1) (j+1) - bin a (d+1) j = bin a d j := by
  rw [bin,bin,sum_range_succ]
  omega

private lemma bin_gap (a d j : ℕ) (hj : a ≤ j) (hj' : j < a+d) :
    bin a d j = 0 := by
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    induction j, hj using Nat.le_induction with
    | base => rw [bin, sub_self]
    | succ j haj ij =>
      have t := bin_diff a d j
      rw [ij (by omega), ih _ haj (by omega)] at t
      simpa using t

private lemma bin_succ (a d : ℕ) (P : R[X]) :
    readout (bin a (d+1)) ((X-1)*P) = readout (bin a d) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add]
  | monomial i c =>
    rw [sub_mul, mul_comm X, monomial_mul_X, one_mul, map_sub, readout_monomial,
      readout_monomial, readout_monomial, ← sub_smul, bin_diff]

private lemma bin_hit (a d : ℕ) (P : R[X]) :
    readout (bin a d) ((X-1)^d*P) = P.eval 1 := by
  induction d with
  | zero =>
    rw [pow_zero, one_mul]
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, hp, hq, eval_add]
    | monomial i c => rw [eval_monomial, readout_monomial, bin, one_smul, one_pow, mul_one]
  | succ d ih => rw [pow_succ', mul_assoc, bin_succ, ih]

/-- Collision of order d. We divide by `(X-1)^d` and evaluate at one.
Coefficients at low output powers could be computed by expansion at
zero, at high output powers by expansion at infinity, leaving a
gap of d consecutive powers of X that can be discarded. Concretely,
the evaluation is the readout with weights a shifted integer binomial
of degree d. -/
lemma gap_exists (b : ℤ) (d : ℕ) :
    ∃ u v : ℕ → ℤ,
      (∀ j, u j ≠ 0 → (j : ℤ) ≤ b) ∧
      (∀ j, v j ≠ 0 → b + d < (j : ℤ)) ∧
      ∀ P : R[X],
        readout u ((X-1)^d*P) + readout v ((X-1)^d*P) = P.eval 1 := by
  let a := (b+1).toNat
  let u (j : ℕ) := if j < a then bin a d j else 0
  let v (j : ℕ) := if j < a then 0 else bin a d j
  refine ⟨u,v,?_,?_,?_⟩
  · intro j h
    by_contra! hj
    exact h (_root_.ite_eq_right (by dsimp [a]; omega))
  · intro j h
    by_contra! hj
    apply h
    dsimp [v]
    split
    · rfl
    · exact bin_gap _ _ _ (by omega) (by dsimp [a]; omega)
  · intro P
    rw [← bin_hit a d P]
    generalize (X-1)^d*P = Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, add_add_add_comm, hp, hq]
    | monomial i c =>
      rw [readout_monomial, readout_monomial, readout_monomial, ← add_smul]
      congr 1
      dsimp [u,v]; split <;> simp
end Gap

variable {ι : Type*}

abbrev cf (n : Expn ι) : Jet ι →ₗ[ℤ] ℤ := MvPowerSeries.coeff n
abbrev varJet (i : ι) : Jet ι := MvPowerSeries.X i
abbrev eVar (i : ι) : Expn ι := Finsupp.single i 1
abbrev wt (w : ι → ℤ) : Expn ι →+ ℤ := Finsupp.weight w

@[simp] lemma wt_eVar (w : ι → ℤ) (i : ι) : wt w (eVar i) = w i := by
  simp [wt,eVar,Finsupp.weight_single]

lemma cf_one [DecidableEq ι] (n : Expn ι) :
    cf n 1 = if n = 0 then 1 else 0 := MvPowerSeries.coeff_one n

lemma cf_varJet [DecidableEq ι] (n : Expn ι) (i : ι) :
    cf n (varJet i) = if n = eVar i then 1 else 0 := MvPowerSeries.coeff_X n i

lemma cf_mul [DecidableEq ι] (n : Expn ι) (x y : Jet ι) :
    cf n (x*y) = ∑ p ∈ antidiagonal n, cf p.1 x * cf p.2 y := MvPowerSeries.coeff_mul ..

/-- Data tracking a support half-space and the allowed variables. -/
structure Grade (ι : Type*) where
  zone : Set ι
  w : ι → ℤ
  slope : ℤ

def Uses (g : Grade ι) (n : Expn ι) : Prop := ∀ i ∉ g.zone, n i = 0

/-- All terms use the allowed variables only and have weight at least d. -/
def Bound (g : Grade ι) (d : ℤ) (P : Poly ι) : Prop :=
  ∀ j n, cf n (P.coeff j) ≠ 0 → Uses g n ∧ d ≤ wt g.w n + g.slope * j

variable {g g' : Grade ι}

lemma Uses.zero : Uses g 0 := fun _ _ => rfl

lemma Uses.eVar {i : ι} (hi : i ∈ g.zone) : Uses g (eVar i) := by
  classical
  intro j hj
  have h : i ≠ j := by rintro rfl; contradiction
  simp [Collision.eVar, h]

lemma Uses.add {m n : Expn ι} (hm : Uses g m) (hn : Uses g n) :
    Uses g (m+n) :=
  fun i h => by simp [hm i h, hn i h]

namespace Bound
variable {P Q : Poly ι} {c d : ℤ}

lemma mono (hp : Bound g d P) (h : c ≤ d) : Bound g c P :=
  fun j n hj => ⟨(hp j n hj).1, h.trans (hp j n hj).2⟩

lemma zero : Bound g d 0 := by intro j n; simp

lemma of_C {s : Jet ι} :
    Bound g d (C s) ↔ ∀ n, cf n s ≠ 0 → Uses g n ∧ d ≤ wt g.w n := by
  refine ⟨fun h n => by simpa using h 0 n, ?_⟩
  intro h j n
  cases j
  · simpa using h n
  · simp

lemma one : Bound g 0 1 := by
  classical
  rw [← map_one C, of_C]
  intro n hn
  have : n = 0 := by simpa [cf_one] using hn
  subst n
  exact ⟨Uses.zero, by simp⟩

lemma varJet {i : ι} (hi : i ∈ g.zone) :
    Bound g (g.w i) (C (varJet i)) := by
  classical
  rw [of_C]
  intro n hn
  have : n = eVar i := by simpa [cf_varJet] using hn
  subst n
  exact ⟨Uses.eVar hi, by simp⟩

lemma X : Bound g g.slope X := by
  classical
  intro j n
  rw [coeff_X]
  split
  · subst j
    intro hn
    have : n = 0 := by simpa [cf_one] using hn
    subst n
    exact ⟨Uses.zero, by simp⟩
  · simp

lemma neg (hp : Bound g d P) : Bound g d (-P) := fun j n h =>
  hp j n (by simpa using h)

lemma add (hp : Bound g d P) (hq : Bound g d Q) : Bound g d (P+Q) := by
  intro j n h
  rw [coeff_add, map_add] at h
  by_cases h' : cf n (P.coeff j) = 0
  · exact hq j n (by simpa [h'] using h)
  · exact hp j n h'

lemma sub (hp : Bound g d P) (hq : Bound g d Q) : Bound g d (P-Q) :=
  sub_eq_add_neg P Q ▸ hp.add hq.neg

lemma sum {α : Type*} {s : Finset α} {f : α → Poly ι} (h : ∀ i ∈ s, Bound g d (f i)) :
    Bound g d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (by simp)).add (ih fun _ hj => h _ (mem_insert_of_mem hj))

lemma mul (hp : Bound g c P) (hq : Bound g d Q) : Bound g (c+d) (P*Q) := by
  classical
  intro j n h
  rw [coeff_mul, map_sum] at h
  obtain ⟨⟨i,k⟩,hik,h⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [cf_mul] at h
  obtain ⟨⟨s,t⟩,hst,h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hs,hs'⟩ := hp i s (left_ne_zero_of_mul h)
  obtain ⟨ht,ht'⟩ := hq k t (right_ne_zero_of_mul h)
  have : i+k = j := mem_antidiagonal.mp hik
  have : s+t = n := mem_antidiagonal.mp hst
  subst j n
  refine ⟨hs.add ht, ?_⟩
  rw [map_add, Nat.cast_add, mul_add]
  omega

lemma mul0 (hp : Bound g 0 P) (hq : Bound g 0 Q) : Bound g 0 (P*Q) := hp.mul hq

lemma pow (hp : Bound g d P) (n : ℕ) : Bound g (n*d) (P^n) := by
  induction n with
  | zero => simpa using (one (g := g))
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hp

lemma pow0 (hp : Bound g 0 P) (n : ℕ) : Bound g 0 (P^n) := by simpa using hp.pow n

lemma prod {α : Type*} {s : Finset α} {f : α → Poly ι} {d : α → ℤ}
    (h : ∀ i ∈ s, Bound g (d i) (f i)) :
    Bound g (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty]; exact one
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (h i (by simp)).mul (ih fun _ hj => h _ (mem_insert_of_mem hj))

lemma prod_const {α : Type*} {s : Finset α} {f : α → Poly ι}
    (h : ∀ i ∈ s, Bound g d (f i)) :
    Bound g (s.card * d) (∏ i ∈ s, f i) := by simpa using prod h

lemma prod0 {α : Type*} {s : Finset α} {f : α → Poly ι}
    (h : ∀ i ∈ s, Bound g 0 (f i)) :
    Bound g 0 (∏ i ∈ s, f i) := by simpa using prod h

lemma invOfUnit {s : Jet ι} (h : Bound g 0 (C s)) (u : ℤˣ) :
    Bound g 0 (C (MvPowerSeries.invOfUnit s u)) := by
  classical
  rw [of_C] at h ⊢
  intro n
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    intro hn
    change MvPowerSeries.coeff n (MvPowerSeries.invOfUnit s u) ≠ 0 at hn
    rw [MvPowerSeries.coeff_invOfUnit] at hn
    split at hn
    · subst n
      exact ⟨Uses.zero, by simp⟩
    obtain ⟨⟨a,b⟩,hab,h'⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
    split at h'
    case isFalse => contradiction
    rename_i hb
    obtain ⟨ha,ha'⟩ := h a (left_ne_zero_of_mul h')
    obtain ⟨hu,hb'⟩ := ih b hb (right_ne_zero_of_mul h')
    have : a+b = n := mem_antidiagonal.mp hab
    subst n
    rw [map_add]
    exact ⟨ha.add hu, add_nonneg ha' hb'⟩

lemma readout_ne (hp : Bound g d P) {w : ℕ → ℤ} {n : Expn ι}
    (h : cf n (readout w P) ≠ 0) :
    Uses g n ∧ ∃ i : ℕ, w i ≠ 0 ∧ d ≤ wt g.w n + g.slope * i := by
  change cf n (P.sum _) ≠ 0 at h
  rw [Polynomial.sum_def, map_sum] at h
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [map_smul, smul_eq_mul] at hi
  obtain ⟨h,h'⟩ := hp i n (right_ne_zero_of_mul hi)
  exact ⟨h,i,left_ne_zero_of_mul hi,h'⟩
end Bound

lemma cf_mul_sep (hz : Disjoint g.zone g'.zone)
    {u v : Expn ι} (hu : Uses g u) (hv : Uses g' v)
    {x y : Jet ι} (hx : ∀ n, cf n x ≠ 0 → Uses g n)
    (hy : ∀ n, cf n y ≠ 0 → Uses g' n) :
    cf (u+v) (x*y) = cf u x * cf v y := by
  classical
  rw [cf_mul, sum_eq_single (u,v)]
  · rintro ⟨a,b⟩ hab hne
    have h : a+b = u+v := mem_antidiagonal.mp hab
    by_contra! hn
    have ha := hx a (left_ne_zero_of_mul hn)
    have hb := hy b (right_ne_zero_of_mul hn)
    have hau : a = u := by
      ext i
      by_cases hi : i ∈ g.zone
      · have hi' : i ∉ g'.zone := Set.disjoint_left.mp hz hi
        simpa [hv i hi', hb i hi'] using congrArg (fun n : Expn ι => n i) h
      · rw [ha i hi, hu i hi]
    subst a
    exact hne (by rw [add_left_cancel h])
  · simp

/-- Factoring the readout of a product in separate variables. The two
polynomials share only z; when the second factor is z-degree bounded at
the requested jet, we lose at most the number of z coefficients. -/
lemma readout_mul_sep (w : ℕ → ℤ) (hz : Disjoint g.zone g'.zone)
    {c : ℤ} {P Q : Poly ι} (hp : Bound g c P) (hq : Bound g' 0 Q)
    {u v : Expn ι} (hu : Uses g u) (hv : Uses g' v)
    (slope : g'.slope = -1) {e : ℕ} (he : wt g'.w v ≤ e) :
    cf (u+v) (readout w (P*Q)) =
      ∑ j : Fin (e+1), cf u (readout (fun i => w (i+j.val)) P) * cf v (Q.coeff j) := by
  let f (j : ℕ) := cf u (readout (fun i => w (i+j)) P) * cf v (Q.coeff j)
  calc
    _ = ∑ j ∈ Q.support, f j := by
      conv_lhs => rw [← Q.sum_monomial_eq, Polynomial.sum_def, mul_sum, map_sum, map_sum]
      apply sum_congr rfl
      intro j _
      rw [readout_shift]
      exact cf_mul_sep hz hu hv (fun _ h => (hp.readout_ne h).1) (fun _ h => (hq _ _ h).1)
    _ = ∑ j ∈ range (e+1), f j := by
      refine sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
      · intro j _ hj
        rw [mem_range] at hj
        have : cf v (Q.coeff j) = 0 := by
          by_contra! h
          have t := (hq _ _ h).2
          rw [slope, neg_one_mul] at t
          omega
        simp [f,this]
      · intro j _ hj
        rw [Polynomial.mem_support_iff, not_not] at hj
        simp [f,hj]
    _ = _ := (Fin.sum_univ_eq_sum_range f _).symm

/-- Unique initial (lowest weight) monomial with coefficient one. -/
structure Initial (w : ι → ℤ) (x : Jet ι) (u : Expn ι) : Prop where
  coeff : cf u x = 1
  least : ∀ n, cf n x ≠ 0 → n ≠ u → wt w u < wt w n

namespace Initial
variable {w : ι → ℤ} {x y : Jet ι} {u v : Expn ι}

lemma unique (hx : Initial w x u) {n} (hne : cf n x ≠ 0) (hw : wt w n ≤ wt w u) :
    n = u := by_contra fun h => (hx.least _ hne h).not_ge hw

lemma lower (hx : Initial w x u) {n} (hne : cf n x ≠ 0) : wt w u ≤ wt w n := by
  by_cases h : n = u
  · rw [h]
  · exact (hx.least _ hne h).le

lemma one : Initial w 1 0 := by
  classical
  exact ⟨by simp [cf_one], fun n hn h => by simp [cf_one,h] at hn⟩

lemma varJet (i : ι) : Initial w (varJet i) (eVar i) := by
  classical
  exact ⟨by simp, fun n hn h => by simp [cf_varJet,h] at hn⟩

lemma add (hx : Initial w x u) (hy : Initial w y v) (h : wt w u < wt w v) :
    Initial w (x+y) u where
  coeff := by
    have : cf u y = 0 := by_contra fun h' => h.not_ge (hy.lower h')
    rw [map_add, hx.coeff, this, add_zero]
  least n hn hne := by
    by_cases h' : cf n y = 0
    · exact hx.least _ (by simpa [h'] using hn) hne
    · exact h.trans_le (hy.lower h')

lemma mul (hx : Initial w x u) (hy : Initial w y v) :
    Initial w (x*y) (u+v) := by
  classical
  have H (a b : Expn ι) (hne : cf a x * cf b y ≠ 0) (hle : wt w (a+b) ≤ wt w (u+v)) :
      a = u ∧ b = v := by
    have h₁ := hx.lower (left_ne_zero_of_mul hne)
    have h₂ := hy.lower (right_ne_zero_of_mul hne)
    rw [map_add, map_add] at hle
    exact ⟨hx.unique (left_ne_zero_of_mul hne) (by omega),
      hy.unique (right_ne_zero_of_mul hne) (by omega)⟩
  constructor
  · rw [cf_mul, sum_eq_single (u,v)]
    · simp [hx.coeff, hy.coeff]
    · rintro ⟨a,b⟩ hab h
      have he : a+b = u+v := mem_antidiagonal.mp hab
      by_contra! hne
      obtain ⟨rfl,rfl⟩ := H a b hne (by rw [he])
      exact h rfl
    · simp
  · intro n hn h
    rw [cf_mul] at hn
    obtain ⟨⟨a,b⟩,hab,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
    have : a+b = n := mem_antidiagonal.mp hab
    subst n
    by_contra! hle
    obtain ⟨rfl,rfl⟩ := H a b hne hle
    exact h rfl

lemma prod {α : Type*} {s : Finset α} {f : α → Jet ι} {u : α → Expn ι}
    (h : ∀ i ∈ s, Initial w (f i) (u i)) :
    Initial w (∏ i ∈ s, f i) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty]; exact one
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (h i (by simp)).mul (ih fun _ hj => h _ (mem_insert_of_mem hj))
end Initial
end Collision
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
