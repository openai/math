module

public import OAI.NumberTheory.EllipticRank.Shield.Stencil

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

/-- A monotone, 1-Lipschitz target depth as a function of deck index. -/
structure Profile (m : ℕˢ) where
  target : Line (fixed ℕ)
  bound (i) : target i ≤ m
  slope (i j) : target i ≤ target j + (i - j)

namespace Profile
variable {m : ℕˢ}

private lemma squeeze_std {L : Type} [Finite L] (m : ℕ) (index lo hi : L → ℕ)
    (slope : ∀ i j, lo i ≤ hi j + (index i - index j))
    (bound : ∀ i, lo i ≤ m) :
    ∃ p : ℕ → ℕ, (∀ k, p k ≤ m) ∧ (∀ i j, p i ≤ p j + (i-j)) ∧
      ∀ i, lo i ≤ p (index i) ∧ p (index i) ≤ hi i := by
  let := Fintype.ofFinite L
  let p (k : ℕ) := Finset.univ.sup fun i => lo i - (index i - k)
  have le (k : ℕ) (i) : lo i - (index i - k) ≤ p k :=
    Finset.le_sup (f := fun i => lo i - (index i - k)) (Finset.mem_univ _)
  refine ⟨p,fun k => Finset.sup_le (fun i _ => by have := bound i; omega),
    fun i j => Finset.sup_le (fun l _ => by have := le j l; omega),
    fun i => ⟨by simpa using le (index i) i,
      Finset.sup_le (fun j _ => by have := slope j i; omega)⟩⟩

lemma squeeze {L : NSA.Obj.{0}} [HFinite L] (index lo hi : Line L)
    (slope : ∀ i j, lo i ≤ hi j + (index i - index j))
    (bound : ∀ i, lo i ≤ m) :
    ∃ p : Profile m, ∀ i, lo i ≤ p.target (index i) ∧ p.target (index i) ≤ hi i := by
  obtain ⟨p,b,s,h⟩ : ∃ p : Line (fixed ℕ), (∀ k, p k ≤ m) ∧
      (∀ i j, p i ≤ p j + (i-j)) ∧ ∀ i, lo i ≤ p (index i) ∧ p (index i) ≤ hi i := by
    have fin := (inferInstance : HFinite L)
    standardize with fin slope bound
    let := fin
    exact squeeze_std _ _ _ _ slope bound
  exact ⟨⟨p,b,s⟩,h⟩

variable (p : Profile m)

lemma mono : ∀ i j, i ≤ j → p.target i ≤ p.target j := by
  have h := p.slope
  standardize with h
  intro i j _
  have := h i j
  omega

@[internal] def lowTime (m n : ℕˢ) : Line (fixed ℕ) :=
  ★(fun i => (i*(m+1) + n-1)/n)

@[internal] def highTime (m n : ℕˢ) : Line (fixed ℕ) :=
  ★(fun i => ((i+1)*(m+1)-1)/n)

variable {n : ℕˢ} (hn : 0 < n)

@[internal] def bucket (n : ℕˢ) : Line (fixed ℕ) :=
  ★[t := p.target](fun i => t i * n / (m+1))

def low (hn : 0 < n) : Stencil where
  n := n
  bucket := p.bucket n
  time := lowTime m n
  bucket_mono := by
    intro i j e
    have h := p.mono _ _ e
    standardize with h; beta_reduce; gcongr
  time_mono := by intro i j e; standardize with e; beta_reduce; gcongr
  bound i := by
    have h := p.bound i
    standardize with h hn
    rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm n]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hn

def high (hn : 0 < n) : Stencil :=
  { p.low hn with
    time := highTime m n
    time_mono := by intro i j e; standardize with e; beta_reduce; gcongr }

lemma below (i) : (p.low hn).depth i ≤ p.target i := by
  change lowTime m n (p.bucket n i) ≤ p.target i
  have aux (k m n : ℕ) (h : 0 < n) : (k*n/(m+1)*(m+1) + n-1)/n ≤ k := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h, Nat.succ_mul]
    have := Nat.div_mul_le_self (k*n) (m+1)
    omega
  standardize with hn
  exact aux _ _ _ hn

lemma above (i) : p.target i ≤ (p.high hn).depth i := by
  change p.target i ≤ highTime m n (p.bucket n i)
  have aux (k m n : ℕ) (h : 0 < n) : k ≤ ((k*n/(m+1)+1)*(m+1)-1)/n := by
    rw [Nat.le_div_iff_mul_le h]
    have := (Nat.div_lt_iff_lt_mul (show 0 < m+1 by omega)).mp
      (Nat.lt_succ_self (k*n/(m+1)))
    rw [Nat.succ_eq_add_one] at this
    omega
  standardize with hn
  exact aux _ _ _ hn

lemma cross (i j) :
    (p.low hn).depth i ≤ (p.high hn).depth j + (i-j) :=
  (p.below hn i).trans ((p.slope i j).trans
    (by have h := p.above hn j; standardize with h; omega))

lemma width (i : HFin n) :
    ((p.high hn).atTime i : ℝˢ) ≤ ((p.low hn).atTime i : ℝˢ) + ((m : ℝˢ)+1) / n := by
  change (highTime m n (hval i) : ℝˢ) ≤ (lowTime m n (hval i) : ℝˢ) + _
  standardize with hn
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity), sub_mul, sub_le_iff_le_add']
  beta_reduce
  norm_cast
  have := Nat.div_mul_le_self ((i.val+1)*(m+1)-1) n
  have := (Nat.div_lt_iff_lt_mul hn).mp
    (Nat.lt_succ_self ((i.val*(m+1) + n-1)/n))
  rw [Nat.succ_mul] at this
  have := Nat.succ_mul i.val (m+1)
  rw [Nat.succ_eq_add_one] at this
  omega
