module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.ArtinTest

/-! # Matching the wild exponent to a testable Artin representation -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Wild

open Common Hodge Filter

variable {p q : Nat.Primes} (σ : ℂ →+* Cp p)

lemma norm_p_lt_one (p : Nat.Primes) : ‖(p.val : Cp p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap, norm_one,mul_one,
    Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)

structure Agree (x y : ℂ) : Prop where
  left : ‖σ x‖ ≤ 1
  close : ‖σ x - σ y‖ ≤ ‖(p.val : Cp p)‖

namespace Agree

open IsUltrametricDist

lemma int (n : ℤ) : Agree σ n n := ⟨by rw [map_intCast]; exact norm_intCast_le_one .., by simp⟩
lemma nat (n : ℕ) : Agree σ n n := by simpa using int σ n
lemma zero : Agree σ 0 0 := by simpa using nat σ 0
lemma one : Agree σ 1 1 := by simpa using nat σ 1


lemma of_mod {m n : ℤ} (h : (m:ZMod p) = n) : Agree σ m n := by
  refine ⟨(int σ m).left,?_⟩
  obtain ⟨k,e⟩ : (p.val:ℤ) ∣ m-n := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [h])
  rw [map_intCast,map_intCast, ← Int.cast_sub,e,Int.cast_mul,Int.cast_natCast,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one _ _)

variable {σ} {x y z w : ℂ}

lemma right (h : Agree σ x y) : ‖σ y‖ ≤ 1 := by
  rw [show σ y = σ x + -(σ x - σ y) by ring]
  exact (norm_add_le_max ..).trans (max_le h.left (by
    rw [norm_neg]; exact h.close.trans (norm_p_lt_one p).le))

lemma add (h : Agree σ x y) (g : Agree σ z w) : Agree σ (x+z) (y+w) :=
  ⟨by
    rw [map_add]; exact (norm_add_le_max ..).trans (max_le h.left g.left),
   by
    rw [map_add,map_add,add_sub_add_comm]
    exact (norm_add_le_max ..).trans (max_le h.close g.close)⟩

lemma neg (h : Agree σ x y) : Agree σ (-x) (-y) :=
  ⟨by rw [map_neg,norm_neg]; exact h.left, by
    rw [map_neg,map_neg,neg_sub_neg,norm_sub_rev]; exact h.close⟩

lemma sub (h : Agree σ x y) (g : Agree σ z w) : Agree σ (x-z) (y-w) := by
  simpa [sub_eq_add_neg] using h.add g.neg


lemma mul (h : Agree σ x y) (g : Agree σ z w) : Agree σ (x*z) (y*w) := by
  constructor
  · rw [map_mul,norm_mul]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) h.left) g.left
  rw [map_mul,map_mul,show σ x * σ z - σ y * σ w =
    σ x * (σ z - σ w) + (σ x - σ y) * σ w by ring]
  apply (norm_add_le_max ..).trans
  rw [norm_mul,norm_mul]
  exact max_le ((mul_le_of_le_one_left (norm_nonneg _) h.left).trans g.close)
    ((mul_le_of_le_one_right (norm_nonneg _) g.right).trans h.close)

lemma sum {ι : Type*} (s : Finset ι) {x y : ι → ℂ} (h : ∀ i, Agree σ (x i) (y i)) :
    Agree σ (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero σ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _).add ih

lemma voter {x y b : ℕ → ℂ} (h : ∀ n, Agree σ (x n) (y n))
    (hb : ∀ n, Agree σ (if n = 0 then 1 else 0) (b n)) (n : ℕ) :
    Agree σ (x n) (∑ z ∈ Finset.antidiagonal n, y z.1 * b z.2) := by
  convert sum (Finset.antidiagonal n) (fun z => (h z.1).mul (hb z.2)) using 1
  rw [Finset.sum_eq_single (n,0)]
  · simp
  · rintro ⟨i,j⟩ he hn
    have : j ≠ 0 := by rintro rfl; simp at he; exact hn (by simp [he])
    simp [this]
  · simp

end Agree


open UpperHalfPlane CongruenceSubgroup

def Aux (p : Nat.Primes) : Prop :=
  ∃ (k : ℕ) (g : ℍ → ℂ) (b : ℕ → ℤ), IsForm (Gamma (p.val^k)) 1 g ∧
    QSeries 1 g (fun n => (b n : ℂ)) ∧
    ∀ n, (b n : ZMod p) = if n = 0 then 1 else 0

lemma Sound.compare_one (hq : p ≠ q) (aux : Aux p)
    {a b : ℕ → ℂ} {e d : ℕ}
    (ha : Sound q e 2 a) (hb : Sound q d 1 b) (h1 : a 1 = 1)
    (h : ∀ n, Agree σ (a n) (b n)) :
    max 2 e = max 2 d := by
  obtain ⟨k,g,c,hg,hc,eq⟩ := aux
  have t : (p.val^k).factorization q ≤ 2 := by
    have hp : q.val ≠ p.val := fun e => hq (Subtype.ext e.symm)
    simp [Nat.factorization_pow,p.prop.factorization,hp]
  refine Sound.compare hq σ ha (hb.raise hg (pow_ne_zero _ p.prop.ne_zero) t hc)
    (by simp [h1]) (norm_p_lt_one p) (fun n => ?_)
  have he m : Agree σ (if m = 0 then 1 else 0) (c m) := by
    simpa using Agree.of_mod σ (m:=if m = 0 then 1 else 0) (n:=c m) (by simp [eq])
  rw [map_sub]; exact (Agree.voter h he n).close


private lemma choose_D (q r : Nat.Primes)
    {P : Nat.Primes → Prop} (h : ∀ᶠ l in cofinite, P l) :
    ∃ D : ℕ, D ≠ 0 ∧ r.val ∣ D ∧ D.factorization q ≤ 1 ∧
      ∀ l : Nat.Primes, l.val.Coprime D → P l := by
  let s := insert q (insert r (eventually_cofinite.mp h).toFinset)
  have nz : ∀ l ∈ s, l.val ≠ 0 := fun l _ => l.prop.ne_zero
  refine ⟨∏ l ∈ s, l.val, Finset.prod_ne_zero_iff.mpr nz,
    Finset.dvd_prod_of_mem _ (by simp [s]), ?_, ?_⟩
  · rw [Nat.factorization_prod_apply nz,Finset.sum_eq_single q]
    · simp [q.prop.factorization]
    · intro l _ h
      have : q.val ≠ l.val := fun e => h (Subtype.ext e.symm)
      simp [l.prop.factorization,this]
    · simp [s]
  · intro l hl
    by_contra he
    exact l.prop.coprime_iff_not_dvd.mp hl
      (Finset.dvd_prod_of_mem _ (show l ∈ s by simp [s,he]))

open Common.ArtinRep

variable {A : ArtinRep ℚ} {N M : ℕ} [NeZero N] [NeZero M]
variable {f : ℍ → ℂ} {a : ℕ → ℂ}

theorem comparison (hq : p ≠ q) (aux : Aux p) (t : Nat.Primes → ℤ)
    (hf : Prepared q N M 2 f) (ha : QSeries 1 f a) (h1 : a 1 = 1)
    (hrec : ∀ᶠ l : Nat.Primes in cofinite, ∀ n : ℕ,
      a (l*n) = t l * a n - (if l.val ∣ n then l.val * a (n/l) else 0))

    (ht : Testable A q)
    (hc : ∀ᶠ l : Nat.Primes in cofinite,
      Agree σ (t l) (A.character (Frob l)) ∧
      Agree σ l.val (LinearMap.det (A.ρ (Frob l)))) :
    max 2 (N.factorization q) = max 2 (A.N.factorization q) := by
  obtain ⟨r,hr⟩ := ht.sound
  obtain ⟨D,d,rd,qd,g⟩ := choose_D q r ((almost_not_dvd A.N_pos).and (hrec.and hc))
  classical
  have : NeZero D := ⟨d⟩
  have sound : Sound q (N.factorization q) 2 (dep D a) := by
    convert hf.modify ha qd (fun x => if IsUnit x then 1 else 0) using 1
    funext n
    simp [dep,ZMod.isUnit_iff_coprime]
  apply Sound.compare_one σ hq aux sound (hr D d rd qd) (by simp [dep,h1])
  suffices ∀ n : ℕ, n.Coprime D → Agree σ (a n) (A.a n) by
    intro n
    unfold dep
    split
    · apply this; assumption
    · exact Agree.zero _
  apply prime_induction
  · intro h
    exact (r.prop.not_dvd_one ((Nat.coprime_zero_left D).mp h ▸ rd)).elim
  · intro _
    rw [h1,a_one]
    exact Agree.one _
  · intro l n i j h
    obtain ⟨hl,hn⟩ := Nat.coprime_mul_iff_left.mp h
    obtain ⟨u,e,c,t⟩ := g l hl
    rw [e,A.a_rec,A.τ_unram _ u,A.δ_unram _ ht.dim u]
    refine (c.mul (i hn)).sub ?_
    split
    · next h => exact t.mul (j (hn.of_dvd_left (Nat.div_dvd_of_dvd h)))
    · rw [mul_zero]
      exact Agree.zero _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Wild
