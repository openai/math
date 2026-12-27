module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.PowerGate

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

variable {R : Type} [CommRing R] [Spectra R]

def FilterInk.by (g : FilterInk R) (m : ℕ) : FilterInk R where
  ink n := g (n*m)
  mix i j := by simpa only [add_mul] using g.mix (i*m) (j*m)
  all := by simpa using g.all
  lower h := g.lower (Nat.mul_le_mul_right _ h)

lemma FilterInk.mul_left (g : FilterInk R) {n x} (hx : g n x) (y) :
    g n (y*x) := by simpa using g.mix _ _ (g.all y) hx

lemma PrimeChoice.two {p} (hp : PrimeChoice p) : 2 ≤ (p:ℝ) := by
  exact_mod_cast hp.prime.two_le

lemma PrimeChoice.three {p} (hp : PrimeChoice p) : (p:ℝ) ≤ 3 := by
  rcases hp with rfl|rfl <;> norm_num

namespace PrefixGate

def combine {S : Type} [CommRing S] {p : ℕ} (π : S) (y : Fin p → S) :=
  ∑ i, π^i.val * y i

def Scalar (π : R) := ∀ I x, listen I (π*x) = π*listen I x

lemma Scalar.pow {π : R} (h : Scalar π) (n) : Scalar (π^n) := by
  induction n with
  | zero => simp [Scalar]
  | succ n ih =>
    intro I x
    rw [pow_succ,mul_assoc,ih,h,mul_assoc]

/-- An indexed property recovered at level d on each input from
level pd on the output, whenever the output is a single combining step. -/
def Recover (p : ℕ) (π : R) (L : ℕ → R → Prop) :=
  ∀ (h : ℝ), Fine h → ∀ (x y : Fin p → R), (∀ i, Power p h (x i) (y i)) →
    ∀ d, L (p*d) (combine π y) → ∀ i, L d (x i)

/-- Demand band at a node covering s inputs. -/
def band (N : ℝ) (s : ℕ) (I : Band) : Band :=
  if h : 1000 ≤ N ∧ 0 < s then
    have p : 0 < N := lt_of_lt_of_le (by norm_num) h.1
    have q : 0 < s - 1/N := by
      rw [sub_pos,div_lt_iff₀ p]
      exact lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) h.1)
        (le_mul_of_one_le_left p.le (by exact_mod_cast h.2))
    ⟨(s-1/N)*I.a,(s+1/N)*I.b,mul_pos q I.pos,
      (mul_lt_mul_of_pos_left I.lt q).trans (mul_lt_mul_of_pos_right
        (by linarith [one_div_pos.mpr p]) I.pos_b)⟩
  else I

variable {N : ℝ} {p s : ℕ}

lemma band_a (hn : 1000 ≤ N) (hs : 0 < s) (I) :
    (band N s I).a = (s-1/N)*I.a := by simp [band,hn,hs]

lemma band_b (hn : 1000 ≤ N) (hs : 0 < s) (I) :
    (band N s I).b = (s+1/N)*I.b := by simp [band,hn,hs]

structure Valid (p : ℕ) (N : ℝ) (π : R) {m : ℕ} (x : Fin m → R) (y : R) : Prop where
  tag : Scalar π → ∀ (g : FilterInk R) (I : Band),
    (∀ i, g 1 (listen (band N 1 I) (x i))) →
    g m (listen (band N m I) y)
  level (L) : Recover p π L →
    ∀ d, L (m*d) y → ∀ i, L d (x i)

variable {π : R}

lemma single (x : Fin 1 → R) : Valid p N π x (x 0) where
  tag _ _ _ h := h 0
  level _ _ d h i := by
    rw [Subsingleton.elim i 0]
    simpa using h

lemma spans (hn : 1000 ≤ N) (hs : 0 < s) (hp : PrimeChoice p)
    {h} (hf : Fine h) (hh : h*s ≤ (1/N)/10000)
    {I J} (hj : Band.sub J (band N (p*s) I)) :
    Spans p h J (band N s I) := by
  have m := Nat.mul_pos hp.prime.pos hs
  rw [Band.sub,band_a hn m,band_b hn m,Nat.cast_mul] at hj
  rw [Spans,band_a hn hs,band_b hn hs]
  have np : 0 < 1/N := one_div_pos.mpr (by linarith)
  have pp : 0 < (p:ℝ) := by linarith [hp.two]
  have l : 1/3 ≤ 1/(p:ℝ) := one_div_le_one_div_of_le pp hp.three
  have u : 1/(p:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp.two
  have a : (1/(p:ℝ)) * ((p:ℝ)*s) = s := by field_simp
  have b := mul_le_mul_of_nonneg_right u np.le
  have c := mul_le_mul hp.three hh (mul_nonneg hf.1.le (Nat.cast_nonneg _)) (by norm_num)
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hj.1 (by linarith [hf.2]))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ I.pos.le
    linarith only [np,a,b,c,mul_nonneg hf.1.le np.le]
  · apply le_trans (mul_le_mul_of_nonneg_left (J.lt.le.trans hj.2) (by linarith [hf.1]))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ I.pos_b.le
    linarith only [np,a,b,c,mul_le_mul_of_nonneg_right hf.2 np.le]

lemma step (hn : 1000 ≤ N) (hs : 0 < s) (hp : PrimeChoice p)
    {h} (hf : Fine h) (hh : h*s ≤ (1/N)/10000)
    {x : Fin (p*s) → R} {a b : Fin p → R}
    (v : ∀ i, Valid p N π (fun j => x (finProdFinEquiv (i,j))) (a i))
    (pw : ∀ i, Power p h (a i) (b i)) :
    Valid p N π x (combine π b) where
  tag sc g I hx := by
    apply Ink.by_thin _ _ hf.1
    intro J sub thin
    rw [combine,map_sum]
    apply Ink.sum
    intro i _
    rw [sc.pow]
    have hz := (v i).tag sc g I (fun j => hx _)
    have pass := (pw i).ink hp.prime.pos thin (spans hn hs hp hf hh sub)
      (g := (g.by s).toScaleInk) (by change g (1*s) _; simpa)
    exact g.mul_left pass _
  level L recov d hout k := by
    rw [mul_assoc] at hout
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    exact (v i).level L recov d (recov h hf a b pw _ hout i) j

end PrefixGate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
