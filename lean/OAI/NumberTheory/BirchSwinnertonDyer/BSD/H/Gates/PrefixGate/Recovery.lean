module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Prefix

@[expose] public section
noncomputable section

/-!
# Level recovery through a powering prefix

For level tests we map to another ring A (in the application,
quotient of an ambient ring by a quiet ideal) in which π,p
are regular, π ∣ p ∣ π^N and mod π Frobenius reflects division
on horizontal bands, with natural frequency scaling. Projections
descend and are linear for the scalar π.

If a combined output has level pd (all positive bands divisible
in A by p^(pd)), show that every input has level d. Introduce π
multipliers: descend on j such that every input times π^j has level d.
Improve j+1 to j one slot at a time, using the power formula after
division in A. This works without any local-component splitting.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.PrefixGate

variable {R A : Type} [CommRing R] [Spectra R] [CommRing A]

def Respects (r : A) (f : A →+ A) := ∀ x, f (r*x) = r*f x

lemma Respects.pow_mul {r : A} {f : A →+ A} (h : Respects r f)
    (k : ℕ) : ∀ x, f (r^k*x) = r^k*f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro x; rw [pow_succ',mul_assoc,h,ih,mul_assoc]

lemma map_p_power (f : A →+ A) (p d : ℕ) (x : A) :
    f ((p:A)^d*x) = (p:A)^d*f x := by
  rw [← Nat.cast_pow,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

def Descends (ρ : R →+* A) (π : R) (f : R →+ R) :=
  ∃ g : A →+ A, Respects (ρ π) g ∧ ∀ x, ρ (f x) = g (ρ x)

structure Workshop (p : ℕ) (π : R) (ρ : R →+* A) where
  hp : PrimeChoice p
  pi_div : ρ π ∣ (p:A)
  p_div : ∃ N : ℕ, (p:A) ∣ ρ π ^ N
  p_reg : IsLeftRegular (p:A)
  low (a) : Descends ρ π (lo a)
  high (l a b) : Descends ρ π (up l a b)
  hear : Band → A →+ A
  respects (I) : Respects (ρ π) (hear I)
  compat (I x) : ρ (listen I x) = hear I (ρ x)
  reflect (I J : Band) (a : I.a = p*J.a) (b : I.b = p*J.b) (x) :
    ρ π ∣ hear I (x^p) → ρ π ∣ hear J x

def Level (p : ℕ) (ρ : R →+* A) (d : ℕ) (x : R) :=
  ∀ I, (p:A)^d ∣ ρ (listen I x)

namespace Workshop

variable {p : ℕ} {π : R} {ρ : R →+* A} (W : Workshop p π ρ)

local notation "q" => ρ π

include W in
lemma pi_reg : IsLeftRegular q := by
  obtain ⟨c,e⟩ := W.pi_div
  intro x y h
  change q*x = q*y at h
  apply W.p_reg
  change (p:A)*x = (p:A)*y
  rw [e,mul_comm q c,mul_assoc,h,mul_assoc]

include W in
lemma listen_pow (I k x) :
    ρ (listen I (π^k*x)) = q^k * ρ (listen I x) := by
  rw [W.compat,map_mul,map_pow,(W.respects I).pow_mul,W.compat]

omit [Spectra R] in
lemma proj {f} (dd : Descends ρ π f) {j d : ℕ} {x}
    (hx : (p:A)^d ∣ q^j*ρ x) :
    (p:A)^d ∣ q^j*ρ (f x) := by
  obtain ⟨g,h,e⟩ := dd
  obtain ⟨z,hz⟩ := hx
  rw [e,← h.pow_mul,hz,map_p_power]
  exact dvd_mul_right ..

def divInk (d j : ℕ) : Ink R where
  holds x := (p:A)^d ∣ q^j*ρ x
  zero := by simp
  add hx hy := by rw [map_add,mul_add]; exact dvd_add hx hy
  neg hx := by rw [map_neg,mul_neg]; exact dvd_neg.mpr hx
  lo hx a := proj (W.low a) hx
  up hx l a b := proj (W.high l a b) hx

def scale (d j : ℕ) : ScaleInk R where
  ink k := W.divInk (k*d) (k*j)
  mix m n := by
    intro x y hx hy
    change (p:A)^_ ∣ q^_*ρ (x*y)
    rw [map_mul,add_mul,add_mul,pow_add,pow_add,mul_mul_mul_comm (q ^ _)]
    exact mul_dvd_mul hx hy

/-- Multiplied level. -/
def At (d j : ℕ) (x : R) :=
  ∀ I, (W.divInk d j) (listen I x)

lemma at_zero {d x} : W.At d 0 x ↔ Level p ρ d x := by
  simp [At,divInk,Level]

lemma exists_band {h} (hp : PrimeChoice p) (hf : Fine h) (I K : Band) :
    ∃ J, Spans p h I J ∧ K.sub J := by
  have a : 1/3 ≤ 1/(p:ℝ) := one_div_le_one_div_of_le (by linarith [hp.two]) hp.three
  let l := (1/(p:ℝ)-1000*h)*I.a
  let r := (1/(p:ℝ)+1000*h)*I.a
  have lp : 0 < l := mul_pos (by linarith [hf.2]) I.pos
  exact ⟨⟨min l K.a,max r K.b,lt_min lp K.pos,
    lt_of_le_of_lt (min_le_right ..) (K.lt.trans_le (le_max_right ..))⟩,
    ⟨min_le_left ..,le_max_left ..⟩,min_le_right ..,le_max_right ..⟩

variable {d j : ℕ} {h : ℝ}

lemma ink_one {x} (hx : W.At d j x) (J) : W.scale d j 1 (listen J x) := by
  change W.divInk (1*d) (1*j) _
  rw [one_mul,one_mul]
  exact hx J

lemma forward (hf : Fine h) {x y} (pw : Power p h x y)
    (hx : W.At d j x) :
    W.At (p*d) (p*j) y := by
  intro I
  apply Ink.by_thin _ _ hf.1
  intro K _ t
  obtain ⟨J,hj,_⟩ := exists_band W.hp hf K K
  exact pw.ink W.hp.prime.pos t hj (W.ink_one hx J)

lemma formula {x y} (pw : Power p h x y)
    (hx : W.At d j x) {I J} (t : Thin h I) (s : Spans p h I J) :
    ∃ u v, q^j*ρ (listen J x) = (p:A)^d * u ∧
      q^(p*j) * ρ (listen I y) =
      (p:A)^(p*d) * (W.hear I (u^p) + p * v) := by
  obtain ⟨u,hu⟩ := hx J
  obtain ⟨z,⟨v,hv⟩,e⟩ := pw I t J s _ (W.ink_one hx J)
  refine ⟨u,W.hear I v,hu,?_⟩
  have a : q^(p*j)*ρ (listen J x)^p = (p:A)^(p*d) * u^p := by
    rw [pow_mul', ← mul_pow,hu,mul_pow, ← pow_mul']
  have b : W.hear I (p*v) = p*W.hear I v := by simpa using map_p_power (W.hear I) p 1 v
  rw [e,W.compat,← (W.respects I).pow_mul,map_add ρ,map_pow,map_mul ρ,map_natCast,
    mul_add,a,mul_left_comm (q^(p*j)),hv,mul_left_comm (p:A),← mul_add,
    map_p_power,map_add,b]

lemma backward [Spectral R] (hf : Fine h) {x y} (pw : Power p h x y)
    (hx : W.At d (j+1) x)
    (good : ∀ I, (p:A)^(p*d)*q ∣ q^(p*(j+1))*ρ (listen I y)) :
    W.At d j x := by
  intro K₀
  apply Ink.by_thin _ _ hf.1
  intro K _ t
  change (p:A)^d ∣ q^j*_
  have pp : 0 < (p:ℝ) := by linarith [W.hp.two]
  let I : Band := ⟨p*K.a,p*K.b,mul_pos pp K.pos,mul_lt_mul_of_pos_left K.lt pp⟩
  have ti : Thin h I :=
    (mul_le_mul_of_nonneg_left t pp.le).trans (mul_left_comm ..).le
  obtain ⟨J,s,k⟩ := exists_band W.hp hf I K
  obtain ⟨u,v,hu,eq⟩ := W.formula pw hx ti s
  have g := good I
  rw [eq,(W.p_reg.pow _).dvd_cancel_left] at g
  have g' : q ∣ W.hear I (u^p) :=
    (dvd_add_left (dvd_mul_of_dvd_left W.pi_div v)).mp g
  have b : q ∣ W.hear K u := W.reflect I K rfl rfl u g'
  rw [← W.pi_reg.dvd_cancel_left,mul_comm q ((p:A)^d),← mul_assoc,← pow_succ',
    ← listen_of_sub k x,W.compat, ← (W.respects K).pow_mul,hu,map_p_power]
  exact mul_dvd_mul (dvd_refl _) b

omit [Spectra R] in
lemma pad {a b d : ℕ} {z : A} (g : (p:A)^d ∣ q^a*z) (i : Fin p)
    (h : (i.val+1)+a ≤ b) :
    (p:A)^d*q^(i.val+1) ∣ q^b*z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add _ _ k,pow_add _ _ a,mul_right_comm _ (q^k),mul_assoc (q^(i.val+1)),
    mul_comm ((p:A)^d)]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl _) g) _

variable [Spectral R]

lemma improve (hf : Fine h) (x y : Fin p → R)
    (pw : ∀ i, Power p h (x i) (y i))
    (out : Level p ρ (p*d) (combine π y))
    (hx : ∀ i, W.At d (j+1) (x i)) (i : Fin p) :
    W.At d j (x i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    refine W.backward hf (pw i) (hx i) ?_
    intro I
    let den := (p:A)^(p*d)*q^(i.val+1)
    let term (k : Fin p) := q^(p*(j+1))*ρ (listen I (π^k.val*y k))
    have h : den ∣ ∑ k, term k := by
      unfold term
      rw [← Finset.mul_sum,← map_sum, ← map_sum]
      refine pad (a := 0) (by rw [pow_zero,one_mul]; exact out I) i ?_
      rw [Nat.mul_add,Nat.mul_one,Nat.add_zero]
      omega
    have less (k : Fin p) (ne : k ≠ i) : den ∣ term k := by
      unfold term
      rw [W.listen_pow,← mul_assoc,← pow_add]
      rcases lt_or_gt_of_ne ne with l|l
      · refine pad (W.forward hf (pw k) (ih k l) I) i ?_
        rw [Nat.mul_add,Nat.mul_one]
        omega
      · refine pad (W.forward hf (pw k) (hx k) I) i ?_
        omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      dvd_add_left (Finset.dvd_sum (fun k hk => less k (Finset.mem_erase.mp hk).1))] at h
    unfold den term at h
    rw [W.listen_pow,mul_left_comm (q ^ (p * (j+1))),pow_succ,mul_left_comm,
      (W.pi_reg.pow _).dvd_cancel_left] at h
    exact h

include W in
theorem recover : Recover p π (Level p ρ) := by
  intro h hf x y pw d out
  have get (j) (hx : ∀ i, W.At d j (x i)) : ∀ i, Level p ρ d (x i) := by
    induction j with
    | zero => exact fun i => W.at_zero.mp (hx i)
    | succ j ih => exact ih (W.improve hf x y pw out hx)
  obtain ⟨N,v⟩ := W.p_div
  refine get (N*d) ?_
  intro i I
  change (p:A)^d ∣ q^(N*d)*_
  rw [pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd v _) _

end Workshop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.PrefixGate
