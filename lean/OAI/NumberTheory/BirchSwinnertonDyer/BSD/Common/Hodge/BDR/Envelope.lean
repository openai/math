module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodRings

/-!
# Period envelopes

Here is a common construction for the DP envelope and for the related
ring obtained by adjoining ξ/p.

Let e : ℕ → ℕ be super-additive, unbounded; e.g. e(n)=v_p(n!) or e(n)=n.
In B_dR, generate an A_inf-subalgebra by

    ξ^n / p^e(n) .

We call this the raw envelope. Take its closure for the filtration
(the wide envelope), then inside the latter take its closure for the
p-adic topology (the envelope, or completed envelope). We prove
p-saturation and in another file completeness, so this indeed implements
p-adic completion inside B_dR.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR

structure Exponent where
  e : ℕ → ℕ
  superadd (m n : ℕ) : e m + e n ≤ e (m+n)
  unbounded (m : ℕ) : ∃ n, m ≤ e n

variable {p : Nat.Primes}

lemma p_pow_ne_zero (p : Nat.Primes) (m : ℕ) : (p : BDR p)^m ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)

/-- Bounded denominator. -/
def HasDenom (x : BDR p) (m : ℕ) : Prop :=
  ∃ a : AInf p, algebraMap _ _ a = (p : BDR p)^m * x

def IsRat (x : BDR p) : Prop := ∃ m, HasDenom x m

variable {x y : BDR p} {m n : ℕ}

namespace HasDenom

lemma of_ainf (a : AInf p) (m : ℕ) : HasDenom (algebraMap _ (BDR p) a) m :=
  ⟨(p : AInf p)^m * a, by rw [map_mul, map_pow, map_natCast]⟩

lemma zero : HasDenom (0 : BDR p) m := ⟨0, by simp⟩

lemma mono (h : HasDenom x m) (hm : m ≤ n) : HasDenom x n := by
  obtain ⟨a,ha⟩ := h
  exact ⟨(p : AInf p)^(n-m) * a, by
    rw [map_mul, map_pow, map_natCast, ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]⟩

lemma add (hx : HasDenom x m) (hy : HasDenom y m) : HasDenom (x+y) m := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b, by rw [map_add, ha, hb, mul_add]⟩

lemma sub (hx : HasDenom x m) (hy : HasDenom y m) : HasDenom (x-y) m := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a-b, by rw [map_sub, ha, hb, mul_sub]⟩

lemma mul (hx : HasDenom x m) (hy : HasDenom y n) : HasDenom (x*y) (m+n) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a*b, by rw [map_mul, ha, hb, pow_add, mul_mul_mul_comm]⟩

end HasDenom

namespace IsRat

lemma of_ainf (a : AInf p) : IsRat (algebraMap _ (BDR p) a) := ⟨0, HasDenom.of_ainf _ _⟩

lemma add (hx : IsRat x) (hy : IsRat y) : IsRat (x+y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  exact ⟨_, (hm.mono (le_max_left m n)).add (hn.mono (le_max_right m n))⟩

lemma mul (hx : IsRat x) (hy : IsRat y) : IsRat (x*y) := by
  obtain ⟨_,hm⟩ := hx
  obtain ⟨_,hn⟩ := hy
  exact ⟨_, hm.mul hn⟩

lemma divide (hx : IsRat x) (m : ℕ) : IsRat (x / (p : BDR p)^m) := by
  obtain ⟨n,a,ha⟩ := hx
  exact ⟨n+m,a,by rw [pow_add, mul_assoc, mul_div_cancel₀ _ (p_pow_ne_zero p m), ha]⟩

end IsRat

lemma mul_mem_fil_plus {i : ℤ} (hx : x ∈ fil p i) (hy : y ∈ plus p) : x*y ∈ fil p i := by
  simpa only [add_zero] using mul_mem_fil hx ((mem_fil_zero y).mpr hy)

lemma plus_mul_mem_fil {i : ℤ} (hx : x ∈ plus p) (hy : y ∈ fil p i) : x*y ∈ fil p i :=
  mul_comm y x ▸ mul_mem_fil_plus hy hx

lemma ainf_mem_fil (a : AInf p) (n : ℕ) :
    algebraMap _ (BDR p) a ∈ fil p n ↔ AInf.xi p 0 ^ n ∣ a := by
  rw [IsScalarTower.algebraMap_apply (AInf p) (BDRPlus p), mem_fil_nat,
    (BDRPlus.t_associated_xi p).pow_pow.dvd_iff_dvd_left, BDRPlus.xi_pow_dvd]

lemma fil_plus {n : ℕ} (hx : x ∈ fil p n) : x ∈ plus p :=
  (mem_fil_zero x).mp (fil_anti p (by omega) hx)

lemma p_pow_mem_plus (p : Nat.Primes) (n : ℕ) : (p : BDR p)^n ∈ plus p :=
  (plus p).pow_mem ((plus p).natCast_mem _) _

lemma inv_p_pow_mem_plus (p : Nat.Primes) (n : ℕ) : ((p : BDR p)^n)⁻¹ ∈ plus p := by
  simpa using (plus p).algebraMap_mem (((p : PadicAlgCl p)^n)⁻¹)

lemma IsRat.mem_plus (hx : IsRat x) : x ∈ plus p := by
  obtain ⟨n,a,ha⟩ := hx
  have h := (plus p).mul_mem (inv_p_pow_mem_plus p n) (ainf_mem_plus p a)
  rwa [ha, inv_mul_cancel_left₀ (p_pow_ne_zero p n)] at h

namespace Exponent

variable (E : Exponent) (p)

/-- Generator of the envelope. -/
def atom (n : ℕ) : BDR p :=
  algebraMap (AInf p) _ (AInf.xi p 0 ^ n) / (p : BDR p)^E.e n

/-- Raw envelope. -/
def raw : Subalgebra (AInf p) (BDR p) :=
  Algebra.adjoin _ (Set.range (E.atom p))

lemma atom_mem_raw (n : ℕ) : E.atom p n ∈ E.raw p :=
  Algebra.subset_adjoin ⟨_,rfl⟩

lemma zero : E.e 0 = 0 := by
  have := E.superadd 0 0
  rw [add_zero] at this
  omega

lemma mono : Monotone E.e := by
  intro m n h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (Nat.le_add_right ..).trans (E.superadd m k)

lemma atom_zero : E.atom p 0 = 1 := by simp [atom, E.zero]

lemma mul_atom (n : ℕ) :
    (p : BDR p)^(E.e n) * E.atom p n =
      algebraMap _ _ (AInf.xi p 0 ^ n) :=
  mul_div_cancel₀ _ (p_pow_ne_zero _ _)

lemma atom_mul_atom (m n : ℕ) :
    E.atom p m * E.atom p n =
      E.atom p (m+n) * (p : BDR p)^(E.e (m+n) - (E.e m + E.e n)) := by
  apply mul_left_cancel₀ (p_pow_ne_zero p (E.e m + E.e n))
  rw [mul_comm (E.atom p (m+n)), ← mul_assoc _ (_^(_-_)),
      ← pow_add, Nat.add_sub_of_le (E.superadd m n),
      pow_add, mul_mul_mul_comm, E.mul_atom, E.mul_atom, E.mul_atom, pow_add, map_mul]

lemma atom_mem_fil (n : ℕ) : E.atom p n ∈ fil p n := by
  rw [atom, div_eq_mul_inv]
  apply mul_mem_fil_plus _ (inv_p_pow_mem_plus ..)
  rw [ainf_mem_fil]

variable {p}

lemma den_atom_mul (n : ℕ) (a : AInf p) :
    HasDenom (E.atom p n * algebraMap _ _ a) (E.e n) :=
  ⟨AInf.xi p 0 ^ n * a, by rw [← mul_assoc, E.mul_atom, map_mul]⟩

lemma raw_induction {P : BDR p → Prop}
    (atom : ∀ (n : ℕ) (a : AInf p), P (E.atom p n * algebraMap _ _ a))
    (add : ∀ {x y}, P x → P y → P (x+y))
    (hx : x ∈ E.raw p) : P x := by
  let Q (y : BDR p) := ∀ (n : ℕ) (a : AInf p), P (y * E.atom p n * algebraMap _ _ a)
  suffices ∀ y, Q y → Q (y * x) by
    have h : Q 1 := fun n a => by rw [one_mul]; exact atom _ _
    simpa only [one_mul, E.atom_zero, map_one, mul_one] using this 1 h 0 1
  rw [raw] at hx
  induction hx using Algebra.adjoin_induction with
  | mem _ hm =>
    obtain ⟨m,rfl⟩ := hm
    intro y h n a
    rw [mul_assoc y, E.atom_mul_atom, ← mul_assoc y, mul_assoc _ (_^_),
        ← map_natCast (algebraMap (AInf p) (BDR p)) p, ← map_pow, ← map_mul]
    exact h _ _
  | algebraMap b =>
    intro y h n a
    rw [mul_right_comm y, mul_assoc _ (algebraMap _ _ b), ← map_mul]
    exact h _ _
  | add _ _ _ _ hi hj =>
    intro y h n a
    rw [mul_add, add_mul, add_mul]
    exact add (hi y h n a) (hj y h n a)
  | mul _ _ _ _ hi hj =>
    intro y h
    rw [← mul_assoc]
    exact hj _ (hi _ h)

lemma rat_raw (hx : x ∈ E.raw p) : IsRat x :=
  E.raw_induction (fun _ _ => ⟨_, E.den_atom_mul ..⟩) (fun h => h.add) hx

lemma raw_plus (hx : x ∈ E.raw p) : x ∈ plus p := (E.rat_raw hx).mem_plus

/-- Truncate at order n, with denominator control. -/
lemma trunc_raw (n m : ℕ) (hm : ∀ k < n, E.e k ≤ m) (hx : x ∈ E.raw p) :
    ∃ y ∈ E.raw p, HasDenom y m ∧ x-y ∈ fil p n := by
  refine E.raw_induction (P := fun x => ∃ y ∈ E.raw p, HasDenom y m ∧ x-y ∈ fil p n)
    ?_ ?_ hx
  · intro k a
    by_cases hk : k < n
    · exact ⟨_, (E.raw p).mul_mem (E.atom_mem_raw p k) ((E.raw p).algebraMap_mem a),
        (E.den_atom_mul k a).mono (hm k hk), by simp⟩
    · refine ⟨0, (E.raw p).zero_mem, HasDenom.zero, ?_⟩
      rw [sub_zero]
      exact fil_anti p (show (n:ℤ) ≤ k by omega)
        (mul_mem_fil_plus (E.atom_mem_fil p k) (ainf_mem_plus p a))
  · rintro x x' ⟨y,hy,dy,h⟩ ⟨y',hy',dy',h'⟩
    exact ⟨_, (E.raw p).add_mem hy hy', dy.add dy', by
      rw [add_sub_add_comm]; exact (fil p n).add_mem h h'⟩

/-! ## Wide envelope -/

/-- Wide envelope (closure for the filtration). -/
def wide (p : Nat.Primes) :=
  closureMod (E.raw p) (fun n => (fil p n).toAddSubgroup)
    (fun _ _ ha _ hb => plus_mul_mem_fil (E.raw_plus ha) hb)
    (fun _ _ ha _ hb => plus_mul_mem_fil (fil_plus ha) hb)

lemma mem_wide : x ∈ E.wide p ↔ ∀ n : ℕ, ∃ y ∈ E.raw p, x-y ∈ fil p n := Iff.rfl

lemma raw_le_wide : E.raw p ≤ E.wide p :=
  fun x hx => E.mem_wide.mpr fun _ => ⟨x,hx, by simp⟩

lemma wide_plus (hx : x ∈ E.wide p) : x ∈ plus p := by
  obtain ⟨y,hy,h⟩ := E.mem_wide.mp hx 0
  rw [← sub_add_cancel x y]
  exact (plus p).add_mem (fil_plus h) (E.raw_plus hy)

lemma trunc_wide (n m : ℕ) (hm : ∀ k < n, E.e k ≤ m) (hx : x ∈ E.wide p) :
    ∃ y ∈ E.raw p, HasDenom y m ∧ x-y ∈ fil p n := by
  obtain ⟨z,hz,h⟩ := E.mem_wide.mp hx n
  obtain ⟨y,hy,dy,h'⟩ := E.trunc_raw n m hm hz
  exact ⟨y,hy,dy,sub_add_sub_cancel x z y ▸ (fil p n).add_mem h h'⟩

lemma raw_of_fil_denom (hx : x ∈ fil p (n:ℕ)) (hd : HasDenom x (E.e n)) :
    x ∈ E.raw p := by
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,rfl⟩ := (ainf_mem_fil a n).mp (ha.symm ▸ plus_mul_mem_fil (p_pow_mem_plus _ _) hx)
  have : E.atom p n * algebraMap _ _ b = x := by
    apply mul_left_cancel₀ (p_pow_ne_zero p (E.e n))
    rw [← mul_assoc, E.mul_atom, ← map_mul, ha]
  exact this ▸ (E.raw p).mul_mem (E.atom_mem_raw p n) ((E.raw p).algebraMap_mem b)

/-- The intersection with A_inf[1/p] is the raw envelope: to recognize
an element with a given bound on denominators, a finite-order approximation
already suffices. This gives the crucial p-saturation property. -/
lemma raw_of_wide (hx : x ∈ E.wide p) (h : IsRat x) : x ∈ E.raw p := by
  obtain ⟨m,hd⟩ := h
  obtain ⟨n,hn⟩ := E.unbounded m
  obtain ⟨y,hy,dy,h⟩ := E.trunc_wide n (E.e n) (fun _ hk => E.mono hk.le) hx
  rw [← sub_add_cancel x y]
  exact (E.raw p).add_mem (E.raw_of_fil_denom h ((hd.mono hn).sub dy)) hy

/-! ## Completed envelope -/

variable (p)

/-- Congruence neighborhoods. -/
def modWide (m : ℕ) : AddSubgroup (BDR p) where
  carrier := {x | x / (p : BDR p)^m ∈ E.wide p}
  zero_mem' := by
    change 0 / _ ∈ E.wide p
    simp
  add_mem' hx hy := by
    change _ / _ ∈ E.wide p
    rw [add_div]
    exact (E.wide p).add_mem hx hy
  neg_mem' hx := by
    change _ / _ ∈ E.wide p
    rw [neg_div]
    exact (E.wide p).neg_mem hx

variable {p}

lemma mem_modWide :
    x ∈ E.modWide p m ↔ x / (p : BDR p)^m ∈ E.wide p := Iff.rfl

lemma divide_modWide (hx : x ∈ E.modWide p (m+n)) :
    x / (p : BDR p)^m ∈ E.modWide p n := by
  rwa [E.mem_modWide, div_div, ← pow_add]

lemma modWide_wide (hx : x ∈ E.modWide p m) : x ∈ E.wide p := by
  rw [← div_mul_cancel₀ x (p_pow_ne_zero p m)]
  exact (E.wide p).mul_mem hx ((E.wide p).pow_mem ((E.wide p).natCast_mem _) _)

lemma modWide_anti (p : Nat.Primes) : Antitone (E.modWide p) := by
  intro m n h x hx
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact E.modWide_wide (E.divide_modWide hx)

lemma modWide_mul (hx : x ∈ E.wide p) (hy : y ∈ E.modWide p m) :
    x*y ∈ E.modWide p m := by
  rw [E.mem_modWide, mul_div_assoc]
  exact (E.wide p).mul_mem hx hy

/-- Envelope: p-adic closure of the raw in the wide. -/
def env (p : Nat.Primes) :=
  closureMod (E.raw p) (E.modWide p)
    (fun _ _ ha _ hb => E.modWide_mul (E.raw_le_wide ha) hb)
    (fun _ _ ha _ hb => E.modWide_mul (E.modWide_wide ha) hb)

lemma mem_env :
    x ∈ E.env p ↔ ∀ m, ∃ y ∈ E.raw p, x-y ∈ E.modWide p m := Iff.rfl

lemma raw_le_env : E.raw p ≤ E.env p :=
  fun x hx => E.mem_env.mpr fun _ => ⟨x,hx,by simp⟩

lemma env_le_wide : E.env p ≤ E.wide p := by
  intro x hx
  obtain ⟨y,hy,h⟩ := E.mem_env.mp hx 0
  rw [← sub_add_cancel x y]
  exact (E.wide p).add_mem (E.modWide_wide h) (E.raw_le_wide hy)

lemma env_plus (hx : x ∈ E.env p) : x ∈ plus p := E.wide_plus (E.env_le_wide hx)

lemma divide_raw (hx : x ∈ E.raw p) (hh : x ∈ E.modWide p m) :
    x / (p : BDR p)^m ∈ E.raw p :=
  E.raw_of_wide hh ((E.rat_raw hx).divide m)

lemma divide_env (hx : x ∈ E.env p) (hh : x ∈ E.modWide p m) :
    x / (p : BDR p)^m ∈ E.env p := by
  rw [E.mem_env]
  intro n
  obtain ⟨y,hy,h⟩ := E.mem_env.mp hx (m+n)
  have hy' : y ∈ E.modWide p m := by
    rw [← sub_sub_cancel x y]
    exact (E.modWide p m).sub_mem hh (E.modWide_anti p (Nat.le_add_right ..) h)
  exact ⟨_, E.divide_raw hy hy', by rw [← sub_div]; exact E.divide_modWide h⟩

lemma raw_mono {F : Exponent} (h : ∀ n, E.e n ≤ F.e n) : E.raw p ≤ F.raw p := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨n,rfl⟩
  exact F.raw_of_fil_denom (E.atom_mem_fil _ _) (HasDenom.mono ⟨_,(E.mul_atom p n).symm⟩ (h n))

lemma wide_mono {F : Exponent} (h : ∀ n, E.e n ≤ F.e n) : E.wide p ≤ F.wide p := by
  intro x hx
  refine F.mem_wide.mpr (fun n => ?_)
  obtain ⟨y,hy,hy'⟩ := E.mem_wide.mp hx n
  exact ⟨_, E.raw_mono h hy, hy'⟩

lemma env_mono {F : Exponent} (h : ∀ n, E.e n ≤ F.e n) : E.env p ≤ F.env p := by
  intro x hx
  refine F.mem_env.mpr (fun n => ?_)
  obtain ⟨y,hy,hy'⟩ := E.mem_env.mp hx n
  exact ⟨_, E.raw_mono h hy, E.wide_mono h hy'⟩

end Exponent

/-- Characterization of an abstract realization of the envelope. -/
structure IsEnv (p : Nat.Primes) (E : Exponent) (R : Type*) [CommRing R] [Algebra R (BDR p)] :
    Prop where
  inj : Function.Injective (algebraMap R (BDR p))
  env (x : BDR p) : x ∈ E.env p ↔ ∃ y : R, algebraMap _ _ y = x

namespace IsEnv

variable {E : Exponent} {R : Type*} [CommRing R] [Algebra R (BDR p)] (h : IsEnv p E R)
include h

lemma mem (x : R) : algebraMap _ (BDR p) x ∈ E.env p :=
  (h.env _).mpr ⟨x,rfl⟩

lemma wide (x : R) : algebraMap _ (BDR p) x ∈ E.wide p :=
  E.env_le_wide (h.mem x)

lemma dvd (x : R) (m : ℕ) :
    (p : R)^m ∣ x ↔ algebraMap _ (BDR p) x ∈ E.modWide p m := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [E.mem_modWide, map_mul, map_pow, map_natCast,
      mul_div_cancel_left₀ _ (p_pow_ne_zero p m)]
    exact h.wide a
  intro hx
  obtain ⟨a,ha⟩ := (h.env _).mp (E.divide_env (h.mem x) hx)
  exact ⟨a,h.inj (by rw [map_mul, map_pow, map_natCast, ha, mul_div_cancel₀ _ (p_pow_ne_zero p m)])⟩

lemma approx_raw (x : R) (m : ℕ) :
    ∃ y, (p : R)^m ∣ x-y ∧ algebraMap _ (BDR p) y ∈ E.raw p := by
  obtain ⟨y,hy,hy'⟩ := E.mem_env.mp (h.mem x) m
  obtain ⟨y,rfl⟩ := (h.env _).mp (E.raw_le_env hy)
  exact ⟨_, by rw [h.dvd, map_sub]; exact hy', hy⟩

def atom (n : ℕ) : R :=
  ((h.env _).mp (E.raw_le_env (E.atom_mem_raw p n))).choose

lemma map_atom (n : ℕ) : algebraMap _ (BDR p) (h.atom n) = E.atom p n :=
  ((h.env _).mp (E.raw_le_env (E.atom_mem_raw p n))).choose_spec

variable [Algebra (AInf p) R] [IsScalarTower (AInf p) R (BDR p)]

lemma mul_atom (n : ℕ) :
    (p : R)^(E.e n) * h.atom n = algebraMap _ _ (AInf.xi p 0 ^ n) :=
  h.inj (by rw [map_mul, map_pow, map_natCast, map_atom, E.mul_atom,
    ← IsScalarTower.algebraMap_apply])

lemma approx (x : R) (m : ℕ) :
    ∃ y, (p : R)^m ∣ x-y ∧ ∃ (n : ℕ) (a : AInf p), algebraMap _ _ a = (p : R)^n * y := by
  obtain ⟨y,hy,hy'⟩ := h.approx_raw x m
  obtain ⟨n,a,ha⟩ := E.rat_raw hy'
  exact ⟨_,hy,n,a,h.inj (by rw [← IsScalarTower.algebraMap_apply, map_mul, map_pow,
    map_natCast, ha])⟩

lemma raw_induction {P : R → Prop}
    (atom : ∀ (n : ℕ) (a : AInf p), P (h.atom n * algebraMap _ _ a))
    (add : ∀ {x y}, P x → P y → P (x+y))
    {x : R} (hx : algebraMap _ (BDR p) x ∈ E.raw p) : P x := by
  let Q (z : BDR p) := ∃ x : R, algebraMap _ _ x = z ∧ P x
  have hq : Q (algebraMap _ _ x) := E.raw_induction
    (fun n a => ⟨_, by rw [map_mul, map_atom, ← IsScalarTower.algebraMap_apply], atom n a⟩)
    (by
      rintro _ _ ⟨_,rfl,hx⟩ ⟨_,rfl,hy⟩
      exact ⟨_,map_add _ _ _,add hx hy⟩) hx
  obtain ⟨y,hy,hy'⟩ := hq
  exact h.inj hy ▸ hy'

lemma induction {P : R → Prop}
    (atom : ∀ (n : ℕ) (a : AInf p), P (h.atom n * algebraMap _ _ a))
    (add : ∀ {x y}, P x → P y → P (x+y))
    (lim : ∀ x, (∀ m : ℕ, ∃ y, (p : R)^m ∣ x-y ∧ P y) → P x)
    (x : R) : P x :=
  lim x fun m => by
    obtain ⟨y,hy,hy'⟩ := h.approx_raw x m
    exact ⟨_,hy,h.raw_induction atom add hy'⟩

end IsEnv
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR
