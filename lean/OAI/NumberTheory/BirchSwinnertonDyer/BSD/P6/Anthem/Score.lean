module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Source
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Puncture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Signed


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Anthem

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Esis Param P4
open Nat (Primes)

variable {E : EC ℚ} {y : ℤ → E.cofShape → ℤ}

def Axes (E : EC ℚ) (y : ℤ → E.cofShape → ℤ) : Prop :=
  ∀ ε : ℤ, ε = 1 ∨ ε = -1 → E.Vane ε (y ε)

lemma axes_through {ε : ℤ} {v : E.cofShape → ℤ} (hv : E.Vane ε v) :
    ∃ y, Axes E y ∧ y ε = v := by
  have := hv.sign
  obtain ⟨z,hz⟩ := E.exists_vane (e := -ε) (by omega)
  refine ⟨fun e => if e = ε then v else z, ?_, _root_.ite_eq_left rfl⟩
  intro e he
  dsimp only
  rcases eq_or_ne e ε with rfl|hne
  · rw [_root_.ite_eq_left rfl]; exact hv
  · rw [_root_.ite_eq_right hne, show e = -ε by omega]; exact hz

lemma axes_exist (E : EC ℚ) : ∃ y, Axes E y :=
  let ⟨_,hv⟩ := E.exists_vane (.inl rfl)
  (axes_through hv).imp fun _ h => h.1

lemma Axes.vane (h : Axes E y) (n : ℕ) : E.Vane ((-1)^n) (y ((-1)^n)) :=
  h _ (neg_one_pow_eq_or _ _)

structure Tally (E : EC ℚ) where
  pin : Pin E
  B : ℕ
  [nz : NeZero B]
  ι : Type
  [ft : Fintype ι]
  w : ι → ℤ
  b : ℤ
  ne : b ≠ 0
  s : ι → Style

attribute [instance] Tally.nz Tally.ft

namespace Tally

variable (u : Tally E)

def Ready (M D : ℕ) : Prop :=
  ∀ i, Yard E.conductor (u.s i) u.B M D

/-- Integer period multiplier for one term. -/
def hit (c : Comb E) (i : u.ι) : ℤ :=
  -knots u.B * c.tip (u.s i) 1 1

/-- Correct normalization for this direction. -/
def Plays (c : Comb E) : Prop :=
  c.toPin = u.pin ∧ ∑ i, u.w i * u.hit c i = u.b

lemma b_rat : (u.b : ℚ) ≠ 0 := by exact_mod_cast u.ne

open _root_.Matrix Matrix

/-- Displacement of the rational combination (rectangular case:
counted with multiplicity). -/
def displacement : E.cofShape → ℂ :=
  (u.b : ℂ)⁻¹ • ∑ i, (u.w i * (knots u.B : ℂ)) •
    (fun j => (u.pin.tipVec (u.s i) 1 1 j : ℂ))

/-- Project to the component opposite to (-1)^n. -/
def projection (n : ℕ) : E.cofShape → ℂ :=
  (2:ℂ)⁻¹ • (u.displacement - (E.cof.shift n).conj.castInt ℂ *ᵥ u.displacement)

variable {u} {c : Comb E}

private lemma brace_sum (x : E.cofShape → ℂ) {ι : Type} (s : Finset ι)
    (f : ι → E.cofShape → ℂ) :
    E.brace x (∑ i ∈ s, f i) = ∑ i ∈ s, E.brace x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [EC.brace]
  | insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, EC.brace_add_right, ih]

lemma Plays.brace (h : u.Plays c) :
    E.brace (fun i => (c.y i : ℂ)) u.displacement = -1 := by
  simp_rw [displacement, EC.brace_smul_right, brace_sum, EC.brace_smul_right,
    ← EC.brace_cast, EC.brace_int, ← h.1, Comb.tip_pair]
  rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast u.ne)]
  have hz := congrArg (fun z : ℤ => -(z : ℂ)) h.2
  simpa [hit, mul_assoc] using hz

variable {n : ℕ}

/-- Projection can equivalently start at a completing cycle z. -/
lemma Plays.projection (hu : u.Plays c) (h : E.Vane ((-1)^n) c.y)
    (z : E.cofShape → ℤ) (hz : E.brace c.y z = -1) :
    u.projection n = (2:ℂ)⁻¹ • ((fun i => (z i : ℂ)) -
      (E.cof.shift n).conj.castInt ℂ *ᵥ (fun i => (z i : ℂ))) := by
  let x := fun i => (z i : ℂ)
  have h1 := (h.fixed_shift (u.displacement + (-1:ℂ) • x)).mpr (by
    rw [EC.brace_add_right, EC.brace_smul_right, hu.brace,
      ← EC.brace_cast, hz]
    norm_num)
  rw [neg_one_smul, ← sub_eq_add_neg, mulVec_sub] at h1
  rw [Tally.projection]
  exact congrArg _ (sub_eq_sub_iff_add_eq_add.mpr ((sub_eq_sub_iff_add_eq_add.mp h1.symm).trans
    (add_comm ..)))

open scoped Real in
/-- Recovering the prescribed expression directly from the displacement. -/
theorem Plays.period (hu : u.Plays c) (h : E.Vane ((-1)^n) c.y)
    {S : Finset Primes} {x : Symbol (E.cof.shift n)} (hx : E.Signed c.y n S x) :
    (2:ℂ)⁻¹ • (star x.arch - x.arch) =
      (deriv (E.patchL S) (1-n) / (-2*π*Complex.I)) • u.projection n := by
  obtain ⟨z,hz⟩ := h.complete
  rw [hu.projection h z hz]
  exact hx.deligne h z hz

end Tally

def comb {e : ℤ} {v : E.cofShape → ℤ} (p : Pin E) (hv : E.Vane e v) : Comb E :=
  ⟨p, v, hv.ne_zero, e, by simpa [pow_two] using hv.sq ℤ, hv.conj⟩

/-- One prescription (square choice of markings). -/
structure Song (E : EC ℚ) (y : ℤ → E.cofShape → ℤ) where
  axes : Axes E y
  pin : Pin E
  ι : Type
  [ft : Fintype ι]
  w : ι → ℤ
  γ : ι → Mob
  b : ℤ
  ne : b ≠ 0
  pairing (ε : ℤ) (he : ε = 1 ∨ ε = -1) :
    ∑ i, w i * (comb pin (axes ε he)).drum (γ i) = -b

attribute [instance] Song.ft

namespace Song

theorem nonempty (hy : Axes E y) : Nonempty (Song E y) := by
  obtain ⟨p⟩ := Pin.nonempty E
  obtain ⟨ι,ft,w,γ,b,hb,hp,hm⟩ :=
    couple (comb p (hy _ (.inl rfl))) (comb p (hy _ (.inr rfl))) rfl rfl
  refine ⟨⟨hy,p,ι,w,γ,b,hb,?_⟩⟩
  rintro _ (rfl|rfl)
  · exact hp
  · exact hm

variable (A : Song E y)

@[instance_reducible]
def tally : Tally E :=
  ⟨A.pin, 1, A.ι, A.w, A.b, A.ne, fun i => .square (A.γ i)⟩

lemma plays (ε : ℤ) (he : ε = 1 ∨ ε = -1) :
    A.tally.Plays (comb A.pin (A.axes ε he)) := by
  refine ⟨rfl,?_⟩
  simp [tally,Tally.hit,Comb.tip,A.pairing ε he]

lemma ready {D : ℕ} [NeZero D] (hd : E.conductor ∣ D) :
    A.tally.Ready D D := by
  have h := (five E).trans (Nat.le_of_dvd (NeZero.pos D) hd)
  exact fun i => Yard.square _ hd (by omega)

end Song

/-! ### Additive choices for the first twist -/

def Bright (M t : ℕ) : Prop :=
  0 < t ∨ ∃ p q : Primes, p ≠ q ∧ p.val ∣ M ∧ q.val ∣ M

open Filter

private lemma large_good (E : EC ℚ) (m : ℕ) : ∃ r : Primes, m < r.val ∧ E.degree r = 2 := by
  have ht : Tendsto (fun p : Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  exact ((ht.eventually (eventually_gt_atTop m)).and E.degree_eventually).exists

local instance (p : Primes) : NeZero p.val := ⟨p.prop.ne_zero⟩

/-- Rectangular prescription, normalized to the given axis
and allowing the omission of just p and a good prime. -/
theorem additive (c : Comb E) (p : Primes) :
    ∃ (u : Tally E) (M D : ℕ), M ≠ 0 ∧ D ≠ 0 ∧ E.conductor ∣ D ∧
      u.Plays c ∧ u.Ready M D ∧ Bright M 0 ∧ p.val ∣ M ∧ p.val ∣ D ∧
      E.dues ((omitAt M).erase p) (-1) ≠ 0 := by
  have : NeZero E.conductor := ⟨E.conductor_pos.ne'⟩
  obtain ⟨B,k,hk,h⟩ := split_level E.conductor p
  have : NeZero B := ⟨left_ne_zero_of_mul (hk ▸ NeZero.ne E.conductor)⟩
  obtain ⟨j, hj, a, ha⟩ := ((eventually_gt_atTop k).and (c.spray p)).exists
  obtain ⟨q,hq,hg⟩ := large_good E (max p.val B)
  have hn : p ≠ q := by rintro rfl; omega
  have hc : B.Coprime q.val :=
    (q.prop.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (NeZero.pos B) h; omega)).symm
  let M := p.val^j * q.val
  have hp : p.val ∣ M := (dvd_pow_self _ (by omega : j ≠ 0)).trans (dvd_mul_right ..)
  have hd : E.conductor ∣ B*M :=
    hk ▸ mul_dvd_mul_left B ((pow_dvd_pow _ hj.le).trans (dvd_mul_right ..))
  let u : Tally E := ⟨c.toPin, B, Unit, fun _ => 1, -knots B * c.stroke a,
    mul_ne_zero (neg_ne_zero.mpr (knots_ne _)) ha, fun _ => .plus a⟩
  refine ⟨u,M, B*M, NeZero.ne _, NeZero.ne _, hd, ⟨rfl,?_⟩, ?_,
    Or.inr ⟨p,q,hn,hp,dvd_mul_left ..⟩, hp, hp.trans (dvd_mul_left ..), ?_⟩
  · simp [u,Tally.hit,Comb.tip]
  · intro _
    exact ⟨⟨rfl, (h.pow_right j).mul_right hc⟩, hd, ⟨_, hk⟩, dvd_mul_right ..,
      fun h => False.elim h, p.prop.one_lt.trans_le (Nat.le_of_dvd (NeZero.pos M) hp)⟩
  · rw [omitAt_mul,omitAt_pow _ (by omega), omitAt_prime, omitAt_prime, Finset.singleton_union,
      Finset.erase_insert (by simpa), EC.dues, Finset.prod_singleton]
    exact E.pFactor_ne_zero hg _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Anthem
