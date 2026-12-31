module

public import OAI.ArithmeticGeometry.Langlands.FF.Scalar
public import OAI.ArithmeticGeometry.Langlands.FF.Interpolation.InterpolationAPI
public import OAI.NumberTheory.Langlands.PeriodRealization
public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Standard
import OAI.ArithmeticGeometry.Langlands.PeriodRR.InterpolationLinear

/-!
# Interpolation in the annular ring via crystalline sections
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

open NumberTheory.Langlands

namespace Realize

open Matrix FF

variable [PeriodRings] [PeriodRingFacts] [Theory] [Theta] [PeriodRealization]
variable {p : ℕ} [Fact p.Prime] {n d : ℕ}

local notation "P" => BdR.pair p
local notation "C" => Bt p (Cp p) Region.unit
local notation "R" => Bt p (Cp p) Region.allPlus
local notation "φ" => BCris.phi p
local notation "Φ" => B.frob p (Tilt p (Cp p))
local notation "ι" => algebraMap (BCris p) (BdR p)
local notation "η" => BCris.ofPlus p
local notation "r" => B.res p (Tilt p (Cp p)) (Region.le_allPlus Region.unit)

def circle (p : ℕ) [Fact p.Prime] : Bt p (Cp p) Region.unit →+* BdR p :=
  (algebraMap (BdRPlus p) (BdR p)).comp (BdRPlus.ofCircle p).toRingHom

theorem int_circle (a : C) : circle p a ∈ (P).O :=
  ⟨_,rfl⟩

theorem map_plus (a : R) : ι (η a) = circle p (r a) :=
  BCris.map_ofPlus a

theorem int_plus (a : R) : ι (η a) ∈ (P).O := by
  rw [map_plus]
  exact int_circle _

theorem frob (k : ℤ) (a : R) : (φ ^ k) (η a) = η ((Φ ^ k) a) := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, zpow_zero, AlgEquiv.one_apply, AlgEquiv.one_apply]
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_add, zpow_one, zpow_one,
      AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, BCris.phi_ofPlus]
  | pred k ih =>
    apply (φ).injective
    rw [BCris.phi_ofPlus, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
    have h {M : Type} [Group M] (u : M) : u * u ^ (-(k:ℤ)-1) = u ^ (-(k:ℤ)) := by
      simpa [show (1 : ℤ) + (-(k:ℤ)-1) = -k by omega] using
        (zpow_add u (1 : ℤ) (-(k:ℤ)-1)).symm
    rwa [h, h]

theorem frob_nat (k : ℕ) (a : R) : (φ ^ k) (η a) = η ((Φ ^ k) a) := by
  simpa only [zpow_natCast] using frob (k : ℤ) a

omit [Theory] [Theta] [PeriodRealization] in
theorem p_int (d : ℕ) (x : BdR p) :
    p ^ d * x ∈ (P).O ↔ x ∈ (P).O := by
  have hp : (p : BdR p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ha : (p : BdR p) ^ d ∈ (P).A := (P).A.pow_mem (natCast_mem _ _) _
  have hi : (p : BdR p) ^ d ∈ (P).O := (P).O.pow_mem (natCast_mem _ _) _
  refine ⟨fun h => ?_, (P).O.mul_mem hi⟩
  have := (P).O.mul_mem ((P).constants ha hi).2 h
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ hp)] at this

omit [Theory] [Theta] [PeriodRealization] in
/-- Cyclic integrality with a fixed divisor. -/
theorem orbit_int (hn : 0 < n) (x : BCris p) (hx : (φ ^ n) x = p ^ d * x) (z : BdR p)
    (hi : ∀ i : Fin n, ι ((φ ^ i.val) x) / z ∈ (P).O) (k : ℤ) :
    ι ((φ ^ k) x) / z ∈ (P).O := by
  have h : Function.Periodic (fun k : ℤ => ι ((φ ^ k) x) / z ∈ (P).O) n := by
    intro k
    dsimp only
    apply propext
    rw [zpow_add, zpow_natCast, AlgEquiv.mul_apply, hx, map_mul, map_pow,
      map_natCast, map_mul, map_pow, map_natCast, mul_div_assoc, p_int]
  have hn' : (0 : ℤ) < n := by omega
  obtain ⟨j,hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k hn'.ne')
  have hjn : j < n := by have := Int.emod_lt_of_pos k hn'; omega
  have he := h.int_mul (k / n) (k % n)
  rw [Int.cast_id, mul_comm, Int.emod_add_mul_ediv, hj, zpow_natCast] at he
  rw [he]
  exact hi ⟨j,hjn⟩

omit [Theory] [Theta] [PeriodRealization] in
theorem t_int (p : ℕ) [Fact p.Prime] (k : ℤ) :
    algebraMap _ (BdR p) ((BCris.phi p ^ k) (BCris.t p)) / (BdR.pair p).t ∈ (BdR.pair p).O := by
  refine orbit_int (d := 1) Nat.zero_lt_one _ ?_ _ ?_ _
  · rw [pow_one, pow_one, BCris.phi_t]
  · intro i
    rw [Subsingleton.elim i 0, Fin.val_zero, pow_zero, AlgEquiv.one_apply, BCris.map_t,
      BdR.pair_t, div_self (BdR.t_ne_zero p)]
    exact (BdR.pair p).O.one_mem

variable [TLaws]

theorem circle_dvd (a : C) (k : ℕ) :
    t p (Cp p) .unit ^ k ∣ a ↔ circle p a / (P).t ^ k ∈ (P).O := by
  have hd := (BdRPlus.hull p).pow_dvd_ι a k
  change (BdRPlus.ofCircle p _ ^ k ∣ BdRPlus.ofCircle p a) ↔ _ at hd
  rw [BdRPlus.ofCircle_t] at hd
  let f := algebraMap (BdRPlus p) (BdR p)
  have ht : f (BdRPlus.t p) = (P).t := rfl
  rw [← hd]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b, Eq.symm ?_⟩
    change f (BdRPlus.ofCircle p a) / _ = _
    rw [hb, map_mul, map_pow, ht, mul_div_cancel_left₀ _ (pow_ne_zero _ (P).t_ne)]
  · rintro ⟨b,hb⟩
    refine ⟨b, (show Function.Injective f from BdRPlus.injective p) ?_⟩
    change f b = _ at hb
    rw [map_mul, map_pow, ht, hb, mul_div_cancel₀ _ (pow_ne_zero _ (P).t_ne)]
    rfl

def Pole (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (a : Bt p (Cp p) .allPlus) (k : ℕ),
    (∀ j : ℤ, t p (Cp p) .unit ^ k ∣
      B.res p _ (Region.le_allPlus _) ((B.frob p _ ^ j) a)) →
    t p (Cp p) .allPlus ^ k ∣ a

theorem saturated (pole : Pole p)
    (x : BCris p) (hi : ∀ j : ℤ, ι ((φ ^ j) x) ∈ (P).O) :
    ∃ a, η a = x := by
  obtain ⟨k,a,ha⟩ := BCris.clear x
  have hd (j : ℤ) : t p (Cp p) .unit ^ k ∣ r ((Φ ^ j) a) := by
    rw [circle_dvd, ← map_plus, ← frob, ha, map_mul, map_pow,
      map_mul, map_pow, mul_comm, mul_div_assoc, ← div_pow]
    exact (P).O.mul_mem (hi j) ((P).O.pow_mem (t_int p j) k)
  obtain ⟨b,hb⟩ := pole a k hd
  rw [hb, map_mul, map_pow, BCris.ofPlus_t] at ha
  exact ⟨b, mul_left_cancel₀ (pow_ne_zero _ (BCris.t_ne_zero p)) ha⟩

theorem vanishing {J : ℕ} (deg : d < J * n)
    (a : R) (he : (Φ ^ n) a = p ^ d * a)
    (hj : ∀ j : ℕ, j < n → t p (Cp p) .unit ^ J ∣ r ((Φ ^ j) a)) :
    a = 0 := by
  apply BCris.ofPlus_injective p
  rw [map_zero]
  refine Standard.vanishing deg ?_ ?_
  · rw [frob_nat, he, map_mul, map_pow, map_natCast]
  · intro i
    rw [frob_nat, map_plus, ← circle_dvd]
    exact hj i i.isLt

theorem seed (a : R) (hne : a ≠ 0) (he : (Φ ^ n) a = p * a)
    (hz : t p (Cp p) .unit ∣ r a) :
    Standard.Seed p n (η a) where
  ne := (map_ne_zero_iff _ (BCris.ofPlus_injective p)).mpr hne
  eig := by rw [frob_nat, he, map_mul, map_natCast]
  int i := by rw [frob_nat]; exact int_plus _
  zero := by
    rw [map_plus, ← pow_one (P).t, ← circle_dvd, pow_one]
    exact hz

private theorem realize (pole : Pole p) [NeZero n]
    {F : Matrix (Fin n) (Fin n) (BCris p)} (h : Standard.Frame (d : ℤ) F)
    {v} (hv : v ∈ (P).sections (F.map (ι))) :
    ∃ a : R, (Φ ^ n) a = p ^ d * a ∧
      ∀ i : Fin n, circle p (r ((Φ ^ i.val) a)) = (F.map (ι) *ᵥ v) i := by
  obtain ⟨x,he,hx⟩ := h.section v hv.1
  rw [Standard.factor_nat] at he
  have hi (j : ℤ) : ι ((φ ^ j) x) ∈ (P).O := by
    rw [← div_one (ι _)]
    apply orbit_int (Nat.pos_of_ne_zero (NeZero.ne n)) x he
    intro i
    rw [div_one, hx i]
    exact hv.2 i
  obtain ⟨a,rfl⟩ := saturated pole x hi
  refine ⟨a, BCris.ofPlus_injective p ?_, fun i => ?_⟩
  · rw [← frob_nat, he, map_mul, map_pow, map_natCast]
  · rw [← map_plus, ← frob_nat, hx i]

theorem lift [PeriodPairExtension] (pole : Pole p)
    (seeds : ∀ n : ℕ, 0 < n → ∃ x, Standard.Seed p n x)
    {J : ℕ} (hn : 0 < n)
    {I : Type} [Fintype I]
    (deg : J * Fintype.card I * n ≤ (Fintype.card I + 1) * d)
    (b : I → C) :
    ∃ a : Option I → R, a ≠ 0 ∧
      (∀ i, (Φ ^ n) (a i) = p ^ d * a i) ∧
      ∀ i (j : ℕ), j < n → t p (Cp p) .unit ^ J ∣
        r ((Φ ^ j) (a (some i))) - b i * r ((Φ ^ j) (a none)) := by
  obtain ⟨E⟩ := PeriodPairExtension.nonempty p
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨x,hx⟩ := seeds n hn
  obtain ⟨F,h⟩ := Standard.frame hx d
  obtain ⟨v,vn,hv,hy⟩ :=
    interpolate E _ h.order (by simpa using deg) (fun i => circle p (b i)) (fun _ => int_circle _)
  choose a he ha using fun i => realize pole h (hv i)
  refine ⟨a, fun az => vn ?_, he, ?_⟩
  · funext i
    have eq : F.map (ι) *ᵥ v i = 0 := by
      funext j
      rw [← ha, az, Pi.zero_apply, map_zero, map_zero, map_zero, Pi.zero_apply]
    rw [Pi.zero_apply, ← one_mulVec (v i), ← (h.unit.map (ι)).inv_mul,
      ← mulVec_mulVec, eq, mulVec_zero]
  · intro i j hj
    rw [circle_dvd, map_sub, map_mul]
    have := hy i ⟨j,hj⟩
    rw [← ha, ← ha] at this
    exact this


theorem seeds [ScalarTheory] (n : ℕ) (hn : 0 < n) :
    ∃ x, Standard.Seed p n x := by
  obtain ⟨a,hne,he,hz⟩ := exists_fraction (p := p) («C» := Cp p) n hn
  exact ⟨_, seed a hne he ((theta_eq_zero_iff _).mp hz)⟩

end Realize

open FF

theorem proveInterpolation [Theory] [Theta] [TLaws] [ScalarTheory] [Divisors]
    [PeriodRings] [PeriodRingFacts] [PeriodPairExtension] [PeriodRealization] :
    Interpolation where
  lift hn _ _ deg b := Realize.lift (fun a k => (t_pow_dvd_allPlus a k).mpr)
    Realize.seeds hn deg b
  vanishing := Realize.vanishing

end OAI.ArithmeticGeometry.Langlands.PeriodRR
