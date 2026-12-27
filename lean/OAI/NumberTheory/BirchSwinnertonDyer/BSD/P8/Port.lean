module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Voyager.Shine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.CasselsElliptic

/-!
# The win condition

Small orders; the tests at all characters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec Conductor Polynomial _root_.Function Function

namespace BSD.P8
open Common Shoal

variable {p : Nat.Primes} {n m : ℕ}

namespace Voyager
def keel (p : Nat.Primes) : ℕ := if p.val = 2 then 2 else 1

theorem keel_pow (p : Nat.Primes) : PP p (keel p) := by
  unfold keel
  split
  · exact ⟨1,by rw [pow_one]; symm; assumption⟩
  · exact ⟨0,by simp⟩

instance : NeZero (keel p) := ⟨(keel_pow p).pos.ne'⟩

theorem keel_le (p : Nat.Primes) : keel p ≤ 2 := by
  unfold keel; split <;> decide

end Voyager
namespace Shoal.PP
open Voyager
variable (h : PP p n)
include h

theorem comparable (h' : PP p m) (le : n ≤ m) : n ∣ m := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := h'
  exact pow_dvd_pow _ ((pow_right_strictMono₀ p.prop.one_lt).le_iff_le.mp le)

theorem prime_dvd (hn : 1 < n) : p.val ∣ n := by
  have a := hop h hn
  exact ⟨_,a.eq.trans (mul_comm ..)⟩

theorem two_prime (hn : 2 ∣ n) : p.val = 2 := by
  obtain ⟨k,rfl⟩ := h
  exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two p.prop).mp
    (Nat.prime_two.dvd_of_dvd_pow hn)).symm

theorem gcd_eq (hn : 1 < n) : n.gcd 2 = keel p := by
  unfold keel
  split
  · rename_i e
    have := h.prime_dvd hn
    rw [e] at this
    exact Nat.gcd_eq_right this
  · rename_i ne
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (fun x => ne (h.two_prime x))).symm

theorem big : 2 < n ↔ keel p < n := by
  refine ⟨fun hn => lt_of_le_of_lt (keel_le p) hn, ?_⟩
  intro h'
  have := NeZero.pos (keel p)
  by_contra! small
  have e := h.gcd_eq (by omega)
  have : n = 2 := by omega
  rw [this,Nat.gcd_self] at e
  omega

theorem keel_dvd (hn : 1 < n) : keel p ∣ n := by
  rw [←h.gcd_eq hn]
  exact Nat.gcd_dvd_left ..

theorem next_dvd (h' : PP p m) (lt : n < m) : n * p.val ∣ m := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := h'
  rw [←pow_succ]
  exact pow_dvd_pow _ ((pow_right_strictMono₀ p.prop.one_lt).lt_iff_lt.mp lt)

end Shoal.PP
namespace Voyager

def rise (p : Nat.Primes) := keel p * p.val

theorem rise_pow (p : Nat.Primes) : PP p (rise p) := (keel_pow p).mul

theorem rise_lt (p : Nat.Primes) : 2 < rise p :=
  (rise_pow p).big.mpr (lt_mul_of_one_lt_right (NeZero.pos _) p.prop.one_lt)

instance : NeZero (rise p) := ⟨(rise_pow p).pos.ne'⟩

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Shoal.PP.rise_dvd (h : PP p n) (hn : 2 < n) : rise p ∣ n :=
  (keel_pow p).next_dvd h (h.big.mp hn)

theorem Hop.keel_dvd (a : Hop p n m) (hn : 2 < n) : keel p ∣ m := by
  have hpp : PP p n := a.eq.symm ▸ a.pow.mul
  have := hpp.rise_dvd hn
  exact (Nat.mul_dvd_mul_iff_right p.prop.pos).mp (a.eq ▸ this : rise p ∣ m * p.val)

namespace Chart

variable [NeZero n] [NeZero m]
    {E : AV ℚ} {P : Biext E.toGS E.toGS} {y : E.pts ℚ}
    {q : Nat.Primes} {χ : Character q n} {Θ : Polynomial ℤ}
    (c : Chart P y p χ Θ)
local notation "W" => χ.wheel E
include c

theorem dim_X : (W).X.dim = n := by
  let i := algebraMap ℚ (AlgebraicClosure ℚ)
  have he : E.toGS.dim = 1 := c.dim
  rw [← GS.dim_bc _ i,
    GS.dim_iso (G := (W).X.toGS.bc i) (Wheel.resSplit E χ.κ (Wheel.basisEmb _)),
    GS.dim_pi]
  simp [he]

theorem dim_A (d : m ∣ n) : (χ.layer E d).A.dim = n - m := by
  have h : (W).X.dim = (χ.layer E d).A.dim + ((χ.lower d).wheel E).X.dim :=
    (χ.layer E d).tr_exact.dim
  rw [c.dim_X,(c.lower d).dim_X] at h
  omega

section sign
variable (hn : n = 2)
local notation "L" => χ.layer E (one_dvd n)
include hn

omit [NeZero n] in
theorem sign_prime : p.val = 2 := c.pp.two_prime (by rw [hn])

omit [NeZero n] in
theorem sign_hop : Hop p n 1 := ⟨c.pp.of_dvd (one_dvd _), by rw [one_mul,c.sign_prime hn,hn]⟩

theorem sign_grows : (L).A.rank ≠ 0 := by
  have a := c.sign_hop hn
  have tiny : T p 1 ∈ both (fac p n) p.val := by
    refine mem_both.mpr ⟨1,-1,?_⟩
    rw [congrArg (Nat.cast (R := RingOf p)) (c.sign_prime hn),hn,fac,cyclotomic_two,T_one]
    norm_num
    ring
  have ad_p : ad ((L).JA p) p.val = both (fac p n) p.val := by
    rw [c.j_primitive a]
    exact le_antisymm (ad_le.mpr ⟨ad_le.mpr
        ⟨(c.tiny rfl).trans (line_le.mpr tiny),both_fst⟩,both_snd⟩)
      (both_le.mpr ⟨le_ad ad_in,ad_in⟩)
  intro zero
  have h := (c.cycled_primitive a).level (c.stage.noP_A L)
  have ha : n.totient = 1 := by rw [hn,Nat.totient_two]
  rw [ad_p,index_p c.pp,ha,pow_one,zero,pow_zero,one_mul] at h
  have sq : IsSquare p.val := h.symm ▸ AV.square_ntors_sha_of_dim_one p
    (A := (L).A) (by rw [c.dim_A]; omega)
  exact p.prop.not_isSquare sq

theorem sign_zero : χ.V E.spec = 0 :=
  by_contra fun h => c.sign_grows hn ((c.still (c.sign_hop hn)).mp h)

theorem sign :
    (W).J p = line (T p n) ∧ NoP (W).X.Sha p ∧ (W).X.rank = n := by
  have a := c.sign_hop hn
  obtain ⟨high,-,rank⟩ := (c.cycled_primitive a).positive_primitive (c.stage.noP_A L)
    (c.sign_grows hn) c.pp (c.primitive_mem a)
  change (L).JA p = _ at high
  have eq : (W).J p = line (T p n) := by
    refine le_antisymm (fun f hf => ?_) (line_le.mpr Wheel.mem_J)
    rw [mem_line,←T_prod c.pp]
    apply facs_dvd
    intro d hd
    have d' := (Nat.mem_divisors.mp hd).1
    refine ⟨c.pp.of_dvd d',?_⟩
    have hp : n.Prime := hn.symm ▸ Nat.prime_two
    rcases (Nat.dvd_prime hp).mp d' with rfl | hd
    · rw [fac_one,←T_one]; exact mem_line.mp (c.tiny rfl hf)
    · rw [hd,←mem_line,←high,c.j_primitive a]; exact le_ad hf
  refine ⟨eq,c.cycled.saturated.mp (by
    change Saturated ((W).J p); rw [eq]; exact saturated_T c.pp),?_⟩
  rw [(L).rank_eq,rank,((c.lower a.d).singleton rfl).2.2,hn,Nat.totient_two]

end sign

theorem little (h : n ≤ 2) :
    (W).J p = line (T p n) ∧ NoP (W).X.Sha p ∧ (W).X.rank = n :=
  match (show n = 1 ∨ n = 2 from by have := NeZero.pos n; omega) with
  | .inl e => c.singleton e
  | .inr e => c.sign e

theorem low (d : m ∣ n) (hm : m ≤ 2) : (W).J p ≤ line (T p m) := by
  rw [← ((c.lower d).little hm).1, c.j_lower d]
  exact le_ad

theorem low_theta (d : m ∣ n) (hm : m ≤ 2) : T p m ∣ ink p Θ :=
  (c.all_match.line_iff d).mp (c.low d hm)

theorem rank_keel (d : keel p ∣ n) : keel p ≤ (W).X.rank :=
  le_trans ((c.lower d).little (keel_le p)).2.2.ge (χ.layer E d).rank_le

end Chart

def Land (E : AV ℚ) (p q : Nat.Primes) (n : ℕ) : Prop :=
  let X := (E.bc (algebraMap ℚ (K q n))).res ℚ
  X.rank = keel p ∧ NoP X.Sha p

def Win (E : AV ℚ) (p q : Nat.Primes) := Land E p q (rise p)

theorem land_iff [NeZero n] (E : AV ℚ) (p : Nat.Primes)
    {q : Nat.Primes} (χ : Character q n) :
    Land E p q n ↔ (χ.wheel E).X.rank = keel p ∧ NoP (χ.wheel E).X.Sha p :=
  Iff.rfl

namespace Chart

variable [NeZero n] [NeZero m]
    {E : AV ℚ} {P : Biext E.toGS E.toGS} {y : E.pts ℚ}
    {q : Nat.Primes} {χ : Character q n} {Θ : Polynomial ℤ}
    (c : Chart P y p χ Θ)
local notation "W" => χ.wheel E
include c

theorem land_j (d : keel p ∣ n) : Land E p q n ↔ (W).J p = line (T p (keel p)) := by
  obtain ⟨-,hs,hr⟩ := (c.lower d).little (keel_le p)
  have e := ((χ.layer E d).clear_iff (χ.sound_layer E d) c.stage hs).symm.trans
    ((c.calm _ (χ.sound_layer E d)).clear (χ.sound_layer E d) c.stage)
  rw [hr] at e
  rw [land_iff E p χ,e,←line_le]
  exact (c.low d (keel_le _)).ge_iff_eq

variable (hn : 2 < n)
include hn

omit hn [NeZero n] in
theorem below (hn : 2 < n) : keel p ∣ n := c.pp.keel_dvd (by omega)

omit [NeZero m] in
theorem land_size (hd : m ∣ n) (lt : keel p < m)
    {z : PadicAlgCl p} (hz : IsPrimitiveRoot z m) :
    Land E p q n ↔ size m z (ink p Θ) = (p.val : ℝ)⁻¹ ^ keel p :=
  have d := c.below hn
  (c.land_j d).trans (c.all_match.test (c.low d (keel_le _)) hd
    ((keel_pow p).comparable (c.pp.of_dvd hd) lt.le) lt hz)

theorem win : Win E p q ↔ Land E p q n := by
  obtain ⟨z,hz⟩ := (rise_pow p).root
  have lt := (rise_pow p).big.mp (rise_lt p)
  have hd := c.pp.rise_dvd hn
  rw [Win, (c.lower hd).land_size (rise_lt p) dvd_rfl lt hz,c.land_size hn hd lt hz]

theorem win_theta :
    Win E p q ↔ both (T p n) (ink p Θ) = line (T p (keel p)) := by
  have d := c.below hn
  have low := c.low_theta d (keel_le _)
  obtain ⟨z,hz⟩ := c.pp.root
  have lt := c.pp.big.mp hn
  rw [c.win hn, c.land_size hn dvd_rfl lt hz,(match_self c.pp).test
    (both_le.mpr ⟨mem_line.mpr (T_dvd d),mem_line.mpr low⟩) dvd_rfl d lt hz]

omit [NeZero m] in
theorem test (hd : m ∣ n) (lt : keel p < m)
    (ι : ℂ →+* PadicAlgCl p) {z : ℂ} (hz : IsPrimitiveRoot z m) :
    Win E p q ↔ ‖ι (χ.theta E.spec z)‖ ^ m.totient = (p.val : ℝ)⁻¹ ^ keel p := by
  rw [c.win hn,c.land_size hn hd lt (hz.map_of_injective ι.injective),size,
    (c.lower hd).theta_eval (lt_of_le_of_lt (show 1 ≤ keel p from NeZero.pos (keel p)) lt) ι hz,
    χ.theta_lower _ hd hz.pow_eq_one]

theorem win_points (d : keel p ∣ n) :
    Win E p q ↔ Surjective ((χ.layer E d).Δ.onPts ℚ) ∧ NoP (W).X.Sha p := by
  let t := χ.layer E d
  have e := ((c.lower d).little (keel_le p)).2.2
  rw [c.win hn,land_iff E p χ]; nth_rw 1 [←e]
  exact and_congr_left' ⟨(c.firm t).point_eq,t.stable_of_point_eq⟩

omit hn in
theorem win_flat (hw : Win E p q) : NoP (W).X.Sha p := by
  rcases lt_or_ge 2 n with g | g
  · exact ((land_iff E p χ).mp ((c.win g).mp hw)).2
  · exact (c.little g).2.1

end Chart
end BSD.P8.Voyager

end OAI.NumberTheory.BirchSwinnertonDyer
