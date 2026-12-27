module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Lines
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Bow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Norm

/-! Local evaluation with notation adapted to theta. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song

open Common Filter Function Topology
open scoped LocalNorm

variable [Palette] {p : Nat.Primes}
    {K : Type} [NontriviallyNormedField K] [LocalFld K]
    {e : AlgebraicClosure ℚ →+* AlgebraicClosure K}

local notation "Ka" => AlgebraicClosure K
local notation "G" => GalAbs K
local notation "rest" => GalAbs.ratRest e
local notation "O" => Gauss ℤ_[p]
local notation "T" => P4.MatRep.toCRep (refE.cof.over p e)
local notation "gal" g:max => AlgEquiv.restrictScalars ℚ (g : G)

open Brand Patch _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open scoped PowerSeries.WithPiTopology

variable {τ : Branch p}

local notation "w" => (gUnit (sign τ) : Gauss ℤ)
local notation "χ" => wind τ

open CRep

variable {d : ℤ} {t m : ℕ}
local notation "M" => (t * p.val ^ m)
local notation "ι" => RingHom.toRatAlgHom e


variable (p e d t m) in
/-- An adequate coarse level and ambient local field. -/
structure Meter extends Bow p e d where
  into : Nonempty (Ka →ₐ[ℚ] ℂ)
  mild : Mild d
  pos : 0 < m
  prime : (gNorm d).Coprime M
  tame : ∃ q : Nat.Primes, p ≠ q ∧ q.val ∣ t
  chip_eq (g : G) : chip M (rest g) = 1

theorem eventually_meter (p : Nat.Primes) (warp : Warp p)
    (hd : Mild d) (hm : 0 < m)
    (hp : (gNorm d).Coprime (t * p.val^m))
    (ht : ∃ q : Nat.Primes, p ≠ q ∧ q.val ∣ t) :
    ∀ᶠ K : Port p in atTop, Nonempty (@Meter _ p K inferInstance inferInstance K.emb d t m) := by
  have h : ∀ᶠ g in 𝓝 1, chip (t * p.val^m) g = 1 := by
    simpa using (IsLocallyConstant.iff_eventually_eq _).mp (lc_chip (t * p.val^m)) 1
  filter_upwards [eventually_bow p hd.ne, Port.eventually_res p h] with K hb hr
  obtain ⟨b⟩ := hb
  exact ⟨⟨b, ⟨(warp.iso.toRingHom.comp K.prolong.toRingEquiv.toRingHom).toRatAlgHom⟩,
    hd, hm, hp, ht, hr⟩⟩

variable (e) in
def mark {n : ℕ} (a : Paint n) := refE.mapPts ι (badge a)

lemma gal_mark {n : ℕ} [NeZero n] {g : G} (hg : rest g ∈ gSub) (a : Paint n) :
    gal g • mark e a = mark e (chip n (rest g) * a) := by
  refine Eq.trans (refE.mapPts_galRestrict ι g _).symm ?_
  erw [gal_badge, skewPaint_pos hg]
  rfl

namespace Meter

variable (A : Meter p e d t m)

def score : Score A.toRod where
  modulus := gNorm d
  val := theta d ι
  gal_eq g _ _ := by
    refine (theta_gal ι (gal g).toAlgHom ι (rest g) (gal_e g) _ _).trans ?_
    rw [map_intCast]; rfl
  unit := A.theta_unit _
  dist k _ hx :=
    theta_norm_nat A.into ι A.mild (NeZero.ne _)
      ((A.prime.of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ A.pos.ne') _)).pow_right _)
      (fun hh => hx (by rw [hh]; exact A.H.zero_mem))

variable [NeZero t]

private lemma safe (i : Paint M) : A.score.modulus • mark e i ∉ A.H := by
  obtain ⟨q,hq,ht⟩ := A.tame
  exact A.badge_safe hq (dvd_mul_of_dvd_left ht _) A.prime i

include A in
private lemma delta_exists (τ : Branch p) (a : Paint M) :
    ∃ u : K, algebraMap K Ka u = e (delta τ d a) := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) _).mpr
  intro g
  rw [gal_e, delta_pos (A.fixes g), A.chip_eq, one_mul]

private lemma line [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {wt : Paint M → ℤ_[p]} {b : Oˣ} {z : (T).Z1}
    (hz : Forecast A.score t m (mark e) wt b w z)
    (hb : gN b = 1)
    {v : Paint M → K} (hv : ∀ i, algebraMap K _ (v i) = e (delta τ d i))
    (P : refE.boundedOver K) :
    (↑M : ℚ_[p]) * (refE.keelZ p e (H1.mk z) P.val : ℚ_[p]) =
      -(chord b : ℚ_[p]) * ∑ i, (wt i : ℚ_[p]) *
          Algebra.trace ℚ_[p] K (v i * breath K P) := by
  obtain ⟨n,hn,hu⟩ := A.strike P
  have hf (g : G) (i : Paint M) : gal g • mark e i = mark e i := by
    rw [gal_mark (A.fixes g), A.chip_eq, one_mul]
  have hk (i : Paint M) : M • mark e i = 0 := by
    rw [mark, ← map_nsmul, (smul_badge_eq_zero ..).mpr dvd_rfl, map_zero]
  let D i := v i * (n • breath K P)
  have ans := hz.cadence hb A.safe hf (NeZero.pos _) hk _ hu.mem
    (D := D) (fun a ha => by
      constructor
      · unfold Score.Quiet Beat.move
        rw [ha]
        exact hu.close w
      intro i
      unfold Score.HasRate Beat.move
      unfold D
      rw [ha, map_mul, hv, delta, map_mul, mul_comm (e (gEmbed _)), mul_assoc]
      have he : e (dthetaQ d (badge i)) = dtheta d ι (mark e i) := map_dthetaQ d ι _
      rw [he]
      exact hu.lim w _ (A.safe i))
  rw [eq_div_iff (pow_ne_zero _ (NeZero.ne _)), map_nsmul, nsmul_eq_mul, PadicInt.coe_mul,
      PadicInt.coe_natCast, finsum_eq_sum_of_fintype] at ans
  simp only [D, mul_smul_comm, map_nsmul, ← Finset.smul_sum] at ans
  rw [nsmul_eq_mul] at ans
  apply mul_left_cancel₀ (show (n : ℚ_[p]) ≠ 0 by exact_mod_cast hn.ne')
  rw [Nat.cast_mul, Nat.cast_pow]
  linear_combination ans

variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] [TopologicalSpace R]
    [IsModuleTopology ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.Free ℤ_[p] R]
    {φ : Λ p →ₐ[ℤ_[p]] R}
    {ν : (ZMod (t * p.val^m))ˣ →* R} {ψ : R →+* ℂ}
    {z : GalAbs ℚ → refE.cofShape → Λ p}

theorem sings [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hφ : Continuous φ) (hz : Continuous z) (law : Law (refE.gear p χ) z)
    (h : Mode τ φ.toRingHom ν)
    {j : Warp p}
    (base : ∀ x : ℤ_[p], ψ (algebraMap ℤ_[p] R x) = j.base x)
    {b : Oˣ} (hb : gN b = 1)
    (play : ∀ l (c : (T).Z1), Line φ z l c →
      Forecast A.score t m (mark e) (fun i : Paint M => l (ν (gN i.val))) b w c) :
    Sings j e τ d (ψ.toMonoidHom.comp ν) (j.base (chord b))
      (rinse (ψ.comp φ.toRingHom) z) := by
  have triv (g : G) : φ (χ (rest g)) = 1 :=
    (h.chip (A.fixes g)).trans (by rw [A.chip_eq, Subgroup.coe_one, map_one, map_one])
  choose v hv using A.delta_exists τ
  apply sings_of_lines hφ hz law triv base hv
  exact fun l c hc => A.line (play l c hc) hb hv

end Meter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
