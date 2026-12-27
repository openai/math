module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Semitone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Verse

/-! Critical interpolation of the theta class. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song

open Common Filter Function Topology
open scoped LocalNorm

variable [Palette] {p : Nat.Primes}
    {K : Type} [NontriviallyNormedField K] [LocalFld K]
    {e : AlgebraicClosure ℚ →+* AlgebraicClosure K}

local notation "rest" => GalAbs.ratRest e
local notation "T" => P4.MatRep.toCRep (refE.cof.over p e)

open Brand Patch _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open scoped PowerSeries.WithPiTopology

variable {τ : Branch p}

local notation "s" => sign τ
local notation "w" => (gUnit (sign τ) : Gauss ℤ)
local notation "χ" => wind τ

open Cant

variable (o : Gauge) {d : ℤ} {t m : ℕ}
local notation "M" => (t * p.val ^ m)
local notation "ι" => algebraMap ℤ_[p] (Λ p)

private lemma packet_form {n : ℕ} [NeZero n] (g : Γ) :
    packet ι o (cyclic τ) d n g = ∑ i : Paint n, χ (Cant.read i) •
      gMap ι (o.k p g (dye d i) • (beta p (Cant.read i))⁻¹.val) := by
  rw [pkt]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cyclic_pos τ (read_mem i), up, RingHom.comp_apply, gMap_smul, Algebra.smul_def,
      Algebra.smul_def]
  ring

variable [NeZero t]
variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] [TopologicalSpace R]
    [IsModuleTopology ℤ_[p] R]
    {φ : Λ p →ₐ[ℤ_[p]] R}

private theorem forecast (ha : Fits p d t)
    (hφ : Continuous φ) {μ : (ZMod M)ˣ →* R} (hm : Mode τ φ.toRingHom μ)
    (A : Meter p e d t m)
    (l : Module.Dual ℤ_[p] R) (z : (T).Z1)
    (hz : Line φ (plain τ o d t) l z) :
    Forecast A.score t m (mark e) (fun i : Paint M => l (μ (gN i.val))) (beta p o.σ) w z := by
  intro h
  obtain ⟨U,hU,H⟩ := cushion τ hφ l h
  filter_upwards [eventually_ge_atTop m, uniform ι o (cyclic_sight τ t) ha U hU]
    with n hn close
  have d' : Good d (t*p.val^n) := ha.good n
  obtain ⟨C,k,r,c⟩ := A.tuning o ha.base hm l hn (dark o d') read_mem chip_read
    (fun g => packet ι o (cyclic τ) d (t*p.val^n) (rest g))
    (fun _ => packet_form o _) h
  refine ⟨_,inferInstance,C,k,r,fun g j => ?_⟩
  rw [hz, ← c]
  exact H _ _ (close (rest g)) j

private lemma factor_blue : factor (blue p) o = chord (beta p o.σ) := by
  have h := Cant.σ_mem o
  have hi := (blue p).inverse h
  rw [blue_pos p h] at hi
  have hi' : (blue p).val o.σ⁻¹ = (beta p o.σ).val := (beta p o.σ)⁻¹.isUnit.mul_right_inj.mp
    (hi.trans (by simp))
  apply FaithfulSMul.algebraMap_injective ℤ_[p] (Gauss ℤ_[p])
  rw [factor_in, blue_pos p h, hi', chord_cast (norm_βσ o p), add_comm]

private lemma scalar {j : Warp p} {f : Λ p →+* ℂ} (hf : EC.Test p χ j f) :
    f (sqr s * factor (cyclic τ) o * interval τ d) =
      gArch w ^ 2 * j.base (chord (beta p o.σ)) *
        ((d : ℂ)^2 - d * (f (χ (frank d)))⁻¹) := by
  have e : (sqr s : ℂ) = gArch w ^ 2 := by
    rw [← map_intCast gArch, sqr_eq (sign_cases τ), map_pow]
  have i (g) : f (χ g⁻¹) = (f (χ g))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one])
  rw [cyclic_factor, map_mul, map_mul, map_intCast, e, hf.comm, factor_blue, interval,
    map_sub, map_pow, map_mul, map_intCast, i, mul_comm _ (d : ℂ)]

omit [Palette] in
private lemma places (hm : 0 < m) (q) : q ∈ arena p t ↔ q.val ∣ M := by
  rw [mem_arena, or_comm, q.prop.dvd_mul]
  apply or_congr Iff.rfl
  exact ⟨fun h => h ▸ dvd_pow_self _ hm.ne', fun h => Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp (q.prop.dvd_of_dvd_pow h))⟩

theorem strophe (ha : Fits p d t)
    (ht : ∃ q : Nat.Primes, q.val ∣ t ∧ q ≠ p) :
    refE.Verse (vane s) p χ (arena p t)
      (sqr s * factor (cyclic τ) o * interval τ d) (plain τ o d t) := by
  intro j f hf
  rw [scalar o hf]
  cases hf with
  | mk φ hφ finite ψ base =>
    obtain ⟨m,hm,μ,h⟩ := mode τ φ.toRingHom finite t
    have h' : Mode τ (ψ.comp φ.toRingHom) (ψ.toMonoidHom.comp μ) :=
      fun g => congrArg ψ (h g)
    have hd : Good d (t * p.val^m) := ha.good m
    apply pass h' (places hm) hd.base (stamp_frank hd.main) hd.mild hd.clean
    obtain ⟨q,hq,ne⟩ := ht
    have rel := plain_relative τ o ha
    filter_upwards [eventually_meter p j hd.mild hm hd.clean ⟨q,Ne.symm ne,hq⟩] with K hK
    obtain ⟨A⟩ := hK
    exact A.sings hφ rel.continuous rel.law h base (norm_βσ o p) (forecast o ha hφ h A)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
