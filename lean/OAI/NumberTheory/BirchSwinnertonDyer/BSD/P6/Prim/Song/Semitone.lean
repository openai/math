module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Tempo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Dye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Gauge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Unram

/-! The labeled choir at finite level. -/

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
local notation "pr" => PadicInt.toZModPow

open Brand Patch _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open scoped PowerSeries.WithPiTopology

variable {τ : Branch p}

local notation "w" => (gUnit (sign τ) : Gauss ℤ)
local notation "χ" => wind τ

open CRep

variable {d : ℤ} {t m : ℕ}
local notation "M" => (t * p.val ^ m)
local notation "ι" => RingHom.toRatAlgHom e


variable {n : ℕ}
local notation "N" => (t * p.val ^ n)

private lemma chip_inv {s' : GalAbs ℚ} (hs : s' ∈ gSub) (n : ℕ) :
    chip n s'⁻¹ = (chip n s')⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← skewPaint_pos hs (chip n s'⁻¹), ← chip_mul]; simp)

variable (o : Gauge)

private lemma σ_mem : o.σ ∈ gSub :=
  (gChar_eq_one _).mp (o.kills _)

lemma norm_βσ (p : Nat.Primes) : gN (beta p o.σ) = 1 :=
  (gN_beta p (σ_mem o)).trans (o.kills _)

variable [NeZero t]

private lemma gal_dye_pos {n} [NeZero n] {s' : GalAbs ℚ} (hs : s' ∈ gSub)
    (d : ℤ) (i : Paint n) :
    s' (dye d i) = dye d (chip n s' * i) := by
  rw [gal_dye, skewPaint_pos hs, map_intCast]

namespace Meter

variable (A : Meter p e d t m)

include A in
private lemma full (hD : N = p.val^(n-m) * M)
    (h : M ∣ N) (hc : gConductor ∣ t) (i : Paint M)
    (x : refE.pts Ka) (hx : p.val^(n-m) • x = mark e i) :
    ∃ j : Paint N, dropPaint h j = i ∧ mark e j = x := by
  obtain ⟨y,rfl⟩ := lift_division (NeZero.ne _) ι (badge i) x hx
  rw [← map_nsmul, mark, (refE.mapPts_injective _).eq_iff] at hx
  obtain ⟨j,rfl,hj⟩ := badge_lift hD (dvd_mul_of_dvd_left hc _) (fun q hq =>
    dvd_mul_of_dvd_right (dvd_trans (q.prop.dvd_of_dvd_pow hq)
      (dvd_pow_self _ A.pos.ne')) _) i hx
  exact ⟨j,hj,rfl⟩

variable {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    {φ : Λ p →ₐ[ℤ_[p]] R}
local notation "up" => gMap (algebraMap ℤ_[p] (Λ p))

/-- At level n we realize a choir and the moment. -/
theorem tuning (hc : gConductor ∣ t)
    {ν : (ZMod M)ˣ →* R} (hm : Mode τ φ.toRingHom ν) (l : Module.Dual ℤ_[p] R)
    (hn : m ≤ n) (dark : ∀ i : Paint N, o.Dark (dye d i))
    {r : Paint N → GalAbs ℚ} (hr : ∀ i, r i ∈ gSub)
    (hr' : ∀ i, chip N (r i) = i)
    (x : G → Gauss (Λ p))
    (hx : ∀ g, x g = ∑ i, χ (r i) • up
      (o.k p (rest g) (dye d i) • (beta p (r i))⁻¹.val)) (h : ℕ) :
    ∃ (C : Choir p e t m n (mark e) (fun i : Paint M => l (ν (gN i.val))) (beta p o.σ) (Paint N))
     (k : G → Paint N → ℤ_[p]),
      HasRoot e C.τ (C.gated A.score) (fun g i => pr h (k g i)) ∧
      ∀ g j, l (φ (strike τ (x g) j)) = C.moment w (k g) j := by
  have hD : N = p.val^(n-m) * M := by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hn]
  have hd : M ∣ N := mul_dvd_mul_left _ (pow_dvd_pow _ hn)
  have ht : p.val^n ∣ N := dvd_mul_left ..
  have norm : gN (chip M o.σ).val = 1 := by
    rw [val_chip, gN_betaMod M (σ_mem o)]
    exact o.kills _
  have v (i) : redLabel p n (beta p (r i)) = (dropPaint ht i).val := by
    conv_rhs => rw [← hr' i, dropPaint_chip, val_chip]
    exact redLabel_beta ..
  let C : Choir p e t m n (mark e) (fun i : Paint M => l (ν (gN i.val))) (beta p o.σ) (Paint N) := {
    tail := dropPaint hd
    τ := fun g => Equiv.mulLeft (chip N (rest g))⁻¹
    tail_τ := fun g i => by rw [Equiv.coe_mulLeft, map_mul, map_inv, dropPaint_chip, A.chip_eq, inv_one, one_mul]
    val := mark e
    steady := fun g i => by rw [gal_mark (A.fixes g), Equiv.coe_mulLeft, mul_inv_cancel_left]
    scale := fun i => by rw [mark, mark, ← map_nsmul, badge_drop hD]
    inj := (refE.mapPts_injective ι).comp badge_injective
    full := A.full hD hd hc
    v := fun i => beta p (r i)
    tone := fun i => by
      rw [mark, ← map_nsmul, badge_drop (show N = t * p.val^n from rfl),
          note_def, ← val_redLabel, v]
      rfl
    π := Equiv.mulLeft (chip N o.σ)
    π_τ := fun _ _ => mul_left_comm ..
    π_wt := fun i => by
      rw [Equiv.coe_mulLeft, map_mul, dropPaint_chip, Subgroup.coe_mul, map_mul, norm, one_mul]
    π_v := fun i => by
      rw [map_mul, v, v, Equiv.coe_mulLeft, map_mul, dropPaint_chip, Subgroup.coe_mul, val_chip,
          redLabel_beta]
  }
  refine ⟨C, fun g i => o.k p (rest g) (dye d i), ?_, fun g =>
    C.strike_eq τ l (hx g) (fun i => by
      change l (φ.toRingHom _) = l (ν (gN (dropPaint hd i).val))
      rw [hm.chip (hr i), ← dropPaint_chip hd, hr'])⟩
  refine ⟨fun i => e (o.root p (dye d i) h), fun i => ?_, fun g i => ?_⟩
  · have v' (i : Paint N) : e (dye d i) = A.score.val (mark e i) := map_thetaQ d ι _
    rw [← map_pow, o.root_pow, o.D_apply, gal_dye_pos (σ_mem o),
      gal_dye_pos (gSub.inv_mem (σ_mem o)), chip_inv (σ_mem o),
      map_div₀, map_pow, map_mul, v', v', v']
    rfl
  · have a : (rest g)⁻¹ (dye d i) = dye d (C.τ g i) := by
      rw [gal_dye_pos (gSub.inv_mem (A.fixes g)), chip_inv (A.fixes g)]
      rfl
    rw [gal_e, ← a, Gauge.k_rule p (dark i), map_mul, ← map_pow, Soule.eps_def]

end Meter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
