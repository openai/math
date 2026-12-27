module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Role
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.ArtinAPI

/-!
# Lighting augmented components
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

open scoped West

open Duplex Brand
open PowerSeries
open scoped PowerSeries.WithPiTopology
variable {p : Primes}
local notation "L" => Λ p
local notation "Z" => ℤ_[p]
local notation "YZ" => PowerSeries Z
local notation "YL" => PowerSeries L


variable (hp : p.val ≠ 2) (τ : Branch p) {χ : Ch p}

variable {o : Gauge}

/-- z ↦ factor at σ; normalized nonzero divisor for readings. -/
def diff (χ : Ch p) : O p :=
  2 - (χ.val gIU).val - (χ.val (gIU⁻¹)).val

theorem diff_eq (χ : Ch p) :
    diff χ = algebraMap Z (O p) (1 - (χ.val gIU).val).norm := by
  have e : star (χ.val gIU).val = (χ.val (gIU⁻¹)).val :=
    congrArg Units.val ((ch_star χ _).symm.trans (by simp))
  have d : (χ.val gIU).val * (χ.val (gIU⁻¹)).val = 1 :=
    congrArg Units.val (show χ.val gIU * χ.val (gIU⁻¹) = 1 by rw [← map_mul, mul_inv_cancel, map_one])
  rw [diff,gN_in,star_sub,star_one,e]
  linear_combination -d

include hp in
theorem norm_unit (hχ : χ.val gIU ≠ 1) : IsUnit (1 - (χ.val gIU).val).norm := by
  rw [← QuadraticAlgebra.isUnit_iff_norm_isUnit]
  simpa using (ch_apart hp χ gN_gIU hχ).neg

theorem rotor_lit (hr : betaMod p o.σ = gIU) :
    factor (close hp τ χ) o = (1 - (χ.val gIU).val).norm := by
  rw [factor,close_pos hp τ χ (σ_mem o),hr]

theorem pull_unit {R S : Type} [CommRing R] [CommRing S]
    [TopologicalSpace R] [TopologicalSpace S] [Tight R] [Tight S]
    {f : R →+* S} {x : R} (h : IsUnit (f x)) : IsUnit x :=
  (Tight.isLocalHom f).map_nonunit x h

theorem glows {g} (hg : g ∈ gSub) (hc : cyc ℚ p g = 1) (hi : betaMod p g = gIU)
    (hχ : χ.val gIU ≠ 1) :
    IsUnit (1 - (point (part hp τ χ) none).val g).norm := by
  have h : IsUnit (1 - gMap (glide p) ((part hp τ χ).val g)).norm := by
    have e := close_pos hp τ χ hg
    rw [close,run,bow_duo,wind_apply,gal_apply,hc,map_one,Units.val_one,
      map_one,map_one,one_mul,hi] at e
    rw [e]
    exact norm_unit hp hχ
  rw [← map_one (gMap (glide p)), ← map_sub, norm_gMap] at h
  rw [point_none, Tint.move_val, ← map_one (gMap constantCoeff), ← map_sub, norm_gMap]
  exact (pull_unit h).map _

theorem lit (hr : betaMod p o.σ = gIU) (hχ : χ.val gIU ≠ 1) :
    IsUnit (factor (point (part hp τ χ) none) o) :=
  glows hp τ (σ_mem o) (o.kills _) hr hχ

include hp in
private theorem inertia_quarter : ∃ g ∈ (ratPlace evenPrime).inertia,
    g ∈ gSub ∧ betaMod p g = gIU := by
  obtain ⟨σ,h⟩ := exists_shadow _ _ (p_sheet evenPrime 1)
  obtain ⟨t,ht,e⟩ := ray_i_two hp (p_sheet evenPrime 1)
  obtain ⟨v,hv,d⟩ : ∃ v ∈ (sheet evenPrime 1).inertia, skewU σ (ray p v) = gIU := by
    by_cases hg : σ ∈ gSub
    · exact ⟨t,ht,by rw [skewU_pos hg,e]⟩
    exact ⟨_,inv_mem ht,by rw [map_inv,e,map_inv,skewU_neg hg,show star (gIU : GLabel p) = gIU⁻¹ by simp,inv_inv]⟩
  refine ⟨_,(h.inertia v).mpr hv,(conjugate_gaussGal σ _).mp ⟨_,rfl⟩,?_⟩
  rwa [betaMod_conjugate _ _ (gaussGal_mem _), ← ray_apply]

theorem part_light (hr : betaMod p o.σ = gIU) (hχ : χ.val gIU ≠ 1) :
    Light (point (part hp τ χ) none) o where
  factor_ne := (lit hp τ hr hχ).ne_zero
  shaded q hq ne := by
    have : q = evenPrime := Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop Nat.prime_two).mp
      (q.prop.dvd_of_dvd_pow (show q.val ∣ 2^2 by rwa [gConductor_ref] at hq)))
    subst q
    obtain ⟨g,hg,hm,hi⟩ := inertia_quarter hp
    have hc := κ_quiet p evenPrime (by simpa) g hg
    exact ⟨_,hg,by rw [rep_det_pos _ hm hc]; exact (glows hp τ hm (Units.ext hc) hi hχ).ne_zero⟩

variable {u : Gauss ℤ}
local notation "ι" => algebraMap Z (O p)

theorem toll_trace_eq (hu : Quarter p u) :
    gTrace (toll (close hp τ χ) u) =
      (1 - (χ.val gIU).val).norm + 2 * (gNorm u - 1) := by
  have r := stamp_frank hu.clean.main
  have he : betaMod p (frank u) = gIU := by
    rw [← redLabelOne_beta]
    exact Units.ext (by rw [val_redLabelOne,r.beta p hu.clean.coprime,gRedOne_cast,hu.rot,val_gIU])
  have hi : betaMod p (frank u)⁻¹ = gIU⁻¹ := by
    have h := betaMod_mul p (frank u) (frank u)⁻¹
    rw [mul_inv_cancel,betaMod_one,he,skewU_pos r.mem] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  apply (QuadraticAlgebra.algebraMap_inj (R := Z)).mp
  rw [gTrace_in,toll,close_pos hp τ χ (inv_mem r.mem),hi,star_sub,star_natCast,
    show star (χ.val (gIU⁻¹)).val = (χ.val gIU).val from
      congrArg Units.val ((ch_star χ _).symm.trans (by simp)),
    map_add,map_mul,map_ofNat,← diff_eq,map_sub,map_natCast,map_one,diff]
  ring

theorem rent_rotor (hu : Quarter p u) (hr : betaMod p o.σ = gIU) :
    ι (rent o (close hp τ χ) u 1) = diff χ *
      (2 * gNorm u - (χ.val gIU).val - (χ.val (gIU⁻¹)).val) := by
  rw [rent, rotor_lit hp τ hr, map_one,one_mul,toll_trace_eq hp τ hu,map_mul,← diff_eq,
    map_add, ← diff_eq,map_mul,map_ofNat,map_sub,map_natCast,map_one,diff]
  ring

theorem rent_unit (hu : Quarter p u) (hr : betaMod p o.σ = gIU)
    (hχ : χ.val gIU ≠ 1) :
    IsUnit (rent o (close hp τ χ) u 1) := by
  have e : (gNorm u : ZMod p) = 1 := by rw [← norm_gCast_eq, hu.rot,norm_gI]
  rw [rent, rotor_lit hp τ hr,map_one,one_mul,toll_trace_eq hp τ hu]
  refine (norm_unit hp hχ).mul ?_
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod,RingHom.mem_ker,
    map_add,map_mul,map_sub PadicInt.toZMod,map_natCast,map_one,e,sub_self,mul_zero,add_zero]
  exact ((norm_unit hp hχ).map _).ne_zero

theorem part_gift (hr : betaMod p o.σ = gIU) (hχ : χ.val gIU ≠ 1) :
    Nonempty (Gift τ (part hp τ χ) o 1) := by
  obtain ⟨u,hu⟩ := quarter_exists hp
  refine sing_unit τ (part_seed hp τ χ) (part_light hp τ hr hχ) hu.clean (w := 1)
    (pull_unit (f := bow) ?_)
  rw [move_rent]
  exact rent_unit hp τ hu hr hχ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
