module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Orbit
import Mathlib.Topology.Algebra.Group.Units

/-!
# Construction of the full Iwasawa algebra
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open BSDSpec.Kato
open P6
open Brand hiding Λ reduce
open Nat (Primes)
open Function
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

open Patch MonoidAlgebra

namespace Assemble

variable (p)

/-- Work with Λ[Δ], identifying 1+X with ψ(γ). -/
abbrev Hub := MonoidAlgebra (Λ p) (Δ p)

local instance : TopologicalSpace (Hub p) := moduleTopology (Λ p) _
local instance : T2Space (Hub p) := Tight.t2_module (Λ p) _
local instance : CompactSpace (Hub p) := Tight.compact_module (Λ p) _
local instance : IsTopologicalRing (Hub p) := IsModuleTopology.isTopologicalRing (Λ p) _
local instance : IsNoetherianRing (Hub p) := IsNoetherianRing.of_finite (Λ p) _

def scalar : Λ p →ₐ[ℤ_[p]] Hub p := IsScalarTower.toAlgHom _ _ _

lemma scalar_apply (x) : scalar p x = single 1 x := rfl

lemma continuous_scalar : Continuous (scalar p) :=
  continuous_compact (Λ p) (scalar p).toRingHom

local instance : ContinuousSMul ℤ_[p] (Hub p) := by
  constructor
  simp only [Algebra.smul_def]
  exact ((continuous_compact (Λ p) (algebraMap ℤ_[p] (Hub p))).comp continuous_fst).mul
    continuous_snd

def gen : ℤ_[p]ˣ →* Hub p :=
  ((scalar p).toMonoidHom.comp
    ((Units.coeHom _).comp ((groupLike p).comp (Brand.index p)))) *
  ((MonoidAlgebra.of _ _).comp (Brand.reduce p))

lemma gen_apply (a) : gen p a =
    scalar p (groupLike p (Brand.index p a)).val * single (Brand.reduce p a) 1 := rfl

lemma gen_single (a) :
    gen p a = single (Brand.reduce p a) (groupLike p (Brand.index p a)).val := by
  rw [gen_apply, scalar_apply, single_mul_single, one_mul, mul_one]

lemma continuous_gen : Continuous (gen p) :=
  ((continuous_scalar p).comp (Units.continuous_val.comp
    ((continuous_groupLike p).comp (continuous_index p)))).mul
    ((continuous_of_discreteTopology (f := MonoidAlgebra.of _ _)).comp (continuous_ρ p _))

lemma gen_teich (d) : gen p (teich p d) = single d 1 := by simp [gen_single]

lemma gen_gamma :
    gen p (γ p) = scalar p (1 + PowerSeries.X) := by rw [gen_single, scalar_apply]; simp

lemma finite_ext {R : Type} [CommRing R] [Algebra ℤ_[p] R] [Finite R]
    (f g : Hub p →ₐ[ℤ_[p]] R)
    (h : ∀ a, f (gen p a) = g (gen p a)) : f = g := by
  let : TopologicalSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  have k : (f.comp (scalar p)).toRingHom = (g.comp (scalar p)).toRingHom := by
    refine lambda_ext (finite_lc _).continuous (finite_lc _).continuous ?_
    have hx := h (γ p)
    rw [gen_gamma, map_add (scalar p), map_one, map_add, map_add, map_one, map_one] at hx
    exact add_left_cancel hx
  have k' (x) : f (scalar p x) = g (scalar p x) := DFunLike.congr_fun k x
  refine AlgHom.ext fun x => ?_
  rw [← x.sum_coeff_single, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show single d (x.coeff d) = scalar p (x.coeff d) * gen p (teich p d) by
    rw [gen_teich, scalar_apply, single_mul_single, one_mul, mul_one]]
  rw [map_mul, map_mul, k', h]

lemma deck_extension {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    {n : ℕ} (ν : Deck p n →* R) :
    ∃ f : Hub p →ₐ[ℤ_[p]] R, ∀ a, f (gen p a) = ν (reduce p n a) := by
  let cast := ZMod.unitsMap (pow_dvd_pow p.val (Nat.le_add_left n (rad p)))
  let χ := ν.comp cast
  let u := ρ p (rad p + n)
  let ζ := χ (u (γ p))
  have hz : ζ ^ (p.val ^ n) = 1 := by
    dsimp only [ζ, u]
    rw [← map_pow, ← order_γ p n, pow_orderOf_eq_one, map_one]
  let f : Λ p →ₐ[ℤ_[p]] R :=
    {orbit p (algebraMap _ _) ζ hz with commutes' := orbit_C p _ _ hz}
  have hprincipal (x) : f (groupLike p x).val = χ (u (principal p x)) := by
    rw [show u (principal p x) = _ from ρ_principal p n x.toAdd, map_pow]
    exact orbit_groupLike p (algebraMap _ _) ζ hz x
  refine ⟨combine f (χ.comp (u.comp (teich p))), fun a => ?_⟩
  rw [gen_single, combine_single, hprincipal]
  rw [MonoidHom.comp_apply χ, MonoidHom.comp_apply u, mul_comm, ← map_mul, ← map_mul, multiply]
  exact congrArg ν (cast_ρ p (Nat.le_add_left ..) a)

def π (n) := (deck_extension p (deckLift p n)).choose
lemma π_gen (n a) : π p n (gen p a) = deckLift p n (reduce p n a) :=
  (deck_extension p (deckLift p n)).choose_spec a

lemma π_surj (n) : Surjective (π p n) := fun x =>
  layer_span (π p n).toLinearMap.range
    (fun a => ⟨_, (π_gen p n a).trans (deckLift_reduce ..)⟩) x

lemma π_step {m n} (h : m ≤ n) (x) :
    layerStep p h (π p n x) = π p m x := by
  refine DFunLike.congr_fun (finite_ext p ((layerStep p h).comp (π p n)) (π p m) ?_) x
  intro a
  rw [AlgHom.comp_apply, π_gen, layerStep_lift, π_gen]

lemma via_π {R : Type} [CommRing R] [Algebra ℤ_[p] R] [Finite R]
    (f : Hub p →ₐ[ℤ_[p]] R) :
    ∃ n, ∃ g : Layer p n →ₐ[ℤ_[p]] R, g.comp (π p n) = f := by
  obtain ⟨n, g, h⟩ := through_layer (f.toMonoidHom.comp (gen p))
    ((finite_lc f.toRingHom).comp_continuous (continuous_gen p))
  refine ⟨n, g, finite_ext p _ _ fun a => ?_⟩
  rw [AlgHom.comp_apply, π_gen]
  exact h a

lemma π_inj {x y} (h : ∀ n, π p n x = π p n y) : x = y := by
  refine sub_eq_zero.mp (net_separate (Λ p) _ (fun k => ?_))
  let ι := Ideal.Quotient.mkₐ ℤ_[p] (net (Λ p) (Hub p) k)
  have := finite_net (Λ p) (Hub p) k
  obtain ⟨n, g, hg⟩ := via_π p ι
  change ι (x - y) = 0
  rw [← hg, map_sub, AlgHom.comp_apply, AlgHom.comp_apply, h, sub_self]

def label (n : ℕ) : Hub p →ₐ[ℤ_[p]] Labels p n :=
  (deck_extension p (MonoidAlgebra.of ℤ_[p] (Deck p n))).choose

lemma label_gen (n a) :
    label p n (gen p a) = single (reduce p n a) 1 :=
  (deck_extension p (MonoidAlgebra.of ℤ_[p] (Deck p n))).choose_spec a

lemma label_cont (n g) :
    Continuous fun x => (label p n x).coeff g := by
  let := moduleTopology ℤ_[p] (Labels p n)
  exact (continuous_labels_coeff p n g).comp
    (continuous_compact ℤ_[p] (label p n).toRingHom)

def tower : Tower p where
  Ω := Hub p
  π := π p
  step := layerStep p
  step_spec h a := by rw [layerStep_single, map_one]
  step_π := π_step p
  lc_π n := finite_lc (π p n).toRingHom
  surj_π := π_surj p
  separate := π_inj p
  ψ := (gen p).toHomUnits
  continuous_ψ := Units.continuous_iff.mpr
    ⟨continuous_gen p, (continuous_gen p).comp continuous_inv⟩
  π_ψ n a := (π_gen p n a).trans (deckLift_reduce ..)
  evalLabel := label p
  continuous_evalLabel := label_cont p
  evalLabel_ψ := label_gen p

variable {p}

def ray (τ : Branch p) : Δ p →* Λ p :=
  PowerSeries.C.toMonoidHom.comp ((Units.coeHom _).comp (turn τ))

lemma ray_eq {τ σ : Branch p} {d : Δ p}
    (h : ray τ d = ray σ d) : turn τ d = turn σ d :=
  Units.ext (PowerSeries.C_injective h)

def cut (τ : Branch p) : Hub p →ₐ[ℤ_[p]] Λ p :=
  combine (AlgHom.id _ _) (ray τ)

lemma cut_single (τ : Branch p) (d x) :
    cut τ (single d x) = x * ray τ d := combine_single ..

lemma cut_scalar (τ : Branch p) (x) :
    cut τ (scalar p x) = x := by
  rw [scalar_apply, cut_single, map_one, mul_one]

lemma cut_gen (τ : Branch p) (a) :
    cut τ (gen p a) = (Brand.char τ a).val := by
  rw [gen_single, cut_single, mul_comm, val_char]
  rfl

lemma sum_zero_of_rotate {I R : Type} [Fintype I] [CommRing R] [IsDomain R]
    (e : Equiv.Perm I) (c : R) (f : I → R)
    (h : ∀ i, f (e i) = f i * c) (ne : c ≠ 1) : ∑ i, f i = 0 := by
  have hm : (∑ i, f i) * c = (∑ i, f i) * 1 := by
    rw [mul_one, Finset.sum_mul]
    exact (Finset.sum_congr rfl (fun i _ => (h i).symm)).trans (Equiv.sum_comp e f)
  by_contra hn
  exact ne (mul_left_cancel₀ hn hm)

lemma sum_ray {d : Δ p} (ne : d ≠ 1) :
    ∑ τ, ray τ d = 0 := by
  let i : Branch p := ((1 : ℕ) : Branch p)
  refine sum_zero_of_rotate (Equiv.addRight i) (ray i d) _ (fun τ => ?_) (fun h => ?_)
  · change PowerSeries.C (turn (τ + i) d).val = _
    rw [turn_add, Units.val_mul, map_mul]
    rfl
  · apply ne
    have e : turn i d = 1 :=
      Units.ext (PowerSeries.C_injective (by simpa using! h))
    rw [turn_nat, pow_one] at e
    exact teich_inj p (by rw [e, map_one])

lemma sum_cut (x : Hub p) :
    ∑ τ, cut τ x = (period p : Λ p) * x.coeff 1 := by
  have expand : ∑ d, single d (x.coeff d) = x := by ext; simp
  calc
    ∑ τ, cut τ x
      = ∑ τ, ∑ d, x.coeff d * ray τ d := Finset.sum_congr rfl fun τ _ => by
        simp_rw [← cut_single]; rw [← map_sum, expand]
    _ = _ := by
      rw [Finset.sum_comm, Fintype.sum_eq_single 1]
      · simp only [map_one, mul_one, Finset.sum_const, Finset.card_univ,
          Branch, ZMod.card, nsmul_eq_mul]
      · intro d h
        rw [← Finset.mul_sum, sum_ray h, mul_zero]

lemma cut_inj {x y : Hub p} (h : ∀ τ, cut τ x = cut τ y) : x = y := by
  have nz : (period p : Λ p) ≠ 0 := by
    intro hzero
    have h' := congrArg PowerSeries.constantCoeff hzero
    rw [map_natCast, map_zero] at h'
    exact (Nat.cast_ne_zero.mpr (period_pos p).ne') h'
  ext d : 2
  have e := show
      (∑ τ, cut τ (single d⁻¹ 1 * x)) = (∑ τ, cut τ (single d⁻¹ 1 * y)) from
    Finset.sum_congr rfl fun τ _ => by rw [map_mul, map_mul, h]
  rw [sum_cut, sum_cut] at e
  simpa only [coeff_single_mul_apply, inv_inv, mul_one, one_mul] using mul_left_cancel₀ nz e

def token (τ : Branch p) : Hub p :=
  ∑ d, single d (ray τ d⁻¹)

lemma cut_token (τ : Branch p) :
    cut τ (token τ) = period p := by
  have h (d) : cut τ (single d (ray τ d⁻¹)) = 1 := by
    rw [cut_single, ← map_mul, inv_mul_cancel, map_one]
  simp only [token, map_sum, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, card_Δ]

lemma cut_token_ne {σ τ : Branch p} (ne : σ ≠ τ) :
    cut σ (token τ) = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, ray σ d ≠ ray τ d := by
    by_contra! h
    exact ne (turn_injective p (MonoidHom.ext fun d => ray_eq (h d)))
  simp only [token, map_sum, cut_single]
  refine sum_zero_of_rotate (Equiv.mulRight d) (ray τ d⁻¹ * ray σ d) _ ?_ ?_
  · intro x
    change ray τ (x * d)⁻¹ * ray σ (x * d) = _
    rw [mul_inv, map_mul, map_mul]
    ac_rfl
  · intro e
    apply hd
    have h := congrArg (fun x => ray τ d * x) e
    rwa [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, mul_one] at h

lemma ready (p : Primes) : Nonempty (Split p) := by
  have : (period p : Λ p) ∣ 2 := by
    by_cases h : p.val = 2
    · rw [period_two p h, Nat.cast_ofNat]
    have hu := (unit_period p h).map (algebraMap ℤ_[p] (Λ p))
    rw [map_natCast] at hu
    exact hu.dvd
  obtain ⟨u, hu⟩ := this
  refine ⟨{
    toTower := tower p
    cut := cut
    continuous_cut := fun τ => continuous_compact (Λ p) (cut τ).toRingHom
    cut_ψ := cut_gen
    cut_inj := cut_inj
    stem := scalar p
    continuous_stem := continuous_scalar p
    cut_stem := cut_scalar
    coin := fun τ => token τ * scalar p u
    cut_coin := fun τ => ?_
    cut_coin_ne := fun {σ τ} h => ?_
  }⟩
  · change cut τ (token τ * scalar p u) = _
    rw [map_mul, cut_token, cut_scalar, ← hu]
  · change cut σ (token τ * scalar p u) = _
    rw [map_mul, cut_token_ne h, zero_mul]

end Assemble

public theorem Split.nonempty (p : Primes) : Nonempty (Split p) := Assemble.ready p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
