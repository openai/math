module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight
import Mathlib.Topology.Algebra.Group.Units

/-!
# Finite layer tools
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open BSDSpec.Kato
open P6
open Brand hiding Λ reduce
open Nat (Primes)
open Function
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

open Patch MonoidAlgebra

lemma through_deck {M : Type*} [Monoid M] (χ : ℤ_[p]ˣ →* M)
    (hc : IsLocallyConstant χ) (k : ℕ) :
    ∃ n, k ≤ n ∧ ∃ ν : Deck p n →* M, ∀ a, χ a = ν (reduce p n a) := by
  let K i := {x | ρ p i x = ρ p i 1}
  have anti : Antitone K := fun _ _ le _ => ρ_mono p le
  obtain ⟨i, h⟩ := Tight.compact_directed K
    (fun _ => isClosed_eq (continuous_ρ ..) continuous_const)
    anti.directed_ge (hc.isOpen_fiber 1) (by
      intro x hx
      have : x = 1 := Units.ext <| PadicInt.ext_of_toZModPow.mp <|
        fun i => congrArg Units.val (hx i)
      exact this.symm ▸ (show χ 1 = 1 from map_one _))
  let n := max i k
  have hker : (ρ p n).ker ≤ χ.toHomUnits.ker := by
    intro a ha
    apply Units.ext
    exact h (anti (le_max_left i k) ((show ρ p n a = _ from ha).trans (map_one _).symm))
  obtain ⟨s, hs⟩ := (surj_ρ p n).hasRightInverse
  let ν := (ρ p n).liftOfRightInverse s hs ⟨_, hker⟩
  refine ⟨n, le_max_right .., (Units.coeHom _).comp ν, fun a => ?_⟩
  exact congrArg Units.val (DFunLike.congr_fun
    ((ρ p n).liftOfRightInverse_comp s hs ⟨_, hker⟩) a).symm

section GroupRing
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] {G : Type} [Monoid G]

def combine (f : S →ₐ[R] A) (χ : G →* A) : MonoidAlgebra S G →ₐ[R] A :=
  liftNCAlgHom f χ (fun _ _ => Commute.all _ _)

lemma combine_single (f : S →ₐ[R] A) (χ : G →* A) (g x) :
    combine f χ (single g x) = f x * χ g :=
  liftNCRingHom_single f.toRingHom χ (fun _ _ => Commute.all _ _) _ _

end GroupRing

section Layers
variable (p)

/-- Weighted inverse basis element. -/
def deckLift (n : ℕ) : Deck p n →* Layer p n where
  toFun d := single d⁻¹ (d⁻¹).val
  map_one' := by simp; rfl
  map_mul' := by intros; rw [single_mul_single, mul_inv, Units.val_mul]

lemma deckLift_reduce (n a) :
    deckLift p n (reduce p n a) = single (reduce p n a⁻¹) (reduce p n a⁻¹).val := by
  rw [map_inv]
  rfl

variable {p}

lemma through_layer {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Finite A]
    (χ : ℤ_[p]ˣ →* A) (hc : IsLocallyConstant χ) :
    ∃ n, ∃ f : Layer p n →ₐ[ℤ_[p]] A,
      ∀ a, f (deckLift p n (reduce p n a)) = χ a := by
  obtain ⟨k, hk⟩ := Tight.le_ker (algebraMap ℤ_[p] A)
  obtain ⟨n, hn, ν, hν⟩ := through_deck χ hc k
  have hker : RingHom.ker (red p n) ≤ RingHom.ker (algebraMap ℤ_[p] A) := by
    rw [red, PadicInt.ker_toZModPow, ← Ideal.span_singleton_pow,
      ← PadicInt.maximalIdeal_eq_span_p]
    exact (Ideal.pow_le_pow_right hn).trans hk
  obtain ⟨s, hs⟩ := (red_surjective p n).hasRightInverse
  let f : ZMod (p.val ^ n) →ₐ[ℤ_[p]] A :=
    { (red p n).liftOfRightInverse s hs ⟨_, hker⟩ with
      commutes' := DFunLike.congr_fun ((red p n).liftOfRightInverse_comp s hs ⟨_, hker⟩) }
  let ν' := (f.toMonoidHom.comp (Units.coeHom _) * ν).comp invMonoidHom
  refine ⟨n, combine f ν', fun a => ?_⟩
  rw [hν]
  let d := reduce p n a
  change combine f ν' (single d⁻¹ _) = ν d
  rw [combine_single]
  change f (d⁻¹).val * (f (d⁻¹⁻¹).val * ν (d⁻¹⁻¹)) = ν d
  rw [inv_inv, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

variable (p) {m n : ℕ}

def layerBaseStep (h : m ≤ n) : ZMod (p.val ^ n) →ₐ[ℤ_[p]] ZMod (p.val ^ m) :=
  {ZMod.castHom (pow_dvd_pow p.val h) _ with commutes' := cast_red p h}

def layerStep (h : m ≤ n) : Layer p n →ₐ[ℤ_[p]] Layer p m :=
  combine
    ((IsScalarTower.toAlgHom _ _ _).comp (layerBaseStep p h))
    ((MonoidAlgebra.of _ _).comp (ZMod.unitsMap (pow_dvd_pow p.val h)))

lemma layerStep_single (h : m ≤ n) (a x) :
    layerStep p h (single (reduce p n a) x) =
      single (reduce p m a) (layerBaseStep p h x) := by
  rw [layerStep, combine_single]
  change single 1 (layerBaseStep p h x) *
    single (ZMod.unitsMap (pow_dvd_pow p.val h) (ρ p n a)) 1 = _
  rw [single_mul_single, one_mul, cast_ρ p h, mul_one]
  rfl

lemma layerStep_lift (h : m ≤ n) (a) :
    layerStep p h (deckLift p n (reduce p n a)) = deckLift p m (reduce p m a) := by
  rw [deckLift_reduce, layerStep_single, deckLift_reduce]
  rw [show layerBaseStep p h (reduce p n a⁻¹).val = (reduce p m a⁻¹).val from cast_red p h _]

end Layers

section Compact
variable {R : Type} [CommRing R] [TopologicalSpace R] [CompactSpace R]
  [T2Space R] [IsTopologicalRing R] [IsNoetherianRing R]

lemma finite_lc {S : Type} [CommRing S] [Finite S] (f : R →+* S) :
    IsLocallyConstant f := by
  have open_ker : IsOpen (RingHom.ker f : Set R) := by
    have : (RingHom.ker f).toAddSubgroup.FiniteIndex :=
      @AddSubgroup.finiteIndex_of_finite_quotient _ _ _
        (Finite.of_equiv _ f.quotientKerEquivRange.toEquiv.symm)
    exact (RingHom.ker f).toAddSubgroup.isOpen_of_isClosed_of_finiteIndex
      (IsNoetherianRing.isClosed_ideal _)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(open_ker.preimage (continuous_id.sub (continuous_const (y := x)))).mem_nhds
    (x := x) (by simp)] with y hy
  exact sub_eq_zero.mp ((map_sub f y x).symm.trans hy)

variable (B S : Type) [CommRing B] [TopologicalSpace B] [Tight B]
  [CommRing S] [Algebra B S]

def net (n : ℕ) : Ideal S :=
  Ideal.map (algebraMap B S) (IsLocalRing.maximalIdeal B ^ n)

lemma net_eq (n) : (net B S n).restrictScalars B = Tight.layer B S n :=
  (Ideal.smul_top_eq_map _).symm

variable [Module.Finite B S]

lemma finite_net (n) : Finite (S ⧸ net B S n) := by
  change Finite (S ⧸ (net B S n).restrictScalars B)
  rw [net_eq]
  apply Tight.finite_layer

lemma net_separate {x : S} (h : ∀ n, Ideal.Quotient.mk (net B S n) x = 0) :
    x = 0 :=
  Tight.zero_of_mem B S fun n => net_eq B S n ▸ (Ideal.Quotient.eq_zero_iff_mem.mp (h n))

variable {S} [TopologicalSpace S] [IsModuleTopology B S]

include B in
lemma continuous_compact (f : R →+* S) : Continuous f := by
  rw [Tight.continuous_iff_layer B S]
  intro n
  rw [← net_eq]
  have := finite_net B S n
  exact finite_lc ((Ideal.Quotient.mk (net B S n)).comp f)

end Compact

section Labels
variable (p) (n : ℕ)

lemma labels_expansion (x : Labels p n) : ∑ g, x.coeff g • single g 1 = x := by
  ext
  simp

variable [TopologicalSpace (Labels p n)] [IsModuleTopology ℤ_[p] (Labels p n)]

lemma continuous_labels_coeff (g) :
    Continuous (fun x : Labels p n => x.coeff g) :=
  IsModuleTopology.continuous_of_linearMap ((Finsupp.lapply g).comp
    (coeffLinearEquiv ℤ_[p]).toLinearMap)

lemma continuous_labels (W : Tower p) : Continuous (W.evalLabel n) := by
  have := _root_.IsModuleTopology.isTopologicalAddGroup ℤ_[p] (Labels p n)
  refine Continuous.congr ?_ (fun x => labels_expansion p n (W.evalLabel n x))
  exact continuous_finsetSum _ fun g _ => (W.continuous_evalLabel n g).smul continuous_const

end Labels

/-- Reading the embedding-label map at finite precision:
from the higher deck layer, re-index by embeddings (inverting),
multiply by the Tate trivialization (at each embedding its own scalar),
and corestrict (sum labels) down to level n. -/
lemma evalLabel_coeff_reduction (W : Tower p)
    {n m : ℕ} (h : n ≤ m) (x : W.Ω) (a : Deck p n) :
    PadicInt.toZModPow m ((W.evalLabel n x).coeff a) =
      ∑ b : Deck p m with ZMod.unitsMap (pow_dvd_pow p.val h) b = a,
        (W.π m x).coeff b⁻¹ * b.val := by
  let s := Finset.univ.filter (fun b => ZMod.unitsMap (pow_dvd_pow p.val h) b = a)
  let F : W.Ω →ₗ[ℤ_[p]] ZMod (p.val ^ m) := {
    toFun := fun y => PadicInt.toZModPow m ((W.evalLabel n y).coeff a)
    map_add' := by simp
    map_smul' := by
      intro r y
      rw [map_smul, coeff_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
      rfl }
  let G : Layer p m →ₗ[ℤ_[p]] ZMod (p.val ^ m) := {
    toFun := fun z => ∑ b ∈ s, z.coeff b⁻¹ * b.val
    map_add' := by simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by simp [Finset.smul_sum] }
  have cl : IsClosed {y | F y = G (W.π m y)} :=
    isClosed_eq ((finite_lc (PadicInt.toZModPow m)).continuous.comp (W.continuous_evalLabel n a))
      ((W.lc_π m).comp G).continuous
  apply tower_ψ_induction W (F.eqLocus (G.comp (W.π m).toLinearMap)) _ cl x
  intro u
  change PadicInt.toZModPow m ((W.evalLabel n _).coeff a) =
    ∑ b ∈ s, (W.π m _).coeff b⁻¹ * b.val
  have ha : ZMod.unitsMap (pow_dvd_pow p.val h) (reduce p m u) = reduce p n u :=
    cast_ρ p h u
  rw [W.π_ψ, W.evalLabel_ψ, map_inv]
  simp [apply_ite (PadicInt.toZModPow m), Finsupp.single_apply, ite_mul, s, ha]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
