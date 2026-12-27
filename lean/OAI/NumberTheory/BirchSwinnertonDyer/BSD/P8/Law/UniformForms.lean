module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Probability

/-!
# Uniform shifts, of forms or localizations
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open CategoryTheory Filter Function Set


open MeasureTheory

variable {A : AV ℚ} {P : Biext A.toGS A.toGS} {p : Nat.Primes}
    (t : A.LiftProfile P p.val)

/-- All symmetric forms on R available as shifts. -/
@[expose] def Flat : Prop :=
  ∀ b : symmetricForms p (A.ShortMW p.val), (fun x y => b.val x y) ∈ available t

variable {t} (K : Submodule (ZMod p.val) (A.ShortMW p.val))

theorem Flat.shift (ht : Flat t) (c : symmetricForms p K) :
    ∃ a, Stable A p a ∧ ∀ f ∈ split p, A.relators p.val f = K →
      profile t K (a*f) = profile t K f + c := by
  obtain ⟨b,hb⟩ := symmetricForms.exists_extension c
  obtain ⟨a,ha⟩ := ht b
  exact ⟨a, ha.stable, fun f hf hk => ha.profile_eq f hf hk hb⟩

theorem finite_linear (p : Nat.Primes) (M N : Type*)
    [AddCommGroup M] [AddCommGroup N] [Module (ZMod p.val) M] [Module (ZMod p.val) N]
    [Finite M] [Finite N] : Finite (M →ₗ[ZMod p.val] N) :=
  Finite.of_injective _ DFunLike.coe_injective

instance (p : Nat.Primes) (M : Type*) [AddCommGroup M] [Module (ZMod p.val) M] [Finite M] :
    Finite (symmetricForms p M) := by
  have := finite_linear p M (ZMod p.val)
  have := finite_linear p M (M →ₗ[ZMod p.val] ZMod p.val)
  infer_instance

variable [MeasurableSpace (GalAbs ℚ)] [BorelSpace (GalAbs ℚ)]
    (μ : Measure (GalAbs ℚ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem Flat.uniform (ht : Flat t) (s : Set (GalAbs ℚ)) (hs : IsClopen s)
    (hsp : s ⊆ split p)
    (hk : ∀ f ∈ s, A.relators p.val f = K)
    (hinv : ∀ a, Stable A p a → ∀ f, a*f ∈ s ↔ f ∈ s)
    (o : GalAbs ℚ → ZMod p.val) (hlc : IsLocallyConstant o)
    (hne : ∀ f ∈ s, o f ≠ 0)
    (hor : ∀ a, Stable A p a → ∀ f ∈ s, o (a*f) = o f)
    (good : symmetricForms p K → Prop) :
    μ.real (s ∩ {f | good (o f • profile t K f)}) =
      μ.real s * ((Nat.card {b // good b} : ℝ) / Nat.card (symmetricForms p K)) := by
  choose a ha he using ht.shift K
  refine shift_eq μ ?_ (fun b f => a b * f) (fun b => measurePreserving_mul_left _ _)
    (fun b => hinv _ (ha b)) hs.isOpen.measurableSet _ ?_
  · exact (hs.inter (clopen_of_lc (hlc.prodMk (lc_profile t K))
      (fun x => good (x.1 • x.2)))).isOpen.measurableSet
  intro f hf
  let : AddCommGroup (symmetricForms p K) :=
    @Submodule.addCommGroup (ZMod p.val)
      (K →ₗ[ZMod p.val] K →ₗ[ZMod p.val] ZMod p.val) inferInstance inferInstance
      inferInstance (symmetricForms p K)
  let e := (Equiv.addLeft (profile t K f)).trans (Equiv.smulRight (hne f hf))
  congr 2
  exact Nat.card_congr (e.subtypeEquiv fun b => by
    change good (o (a b * f) • profile t K (a b * f)) ↔
      good (o f • (profile t K f + b))
    rw [hor _ (ha b) f hf, he b f (hsp hf) (hk f hf)])

theorem Flat.point (ht : Flat t) (s : Set (GalAbs ℚ)) (hs : IsClopen s)
    (hsp : s ⊆ split p)
    (hk : ∀ f ∈ s, A.relators p.val f = K)
    (hinv : ∀ a, Stable A p a → ∀ f, a*f ∈ s ↔ f ∈ s)
    (o : GalAbs ℚ → ZMod p.val) (hlc : IsLocallyConstant o)
    (hne : ∀ f ∈ s, o f ≠ 0)
    (hor : ∀ a, Stable A p a → ∀ f ∈ s, o (a*f) = o f)
    (b : symmetricForms p K) :
    μ.real (s ∩ {f | o f • profile t K f = b}) =
      μ.real s * (1 / Nat.card (symmetricForms p K)) := by
  simpa using ht.uniform K μ s hs hsp hk hinv o hlc hne hor (· = b)

theorem Flat.nondegenerate (ht : Flat t) (s : Set (GalAbs ℚ)) (hs : IsClopen s)
    (hsp : s ⊆ split p)
    (hk : ∀ f ∈ s, A.relators p.val f = K)
    (hinv : ∀ a, Stable A p a → ∀ f, a*f ∈ s ↔ f ∈ s) :
    μ.real (s ∩ {f | t.Nondegenerate f}) =
      μ.real s * ((Nat.card {b : symmetricForms p K // LinearMap.Nondegenerate b.val} : ℝ)
        / Nat.card (symmetricForms p K)) := by
  rw [← ht.uniform K μ s hs hsp hk hinv (fun _ => 1) (IsLocallyConstant.const _)
    (fun _ _ => one_ne_zero) (fun _ _ _ _ => rfl) (fun b => LinearMap.Nondegenerate b.val)]
  congr 1
  ext f
  rw [mem_inter_iff, mem_inter_iff, _root_.Set.mem_ofPred, _root_.Set.mem_ofPred, one_smul]
  exact and_congr_right fun hf => nondegenerate_iff t K f (hk f hf)

theorem localization
    (hfull : Surjective (A.translation p.val))
    (L : A.Short p.val ≃ₗ[ZMod p.val] A.Short p.val)
    (s : Set (GalAbs ℚ)) (hs : IsClopen s) (hl : ∀ f ∈ s, A.ρₙ p.val f = L)
    (hinv : ∀ a : (A.ρₙ p.val).ker, ∀ f, a.val*f ∈ s ↔ f ∈ s) :
    μ.real (s ∩ {f | A.TestOnto p.val f}) =
      μ.real s *
      ((Nat.card {u : A.ShortMW p.val →ₗ[ZMod p.val] A.Coin p.val L // Surjective u} : ℝ)
        / Nat.card (A.ShortMW p.val →ₗ[ZMod p.val] A.Coin p.val L)) := by
  have shifts (u : A.ShortMW p.val →ₗ[ZMod p.val] A.Coin p.val L) :
      ∃ a, A.coinMk p.val L ∘ₗ A.translation p.val a = u := by
    obtain ⟨v,hv⟩ := Module.projective_lifting_property (A.coinMk p.val L) u
      (Submodule.mkQ_surjective _)
    obtain ⟨a,rfl⟩ := hfull v
    exact ⟨a,hv⟩
  choose a ha using shifts
  have : Finite (A.Coin p.val L) := Module.finite_of_finite (ZMod p.val)
  have := finite_linear p (A.ShortMW p.val) (A.Coin p.val L)
  refine shift_eq μ ?_ (fun u f => (a u).val * f) (fun u => measurePreserving_mul_left _ _)
    (fun u => hinv (a u)) hs.isOpen.measurableSet _ ?_
  · exact (hs.inter ((clopen_iff_lc _).mpr (A.lc_testOnto p.val))).isOpen.measurableSet
  intro f hf
  congr 2
  refine Nat.card_congr ((Equiv.addLeft (A.locMap p.val L f (hl f hf))).subtypeEquiv fun u => ?_)
  change A.TestOnto p.val ((a u).val * f) ↔ _
  rw [A.testOnto_iff p.val L _ (hl _ ((hinv (a u) f).mpr hf)),
    A.locMap_shift p.val L f (hl f hf), ha]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
