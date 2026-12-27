module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Dévissage and primary decomposition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory Function

variable {S : Finset Nat.Primes} {m n : ℕ}
    {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    {X Y : CRep R G}

namespace CRep

namespace Hom
variable (f : X ⟶ Y)

abbrev image : CRep R G := Y.subrep _ f.stable_range

abbrev imageι : f.image ⟶ Y := subtype _ _

abbrev imageπ : X ⟶ f.image := liftSub _ _ f (fun x => ⟨x,rfl⟩)

lemma imageι_injective : Injective f.imageι :=
  Subtype.val_injective

lemma imageπ_surjective : Surjective f.imageπ := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

lemma strictSES_image [DiscreteTopology Y] :
    StrictSES f.kerι f.imageπ := by
  refine .of_discrete_right (isEmbedding_subtype ..) (fun x => ?_) f.imageπ_surjective
  rw [← f.exact_kerι]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

end Hom

abbrev scalar (X : CRep R G) (n : ℕ) : X ⟶ X := n • 𝟙 X

lemma scalar_apply (x : X) : X.scalar n x = n • x := rfl

lemma killedBy_iff : KilledBy n X ↔ n • 𝟙 X = 0 :=
  ⟨fun h => hom_ext h,
    fun h x => congrArg (fun f : X ⟶ X => f x) h⟩

lemma killedBy_ker_scalar : KilledBy n (X.scalar n).ker :=
  fun x => Subtype.ext x.2

lemma killedBy_image_scalar (h : KilledBy (m*n) X) :
    KilledBy n (X.scalar m).image := by
  rintro ⟨_,x,rfl⟩
  apply Subtype.ext
  change n • (m • x) = 0
  rw [← mul_smul, mul_comm, h]

/-- To check a property stable by extensions for finite discrete admissible
coefficients, check zero and those killed by a prime. -/
lemma devissage (P : (Y : CRep R G) → [Finite Y] → [DiscreteTopology Y] → Admissible S Y → Prop)
    (hzero : ∀ (Y : CRep R G) [Finite Y] [DiscreteTopology Y] (h : Admissible S Y),
      Subsingleton Y → P Y h)
    (hprime : ∀ (Y : CRep R G) [Finite Y] [DiscreteTopology Y] (h : Admissible S Y),
      ∀ p ∈ S, KilledBy (p : ℕ) Y → P Y h)
    (hext : ∀ {Y Z W : CRep R G}
      [Finite Y] [DiscreteTopology Y] [Finite Z] [DiscreteTopology Z]
      [Finite W] [DiscreteTopology W] {hy : Admissible S Y} {hw : Admissible S W}
      {f : Y ⟶ Z} {g : Z ⟶ W}, StrictSES f g → P Y hy → P W hw → ∀ hz, P Z hz)
    [Finite X] [DiscreteTopology X] (h : Admissible S X) :
    P X h := by
  let Q := fun k => ∀ (Y : CRep R G) [Finite Y] [DiscreteTopology Y] (h : Admissible S Y),
    KilledBy k Y → P Y h
  refine SupportedOn.induction (P := Q) ?_ ?_ h.supported X h (KilledBy.card X)
  · exact fun Y _ _ h h1 => hzero Y h h1.subsingleton
  · intro p k hp hk ih Y _ _ hy hkill
    let f := Y.scalar p
    have hker : Admissible S f.ker :=
      killedBy_ker_scalar.admissible (.prime hp)
    have hi : KilledBy k f.image := killedBy_image_scalar hkill
    exact hext f.strictSES_image (hprime f.ker hker p hp killedBy_ker_scalar)
      (ih f.image (hi.admissible hk) hi) hy

end CRep

private lemma sum_coprime (h : SupportedOn S n) :
    Nat.Coprime n (∑ p : S, ordCompl[p.val.val] n) := by
  apply Nat.coprime_of_dvd
  intro p hp hn hs
  let i : S := ⟨⟨p,hp⟩,h ⟨p,hp⟩ hn⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
  have hd : p ∣ ∑ q ∈ Finset.univ.erase i, ordCompl[q.val.val] n := by
    refine Finset.dvd_sum (fun q hq => Nat.dvd_ordCompl_of_dvd_not_dvd hn (fun he => ?_))
    exact (Finset.mem_erase.mp hq).1 (Subtype.ext (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq q.val.2 hp).mp he)))
  exact Nat.not_dvd_ordCompl hp h.ne_zero ((Nat.dvd_add_iff_left hd).mpr hs)

lemma Admissible.parts [DiscreteTopology X] (h : Admissible S X) :
    ∃ Y : S → CRep R G,
      (∀ p, Finite (Y p) ∧ DiscreteTopology (Y p) ∧ Admissible {p.val} (Y p)) ∧
      ∃ (ι : ∀ p, Y p ⟶ X) (π : ∀ p, X ⟶ Y p), (∑ p, π p ≫ ι p) = 𝟙 X := by
  let n := Nat.card X
  let t := fun p : S => ordCompl[p.val.val] n
  let f := fun p => X.scalar (t p)
  have := h.finite
  obtain ⟨a,b,e⟩ := (show Nat.Coprime n (∑ p, t p) from sum_coprime h.supported).isCoprime
  refine ⟨fun p => (f p).image, ?_, fun p => (f p).imageι, fun p => b • (f p).imageπ, ?_⟩
  · intro p
    refine ⟨inferInstance, inferInstance, ?_⟩
    have hk : KilledBy (t p * ordProj[p.val.val] n) X := by
      unfold t
      rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
      exact KilledBy.card X
    exact (CRep.killedBy_image_scalar hk).admissible
      ((SupportedOn.prime (Finset.mem_singleton_self _)).pow _)
  · have hz : n • 𝟙 X = 0 := CRep.killedBy_iff.mp (KilledBy.card X)
    have e' := congrArg (fun z : ℤ => z • 𝟙 X) e
    rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul,
      hz, smul_zero, zero_add, one_smul, Finset.sum_smul, Finset.smul_sum] at e'
    exact e'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
