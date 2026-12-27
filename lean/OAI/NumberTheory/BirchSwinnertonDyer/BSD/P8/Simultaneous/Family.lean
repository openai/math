module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous.Transmission
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula

/-!
# Family statement on internal abelian varieties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
open Common Filter BSDSpec.P8.Simultaneous
open Nat (Primes)
open Module BSDSpec.Conductor

attribute [local instance] AV.fg

theorem rank_prod (A B : AV ℚ) : (A.prod B).rank = A.rank + B.rank := by
  change finrank ℤ (A.pts ℚ × B.pts ℚ) = _
  rw [← finrank_baseChange_int ℚ, (TensorProduct.prodRight ℤ ℚ ℚ _ _).finrank_eq,
      finrank_prod, finrank_baseChange_int, finrank_baseChange_int]
  rfl

theorem rank_carrier (Z : AV ℚ) : (carrier Z).rank = 8 * Z.rank := by
  rw [carrier, rank_prod, AV.rank_dual, quad, rank_prod, rank_prod]
  omega

theorem rank_pi {ι : Type} [Fintype ι] (A : ι → AV ℚ) :
    (AV.pi A).rank = ∑ i, (A i).rank := by
  classical
  change finrank ℤ ((i : ι) → (A i).pts ℚ) = _
  rw [← finrank_baseChange_int ℚ, (TensorProduct.piRight ℤ ℚ ℚ (fun i => (A i).pts ℚ)).finrank_eq,
      finrank_pi_fintype]
  exact Finset.sum_congr rfl fun _ _ => finrank_baseChange_int _

theorem dim_res {F : Type} [Field F] [NumberField F] (A : AV F) :
    (A.res ℚ).dim = finrank ℚ F * A.dim := by
  rw [← GS.finrank_lie, ← A.finrank_lie, finrank_mul_finrank]
  exact (A.resLie ℚ).finrank_eq

theorem layer_degree {p q : Primes} (hp : 2 < p.val) (hq : q ∈ progression p)
    (k : ℕ) (h : p.val ^ k ∣ q.val - 1) :
    finrank ℚ (K q (p.val ^ k)) = p.val ^ k := by
  have hq' := Nat.le_of_dvd (Nat.sub_pos_of_lt q.prop.one_lt) hq
  obtain ⟨a, ha⟩ := q.prop.odd_of_ne_two (by omega)
  have hc : p.val.Coprime 2 :=
    p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  obtain ⟨χ⟩ := Character.nonempty q _ ((hc.pow_left k).symm.mul_dvd_of_dvd_of_dvd
    ⟨a, by omega⟩ h)
  exact χ.K_finrank

/-- Number-field version of `Fortified`, including conductor degree facts. -/
def AllLayers {F : Type} [Field F] [NumberField F] (A : AV F) (p q : Primes) : Prop :=
  ∀ k : ℕ,
    let n := p.val ^ k
    let L := K q n
    n ∣ q.val - 1 →
    finrank ℚ L = n ∧
    Nonempty (L →ₐ[ℚ] AlgebraicClosure F) ∧
    ∀ j : L →ₐ[ℚ] AlgebraicClosure F,
      let M := IntermediateField.adjoin F (Set.range j)
      ∃ (_ : NumberField M) (_ : IsGalois F M),
        finrank F M = n ∧ Rest A p M

theorem family (ι : Type) [Fintype ι]
    (F : ι → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (A : ∀ i, AV (F i)) :
    ∃ S, Abundant (∑ i, finrank ℚ (F i) * (A i).dim) (8 * ∑ i, (A i).rank) S ∧
      ∀ᶠ p in cofinite, ∀ q ∈ S p, ∀ i, AllLayers (A i) p q := by
  let Z := AV.pi fun i => (A i).res ℚ
  obtain ⟨S, ha, hf⟩ := abundance Z
  have hg : Z.dim = ∑ i, finrank ℚ (F i) * (A i).dim :=
    (AV.dim_pi _).trans (Finset.sum_congr rfl fun _ _ => dim_res _)
  have hr : Z.rank = ∑ i, (A i).rank :=
    (rank_pi _).trans (Finset.sum_congr rfl fun i _ => AV.rank_congr _ _ ((A i).resPts ℚ))
  rw [hg, rank_carrier, hr] at ha
  refine ⟨S, ha, ?_⟩
  have : ∀ᶠ p : Primes in cofinite, ∀ i, finrank ℚ (F i) < p.val :=
    eventually_all.mpr fun _ => primes_large _
  filter_upwards [ha.1, hf, primes_large 2, this] with p hd hsafe hp hi q hq i
  intro k n L hn
  have he : finrank ℚ L = n := layer_degree hp (hd.1 hq) k hn
  refine ⟨he, ⟨IsAlgClosed.lift⟩, fun j => ?_⟩
  have hc : Nat.Coprime (finrank ℚ L) (finrank ℚ (F i)) := by
    rw [he]
    exact (p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt finrank_pos (hi i))).pow_left k
  obtain ⟨hM, hgal, _, hm, hpush⟩ := compositum j hc
  have hz : Secure Z p L := Secure.base (hsafe q hq n ⟨k, rfl⟩ hn)
  exact ⟨hM, hgal, hm.trans he, Secure.transmit (Secure.component hz i) hpush⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
