module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Balls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Compass.LawLocal
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia

/-!
# Realizing the finite levels as Ports

The embedding identifies each field with its cyclotomic level, carrying deck transformations to the Galois action.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur

open BSDSpec.Mazur BSDSpec.Kato
open Nat (Primes)
open Common Comparator.Kato IntermediateField
open scoped PowerSeries.WithPiTopology LocalNorm

variable {p : Primes}

open Comparator.Kato.Compass (tide)

lemma tide_le (p : Primes) (n : ℕ) :
    (tide p n).toIntermediateField ≤ sky p :=
  adjoin_simple_le_iff.mpr ((dial p).ζ n).property

def emb (p : Primes) (n : ℕ) : tide p n →ₐ[K p] Sky p :=
  inclusion (tide_le p n)

lemma coe_emb (n : ℕ) (x : tide p n) :
    (emb p n x : Closure p) = x := rfl

lemma emb_mem (n : ℕ) (x : tide p n) : emb p n x ∈ level p n := by
  have eq : (level p n).map (sky p).val = (tide p n).toIntermediateField := by
    rw [level, adjoin_map, Set.image_singleton]
    rfl
  have : (x : Closure p) ∈ (level p n).map (sky p).val := by rw [eq]; exact x.property
  obtain ⟨y,hy,e⟩ := this
  rwa [← show y = emb p n x from Subtype.ext e]

lemma exists_emb {n : ℕ} {x : Sky p} (hx : x ∈ level p n) :
    ∃ y, emb p n y = x := by
  have le : level p n ≤ (tide p n).toIntermediateField.comap (sky p).val :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self (K p) (Hodge.zeta p n))
  exact ⟨⟨_,le hx⟩,rfl⟩

lemma emb_norm (n : ℕ) (x : tide p n) : ‖emb p n x‖ = ‖x‖ := rfl

lemma tide_mono (p : Primes) {m n : ℕ} (h : m ≤ n) :
    (tide p m).toIntermediateField ≤ (tide p n).toIntermediateField := by
  intro x hx
  obtain ⟨y,e⟩ := exists_emb (level_mono p h (emb_mem m ⟨x,hx⟩))
  rw [← show (y : Closure p) = x from congrArg Subtype.val e]
  exact y.property

variable (p) (n : ℕ)

private def tideLabel (σ : Gal(tide p n/K p)) : Deck p n :=
  reduce p n (cyc (K p) p ((tide p n).up σ))

private lemma seat_tideLabel (σ : Gal(tide p n/K p)) (x : tide p n) :
    (dial p).seat n (tideLabel p n σ) (emb p n x) = emb p n (σ x) := by
  rw [tideLabel, seat_reduce _ (emb_mem n x)]
  apply Subtype.ext
  rw [spin_cyc, coe_emb, coe_emb]
  exact Port.up_apply _ σ x

private lemma eq_tideLabel {d : Deck p n} {σ : Gal(tide p n/K p)}
    (h : ∀ x, (dial p).seat n d (emb p n x) = emb p n (σ x)) :
    d = tideLabel p n σ := by
  apply seat_ζ_inj
  obtain ⟨x,e⟩ := exists_emb (ζ_mem p n)
  dsimp only
  rw [← e, h, seat_tideLabel]

private lemma label_restrict (g : Galois (K p)) :
    tideLabel p n (g.restrictNormal (tide p n)) = reduce p n (cyc (K p) p g) := by
  symm
  apply eq_tideLabel
  intro x
  rw [seat_reduce _ (emb_mem n x)]
  apply Subtype.ext
  rw [spin_cyc, coe_emb, coe_emb]
  exact (g.restrictNormal_commutes (tide p n) x).symm

private lemma bij_label : Function.Bijective (tideLabel p n) := by
  constructor
  · intro σ τ h
    apply AlgEquiv.ext
    intro x
    apply (emb p n).injective
    change emb p n (σ x) = emb p n (τ x)
    rw [← seat_tideLabel, h, seat_tideLabel]
  · intro d
    obtain ⟨g,h⟩ := surj_cyc p (up n d)
    exact ⟨_, (label_restrict p n g).trans (by rw [h, reduce_up])⟩

@[no_expose] def gal : Deck p n ≃* Gal(tide p n/K p) :=
  MulEquiv.symm {
    Equiv.ofBijective _ (bij_label p n) with
    map_mul' := fun σ τ => by
      symm
      change tideLabel p n σ * tideLabel p n τ = _
      apply eq_tideLabel
      intro x
      rw [seat_mul _ _ (emb_mem n x), seat_tideLabel, seat_tideLabel]
      rfl
  }

lemma gal_up (σ : Gal(tide p n/K p)) :
    (gal p n).symm σ = reduce p n (cyc (K p) p ((tide p n).up σ)) := by rfl

lemma gal_reduce (g : Galois (K p)) :
    gal p n (reduce p n (cyc (K p) p g)) = g.restrictNormal (tide p n) := by
  apply (gal p n).symm.injective
  rw [MulEquiv.symm_apply_apply]
  exact (label_restrict p n g).symm

lemma emb_gal (d : Deck p n) (x : tide p n) :
    emb p n (gal p n d x) = (dial p).seat n d (emb p n x) := by
  obtain ⟨σ,rfl⟩ := (gal p n).symm.surjective d
  rw [MulEquiv.apply_symm_apply]
  exact (seat_tideLabel p n σ x).symm

lemma κ_loc (g : Galois (K p)) :
    κ p (placesQ.loc p g) = cyc (K p) p g :=
  (cyc_restrict p g _ (placesQ.ι p) (fun x => (placesQ.restriction p g x).symm)).symm

lemma finrank_tide :
    Module.finrank (K p) (tide p n) = Fintype.card (Deck p n) := by
  rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr (gal p n).toEquiv,
    Nat.card_eq_fintype_card]

lemma mem_range_tide (g : Galois (K p)) (h : cyc (K p) p g = 1) :
    g ∈ (GalAbs.restrict (tide p n).enter).range := by
  rw [GalAbs.mem_range_restrict]
  intro x
  have e : GalAbs.embedding (tide p n).enter x = (x : Closure p) :=
    (tide p n).enter.injective ((GalAbs.embedding_commutes ..).trans
      ((tide p n).enter_val x).symm)
  rw [e]
  have := spin_cyc g (emb p n x)
  rw [h, map_one] at this
  exact this.symm

lemma deg_tide :
    localDeg (K p) (tide p n) = 1 := by
  rw [← index_range_restrict_sup_localInertia (tide p n).enter,
    Subgroup.index_eq_one, eq_top_iff]
  intro g _
  obtain ⟨u,hu,e⟩ := cyc_surjective_localInertia p (cyc (K p) p g)
  have huv := mem_range_tide p n (u⁻¹*g) (by rw [map_mul, map_inv, e, inv_mul_cancel])
  rw [← mul_inv_cancel_left u g]
  exact mul_mem (Subgroup.mem_sup_right hu) (Subgroup.mem_sup_left huv)

lemma residue_of_deg (L : Type) [NontriviallyNormedField L] [LocalFld L]
    [NormedAlgebra (K p) L] (h : localDeg (K p) L = 1) :
    Nat.card (LocalRes L) = p.val := by
  rw [card_localRes_eq_pow (K p), h, pow_one]
  exact card_localRes_padic _

lemma ball_iff (y : Sky p) :
    y ∈ ball p n ↔ ∃ x : LocalInt (tide p n), emb p n x = y := by
  constructor
  · rintro ⟨hy,h⟩
    obtain ⟨x,rfl⟩ := exists_emb hy
    exact ⟨⟨x,h⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨emb_mem n _,x.property⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
