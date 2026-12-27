module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Input

/-!
# Thick packets

Packets are arbitrary sets in the absolute Galois group. The height cost
of comparing with a packet scales inversely with its measure; here we just
need its image on the finite set of embeddings after restriction.
`Thick K S d` means `S` has at least a `1/d` proportion on `K`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample
open scoped Classical

local notation "Ω" => AlgebraicClosure ℚ

def res (K : SubNF) (g : GalAbs ℚ) : K →+* ℂ :=
  (emb g).comp K.val.toRingHom

def Thick (K : SubNF) (S : Set (GalAbs ℚ)) (d : ℝ) : Prop :=
  Nat.card (K →+* ℂ) ≤ d * Set.ncard (res K '' S)

variable {K : SubNF} {S : Set (GalAbs ℚ)} {d d' : ℝ}

theorem res_surjective (K : SubNF) : Function.Surjective (res K) := by
  have : Algebra.IsAlgebraic ℚ Ω := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  have : IsAlgClosure ℚ Ω := AlgebraicClosure.instIsAlgClosure ℚ
  intro σ
  obtain ⟨τ,e⟩ := _root_.IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (E := Ω) σ.toRatAlgHom
  let := qbarComplex.toRingHom.toAlgebra
  refine ⟨τ.restrictNormal' Ω, RingHom.ext fun x => ?_⟩
  exact (τ.restrictNormal_commutes Ω (x : Ω)).trans (DFunLike.congr_fun e x)

theorem res_left {x y : GalAbs ℚ} (h : res K x = res K y) (g : GalAbs ℚ) :
    res K (g*x) = res K (g*y) := by
  ext a
  exact congrArg qbarComplex (congrArg g
    (qbarComplex.injective (DFunLike.congr_fun h a)))

namespace Thick

theorem mono (h : Thick K S d) (le : d ≤ d') : Thick K S d' :=
  h.trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))

variable [FiniteDimensional ℚ K]

theorem of_cover {ι : Type*} [Finite ι] (f : ι → GalAbs ℚ)
    (cover : ∀ g, ∃ i, f i * g ∈ S) :
    Thick K S (Nat.card ι) := by
  let : NumberField K := ⟨⟩
  choose a ha using res_surjective K
  choose idx hidx using cover
  let T := res K '' S
  let enc (σ : K →+* ℂ) : ι × T :=
    (idx (a σ), ⟨res K (f (idx (a σ)) * a σ), _, hidx _, rfl⟩)
  have key := Nat.card_le_card_of_injective enc (by
    intro σ τ e
    have ei : idx (a σ) = idx (a τ) := congrArg Prod.fst e
    have er : res K (f (idx (a σ)) * a σ) = res K (f (idx (a τ)) * a τ) :=
      congrArg Subtype.val (congrArg Prod.snd e)
    rw [ei] at er
    simpa [ha] using res_left er (f (idx (a τ)))⁻¹)
  rw [Nat.card_prod, Nat.card_coe_set_eq] at key
  unfold Thick
  exact_mod_cast key

/-- Packet contains a left coset. -/
theorem of_coset (U : Subgroup (GalAbs ℚ)) [U.FiniteIndex]
    (a : GalAbs ℚ) (h : ∀ x ∈ U, a*x ∈ S) :
    Thick K S U.index := by
  refine of_cover (fun q : GalAbs ℚ ⧸ U => a * q.out⁻¹) ?_
  intro g
  refine ⟨g, ?_⟩
  rw [mul_assoc]
  exact h _ (QuotientGroup.eq.mp (QuotientGroup.out_eq' _))

/-- Packet contains a fibre over a finite target in a finite-index subgroup.
The group `H` and map `φ` allow e.g. nested subgroups. -/
theorem of_fiber {H T : Type*} [Group H] [Monoid T] [Finite T]
    (φ : H →* GalAbs ℚ) [φ.range.FiniteIndex]
    (f : H →* T) (a : H) (h : ∀ b, f b = f a → φ b ∈ S) :
    Thick K S (φ.range.index * (Nat.card T : ℝ)) := by
  let Q := GalAbs ℚ ⧸ φ.range
  rw [show φ.range.index = Nat.card Q from rfl, ← Nat.cast_mul, ← Nat.card_prod]
  refine of_cover
    (fun qm => φ (a * (Function.invFun f qm.2)⁻¹) * qm.1.out⁻¹) ?_
  intro g
  let q : Q := g
  have he : q.out⁻¹ * g ∈ φ.range :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
  obtain ⟨x, hx⟩ := he
  let y := Function.invFun f (f x)
  have hy : f x = f y :=
    (Function.invFun_eq (f := f) ⟨x, rfl⟩).symm
  refine ⟨(q, f x), ?_⟩
  change φ (a*y⁻¹) * q.out⁻¹ * g ∈ S
  rw [mul_assoc, ← hx, ← map_mul, mul_assoc]
  apply h
  rw [map_mul, map_mul, hy, ← map_mul f y⁻¹ y, inv_mul_cancel, map_one, mul_one]

end Thick
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample
