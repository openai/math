module

public import OAI.Analysis.Nonarchimedean.BoundedSeries.CoefficientReduction
public import OAI.LinearAlgebra.Unitriangular.Congruence

/-!
# Reduction of matrices of bounded series

Reducing each coefficient gives a matrix of formal series over the residue ring.
On integral matrices this commutes with group operations, substitution and
translation in a second series variable.
-/

open OAI.RingTheory

@[expose] public section

noncomputable section

namespace OAI.LinearAlgebra.Unitriangular

open OAI.Analysis.Nonarchimedean Reduction

variable {n : ℕ} {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

section

/-- Reduce all coefficients in an integral entry and send nonintegral entries to zero. -/
def reduceCoeff (g : Unitriangular n (BoundedSeries R)) :
    Unitriangular n (PowerSeries (ResidueRing R)) :=
  map BoundedSeries.residueSeries g.reduction

@[simp] theorem reduceCoeff_apply (g : Unitriangular n (BoundedSeries R)) (i j) :
    g.reduceCoeff i j = BoundedSeries.reduceCoeff (g i j) := rfl

@[simp] theorem reduceCoeff_one : reduceCoeff (1 : Unitriangular n (BoundedSeries R)) = 1 := by
  simp [reduceCoeff]

variable {g h : Unitriangular n (BoundedSeries R)}

theorem reduceCoeff_mul (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduceCoeff (g * h) = g.reduceCoeff * h.reduceCoeff := by
  simp [reduceCoeff, reduction_mul hg hh]

theorem reduceCoeff_inv (hg : ‖g‖ ≤ 1) : reduceCoeff g⁻¹ = g.reduceCoeff⁻¹ := by
  simp [reduceCoeff, reduction_inv hg]

theorem reduceCoeff_div (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduceCoeff (g / h) = g.reduceCoeff / h.reduceCoeff := by
  simp [reduceCoeff, reduction_div hg hh]

theorem exists_reduceCoeff (g : Unitriangular n (PowerSeries (ResidueRing R))) :
    ∃ f, ‖f‖ ≤ 1 ∧ reduceCoeff f = g := by
  obtain ⟨g, rfl⟩ := map_surjective BoundedSeries.reductionSeries_surjective g
  obtain ⟨f, hf, rfl⟩ := exists_reduction g
  exact ⟨f, hf, rfl⟩

/-- Lift a based matrix, with entries in a prescribed subring containing constants. -/
theorem exists_reduceCoeff_based {g : Unitriangular n (PowerSeries (ResidueRing R))}
    (h : map PowerSeries.constantCoeff g = 1)
    (s : Subring (BoundedSeries R)) (hc : ∀ a, BoundedSeries.C a ∈ s)
    (hl : ∀ i j, ∃ x, ‖x‖ ≤ 1 ∧ BoundedSeries.reduceCoeff x = g i j ∧ x ∈ s) :
    ∃ f, ‖f‖ ≤ 1 ∧ reduceCoeff f = g ∧ map BoundedSeries.constantCoeff.toRingHom f = 1 ∧
      ∀ i j, f i j ∈ s := by
  have aux (k : UpperIndex n) :
      ∃ x, ‖x‖ ≤ 1 ∧ BoundedSeries.reduceCoeff x = g k.val.1 k.val.2 ∧
        BoundedSeries.constantCoeff x = 0 ∧ x ∈ s := by
    obtain ⟨⟨i, j⟩, hij⟩ := k
    obtain ⟨x, hx, hxg, hxs⟩ := hl i j
    have hc₀ : residue (BoundedSeries.constantCoeff x) = 0 := by
      rw [← BoundedSeries.constantCoeff_reduceCoeff hx, hxg, ← map_apply, h, one_apply_ne hij.ne]
    have hn := (BoundedSeries.C.norm_le _).trans ((BoundedSeries.constantCoeff.norm_le _).trans hx)
    refine ⟨x - BoundedSeries.C (BoundedSeries.constantCoeff x), ?_, ?_, by simp,
      s.sub_mem hxs (hc _)⟩
    · rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx (by simpa only [norm_neg]))
    · rw [BoundedSeries.reduceCoeff_sub hx hn, hxg, BoundedSeries.reduceCoeff_C, hc₀,
        map_zero, sub_zero]
  choose x hx hr hb hs using aux
  refine ⟨ofUpper x, norm_le_iff_upper.mpr ⟨le_rfl, fun i j h => ?_⟩,
    ext_lt (fun i j h => ?_), ext_lt (fun i j h => ?_), fun i j => ?_⟩
  · rw [ofUpper_apply _ h, one_pow]; exact hx _
  · rw [reduceCoeff_apply, ofUpper_apply _ h, hr]
  · rw [map_apply, ofUpper_apply _ h, one_apply_ne h.ne]; exact hb _
  · rcases lt_trichotomy i j with h | rfl | h
    · rw [ofUpper_apply _ h]; exact hs _
    · rw [diag_one]; exact s.one_mem
    · rw [below_diag_zero _ h]; exact s.zero_mem

theorem exists_reduceCoeff_based_poly {g : Unitriangular n (PowerSeries (ResidueRing R))}
    (h : map PowerSeries.constantCoeff g = 1)
    (hp : ∀ i j, PowerSeries.IsPolynomial (g i j)) :
    ∃ f, ‖f‖ ≤ 1 ∧ reduceCoeff f = g ∧ map BoundedSeries.constantCoeff.toRingHom f = 1 ∧
      ∀ i j, BoundedSeries.IsPolynomial (f i j) :=
  exists_reduceCoeff_based h BoundedSeries.polynomialSubring BoundedSeries.isPolynomial_C
    (fun i j => BoundedSeries.exists_reduceCoeff_isPolynomial (hp i j))

theorem reduceCoeff_actVec {x : Fin n → BoundedSeries R} (hg : ‖g‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    BoundedSeries.reduceCoeff ∘ g.actVec x =
      g.reduceCoeff.actVec (BoundedSeries.reduceCoeff ∘ x) := by
  change BoundedSeries.residueSeries ∘ residue ∘ _ =
    g.reduceCoeff.actVec (BoundedSeries.residueSeries ∘ residue ∘ x)
  rw [residue_actVec hg hx, ← actVec_map]; rfl

@[simp] theorem reduceCoeff_C (g : Unitriangular n R) :
    (map BoundedSeries.C.toRingHom g).reduceCoeff = map PowerSeries.C g.reduction :=
  ext fun _ _ => BoundedSeries.reduceCoeff_C _

theorem constantCoeff_reduceCoeff (hg : ‖g‖ ≤ 1) :
    map PowerSeries.constantCoeff g.reduceCoeff =
      (map BoundedSeries.constantCoeff.toRingHom g).reduction :=
  ext fun i j => BoundedSeries.constantCoeff_reduceCoeff (norm_le_one_iff.mp hg i j)

theorem reduceCoeff_map (φ : R →+*₁ BoundedSeries S) {g : Unitriangular n R} (hg : ‖g‖ ≤ 1) :
    (map φ.toRingHom g).reduceCoeff = map (BoundedSeries.reduceCoeffHom φ) g.reduction :=
  ext fun i j => (BoundedSeries.reduceCoeffHom_residue φ (norm_le_one_iff.mp hg i j)).symm

theorem reduceCoeff_natural
    (φ : BoundedSeries R →+* BoundedSeries S)
    (ψ : PowerSeries (ResidueRing R) →+* PowerSeries (ResidueRing S))
    (h : ∀ x, ‖x‖ ≤ 1 → BoundedSeries.reduceCoeff (φ x) = ψ (BoundedSeries.reduceCoeff x))
    (hg : ‖g‖ ≤ 1) :
    (map φ g).reduceCoeff = map ψ g.reduceCoeff :=
  ext fun i j => h _ (norm_le_one_iff.mp hg i j)

theorem reduceCoeff_map_map (φ : R →+*₁ S) (hg : ‖g‖ ≤ 1) :
    (map (BoundedSeries.map φ).toRingHom g).reduceCoeff =
      map (PowerSeries.map (ResidueRing.map φ)) g.reduceCoeff :=
  reduceCoeff_natural _ _ (fun _ => BoundedSeries.reduceCoeff_map φ) hg

theorem reduceCoeff_reparam {x : BoundedSeries R}
    (hx : BoundedSeries.constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    (hg : ‖g‖ ≤ 1) :
    (map (BoundedSeries.reparam x).toRingHom g).reduceCoeff =
      map (PowerSeries.reparam (BoundedSeries.reduceCoeff x)) g.reduceCoeff :=
  reduceCoeff_natural _ _ (fun _ => BoundedSeries.reduceCoeff_reparam hx hx') hg

end

section

/-- Reduce the coefficients in both variables of each integral entry.
As for `reduceCoeff`, send nonintegral entries to zero. -/
def reduceCoeff₂ (g : Unitriangular n (BoundedSeries (BoundedSeries R))) :
    Unitriangular n (PowerSeries (PowerSeries (ResidueRing R))) :=
  map BoundedSeries.residueSeries₂ g.reduction

@[simp] theorem reduceCoeff₂_apply (g : Unitriangular n (BoundedSeries (BoundedSeries R))) (i j) :
    g.reduceCoeff₂ i j = BoundedSeries.reduceCoeff₂ (g i j) := rfl

@[simp] theorem reduceCoeff₂_one : reduceCoeff₂ (1 :
    Unitriangular n (BoundedSeries (BoundedSeries R))) = 1 := by simp [reduceCoeff₂]

variable {g h : Unitriangular n (BoundedSeries (BoundedSeries R))}

theorem reduceCoeff₂_mul (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduceCoeff₂ (g * h) = g.reduceCoeff₂ * h.reduceCoeff₂ := by
  simp [reduceCoeff₂, reduction_mul hg hh]

theorem reduceCoeff₂_inv (hg : ‖g‖ ≤ 1) : reduceCoeff₂ g⁻¹ = g.reduceCoeff₂⁻¹ := by
  simp [reduceCoeff₂, reduction_inv hg]

theorem reduceCoeff₂_div (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduceCoeff₂ (g / h) = g.reduceCoeff₂ / h.reduceCoeff₂ := by
  simp [reduceCoeff₂, reduction_div hg hh]

@[simp] theorem reduceCoeff₂_C (g : Unitriangular n (BoundedSeries R)) :
    (map BoundedSeries.C.toRingHom g).reduceCoeff₂ = map PowerSeries.C g.reduceCoeff :=
  ext fun _ _ => BoundedSeries.reduceCoeff₂_C _

theorem reduceCoeff₂_reparam {x : BoundedSeries (BoundedSeries R)}
    (hx : BoundedSeries.constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    (hg : ‖g‖ ≤ 1) :
    (map (BoundedSeries.reparam x).toRingHom g).reduceCoeff₂ =
      map (PowerSeries.reparam (BoundedSeries.reduceCoeff₂ x)) g.reduceCoeff₂ :=
  ext fun i j => BoundedSeries.reduceCoeff₂_reparam hx hx' (norm_le_one_iff.mp hg i j)

end

variable {g : Unitriangular n (BoundedSeries R)}

theorem reduceCoeff₂_natural
    (φ : BoundedSeries R →+* BoundedSeries (BoundedSeries S))
    (ψ : PowerSeries (ResidueRing R) →+* PowerSeries (PowerSeries (ResidueRing S)))
    (h : ∀ x, ‖x‖ ≤ 1 → BoundedSeries.reduceCoeff₂ (φ x) = ψ (BoundedSeries.reduceCoeff x))
    (hg : ‖g‖ ≤ 1) :
    (map φ g).reduceCoeff₂ = map ψ g.reduceCoeff :=
  ext fun i j => h _ (norm_le_one_iff.mp hg i j)

theorem reduceCoeff₂_translate (hg : ‖g‖ ≤ 1) :
    (map BoundedSeries.translate.toRingHom g).reduceCoeff₂ =
      map PowerSeries.translate g.reduceCoeff :=
  reduceCoeff₂_natural _ _ (fun _ => BoundedSeries.reduceCoeff₂_translate) hg

theorem reduceCoeff₂_map (φ : R →+*₁ BoundedSeries S) (hg : ‖g‖ ≤ 1) :
    (map (BoundedSeries.map φ).toRingHom g).reduceCoeff₂ =
      map (PowerSeries.map (BoundedSeries.reduceCoeffHom φ)) g.reduceCoeff :=
  reduceCoeff₂_natural _ _ (fun _ => BoundedSeries.reduceCoeff₂_map φ) hg

end OAI.LinearAlgebra.Unitriangular
