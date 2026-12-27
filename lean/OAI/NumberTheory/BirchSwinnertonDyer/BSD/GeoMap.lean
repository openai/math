module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Realization of geometric morphisms

Compatibility between the coefficient formalism of geometric matrices
(integral matrices with locally constant conjugation action) and geometric
morphisms of semiabelian varieties over ℚ. We also include the version with markings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped _root_.Matrix

section
open BSD.Common

namespace BSD.P4.Coeff

variable {A B : Coeff}
private lemma lc_aux {G F : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [BaireSpace G] [Countable F] (f : G → F)
    (hc : ∀ x, IsClosed {g | f g = x})
    (hs : ∀ g h h', f h = f h' → f (g * h) = f (g * h')) :
    IsLocallyConstant f := by
  obtain ⟨x, h, hh⟩ := nonempty_interior_of_iUnion_of_closed hc (by ext; simp)
  refine (IsLocallyConstant.iff_eventually_eq f).mpr fun g => ?_
  let k := h * g⁻¹
  have hk : k * g = h := inv_mul_cancel_right h g
  rw [← hk] at hh
  filter_upwards [(continuous_const.mul continuous_id).continuousAt
    (mem_interior_iff_mem_nhds.mp hh)] with g' hg'
  have hh' := interior_subset hh
  simpa using hs k⁻¹ (k * g') (k * g) (Eq.trans hg' (Eq.symm hh'))

/-- In fact, local constancy in the definition of `GeoMap` is automatic:
the orbit is countable and compact homogeneous. -/
lemma isLocallyConstant_of_spec (m : Matrix B.ι A.ι ℤ)
    (c : GalAbs ℚ → Matrix B.ι A.ι ℤ) (p : Nat.Primes)
    (h : ∀ g, B.act p g * m.castInt _ = (c g).castInt _ * A.act p g) :
    IsLocallyConstant c := by
  have eq g : (c g).castInt ℤ_[p] = B.act p g * m.castInt _ * A.act p g⁻¹ := by
    rw [h, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  have slip g h : (c (g * h)).castInt ℤ_[p] =
      B.act p g * (c h).castInt _ * A.act p g⁻¹ := by
    simp only [eq, mul_inv_rev, map_mul, Matrix.mul_assoc]
  apply lc_aux
  · intro x
    have : {g | c g = x} =
        {g | B.act p g * m.castInt _ * A.act p g⁻¹ = x.castInt _} := by
      simp only [← eq, (Matrix.castInt_injective _).eq_iff]
    rw [this]
    exact isClosed_eq
      (((B.continuous_act p).matrix_mul continuous_const).matrix_mul
        ((A.continuous_act p).comp continuous_inv)) continuous_const
  · intro g s t e
    apply Matrix.castInt_injective ℤ_[p]
    rw [slip, slip, e]

end BSD.P4.Coeff
end

namespace BSD.Common

open P4 Coeff

variable {Y Z W : GS ℚ} [Y.IsSemiAV] [Z.IsSemiAV] [W.IsSemiAV] {a b c : Shape}
variable (M : OneMotive Y a) (N : OneMotive Z b) (P : OneMotive W c)

namespace OneMotive

/-- Packet induced by a geometric morphism. -/
def geoCof (u : Y.HomOver Z (AlgebraicClosure ℚ)) (d : Matrix b a ℤ)
    (h : M.IsMapOver N u d) : GeoMap M.cof N.cof where
  matrix := M.geoMat N u d
  conj g := M.geoMat N (u.gal g) d
  spec := h.act
  isLocallyConstant :=
    isLocallyConstant_of_spec _ _ ⟨2, Nat.prime_two⟩ (h.act ⟨2, Nat.prime_two⟩)

lemma geoCof_id : M.geoCof M (𝟙 _) 1 M.isMapOver_id = GeoMap.id M.cof :=
  GeoMap.ext (by simp [geoCof, geoMat, bettiMat_id])

lemma geoCof_zero : M.geoCof N 0 0 (M.isMapOver_zero N) = 0 :=
  GeoMap.ext (by simp [geoCof, geoMat, bettiMat_zero])

variable {M N P} {u u' : Y.HomOver Z (AlgebraicClosure ℚ)} {d d' : Matrix b a ℤ}

lemma geoCof_matrix (h : M.IsMapOver N u d) :
    (M.geoCof N u d h).matrix = M.geoMat N u d := rfl

lemma geoCof_conj (h : M.IsMapOver N u d) (g : GalAbs ℚ) :
    (M.geoCof N u d h).conj g = M.geoMat N (u.gal g) d := rfl

lemma geoCof_shift (h : M.IsMapOver N u d) (g : GalAbs ℚ) :
    (M.geoCof N u d h).shift g = M.geoCof N (u.gal g) d (h.mapOver _) :=
  GeoMap.ext rfl

lemma geoCof_baseChange {u : Y ⟶ Z} (h : M.IsMap N u d) :
    M.geoCof N (u.baseChange _) d h.baseChange = (M.map N u d h).geo := by
  apply GeoMap.ext
  rw [geoCof_matrix, geoMat, GS.NatHom.baseChange_mapOver]
  rfl

lemma geoCof_comp {v : Z.HomOver W (AlgebraicClosure ℚ)} {e : Matrix c b ℤ}
    (h : M.IsMapOver N u d) (k : N.IsMapOver P v e) :
    M.geoCof P (u ≫ v) (e * d) (h.comp k) =
      (N.geoCof P v e k).comp (M.geoCof N u d h) := by
  apply GeoMap.ext
  rw [geoCof_matrix, geoMat, GS.NatHom.comp_mapOver]
  exact (h.mapOver qbarComplex).bettiMat_comp (k.mapOver _)

lemma geoCof_add (h : M.IsMapOver N u d) (k : M.IsMapOver N u' d') :
    M.geoCof N (u + u') (d + d') (h.add k) =
      M.geoCof N u d h + M.geoCof N u' d' k := by
  apply GeoMap.ext
  rw [geoCof_matrix, geoMat, GS.NatHom.add_mapOver]
  exact (h.mapOver qbarComplex).bettiMat_add (k.mapOver _)

end OneMotive

namespace GS.NatHom

variable (u u' : Y.HomOver Z (AlgebraicClosure ℚ)) (v : Z.HomOver W (AlgebraicClosure ℚ))

/-- Packet induced by a geometric morphism. -/
def geoCof : GeoMap Y.cof Z.cof :=
  Y.emptyMotive.geoCof Z.emptyMotive u 0 (OneMotive.isMapOver_empty _ _ _ _)

lemma geoCof_matrix : u.geoCof.matrix = u.geoMat := rfl

lemma geoCof_conj (g : GalAbs ℚ) :
    u.geoCof.conj g = (u.gal g).geoMat := rfl

lemma geoCof_shift (g : GalAbs ℚ) :
    u.geoCof.shift g = (u.gal g).geoCof :=
  GeoMap.ext rfl

lemma baseChange_geoCof (u : Y ⟶ Z) :
    (u.baseChange (AlgebraicClosure ℚ)).geoCof = u.cof.geo :=
  GeoMap.ext u.baseChange_geoMat

@[simp] lemma id_geoMat : (𝟙 _ : Y.HomOver Y (AlgebraicClosure ℚ)).geoMat = 1 := by
  rw [geoMat, id_mapOver, id_bettiMat]

@[simp] lemma zero_geoMat : (0 : Y.HomOver Z (AlgebraicClosure ℚ)).geoMat = 0 := by
  rw [geoMat, zero_mapOver, zero_bettiMat]

lemma comp_geoMat : (u ≫ v).geoMat = v.geoMat * u.geoMat := by
  rw [geoMat, comp_mapOver, comp_bettiMat]

lemma add_geoMat : (u + u').geoMat = u.geoMat + u'.geoMat := by
  rw [geoMat, add_mapOver, add_bettiMat]

@[simp] lemma id_geoCof :
    (𝟙 _ : Y.HomOver Y (AlgebraicClosure ℚ)).geoCof = GeoMap.id Y.cof :=
  GeoMap.ext id_geoMat

@[simp] lemma zero_geoCof : (0 : Y.HomOver Z (AlgebraicClosure ℚ)).geoCof = 0 :=
  GeoMap.ext zero_geoMat

lemma comp_geoCof : (u ≫ v).geoCof = v.geoCof.comp u.geoCof :=
  GeoMap.ext (comp_geoMat _ _)

lemma add_geoCof : (u + u').geoCof = u.geoCof + u'.geoCof :=
  GeoMap.ext (add_geoMat _ _)

end GS.NatHom

variable (Y Z) in
def GS.geoCofHom : Y.HomOver Z (AlgebraicClosure ℚ) →+ GeoMap Y.cof Z.cof :=
  ⟨⟨GS.NatHom.geoCof, GS.NatHom.zero_geoCof⟩, GS.NatHom.add_geoCof⟩

variable {M N} in
lemma OneMotive.ι_geoCof {u : Y.HomOver Z (AlgebraicClosure ℚ)} {d : Matrix b a ℤ}
    (h : M.IsMapOver N u d) :
    (M.geoCof N u d h).comp M.ι.geo = N.ι.geo.comp u.geoCof := by
  apply GeoMap.ext
  rw [GeoMap.comp_matrix, GeoMap.comp_matrix,
      Hom.geo_matrix, Hom.geo_matrix, ι_matrix, ι_matrix]
  exact (h.mapOver qbarComplex).inclMat

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
