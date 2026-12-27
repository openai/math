module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver

/-!
# Functoriality of the coefficient

Morphisms over ℚ induce morphisms of coefficients. More generally,
we consider morphisms over ℂ and the resulting integral matrices; if
the morphisms are defined over ℚbar, the matrices transform equivariantly
with the morphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Matrix Matrix

namespace BSD.Common

open P4

variable {Y Z W : GS ℚ} {a b c : Shape}
variable (M : OneMotive Y a) (N : OneMotive Z b) (P : OneMotive W c)

namespace OneMotive

variable {K L : Type} [CommRing K] [CommRing L] [Algebra ℚ K] [Algebra ℚ L]

/-- Condition for a morphism over K. -/
def IsMapOver (u : Y.HomOver Z K) (d : Matrix b a ℤ) : Prop :=
  ∀ v, u.onBase (Y.extend ℚ K (M.points v)) =
    Z.extend ℚ K (N.points (d *ᵥ v))

variable {M N} in
lemma IsMap.baseChange {u : Y ⟶ Z} {d : Matrix b a ℤ}
    (h : M.IsMap N u d) :
    M.IsMapOver N (u.baseChange K) d := by
  intro v
  rw [← h]
  exact u.onPts_mapPts _ _

lemma isMapOver_id : M.IsMapOver M (𝟙 _ : Y.HomOver Y K) 1 := by
  intro v
  rw [one_mulVec]
  rfl

lemma isMapOver_zero : M.IsMapOver N (0 : Y.HomOver Z K) 0 := by
  intro v
  rw [zero_mulVec, map_zero, map_zero]
  rfl

lemma isMapOver_empty [IsEmpty a] (u : Y.HomOver Z K) (d : Matrix b a ℤ) :
    M.IsMapOver N u d := by
  intro v
  rw [Subsingleton.elim v 0]
  simp

namespace IsMapOver

variable {M N P} {u u' : Y.HomOver Z K} {d d' : Matrix b a ℤ}

lemma comp {u' : Z.HomOver W K} {d' : Matrix c b ℤ}
    (h : M.IsMapOver N u d) (h' : N.IsMapOver P u' d') :
    M.IsMapOver P (u ≫ u') (d' * d) := by
  intro v
  rw [← mulVec_mulVec, ← h', ← h]
  rfl

lemma add (h : M.IsMapOver N u d) (h' : M.IsMapOver N u' d') :
    M.IsMapOver N (u + u') (d + d') := by
  intro v
  rw [add_mulVec, map_add, map_add, ← h, ← h']
  rfl

lemma mapOver (h : M.IsMapOver N u d) (i : K →ₐ[ℚ] L) :
    M.IsMapOver N (u.mapOver i) d := by
  intro v
  rw [← Y.mapPts_extend i, GS.NatHom.mapOver_naturality, h, GS.mapPts_extend]

end IsMapOver

/-- The Betti matrix of a map over ℂ. This has the intended meaning
for semiabelian varieties and when `IsMapOver` holds. -/
def bettiMat (u : Y.HomOver Z ℂ) (d : Matrix b a ℤ) :
    Matrix N.shape M.shape ℤ :=
  N.vecMat ((Matrix.toLin' d).comp M.proj)
    ((u.lie.restrictScalars ℤ).comp M.perZ)

/-- The Betti matrix for a map over ℚbar. -/
abbrev geoMat (u : Y.HomOver Z (AlgebraicClosure ℚ)) (d : Matrix b a ℤ) :
    Matrix N.shape M.shape ℤ :=
  M.bettiMat N (u.mapOver qbarComplex) d

end OneMotive

namespace GS.NatHom

/-- The Betti matrix, absolute version. -/
def bettiMat (u : Y.HomOver Z ℂ) : Matrix Z.cofShape Y.cofShape ℤ :=
  Y.emptyMotive.bettiMat Z.emptyMotive u 0

abbrev geoMat (u : Y.HomOver Z (AlgebraicClosure ℚ)) :
    Matrix Z.cofShape Y.cofShape ℤ :=
  (u.mapOver qbarComplex).bettiMat

end GS.NatHom

variable [Y.IsSemiAV] [Z.IsSemiAV] [W.IsSemiAV]

namespace OneMotive

namespace IsMapOver

variable {M N P} {u u' : Y.HomOver Z ℂ} {d d' : Matrix b a ℤ}

lemma betti_spec (h : M.IsMapOver N u d) (v : M.shape → ℤ) :
    N.proj (M.bettiMat N u d *ᵥ v) = d *ᵥ M.proj v ∧
    N.perZ (M.bettiMat N u d *ᵥ v) = u.lie (M.perZ v) := by
  unfold bettiMat
  refine N.vecMat_spec _ _ ?_ v
  intro w
  exact (Inputs.exp_nat Y u (M.perZ w)).trans
    ((congrArg u.onBase (M.exp_perZ w)).trans (h (M.proj w)))

lemma proj (h : M.IsMapOver N u d) (v : M.shape → ℤ) :
    N.proj (M.bettiMat N u d *ᵥ v) = d *ᵥ M.proj v :=
  (h.betti_spec v).1

lemma perZ (h : M.IsMapOver N u d) (v : M.shape → ℤ) :
    N.perZ (M.bettiMat N u d *ᵥ v) = u.lie (M.perZ v) :=
  (h.betti_spec v).2

lemma per (h : M.IsMapOver N u d) (v : M.shape → ℂ) :
    N.per ((M.bettiMat N u d).castInt ℂ *ᵥ v) = u.lie (M.per v) := by
  rw [per_castInt_mulVec, per_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, ← mulVec_single_one, h.perZ, perZ_single, one_smul]

lemma projMat (h : M.IsMapOver N u d) :
    N.projMat ℤ * M.bettiMat N u d = d * M.projMat ℤ := by
  apply ext_of_mulVec_single
  intro
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_projMat, mulVec_projMat, h.proj]

lemma bettiMat_comp {u' : Z.HomOver W ℂ} {d' : Matrix c b ℤ}
    (h : M.IsMapOver N u d) (h' : N.IsMapOver P u' d') :
    M.bettiMat P (u ≫ u') (d' * d) = N.bettiMat P u' d' * M.bettiMat N u d := by
  apply ext_of_mulVec_single
  intro
  rw [← mulVec_mulVec]
  apply P.ext_perZ
  · rw [(h.comp h').proj, h'.proj, h.proj, mulVec_mulVec]
  · rw [(h.comp h').perZ, h'.perZ, h.perZ]; rfl

lemma bettiMat_add (h : M.IsMapOver N u d) (h' : M.IsMapOver N u' d') :
    M.bettiMat N (u + u') (d + d') = M.bettiMat N u d + M.bettiMat N u' d' := by
  apply ext_of_mulVec_single
  intro
  rw [add_mulVec]
  apply N.ext_perZ
  · rw [(h.add h').proj, map_add, h.proj, h'.proj, add_mulVec]
  · rw [(h.add h').perZ, map_add, h.perZ, h'.perZ]; rfl

end IsMapOver

lemma bettiMat_id : M.bettiMat M (𝟙 _) 1 = 1 := by
  apply ext_of_mulVec_single
  intro
  rw [one_mulVec]
  apply M.ext_perZ
  · rw [M.isMapOver_id.proj, one_mulVec]
  · rw [M.isMapOver_id.perZ]; rfl

lemma bettiMat_zero : M.bettiMat N 0 0 = 0 := by
  apply ext_of_mulVec_single
  intro
  rw [zero_mulVec]
  apply N.ext_perZ
  · rw [(M.isMapOver_zero N).proj, zero_mulVec, map_zero]
  · rw [(M.isMapOver_zero N).perZ, map_zero]; rfl

end OneMotive

namespace GS.NatHom

open OneMotive

lemma bettiMat_perZ (u : Y.HomOver Z ℂ) (v : Y.cofShape → ℤ) :
    Z.perZ (u.bettiMat *ᵥ v) = u.lie (Y.perZ v) :=
  (isMapOver_empty Y.emptyMotive Z.emptyMotive u 0).perZ v

lemma bettiMat_per (u : Y.HomOver Z ℂ) (v : Y.cofShape → ℂ) :
    Z.per (u.bettiMat.castInt ℂ *ᵥ v) = u.lie (Y.per v) :=
  (isMapOver_empty Y.emptyMotive Z.emptyMotive u 0).per v

@[simp] lemma id_bettiMat : (𝟙 _ : Y.HomOver Y ℂ).bettiMat = 1 := by
  apply ext_of_mulVec_single
  intro
  apply Y.perZ_injective
  rw [bettiMat_perZ, one_mulVec]
  rfl

@[simp] lemma zero_bettiMat : (0 : Y.HomOver Z ℂ).bettiMat = 0 :=
  bettiMat_zero ..

lemma add_bettiMat (u u' : Y.HomOver Z ℂ) :
    (u + u').bettiMat = u.bettiMat + u'.bettiMat := by
  apply ext_of_mulVec_single
  intro
  apply Z.perZ_injective
  rw [bettiMat_perZ, add_mulVec, map_add, bettiMat_perZ, bettiMat_perZ]
  rfl

lemma comp_bettiMat (u : Y.HomOver Z ℂ) (u' : Z.HomOver W ℂ) :
    (u ≫ u').bettiMat = u'.bettiMat * u.bettiMat := by
  apply ext_of_mulVec_single
  intro
  apply W.perZ_injective
  rw [bettiMat_perZ, ← mulVec_mulVec, bettiMat_perZ, bettiMat_perZ]
  rfl

end GS.NatHom

namespace GS

/-- The Betti matrix is additive. -/
def bettiMatHom : Y.HomOver Z ℂ →+ Matrix Z.cofShape Y.cofShape ℤ :=
  ⟨⟨NatHom.bettiMat, NatHom.zero_bettiMat⟩, NatHom.add_bettiMat⟩

end GS

namespace OneMotive

variable {M N} {d : Matrix b a ℤ}

namespace IsMapOver

lemma incl {u : Y.HomOver Z ℂ} (h : M.IsMapOver N u d) (v : Y.cofShape → ℤ) :
    M.bettiMat N u d *ᵥ M.incl v = N.incl (u.bettiMat *ᵥ v) := by
  apply N.ext_perZ
  · rw [h.proj, proj_incl, mulVec_zero, proj_incl]
  · rw [h.perZ, perZ_incl, perZ_incl, u.bettiMat_perZ]

lemma inclMat {u : Y.HomOver Z ℂ} (h : M.IsMapOver N u d) :
    M.bettiMat N u d * M.inclMat ℤ = N.inclMat ℤ * u.bettiMat := by
  apply ext_of_mulVec_single
  intro
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_inclMat, mulVec_inclMat, h.incl]

variable {u : Y.HomOver Z (AlgebraicClosure ℚ)}

lemma endpoint (h : M.IsMapOver N u d) (n : ℕ) (v : M.shape → ℤ) :
    N.endpoint n (M.geoMat N u d *ᵥ v) = u.onBase (M.endpoint n v) := by
  apply HasEndpoints.injective
  rw [← u.mapOver_naturality, map_endpoint, map_endpoint, geoMat,
    (h.mapOver qbarComplex).perZ, ← map_smul]
  exact Inputs.exp_nat ..

lemma transform (h : M.IsMapOver N u d) {σ : GalAbs ℚ} {n : ℕ}
    {v w : M.shape → ℤ} (ht : M.Transform σ n v w) :
    N.Transform σ n (M.geoMat N u d *ᵥ v) (M.geoMat N (u.gal σ) d *ᵥ w) := by
  have h' : M.IsMapOver N (u.gal σ) d := h.mapOver _
  constructor
  · rw [geoMat, geoMat, (h.mapOver qbarComplex).proj, (h'.mapOver qbarComplex).proj, ht.proj]
  · rw [h.endpoint, h'.endpoint, ht.endpoint]
    exact u.gal_naturality _ _

lemma act (h : M.IsMapOver N u d) (p : Nat.Primes) (σ : GalAbs ℚ) :
    N.cof.act p σ * (M.geoMat N u d).castInt _ =
      (M.geoMat N (u.gal σ) d).castInt _ * M.cof.act p σ := by
  apply mat_ext_red
  intro k
  have hn := pow_ne_zero k p.prop.ne_zero
  obtain ⟨X, hX⟩ := M.exists_transformMat σ hn
  obtain ⟨X', hX'⟩ := N.exists_transformMat σ hn
  rw [Matrix.map_mul, Matrix.map_mul, act_red hX, act_red hX',
    map_castInt, map_castInt, ← castInt_mul, ← castInt_mul]
  ext i j
  let v : M.shape → ℤ := Pi.single j 1
  have e := (hX' _).mod_eq (h.transform (hX v)) hn i
  unfold v at e
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one, mulVec_single_one] at e
  exact e

end IsMapOver

variable (M N)

/-- The morphism of coefficients induced by a morphism over ℚ. -/
def map (u : Y ⟶ Z) (d : Matrix b a ℤ) (h : M.IsMap N u d) :
    M.cof ⟶ N.cof where
  matrix := M.bettiMat N (u.baseChange ℂ) d
  isEquivariant p σ := by
    have H := h.baseChange.act p σ
    rw [GS.NatHom.baseChange_gal, geoMat, GS.NatHom.baseChange_mapOver] at H
    exact H

variable {M N P} {u : Y ⟶ Z}

lemma map_matrix (h : M.IsMap N u d) :
    (M.map N u d h).matrix = M.bettiMat N (u.baseChange ℂ) d := rfl

lemma id_map_cof : M.map M (𝟙 _) 1 M.isMap_id = 𝟙 M.cof :=
  Coeff.hom_ext (M.bettiMat_id)

lemma zero_map_cof : M.map N 0 0 (M.isMap_zero N) = 0 :=
  Coeff.hom_ext (M.bettiMat_zero N)

lemma comp_map_cof {u' : Z ⟶ W} {d' : Matrix c b ℤ}
    (h : M.IsMap N u d) (h' : N.IsMap P u' d') :
    M.map P (u ≫ u') (d' * d) (h.comp h') =
      M.map N u d h ≫ N.map P u' d' h' :=
  Coeff.hom_ext (by
    rw [Coeff.comp_matrix, map_matrix, map_matrix, map_matrix, GS.NatHom.comp_baseChange]
    exact h.baseChange.bettiMat_comp h'.baseChange)

lemma add_map_cof {u' : Y ⟶ Z} {d' : Matrix b a ℤ}
    (h : M.IsMap N u d) (h' : M.IsMap N u' d') :
    M.map N (u + u') (d + d') (h.add h') =
      M.map N u d h + M.map N u' d' h' :=
  Coeff.hom_ext (by
    rw [Coeff.add_matrix, map_matrix, map_matrix, map_matrix, GS.NatHom.add_baseChange]
    exact h.baseChange.bettiMat_add h'.baseChange)

lemma perZ_map (h : M.IsMap N u d) (v : M.shape → ℤ) :
    N.perZ ((M.map N u d h).matrix *ᵥ v) = u.lieOver ℂ (M.perZ v) :=
  h.baseChange.perZ v

lemma per_map (h : M.IsMap N u d) (v : M.shape → ℂ) :
    N.per ((M.map N u d h).matrix.castInt ℂ *ᵥ v) = u.lieOver ℂ (M.per v) :=
  h.baseChange.per v

lemma proj_map (h : M.IsMap N u d) (v : M.shape → ℤ) :
    N.proj ((M.map N u d h).matrix *ᵥ v) = d *ᵥ M.proj v :=
  h.baseChange.proj v

lemma endpoint_map (h : M.IsMap N u d) (n : ℕ) (v : M.shape → ℤ) :
    N.endpoint n ((M.map N u d h).matrix *ᵥ v) = u.onPts _ (M.endpoint n v) := by
  have H := h.baseChange.endpoint n v
  rw [geoMat, GS.NatHom.baseChange_mapOver] at H
  exact H

end OneMotive

namespace GS.NatHom

open OneMotive

lemma geoMat_endpoint (u : Y.HomOver Z (AlgebraicClosure ℚ))
    (n : ℕ) (v : Y.cofShape → ℤ) :
    Z.emptyMotive.endpoint n (u.geoMat *ᵥ v) =
      u.onBase (Y.emptyMotive.endpoint n v) :=
  (Y.emptyMotive.isMapOver_empty Z.emptyMotive u 0).endpoint n v

lemma act_geoMat (u : Y.HomOver Z (AlgebraicClosure ℚ))
    (p : Nat.Primes) (σ : GalAbs ℚ) :
    Z.cof.act p σ * u.geoMat.castInt _ = (u.gal σ).geoMat.castInt _ * Y.cof.act p σ :=
  (Y.emptyMotive.isMapOver_empty Z.emptyMotive u 0).act p σ

/-- The induced morphism of coefficients. -/
def cof (u : Y ⟶ Z) : Y.cof ⟶ Z.cof :=
  Y.emptyMotive.map Z.emptyMotive u 0 (isMap_empty _ _ _ _)

lemma cof_matrix (u : Y ⟶ Z) :
    u.cof.matrix = (u.baseChange ℂ).bettiMat := rfl

lemma perZ_cof (u : Y ⟶ Z) (v : Y.cofShape → ℤ) :
    Z.perZ (u.cof.matrix *ᵥ v) = u.lieOver ℂ (Y.perZ v) :=
  (u.baseChange ℂ).bettiMat_perZ v

lemma per_cof (u : Y ⟶ Z) (v : Y.cofShape → ℂ) :
    Z.per (u.cof.matrix.castInt ℂ *ᵥ v) = u.lieOver ℂ (Y.per v) :=
  (u.baseChange ℂ).bettiMat_per v

lemma endpoint_cof (u : Y ⟶ Z) (n : ℕ) (v : Y.cofShape → ℤ) :
    Z.emptyMotive.endpoint n (u.cof.matrix *ᵥ v) =
      u.onPts _ (Y.emptyMotive.endpoint n v) :=
  endpoint_map (isMap_empty _ _ _ _) n v

@[simp] lemma id_cof : (𝟙 Y : Y ⟶ Y).cof = 𝟙 Y.cof :=
  Coeff.hom_ext id_bettiMat

@[simp] lemma zero_cof : (0 : Y ⟶ Z).cof = 0 :=
  Coeff.hom_ext zero_bettiMat

lemma comp_cof (u : Y ⟶ Z) (v : Z ⟶ W) :
    (u ≫ v).cof = u.cof ≫ v.cof :=
  Coeff.hom_ext (by
    rw [Coeff.comp_matrix, cof_matrix, cof_matrix, cof_matrix, comp_baseChange,
      comp_bettiMat])

lemma add_cof (u v : Y ⟶ Z) : (u + v).cof = u.cof + v.cof :=
  Coeff.hom_ext (by
    rw [Coeff.add_matrix, cof_matrix, cof_matrix, cof_matrix, add_baseChange,
      add_bettiMat])

lemma baseChange_geoMat (u : Y ⟶ Z) :
    (u.baseChange (AlgebraicClosure ℚ)).geoMat = u.cof.matrix := by
  rw [geoMat, baseChange_mapOver, cof_matrix]

end GS.NatHom

namespace GS

variable (Y Z) in
def cofHom : (Y ⟶ Z) →+ (Y.cof ⟶ Z.cof) :=
  ⟨⟨NatHom.cof, NatHom.zero_cof⟩, NatHom.add_cof⟩

@[simps hom inv]
def cofIso (e : Y ≅ Z) : Y.cof ≅ Z.cof where
  hom := e.hom.cof
  inv := e.inv.cof
  hom_inv_id := by rw [← NatHom.comp_cof, e.hom_inv_id, NatHom.id_cof]
  inv_hom_id := by rw [← NatHom.comp_cof, e.inv_hom_id, NatHom.id_cof]

end GS

namespace OneMotive

/-- The first-block inclusion on coefficients. -/
def ι : Y.cof ⟶ M.cof :=
  Y.emptyMotive.map M (𝟙 _) 0 (isMap_empty _ _ _ _)

lemma ι_matrix : M.ι.matrix = M.inclMat ℤ := by
  apply ext_of_mulVec_single
  intro i
  rw [mulVec_inclMat, ι]
  apply M.ext_perZ
  · rw [proj_incl, proj_map, zero_mulVec]
  · rw [perZ_incl, perZ_map]
    rfl

lemma ι_map {u : Y ⟶ Z} {d : Matrix b a ℤ} (h : M.IsMap N u d) :
    M.ι ≫ M.map N u d h = u.cof ≫ N.ι := by
  apply Coeff.hom_ext
  rw [Coeff.comp_matrix, Coeff.comp_matrix, ι_matrix, ι_matrix, map_matrix,
    GS.NatHom.cof_matrix]
  exact h.baseChange.inclMat

@[simp] lemma ι_empty : Y.emptyMotive.ι = 𝟙 Y.cof := by
  apply Coeff.hom_ext
  rw [ι_matrix, Coeff.id_matrix]
  apply ext_of_mulVec_single
  intro
  apply Y.perZ_injective
  rw [mulVec_inclMat, one_mulVec]
  exact Y.emptyMotive.perZ_incl _

variable {M N}

/-- Isomorphism from an isomorphism on targets and source lattices
satisfying the morphism condition. -/
def mapIso (e : Y ≅ Z) (d : Matrix b a ℤ) (d' : Matrix a b ℤ)
    (ha : d' * d = 1) (hb : d * d' = 1) (h : M.IsMap N e.hom d) :
    M.cof ≅ N.cof where
  hom := M.map N e.hom d h
  inv := N.map M e.inv d' (h.inv hb)
  hom_inv_id := by
    rw [← comp_map_cof]
    apply Coeff.hom_ext
    rw [map_matrix, e.hom_inv_id, ha, Coeff.id_matrix, GS.NatHom.id_baseChange, bettiMat_id]
  inv_hom_id := by
    rw [← comp_map_cof]
    apply Coeff.hom_ext
    rw [map_matrix, e.inv_hom_id, hb, Coeff.id_matrix, GS.NatHom.id_baseChange, bettiMat_id]

variable (M)

/-- Changing logarithm choices. -/
def logIso (N : OneMotive Y a) (h : M.point = N.point) : M.cof ≅ N.cof :=
  mapIso (Iso.refl _) 1 1 (one_mul _) (one_mul _)
    ((M.isMap_one_iff ..).mpr (fun i => congrFun h i))

end OneMotive

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
