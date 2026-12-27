module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res

/-!
# Kummer theory under base change

For restriction along a prolongation. In particular usable at a place,
keeping the global Tate module as coefficients.

Here domains for the local maps are typed using points of the base change,
as in the topology and bounded subgroup APIs; at default transparency
these are defeq `G.pts L` as used in the cocycle APIs. Use
`G.locPoints L` for the corresponding inclusion of global points.
If rewriting across APIs, may need `change`.

Both `[CharZero K]` and `[CharZero L]` are assumed for the maps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
open CategoryTheory CRep

section LocPoints
variable {K : Type} [Field K] (G : GS K) {H : GS K}
    (L : Type) [Field L] [Algebra K L]

/-- Extension of points, with target typed as points of the base change. -/
def locPoints : G.pts K →+ (G.bc (algebraMap K L)).pts L :=
  G.extend K L

lemma locPoints_apply (x : G.pts K) :
    G.locPoints L x = G.extend K L x := rfl

lemma locPoints_natural (u : G ⟶ H) (x : G.pts K) :
    (u.bc (algebraMap K L)).onPts L (G.locPoints L x) =
      H.locPoints L (u.onPts K x) :=
  u.onPts_mapPts _ _

end LocPoints

section Predicates
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {G : GS K} {p : Nat.Primes} {n : ℕ} {x : G.pts K}

lemma IsKummerMod.loc {z : GalAbs K → ntors (G.pts (AlgebraicClosure K)) n}
    (h : G.IsKummerMod n x z) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    G.IsKummerModLoc n i (G.extend K L x) (fun σ => z (GalAbs.restrict i σ)) := by
  obtain ⟨t, ht, hz⟩ := h
  exact ⟨G.mapPts i t,
    by rw [← map_nsmul, ht, mapPts_extend, extend_extend],
    fun σ => by rw [hz, map_sub, mapPts_galRestrict]⟩

lemma IsKummer.loc {z : GalAbs K → G.Tp p} (h : G.IsKummer p x z)
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    G.IsKummerLoc p i (G.extend K L x) (fun σ => z (GalAbs.restrict i σ)) := by
  obtain ⟨t, h0, hp, hz⟩ := h
  refine ⟨fun n => G.mapPts i (t n), ?_, ?_, ?_⟩
  · dsimp only; rw [h0, mapPts_extend, extend_extend]
  · intro n; rw [← map_nsmul, hp]
  · intro σ n; rw [hz, map_sub, mapPts_galRestrict]

end Predicates


variable {K L : Type} [Field K] [Field L] [Algebra K L]
    [CharZero K] [CharZero L]
    (G : GS K) [G.FiniteType] [G.IsSmooth] [G.GeomConnected]
    {H : GS K} [H.FiniteType] [H.IsSmooth] [H.GeomConnected]

section Mod
variable (n : ℕ) [NeZero n] (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

/-- Kummer modulo n over L with coefficients in the restricted representation. -/
def kummerModLoc :
    (G.bc (algebraMap K L)).pts L →+ ((G.torsGal n).res (GalAbs.restrict i)).H1 :=
  (h1Congr (G.resCtors n i)).symm.toLinearMap.toAddMonoidHom.comp
    ((G.bc (algebraMap K L)).kummerMod n)

lemma kummerModLoc_res (x : (G.bc (algebraMap K L)).pts L) :
    h1Congr (G.resCtors n i) (G.kummerModLoc n i x) =
      (G.bc (algebraMap K L)).kummerMod n x :=
  LinearEquiv.apply_symm_apply _ _

lemma kummerModLoc_eq_mk_iff (x : (G.bc (algebraMap K L)).pts L)
    (z : ((G.torsGal n).res (GalAbs.restrict i)).Z1) :
    G.kummerModLoc n i x = H1.mk z ↔
      G.IsKummerModLoc n i x (fun σ => G.torsGalEquiv n (z σ)) := by
  rw [← (h1Congr (G.resCtors n i)).injective.eq_iff, kummerModLoc_res,
    h1Congr_apply, Hom.H1_mk, kummerMod_eq_mk_iff]
  rfl

lemma exists_kummerModLoc_cocycle (x : G.pts L) (t : G.pts (AlgebraicClosure L))
    (ht : n • t = G.extend L (AlgebraicClosure L) x) :
    ∃ z : ((G.torsGal n).res (GalAbs.restrict i)).Z1, ∀ σ,
      G.mapPts i (G.galPtsEquiv (z σ)) = σ.restrictScalars K • t - t := by
  obtain ⟨z, hz⟩ := (G.bc (algebraMap K L)).exists_kummerMod_cocycle n x t ht
  obtain ⟨z, rfl⟩ := (z1Congr (G.resCtors n i)).surjective z
  exact ⟨z, hz⟩

lemma kummerModLoc_eq_zero_iff (x : (G.bc (algebraMap K L)).pts L) :
    G.kummerModLoc n i x = 0 ↔ ∃ y, n • y = x := by
  rw [← (h1Congr (G.resCtors n i)).injective.eq_iff, map_zero,
    kummerModLoc_res, kummerMod_eq_zero_iff]

lemma kummerModLoc_natural (u : G ⟶ H) (x : (G.bc (algebraMap K L)).pts L) :
    ((u.onGalPts.ctors n).res (GalAbs.restrict i)).H1 (G.kummerModLoc n i x) =
      H.kummerModLoc n i ((u.bc (algebraMap K L)).onPts _ x) := by
  obtain ⟨z, hz⟩ := H1.mk_surjective (G.kummerModLoc n i x)
  rw [← hz, Hom.H1_mk]
  exact ((H.kummerModLoc_eq_mk_iff ..).mpr
    (((G.kummerModLoc_eq_mk_iff ..).mp hz.symm).map u)).symm

lemma kummerMod_rest (x : G.pts K) :
    (G.torsGal n).restH1 (GalAbs.restrict i) (G.kummerMod n x) =
      G.kummerModLoc n i (G.locPoints L x) := by
  obtain ⟨z, hz⟩ := H1.mk_surjective (G.kummerMod n x)
  rw [← hz, restH1_mk]
  exact ((G.kummerModLoc_eq_mk_iff ..).mpr
    (((G.kummerMod_eq_mk_iff ..).mp hz.symm).loc i)).symm

lemma isKummerModLoc_iff_cocycle (x : (G.bc (algebraMap K L)).pts L)
    (z : GalAbs L → ntors (G.pts (AlgebraicClosure K)) n) :
    G.IsKummerModLoc n i x z ↔
      ∃ z' : ((G.torsGal n).res (GalAbs.restrict i)).Z1,
        (∀ σ, G.torsGalEquiv n (z' σ) = z σ) ∧ G.kummerModLoc n i x = H1.mk z' := by
  constructor
  · rintro ⟨t, ht, hz⟩
    obtain ⟨z', hz'⟩ := G.exists_kummerModLoc_cocycle n i x t ht
    exact ⟨z', fun σ => Subtype.ext (G.mapPts_injective i ((hz' σ).trans (hz σ).symm)),
      (G.kummerModLoc_eq_mk_iff ..).mpr ⟨t, ht, hz'⟩⟩
  · rintro ⟨z', hz, hx⟩
    rw [← funext hz]
    exact (G.kummerModLoc_eq_mk_iff ..).mp hx

end Mod

section Pow
variable (p : Nat.Primes) (n : ℕ) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

/-- Kummer modulo a p-power over L with coefficients in the restricted representation. -/
def kummerPowLoc :
    ModPow p n ((G.bc (algebraMap K L)).pts L) →ₗ[ℤ_[p]]
      ((G.torsGalP p n).res (GalAbs.restrict i)).H1 :=
  (h1Congr (G.resCtorsP p n i)).symm.toLinearMap.comp
    ((G.bc (algebraMap K L)).kummerPow p n)

lemma kummerPowLoc_res (x : ModPow p n ((G.bc (algebraMap K L)).pts L)) :
    h1Congr (G.resCtorsP p n i) (G.kummerPowLoc p n i x) =
      (G.bc (algebraMap K L)).kummerPow p n x :=
  LinearEquiv.apply_symm_apply _ _

lemma kummerPowLoc_injective : Function.Injective (G.kummerPowLoc p n i) := by
  intro x y h
  apply (G.bc (algebraMap K L)).kummerPow_injective p n
  rw [← G.kummerPowLoc_res p n i x, ← G.kummerPowLoc_res p n i y, h]

lemma kummerPowLoc_mk_eq_iff (x : (G.bc (algebraMap K L)).pts L)
    (z : ((G.torsGalP p n).res (GalAbs.restrict i)).Z1) :
    G.kummerPowLoc p n i (ModPow.mk p n x) = H1.mk z ↔
      G.IsKummerModLoc ((p : ℕ) ^ n) i x (fun σ => G.torsGalEquiv _ (z σ)) := by
  rw [← (h1Congr (G.resCtorsP p n i)).injective.eq_iff, kummerPowLoc_res,
    h1Congr_apply, Hom.H1_mk, kummerPow_mk_eq_iff]
  rfl

lemma kummerPowLoc_natural (u : G ⟶ H)
    (x : ModPow p n ((G.bc (algebraMap K L)).pts L)) :
    ((u.onGalPts.ctorsP p n).res (GalAbs.restrict i)).H1 (G.kummerPowLoc p n i x) =
      H.kummerPowLoc p n i (ModPow.map p n ((u.bc (algebraMap K L)).onPts _) x) := by
  induction x using ModPow.induction_on with
  | _ x =>
    rw [ModPow.map_mk]
    obtain ⟨z, hz⟩ := H1.mk_surjective (G.kummerPowLoc p n i (ModPow.mk p n x))
    rw [← hz, Hom.H1_mk]
    exact ((H.kummerPowLoc_mk_eq_iff ..).mpr
      (((G.kummerPowLoc_mk_eq_iff ..).mp hz.symm).map u)).symm

lemma kummerPow_rest (x : ModPow p n (G.pts K)) :
    (G.torsGalP p n).restH1 (GalAbs.restrict i) (G.kummerPow p n x) =
      G.kummerPowLoc p n i (ModPow.map p n (G.locPoints L) x) := by
  induction x using ModPow.induction_on with
  | _ x =>
    rw [ModPow.map_mk]
    obtain ⟨z, hz⟩ := H1.mk_surjective (G.kummerPow p n (ModPow.mk p n x))
    rw [← hz, restH1_mk]
    exact ((G.kummerPowLoc_mk_eq_iff ..).mpr
      (((G.kummerPow_mk_eq_iff ..).mp hz.symm).loc i)).symm

end Pow

section Integral
variable (p : Nat.Primes) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

/-- Completed Kummer over L with coefficients in the restricted representation. -/
def kummerLocCompletion :
    PadicCompletion p ((G.bc (algebraMap K L)).pts L) →ₗ[ℤ_[p]]
      ((G.TpRep p).res (GalAbs.restrict i)).H1 :=
  (h1Congr (G.resTpRep p i)).symm.toLinearMap.comp
    ((G.bc (algebraMap K L)).kummerCompletion p)

lemma kummerLocCompletion_res (x : PadicCompletion p ((G.bc (algebraMap K L)).pts L)) :
    h1Congr (G.resTpRep p i) (G.kummerLocCompletion p i x) =
      (G.bc (algebraMap K L)).kummerCompletion p x :=
  LinearEquiv.apply_symm_apply _ _

lemma kummerLocCompletion_injective : Function.Injective (G.kummerLocCompletion p i) := by
  intro x y h
  apply (G.bc (algebraMap K L)).kummerCompletion_injective p
  rw [← G.kummerLocCompletion_res p i x, ← G.kummerLocCompletion_res p i y, h]

lemma kummerLocCompletion_proj (n : ℕ)
    (x : PadicCompletion p ((G.bc (algebraMap K L)).pts L)) :
    ((G.galProj p n).res (GalAbs.restrict i)).H1 (G.kummerLocCompletion p i x) =
      G.kummerPowLoc p n i (PadicCompletion.eval n x) := by
  apply (h1Congr (G.resCtorsP p n i)).injective
  rw [kummerPowLoc_res, h1Congr_apply, ← LinearMap.comp_apply, ← Hom.H1_comp,
    res_galProj, Hom.H1_comp, LinearMap.comp_apply, ← h1Congr_apply,
    kummerLocCompletion_res, kummerCompletion_proj]

omit [G.GeomConnected] [CharZero L] in
lemma res_galProj_H1_jointly_injective
    (c d : ((G.TpRep p).res (GalAbs.restrict i)).H1)
    (h : ∀ n,
      ((G.galProj p n).res (GalAbs.restrict i)).H1 c =
        ((G.galProj p n).res (GalAbs.restrict i)).H1 d) :
    c = d :=
  (G.galPts.res (GalAbs.restrict i)).tateProj_H1_jointly_injective p c d h

lemma kummerCompletion_rest (x : PadicCompletion p (G.pts K)) :
    (G.TpRep p).restH1 (GalAbs.restrict i) (G.kummerCompletion p x) =
      G.kummerLocCompletion p i (PadicCompletion.map p (G.locPoints L) x) := by
  apply G.res_galProj_H1_jointly_injective
  intro n
  rw [kummerLocCompletion_proj, PadicCompletion.eval_map, ← LinearMap.comp_apply,
    ← restH1_naturality, LinearMap.comp_apply, kummerCompletion_proj, kummerPow_rest]

lemma kummerLocCompletion_natural (u : G ⟶ H)
    (x : PadicCompletion p ((G.bc (algebraMap K L)).pts L)) :
    ((u.onTpRep p).res (GalAbs.restrict i)).H1 (G.kummerLocCompletion p i x) =
      H.kummerLocCompletion p i (PadicCompletion.map p ((u.bc (algebraMap K L)).onPts _) x) := by
  have h : (u.onTpRep p).res (GalAbs.restrict i) ≫ (H.resTpRep p i).hom =
      (G.resTpRep p i).hom ≫ (u.bc (algebraMap K L)).onTpRep p :=
    CRep.hom_ext (G.resTp_natural p i u)
  apply (h1Congr (H.resTpRep p i)).injective
  rw [kummerLocCompletion_res, h1Congr_apply, ← LinearMap.comp_apply, ← Hom.H1_comp,
    h, Hom.H1_comp, LinearMap.comp_apply, ← h1Congr_apply,
    kummerLocCompletion_res, kummerCompletion_natural]

/-- Kummer over L with coefficients in the restricted representation. -/
def kummerLoc :
    (G.bc (algebraMap K L)).pts L →+ ((G.TpRep p).res (GalAbs.restrict i)).H1 :=
  (G.kummerLocCompletion p i).toAddMonoidHom.comp (PadicCompletion.of p)

lemma kummerLocCompletion_of (x : (G.bc (algebraMap K L)).pts L) :
    G.kummerLocCompletion p i (PadicCompletion.of p x) = G.kummerLoc p i x := rfl

lemma kummerLoc_res (x : (G.bc (algebraMap K L)).pts L) :
    h1Congr (G.resTpRep p i) (G.kummerLoc p i x) =
      (G.bc (algebraMap K L)).kummer p x := by
  rw [← kummerLocCompletion_of, kummerLocCompletion_res, kummerCompletion_of]

lemma kummerLoc_proj (n : ℕ) (x : (G.bc (algebraMap K L)).pts L) :
    ((G.galProj p n).res (GalAbs.restrict i)).H1 (G.kummerLoc p i x) =
      G.kummerPowLoc p n i (ModPow.mk p n x) := by
  rw [← kummerLocCompletion_of, kummerLocCompletion_proj, PadicCompletion.eval_of]

lemma kummer_rest (x : G.pts K) :
    (G.TpRep p).restH1 (GalAbs.restrict i) (G.kummer p x) =
      G.kummerLoc p i (G.locPoints L x) := by
  rw [← kummerCompletion_of, kummerCompletion_rest, PadicCompletion.map_of,
    kummerLocCompletion_of]

lemma kummerLoc_natural (u : G ⟶ H) (x : (G.bc (algebraMap K L)).pts L) :
    ((u.onTpRep p).res (GalAbs.restrict i)).H1 (G.kummerLoc p i x) =
      H.kummerLoc p i ((u.bc (algebraMap K L)).onPts _ x) := by
  rw [← kummerLocCompletion_of, kummerLocCompletion_natural,
    PadicCompletion.map_of, kummerLocCompletion_of]

lemma kummerLoc_eq_mk_iff (x : (G.bc (algebraMap K L)).pts L)
    (z : ((G.TpRep p).res (GalAbs.restrict i)).Z1) :
    G.kummerLoc p i x = H1.mk z ↔ G.IsKummerLoc p i x z := by
  rw [← (h1Congr (G.resTpRep p i)).injective.eq_iff, kummerLoc_res,
    h1Congr_apply, Hom.H1_mk, kummer_eq_mk_iff]
  rfl

lemma exists_kummerLoc_cocycle (x : G.pts L) (t : ℕ → G.pts (AlgebraicClosure L))
    (h0 : t 0 = G.extend L (AlgebraicClosure L) x)
    (hp : ∀ n, (p : ℕ) • t (n + 1) = t n) :
    ∃ z : ((G.TpRep p).res (GalAbs.restrict i)).Z1,
      ∀ σ n, G.mapPts i (z σ n) = σ.restrictScalars K • t n - t n := by
  obtain ⟨z, hz⟩ := (G.bc (algebraMap K L)).exists_kummer_cocycle p x t h0 hp
  obtain ⟨z, rfl⟩ := (z1Congr (G.resTpRep p i)).surjective z
  exact ⟨z, hz⟩

lemma exists_isKummerLoc (x : G.pts L) :
    ∃ z : ((G.TpRep p).res (GalAbs.restrict i)).Z1, G.IsKummerLoc p i x z := by
  obtain ⟨z, hz⟩ := H1.mk_surjective (G.kummerLoc p i x)
  exact ⟨z, (G.kummerLoc_eq_mk_iff ..).mp hz.symm⟩

lemma isKummerLoc_iff_cocycle (x : (G.bc (algebraMap K L)).pts L)
    (z : GalAbs L → G.Tp p) :
    G.IsKummerLoc p i x z ↔
      ∃ z' : ((G.TpRep p).res (GalAbs.restrict i)).Z1,
        (∀ σ, z' σ = z σ) ∧ G.kummerLoc p i x = H1.mk z' := by
  constructor
  · rintro ⟨t, h0, hp, hz⟩
    obtain ⟨z', hz'⟩ := G.exists_kummerLoc_cocycle p i x t h0 hp
    exact ⟨z', fun σ => Tate.ext fun n =>
      G.mapPts_injective i ((hz' σ n).trans (hz σ n).symm),
      (G.kummerLoc_eq_mk_iff ..).mpr ⟨t, h0, hp, hz'⟩⟩
  · rintro ⟨z', hz, hx⟩
    rw [← funext hz]
    exact (G.kummerLoc_eq_mk_iff ..).mp hx

end Integral

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
