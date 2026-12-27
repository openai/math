module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.IsKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NeronModPow

/-!
# Kummer theory, finite level

For a smooth geometrically connected commutative group scheme of finite type
over a field of characteristic zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.CRep

/-- Pass from ℤ- to ℤp-cohomology on p-power torsion (identity on cocycles). -/
def ctorsAbH1 {G : Type} [Group G] [TopologicalSpace G] (M : CRep ℤ G)
    (p : Nat.Primes) (n : ℕ) :
    (M.ctors ((p : ℕ) ^ n)).H1 ≃+ (M.ctorsP p n).H1 :=
  (M.ctorsP p n).abH1

open CategoryTheory

variable {G : Type} [Group G] [TopologicalSpace G] (M : CRep ℤ G)
    (p : Nat.Primes) (n : ℕ)

/-- Map on H¹ from the inclusion of p-power torsion.

For geometric points this is the obstruction to a class being Kummer.
-/
def ctorsObs : (M.ctorsP p n).H1 →+ M.H1 :=
  (M.ctorsIncl _).H1.toAddMonoidHom.comp (M.ctorsAbH1 p n).symm.toAddMonoidHom

lemma ctorsObs_lower {m n : ℕ} (h : m ≤ n) (c : (M.ctorsP p n).H1) :
    M.ctorsObs p m ((M.ctorsLower p h).H1 c) =
      (p : ℕ) ^ (n - m) • M.ctorsObs p n c := by
  cases c with
  | mk z =>
    let z' := (M.ctorsIncl _).Z1 ((M.ctorsP p n).abZ1.symm z)
    change _ = _ • H1.mk z'
    rw [← map_nsmul]
    rfl

lemma ctorsObs_raise {m n : ℕ} (h : m ≤ n) (c : (M.ctorsP p m).H1) :
    M.ctorsObs p n ((M.ctorsRaise p h).H1 c) =
      M.ctorsObs p m c := by
  cases c; rfl

lemma ctorsObs_map {G' : Type} [Group G'] [TopologicalSpace G'] (φ : G' →ₜ* G)
    {M' : CRep ℤ G'} (f : M.res φ ⟶ M') (c : (M.ctorsP p n).H1) :
    M'.ctorsObs p n (mapH1 φ (f.ctorsP p n) c) =
      mapH1 φ f (M.ctorsObs p n c) := by
  cases c; rfl

end BSD.Common.CRep

namespace BSD.Common.GS
open CategoryTheory CRep

variable {K : Type} [Field K] (G : GS K)

abbrev torsGalP [G.LocallyFiniteType] (p : Nat.Primes) (n : ℕ) :
    CRep ℤ_[p] (GalAbs K) :=
  G.galPts.ctorsP p n

/-- Unpack a torsion point of the Galois module. -/
def torsGalEquiv [G.LocallyFiniteType] (n : ℕ) :
    G.torsGal n ≃+ ntors (G.pts (AlgebraicClosure K)) n :=
  .refl _

lemma torsGalEquiv_val [G.LocallyFiniteType] (n : ℕ) (z : G.torsGal n) :
    (G.torsGalEquiv n z).val = G.galPtsEquiv z := rfl

variable [CharZero K]

/-- Rational points are Galois invariants. -/
def galPointEquiv [G.LocallyFiniteType] : G.pts K ≃+ G.galPts.invariants :=
  AddEquiv.ofBijective (G.galPoint.codRestrict G.galPts.invariants (fun x σ => G.ρ_galPoint σ x))
    ⟨fun _ _ h => G.galPoint_injective (congrArg Subtype.val h), fun y =>
      (G.galPoint_surj y y.2).elim fun x hx => ⟨x, Subtype.ext hx⟩⟩

@[simp] lemma galPointEquiv_val [G.LocallyFiniteType] (x : G.pts K) :
    (G.galPointEquiv x : G.galPts) = G.galPoint x := rfl

variable [G.FiniteType] [G.IsSmooth] [G.GeomConnected]
    {H : GS K} [H.FiniteType] [H.IsSmooth] [H.GeomConnected]

section Mod
variable (n : ℕ) [NeZero n]

lemma kummerSES :
    LeftStrictSES (G.galPts.ctorsIncl n) (n • 𝟙 G.galPts) where
  injective := Subtype.val_injective
  inducing := Topology.IsInducing.subtypeVal
  exact := fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩
  surjective := G.surjective_nsmul (algebraMap K (AlgebraicClosure K)) n

/-- Finite-level Kummer map. -/
def kummerMod : G.pts K →+ (G.torsGal n).H1 :=
  (G.kummerSES n).connecting.toAddMonoidHom.comp G.galPointEquiv.toAddMonoidHom

lemma kummerMod_eq_mk_iff (x : G.pts K) (z : (G.torsGal n).Z1) :
    G.kummerMod n x = H1.mk z ↔ G.IsKummerMod n x (fun σ => G.torsGalEquiv n (z σ)) := by
  change (G.kummerSES n).connecting (G.galPointEquiv x) = _ ↔ _
  rw [LeftStrictSES.connecting_eq_iff]
  constructor
  · rintro ⟨t, ht, hz⟩
    exact ⟨G.galPtsEquiv t, ht, fun σ => DFunLike.congr_fun hz σ⟩
  · rintro ⟨t, ht, hz⟩
    exact ⟨G.galPtsEquiv.symm t, ht, Z1.ext hz⟩

lemma exists_kummerMod_cocycle (x : G.pts K) (t : G.pts (AlgebraicClosure K))
    (ht : n • t = G.extend K (AlgebraicClosure K) x) :
    ∃ z : (G.torsGal n).Z1, ∀ σ, G.galPtsEquiv (z σ) = σ • t - t := by
  let s := G.kummerSES n
  have hm : (n • 𝟙 G.galPts) (G.galPtsEquiv.symm t) = G.galPointEquiv x := ht
  obtain ⟨z, hz⟩ := s.exists_coboundary_preimage (G.galPtsEquiv.symm t)
    (by rw [hm]; exact Subtype.prop _)
  exact ⟨z, fun σ => DFunLike.congr_fun hz σ⟩

lemma isKummerMod_iff (x : G.pts K) (z : GalAbs K → ntors (G.pts (AlgebraicClosure K)) n) :
    G.IsKummerMod n x z ↔
    ∃ z' : (G.torsGal n).Z1, (∀ σ, G.torsGalEquiv n (z' σ) = z σ) ∧ G.kummerMod n x = H1.mk z' := by
  constructor
  · rintro ⟨t, ht, hz⟩
    obtain ⟨z', hz'⟩ := G.exists_kummerMod_cocycle n x t ht
    exact ⟨z', fun σ => Subtype.ext ((hz' σ).trans (hz σ).symm),
      (G.kummerMod_eq_mk_iff ..).mpr ⟨t, ht, hz'⟩⟩
  · rintro ⟨z', hz, hx⟩
    rw [← funext hz]
    exact (G.kummerMod_eq_mk_iff ..).mp hx

lemma kummerMod_eq_zero_iff (x : G.pts K) :
    G.kummerMod n x = 0 ↔ ∃ y, n • y = x := by
  change (G.kummerSES n).connecting (G.galPointEquiv x) = _ ↔ _
  rw [(G.kummerSES n).exact_connecting_left]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := G.galPointEquiv.surjective y
    exact ⟨a, G.galPointEquiv.injective ((map_nsmul _ n a).trans hy)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨G.galPointEquiv y, (map_nsmul G.galPointEquiv n y).symm⟩

lemma kummerMod_exact :
    Function.Exact (G.kummerMod n) (G.galPts.ctorsIncl n).H1 := by
  intro c
  rw [(G.kummerSES n).exact_connecting_right]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := G.galPointEquiv.surjective x
    exact ⟨a, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨G.galPointEquiv x, rfl⟩

lemma kummerMod_ctors_exact (c : G.galPts.H1) :
    n • c = 0 ↔ ∃ z, (G.galPts.ctorsIncl n).H1 z = c := by
  simpa only [Hom.H1_nsmul, Hom.H1_id, LinearMap.smul_apply, LinearMap.id_apply]
    using! (G.kummerSES n).H1_exact c

lemma kummerMod_natural (u : G ⟶ H) (x : G.pts K) :
    (u.onGalPts.ctors n).H1 (G.kummerMod n x) = H.kummerMod n (u.onPts _ x) := by
  obtain ⟨z, hz⟩ := H1.mk_surjective (G.kummerMod n x)
  rw [← hz, Hom.H1_mk]
  exact ((H.kummerMod_eq_mk_iff ..).mpr (((G.kummerMod_eq_mk_iff ..).mp hz.symm).map u)).symm

end Mod

section Pow
variable (p : Nat.Primes) (n : ℕ)

/-- Kummer at finite level, on the quotient by `p^n` multiples. -/
def kummerPow :
    ModPow p n (G.pts K) →ₗ[ℤ_[p]] (G.torsGalP p n).H1 :=
  ModPow.liftₗ p n
    ((G.galPts.ctorsAbH1 p n).toAddMonoidHom.comp (G.kummerMod ((p : ℕ) ^ n))) (by
      intro x
      rw [← map_nsmul]
      rw [AddMonoidHom.comp_apply, (G.kummerMod_eq_zero_iff ((p : ℕ) ^ n) _).mpr ⟨x, rfl⟩, map_zero])

lemma kummerPow_mk (x : G.pts K) :
    G.kummerPow p n (ModPow.mk p n x) =
      (G.galPts.ctorsAbH1 p n) (G.kummerMod ((p : ℕ) ^ n) x) := rfl

lemma kummerPow_mk_eq_iff (x : G.pts K) (z : (G.torsGalP p n).Z1) :
    G.kummerPow p n (ModPow.mk p n x) = H1.mk z ↔ G.IsKummerMod ((p : ℕ) ^ n) x
      (fun σ => G.torsGalEquiv _ (z σ)) := by
  rw [kummerPow_mk, ← (G.galPts.ctorsAbH1 p n).symm.injective.eq_iff,
    AddEquiv.symm_apply_apply]
  exact G.kummerMod_eq_mk_iff _ _ ((G.torsGalP p n).abZ1.symm z)

lemma kummerPow_injective : Function.Injective (G.kummerPow p n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using ModPow.induction_on with
  | _ x =>
    rw [kummerPow_mk, EmbeddingLike.map_eq_zero_iff, kummerMod_eq_zero_iff, ModPow.mk_eq_zero]
    exact id

lemma kummerPow_natural (u : G ⟶ H) (x : ModPow p n (G.pts K)) :
    (u.onGalPts.ctorsP p n).H1 (G.kummerPow p n x) =
      H.kummerPow p n (ModPow.map p n (u.onPts _) x) := by
  induction x using ModPow.induction_on with
  | _ x =>
    rw [ModPow.map_mk]
    obtain ⟨z, hz⟩ := H1.mk_surjective (G.kummerPow p n (ModPow.mk p n x))
    rw [← hz, Hom.H1_mk]
    exact ((H.kummerPow_mk_eq_iff ..).mpr (((G.kummerPow_mk_eq_iff ..).mp hz.symm).map u)).symm

lemma kummerPow_lower {m n : ℕ} (h : m ≤ n) (x : ModPow p n (G.pts K)) :
    (G.galPts.ctorsLower p h).H1 (G.kummerPow p n x) =
      G.kummerPow p m (ModPow.desc h x) := by
  induction x using ModPow.induction_on with
  | _ x =>
    rw [ModPow.desc_mk]
    obtain ⟨z, hz⟩ := H1.mk_surjective (G.kummerPow p n (ModPow.mk p n x))
    rw [← hz, Hom.H1_mk]
    symm
    apply (G.kummerPow_mk_eq_iff ..).mpr
    obtain ⟨t, ht, hz⟩ := (G.kummerPow_mk_eq_iff ..).mp hz.symm
    refine ⟨(p : ℕ) ^ (n - m) • t, ?_, fun σ => ?_⟩
    · rw [← mul_smul, ← pow_add, Nat.add_sub_of_le h, ht]
    · have hσ : ((z σ : G.galPts) : G.pts (AlgebraicClosure K)) = σ • t - t := hz σ
      rw [smul_comm σ, ← smul_sub, ← hσ]
      rfl

lemma kummerPow_raise {m n : ℕ} (h : m ≤ n) (x : G.pts K) :
    (G.galPts.ctorsRaise p h).H1 (G.kummerPow p m (ModPow.mk p m x)) =
      G.kummerPow p n (ModPow.mk p n ((p : ℕ) ^ (n - m) • x)) := by
  obtain ⟨z, hz⟩ := H1.mk_surjective (G.kummerPow p m (ModPow.mk p m x))
  rw [← hz, Hom.H1_mk]
  symm
  apply (G.kummerPow_mk_eq_iff ..).mpr
  obtain ⟨t, ht, hz⟩ := (G.kummerPow_mk_eq_iff ..).mp hz.symm
  exact ⟨t, by rw [map_nsmul, ← ht, ← mul_smul, ← pow_add, Nat.sub_add_cancel h], hz⟩

lemma kummerPow_exact :
    Function.Exact (G.kummerPow p n) (G.galPts.ctorsObs p n) := by
  intro c
  change (G.galPts.ctorsIncl _).H1 ((G.galPts.ctorsAbH1 p n).symm c) = 0 ↔ _
  rw [G.kummerMod_exact]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨ModPow.mk p n x, by rw [kummerPow_mk, hx, AddEquiv.apply_symm_apply]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := ModPow.mk_surjective p n x
    exact ⟨x, by rw [kummerPow_mk, AddEquiv.symm_apply_apply]⟩

lemma kummerPow_obs_exact (c : G.galPts.H1) :
    (p : ℕ) ^ n • c = 0 ↔ ∃ z, G.galPts.ctorsObs p n z = c := by
  rw [G.kummerMod_ctors_exact]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨z, rfl⟩ := (G.galPts.ctorsAbH1 p n).symm.surjective z
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨(G.galPts.ctorsAbH1 p n).symm z, hz⟩

end Pow

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
