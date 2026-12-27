module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalCupInvariant

/-!
# Cup over a field and base change
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix _root_.CategoryTheory CategoryTheory
public noncomputable section

namespace BSD.Common
open CRep

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R S : Type} [CommRing R] [CommRing S] {i : R →+* S}
  {M N T : CRep R G} {M' N' T' : CRep S G}


lemma CRep.Pair.cup_smap (P : Pair M N T) (P' : Pair M' N' T')
    (f : SHom i M M') (g : SHom i N N') (t : SHom i T T')
    (h : ∀ x y, P'.map (f x) (g y) = t (P.map x y))
    (a : M.H1) (b : N.H1) :
    P'.cup (f.H1 a) (g.H1 b) = t.H 2 (P.cup a b) := by
  cases a; cases b
  rw [SHom.H1_mk, SHom.H1_mk, cup_mk, cup_mk, SHom.H_cls]
  apply CochainComplex.cls_congr
  ext σ
  change P'.map (f _) (N'.ρ (σ 0) (g _)) = t _
  rw [← g.comm, h]
  rfl

lemma CRep.Pair.cup_comm_of_skew (P : Pair M M T)
    (h : ∀ x y, P.map x y = -P.map y x) (a b : M.H1) :
    P.cup a b = P.cup b a := by
  rw [← neg_inj, ← P.cup_flip]
  cases a; cases b
  rw [cup_mk, cup_mk, ← CochainComplex.cls_neg]
  apply CochainComplex.cls_congr
  ext σ; exact h _ _

end BSD.Common

namespace BSD.P4.Coeff
open BSD.Common CRep

section
variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L]

variable (X : Coeff) (p : Nat.Primes)
  {i : AlgebraicClosure ℚ →+* AlgebraicClosure K}
  {j : AlgebraicClosure ℚ →+* AlgebraicClosure L}
  (f : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (e : ∀ x, f (i x) = j x)

include e

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.GalAbs.ratRest_restrict (σ) :
    GalAbs.ratRest i (GalAbs.restrict f σ) = GalAbs.ratRest j σ := by
  ext x
  apply j.injective
  rw [← e]
  change f (i.toRatAlgHom _) = j.toRatAlgHom _
  unfold GalAbs.ratRest
  erw [GalAbs.restrict_apply i.toRatAlgHom (GalAbs.restrict f σ),
    GalAbs.restrict_apply f σ, GalAbs.restrict_apply j.toRatAlgHom σ]
  exact congrArg σ (e x)

lemma over_act_res (σ) :
    (X.over p i).act (GalAbs.restrict f σ) = (X.over p j).act σ :=
  congrArg (X.act p) (GalAbs.ratRest_restrict f e σ)


lemma over_actQ_res (σ) :
    (X.over p i).rational.act (GalAbs.restrict f σ) = (X.over p j).rational.act σ :=
  congrArg ((X.matRep p).rational.act) (GalAbs.ratRest_restrict f e σ)


def overResZHom (_e : ∀ x, f (i x) = j x) :
    (X.over p i).toCRep.res (GalAbs.restrict f) ⟶ (X.over p j).toCRep where
  hom := LinearMap.id
  comm σ x := congrArg (· *ᵥ x) (X.over_act_res p f _e σ)
  cont := continuous_id

def overResZZ1 (_e : ∀ x, f (i x) = j x) :
    (X.over p i).toCRep.Z1 →ₗ[ℤ_[p]] (X.over p j).toCRep.Z1 :=
  mapZ1 _ (X.overResZHom p f _e)

def overResQHom (_e : ∀ x, f (i x) = j x) :
    (X.over p i).V.res (GalAbs.restrict f) ⟶ (X.over p j).V where
  hom := LinearMap.id
  comm σ x := congrArg (· *ᵥ x) (X.over_actQ_res p f _e σ)
  cont := continuous_id

def overResQZ1 (_e : ∀ x, f (i x) = j x) :
    (X.over p i).V.Z1 →ₗ[ℚ_[p]] (X.over p j).V.Z1 :=
  mapZ1 _ (X.overResQHom p f _e)


lemma overResZZ1_apply (x σ) :
    X.overResZZ1 p f e x σ = x (GalAbs.restrict f σ) := by rfl

def overResZ (_e : ∀ x, f (i x) = j x) :
    (X.over p i).toCRep.H1 →ₗ[ℤ_[p]] (X.over p j).toCRep.H1 :=
  mapH1 _ (X.overResZHom p f _e)

lemma overResZ_mk (x) :
    X.overResZ p f e (H1.mk x) = H1.mk (X.overResZZ1 p f e x) :=
  mapH1_mk _ (X.overResZHom p f e) x

lemma overResQZ1_apply (x σ) :
    X.overResQZ1 p f e x σ = x (GalAbs.restrict f σ) := by rfl

def overResQ (_e : ∀ x, f (i x) = j x) :
    (X.over p i).V.H1 →ₗ[ℚ_[p]] (X.over p j).V.H1 :=
  mapH1 _ (X.overResQHom p f _e)

lemma overResQ_mk (x) :
    X.overResQ p f e (H1.mk x) = H1.mk (X.overResQZ1 p f e x) :=
  mapH1_mk _ (X.overResQHom p f e) x

lemma overResQ_inc (x) :
    X.overResQ p f e ((X.over p i).inc.H1 x) =
      (X.over p j).inc.H1 (X.overResZ p f e x) := by
  cases x
  rw [overResZ_mk, SHom.H1_mk, overResQ_mk, SHom.H1_mk]
  rfl

variable {X p} {Y : Coeff} {J : Matrix X.ι Y.ι ℤ_[p]}

lemma CrossZ.cup_pairAt_res (h : CrossZ p X Y J) (x y) :
    (h.pairAt j).cup (X.overResZ p f e x) (Y.overResZ p f e y) =
      tateZ.resH p f 1 2 ((h.pairAt i).cup x y) := by
  cases x; cases y
  rw [overResZ_mk, overResZ_mk, Pair.cup_mk, Pair.cup_mk,
    CochainComplex.homologyMap_cls]
  apply CochainComplex.cls_congr
  ext σ
  change _ ⬝ᵥ _ *ᵥ (Y.over p j).act _ *ᵥ _ = _
  rw [← Y.over_act_res p f e]
  rfl

lemma CrossZ.cup_pairQAt_res (h : CrossZ p X Y J) (x y) :
    (h.pairQAt j).cup (X.overResQ p f e x) (Y.overResQ p f e y) =
      tateQ.resH p f 1 2 ((h.pairQAt i).cup x y) := by
  cases x; cases y
  rw [overResQ_mk, overResQ_mk, Pair.cup_mk, Pair.cup_mk,
    CochainComplex.homologyMap_cls]
  apply CochainComplex.cls_congr
  ext σ
  change _ ⬝ᵥ _ *ᵥ (Y.over p j).rational.act _ *ᵥ _ = _
  rw [← Y.over_actQ_res p f e]
  rfl

end

section
variable {K : Type} [Field K] [CharZero K]
  {p : Nat.Primes} {X Y : Coeff}
  (i : AlgebraicClosure ℚ →+* AlgebraicClosure K)

lemma CrossZ.cup_pairQAt_inc {J : Matrix X.ι Y.ι ℤ_[p]}
    (h : CrossZ p X Y J) (x y) :
    (h.pairQAt i).cup ((X.over p i).inc.H1 x) ((Y.over p i).inc.H1 y) =
      (tateZ.inc K p 1).H 2 ((h.pairAt i).cup x y) :=
  (h.pairAt i).cup_smap (h.pairQAt i) _ _ _ (h.pairQAt_inc i) x y

variable {J : Matrix X.ι X.ι ℤ_[p]} (h : CrossZ p X X J)

lemma CrossZ.cup_pairAt_comm (hs : Jᵀ = -J) (x y) :
    (h.pairAt i).cup x y = (h.pairAt i).cup y x := by
  apply Pair.cup_comm_of_skew
  intro a b
  change a ⬝ᵥ J *ᵥ b = -(b ⬝ᵥ J *ᵥ a)
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, neg_mulVec,
    neg_dotProduct, dotProduct_comm]


lemma CrossZ.cup_pairQAt_comm (hs : Jᵀ = -J) (x y) :
    (h.pairQAt i).cup x y = (h.pairQAt i).cup y x := by
  let M := J.map (algebraMap ℤ_[p] ℚ_[p])
  have hm : Mᵀ = -M := by rw [← transpose_map, hs]; ext; simp [M]
  apply Pair.cup_comm_of_skew
  intro a b
  change a ⬝ᵥ M *ᵥ b = -(b ⬝ᵥ M *ᵥ a)
  rw [dotProduct_mulVec, ← mulVec_transpose, hm, neg_mulVec,
    neg_dotProduct, dotProduct_comm]

end
end BSD.P4.Coeff

namespace BSD.Common.GS
open CRep

variable (Y : GS ℚ)
  (p : Nat.Primes)
  {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L]
  {i : AlgebraicClosure ℚ →+* AlgebraicClosure K}
  {j : AlgebraicClosure ℚ →+* AlgebraicClosure L}
  (f : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (e : ∀ x, f (i x) = j x)


include e

lemma IsKummerLoc.further (x : Y.pts K) (z)
    (h : Y.IsKummerLoc p i.toRatAlgHom x z) :
    Y.IsKummerLoc p j.toRatAlgHom (Y.extend K L x)
      (z ∘ GalAbs.restrict f) := by
  obtain ⟨t,h0,ht,hz⟩ := h
  refine ⟨fun n ↦ Y.mapPts (f.restrictScalars ℚ) (t n), ?_, ?_, fun σ k ↦ ?_⟩
  · dsimp only
    rw [h0, extend_extend]
    unfold extend
    erw [mapPts_mapPts]
    refine congrArg (fun g ↦ Y.mapPts g x) ?_
    ext y; exact f.commutes y
  · intro n; dsimp only; erw [← map_nsmul, ht]
  · have hcomp : (f.restrictScalars ℚ).comp i.toRatAlgHom = j.toRatAlgHom := by
      ext x; exact e x
    erw [← hcomp, ← mapPts_mapPts, Function.comp_apply, hz, map_sub]
    dsimp only
    congr 1
    erw [smul_pts, smul_pts, mapPts_mapPts, mapPts_mapPts]
    refine congrArg (fun g ↦ Y.mapPts g (t k)) ?_
    ext y; exact GalAbs.restrict_apply f σ y


variable [Y.IsSemiAV]

lemma overResZ_kummerCofZ (x) :
    Y.cof.overResZ p f e (Y.kummerCofZ p i x) =
      Y.kummerCofZ p j (Y.extend K L x) := by
  obtain ⟨z,h⟩ := H1.mk_surjective (Y.kummerCofZ p i x)
  rw [← h, P4.Coeff.overResZ_mk, eq_comm, kummerCofZ_eq_mk_iff]
  exact ((Y.kummerCofZ_eq_mk_iff ..).mp h.symm).further Y p f e x _

lemma overResQ_kummerCofQ (x) :
    Y.cof.overResQ p f e (Y.kummerCofQ p i x) =
      Y.kummerCofQ p j (Y.extend K L x) := by
  rw [kummerCofQ_apply, P4.Coeff.overResQ_inc, overResZ_kummerCofZ, kummerCofQ_apply]

end BSD.Common.GS


namespace BSD.P4.Coeff.CrossZ
open BSD.Common CRep

variable {K L : Type} [NontriviallyNormedField K] [LocalFld K]
  [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra K L] [FiniteDimensional K L]
  {p : Nat.Primes} {X Y : Coeff} {J : Matrix X.ι Y.ι ℤ_[p]} (h : CrossZ p X Y J)
  {i : AlgebraicClosure ℚ →+* AlgebraicClosure K}
  {j : AlgebraicClosure ℚ →+* AlgebraicClosure L}
  (f : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (e : ∀ x, f (i x) = j x)

lemma inv_cup_pairAt_res (x y) :
    tateZ.inv p j ((h.pairAt j).cup (X.overResZ p f e x) (Y.overResZ p f e y)) =
      Module.finrank K L • tateZ.inv p i ((h.pairAt i).cup x y) := by
  rw [cup_pairAt_res, ← show f.toRingHom.comp i = j by ext x; exact e x,
    tateZ.inv_res]

lemma inv_cup_pairQAt_res (x y) :
    tateQ.inv p j ((h.pairQAt j).cup (X.overResQ p f e x) (Y.overResQ p f e y)) =
      Module.finrank K L • tateQ.inv p i ((h.pairQAt i).cup x y) := by
  rw [cup_pairQAt_res, ← show f.toRingHom.comp i = j by ext x; exact e x,
    tateQ.inv_res]

end BSD.P4.Coeff.CrossZ

end
end OAI.NumberTheory.BirchSwinnertonDyer
