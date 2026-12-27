module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Chev.Character
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoQuotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AffineGroupsDecomposition

/-!
# Chevalley: assembly

Iterate the absolute step `Chev.hasAffine`, taking quotients, to give
an affine morphism to a proper group. Over a perfect field we spread it out
and use Weil restriction, obtaining again an affine morphism to a proper
group. Extract the Chevalley sequence by quotienting by the reduced identity
component of the kernel.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits AlgebraicGeometry

namespace BSD.Common.GS.Chevalley

variable {k : Type} [Field k]

def MapsAffine (G : GS k) : Prop :=
  ∃ (A : GS k) (u : G ⟶ A), A.IsAV ∧ IsAffineHom u.scheme.left

lemma mapsAffine_ac [IsAlgClosed k] (n : ℕ) (G : GS k)
    [G.IsSmooth] [G.FiniteType] [G.GeomConnected] (hn : G.dim ≤ n) :
    MapsAffine G := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases proper : IsProper G.scheme.hom
    · exact ⟨G,𝟙 G,G.isAV_of_proper,by rw [scheme_id,Over.id_left]; infer_instance⟩
    obtain ⟨H,i,_,_,_,pos,aff⟩ := Chev.hasAffine proper
    have := FiniteType.of_closed i
    obtain ⟨Q,p,_,_,h⟩ := exists_quotient i
    have := h.geomConnected
    rw [h.dim] at hn
    obtain ⟨A,u,_,_⟩ := ih Q.dim (by omega) Q le_rfl
    have : IsAffineHom p.scheme.left := h.prop (@IsAffineHom) inferInstance
    refine ⟨A,p ≫ u,inferInstance,?_⟩
    rw [scheme_comp,Over.comp_left]
    infer_instance

lemma affine_of_comp {G H A : GS k} (v : G ⟶ H) (w : H ⟶ A)
    (h : IsAffineHom (v ≫ w).scheme.left) : IsAffineHom v.scheme.left := by
  have := H.separated_field
  have : IsSeparated (w.scheme.left ≫ A.scheme.hom) := by rw [Over.w]; infer_instance
  have := IsSeparated.of_comp w.scheme.left A.scheme.hom
  rw [scheme_comp,Over.comp_left] at h
  exact IsAffineHom.of_comp _ w.scheme.left

lemma mapsAffine_finite [PerfectField k] {G : GS k}
    {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L]
    (h : MapsAffine (G.bc (algebraMap k L))) : MapsAffine G := by
  obtain ⟨A,u,_,hu⟩ := h
  refine ⟨_, resLift u, inferInstance, ?_⟩
  refine descend_left (@IsAffineHom) (ff_field (algebraMap k L)) _ ?_
  exact affine_of_comp _ (resEval k A) (by rwa [resLift_resEval])

theorem mapsAffine [PerfectField k] (G : GS k) [G.IsSmooth] [G.FiniteType] [G.GeomConnected] :
    MapsAffine G := by
  let L := AlgebraicClosure k
  obtain ⟨A,u,_,hu⟩ := mapsAffine_ac _ (G.bc (algebraMap k L)) le_rfl
  obtain ⟨F,_,A₀,_,⟨e⟩⟩ := A.descend_finite k
  have := IsAV.of_iso e
  have := IsAV.of_bc A₀ (algebraMap F L)
  obtain ⟨F',_,_,v,hv⟩ := exists_hom_finite
    (X := G.bc (algebraMap k F)) (Y := A₀) (u ≫ e.inv)
  refine mapsAffine_finite (L := F') ⟨_,v,inferInstance,?_⟩
  refine descend_left (@IsAffineHom) (ff_field (algebraMap F' L)) _ ?_
  exact affine_of_comp _ e.hom (by rwa [hv, Category.assoc,e.inv_hom_id,Category.comp_id])

variable {G A : GS k} [G.IsSmooth] [G.FiniteType] [G.GeomConnected] [A.IsAV]

lemma of_proper_to_av {H : GS k} [H.IsSmooth] [H.GeomConnected]
    (u : H ⟶ A) [IsProper u.scheme.left] : H.IsAV := by
  have : IsProper H.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  exact H.isAV_of_proper

lemma image_av {u : G ⟶ A} {I : GS k} {p : G ⟶ I} {j : I ⟶ A}
    (h : ImageFactor u p j) : I.IsAV := by
  have := h.geomConnected
  have := h.isSmooth
  have := h.closed
  exact of_proper_to_av j

lemma torsion_zero {n : ℕ} (hn : n ≠ 0) (u : G ⟶ A) (hu : n • u = 0) : u = 0 := by
  obtain ⟨I,p,j,h⟩ := exists_image u
  have := image_av h
  have := h.fpqcExact.epi
  have e : n • j = 0 := (cancel_epi p).1 (by rw [Preadditive.comp_nsmul,h.fac,hu,comp_zero])
  have : j = 0 := nsmul_right_injective hn (e.trans (smul_zero n).symm)
  rw [← h.fac, this, comp_zero]

lemma affine_zero [PerfectField k] (hp : 0 < ringChar k) (aff : IsAffine G.scheme.left)
    (u : G ⟶ A) : u = 0 := by
  obtain ⟨T,U,_,_,_,_,_,⟨m,hm⟩,⟨e⟩⟩ := exists_torus_prod hp G aff
  have unip (f : U ⟶ A) : f = 0 :=
    torsion_zero (pow_pos hp m).ne' _ (by
      rw [← Category.id_comp f, ← Preadditive.nsmul_comp, hm, zero_comp])
  rw [← cancel_epi e.inv, comp_zero, ← Category.id_comp (e.inv ≫ u), ← prod_total,
    Preadditive.add_comp, Category.assoc, Category.assoc,
    from_torus_zero (T.prodInl U ≫ e.inv ≫ u), unip (T.prodInr U ≫ e.inv ≫ u), comp_zero, comp_zero, add_zero]

omit [G.IsSmooth] [G.FiniteType] in
lemma desc_av {N L Q : GS k} {j : N ⟶ G} {p : G ⟶ A}
    [N.FiniteType] (h : FpqcExact j p) {c : L ⟶ N} (hc : ReducedComponent c)
    [Q.IsSmooth] [Q.FiniteType] {v : G ⟶ Q} (hv : FpqcExact (c ≫ j) v) :
    Q.IsAV := by
  have := hc.finiteType
  obtain ⟨f,rfl⟩ := hv.desc p (by rw [Category.assoc,h.comp,comp_zero])
  have := hv.geomConnected
  have surj := h.surjective
  rw [scheme_comp,Over.comp_left] at surj
  have d := hv.dim.symm.trans h.dim
  rw [hc.dim] at d
  have := (f.finiteIsogeny_iff_surj.mpr
    ⟨Surjective.of_comp v.scheme.left _, (Nat.add_left_cancel d).le⟩).finite
  exact of_proper_to_av f

theorem exists_data [Finite k] (G : GS k) [G.IsSmooth] [G.FiniteType] [G.GeomConnected] :
    ∃ (L : GS k) (A : AV k) (i : L ⟶ G) (p : G ⟶ A.toGS),
      L.GeomConnected ∧ L.FiniteType ∧ IsAffine L.scheme.left ∧
      SmoothExact i p ∧ ∀ f : L ⟶ A.toGS, f = 0 := by
  obtain ⟨A,u,_,hu⟩ := mapsAffine G
  obtain ⟨I,p,j,h⟩ := exists_image u
  have := image_av h
  have := ker_ft u
  obtain ⟨L,c,hc⟩ := (ker u).exists_reducedComponent
  have := hc.finiteType
  have := hc.smooth
  have := hc.geomConnected
  have := hc.closed
  have := isClosedImmersion_kerι u
  have : IsClosedImmersion (c ≫ kerι u).scheme.left := by
    rw [scheme_comp,Over.comp_left]
    infer_instance
  obtain ⟨Q,v,_,_,hv⟩ := exists_quotient (c ≫ kerι u)
  have := desc_av h.fpqcExact hc hv
  have ap := affine_of_comp p j (by rw [h.fac]; exact hu)
  have : IsAffineHom (ker u).scheme.hom := h.fpqcExact.ker_prop (@IsAffineHom) ap
  have := isAffine_of_isAffineHom (ker u).scheme.hom
  have aff := isAffine_of_isAffineHom c.scheme.left
  exact ⟨L,⟨Q,inferInstance⟩,_,v,hc.geomConnected,hc.finiteType,aff,hv.smooth,
    affine_zero (CharP.char_is_prime k _).pos aff⟩

end BSD.Common.GS.Chevalley

end OAI.NumberTheory.BirchSwinnertonDyer
