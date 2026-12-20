module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Kernel
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Image
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
import OAI.NumberTheory.Transcendence.MixedTate.AV.XExponential
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-!
# Finite commutative group schemes over fields are torsion

In characteristic p, the schematic image of [p] has strictly smaller order
unless the group is étale. In characteristic zero use Cartier smoothness.
In the smooth case one can use the (finite) set of geometric points.
-/

open _root_.AlgebraicGeometry CategoryTheory

noncomputable section
namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [Field k]

public lemma etale_of_mono_char (G : AGp (Sp k))
    (p : ℕ) (hp : (p : k) = 0) [Mono (p • 𝟙 G)] : Etale G.alg.π := by
  have sub {K : Type} [Field K] (s : (Sp k).pt K) : Subsingleton (G.Lie s) := by
    have hp' : (p : K) = 0 := by rw [← map_natCast s.toRingHom, hp, map_zero]
    constructor
    intro x y
    apply d_injective (p • 𝟙 G) (pt_injective _ _)
    simp [← Nat.cast_smul_eq_nsmul K, hp']
  have : FormallyUnramified G.alg.π := by
    refine Scheme.Hom.formallyUnramified_iff_forall_mapOs.mpr fun x => ?_
    let z : G.alg.X.pt (G.alg.X.residueField x) := ⟨G.alg.X.fromSpecResidueField x⟩
    rw [← show z.support = x from Scheme.fromSpecResidueField_apply x _]
    apply (Scheme.Hom.formallyUnramified_iff_subsingleton_tangent _ (LocallyOfFiniteType.stalkMap _ _)).mpr
    exact (translate (G.mkPt _ rfl)).symm.injective.subsingleton
  exact Etale.of_formallyUnramified_of_flat _

private lemma killed_smooth (G : AGp (Sp k)) [IsFinite G.alg.π] [Smooth G.alg.π] :
    ∃ n : ℕ, n ≠ 0 ∧ n • 𝟙 G = 0 := by
  let s := Sp.pt (algebraMap k (AlgebraicClosure k))
  have := Smooth.isReduced G.alg.π
  have : Finite (G.alg.pt s) := G.alg.π.finite_pointsFiber s
  have : Finite (G.pt s) := Finite.of_equiv _ (G.rawEquiv s).symm
  refine ⟨Nat.card (G.pt s), Nat.card_pos.ne', alg_injective
    (SFT.Hom.ext_geom s fun x => ?_)⟩
  simp [alg_pt, card_nsmul_eq_zero']

private def size (G : AGp (Sp k)) : ℕ :=
  letI := G.alg.π.appTop.hom.toAlgebra
  Module.finrank Γ(Sp k, ⊤) Γ(G.alg.X, ⊤)

private lemma closed_of_size {G H : AGp (Sp k)}
    [IsFinite G.alg.π] [IsFinite H.alg.π]
    (q : G ⟶ H) [IsSchemeTheoreticallyDominant q.alg.hom]
    (h : size G ≤ size H) : IsClosedImmersion q.alg.hom := by
  let := G.alg.π.appTop.hom.toAlgebra
  let := H.alg.π.appTop.hom.toAlgebra
  let := (Sp.global.symm.isField (Field.toIsField k)).toField
  have : Module.Finite Γ(Sp k, ⊤) Γ(G.alg.X, ⊤) := G.alg.π.finite_appTop
  have : Module.Finite Γ(Sp k, ⊤) Γ(H.alg.X, ⊤) := H.alg.π.finite_appTop
  let r : Γ(H.alg.X, ⊤) →ₐ[Γ(Sp k, ⊤)] Γ(G.alg.X, ⊤) :=
    { q.alg.hom.appTop.hom with
      commutes' := fun x => by
        simpa only [Scheme.Hom.comp_appTop] using! congrArg (fun f => f.appTop x) q.alg.over }
  have inj : Function.Injective r.toLinearMap := q.alg.hom.app_injective ⊤
  have eq := (r.toLinearMap.finrank_le_finrank_of_injective inj).antisymm h
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj
  have := isAffine_of_isAffineHom G.alg.π
  have := isAffine_of_isAffineHom H.alg.π
  exact .of_surjective_of_isAffine _ surj

public lemma killed (G : AGp (Sp k)) [fin : IsFinite G.alg.π] :
    ∃ n : ℕ, n ≠ 0 ∧ n • 𝟙 G = 0 := by
  revert fin
  induction G using (measure size).wf.induction with
  | h G ih =>
    intro _
    obtain ⟨p,hp⟩ := CharP.exists k
    by_cases h : p = 0
    · subst p
      have := CharP.charP_to_charZero k
      have := G.cartier
      exact killed_smooth G
    obtain ⟨H,q,i,e,_,_⟩ := Hom.factor_image (p • 𝟙 G)
    have : IsFinite H.alg.π := by rw [← i.alg.over]; infer_instance
    rcases lt_or_ge (size H) (size G) with lt | ge
    · obtain ⟨n,hn,he⟩ := ih H lt
      refine ⟨n*p,mul_ne_zero hn h,?_⟩
      rw [mul_smul, ← e, ← Category.id_comp i, ← Preadditive.comp_nsmul,
        ← Preadditive.nsmul_comp, he, Limits.zero_comp, Limits.comp_zero]
    · have := closed_of_size q ge
      have : Mono (p • 𝟙 G) := by
        rw [← e]
        have : Mono (q ≫ i).alg := by
          rw [comp_alg, SFT.mono_iff, SFT.comp_hom]
          infer_instance
        apply mono_of_mono_alg
      have := G.etale_of_mono_char p (CharP.cast_eq_zero _ _)
      exact killed_smooth G

end OAI.NumberTheory.Transcendence.AGp
