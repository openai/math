module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.JModel.Principal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.JModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Classes.Signs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Proper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GroupModel.Lifting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.JModel

open BSD.Common BSDSpec.P8.VII AlgebraicGeometry CategoryTheory Classes

variable {R K : Type} [CommRing R] [Field K]

section

variable (m : JModel ℚ)

def twoIso [IsAlgClosed K] [Healthy K] (f : ℚ →+* K) :
    ntors (m.G.pt f) 2 ≃+ Two K where
  __ := ntors.map 2 (m.iso f).toAddMonoidHom
  invFun := ntors.map 2 (m.iso f).symm.toAddMonoidHom
  left_inv t := Subtype.ext ((m.iso f).symm_apply_apply t.val)
  right_inv t := Subtype.ext ((m.iso f).apply_symm_apply t.val)

theorem dim_eq : m.G.dim = 2 := by
  let f := algebraMap ℚ (AlgebraicClosure ℚ)
  have h := m.G.card_ntors f 2
  rw [Nat.card_congr (m.twoIso f).toEquiv, two_card] at h
  have := pow_right_strictMono₀ (by decide : (1 : ℕ) < 2) |>.injective
    (a₁ := 4) h
  omega

def signPt [IsAlgClosed K] (f : ℚ →+* K) :
    ntors (m.G.pt f) 2 →+ (Branch K → ZMod 2) :=
  have := Healthy.map f
  sign.comp (m.twoIso f)

def descent : SignData m.G m.abel where
  sign := m.signPt
  sign_injective f :=
    have := Healthy.map f
    Classes.sign_injective.comp (m.twoIso f).injective
  sign_image f s := by
    have := Healthy.map f
    rw [← Classes.sign_image, (m.twoIso f).surjective.exists]
    rfl
  sign_map {K L} _ _ _ _ {f g} i h t θ := by
    have := Healthy.map f
    have := Healthy.map g
    have e : m.twoIso g (ntors.map 2 (m.G.map i h) t) =
        ntors.map 2 (change i) (m.twoIso f t) :=
      Subtype.ext (m.natural i h t)
    change sign (m.twoIso g _) _ = _
    rw [e, Classes.sign_map]; rfl
  evaluate f θ u v h q hq := by
    have := Healthy.map f
    obtain ⟨z, hz, G⟩ := Classes.evaluate θ u v h (m.iso f q)
      (by rw [← map_nsmul, hq, m.mum f h])
    refine ⟨z, hz, ?_⟩
    intro σ hθ hu hv t ht
    exact G σ hθ hu hv (m.twoIso f t)
      (by change m.iso f t.val = _; rw [ht, map_sub, m.natural])

end

def trans (m : JModel R) {H : GS R} (e : H ≅ m.G) : JModel R where
  G := H
  smooth := by
    have := (GS.isIso_scheme_iff e.hom).mpr inferInstance
    rw [← Over.w e.hom.scheme]
    infer_instance
  proper := by
    have := (GS.isIso_scheme_iff e.hom).mpr inferInstance
    rw [← Over.w e.hom.scheme]
    infer_instance
  α := m.α ≫ e.inv.space
  chart := m.chart ≫ e.inv.space
  chart_open := by
    rw [Sch.scheme_comp, Over.comp_left]
    have : IsIso e.inv.space.scheme.left := (GS.isIso_scheme_iff e.inv).mpr inferInstance
    infer_instance
  iso f := (GS.isoPt e f).trans (m.iso f)
  α_iso f p := (congrArg (m.iso f) ((GS.isoPt e f).apply_symm_apply (m.α.app f p))).trans
    (m.α_iso f p)
  chart_iso f p := (congrArg (m.iso f) ((GS.isoPt e f).apply_symm_apply (m.chart.app f p))).trans
    (m.chart_iso f p)
  natural {K L} _ _ _ _ _ _ {f g} i h x :=
    (congrArg (m.iso g) (e.hom.naturality i h x)).trans (m.natural i h _)

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

theorem reduction [Healthy (LocalRes F)]
    (m : JModel (LocalInt F)) (A : AV F)
    (e : m.G.bc (algebraMap (LocalInt F) F) ≅ A.toGS) :
    A.Good ∧ ∃ a : Abel A.special.spec, a.IsJac := by
  let M : GroupModel (LocalInt F) A.toGS := ⟨m.G, e.hom⟩
  have : IsIso M.generic := (show IsIso e.hom by infer_instance)
  have : M.scheme.IsSmooth := (show m.G.IsSmooth by infer_instance)
  have : IsProper M.scheme.scheme.hom := m.proper
  have h := M.isNeron_of_proper
  let n := m.trans ((GS.neron_spec ⟨M, h⟩).mapIso h (Iso.refl _))
  let s := n.bc (IsLocalRing.residue (LocalInt F))
  exact ⟨⟨s.av.isAV, n.proper⟩, s.abel, s.isJac⟩

abbrev B := Localization.Away (2 * 2297 : ℤ)

instance : Healthy B := by
  have h : IsUnit (2 * 2297 : B) := by
    rw [← map_ofNat (algebraMap ℤ B) 2, ← map_ofNat (algebraMap ℤ B) 2297, ← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit _
  rw [IsUnit.mul_iff] at h
  exact ⟨h.1, h.2⟩

def lift (R : Type) [CommRing R] [Healthy R] : B →+* R :=
  IsLocalization.Away.lift (2 * 2297) (g := Int.castRingHom R)
    (by rw [map_mul, map_ofNat, map_ofNat]; exact Healthy.two.mul Healthy.good)

theorem exists_base : Nonempty (JModel B) := by
  have : IsDomain B := Localization.Away.isDomain (by decide)
  have : CharZero B := ⟨fun _ _ h => by simpa using congrArg (lift ℚ) h⟩
  exact exists_jModel B

theorem package : Nonempty SurfaceData := by
  obtain ⟨n⟩ := exists_base
  let m := n.bc (lift ℚ)
  obtain ⟨p, hp, s, B⟩ := m.principal
  refine ⟨m.av, m.abel, m.isJac, m.dim_eq, p, hp, m.descent,
    m.chart, m.chart_open, m.chart_app, s, ?_, fun _ => transverse B, ?_⟩
  · intro K _ f x
    rw [Ne, B.field, not_not]
    exact m.chart_iff _
  intro F _ _ f h
  let π : LocalInt F →+* LocalRes F := IsLocalRing.residue _
  have : Healthy (LocalInt F) :=
    ⟨by rw [← isUnit_map_iff π, map_ofNat]; exact Healthy.two,
     by rw [← isUnit_map_iff π, map_ofNat]; exact Healthy.good⟩
  have e : (algebraMap (LocalInt F) F).comp (lift _) = f.comp (lift _) :=
    IsLocalization.ringHom_ext (Submonoid.powers (2 * 2297 : ℤ)) (Subsingleton.elim _ _)
  exact (n.bc (lift _)).reduction _ (n.G.bcEq e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.JModel
