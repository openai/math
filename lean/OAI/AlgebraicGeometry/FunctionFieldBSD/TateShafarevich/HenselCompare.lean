module

public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom

import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChangeMore
import OAI.NumberTheory.Transcendence.Henselian.SmoothAlgebra
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.SUL
import OAI.NumberTheory.Transcendence.Geo.Point.Aff

/-!
# Cohomology of a henselian local ring with coefficient field

For a henselian local ring with coefficient field k, restriction to the
residue field induces an isomorphism on étale cohomology. Proof: over a
separable closure the ring becomes strictly henselian; apply local base
change then Leray.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry CategoryTheory EtSite

universe u

private lemma bcCongr {X Y X' Y' : Site} {j k : Geom X' X} {g : Geom X' Y'}
    {f : Geom X Y} {i l : Geom Y' Y} {h : i.comp g = f.comp j} {h' : l.comp g = f.comp k}
    {A : CxSh X} (b : Geom.BaseChange h A) (e : j = k) (d : i = l) :
    Geom.BaseChange h' A := by
  subst e d
  exact b



private lemma compareCrit [EtLocalBC.{u}] [EtIntegralBC.{u}] {X Y : Scheme} {k Ω : Type} [Field k] [Field Ω] [IsSepClosed Ω]
    {f : X ⟶ Sp k} [QuasiCompact f] [QuasiSeparated f]
    {i : Sp Ω ⟶ Sp k} [StrictUniqueLift i]
    {j : Y ⟶ X} {g : Y ⟶ Sp Ω} (sq : IsPullback j g f i)
    {s : Sp k ⟶ X} (hs : s ≫ f = 𝟙 _)
    {t : Sp Ω ⟶ Y} (ht : t ≫ g = 𝟙 _) (w : t ≫ j = i ≫ s)
    (center : ∀ x, IsStrictCenter (t x))
    {A : CxSh.{_,u} (EtSite X)} (hA : A.BoundedBelow) :
    (map s).Compare A := by
  have S : CommSq s (𝟙 _) f (𝟙 _) := ⟨by rw [hs, Category.id_comp]⟩
  suffices b : Geom.BaseChange (square S) A from
    (b.compare_iff hA).mpr (by rw [map_id]; exact .id)
  have I : IsPullback i (𝟙 _) (𝟙 _) i := .of_vert_isIso ⟨by simp⟩

  have T : CommSq t (𝟙 _) g (𝟙 _) := ⟨by rw [ht, Category.id_comp]⟩
  have bt : Geom.BaseChange (square T) ((map j).pullCx A) := by
    intro x
    have c := (isStrictCenter_field x.center).etCenter
    refine (Geom.qiso_bcArrow_app_iff (square T) c
      ((isStrictCenter_field _).etCenter)).mpr ?_
    have U : IsPullback t (𝟙 _) (𝟙 _) t := .of_vert_isIso ⟨by simp⟩
    exact (EtIntegralBC.bc U (hA.pullCx _)).compare c
      (IsStrictCenter.etCenter (center x.center))
  apply CxSh.Arrow.qiso_of_surjective _ i
  refine Geom.BaseChange.at_horiz (h := square S)
    (EtLocalBC.bc I (hA.pullCx _)) ?_
  refine bcCongr ((EtLocalBC.bc sq hA).horiz bt) ?_ ?_
  · rw [← map_comp, ← map_comp, w]
  · simp

section Local

open IsLocalRing

private lemma centerAux {T Ω : Type} [CommRing T] [Field Ω] [IsSepClosed Ω]
    (p : T →+* Ω) (hp : Function.Surjective p) (h : HenselianRing T (RingHom.ker p))
    (x : Sp Ω) : IsStrictCenter ((Sp.map p) x) := by
  have : (RingHom.ker p).IsMaximal := RingHom.ker_isMaximal_of_surjective p hp
  let := Ideal.Quotient.field (RingHom.ker p)
  have := isLocalHom_of_le_jacobson_bot _ h.jac
  have := (Ideal.Quotient.mk (RingHom.ker p)).domain_isLocalRing
  have : IsLocalHom p := .of_surjective p hp
  rw [spMap_field_closed]
  rw [ker_eq_maximalIdeal p hp] at h
  have : HenselianLocalRing T :=
    { is_henselian := fun f m a r u => h.is_henselian f m a r (u.map _) }
  have e : Function.Surjective (ResidueField.lift p) := fun v => by
    obtain ⟨a,rfl⟩ := hp v
    exact ⟨_, ResidueField.lift_residue_apply p a⟩
  have : StrictHenselian T :=
    ⟨isSepClosed_transfer (RingEquiv.ofBijective _ ⟨(ResidueField.lift p).injective, e⟩)⟩
  exact isStrictCenter_closedPoint T

variable {R k : Type} [CommRing R] [Field k] [HenselianLocalRing R]

open Algebra.TensorProduct
open scoped TensorProduct

private lemma compareAux [EtLocalBC.{u}] [EtIntegralBC.{u}]
    [Algebra k R] (s : R →ₐ[k] k)
    (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra.IsSeparable k Ω] [IsSepClosed Ω]
    {A : CxSh.{_,u} (EtSite (Sp R))} (hA : A.BoundedBelow) :
    (map (Sp.map s.toRingHom)).Compare A := by
  let a : R →ₐ[k] R ⊗[k] Ω := includeLeft
  let b : Ω →ₐ[k] R ⊗[k] Ω := includeRight
  let p := lift ((Algebra.ofId k Ω).comp s) (.id k Ω) (fun _ _ => Commute.all ..)
  have pa (x) : p (a x) = algebraMap k Ω (s x) := by simp [p,a]
  have pb (x) : p (b x) = x := by simp [p,b]
  have sk : RingHom.ker s = maximalIdeal R :=
    ker_eq_maximalIdeal s.toRingHom (fun x => ⟨_, s.commutes x⟩)
  have ker : (maximalIdeal R).map a = RingHom.ker p := by
    rw [← sk]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change p (a x) = 0
      rw [pa, RingHom.mem_ker.mp hx, map_zero]
    · let Q := Ideal.Quotient.mkₐ k ((RingHom.ker s).map a)
      have eq : Q = Q.comp (b.comp p) := by
        ext x
        · change Q (a x) = Q (b (p (a x)))
          rw [pa, b.commutes, ← a.commutes]
          exact Ideal.Quotient.eq.mpr (by
            rw [← map_sub]
            apply Ideal.mem_map_of_mem
            rw [RingHom.mem_ker, map_sub, s.commutes]; exact sub_self _)
        · change Q (b x) = Q (b (p (b x)))
          rw [pb]
      intro x hx
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change Q x = 0
      rw [eq, AlgHom.comp_apply, AlgHom.comp_apply, RingHom.mem_ker.mp hx, map_zero, map_zero]
  have hen : HenselianRing _ (RingHom.ker p) := by
    rw [← ker]
    exact OAI.NumberTheory.Transcendence.Henselian.integral _ (algebraMap R (R ⊗[k] Ω)) (fun x =>
      (Algebra.IsIntegral.isIntegral (R := R) x))
  have := StrictUniqueLift.of_separable k Ω
  refine compareCrit (Sp.pb_tensor k R Ω) ?_ ?_ ?_
    (centerAux p.toRingHom (fun x => ⟨_, pb x⟩) hen) hA
  · rw [← Sp.map_comp, ← Sp.map_id]; exact congrArg _ (RingHom.ext s.commutes)
  · rw [← Sp.map_comp, ← Sp.map_id]; exact congrArg _ (RingHom.ext pb)
  · rw [← Sp.map_comp, ← Sp.map_comp]; exact congrArg _ (RingHom.ext pa)

public theorem EtSite.compare_henselian [EtLocalBC.{u}] [EtIntegralBC.{u}]
    (p : R →+* k) (s : k →+* R) (h : ∀ x, p (s x) = x)
    {A : CxSh.{_,u} (EtSite (Sp R))} (hA : A.BoundedBelow) :
    (map (Sp.map p)).Compare A := by
  let := s.toAlgebra
  exact compareAux ({ p with commutes' := h } : R →ₐ[k] k)
    (separableClosure k (AlgebraicClosure k)) hA

end Local

end OAI.NumberTheory.Transcendence
