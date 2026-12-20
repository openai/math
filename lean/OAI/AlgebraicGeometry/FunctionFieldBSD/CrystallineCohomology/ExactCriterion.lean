module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Kernel
public import OAI.NumberTheory.Transcendence.MixedTate.AV.HomSmooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

lemma isIso_of_etale_of_bijective_field {X Y : Scheme.{0}} (f : X ⟶ Y)
    [Etale f] [QuasiCompact f]
    (h : ∀ (K : Type) [Field K], Bijective (f.pt (A := K))) :
    IsIso f := by
  have hd : AlgebraicGeometry.Surjective (pullback.diagonal f) :=
    ((tfae_universallyInjective f).out 2 4).mp (by
      intro K _ g g' he
      exact congrArg Scheme.pt.hom ((h K).injective (a₁ := ⟨g⟩) (a₂ := ⟨g'⟩) (Scheme.pt.ext he)))
  have : IsIso (pullback.diagonal f) := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨by infer_instance, hd⟩
  have : Mono f := by
    change MorphismProperty.monomorphisms _ f
    rw [← MorphismProperty.diagonal_isomorphisms]
    exact this
  have : AlgebraicGeometry.Surjective f := by
    constructor
    intro y
    obtain ⟨x,hx⟩ := (h _).surjective (Y.ptRes y)
    exact ⟨x.support, by rw [← Scheme.pt.support_pt, hx]; simp⟩
  exact Flat.isIso_of_surjective_of_mono _

end AlgebraicGeometry.Scheme.Hom

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {A B C : AGp S}
    [Smooth A.alg.π] [Smooth B.alg.π] [Smooth C.alg.π]

lemma Hom.smooth_of_d (f : A ⟶ B)
    (h : ∀ {K : Type} [Field K] (s : S.pt K), Function.Surjective (f.d s)) :
    Smooth f.alg.hom := by
  rw [Scheme.Hom.smooth_iff_forall_smoothAt]
  intro x
  let s := A.alg.π.pt (A.alg.X.ptRes x)
  let y : A.pt s := A.mkPt _ rfl
  have e : y.val.support = x := Scheme.pt.support_ptRes x
  rw [← e, f.smoothAt_iff]
  exact h s

lemma Hom.etale_of_d (f : A ⟶ B)
    (h : ∀ {K : Type} [Field K] (s : S.pt K), Bijective (f.d s)) :
    Etale f.alg.hom := by
  rw [Scheme.Hom.etale_iff_forall_etaleAt]
  intro x
  let s := A.alg.π.pt (A.alg.X.ptRes x)
  let y : A.pt s := A.mkPt _ rfl
  have e : y.val.support = x := Scheme.pt.support_ptRes x
  rw [← e, f.etaleAt_iff]
  exact h s

lemma Hom.isIso_of_fibre_pt (f : A ⟶ B)
    (h : ∀ {K : Type} [Field K] (s : S.pt K) {T : Type} [CommRing T] (i : K →+* T),
      Bijective (f.pt (s.map i))) :
    IsIso f := by
  have := f.etale_of_d (fun s => ⟨d_injective _ (h s _).1, d_surjective _ (h s _).2⟩)
  have : IsIso f.alg.hom := by
    refine f.alg.hom.isIso_of_etale_of_bijective_field fun K _ =>
      f.alg.bijective_pt_of_fiberwise fun s => ?_
    have he := h s (.id K)
    rw [Scheme.pt.map_id] at he
    rw [funext (alg_pt f)]
    exact (B.rawEquiv s).bijective.comp (he.comp (A.rawEquiv s).symm.bijective)
  have := SFT.isIso_of_hom f.alg
  exact isIso_of_alg f

variable (f : A ⟶ B) (g : B ⟶ C)

omit [Smooth B.alg.π] [Smooth C.alg.π] in
lemma isKernel_of_fibre [Smooth g.alg.hom] (w : f ≫ g = 0)
    (h : ∀ {K : Type} [Field K] (s : S.pt K) {T : Type} [CommRing T] (i : K →+* T),
      Injective (f.pt (s.map i)) ∧ Exact (f.pt (s.map i)) (g.pt (s.map i))) :
    IsKernel f g := by
  let k := kernel.ι g
  have hk := isKernel_ι g
  let j := kernel.lift g f w
  have : Smooth (kernel g).alg.π :=
    MorphismProperty.of_isPullback hk.pb (by infer_instance)
  have hj {T : Type} [CommRing T] (s : S.pt T) (x : A.pt s) :
      k.pt s (j.pt s x) = f.pt s x := congr_pt (kernel.lift_ι ..) x
  have : IsIso j := by
    apply j.isIso_of_fibre_pt
    intro K _ s T _ i
    constructor
    · intro x y e
      exact (h s i).1 (by rw [← hj, ← hj, e])
    · intro x
      obtain ⟨y,hy⟩ := ((h s i).2 _).mp ((hk.exact _ _).mpr ⟨x,rfl⟩)
      exact ⟨y,hk.inj _ ((hj _ _).trans hy)⟩
  constructor
  · intro T _ s x y e
    exact (bijective_pt j s).1 (hk.inj _ (by change k.pt s _ = k.pt s _; rw [hj,hj,e]))
  · intro T _ s x
    rw [hk.exact]
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := (bijective_pt j s).2 y
      exact ⟨z,(hj s z).symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,hj s y⟩

lemma smooth_isKernel_of_fibre (w : f ≫ g = 0)
    (h : ∀ {K : Type} [Field K] (s : S.pt K) {T : Type} [CommRing T] (i : K →+* T),
      Injective (f.pt (s.map i)) ∧ Exact (f.pt (s.map i)) (g.pt (s.map i)))
    (hd : ∀ {K : Type} [Field K] (s : S.pt K),
      Module.finrank K (C.Lie s) + Module.finrank K (A.Lie s) = Module.finrank K (B.Lie s)) :
    Smooth g.alg.hom ∧ IsKernel f g := by
  have : Smooth g.alg.hom := by
    apply g.smooth_of_d
    intro K _ s
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have he := (g.d s).finrank_range_add_finrank_ker
    rw [(d_exact f g (h s _).2).linearMap_ker_eq,
        LinearMap.finrank_range_of_inj (d_injective f (h s _).1)] at he
    exact Nat.add_right_cancel (he.trans (hd s).symm)
  exact ⟨this, isKernel_of_fibre f g w h⟩

end OAI.NumberTheory.Transcendence.AGp
