module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.UnitDetect
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushBC
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Projection
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FinitePush
import OAI.NumberTheory.Transcendence.Geo.QC.Affine

/-!
# Cohomology detection by a finite locally free covering

After sufficiently high thickening, restriction of certain bounded bundles
has cohomology detected by pullback to the cover.
-/

open _root_.AlgebraicGeometry CategoryTheory Filter

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y X' Y' : Scheme.{0}} {L : X.Line}

private lemma split_of_unit {R S M : Type} [CommRing R] [CommRing S] [IsLocalRing S]
    [AddCommGroup M] [Module R M] [Module.Free R M]
    {f : R →+* S} [IsLocalHom f]
    (u : M →ₛₗ[f] S) (m : M) (h : IsUnit (u m)) :
    ∃ l : Module.Dual R M, l m = 1 := by
  let b := Module.Free.chooseBasis R M
  rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h
  obtain ⟨i,-,hi⟩ := IsLocalRing.exists_of_isUnit_sum h
  rw [u.map_smulₛₗ, smul_eq_mul] at hi
  obtain ⟨r,e⟩ := ((isUnit_map_iff f _).mp (isUnit_of_mul_isUnit_left hi)).exists_left_inv
  exact ⟨r • b.coord i, e⟩

private lemma injective_of_tensor {g : Y ⟶ X} [IsAffineHom g]
    {P : X.Mod} {v : Map g.map𝒪 P Y.𝒪.self} (hv : v.IsPush)
    {s : P.Sections} (hs : ∀ y, v y (s (g y) ()) = (1 : Y.𝒪 y))
    {M : X.Mod} (hm : M.QC)
    {N : Y.Mod} {u : Map g.map𝒪 M N} (hu : u.IsBC)
    {i : ℤ} (hi : Function.Injective ((sectionTensor s M).H i)) :
    Function.Injective (u.H i) := by
  let e := N.tensorLid.symm.toHom
  have he : u.postcomp e = (v.tensor u).precomp (sectionTensor s M) := by
    ext y m
    change _ = v.tensor u y (TensorProduct.tmul _ _ _)
    rw [Map.tensor_tmul, hs]
    rfl
  have hn := Y.𝒪.vb_self.qc
  have q := (hv.tensor hu hn hm).bijective_H_affine (hn.tensor (hu.qc hm)) i
  have eq : Function.Injective ((e.H i).comp (u.H i)) := by
    rw [← Map.postcomp_H, he, Map.precomp_H]
    exact q.1.comp hi
  exact Function.Injective.of_comp eq

/-- Pull toward base change of g remains injective in degree i, after
restriction of bounded bundles whose cohomology vanished in that degree. -/
@[expose] public def CoverDetect (L : X.Line) (b : ℤ) (g : Y ⟶ X) (f : X' ⟶ X)
    (i : ℤ) : Prop :=
  ∀ ⦃M : X.Mod⦄, M.HasBound L b → Subsingleton (M.H i) →
    ∀ ⦃M' : X'.Mod⦄ ⦃u : Map f.map𝒪 M M'⦄, u.IsBC →
      ∀ ⦃Y' : Scheme⦄ ⦃a : Y' ⟶ Y⦄ ⦃g' : Y' ⟶ X'⦄, IsPullback a g' g f →
        ∀ ⦃N : Y'.Mod⦄ ⦃v : Map g'.map𝒪 M' N⦄, v.IsBC → Function.Injective (v.H i)

private lemma coverDetect_of_push
    {P : X.Mod} {g : Y ⟶ X} [IsAffineHom g]
    {w : Map g.map𝒪 P Y.𝒪.self} (hw : w.IsPush)
    {s : P.Sections} (hs : ∀ y, w y (s (g y) ()) = (1 : Y.𝒪 y))
    {b i : ℤ} {f : X' ⟶ X} (h : TensorDetect L b s f i) :
    CoverDetect L b g f i := by
  intro M hm hi M' u hu Y' a g' sq N v hv
  have : IsAffineHom g' := MorphismProperty.of_isPullback sq inferInstance
  let r := P.isBC_unit f
  let w' := r.squarePull w a.map𝒪.toMod sq.w
  have hw' : w'.IsPush :=
    square_push sq Y.𝒪.vb_self.qc hw r a.map𝒪.isBC_toMod (r.squarePull_raw w _ sq.w)
  refine injective_of_tensor hw' ?_ (hu.qc hm.vb.qc) hv (h hm hi hu r)
  intro y
  have e := congrFun (r.squarePull_raw w a.map𝒪.toMod sq.w (fun x => s x ())) y
  refine e.trans ?_
  change a.map𝒪 y (w (a y) (s (g (a y)) ())) = 1
  rw [hs, map_one]

public lemma cover_detect_thick {k : Type} [Field k] {d : ℕ} {t : X.Raw}
    (h : X.CMPure d) (f : X ⟶ Sp k) [IsProper f] (ha : L.IsAmple)
    (ht : L.Reg t) (hn : ∀ x, IsRegular (t x))
    (g : Y ⟶ X) [IsFinite g] [Flat g] [Surjective g]
    (b : ℤ) {i : ℤ} (hi : i < d) :
    ∀ᶠ m : ℕ in atTop, CoverDetect L b g (X.thickι t m) i := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  let w := Y.𝒪.self.counit g
  have hw := Y.𝒪.self.isPush_counit g
  have hp := Y.𝒪.vb_self.fwd g
  obtain ⟨s,hs⟩ := hw.bijective_sections.surjective (1 : Y.𝒪.Sections)
  have hws (y) : w y (s (g y) ()) = (1 : Y.𝒪 y) := congrArg (fun t => t y ()) hs
  apply Eventually.mono (detect_thick h f ha ht hn hp s _ b hi)
  · exact fun m => coverDetect_of_push hw hws
  · intro x
    obtain ⟨y,rfl⟩ := g.surjective x
    have := (hp (g y)).free
    have : IsLocalRing (Y.𝒪 y) := inferInstanceAs (IsLocalRing (Y.Os y))
    have : IsLocalHom (g.map𝒪 y) := inferInstanceAs (IsLocalHom (g.mapOs y))
    exact split_of_unit (f := g.map𝒪 y) (w y) _ (by rw [hws]; exact isUnit_one)

end OAI.NumberTheory.Transcendence.ModSh
