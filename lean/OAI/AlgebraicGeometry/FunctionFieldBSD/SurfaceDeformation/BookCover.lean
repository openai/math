module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.BookAffine

import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

variable {S X : Scheme.{0}} {d : ℕ} {p : X ⟶ S}

set_option backward.isDefEq.respectTransparency.types false in
theorem IsCover.of_local
    (h : ∀ s : S, ∃ (T Y : Scheme) (g : T ⟶ S) (q : Y ⟶ T) (a : Y ⟶ X),
      IsOpenImmersion g ∧ s ∈ Set.range g ∧ IsPullback a q p g ∧ IsCover d q) :
    IsCover d p := by
  choose T Y g q a op mem sq cov using h
  have loc (P : MorphismProperty Scheme) [IsZariskiLocalAtTarget P]
      (hp : ∀ s, P (q s)) : P p := by
    refine IsZariskiLocalAtTarget.of_openCover
      (.mkOfCovers _ T g (fun s => ⟨s,mem s⟩) op) (fun s => ?_)
    change P (pullback.snd p (g s))
    rw [← P.cancel_left_of_respectsIso (sq s).isoPullback.hom,
      (sq s).isoPullback_hom_snd]
    exact hp s
  have finite : IsFinite p := loc (@IsFinite.{0}) (fun s => (cov s).finite)
  have flat : Flat p := loc (@Flat.{0}) (fun s => (cov s).flat)
  refine ⟨finite,flat,fun s => ?_⟩
  obtain ⟨t,e⟩ := mem s
  rw [← e, ← Scheme.Hom.finrank_of_isPullback _ _ _ _ (sq s)]
  exact (cov s).rank _

theorem exists_spec_frame (L : S.Line) (s : S) :
    ∃ (R : CommRingCat.{0}) (g : Sp R ⟶ S),
      IsOpenImmersion g ∧ s ∈ Set.range g ∧
        ∃ t : (Sp R).Rawˣ, (g.lineMap L).Reg t.val := by
  obtain ⟨u,hu⟩ := L.exists_frame' s
  obtain ⟨U,mem,r⟩ := hu.exists_regOn
  change S.Opens at U
  obtain ⟨R,k,_,x,e⟩ := U.toScheme.exists_Spec_apply_eq ⟨s,mem⟩
  let g := k ≫ U.ι
  refine ⟨R,g,inferInstance,⟨x,congrArg U.ι e⟩, Units.map g.rawMap.toMonoidHom u, fun y => ?_⟩
  exact (@r (g y) (k y).property).pull g y

theorem Casts.cover {L : S.Line} {P : Polynomial S.Raw} {u : X.Raw}
    (h : Casts L P p u) (b : Book d L P) : IsCover d p := by
  refine IsCover.of_local fun s => ?_
  obtain ⟨R,g,op,mem,t,r⟩ := exists_spec_frame L s
  have : Nontrivial R := PrimeSpectrum.nontrivial mem.choose
  obtain ⟨Y,q,v,h',cov⟩ := (b.pull g).realize_frame r
  obtain ⟨a,sq,_⟩ := h.exists_pullback h'
  exact ⟨_,_,g,q,a,op,mem,sq,cov⟩

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
