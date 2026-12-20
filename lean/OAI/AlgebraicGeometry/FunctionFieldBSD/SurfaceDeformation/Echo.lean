module

public import OAI.NumberTheory.Transcendence.Et.RelativeFiber
public import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

open OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport

variable {X D X' D' : Scheme.{0}}

/-- Restriction to D induces a quasi-isomorphism in cohomology with supports in S. -/
def Echo (n : ℕ) (i : D ⟶ X) (S : Set X) : Prop :=
  (pullCx (ZMod n) i (Set.Subset.refl (i ⁻¹' S))).Qiso

namespace Echo

variable {n : ℕ} {i : D ⟶ X} {i' : D' ⟶ X'} {j : X' ⟶ X} {a : D' ⟶ D}
  {S : Set X}


lemma pb_range (sq : IsPullback a i' i j) :
    Set.range a = i ⁻¹' Set.range j := by
  simpa using Scheme.image_preimage_eq_of_isPullback sq.flip Set.univ

private lemma square {S' : Set X'} (w : a ≫ i = i' ≫ j) (hj : j ⁻¹' S ⊆ S')
    (ha : a ⁻¹' (i ⁻¹' S) ⊆ i' ⁻¹' S') :
    (pullCx (ZMod n) a ha).comp (pullCx _ i (Set.Subset.refl _)) =
      (pullCx _ i' (Set.Subset.refl _)).comp (pullCx _ j hj) := by
  apply (obj _ _).ι_cancel
  rw [← Cx.Hom.comp_assoc,ι_pullCx,Cx.Hom.comp_assoc,ι_pullCx,← Cx.Hom.comp_assoc,
    ← Et.pull_comp,w,Et.pull_comp,Cx.Hom.comp_assoc, ← ι_pullCx,← Cx.Hom.comp_assoc,
    ← ι_pullCx,Cx.Hom.comp_assoc]

lemma outside_iff (sq : IsPullback a i' i j) [IsOpenImmersion j] (hs : IsClosed S)
    (e : Echo n i' (j ⁻¹' S)) :
    Echo n i (S \ Set.range j) ↔ Echo n i S := by
  have := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  have w : a ⁻¹' (i ⁻¹' S) = i' ⁻¹' (j ⁻¹' S) :=
    congrArg (fun f : D' ⟶ X => f ⁻¹' S) sq.w
  exact ((Cx.ShortExact.isCart_left_iff _ _ _
    (square ((Category.id_comp _).trans (Category.comp_id _).symm) _ _)
    (square sq.w _ _)
    (localization (ZMod n) S j hs (fun _ _ => inferInstance) Set.sdiff_subset rfl rfl)
    (localization _ _ a (hs.preimage i.continuous) (fun _ _ => inferInstance)
      (Set.preimage_mono Set.sdiff_subset) (by rw [pb_range sq]; rfl) w)).mpr e).vert_iff

lemma excise_iff (sq : IsPullback a i' i j) [Etale j] (hs : IsClosed S)
    (cov : S ⊆ Set.range j)
    (un : ∀ p : X.GeomPt, p.center ∈ S → Subsingleton (p.Lift j)) :
    Echo n i S ↔ Echo n i' (j ⁻¹' S) := by
  have := MorphismProperty.of_isPullback (P := @Etale) sq.flip inferInstance
  have w : a ⁻¹' (i ⁻¹' S) = i' ⁻¹' (j ⁻¹' S) :=
    congrArg (fun f : D' ⟶ X => f ⁻¹' S) sq.w
  exact (Cx.IsCart.of_vert (square sq.w (Set.Subset.refl _) w.le)
    (excise (ZMod n) S j hs un cov rfl)
    (excise _ _ a (hs.preimage i.continuous)
      (fun p hp => (OverPoint.Lift.equiv p sq.flip).subsingleton_congr.mpr (un _ hp))
      (by rw [pb_range sq]; exact Set.preimage_mono cov) w)).horiz_iff

lemma open_iff (sq : IsPullback a i' i j) [IsOpenImmersion j] (hs : IsClosed S)
    (cov : S ⊆ Set.range j) :
    Echo n i S ↔ Echo n i' (j ⁻¹' S) :=
  excise_iff sq hs cov (fun _ _ => inferInstance)

lemma iff_cart (sq : IsPullback a i' i j) [IsOpenImmersion j] (hr : Set.range j = Sᶜ) :
    Echo n i S ↔ Cx.IsCart (Et.pull (ZMod n) j) (Et.pull _ i) (Et.pull _ i') (Et.pull _ a) := by
  have := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  exact (Cx.ShortExact.isCart_right_iff _ _ _
    (ι_pullCx _ i (Set.Subset.refl _)) (by rw [← Et.pull_comp, ← Et.pull_comp, sq.w])
    (ses _ j hr) (ses _ a (by rw [pb_range sq,hr]; rfl))).symm

lemma pair [EtIntegralBC.{0}] {P Q : Et.SchPair} (u : Q.Hom P)
    {i : D ⟶ P.X} {i' : D' ⟶ Q.X} {S}
    [IsClosedImmersion i] [IsClosedImmersion i'] [IsOpenImmersion u.map]
    (hi : Set.range i = P.boundary) (hi' : Set.range i' = Q.boundary)
    (sq : IsPullback a i' i u.map) (hr : Set.range u.map = Sᶜ)
    (e : Echo n i S) (t : ℤ) : Function.Bijective (u.pull (ZMod n) t) := by
  have h := ((iff_cart sq hr).mp e).flip.qiso
  rw [funext (u.pull_apply (ZMod n) t)]
  refine (Cx.IsCart.of_vert (u.toFiber_map (ZMod n) hi' hi a sq.w)
    (P.qiso_toFiber _ i hi) (Q.qiso_toFiber _ i' hi')).horiz_iff.mpr h t

end Echo
end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
