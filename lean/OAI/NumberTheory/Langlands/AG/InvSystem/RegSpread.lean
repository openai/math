module

public import OAI.NumberTheory.Langlands.AG.QC.MatSmooth
public import OAI.NumberTheory.Langlands.AG.QC.FreeRank
public import OAI.NumberTheory.Langlands.AG.QC.Spec
public import OAI.NumberTheory.Langlands.AG.QC.Abelian
public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI
public import OAI.NumberTheory.Langlands.AG.InvSystem.MorePB
public import OAI.NumberTheory.Langlands.AG.SpreadAPI
public import OAI.NumberTheory.Langlands.AG.Separated

/-!
# Regular coherence by flat affine limits
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space QC

namespace InvSystem

variable {k : Type} [Field k] {A : CommAlgCat.{0} k}

private lemma finite_presentation_aux (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ (n : ℕ) (p : (Fin n →₀ A) →ₗ[A] M), Function.Surjective p := by
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' A M
  exact ⟨n,p.comp (Finsupp.linearEquivFunOnFinite _ _ _).toLinearMap,
    hp.comp (Finsupp.linearEquivFunOnFinite _ _ _).surjective⟩

private lemma restrict_free {X Y : Space k} {f : X ⟶ Y}
    {a : Spec A ⟶ X} {b : Spec A ⟶ Y} (c : a ≫ f = b) {n m : ℕ}
    (u : free (Spec A) (Fin m) ⟶ free (Spec A) (Fin n))
    (v : free X (Fin m) ⟶ free X (Fin n))
    (e : res (M := free Y (Fin m)) (N := free Y (Fin n)) a c v = u) :
    (pull a).map v = u := by
  subst b
  exact e

variable {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {s : InvSystem k ι} {π : (i : ι) → Spec A ⟶ s.obj i} [AffineLimitLaw]

/-- At an affine limit of smooth schemes with flat projections,
every finitely presented module has a finite projective resolution.
Indeed a presentation matrix descends to a smooth stage, where the
cokernel is perfect at the flat projection from the limit. -/
lemma IsAffineLimit.regCoh (h : s.IsAffineLimit π)
    (hs : ∀ i, Smooth (toPt (s.obj i))) (hf : ∀ i, Flat (π i)) : RegCoh A := by
  intro M _ _ _
  obtain ⟨n,p,hp⟩ := finite_presentation_aux (A := A) M
  have : Module.Finite A (LinearMap.ker p) :=
    .of_fg (Module.FinitePresentation.fg_ker p hp)
  obtain ⟨m,u,hu⟩ := finite_presentation_aux (A := A) (LinearMap.ker p)
  let g : free (Spec A) (Fin m) ⟶ free (Spec A) (Fin n) :=
    specHom ((LinearMap.ker p).subtype.comp u)
  let i := Classical.arbitrary ι
  obtain ⟨j,r,v,e⟩ := h.law.lift_hom (i := i) (N := free _ (Fin n))
    (free_fin_hasRank _ m).isBundle g
  change free (s.obj j) (Fin m) ⟶ free (s.obj j) (Fin n) at v
  have eg := restrict_free (h.comm r) g v e
  have : IsScheme (s.obj j) := (h.stage j).toIsScheme
  let Q := cokernel v
  have hQ : Q.IsFinite := by
    intro _ x
    have := ((free_fin_hasRank _ n).isBundle x).finite
    exact Module.Finite.of_surjective ((cokernel.π v).appL x) (surjective_cokernel_app _ _)
  let x := (π j).app (𝟙 A)
  have hQ' : PerfModule A (Q.obj x) :=
    (hQ.matPerfect (hs j)) x (by simpa only [x, ofPoint_app_id] using hf j)
  let q : (Fin n →₀ A) →ₗ[A] (Q.obj x) := (cokernel.π v).appL x
  have hv (z : Fin m →₀ A) : v.app x z = (u z).val :=
    (congrArg (fun w : free (Spec A) (Fin m) ⟶ free (Spec A) (Fin n) =>
      w.app (𝟙 A) z) eg).trans (specHom_app _ _)
  have ker : LinearMap.ker p = LinearMap.ker q := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy⟩ := hu ⟨z,hz⟩
      exact (exact_cokernel_app _ _ z).mpr ⟨y,(hv _).trans (congrArg Subtype.val hy)⟩
    · intro hz
      obtain ⟨y,rfl⟩ := (exact_cokernel_app v x z).mp hz
      rw [hv]
      exact (u y).prop
  obtain ⟨d,hQ'⟩ := hQ'
  refine ⟨d, PerfLength.congr ?_ (p.quotKerEquivOfSurjective hp)⟩
  rw [ker]
  exact hQ'.congr (q.quotKerEquivOfSurjective (surjective_cokernel_app _ _)).symm

end InvSystem
end OAI.NumberTheory.Langlands.AG

end
end

/-!
# Regular coherence over a flat affine limit
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

namespace InvSystem

variable {k : Type} [Field k]

private lemma fp_of_smooth {L : Space k} [QcqsScheme L] {A : CommAlgCat.{0} k}
    {f : Spec A ⟶ L} (hf : Smooth f) : FinitePresentation f :=
  ⟨hf.locallyFinitePresentation,
    QuasiCompact.of_comp (by
      rw [show f ≫ toPt L = toPt _ from Subsingleton.elim ..]
      exact QcSepScheme.quasiCompact _) QcqsScheme.quasiSeparated,
    (separated f).quasiSeparated⟩

private lemma qcqs_of_fp {X Y : Space k} [QcqsScheme Y] {f : X ⟶ Y}
    (hf : FinitePresentation f) : QcqsScheme X where
  toIsScheme := hf.locallyFinitePresentation.representable.scheme
  compact := (hf.quasiCompact.isQuasiCompact (isQuasiCompact Y)).compact
  quasiSeparated := (show f ≫ toPt Y = toPt _ from Subsingleton.elim ..) ▸
    hf.quasiSeparated.comp QcqsScheme.quasiSeparated

variable {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {s : InvSystem k ι} {L : Space k} {π : (i : ι) → L ⟶ s.obj i}

/-- A smooth algebra over a flat affine limit of smooth schemes is regular coherent. -/
lemma IsAffineLimit.regCoh_smooth [AffineSpreadLaw] (h : s.IsAffineLimit π)
    (hs : ∀ i, Smooth (toPt (s.obj i))) (hf : ∀ i, Flat (π i)) {A : CommAlgCat.{0} k}
    {f : Spec A ⟶ L} (he : Smooth f) : RegCoh A := by
  have := h.law.qcqs
  obtain ⟨i,X,a,g,t,hg,hsg⟩ :=
    AffineSpreadLaw.descend h (fp_of_smooth he) AffineSpreadLaw.smooth he
  have := h.stage i
  have := qcqs_of_fp hg
  obtain ⟨q,hq,hq'⟩ := h.exists_baseChange t.flip
  refine hq.regCoh (fun j => ?_) (fun j => (hf _).base (hq' j).1)
  change Smooth (toPt (pb (s.map j.prop) g))
  convert (hsg.pb_fst (s.map j.prop)).comp (hs j.val) using 1
  exact Subsingleton.elim ..

end InvSystem

end OAI.NumberTheory.Langlands.AG
