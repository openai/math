module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Shared
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Absolute
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.ProjectiveBundle
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.Projective
import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.ComponentCover

/-!
# Elementary projective geometry
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false


variable {K L : Type} [Field K] [Field L]

lemma Front.dots_finite {X : Over (spec K)} {d} (p : Front X d) : Finite p.Dots := by
  obtain ⟨B,φ,i,sq⟩ := p.finite.affine.exists_sq p.v.left
  cases B using affCases with | ofAff R =>
  let : Algebra K R := φ.hom.toRingHom.toAlgebra
  let : Module.Finite K R := p.finite.ring sq
  let f (x : p.Dots) := sq.lift x.1.left (𝟙 _)
    (congrArg (·.left) x.2)
  let g (x : p.Dots) : R →ₐ[K] K :=
    { ringOfSpec (f x) with
      commutes' := fun r =>
        DFunLike.congr_fun
          (show (ringOfSpec (f x)).comp φ.hom.toRingHom = RingHom.id K from
            sp_injective' (by rw [sp_comp,sp_ringOfSpec]; exact sq.lift_snd ..)) r }
  apply Finite.of_injective g
  intro x y e
  have h : f x = f y := by
    exact (sp_ringOfSpec _).symm.trans ((congrArg (fun u => sp u.toRingHom) e).trans (sp_ringOfSpec _))
  refine Subtype.ext (Over.OverMorphism.ext ?_)
  simpa only [f,sq.lift_fst] using congrArg (· ≫ i) h


variable {X Y Z : Over (spec K)} {d d' : ℕ}

private lemma SPD.base_proof (hx : SPD X d)
    {Y : Over (spec L)} {f g}
    (sq : IsPullback f Y.hom X.hom g) : SPD Y d :=
  ⟨⟨hx.smooth.base sq,hx.proper.base sq⟩,
    hx.projective.base sq,hx.pure.base sq⟩

lemma SP.haveScheme (hx : SP X) : IsScheme X.left :=
  hx.smooth.representable.scheme

lemma SPD.abs_pure (hx : SPD X d) : PureDim X.left d :=
  hx.pure (Field.toIsField (aff K))
    (IsPullback.of_horiz_isIso (g := 𝟙 _) (snd := X.hom) (fst := 𝟙 _) (f := X.hom) ⟨rfl⟩)


private lemma SPD.embedding [EmbeddingAPI] (hx : SPD X d) :
    ∃ l, IsHyperplane X l := by
  obtain ⟨n,i,c,e⟩ := hx.projective.exists_closedImm (.spec _)
  exact ⟨_, n, Over.homMk i e, c, rfl⟩

variable [AmpleAPI]

lemma SPD.over_proof (hy : SPD Y d') (g : X ⟶ Y) (s : Smooth g.left)
    (p : ProjMap g.left) (e : FibersPureDim g.left d) :
    SPD X (d+d') := by
  have t := p.comp hy.projective
  have a := s.comp hy.smooth
  have b := e.comp hy.pure
    s.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion
    hy.smooth.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion s.flat
  rw [Over.w] at t a b
  exact ⟨⟨a,t.proper⟩,t,b⟩

lemma SPD.clopen (hy : SPD Y d) (g : X ⟶ Y) (s : OpenImm g.left)
    (c : ClosedImm g.left) : SPD X d := by
  have t := c.projMap.comp hy.projective
  have v : Etale g.left := s.locally _
  have a := v.smooth.comp hy.smooth
  have b := hy.pure.etale
    hy.smooth.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion v
  rw [Over.w] at t a b
  exact ⟨⟨a,t.proper⟩,t,b⟩

variable [EmbeddingAPI] [Grass.API]

theorem projectiveFacts : ProjectiveFacts K where
  product hx hy _ _ b sq := hy.over_proof b (hx.smooth.base sq)
    (hx.projective.base sq) (hx.pure.base sq)
  change hx _ _ _ _ _ sq := hx.base_proof sq
  dim_eq {X} _ hx _ := by
    have := hx.haveScheme
    have := pt_quasiSober X.left
    exact hx.abs_pure.dim_eq
  emb := SPD.embedding
  comps hx :=
    let ⟨c,t⟩ := componentCover hx.toSP
    ⟨_,inferInstance,_,c.inc,c.pieces,fun i => hx.clopen _ (c.pieces.openImm i) (t i),
      fun i => (c.csp i).conn,t⟩
  dots := Front.dots_finite
  pb {X} hx _ _ h := by
    have := hx.haveScheme
    exact ⟨⟨(Grass.smooth_π h.isBundle 1).comp hx.smooth,
      (Grass.proper_π h.isBundle.isFinite 1).comp hx.proper⟩,isPB_proj h⟩
  pb_pure hx _ _ h := by
    rw [Nat.add_comm, ← one_mul (_ - 1)]
    exact hx.over_proof (pbMap _ _) (Grass.smooth_π h.isBundle 1)
      (Grass.projMap h.isBundle.isFinite 1) (Grass.fibersPureDim_π h 1)
  pb_square := projSquare _

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
