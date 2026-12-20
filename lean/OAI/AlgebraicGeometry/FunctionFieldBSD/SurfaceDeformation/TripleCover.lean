module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Triple
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Projection
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper
public import OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.GenericRank
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.PSpace
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Finite

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

open Plane LineBundle

variable {k : Type} [Field k] {S : Surface k}

theorem Plane.inter_O1 (k : Type) [Field k] :
    (PSpace.relO1 (Sp k) Axis).inter prod.fst (PSpace.relO1 (Sp k) Axis) = 1 := by
  have := PSpace.euler_pow k Axis 1
  rw [pow_one] at this
  simp only [inter, degree, ← pow_two, PSpace.euler_pow, PSpace.euler_one, this, card_axis]
  norm_num [Nat.multichoose]

theorem Surface.cover (p : S.X ⟶ Plane (Sp k)) (e : p ≫ π (Sp k) = S.s)
    (h : (flag p).H.IsAmple) :
    ∃ d : ℕ, 0 < d ∧ IsCover d p ∧ (flag p).H.inter S.s (flag p).H = d := by
  have iso := (iso_H (Sp k)).pull p
  have gen := (PSpace.generates_relX (Sp k) Axis).pull p
  have finite : IsFinite p := by
    have eq : gen.hom = p ≫ prod.snd :=
      gen.hasCoords.unique ((PSpace.hasCoords_relX _).comp p)
    have := gen.isFinite S.s (h.of_isomorphic iso.symm)
    rwa [eq, ← e, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id] at this
  have flat := p.flat_of_smooth_lqf S.s (π (Sp k)) (fun x => by
    have := ((π (Sp k)).smoothAt (p x)).rdim_le
    rw [Scheme.topologicalKrullDim_eq, Plane.dim] at this
    rw [S.rdim]
    exact_mod_cast this)
  have := LocallyOfFiniteType.isLocallyNoetherian (π (Sp k))
  obtain ⟨x⟩ : Nonempty S.X := inferInstance
  have rank (y) : p.finrank y = p.finrank (p x) :=
    p.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace ..
  refine ⟨_, p.one_le_finrank_map x, ⟨finite,flat,rank⟩, ?_⟩
  rw [flag, BFlag.pull_H, ← iso.inter_eq _ iso, ← e, inter_finite_flat _ _ (Plane.dim k).le rank,
    Plane.inter_O1, mul_one]

theorem IsCover.etale {X : Scheme} {p : X ⟶ Sp k} {d : ℕ} (h : IsCover d p)
    (pos : 0 < d) (hs : Smooth p) : Etale p := by
  refine Scheme.Hom.etale_iff_forall_etaleAt.mpr fun x => (p.smoothAt x).etaleAt ?_
  have := (p.smoothAt x).rdim_le
  rw [Scheme.topologicalKrullDim_eq, h.dim pos, Order.krullDim_eq_zero] at this
  exact le_zero_iff.mp (by exact_mod_cast this)

theorem Surface.projection [Infinite k] {L : S.X.Line} (h : L.IsVeryAmple S.s) :
    ∃ d : ℕ, 0 < d ∧ L.inter S.s L = d ∧
      ∃ p : S.X ⟶ Plane (Sp k), p ≫ π (Sp k) = S.s ∧ IsCover d p ∧
        (flag p).H.IsVeryAmple S.s ∧ Smooth ((flag p).ι 1 ≫ S.s) ∧
        ∀ b, Etale ((flag p).κι b 1 1 ≫ (flag p).ι 1 ≫ S.s) := by
  obtain ⟨p,e,i,sm,corner⟩ := triple h
  have va := h.of_isomorphic i
  have := QuasiCompact.compactSpace_of_compactSpace S.s
  obtain ⟨d,pos,c,t⟩ := cover p e va.isAmple
  refine ⟨d,pos,(i.inter_eq _ i).trans t,p,e,c,va,sm,fun b => ?_⟩
  have := c.corner b
  rw [e] at this
  exact this.etale pos (corner b)

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
