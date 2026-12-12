module

import Mathlib.Topology.Algebra.Group.Units
public import OAI.AlgebraicGeometry.ZilberPink.Pink.WeightReality

/-!
# Propagation of datum axioms; the flag determines h

The mirror criterion applies to the tautological representation even
without rationality of its weight filtration. Since Deligne splitting
recovers h, and the weight filtration doesn't change, the Hodge flag
determines h.

Cartan transport like OAI.NumberTheory.Transcendence.MixedTate.Jets.Datum.Central.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix DirectSum QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G H : QGrp}

namespace QGrp

lemma Cartan.transfer {t : G} (h : G.Cartan t) (f : G →* H) (hf : Function.Bijective f)
    (hc : Continuous f) (he : ∀ g, f (G.gal cc g) = H.gal cc (f g)) :
    H.Cartan (f t) := by
  constructor
  · rw [Subgroup.mem_center_iff,← map_mul, hf.2.forall]
    intro x
    rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp h.1 x]
  · refine (congrArg IsCompact ?_).mp (h.2.image hc)
    ext y
    obtain ⟨x,rfl⟩ := hf.2 y
    rw [hf.1.mem_set_image]
    simp only [Set.mem_ofPred_eq, ← he, ← map_inv, ← map_mul,hf.1.eq_iff]

lemma Cartan.conj {t g : G} (h : G.Cartan t) (hg : g ∈ G.pts ℝ) :
    G.Cartan (g * t * g⁻¹) := by
  refine h.transfer (MulAut.conj g).toMonoidHom (MulAut.conj g).bijective
    ((continuous_const.mul continuous_id).mul continuous_const) ?_
  intro a
  change g * _ * g⁻¹ = G.gal cc (g * a * g⁻¹)
  rw [G.gal_mul,G.gal_mul,G.gal_inv,G.real_iff.mp hg]

abbrev Hom.torch (f : G.Hom H) : G.AlgebraicAction H.V where
  act := H.tautTorch.act.comp f.hom
  regular := H.tautTorch.regular.comp f.regular

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

abbrev cvec (n : Type) : (n → ℂ) →ₗ⋆[ℂ] (n → ℂ) :=
  (twistSemiLinear cc).toLinearMap

end QGrp

namespace Hodge

/-- Clauses vi,vii. -/
def Frost (h : Hodge G) : Prop :=
  ∀ (R A : QGrp) (q : G.Hom R) (a : R.Hom A),
    q.QuotientBy G.unipRad.sub → a.Adjoint →
      A.Cartan (a (q (h iDel))) ∧ A.NoCompactFactor

variable {h k : Hodge G} {U : G.QSub}

lemma WeightReality.good (v : h.WeightReality U) (hf : h.Frost) : h.Good U.sub :=
  ⟨v.real,v.central,v.mhs,v.shape.types,v.weights,hf⟩

lemma Good.conj (hc : G.Conn) (hd : U.Drop) (hh : h.Good U.sub)
    {g : G} (hg : g ∈ U.plus) (e : ∀ t, k t = g * h t * g⁻¹) :
    k.Good U.sub := by
  refine ((varnish_of_good hc hd hh).conj hg e).good (fun R A q a hq ha => ?_)
  obtain ⟨ct,n⟩ := hh.pure_adj R A q a hq ha
  refine ⟨?_,n⟩
  simp only [e,map_mul,map_inv]
  exact ct.conj (a.mem_pts (Hom.real_of_plus (hd.le.trans hq.ker.ge) hg))

lemma WeightReality.mirror_map (v : h.WeightReality U) (f : G.Hom H) :
    (h.map f).hue.Mirror (cvec H.n) := by
  refine v.mirror f.torch (cvec H.n) twist_cc_invol ?_
  intro g x
  change twist cc (_ *ᵥ x) = H.mat (f (G.gal cc g)) *ᵥ _
  rw [twist_matrix_mulVec,f.gal]; rfl

lemma WeightReality.mirror_taut (v : h.WeightReality U) :
    h.hue.Mirror (cvec G.n) := v.mirror_map G.id

end Hodge

namespace Datum
variable (D : Datum)

abbrev stain : D.P.QSub where
  sub := D.U
  closed := D.closedU
  rational := D.ratU
  le := D.leU.trans D.P.unipRad.le

lemma drop : D.stain.Drop :=
  ⟨D.normalU,(QSub.le_iff _ _).mpr D.leU⟩

lemma good_at (x) : (D.h x).Good D.U := by
  obtain ⟨y,hy⟩ := D.good
  obtain ⟨g,rfl⟩ := D.transitive y x
  exact hy.conj D.conn D.drop g.property (D.equivariant _ _)

lemma varnish (x) : (D.h x).WeightReality D.stain :=
  Hodge.varnish_of_good D.conn D.drop (D.good_at x)

lemma frost (x) : (D.h x).Frost := (D.good_at x).pure_adj

lemma same_weight {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (r : D.P.AlgebraicAction V) (x y) :
    (r.lit (D.h x)).W = (r.lit (D.h y)).W := by
  obtain ⟨g,rfl⟩ := D.transitive y x
  exact r.conj_W D.conn (D.good_at y).types (D.equivariant g y)

lemma same_weight_map (f : D.P.Hom H) (x y) :
    ((D.h x).map f).hue.W = ((D.h y).map f).hue.W :=
  D.same_weight f.torch x y

lemma h_inj (x y) (e : (D.h x).F = (D.h y).F) : D.h x = D.h y := by
  have w : (D.h x).hue.W = (D.h y).hue.W := D.same_weight D.P.tautTorch x y
  rw [Hodge.F_eq,Hodge.F_eq] at e
  have pe : (D.h x).hue.piece = (D.h y).hue.piece := by
    rw [← (D.varnish x).mirror_taut.deligne, ← (D.varnish y).mirror_taut.deligne,e,w]
  refine Hodge.ext (MonoidHom.ext fun t => Subtype.ext (Units.ext
    (Matrix.ext_of_mulVec_single ?_)))
  have ae : (D.h x).hue.act t = (D.h y).hue.act t :=
    (D.h x).hue.internal.ext_linear (fun i v hv => by
      rw [(D.h x).hue.mem_piece.mp hv t,
        (D.h y).hue.mem_piece.mp ((congrFun pe i).le hv) t])
  exact fun _ => DFunLike.congr_fun ae _
