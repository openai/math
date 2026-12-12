module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.Inertia

/-!
# Spin normalizer
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : Pink.System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)

namespace Scene
variable {E sng k} (r : Scene E sng k)
open scoped unitInterval

open Jacobi.Dyadic Arith.Local Tangent

section
omit [DomainLaws] [PureDomainLaws]

lemma dyad_lift {G H : QGrp} (f : G.Hom H) (inj : Function.Injective f)
    (b : group H) (hb : emb _ b ∈ range f) :
    b ∈ range (f.onPts ℚ_[2]) := by
  obtain ⟨r,-,hr⟩ := f.toIm.inverse
    ⟨fun _ _ e => inj (congrArg f.im.inc.hom e), f.surj_toIm⟩
  have m : (emb _ b).val ∈ f.im.group.sub := by
    obtain ⟨x,h⟩ := hb
    rw [← h]
    exact (f.toIm x).property
  let b' : group f.im.group := ⟨b.val,(Dyadic.mem_iff _).mpr m⟩
  refine ⟨r.onPts ℚ_[2] b', Dyadic.injective_emb _ ?_⟩
  rw [Dyadic.natural,Dyadic.natural]
  exact congrArg f.im.inc.hom (hr _)
end

variable [Current]

lemma cone_exists (x y p) : r.ticket x y p ∈ range (sng.I.onPts ℚ_[2]) := by
  have ne : stdEmb 2 (r.X.H.chi 2 p).val ≠ 0 :=
    (map_ne_zero _).mpr (by simp)
  exact dyad_lift _ sng.inj _ (sng.normalizer _ (Units.mk0 _ ne) (r.scale x y p))

def cone (x y) (p : r.Via x y) : group J.P := (r.cone_exists x y p).choose

lemma cone_I (x y p) : sng.I.onPts ℚ_[2] (r.cone x y p) = r.ticket x y p :=
  (r.cone_exists x y p).choose_spec

lemma continuous_cone (x y) : Continuous (r.cone x y) :=
  (sng.I.isEmbedding_onPts sng.inj).continuous_iff.mpr
    ((r.continuous_ticket x y).congr fun p => (r.cone_I x y p).symm)

lemma cone_trans (x y z p q) :
    r.cone x z (p.trans q) = r.cone y z q * r.cone x y p := by
  apply (sng.I.isEmbedding_onPts sng.inj).injective
  rw [map_mul,r.cone_I,r.cone_I,r.cone_I,r.ticket_trans x y]

lemma cone_sail (x y) (p : Path.Homotopic.Quotient x y) :
    r.cone x y (r.X.H.sail (p.map r.X.H.loc)) = 1 := by
  apply (sng.I.isEmbedding_onPts sng.inj).injective
  rw [r.cone_I,r.ticket_sail,map_one]

def monodromyAction (x y) (p : r.Via x y) : J.P := emb _ (r.cone x y p)

lemma trace (x y p) : sng.I (r.monodromyAction x y p) = emb _ (r.ticket x y p) := by
  rw [← r.cone_I,Dyadic.natural]; rfl

lemma cone_dock {x y} (e : r.X.H.loc x = r.X.H.loc y)
    {g} (m : g ∈ sng.Γ) (h : J.act g (r.mast x) = r.mast y) :
    r.monodromyAction x y (r.X.H.dock e) = g :=
  sng.inj ((r.trace ..).trans (r.ticket_dock e m h))

lemma cone_scale (x y p) (h : sng.n ≠ 1) :
    (sng.m (r.monodromyAction x y p)).val = stdEmb 2 (r.X.H.chi 2 p).val := by
  apply sng.n_inj h
  have e := r.scale x y p 1
  dsimp only at e
  rw [← r.trace,mul_one, ← map_inv, ← map_mul, ← map_mul,sng.conj_n,mul_one] at e
  exact sng.inj e

end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
