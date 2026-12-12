module

import OAI.AlgebraicGeometry.ZilberPink.AG.LocalOps
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Height
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Atoms.Pure
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Atoms.GroupDiagram

/-!
# Unified boundary input
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank

variable [DomainLaws] [PureDomainLaws]

/-- Map from a crisp level quotient into a small flank; expansion at a
big flank. -/
structure JacobiPresentation (s : System) (J : PointedDomain) (S B : Flank s)
    extends Score J S.toPointedDomain B.toPointedDomain where
  K : J.Level
  crisp : J.IntegralNeat K

  r : C(J.dom,S.dom)
  p_mem {g} : g ∈ J.Gamma K → p g ∈ S.Γ
  small : S.K = blue S.toPointedDomain
  central (a) : (∀ g ∈ J.Gamma K, Commute a (p g)) → a = 1
  r_move {g} : g ∈ J.Gamma K →
    ∀ x, r (J.act g x) = S.act (p g) (r x)

  arc : J.dom × ℂ → B.dom
  tube : Set (J.dom × ℂ)
  through (x) : tube ∈ 𝓝 x ×ˢ high
  arc_open : IsOpen tube
  arc_cont : ContinuousOn arc tube
  flag {x z} : (x,z) ∈ tube →
    Hodge.Align (I (n z)) ((J.h x).map I) (B.h (arc (x,z)))
  insert : I (n 1) ∈ B.Γ
  turn {x z} : (x,z) ∈ tube → arc (x,z+1) = B.act (I (n 1)) (arc (x,z))
  I_mem {g} : g ∈ J.Gamma K → I g ∈ B.Γ
  move {g} : g ∈ J.Gamma K → m g = 1
  arc_move {g} : g ∈ J.Gamma K → ∀ {x z}, (x,z) ∈ tube →
    arc (J.act g x,z) = B.act (I g) (arc (x,z))

variable {s : System} {J : PointedDomain} {S B : Flank s}

/-- A chosen page and positive rates on the boundary coordinates. -/
structure GeometricPeriods (B : Flank s) where
  C : SNCModel B.venue
  [q : QForm C.T]
  rational : C.Rational
  P : Page C
  rate : P.I → ℕ
  bound (i) : rate i ≠ 0 ↔ i ∈ P.b

attribute [instance] GeometricPeriods.q

/-- Boundary condition. -/
structure GeometricPeriods.Side (k : GeometricPeriods B) (x : k.C.T) (w : k.P.I → ℂ) : Prop where
  mem : x ∈ k.P.U
  unit (i) : i ∈ k.P.b → w i ≠ 0
  coord (i) : k.P.z x i = 0 ^ k.rate i * w i

abbrev JacobiPresentation.Base (sng : JacobiPresentation s J S B) := J.Base s sng.K
abbrev JacobiPresentation.Γ (sng : JacobiPresentation s J S B) := J.Gamma sng.K
abbrev JacobiPresentation.π (sng : JacobiPresentation s J S B) := J.proj s sng.K

/-- Limit at a marked point. -/
structure GeometricPeriods.Awaits (k : GeometricPeriods B) (sng : JacobiPresentation s J S B)
    (v : J.dom) (x : k.C.T) (w : k.P.I → ℂ) : Prop where
  center : Tendsto (k.C.p ∘ sng.arc) (𝓝 v ×ˢ high) (𝓝 x)
  lead (i) : Tendsto (fun z => k.P.z (k.C.p (sng.arc z)) i / e z.2 ^ k.rate i)
    (𝓝 v ×ˢ high) (𝓝 (w i))

lemma GeometricPeriods.awaits (k : GeometricPeriods B) (sng : JacobiPresentation s J S B)
    (v : J.dom) (x : k.C.T) (hx : x ∈ k.P.U)
    (cen : Tendsto (k.C.p ∘ sng.arc) (𝓝 v ×ˢ high) (𝓝 x))
    (w : k.P.I → ℂ)
    (out : ∀ i ∉ k.P.b, w i = k.P.z x i)
    (unit : ∀ i ∈ k.P.b, w i ≠ 0)
    (lead : ∀ i ∈ k.P.b, Tendsto (fun z => k.P.z (k.C.p (sng.arc z)) i / e z.2 ^ k.rate i)
      (𝓝 v ×ˢ high) (𝓝 (w i))) :
    k.Side x w ∧ k.Awaits sng v x w := by
  have z (i) : Tendsto (fun z => k.P.z (k.C.p (sng.arc z)) i)
      (𝓝 v ×ˢ high) (𝓝 (k.P.z x i)) :=
    ((k.P.qz hx).apply i).morphAt.holAt.continuousAt.tendsto.comp cen
  have a : k.Awaits sng v x w := by
    refine ⟨cen,fun i => ?_⟩
    by_cases h : i ∈ k.P.b
    · exact lead _ h
    simpa [not_ne_iff.mp ((k.bound _).not.mpr h),out _ h] using z i
  refine ⟨⟨hx,unit,fun i => tendsto_nhds_unique (z i) ?_⟩,a⟩
  refine ((((high_e.mono_right nhdsWithin_le_nhds).comp tendsto_snd).pow _).mul
    (a.lead i)).congr (fun p => ?_)
  exact mul_div_cancel₀ _ (pow_ne_zero _ (e_ne _))

/-- A passage along the shore. -/
structure Passage (sng : JacobiPresentation s J S B) (k : GeometricPeriods B) where
  X : Type
  [inst : Var X]
  [q : QForm X]
  [ne : Nonempty X]
  j : X → sng.Base
  r : X → S.X
  v : X → k.C.T
  w : X → k.P.I → ℂ
  openImm : OpenImm j
  cm (x) : J.CM (j x) → QPt x
  qr : QMorph r
  qv : QMorph v
  qw : QMorph w
  hits {x y} : sng.π y = j x → S.π (sng.r y) = r x
  side (x) : k.Side (v x) (w x)
  awaits {x y} : sng.π y = j x → k.Awaits sng y (v x) (w x)

attribute [instance] Passage.inst Passage.q Passage.ne

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
