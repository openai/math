module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitMarkings
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize

/-!
# Slit markings over closed radial paths

As UpperDomain, adapting Puiseux.Skies for simply connectivity.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B} {D : CollisionGeometry G}

open HodgeMetric
open scoped unitInterval ContinuousMap

variable {b : NearbyMark B}

variable (D b)

def grotto : Set ((LimitFiber D).Mark × ℂ) := {p | InSlitDomain D b p.1 p.2}

lemma quiet (x) : InSlitDomain D b x 0 := small D b (by rw [norm_zero]; exact gauge_pos ..)

instance : SimplyConnectedSpace (grotto D b) := by
  let f : C(grotto D b,(LimitFiber D).Mark) := ⟨_,continuous_subtype_val.fst⟩
  let s : C((LimitFiber D).Mark,grotto D b) :=
    ⟨fun x => ⟨(x,0),quiet D b x⟩, by fun_prop⟩
  have h : (s.comp f).Homotopic (.id _) := by
    refine ⟨⟨⟨fun p => ⟨(f p.2,(p.1:ℝ) * p.2.val.2),InSlitDomain.shrink p.2.prop p.1⟩, by fun_prop⟩,
      ?_, ?_⟩⟩
    · intro; simp [s]
    · intro; simp [f]
  let e : (grotto D b) ≃ₕ (LimitFiber D).Mark := ⟨f,s,h,.refl _⟩
  exact e.simplyConnectedSpace

instance : LocallyPathConnectedSpace (grotto D b) := by
  have := Analytic.CManifold.slc ℂ
  exact (open_allows D b).locallyPathConnectedSpace

def descend : C(canopy D b,grotto D b) :=
  ⟨_,(continuous_subtype_val.fst.prodMk
    (Puiseux.continuous_q.comp continuous_subtype_val.snd)).subtype_mk (fun p => p.prop)⟩

variable {D b}

namespace SlitMarking
variable (a : SlitMarking D b)
variable {x : (LimitFiber D).Mark} {w τ : ℂ}

lemma cover_through {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ConnectedSpace Y]
    {H : Hall} (f : C(X,H.Pt)) (d : C(Y,X)) (s : C(Y,H.Mark))
    (wet : ∀ y, H.loc (s y) = f (d y)) :
    ∃ g : C(X,H.Mark), (∀ x, H.loc (g x) = f x) ∧ ∀ y, s y = g (d y) := by
  let y := Classical.arbitrary Y
  obtain ⟨g,⟨e,k⟩,_⟩ := H.covering.existsUnique_continuousMap_lifts f (d y) _ (wet y)
  exact ⟨g,congrFun k,congrFun (H.covering.eq_of_comp_eq s.continuous
    (g.continuous.comp d.continuous)
    (funext fun z => (wet z).trans (congrFun k (d z)).symm) y e.symm)⟩

def glowData : {g : C(grotto D b,G.H.Mark) //
    (∀ p, G.H.loc (g p) = warm a.geo p.prop) ∧
    ∀ p : canopy D b, a.flow p.val.1 p.val.2 = g (descend D b p)} :=
  Classical.indefiniteDescription _ (by
    let f : C(grotto D b,G.H.Pt) :=
      ⟨_,continuous_warm a.geo continuous_subtype_val.fst continuous_subtype_val.snd
        (fun p => p.prop)⟩
    let s : C(canopy D b,G.H.Mark) :=
      ⟨fun p => a.flow p.val.1 p.val.2,(pilot G).lift.lift.continuous.comp a.cont.domRestrict⟩
    exact cover_through f (descend D b) s (fun p => a.flow_loc p.prop))

def glow (h : InSlitDomain D b x w) := a.glowData.val ⟨(x,w),h⟩

lemma glow_loc (h : InSlitDomain D b x w) :
    G.H.loc (a.glow h) = warm a.geo h := a.glowData.prop.1 _

lemma flow_glow (h : InLogDomain D b x τ) : a.flow x τ = a.glow h :=
  a.glowData.prop.2 ⟨(x,τ),h⟩

lemma glow_eq {w'} (h : InSlitDomain D b x w) (k : InSlitDomain D b x w') (e : w = w') :
    a.glow h = a.glow k := by subst w'; rfl

lemma flow_rotate (h : InLogDomain D b x τ) : a.flow x τ = a.flow x (τ + 1) := by
  rw [a.flow_glow h,a.flow_glow h.rotate]
  exact a.glow_eq _ _ (Puiseux.q_add_one τ).symm

lemma continuous_glow {X : Type} [TopologicalSpace X]
    {p : X → (LimitFiber D).Mark} {w : X → ℂ}
    (cp : Continuous p) (cw : Continuous w) (h : ∀ s, InSlitDomain D b (p s) (w s)) :
    Continuous (fun s => a.glow (h s)) :=
  a.glowData.val.continuous.comp ((cp.prodMk cw).subtype_mk h)
