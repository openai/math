module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitEulerFrame
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SplitConnection
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.TwoSlices
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The moving differential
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
variable {n : Type} [DecidableEq n] [Fintype n] {T : LineCohomology.Line G n} {W : PeriodVariation B (G.Index n)}

variable {b : NearbyMark B}

open Filter _root_.Topology NormedSpace
open scoped Real Matrix.Norms.Elementwise

local notation "θ" => (2 * π * Complex.I : ℂ)
local notation "σ" => (algebraMap ℚ ℂ)

open Polynomial

lemma continuous_differential {M : G.Choice} (g : T.Good M) : Continuous T.differential := by
  have cp := G.base.pt.continuous.comp G.H.loc.continuous
  have cz := (Sol.continuous_apply G.z).comp G.H.loc.continuous
  simp only [funext fun x => differential_eq T x rfl rfl]
  have den : Continuous (fun x => (G.eval (G.base.pt (G.H.loc x))).eval
      (G.H.loc x G.z)) :=
    (continuous_ev (S := B.H) G.poly).comp (cp.prodMk cz)
  exact (den.inv₀ (fun x => G.toStrip.good_coord _)).smul
    ((Units.continuous_val.comp (split_sound g).cont).matrix_mul
      (stanza_continuous.comp cz))

-- Parameter change on primitives; as LineCohomology.Glass.Wing.peel
-- (adapting local inverse argument here).
lemma primitive_der {M : G.Choice} {F} (g : T.Primitive M W F)
    (p : B.U.Mark) (y : ℂ → G.U.Mark) (s : ℂ) (c : ContinuousAt y s)
    (k : ∀ᶠ t in 𝓝 s, y t ∈ M.Fiber p ∧ G.U.loc (y t) G.open.z = Puiseux.q t) :
    HasDerivAt (F ∘ y) ((θ * Puiseux.q s) • T.differential (M.lift.lift (y s))) s := by
  have h := (analytic_q s).hasStrictDerivAt
  have d : deriv Puiseux.q s ≠ 0 := by
    rw [(deriv_q s).deriv]
    exact mul_ne_zero Complex.two_pi_I_ne_zero (Puiseux.q_ne _)
  let r := HasStrictDerivAt.localInverse _ _ _ h d
  have l : ∀ᶠ t in 𝓝 s, r (Puiseux.q t) = t := h.eventually_left_inverse d
  have e := l.self_of_nhds
  have cr : ContinuousAt r (Puiseux.q s) := (h.to_localInverse d).hasDerivAt.continuousAt
  rw [← e] at c k
  have der := g.dz p (y ∘ r) _ (c.comp cr)
    (((cr.eventually k).and (h.eventually_right_inverse _)).mono
      (fun _ ht => ⟨ht.1.1,ht.1.2.trans ht.2⟩))
  rw [Function.comp_apply,e] at der
  exact (der.scomp s (deriv_q s)).congr_of_eventuallyEq
    (l.mono fun _ ht => congrArg (F ∘ y) ht.symm)

namespace MarkedSector
variable {y : B.D.Mark} (S : MarkedSector D y) (a : SlitMarking D b)

def window (b : NearbyMark B) := {p : ℂ × ℂ |
  p.2 ∈ S.sector ∧ InSlitDomain D b (S.μ p.2) p.1}

lemma open_window (b : NearbyMark B) : IsOpen (S.window b) :=
  isOpen_iff_mem_nhds.mpr fun _ hp =>
    (continuousAt_snd.eventually
      (Puiseux.sector_open.eventually_mem hp.1)).and
    ((((S.cont.continuousAt (Puiseux.sector_open.mem_nhds hp.1)).comp
      continuousAt_snd).prodMk continuousAt_fst).eventually
      ((open_allows D b).eventually_mem hp.2))

lemma zero_window (b : NearbyMark B) {s} (h : s ∈ S.sector) : (0,s) ∈ S.window b :=
  ⟨h, quiet ..⟩

open Classical in
def train (a : SlitMarking D b) (T : LineCohomology.Line G n) (p : ℂ × ℂ) :=
  if h : p ∈ S.window b then
    (θ * Puiseux.q p.2) • T.differential (a.glow h.2) else 0

lemma train_cont (f : ConvolvedVariation D T W) :
    ContinuousOn (S.train a T) (S.window b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (((continuous_const (y := θ)).mul (Puiseux.continuous_q.comp continuous_subtype_val.snd)).smul
    ((continuous_differential f.line).comp (a.continuous_glow
      (S.cont.comp_continuous continuous_subtype_val.snd (fun p => p.prop.1))
      continuous_subtype_val.fst (fun p => p.prop.2)))).congr (fun p => ?_)
  symm; exact dite_eq_left p.prop

variable {τ s : ℂ}

lemma train_zero (f : ConvolvedVariation D T W) (h : s ∈ S.sector) :
    S.train a T (0,s) =
      θ • (S.frame a T s * doubleFrame G n (centerPt y) (Puiseux.q s)) := by
  rw [train,dite_eq_left (S.zero_window b h)]
  change (θ * Puiseux.q s) • T.differential (S.crown a s) = _
  rw [mul_smul,differential_dry T f.geo.core (center_dry _)
    _ (S.eulerFrame_base a h) (S.eulerFrame_z a h) (Puiseux.q_ne _)]
  rfl

lemma window_base (h : (Puiseux.q τ,s) ∈ S.window b) :
    (pilot G).openBase.lift (a.seat (S.μ s) τ) = b.seat y τ := by
  rw [a.base h.2,brow,S.base h.1]

lemma train_der {F} (g : T.Primitive (pilot G) W F)
    (h : (Puiseux.q τ,s) ∈ S.window b) :
    HasDerivAt (fun t => F (a.seat (S.μ t) τ)) (S.train a T (Puiseux.q τ,s)) s := by
  rw [train, dite_eq_left h, ← a.flow_glow (show InLogDomain D b (S.μ s) τ from h.2)]
  refine primitive_der g (b.seat y τ) (fun t => a.seat (S.μ t) τ) s ?_ ?_
  · exact (a.cont.continuousAt ((open_canopy D b).mem_nhds h.2)).comp
      ((S.cont.continuousAt (Puiseux.sector_open.mem_nhds h.1)).prodMk continuousAt_const)
  · exact ((continuousAt_const.prodMk continuousAt_id).eventually
      ((S.open_window b).eventually_mem h)).mono (fun t k =>
        ⟨S.window_base a k, (a.z k.2).trans (S.z k.1)⟩)
