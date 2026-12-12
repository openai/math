module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.AnalyticExponents
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.GenericPoint
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Spreading
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Unipotent
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.SplitBases
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Punctures
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.GenericTest
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FiberMaps

/-!
# Prepared after sufficient shrinking
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

open Filter _root_.Topology PurePeriod
open scoped Matrix.Norms.Operator

open Plain.Generics

variable {s t : P.Strip} {V : Coeff s.total.H n} {ω : n → ℤ}

section

variable {Q : Plain E ι}

private lemma shrink_poly (a : Q.Shrinks P) :
    (s.shrink a).poly.map (toK Q) = s.poly.map (toK P) :=
  (Polynomial.map_map ..).trans (congrArg (fun r => s.poly.map r) (incl_toK a))

private lemma shrink_ev (a : Q.Shrinks P) (c : ℂ) :
    ev (generic Q).toRingHom c (s.shrink a).poly = ev (generic P).toRingHom c s.poly := by
  change ev _ _ (s.poly.map a.incl.ψ) = _
  rw [ev_map, ← incl_generic a]
  rfl

variable {a : Q.Shrinks P} {f : Pass (s.shrink a).total.H s.total.H}
  (e : f.toHom = (s.shrink_total a).incl)

include e

private lemma lift_over {x y} (o : Over (s.shrink a) (generic Q) y x)
    (c : ∀ᶠ z in high, ContinuousAt x z) :
    Over s (generic P) y (f.lift ∘ x) ∧ (∀ᶠ z in high, ContinuousAt (f.lift ∘ x) z) := by
  refine ⟨?_,c.mono fun _ h => f.lift.continuous.continuousAt.comp h⟩
  filter_upwards [o] with z hz
  simp only [Function.comp_apply]
  change _ ∧ (s.total.H.loc (f.lift (x z))) s.z = _
  rw [f.loc_lift, e, (s.shrink_over a).base_pt, hz.1, incl_generic,(s.shrink_over a).z_pt]
  exact ⟨rfl,hz.2⟩

private lemma lift_initial {c b R D} (i : Initial (generic P) V c b R D) :
    Initial (generic Q) (V.pull f) c b R D :=
  ⟨i.toRangeSpec,
    (fun _ o k => i.frob _ (lift_over e o k).1 (lift_over e o k).2),
    i.mer,i.mer_inv,i.ext,i.ext_inv⟩

private lemma lift_ord (h : Ordinary (generic P) V ω) :
    Ordinary (generic Q) (V.pull f) ω :=
  fun _ o k => h _ (lift_over e o k).1 (lift_over e o k).2

end

theorem Test.central (test : Test s V t.poly ω (generic P)) (good : V.Good)
    (l : Line (generic P).toRingHom s.poly)
    (dvd : t.poly ∣ s.poly) (m : t.poly.Monic) (ne : t.poly.coeff 0 ≠ 0) :
    ∀ᶠ Q in shrinking E ι, ∀ (a : Q.Shrinks P) (f : Pass (s.shrink a).total.H s.total.H),
      f.toHom = (s.shrink_total a).incl →
      Prepared (s.shrink a) (t.shrink a) (V.pull f) := by
  obtain ⟨R,D,i⟩ := test.exists_all good l
  obtain ⟨N,clr⟩ := clearing l i
  let j := (realization E ι).toRingHom
  have hu : ((t.poly ^ N).map (toK P)).eval 0 ≠ 0 := by
    rw [Polynomial.map_pow,eval_pow, ← coeff_zero_eq_eval_zero,coeff_map]
    exact pow_ne_zero _ ((map_ne_zero_iff _ (toK_injective P)).mpr ne)
  filter_upwards [spread_split (s.poly.map (toK P)) _ j D
    ⟨j.injective,l.mon.map _,l.sep.map⟩ (Clearing.map _ _ _ _ _ clr)
    hu ω V.grade] with Q h a f e
  obtain ⟨δ,B,H,S,T,F,k,ms,shift,reg,sat⟩ := h _ ((t.shrink a).poly ^ N)
    (shrink_poly a) (by rw [Polynomial.map_pow,shrink_poly,Polynomial.map_pow])
  have qm : (t.shrink a).poly.Monic := m.map _
  refine prepare (p := generic Q) ((good.pull f).sound)
    ⟨generic_injective Q,l.mon.map _,l.sep.map⟩ (map_dvd (mapRingHom _) dvd)
    qm (R := R) ?_ (lift_ord e (test.ordinary good))
    (qm.pow N) ?_ k ms shift reg sat
  · intro c hc
    rw [shrink_ev] at hc ⊢
    exact lift_initial e (i c hc)
  · rw [map_pow]
    exact (t.shrink a).unit.pow _
