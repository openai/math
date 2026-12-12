module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PeriodConditions
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.SplitConnection
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Slice

/-!
# One-variable split connection
Uses Metric.Slice for the tangent, and Coefficients.Overlay & SplitBundle.connection.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B}
  {n : Type} [DecidableEq n] [Fintype n] {T : LineCohomology.Line G n} {M : G.Choice}

open Filter _root_.Topology Polynomial
open scoped Matrix.Norms.Elementwise

lemma split_sound (h : T.Good M) : T.split.Sound := T.K.split_sound _ _ h.coeff

lemma split_der (h : T.Good M)
    {f : ℂ → G.H.Mark} {t : ℂ} (c : ContinuousAt f t)
    (a : ∀ j, AnalyticAt ℂ (fun s => G.total.coord (G.H.loc (f s)) j) t)
    {v : Option (Option ι) → ℂ} (d : ∀ j, HasDerivAt (fun s => G.total.coord (G.H.loc (f s)) j) (v j) t)
    {p z} (b : G.base.pt (G.H.loc (f t)) = p) (x : G.H.loc (f t) G.z = z) :
    HasDerivAt (fun s => (T.split.P (f s)).val)
      (((G.eval p).eval z)⁻¹ • ((T.split.P (f t)).val *
        ∑ j, v j • ((T.rack p).num j).map (eval z))) t := by
  have s : HodgeMetric.Slice G.total f t := ⟨c,a⟩
  let g : Plot G.H := s.plot
  have gt : g.pt 0 = f t := s.plot_zero
  have hit (j) : g.hit (G.total.dx j) = v j := by
    rw [Plain.dx_apply]
    exact s.hit _ _ (d j)
  have em (r) : G.H.eval (g.pt 0) (G.ringMap r) = (r.map p.toRingHom).eval z := by
    rw [gt]; exact (G.toStrip.ringMap_apply _ _).trans (by rw [b,x])
  have num (j) : (T.K.num j).map ((G.H.eval (g.pt 0)).comp G.ringMap) =
      ((T.rack p).num j).map (eval z) := by
    ext i k; exact em _
  have conn := h.fits.conn_tang g.hit
  simp only [em,num,hit] at conn
  have ne : (G.eval p).eval z ≠ 0 := by rw [← b,← x]; exact G.toStrip.good_coord _
  rw [← conn,← gt,Matrix.mul_smul,smul_smul,
    show (G.poly.map _).eval z = (G.eval p).eval z from rfl,
    inv_mul_cancel₀ ne,one_smul]
  exact s.unshift (fun x => (T.split.P x).val) _ ((split_sound h).hasDerivAt g)

lemma split_der_z (h : T.Good M)
    {f : ℂ → G.H.Mark} {t} (c : ContinuousAt f t)
    {p : B.H.Pt} {z : ℂ → ℂ} {d}
    (hz : AnalyticAt ℂ z t) (dz : HasDerivAt z d t)
    (k : ∀ᶠ s in 𝓝 t, G.base.pt (G.H.loc (f s)) = p ∧ G.H.loc (f s) G.z = z s) :
    HasDerivAt (fun s => (T.split.P (f s)).val)
      ((d / (G.eval p).eval (z t)) • ((T.split.P (f t)).val *
        (T.num p).map (eval (z t)))) t := by
  have e (j) : (fun s => G.total.coord (G.H.loc (f s)) j) =ᶠ[𝓝 t]
      fun s => splice (B.coord p) (z s) j := by
    filter_upwards [k] with s hs
    rw [← hs.1,G.base_coord]
    cases j
    · exact hs.2
    · rfl
  have a (j) : AnalyticAt ℂ (fun s => G.total.coord (G.H.loc (f s)) j) t := by
    refine AnalyticAt.congr ?_ (e j).symm
    cases j
    · exact hz
    · exact analyticAt_const
  have d' (j) : HasDerivAt (fun s => G.total.coord (G.H.loc (f s)) j)
      (splice 0 d j) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (e j)
    cases j
    · exact dz
    · exact hasDerivAt_const _ _
  obtain ⟨b,x⟩ := k.self_of_nhds
  have l := split_der h c a d' b x
  rw [Fintype.sum_option] at l
  simp only [splice,Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero,
    Matrix.mul_smul,smul_smul,← div_eq_inv_mul] at l
  exact l
