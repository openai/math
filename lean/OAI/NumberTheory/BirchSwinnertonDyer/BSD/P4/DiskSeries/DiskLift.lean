module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeriesBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.NatHom.Covering
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Convex.Contractible

/-!
# Disk families and complex disk lifting
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.DiskSeries

open scoped PowerSeries NNReal
open FormalMultilinearSeries Topology Metric Sch

variable {K : Type} [NontriviallyNormedField K] {r : ℝ}

def fml (f : DiskSeries K r) : FormalMultilinearSeries K K K :=
  ofScalars K (fun n => f.val.coeff n)

def run (f : DiskSeries K r) : K → K := f.fml.sum

lemma run_eq_eval [CompleteSpace K] (f : DiskSeries K r) (z : K) (hz : ‖z‖ < r) :
    f.run z = eval z hz f := by
  simp [run,fml, FormalMultilinearSeries.sum,eval_apply,mul_comm]

lemma le_radius (f : DiskSeries K r) {s : ℝ≥0} (hs : (s : ℝ) < r) :
    ↑s ≤ f.fml.radius := by
  apply le_radius_of_summable
  simpa [fml] using f.converges s.2 hs


lemma lt_radius (f : DiskSeries K r) (z : K) (hz : ‖z‖ < r) :
    ‖z‖ₑ < f.fml.radius := by
  obtain ⟨s,hzs,hs⟩ := exists_between hz
  refine lt_of_lt_of_le ?_ (f.le_radius (s := ⟨s,(norm_nonneg _).trans hzs.le⟩) hs)
  exact ENNReal.coe_lt_coe.mpr hzs

variable [CompleteSpace K]

lemma run_series (f : DiskSeries K r) (hr : 0 < r) :
    HasFPowerSeriesOnBall f.run f.fml 0 f.fml.radius :=
  f.fml.hasFPowerSeriesOnBall (by simpa using f.lt_radius 0 (by simpa))

lemma analytic_run (f : DiskSeries K r) (z : K) (hz : ‖z‖ < r) :
    AnalyticAt K f.run z :=
  (f.run_series ((norm_nonneg _).trans_lt hz)).analyticAt_of_mem
    (by simpa [mem_eball] using f.lt_radius z hz)

lemma ext_eval {f g : DiskSeries K r} (hr : 0 < r)
    (h : ∀ (z : K) (hz : ‖z‖ < r), eval z hz f = eval z hz g) :
    f = g := by
  have e : f.fml = g.fml := by
    apply (f.run_series hr).hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      (g.run_series hr).hasFPowerSeriesAt
    filter_upwards [ball_mem_nhds (0 : K) hr] with z hz
    rw [mem_ball_zero_iff] at hz
    rw [run_eq_eval _ _ hz,h,run_eq_eval _ _ hz]
  have c := ofScalars_series_injective K K e
  exact val_injective (PowerSeries.ext (congrFun c))


lemma exists_complex {f : ℂ → ℂ} (hf : ∀ z, ‖z‖ < r → AnalyticAt ℂ f z) :
    ∃ g : DiskSeries ℂ r, ∀ (z : ℂ) (hz : ‖z‖ < r), eval z hz g = f z := by
  let p : ℂ⟦X⟧ := PowerSeries.mk fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  have hp (z : ℂ) (hz : ‖z‖ < r) :
      HasSum (fun n => p.coeff n * z ^ n) (f z) := by
    have h : DifferentiableOn ℂ f (ball 0 r) :=
      fun z h => (hf z (mem_ball_zero_iff.mp h)).differentiableAt.differentiableWithinAt
    simpa [p,mul_assoc,mul_left_comm,mul_comm] using
      Complex.hasSum_taylorSeries_on_ball h (mem_ball_zero_iff.mpr hz)
  have hc : Converges p r := by
    intro s hs hsr
    have : ‖(s : ℂ)‖ = s := by simp [abs_of_nonneg hs]
    simpa only [norm_mul,norm_pow,this] using (hp s (this.trans_lt hsr)).summable.norm
  exact ⟨⟨p,hc⟩,fun z hz => (hp z hz).tsum_eq⟩

open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] {X Y : Sch R}

abbrev base (σ : R →+* K) (r : ℝ) := (algebraMap K (DiskSeries K r)).comp σ

variable {σ : R →+* K}


def evaluate (z : K) : DiskSeries K r →+* K :=
  if h : ‖z‖ < r then (eval z h).toRingHom else PowerSeries.constantCoeff.comp val.toRingHom

lemma evaluate_of_lt (z : K) (h : ‖z‖ < r) :
    evaluate z = (eval z h).toRingHom := _root_.dite_eq_left h

lemma evaluate_base (σ : R →+* K) (z : K) :
    (evaluate z).comp (base σ r) = σ := by
  unfold evaluate
  split
  · rename_i h; ext t; exact (eval z h).commutes (σ t)
  · ext; exact PowerSeries.constantCoeff_C _

def family (x : X.pt (base σ r)) (z : K) : X.pt σ :=
  X.map (evaluate z) (evaluate_base σ z) x

lemma analyticPtAt_family (x : X.pt (base σ r)) (z : K) (hz : ‖z‖ < r) :
    X.AnalyticPtAt (family x) z := by
  apply Sch.analyticPtAt_family
  intro f
  refine (f.analytic_run z hz).congr ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
  rw [mem_ball_zero_iff] at hw
  rw [run_eq_eval _ _ hw,evaluate_of_lt _ hw]; rfl

lemma family_app (u : X ⟶ Y) (x : X.pt (base σ r)) (z : K) :
    family (u.app _ x) z = u.app _ (family x z) :=
  (u.naturality _ _ _).symm

lemma eval_family (x : X.pt (base σ r)) (z : K) (hz : ‖z‖ < r) (b : X.Func) :
    X.eval (family x z) b = eval z hz (X.eval x b) := by
  rw [family, eval_map_apply,evaluate_of_lt _ hz]; rfl


lemma ext_family [X.Aff] (hr : 0 < r) {x y : X.pt (base σ r)}
    (h : ∀ z : K, ‖z‖ < r → family x z = family y z) : x = y :=
  eval_injective (RingHom.ext fun _ => ext_eval hr fun z hz => by
    rw [← eval_family, h z hz, eval_family _ _ hz])

variable {τ : R →+* ℂ}

lemma exists_family [X.Aff] (hr : 0 < r) (x : ℂ → X.pt τ)
    (hx : ∀ z, ‖z‖ < r → X.AnalyticPtAt x z) :
    ∃ a : X.pt (base τ r), ∀ z, ‖z‖ < r → family a z = x z := by
  have h (b : X.Func) (z) (hz : ‖z‖ < r) :
      AnalyticAt ℂ (fun w => X.eval (x w) b) z := by
    let u : X ⟶ (GS.Ga R).space := {
      app _ y := X.eval y b
      naturality j w y := eval_map_apply j w y b }
    exact (GS.Ga.analyticPtAt_iff τ).mp ((hx z hz).app u)
  choose f hf using fun b => exists_complex (h b)
  let u : X.Func →+* DiskSeries ℂ r := {
    toFun := f
    map_zero' := ext_eval hr fun z hz => by simp [hf]
    map_one' := ext_eval hr fun z hz => by simp [hf]
    map_mul' _ _ := ext_eval hr fun z hz => by simp [hf]
    map_add' _ _ := ext_eval hr fun z hz => by simp [hf] }
  have w : u.comp (algebraMap R X.Func) = base τ r := by
    ext1 b
    apply ext_eval hr
    intro z hz
    change eval z hz (f _) = _
    rw [hf,eval_algebraMap]
    exact ((eval z hz).commutes (τ b)).symm

  obtain ⟨a,ha⟩ := eval_surj w
  refine ⟨a,fun z hz => eval_injective (RingHom.ext fun b => ?_)⟩
  rw [eval_family _ _ hz,ha]
  exact hf b z hz


lemma continuousOn_family (x : X.pt (base σ r)) :
    ContinuousOn (family x) (ball 0 r) :=
  fun z hz => (analyticPtAt_family x z
    (mem_ball_zero_iff.mp hz)).continuousAt.continuousWithinAt

lemma exists_lift [X.Aff] [Y.Aff] (f : X ⟶ Y)
    [Etale f.scheme.left] [IsFinite f.scheme.left]
    (hr : 0 < r) (y : Y.pt (base τ r)) (x : X.pt τ)
    (hx : f.app _ x = family y 0) :
    ∃ z, f.app _ z = y ∧ family z 0 = x := by
  classical
  have := Aff.scheme Y
  have : IsSeparated Y.scheme.hom := by infer_instance
  let B := ball (0 : ℂ) r
  have h0 : (0 : ℂ) ∈ B := mem_ball_self hr
  have : ContractibleSpace B := (convex_ball _ _).contractibleSpace ⟨_,h0⟩
  have : LocallyPathConnectedSpace B := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨g,g0,hg⟩ := ((f.isCoveringMap_app τ).existsUnique_continuousMap_lifts
    (A := B) ⟨_,_root_.continuousOn_iff_continuous_domRestrict.mp (continuousOn_family y)⟩
    ⟨_,h0⟩ x hx).exists
  let z : ℂ → X.pt τ := fun t => if ht : t ∈ B then g ⟨t,ht⟩ else x
  have e (t) (ht : t ∈ B) : z t = g ⟨t,ht⟩ := _root_.dite_eq_left ht
  have zc : ContinuousOn z B := by
    rw [_root_.continuousOn_iff_continuous_domRestrict,
      show B.domRestrict z = g from funext (fun t => e t t.2)]
    exact g.continuous

  have fz (t) (ht : t ∈ B) : f.app _ (z t) = family y t := by
    rw [e t ht]
    exact congrFun hg ⟨t,ht⟩
  have za (t) (ht : ‖t‖ < r) : X.AnalyticPtAt z t := by
    have hb : B ∈ 𝓝 t := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ht)
    apply f.analyticPtAt_of_etale (zc.continuousAt hb)
    exact (analyticPtAt_family y t ht).congr
      (eventually_of_mem hb fun w hw => (fz w hw).symm)
  obtain ⟨a,ha⟩ := exists_family hr z za
  refine ⟨a, ext_family hr (fun t ht => ?_),?_⟩
  · rw [family_app,ha t ht,fz t (mem_ball_zero_iff.mpr ht)]
  · rw [ha _ (by simpa),e _ h0,g0]

end BSD.P4.DiskSeries

end OAI.NumberTheory.BirchSwinnertonDyer
