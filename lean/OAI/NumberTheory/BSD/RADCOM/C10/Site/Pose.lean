module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Helm
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Row
import OAI.NumberTheory.BSD.RADCOM.C10.Var.HessAPI
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Half
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal
import OAI.NumberTheory.BSD.RADCOM.C10.Site.SmoothModel
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Arrow
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product

/-!
# Tips under noise

Given noise and unit-rank coefficient, we have root geometry. Give:
* a score for diagonal perturbations on active slots;
* preservation of steadiness in forming the repeated upper endpoint;
* profile and mixed Hessian evaluations for the eroding intervals.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Isle Sheet Filter Topology MeasureTheory
variable {s : Kit} {C D : Type} [Fintype C] [Fintype D]

namespace Isle
structure Port (s : Kit) where
  n : Noise
  Cf : s.N.Ob
  unit : Cf.rk = 1

namespace Port
variable (p : Port s)

abbrev r : Root s := ⟨p.n.Ω, p.n.geo, p.Cf, p.unit⟩

omit [Fintype C] in
private theorem pull_axis (a : D ↪ C) (i : D) :
    (axis i).pull (QMat.select a) = axis (a i) := by
  classical
  have h : (QMat.select a).adj * QMat.unitCol i = QMat.unitCol (a i) := by
    ext j _ : 1
    simp [QMat.mul_apply, QMat.unitCol_apply, QMat.select_apply, finsum_eq_sum_of_fintype,
      apply_ite star, eq_comm]
  rw [axis, axis, ← h, QMat.cov_mul, HMat.push_adj]

private theorem rise_cov (a : D ↪ C) {Y} (T : p.r.Tpl C Y)
    (Z : HMat D) (ω : p.r.Ω.power C) :
    T.rk ((p.r.stage a Y).cov Z ω) =
      T.rise (base C + Z.pull (QMat.select a) + p.n.chord ω) :=
  congrArg T.rk (p.n.word_cov ..)

theorem score [s.Law] : p.r.Score p.n.ξ where
  measurable := p.n.measurable
  mem := p.n.square
  deriv {D C} _ _ a {Y} T i := by
    have h (t : ℝ) : (p.r.stage a Y).ρ (t • (QMat.unitCol i).cov) T =
        p.n.tone T.rise 1 (base C + t • axis (a i)) := by
      change (∫ ω, T.rk ((p.r.stage a Y).cov (t • axis i) ω) ∂(p.r.Ω.power C).μ) / 1 = _
      rw [div_one]
      unfold Air.tone
      apply integral_congr_ae
      filter_upwards with ω
      rw [rise_cov, HMat.smul_pull, pull_axis, Pi.one_apply, mul_one]
    have h' : (∫ ω, T.rk ((p.r.stage a Y).cov 0 ω) * p.n.ξ (ω (a i)) ∂(p.r.Ω.power C).μ)
        = p.n.tone T.rise (p.n.first (a i)) (base C) := by
      unfold Air.tone
      apply integral_congr_ae
      filter_upwards with ω
      rw [rise_cov, HMat.zero_pull, add_zero]
      rfl
    rw [funext h, h']
    exact p.n.deriv T.rise_lip (mem_region le_rfl) _
end Port
end Isle

namespace Term.steady
variable [s.Law] {Y : s.N.Ob}

theorem inf {U V : Term s (P C) Y} (hu : U.steady) (hv : V.steady) :
    (U ⊓ V).steady := by
  have aux {S T : HMat C} (hs : S ∈ region C) (ht : T ∈ region C) :
      (U ⊓ V).rk (X S) = (U ⊓ V).rk (X (S+T)) := by
    have he : X S ≤ X (S+T) := by
      rw [X_add]; exact le_add_of_nonneg_right (HMat.push_nonneg (region_pd ht).nonneg _)
    have hst : S+T ∈ region C := Pins.Legal.mono hs he
    refine le_antisymm ?_ ((U ⊓ V).antitoneOn_rk hs hst he)
    apply le_of_add_le_add_right (a := (U ⊔ V).rk (X S))
    rw [rk_val hs, hu hs hst, hv hs hst, ← rk_val hst]
    exact add_le_add le_rfl ((U ⊔ V).antitoneOn_rk hs hst he)
  intro S T hs ht
  rw [aux hs ht, aux ht hs, add_comm S T]

theorem finset_inf {I : Type*} {f : I → Term s (P C) Y} (h : ∀ i, (f i).steady) (t : Finset I) :
    (t.inf f).steady := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro S T hs ht
    rw [Finset.inf_empty, rk_top hs, rk_top ht]
  | insert i _ _ ih =>
    rw [Finset.inf_insert]
    exact inf (h i) ih

theorem cyl (p : Port s) {U : p.r.Tpl C Y} (hu : U.steady) (i : C ↪ D) :
    (p.r.cyl i U).steady := by
  have hr {S} (hs : S ∈ region D) : S.select i ∈ region C := by
    change (P C).Legal _
    rw [← X_select]
    exact Pins.Legal.select hs _
  intro S T hs ht
  have hf := p.r.geo.free_repeatEmb i
  rwₒ [Root.cyl, rk_map_of_mono hs, rk_map_of_mono ht, rk_amp hs, rk_amp ht,
    rk_lift hs hf, rk_lift ht hf]
  rw [X_select, X_select, hu (hr hs) (hr ht)]

theorem high (p : Port s) {T : p.r.Tpl Bool 1} (ht : T.steady) (I : Type) [Fintype I] :
    (p.r.high T I).steady :=
  finset_inf (fun _ => cyl p ht _) Finset.univ

end Term.steady

namespace Isle.Port
variable (p : Port s)

/-- Upper/lower templates and variation driver. -/
def tip (T : p.r.Tpl C 1) (η : ℝ) : p.r.Tip C :=
  ⟨T.erode η, T, p.n.helm T η⟩

theorem tone_layer (T : p.r.Tpl C 1) (η : ℝ) (w : p.n.Ω.power C → ℝ) :
    p.n.tone (T.swell η) w (base C) =
      ∫ ω, p.r.layer T η ω * w ω ∂(p.r.Ω.power C).μ := by
  unfold Air.tone
  apply integral_congr_ae
  filter_upwards with ω
  have h : (p.r.all C).cov 0 ω = X (base C + p.n.chord ω) := by
    simpa only [add_zero] using p.n.point 0 ω
  rw [Root.layer, h]
  rfl

variable [s.Law] [s.FirstVar] [s.OfSky] [s.Calib]
  {T : p.r.Tpl C 1} {η : ℝ} (ht : T.steady) (hp : 0 < η) (hl : η ≤ 1)
include ht hp hl

theorem profile : (p.tip T η).Profile := p.n.profile ht hp hl

theorem helm_zero (i : C) :
    (p.n.helm T η 0).diagonal i =
      ∫ ω, p.r.layer T η ω * p.n.first i ω ∂(p.r.Ω.power C).μ := by
  rw [p.n.helm_diag ht hp hl (Geo.zero_mem_dom _), add_zero, tone_layer]

variable [s.EndpointLaw]

theorem reg : Hess.Reg (p.tip T η).mass :=
  (Kit.EndpointLaw.out (p.profile ht hp hl)).reg

theorem mixed (i j : C) :
    Hess.atZero (p.tip T η).mass (axis i) (axis j) =
      ∫ ω, p.r.layer T η ω * p.n.second i j ω ∂(p.r.Ω.power C).μ := by
  rw [← tone_layer, ← add_zero (base C)]
  apply (p.reg ht hp hl).atZero_eq_mixed
    (d := fun Z => p.n.tone (T.swell η) (p.n.second i j) (base C + Z))
  · have near : ∀ᶠ Z in 𝓝 0, Z ∈ (p.r.all C).dom :=
      (Geo.isOpen_dom _).mem_nhds (Geo.zero_mem_dom _)
    have he : (fun Z => fderiv ℝ (p.tip T η).mass Z (axis j)) =ᶠ[𝓝 0]
        fun Z => p.n.tone (T.swell η) (p.n.first j) (base C + Z) := by
      filter_upwards [near, (Kit.EndpointLaw.out (p.profile ht hp hl)).grad] with Z hz hd
      exact (hd _).trans ((dot_axis _ j).trans (p.n.helm_diag ht hp hl hz j))
    filter_upwards [near, he.eventually_nhds] with Z hz he'
    refine HasLineDerivAt.congr_of_eventuallyEq ?_ he'
    unfold HasLineDerivAt
    simp only [← add_assoc]
    exact p.n.deriv₂ (T.swell_lip η) ((p.n.dom p.Cf _).mp hz) i j
  · have hb : region C ∈ 𝓝 (base C + 0) :=
      isOpen_region.mem_nhds (by rw [add_zero]; exact mem_region le_rfl)
    exact ((p.n.tone_lip (T.swell_lip η) (p.n.int_second i j)).continuousOn.continuousAt hb).comp
      (continuousAt_const.add continuousAt_id)

end Isle.Port
end OAI.NumberTheory.BSD.RADCOM.C10
