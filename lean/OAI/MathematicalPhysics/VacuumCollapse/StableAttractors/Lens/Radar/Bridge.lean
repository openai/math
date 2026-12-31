module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Torsion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Solve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Wash
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Weigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe.CalcProbeProd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Witness and initial smoothing

Proof of the criterion, modulo construction
of the coefficient table (`Table`, `ChartMatch`) and matched correction
(`Bridgeable`). We bridge two formulations: witness in axis coordinates
vs acceptance game in radar coordinates. See `no_witness`.

Transfer a hypothetical witness to radar variables; this gives a game.
Start it using a simple smoothing procedure. Conclude by underspill over
the smoothing scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section

open scoped Est Price

open ER
open Corner (rad)
open Robust (D Z Weak pair RP Witness)
open MeasureTheory Topology Filter
open scoped Accelerate FastAdditive Fly Weigh NNReal ENNReal

variable {K : Scale}
local notation "k" => (K.val)
local notation "ε" => (a K.val)

section
open scoped VPrice

/-! ## Initial smoothing for the game

Smooth the initial detected source by discarding the part at radius
`≤ 5h`, then washing (`seedling`). The change is weakly small and
thus acceptable. So if the witness detects a source, it detects a
seedling. This will lead to contradiction. -/

def mask (h : ℝ) (f : TenF) (x : Pt) := iris (5*h) x • f x

def seedling (h : ℝ) (f : TenF) : TenF := spray .full h kernel (mask h f)

lemma mask_cpt {f : TenF} (hf : Cpt f) (h : ℝ) : Cpt (mask h f) :=
  ((Test.of_cpt hf).smul (iris_smooth _)).toCpt

lemma seedling_test {f : TenF} {τ : ScalF} (hf : Test τ f)
    {M} (hc : ClockOK M τ) {h : ℝ} (hh : 0 < h) :
    Test τ (seedling h f) :=
  Test.spray .full h kernel (hf.smul (iris_smooth _)) hc hh.le

lemma seedling_zero (f : TenF) {h : ℝ} (hh : 0 < h) (x : Pt) (hx : rad x ≤ h) :
    seedling h f x = 0 := by
  apply spray_zero
  intro y hy
  rw [mask, iris_zero (by positivity), zero_smul]
  vprice only [hx, hh, (send_bounds hy .full).1, rad_lip (x - h • send .full y) x]

variable {f : ℋ TenF} {h : ℋ ℝ}

def Span (K : Scale) (h : ℋ ℝ) : Prop := Ev (K.val⁻¹ ≤ h ∧ h ≤ 1)

lemma Span.pos (s : Span K h) : Ev (0 < h) :=
  s.mono fun hs => (inv_pos.mpr K.pos).trans_le hs.1

lemma dom_iris (K : Scale) (h : ℋ ℝ) (x : ℋ Pt) : K.g.Dom (iris h x) 1 :=
  .of_le (Ev.all (by intro; rw [abs_one]; exact iris_bound ..))

/-- Masked field pays the larger of ρ and h. Like `DB`, with
an improvement in the core, to absorb shifts by O(h). -/
lemma mask_size (hf : DB K f 1) (s : Span K h) :
    Size K (mask h f) (fun x => 1 / (rho k x + h) ^ 2) := by
  filter_upwards [hf] with z hz
  by_cases h₀ : Ev (rad z.x ≤ 5*h)
  · refine Gauge.Dom.congr .zero ?_
    evt [s.pos, h₀] with p h₀
    rw [mask, iris_zero (by positivity) h₀, zero_smul]
  have e : Ev (h ≤ rho k z.x) := by
    evt [Ev.not_iff.mpr h₀, s] with h₁ s
    unfold rho
    price only [h₁, s, K.pos]
  exact ((dom_iris K (5*h) _).smul hz).trans (by weigh [s.pos, e])

lemma DB.seedling (hf : DB K f 1) (hc : Ev (Cpt f)) (s : Span K h) :
    DB K (seedling h f) 1 := by
  refine size_spray kernel .full h
    (hc.mono fun hc => smooth_cpt (mask_cpt hc h)) (d_cont K _) ?_
  intro y hy
  filter_upwards [(mask_size hf s).translate (h • send .full y)] with z hz
  apply hz.trans
  weigh! [rho_shift K z.x (h • send .full y), dom_send (K := K) hy .full h, s.pos]

lemma mask_error (hf : DB K f 1) (s : Span K h) :
    Weak K (f - mask h f) h := by
  apply Size.weak
  filter_upwards [hf] with z hz
  by_cases h₀ : Ev (6*h ≤ rad z.x)
  · refine Gauge.Dom.congr .zero ?_
    evt [s.pos, h₀] with p h₀
    rw [Pi.sub_apply, mask, iris_one (by positivity) (by price only [h₀, p]), one_smul, sub_self]
  have e : Ev (rho k z.x ≤ 7*h) := by
    evt [Ev.not_iff.mpr h₀, s] with h₁ s
    unfold rho
    price only [h₁, s]
  simp only [Pi.sub_apply, mask]
  est [dom_iris K (5*h) z.x]
  weigh [e, rhoP K z.x]

/-- The change is weakly O(h). For the second stage of smoothing,
transfer the wash onto the tester. This pays a derivative on the
tester and gains h, allowing for change in weight on this scale.
The extra cost if h dominates ρ is absorbed by `mask_size`. -/
lemma seedling_error (hf : DB K f 1) (hc : Ev (Cpt f)) (s : Span K h) :
    Weak K (f - seedling h f) h := by
  intro v hv
  let b : ℋ ℝ := Z k v
  have dz : Size K (v - spray .full (-h) kernel v)
      (fun x => -h * (b * (rho k x + h) / rho k x ^ 2)) := by
    apply size_wash_error .full (-h) (hv.mono fun h => smooth_cpt h)
      (w := fun x => b * (rho k x + h) / rho k x ^ 2)
    · evt []
      exact (continuous_const.mul ((rho_cont _).add continuous_const)).div
        ((rho_cont _).pow _) (fun _ => pow_ne_zero _ (rho_pos K.pos _).ne')
    intro y hy
    have hg : XB K (grad4 v) b := (ZB.budget hv).grad
    filter_upwards [hg.translate y] with z hz
    apply hz.trans
    weigh! [rho_shift K z.x y, hy, s.pos]
  have dp : K.g.Dom (pair (mask h f) (v - spray .full (-h) kernel v)) (h * b) := by
    apply cell_pair
    filter_upwards [mask_size hf s, dz] with z h₁ h₂
    est
    weigh [s.pos, rhoP K z.x]
  apply ((mask_error hf s v hv).add dp).congr
  evt [hc, hv]
  have hm := mask_cpt hc h
  rw [seedling, pair_sub hc hm hv, pair_sub hc (spray_cpt .full h kernel hm) hv,
    pair_wash hm hv, pair_sub_right hm hv (spray_cpt _ _ kernel hv)]
  abel

/-- Pointwise symbol estimate at sub-power h. Use ordinary L²
and take all derivatives on the kernel. -/
lemma seedling_slow (hf : DB K f 1) (hc : Ev (Cpt f)) (s : Span K h) (hs : K.g.Dom h⁻¹ 1)
    (x : ℋ Pt) : K.g.Sym ⊤ (seedling h f) x (fun _ => 1) 1 := by
  have hm : Ev (Cpt (mask h f)) := hc.mono fun hc => mask_cpt hc h
  have dn : K.g.Dom (n2 (mask h f)) 1 := by
    apply Gauge.LTwo.norm2
    filter_upwards [(mask_size hf s).probe] with z hz
    weigh [hz, hs, radial K z.x, s.pos]
  refine ⟨UCAt.of_ev (hm.mono fun hm => smooth_cpt (spray_cpt _ _ kernel hm) x), ?_⟩
  intro w _ _
  simp only [List.map_const', List.prod_replicate, one_pow, one_mul]
  have db : K.g.Dom (spray .full h (kernel.diffs w) (mask h f) x) 1 := by
    have e : Ev (‖spray .full h (kernel.diffs w) (mask h f) x‖ ≤
        n2 (kernel.diffs w) * (h⁻¹ ^ 2 * n2 (mask h f))) := by
      evt [hm, s.pos] with hm p
      exact spray_bound p.ne' (kernel.diffs w) hm x
    weigh [e, hs, dn]
  have dw := hs.pow w.length
  have de := dw.smul db
  simp only [one_pow, one_mul] at de
  refine de.congr ?_
  evt [hm, s.pos] with hm p
  exact (congrFun (pds_spray .full kernel p.ne' (smooth_cpt hm) w
    (fun _ _ => Or.inl rfl)) x).symm

end

/-! ## Coordinate comparison

Both directions (`Offset`). Lipschitz ⇒ volume comparison by
Hausdorff measure ⇒ probes, then energy. -/

namespace Offset

variable {S : Pt → Pt} (h : Offset S)
include h

lemma volume_map : volume.map S ≤ (16 : ℝ≥0∞) • volume := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply h.lipschitz.continuous.measurable hs, Measure.smul_apply, smul_eq_mul]
  have hv : (μH[(4 : ℝ)] : Measure Pt) = volume := by
    simpa using (hausdorffMeasure_pi_real (ι := Fin 4))
  rw [← hv]
  have ht := h.antilipschitz.hausdorffMeasure_preimage_le (d := 4) (by norm_num) s
  norm_num at ht
  exact ht

end Offset

namespace Chart.OK
variable {c : Chart} (o : c.OK)
include o

lemma interval (x : Pt) : 1/2 ≤ c.factor x ∧ c.factor x ≤ 2 := by
  price only [o.bound x]

lemma ne (x) : c.factor x ≠ 0 := ((show (0 : ℝ) < 1/2 by norm_num).trans_le (o.interval x).1).ne'

end Chart.OK

variable {S : ℋ (Pt → Pt)}

lemma offset_probe (ho : Ev (Offset S)) :
    Tendsto (fun z : LProbe Pt => ⟨S z.x, z.b⟩) (lProbe volume) (lProbe (α := Pt) volume) :=
  LProbe.tendsto_map (c := 16) (by norm_num)
    (ho.mono fun ho => ⟨ho.lipschitz.continuous.measurable, ho.volume_map⟩)

section
variable {E : Type} [NormedAddCommGroup E] {f : ℋ (Pt → E)} {w : ℋ ScalF} {r : ℋ ℝ}

lemma Size.offset (h : Size K f w) (ho : Ev (Offset S)) :
    Size K (f ∘ S) (w ∘ S) := by
  rw [Size, cell, eventually_map]
  filter_upwards [(offset_probe ho).eventually h.probe] with z hz
  dsimp only [Function.comp_apply] at hz ⊢
  exact hz.trans (by weigh [offset_rho K ho z.x])

lemma DB.offset (h : DB K f r) (ho : Ev (Offset S)) :
    DB K (f ∘ S) r :=
  (Size.offset h ho).mono fun x => by simp only [Function.comp_apply]; weigh [offset_rho K ho x]

lemma XB.offset (h : XB K f r) (ho : Ev (Offset S)) :
    XB K (f ∘ S) r :=
  (Size.offset h ho).mono fun x => by simp only [Function.comp_apply]; weigh [offset_rho K ho x]

lemma offset_pd {G : Gauge} (ho : Ev (Offset S)) (x : ℋ Pt) (i : Fin 4) :
    G.Dom (pd i S x) 1 := by
  have h : Ev (‖pd i S x‖ ≤ 2 * ‖axis Pt i‖) := by
    evt [ho]
    have hd : ‖fderiv ℝ S x‖ ≤ ((2 : ℝ≥0) : ℝ) :=
      norm_fderiv_le_of_lipschitz ℝ ho.lipschitz
    rw [NNReal.coe_ofNat] at hd
    exact (ContinuousLinearMap.le_opNorm ..).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  weigh [h]

lemma ZB.offset [NormedSpace ℝ E] (h : ZB K f r) (hf : Ev (Smooth f))
    (ho : Ev (Offset S)) (hs : Ev (Smooth S)) :
    ZB K (f ∘ S) r where
  val := h.val.offset ho
  grad := by
    filter_upwards [h.grad.offset ho] with z hz
    simp only [Function.comp_apply] at hz
    refine .pi fun i => ?_
    apply reshape
    · evt [hf, hs]
      exact pd_comp (f := S) (g := f) i ((hf _).diff le_top) ((hs z.x).diff le_top)
    simp only [Axes.coord_pi]
    est [offset_pd (G := K.g) ho z.x i]
    weigh

end

/-! ## Transporting fields -/

lemma rp_strict {t : ℝ} {u : TenF} (hc : Continuous u)
    (hu : ∀ x, x 0 < t → u x = 0) : RP t u := by
  have e : Set.EqOn u (fun _ => 0) (Function.eval 0 ⁻¹' Set.Iio t) := fun _ => hu _
  intro x hx
  apply e.closure hc continuous_const
  apply (isOpenMap_eval _).preimage_closure_subset_closure_preimage
  rw [closure_Iio]
  exact hx

namespace Chart

/-- Source in old coordinates, undoing the normalization. -/
def old (c : Chart) (f : TenF) (x : Pt) :=
  (c.factor x)⁻¹ • f (c.go x)

/-- Source in radar coordinates. -/
def here (c : Chart) (f : TenF) (x : Pt) :=
  c.factor (c.go.symm x) • f (c.go.symm x)

lemma old_add (c : Chart) (f g : TenF) : c.old (f + g) = c.old f + c.old g :=
  funext fun _ => smul_add ..

lemma old_sub (c : Chart) (f g : TenF) : c.old (f - g) = c.old f - c.old g :=
  funext fun _ => smul_sub ..

namespace OK

variable {c : Chart} (o : c.OK)
include o

lemma old_here (f : TenF) : c.old (c.here f) = f := by
  funext x
  rw [old, here, c.go.symm_apply_apply, inv_smul_smul₀ (o.ne x)]

lemma carried {u : TenF} (hu : Cpt u) : Cpt (u ∘ c.go) :=
  ⟨hu.smooth.comp o.go.contDiff, hu.supp.comp_homeomorph _⟩

lemma compact {u : TenF} (hu : Cpt u) : Cpt (c.old u) :=
  ((Test.of_cpt (o.carried hu)).smul (smooth_of (o.factor.contDiff.inv o.ne))).toCpt

variable {M : ℝ} {B : Plate} {t : ℝ}
    (hb : PlateOK M B) (ht : ∀ x, B.tau (c.go x) = x 0 - t)
include ht

lemma past {u : TenF} (hu : Test B.tau u) : RP t (u ∘ c.go) :=
  rp_strict (o.carried hu.toCpt).smooth.continuous fun x hx =>
    hu.van (by rw [ht]; exact sub_neg.mpr hx)

lemma old_past {u : TenF} (hu : Test B.tau u) : RP t (c.old u) := by
  intro x hx
  have h := o.past ht hu x hx
  rw [Function.comp_apply] at h
  rw [old, h, smul_zero]

include hb in
lemma test {u : TenF} (hu : Cpt u) (hp : RP t u) : Test B.tau (c.here u) := by
  refine Test.make ?_ hb.clock.continuous ?_
  · exact ⟨(o.factor.contDiff.smul hu.smooth).comp o.old.contDiff,
      (hu.supp.comp_homeomorph c.go.symm).smul_left (f := c.factor ∘ c.go.symm)⟩
  · intro x hx
    have h := ht (c.go.symm x)
    rw [c.go.apply_symm_apply] at h
    rw [here, hp _ (by price! only [hx, h]), smul_zero]

end OK
end Chart

variable {c : ℋ Chart} {f : ℋ TenF} {r : ℋ ℝ}

lemma c_interval (ok : Ev c.OK) (x : ℋ Pt) :
    Ev (1/2 ≤ c.factor x ∧ c.factor x ≤ 2) := ok.mono (·.interval x)

lemma DB.old (h : DB K f r) (ok : Ev c.OK) :
    DB K (c.old f) r := by
  have ho : Ev (Offset c.go) := ok.mono (·.offset)
  filter_upwards [h.offset ho] with z hz
  exact (Gauge.Dom.refl.smul hz).trans (by weigh [c_interval ok z.x])

lemma DB.here (h : DB K f r) (ok : Ev c.OK) :
    DB K (c.here f) r := by
  have ho : Ev (Offset c.go.symm) := ok.mono (·.offset_old)
  filter_upwards [h.offset ho] with z hz
  exact (Gauge.Dom.refl.smul hz).trans (by weigh [c_interval ok (c.go.symm z.x)])

/-! ## Game induced by a witness -/

variable {M lead : ℝ} {B : ℋ Plate} {P : ℋ (TenF → TenF)} {lens : Set Pt}
    {φ : ℋ (TenF →ₗ[ℝ] ℝ)}

/-- Acceptance is smallness against the witness (on transforming the
source back to axis coordinates). -/
theorem witness_game (t : Table K M B)
    (ch : ChartMatch K M B P lead lens c) (w : Witness K P lead lens φ)
    {d : ℋ ℝ} (sd : Saving K d) :
    Game K M B d (fun g => K.g.Dom (φ (c.old g)) d) where
  table := t
  saving := sd
  add hf hg := by
    simp only [Chart.old_add, map_add]
    exact hf.add hg
  sub hf hg := by
    simp only [Chart.old_sub, map_sub]
    exact hf.sub hg
  half {f} hf := by
    simp only [Chart.old_add, map_add] at hf
    simp only [← two_mul] at hf
    weigh [hf]
  near hf he := hf.congr (by
    evt [he, ch.zone, w.localize] with he hz hw
    apply hw
    intro x hx
    rw [Chart.old, Chart.old, he (hz hx)])
  discard {f} ht hd := by
    have hc := compact ht
    have h : Ev (|φ (c.old f)| ≤ D k (c.old f)) := by
      evt [hc, ch.ok, w.bound] with hc o hw
      exact hw _ (o.compact hc).smooth.continuous (o.compact hc).supp
    weigh [h, (hd.old ch.ok).norm]
  wave {u} hu hz := by
    have hc : Ev (Cpt (u ∘ c.go)) := by
      evt [hu, ch.ok] with hu o; exact o.carried hu.toCpt
    have hp : Ev (RP lead (u ∘ c.go)) := by
      evt [hu, ch.ok, ch.time] with hu o ht; exact o.past ht hu
    have ho : Ev (Offset c.go) := ch.ok.mono (·.offset)
    have hz' := hz.offset (regular hu) ho (ch.ok.mono (·.go))
    have h := w.wave _ hc hp (by weigh! [hz'.nH1])
    apply reshape
    · evt [hu, ch.ok, ch.eq, w.localize] with hu o he hw
      exact hw _ (P (u ∘ c.go)) (fun x hx => by
        rw [Chart.old, he u hu.toCpt x hx, inv_smul_smul₀ (o.ne x)])
    weigh! [h, sd]

/-- Tame even after transforming back. Near axis it vanishes; away,
all conormal costs are sub-power. -/
theorem seedling_old
    (ch : ChartMatch K M B P lead lens c)
    (hf : DB K f 1) (hc : Ev (Cpt f))
    {h : ℋ ℝ} (s : Span K h) (hs : K.g.Dom h⁻¹ 1) (x : ℋ Pt) :
    K.g.Sym ⊤ (c.old (seedling h f)) x (fun _ => 1) 1 := by
  by_cases hr : Ev (rad (c.go x) < h)
  · apply Gauge.Sym.zero.congr
    evt [s.pos, hr] with hp hr
    filter_upwards [c.go.continuous.continuousAt.eventually (near_rad_lt hr)] with y hy
    rw [Chart.old, seedling_zero f hp _ (le_of_lt hy), smul_zero]
  have hy : Ev (h ≤ rho k (c.go x)) := by
    evt [Ev.not_iff.mpr hr, s] with hr s
    unfold rho
    price only [hr, s, K.pos]
  have ho : Ev (Offset c.go) := ch.ok.mono (·.offset)
  have hd (i) : K.g.Dom (con k x i) 1 :=
    (con_to_inv K x i).trans (by weigh [hy, s.pos, hs, offset_rho K ho x])
  have hid : K.g.Drift ⊤ (fun y => y) x (fun _ => 1) 1 :=
    SymbolEst.drift_id (fun _ => by weigh)
  have hg : K.g.Drift ⊤ (fun y => c.go y) x (fun _ => 1) 1 := by
    simpa only [sub_add_cancel] using
      ((((ch.near x).of_ordinary.cost hd).mono (by weigh [radial K x])).drift.add hid)
  have ha := ((ch.factor x).of_ordinary.cost hd).inv
    (by weigh [c_interval ch.ok x]) (ch.ok.mono fun o => o.ne x)
  unfold Chart.old
  est [seedling_slow hf hc s hs (c.go x)] <;> weigh

/-- Slow down an internal choice of smoothing radius. Underspill
over x = d⁻¹. -/
theorem slow_choice (p : ℋ (ℝ → Prop))
    (hp : ∀ d : ℋ ℝ, Saving K d → Span K (d^4) → ¬ K.g.Dom (1 : ℋ ℝ) d → Ev (p (d^4))) :
    ∃ h : ℋ ℝ, Span K h ∧ Ev (p h) ∧ K.g.Dom h⁻¹ 1 := by
  obtain ⟨x, hd, hx⟩ := Gauge.Dom.underspill (G := K.g)
    (p := fun x =>
      ε ≤ x⁻¹^4 → (k⁻¹ ≤ x⁻¹^4 ∧ x⁻¹^4 ≤ 1) ∧ p (x⁻¹^4)) (by
        intro x big hx
        rw [Ev.imp_iff, Ev.and_iff]
        intro lo
        have sd : Saving K x⁻¹ := ⟨by weigh [hx], by weigh [big], lo⟩
        have s : Span K (x⁻¹^4) := Ev.and_iff.mpr ⟨by weigh [lo], by weigh [big]⟩
        exact ⟨s, hp _ sd s (by weigh [big])⟩)
  rw [Ev.and_iff, Ev.imp_iff, Ev.and_iff] at hx
  obtain ⟨s, p⟩ := hx.2 (by weigh [hd, hx.1])
  exact ⟨_, s, p, by weigh [hd]⟩

/-- The witness contradiction in radar coordinates. -/
public theorem no_witness (t : Table K M B) (ch : ChartMatch K M B P lead lens c)
    (hb : ∀ d : ℋ ℝ, Bridgeable K B d) :
    ¬Witness K P lead lens φ := by
  intro w
  obtain ⟨g₀, hc, hp, hd, ha⟩ := w.attest
  let f : ℋ TenF := c.here g₀
  have hf : Ev (Test B.tau f) := by
    evt [t.ok, ch.ok, ch.time, hc, hp] with ok o ht hc hp
    exact o.test ok ht hc hp
  have dg : DB K g₀ 1 := by
    apply DB.of_D hc
    have hnn : Ev (0 ≤ D k g₀) := Ev.all (by intro; exact Real.sqrt_nonneg _)
    weigh [hd, hnn]
  have df : DB K f 1 := dg.here ch.ok
  have af : Ev (1/2 ≤ φ (c.old f)) := by
    evt [ha, ch.ok] with ha o
    simpa only [f, o.old_here] using ha
  have st (h : ℋ ℝ) (s : Span K h) : Ev (Test B.tau (seedling h f)) := by
    evt [t.ok, s.pos, hf] with o hpos hf
    exact seedling_test hf o.clock hpos

  -- At any target small power we can accept the remainder source,
  -- so the smoothed field still pairs nontrivially.
  obtain ⟨h, s, ah, hi⟩ := slow_choice (K := K)
    (fun h => 1/4 ≤ φ (c.old (seedling h f))) (by
      intro d sd s he
      have hr := (witness_game t ch w sd).play (hb d) (test_sub hf (st _ s))
        (Size.sub df (df.seedling (compact hf) s)) (seedling_error df (compact hf) s)
      simp only [Chart.old_sub, map_sub] at hr
      have hd : Ev (|φ (c.old f) - φ (c.old (seedling (d^4) f))| < 1/4) := by weigh [hr, he]
      evt [hd, af]
      price only [hd, af])

  -- At sub-power smoothing radii the witness annihilates.
  have hn := w.tame (c.old (seedling h f))
    (by
      evt [st h s, ch.ok] with st o
      exact o.compact st.toCpt)
    (by
      evt [st h s, ch.ok, ch.time] with st o ht
      exact o.old_past ht st)
    (by
      intro l x
      have hj := (seedling_old ch df (compact hf) s hi x).bound l le_top
      simp only [List.map_const', List.prod_replicate, one_pow, mul_one] at hj
      weigh! [hj])
  have he : Ev (|φ (c.old (seedling h f))| < 1/4) := by weigh! [hn]
  exact (Ev.not_iff.mp (he.mono fun h => not_le_of_gt (abs_lt.mp h).2)) ah

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar
