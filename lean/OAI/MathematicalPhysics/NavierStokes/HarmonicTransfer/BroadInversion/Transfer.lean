module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.PhaseLiftedCharacteristic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PathsStep
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Ray.Window
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Bridge.JacobiAdjoint
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Constructing the Jacobi ray chart

Paths are available on the wake and spin (angular momentum) is
transported from the gate (Paper II A9.5–A10). We obtain the geometry
hypothesis from jet control at the gate. The key is `freeze`: time
variation is negligible in the skew directions, and we may use the path
delay rather than gate speed in the detuning coordinate.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.BroadInversion

open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol

variable [Scale]

namespace Ray

/-! ## A composition estimate for jets -/

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {Q : Set Y} {f : Y → 𝓡} {A : ℝ} {y : Y} {c : 𝓡}

/-- Pairs of test directions whose difference is even cheaper. -/
def pair (Q : Set Y) (c : 𝓡) :=
  {v : Y × Y | v.1 ∈ Q ∧ v.2 ∈ Q ∧ c • (v.1 - v.2) ∈ Q}

theorem pair_bound (hf : JetBound Q f y A) (hc : c ≠ 0)
    (vs : List (Y × Y)) (hv : ∀ v ∈ vs, v ∈ pair Q c) :
    ‖cds univ (vs.map Prod.fst) f y - cds univ (vs.map Prod.snd) f y‖ ≤ A / ‖c‖ := by
  induction vs using List.reverseRecOn generalizing f with
  | nil => simpa using div_nonneg hf.nonneg (norm_nonneg c)
  | append_singleton vs v ih =>
    obtain ⟨hv, hl⟩ := List.forall_mem_append.mp hv
    obtain ⟨-, hb, hd⟩ := hl v (by simp)
    simp only [List.map_append, List.map_singleton]
    rw [← sub_add_cancel v.1 v.2, hf.reg.cdr.cds_add_dir, add_sub_assoc]
    simp only [cds_append, cds_singleton]
    refine um_add ((hf.dirDerivWithin_of_smul_mem hc hd).bound _ ?_) (ih (hf.cd hb) hv)
    intro _ ha
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
    exact (hv _ ha').1

theorem pair_jet (hf : JetBound Q f y A) (hc : c ≠ 0) :
    JetBound (pair Q c) (fun p : Y × Y => f p.1 - f p.2) (y, y) (A / ‖c‖) := by
  have h₁ : RegularAt (fun p : Y × Y => f p.1) (y, y) := hf.reg.comp RegularAt.id.fst
  have h₂ : RegularAt (fun p : Y × Y => f p.2) (y, y) := hf.reg.comp RegularAt.id.snd
  refine ⟨h₁.sub h₂, fun vs hv => ?_⟩
  have e₁ := CDR.cds_comp_clm (.fst ..) (x := (y, y)) hf.reg.cdr vs
  have e₂ := CDR.cds_comp_clm (.snd ..) (x := (y, y)) hf.reg.cdr vs
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at e₁ e₂
  rw [h₁.cdr.cds_sub h₂.cdr, e₁, e₂]
  exact pair_bound hf hc vs hv

/-- Composition comparison when the two maps have the same value
at the center, but one pays a small error in higher jets. -/
theorem change_map [ModelVectorSpace Y Y₀] {P : Set X} {x : X} {u v : X → Y}
    (hu : PositiveOrderJetBound P u x Q) (hv : PositiveOrderJetBound P v x Q)
    (hd : PositiveOrderJetBound P (fun z => c • (u z - v z)) x Q) (hc : c ≠ 0) (he : u x = v x)
    (hf : JetBound Q f (u x) A) :
    JetBound P (fun z => f (u z) - f (v z)) x (A / ‖c‖) := by
  have h : PositiveOrderJetBound P (fun z => (u z, v z)) x (pair Q c) := by
    refine ⟨hu.reg.prod hv.reg, fun vs hw hn => ?_⟩
    have h := hd.maps vs hw hn
    rw [(hu.reg.sub hv.reg).cdr.cds_const_smul, hu.reg.cdr.cds_sub hv.reg.cdr] at h
    rw [hu.reg.cdr.cds_prod hv.reg.cdr]
    exact ⟨hu.maps vs hw hn, hv.maps vs hw hn, h⟩
  refine JetBound.comp (g := fun p => f p.1 - f p.2) ?_ h
  rw [← he]
  exact pair_jet hf hc

end Ray

namespace Paths

open Ray

/-! ## Jets of the gate map -/

variable {i : Bank} {s m : Qpkt} {x : Jac.Base} {h : Paths} {p : Pt} {u : 𝓡}

structure Center (i : Bank) (p : Pt) (u : 𝓡) : Prop where
  base : u = 1 ∨ u = 1 / 2
  spin : i = .spin → u = 1
  gap : ‖p.q⁻¹ - u‖ ≤ slack / ‖B‖

theorem Center.norm (hc : Center i p u) : ‖u‖ = 1 := by
  rcases hc.base with rfl | rfl <;> tfast

namespace OK

theorem center (hk : h.OK i x s m) (hp : p ∈ domain) (hm : lift m p ≠ 0) :
    ∃ u, Center i p u := by
  have h := hk.band p hp hm
  have hq := norm_of_mem_qBand hp.2.2.1
  have e : p.q ≠ 0 := qBand.ne hp.2.2.1
  unfold ElasticDrive.majorant at h
  split at h
  next hg =>
    refine ⟨1, .inl rfl, fun _ => rfl, ?_⟩
    rw [← inv_one, inv_sub_inv e one_ne_zero, norm_div, norm_sub_rev]
    trop [hg, hq]
  split at h
  next hg =>
    obtain ⟨hg, rfl⟩ := hg
    refine ⟨1 / 2, .inr rfl, by simp, ?_⟩
    rw [one_div, inv_sub_inv e two_ne_zero, norm_div, norm_sub_rev]
    trop [hg, hq]
  exact (h rfl).elim

/-- Bounds also suitable for macro scales. -/
theorem frame (hp : p ∈ domain) :
    Axes (Bridge.cap p) p (‖emissionTimescale‖ / slack) (‖emissionTimescale‖ / slack)
      slack⁻¹ ‖B‖⁻¹ slack⁻¹ (‖emissionTimescale‖ / slack) := by
  have hz : Bridge.zWidth p.z ≤ ‖emissionTimescale‖ := min_le_right ..
  have h := div_le_div_of_nonneg_right hz (show 0 ≤ slack by tfast)
  refine axes (Bridge.zero_cap hp) ?_ _
  rintro v ⟨t, z, y, q, f, d⟩
  exact ⟨t.trans h, z.trans h, y, q, f,
    d.trans (by trop [width_le hp.2.2.2.2.2, width_pos p.d])⟩

variable {v : Pt → 𝓡}

/-- Accuracy as a jet on the bridge cap. -/
abbrev Close (f g : Pt → 𝓡) (p : Pt) :=
  JetBound (Bridge.cap p) (fun p => f p - g p) p accuracy

/-- Good approximation of reciprocal speed. -/
abbrev Sharp (v : Pt → 𝓡) (p : Pt) := Close v (fun p => p.q⁻¹) p

theorem Sharp.osc (hv : Sharp v p) (hp : p ∈ domain) :
    CJetOffset (Bridge.cap p) v p ‖B‖⁻¹ :=
  reciprocal_offset hp (frame hp).q (hv.mono (by tfast)) (by tfast)

theorem Sharp.bias (hv : Sharp v p) (hp : p ∈ domain) (hc : Center i p u) :
    JetBound (Bridge.cap p) (fun p => v p - u) p (slack / ‖B‖) := by
  refine (((hv.osc hp).sub_const _).mono (by tfast)).cjet ?_
  rw [← sub_add_sub_cancel (v p) p.q⁻¹]
  trop [hc.gap, hv.norm]

theorem clock (hp : p ∈ domain) (hv : Sharp v p) {d : Pt → 𝓡}
    (hd : CJetOffset (Bridge.cap p) d p (‖emissionTimescale‖ / slack))
      (h : ‖d p‖ ≤ ‖emissionTimescale‖) :
    CJetOffset (Bridge.cap p) (fun p => p.t - d p * v p) p (‖emissionTimescale‖ / slack) := by
  have hb : ‖v p‖ ≤ 1 := by trop [hv.norm, norm_of_mem_qBand hp.2.2.1]
  exact ((frame hp).t.sub (hd.mul (hv.osc hp))).mono (by trop [hb, h])

theorem dist_le (hp : p ∈ domain) (hd : distance p < dMax) : ‖distance p‖ ≤ ‖emissionTimescale‖ :=
  (norm_mono (sub_nonneg.mpr hp.2.2.2.1.le) hd.le).trans_eq norm_dMax

theorem skew_cap (hp : p ∈ domain) (u) : skew u p.d ⊆ Bridge.cap p :=
  fun _ hv => Bridge.ray_cap_sub hp hv.1

open ContinuousLinearMap in
theorem skew_shift (u : 𝓡) (p : Pt) :
    CJetOffset (skew u p.d) (fun p : Pt => p.t - u * p.z) p
      (width p.d / (‖B‖ * slack)) := by
  let π : Pt →L[𝓡] 𝓡 × 𝓡 :=
    (fst ..).comp ((fst ..).comp ((fst ..).comp (fst ..)))
  have pos : 0 ≤ width p.d / (‖B‖ * slack) := by trop [width_pos p.d]
  exact .ofMap (.of_clm ((fst ..).comp π - u • (snd ..).comp π)
    (norm_zero.trans_le pos) (fun _ hv => hv.2)) pos

/-- Gate time is essentially frozen on the skew directions. -/
theorem gate_skew (hk : h.OK i x s m) (hp : p ∈ domain) (hd : distance p < dMax)
    (hc : Center i p u) :
    CJetOffset (skew u p.d) (fun p => (h.gate p).t) p (‖emissionTimescale‖ * Real.exp (-0.1)) := by
  have hdj : JetBound (Bridge.cap p) distance p ‖emissionTimescale‖ :=
    (((frame hp).z.sub_const _).mono (by tfast)).cjet (dist_le hp hd)
  have ht : Sharp h.sectionTau p := hk.jetGateTime p hp hd
  have hb := (hdj.mul (ht.bias hp hc)).mono_set (skew_cap hp u)
  refine ((((skew_shift u p).add_const (u * (Bs / 2))).sub hb.toOffset).mono
    (by trop [width_le hp.2.2.2.2.2, width_pos p.d])).congr ?_
  filter_upwards with v
  change v.t - distance v * _ = _
  rw [mul_sub, sub_add, ← mul_sub, mul_comm u (v.z - _), sub_sub_sub_cancel_right]

/-! ## Comparing detuning coordinates -/

structure UnitAt (f : Pt → 𝓡) (p : Pt) : Prop where
  jet : JetBound (Bridge.cap p) f p 1
  norm : ‖f p‖ = 1

theorem unit_q (hp : p ∈ domain) : UnitAt Pt.q p :=
  have h := norm_of_mem_qBand hp.2.2.1
  ⟨((frame hp).q.mono (by tfast)).cjet h.le, h⟩

variable {f g : Pt → 𝓡}

theorem UnitAt.ne (hf : UnitAt f p) : f p ≠ 0 :=
  norm_ne_zero_iff.mp (hf.norm.symm ▸ one_ne_zero)

theorem UnitAt.near (hf : UnitAt f p) (h : Close g f p) : UnitAt g p :=
  ⟨by simpa only [sub_add_cancel] using ((h.add hf.jet).mono (by tfast)),
    by trop [h.norm, hf.norm]⟩

theorem UnitAt.inv (hf : UnitAt f p) : UnitAt (fun p => (f p)⁻¹) p :=
  ⟨hf.jet.inv_unit hf.norm, by rw [norm_inv, hf.norm, inv_one]⟩

theorem UnitAt.inv_close (hf : UnitAt f p) (h : Close g f p) :
    Close (fun p => (g p)⁻¹) (fun p => (f p)⁻¹) p := by
  have hg := hf.near h
  refine (((hg.inv.jet.mul h.neg).mul hf.inv.jet).mono (by tfast)).congr ?_
  filter_upwards [hf.jet.reg.diff.continuousAt.eventually_ne hf.ne,
    hg.jet.reg.diff.continuousAt.eventually_ne hg.ne] with v hf hg
  rw [neg_sub, inv_sub_inv' hg hf]

/-- Model for the gate given a base point `p`. Freeze the time and
compute the gate speed through differences in the path delay rate. -/
def modelQ (h : Paths) (p v : Pt) :=
  ((h.gate p).q⁻¹ + (h.tau v - h.tau p))⁻¹

def model (h : Paths) (p v : Pt) : Exit :=
  ((((h.gate p).t, v.y), modelQ h p v), v.φ)

theorem model_q (hk : h.OK i x s m) (hp : p ∈ domain) (hd : distance p < dMax) :
    Close (modelQ h p) Pt.q p := by
  let f v := (h.gate p).q⁻¹ + (h.tau v - h.tau p)
  have hq := unit_q hp
  have hc := (hq.inv_close (hk.jetGateQ p hp hd)).norm
  have hm : Close f (fun v => v.q⁻¹) p := by
    refine (((JetBound.const _).mono hc).add_same (hk.jetTau p hp).toOffset.offset).congr ?_
    filter_upwards with v
    dsimp only [f]
    abel
  change Close (fun v => (f v)⁻¹) _ _
  simpa only [inv_inv] using hq.inv.inv_close hm

theorem into {P : Set Pt} {t y q φ : Pt → 𝓡}
    (ht : CJetOffset P t p ‖sig‖⁻¹) (hy : CJetOffset P y p 1)
    (hq : CJetOffset P q p ‖B‖⁻¹) (hf : CJetOffset P φ p 1) :
    PositiveOrderJetBound P (fun p => (((t p, y p), q p), φ p)) p exitCap :=
  (((ht.toMap.prod hy.toMap).prod hq.toMap).prod hf.toMap)

theorem enter (hp : p ∈ domain) {t q : Pt → 𝓡}
    (ht : CJetOffset (Bridge.cap p) t p ‖sig‖⁻¹) (hq : Close q Pt.q p) :
    PositiveOrderJetBound (Bridge.cap p) (fun v => (((t v, v.y), q v), v.φ)) p exitCap := by
  have a := frame hp
  refine into ht (a.y.mono (by tfast)) ?_ (a.φ.mono (by tfast))
  simpa only [sub_add_cancel] using ((hq.toOffset.add a.q).mono (by tfast))

theorem gate_map (hk : h.OK i x s m) (hp : p ∈ domain) (hd : distance p < dMax) :
    PositiveOrderJetBound (Bridge.cap p) h.gate p exitCap :=
  enter hp ((clock hp (hk.jetGateTime p hp hd)
    ((frame hp).z.sub_const (Bs / 2)) (dist_le hp hd)).mono (by tfast)) (hk.jetGateQ p hp hd)

/-- Replacing the gate by the model in a composition. Even measured
against exit scales on time and speed, this change is tiny on the skew
directions. -/
theorem freeze (hk : h.OK i x s m) (hp : p ∈ domain) (hd : distance p < dMax)
    (hc : Center i p u) {f : Exit → 𝓡} {A} (hf : JetBound exitCap f (h.gate p) A) :
    JetBound (skew u p.d) (fun v => f (h.gate v) - f (model h p v)) p (A / Real.exp 0.01) := by
  have hs := skew_cap hp u
  have hq := hk.model_q hp hd
  have hm : PositiveOrderJetBound (Bridge.cap p) (model h p) p exitCap :=
    enter hp ((CJetOffset.const _).mono (by tfast)) hq
  have he : h.gate p = model h p p := by
    simp only [model, modelQ, sub_self, add_zero, inv_inv]
    rfl
  have hspeed : Close (fun v => (h.gate v).q) (modelQ h p) p := by
    unfold Close
    simpa only [sub_sub_sub_cancel_right] using (hk.jetGateQ p hp hd).sub_same hq
  rw [← norm_cpowN]
  refine change_map ((hk.gate_map hp hd).mono_set hs) (hm.mono_set hs)
    ?_ (cpowN_pos _).ne' he hf
  let c := cpowN 0.01
  have z (k : Pt → 𝓡) : CJetOffset (skew u p.d) (fun v => c * (k v - k v)) p 1 := by
    simpa using (CJetOffset.const_unit (P := skew u p.d) (x := p) (0 : 𝓡))
  exact into ((((hk.gate_skew hp hd hc).sub_const (h.gate p).t).const_mul c).mono (by tfast))
    (z Pt.y) (((hspeed.toOffset.mono_set hs).const_mul c).mono (by tfast)) (z Pt.φ)

end OK

/-! ## The chart -/

open Classical in
/-- Selected exit scale. Independent of lag because the gate data are. -/
def weight (i : Bank) (s : Qpkt) (h : Paths) (p : Pt) :=
  if hx : h.Hit p ∧ Exits i (Spin.exit s) (h.gate p) then hx.2.choose else ‖sig‖

def chart (i : Bank) (x : Jac.Base) (s m : Qpkt) (h : Paths) : Bridge.Chart where
  dens := x.l.m
  vel := velocity x
  sample := h.sample
  m y := lift m (y, 0)
  tau := h.tau
  gamma := h.gamma s
  q₁ := h.q₁
  w p := (h.u p)⁻¹
  spin y := weight i s h (y, 0)

namespace OK

/-! ### Comparing the lag-independent weight on retarded points -/

theorem early_Q (i : Bank) {t z : 𝓡} (ht : t - z ≤ Time.start) : Q i (t, z) = 0 := by
  have h : Early (t - z + Time.rise) :=
    (early_start.mono ht).shift_small (by rw [add_sub_cancel_left]; tfast)
  unfold Q
  split
  · rw [Time.alphaStep_zero (le_sub_iff_add_le.mpr h.lt_neg.le), mul_zero]
  · rfl

theorem back_Q (hp : p ∈ domain) (hc : Center i p u) {θ : Pt → 𝓡} (ht : Sharp θ p)
    {d z : 𝓡} (hd : ‖d‖ ≤ ‖emissionTimescale‖) (hz : ‖p.z - d - z‖ ≤ ‖sig‖⁻¹) :
    ‖Q i (p.t - d * θ p, z)‖ = ‖Q i (p.t, p.z)‖ := by
  cases i
  · rw [Q_core, Q_core]
  obtain rfl := hc.spin rfl
  have e : p.t - d * θ p - z - (p.t - p.z) = (p.z - d - z) - d * (θ p - 1) := by
    rw [mul_sub, mul_one]; abel
  apply norm_Q_congr
  rw [e]
  trop [hz, hd, (ht.bias hp hc).norm]

theorem gate_Q (hk : h.OK i x s m) (hp : p ∈ domain) (hc : Center i p u)
    (hd : distance p < dMax) :
    ‖Q i ((h.gate p).t, 0)‖ = ‖Q i (p.t, p.z)‖ := by
  refine back_Q hp hc (hk.jetGateTime p hp hd) (dist_le hp hd) ?_
  rw [sub_zero, distance, sub_sub_cancel]
  tfast

theorem miss_Q (hk : h.OK i x s m) (hp : p ∈ domain) (hc : Center i p u)
    (hn : ¬ h.Hit p) : ‖Q i (p.t, p.z)‖ = 0 := by
  by_cases hd : distance p < dMax
  · have ht := (hk.miss p hp hn).2 hd
    rw [← hk.gate_Q hp hc hd, early_Q i (show (h.gate p).t - 0 ≤ _ by simpa using ht.le),
      norm_zero]
  · have hz : dMax / 2 ≤ p.z :=
      (half_le_self dMax_pos.le).trans
        ((not_lt.mp hd).trans (sub_le_self _ (by tfast)))
    have ht := retarded_start hp.1 hz (show (1 : 𝓡) / 5 ≤ 1 by norm_num)
    rw [mul_one] at ht
    rw [early_Q _ ht.le, norm_zero]

/-- Local evidence for the chosen spin scale on an occupied ray. -/
structure Evidence (i : Bank) (s : Qpkt) (h : Paths) (p : Pt) (R : ℝ) : Prop where
  swing : Swing R ‖Q i (p.t, p.z)‖
  jet : JetBound (Bridge.cap p) (lift s) p R
  exit : slack * ‖sig‖ < R → h.Hit p ∧ Exit.Local i (Spin.exit s) (h.gate p) R

theorem evidence (hk : h.OK i x s m) (hs : Spin.Ready i s m)
    (hp : p ∈ domain) (hm : lift m p ≠ 0) :
    Evidence i s h p (weight i s h p) := by
  obtain ⟨_, hc⟩ := hk.center hp hm
  by_cases hh : h.Hit p
  · obtain ⟨hq, he, hne⟩ := hk.hit p hp hh
    have hr : Exits i (Spin.exit s) (h.gate p) :=
      hs _ hh.2 hp.2.1 hq (hne hm)
    rw [weight, dite_eq_left ⟨hh, hr⟩]
    have e := hr.choose_spec
    refine ⟨?_, (e.bound.comp (hk.gate_map hp hh.1)).congr he,
      fun _ => ⟨hh, e⟩⟩
    rw [← hk.gate_Q hp hc hh.1]
    exact e.swing
  · rw [weight, dite_eq_right (fun w => hh w.1)]
    have eq := hk.miss_Q hp hc hh
    exact ⟨⟨le_rfl, by trop, by trop [eq]⟩,
      ((JetBound.const 0).mono (by tfast)).congr (hk.miss p hp hh).1,
      fun hn => (hn.not_ge (by tfast)).elim⟩

/-! ### Extracting the normalized model -/

def g (h : Paths) (s : Qpkt) (n : 𝓡) (u : 𝓡) : Geometry :=
  ⟨h.tau, fun v => n * h.gamma s v, u⟩

/-- Exit chart (parametrization) and geometry chart (coordinates)
compose to give our model of the gate. Thus the normalized exit-spin
profile in these coordinates is also the right one for the ray. -/
theorem chart_model (s : Qpkt) (u n : 𝓡) (p : Pt) {step : 𝓡} (hne : step ≠ 0) (v : Pt) :
    (h.gate p).chart step ((g h s n u).chart p step v) = model h p v := by
  simp only [Exit.chart, Geometry.chart, g, mul_div_cancel₀ _ hne]
  simp only [show (h.gate p).y = p.y from rfl, show (h.gate p).φ = p.φ from rfl,
    add_sub_cancel]
  rfl

theorem model_error (hk : h.OK i x s m) (hp : p ∈ domain) (hc : Center i p u)
    (hh : h.Hit p) {R} (e : Exit.Local i (Spin.exit s) (h.gate p) R) :
    JetBound (skew u p.d) (fun v => h.gamma s v - Spin.exit s (model h p v) * u) p
      (Real.exp (-0.001) * R) := by
  -- Two small errors: go from path average factor to center reciprocal
  -- speed; then change the evaluation point in the transported spin.
  have ha : Sharp h.avg p := hk.jetAvg p hp
  have eh : lift s =ᶠ[𝓝 p] fun v => Spin.exit s (h.gate v) := (hk.hit p hp hh).2.1
  have ge := (e.bound.comp (hk.gate_map hp hh.1)).mul (ha.bias hp hc)
  have fr := (hk.freeze hp hh.1 hc e.bound).mul (JetBound.const u)
  refine (((ge.mono_set (skew_cap hp u)).add fr).mono (by trop [hc.norm, e.swing.lo])).congr ?_
  filter_upwards [eh] with v hv
  rw [gamma, hv, mul_sub, sub_mul, ← add_sub_assoc, sub_add_cancel]

theorem hasModel (hk : h.OK i x s m) (hp : p ∈ domain) (hc : Center i p u)
    {R} (ev : Evidence i s h p R) (hr : slack * ‖sig‖ < R) {n : 𝓡} (hn : ‖n‖ = 1) :
    (g h s n u).HasModel p R := by
  obtain ⟨hh, e⟩ := ev.exit hr
  obtain ⟨d, a, ⟨h1, h2⟩, h3, hb⟩ := e.model hr
  have hd : d ≠ 0 := norm_pos_iff.mp (by trop [h1])
  have ha : a ≠ 0 := norm_pos_iff.mp (by trop [hr, h3])
  refine ⟨_, d, n * (a * u), hb, ⟨h1, h2⟩,
    by trop [hr, h3, hn, hc.norm], ?_⟩
  have ge := hk.model_error hp hc hh e
  refine (((JetBound.const n).mul ge).mono (by rw [hn, one_mul])).congr ?_
  filter_upwards with v
  rw [chart_model _ _ _ _ hd, mul_sub, mul_assoc n (a * u), mul_right_comm a u,
    mul_div_cancel₀ _ ha]
  rfl

/-- The geometry for a nonzero mode passes the ray input test
at the chosen scale. Here `n` is minus the mode. -/
theorem local_spin (hk : h.OK i x s m) (hp : p ∈ domain) (hc : Center i p u)
    {R} (ev : Evidence i s h p R) {n : 𝓡} (hn : ‖n‖ = 1) :
    (g h s n u).Local p R := by
  refine ⟨ev.swing.lo, by trop [ev.swing.hi, norm_Q_le i (p.t, p.z)], hc.gap,
    ?_, fun hr => hk.hasModel hp hc ev hr hn⟩
  have avg := ((unit_q hp).inv.near (hk.jetAvg p hp)).jet
  exact ((((JetBound.const n).mul (ev.jet.mul avg)).mono_set (Bridge.ray_cap_sub hp)).mono
    (by rw [hn, one_mul, mul_one]))

theorem local_zero (hc : Center i p u) :
    (g h s 0 u).Local p ‖sig‖ :=
  ⟨le_rfl, by tfast, hc.gap,
   ((JetBound.const 0).mono (by tfast)).congr (Eventually.of_forall fun _ => zero_mul _),
   fun hr => (hr.not_ge (by tfast)).elim⟩

/-! ### Assembling the chart -/

local notation "c" => chart i x s m h

theorem active (hp : p ∈ (c).active) : lift m p ≠ 0 :=
  fun he => hp.2 (show ((lift m p) : 𝓒) = 0 by rw [he, map_zero])

theorem unit_u (hk : h.OK i x s m) (hp : p ∈ domain) : UnitAt h.u p :=
  (unit_q hp).near (hk.jetU p hp)

theorem reg_gamma (hk : h.OK i x s m) : RegularOn (h.gamma s) domain :=
  hk.ang.mul hk.regAvg

theorem good (hk : h.OK i x s m) (hs : Spin.Ready i s m) : (c).Good where
  regDens := TrigonometricField.reg _
  slope := hk.slope
  dens_eq := hk.dens_eq
  foot_zero θ ψ p hp hz := by
    have hq := hk.foot_zero p hp.active.1 hz
    change h.foot s θ ψ p = _
    rw [foot, time, hz, hq, zero_mul, sub_zero, sub_zero, zero_mul, sub_zero]
  foot_q _ _ p hp := hk.foot_q p hp.active.1
  deriv θ ψ p hp := hk.deriv θ ψ p hp.active.1 hp.sample
  regMass := hk.mass.ofReal
  regW := hk.regU.inv (fun _ hp => (hk.unit_u hp).ne)
  regQ := hk.regQ
  regGamma := hk.reg_gamma
  perMass p hp := congrArg (fun t : 𝓡 => (t : 𝓒)) (hk.perMass p hp)
  perW p hp := congrArg Inv.inv (hk.perU p hp)
  perGamma p hp := congrArg₂ (· * ·) (hk.perAng p hp) (hk.perAvg p hp)
  perTau := hk.perTau
  jetMass p hp := (hk.jetMass p hp.1).ofReal.mono (by tfast)
  jetW _ hp := (hk.unit_u hp.1).inv.jet
  regular _ _ hu :=
    ⟨hu, hk.regTau, (RegularOn.const _).mul hk.reg_gamma, fun p hp =>
      ((hk.jetTau p hp).mono_set (Bridge.ray_cap_sub hp)).mono (by tfast)⟩
  model a p hp := by
    obtain ⟨u, hc⟩ := hk.center hp.1 (active hp)
    refine ⟨u, hc.base, ?_⟩
    change (g h s (-(a : 𝓡)) u).Local p (if a = 0 then ‖sig‖ else weight i s h p)
    split
    next ha =>
      rw [ha, Int.cast_zero, neg_zero]
      exact local_zero hc
    next ha =>
      exact hk.local_spin hp.1 hc (hk.evidence hs hp.1 (active hp))
        ((norm_neg _).trans (norm_intCast_col ha))

theorem u_mod (hk : h.OK i x s m) : (c).Modest x.l.u (fun _ => 1) :=
  ⟨fun p => h.u p,
    hk.regU.ofReal,
    fun p hp => congrArg (fun t : 𝓡 => (t : 𝓒)) (hk.perU p hp),
    fun _ hp => (hk.unit_u hp.1).jet.ofReal,
    fun θ ψ p hp ht => (hk.vel θ ψ p hp.active.1 hp.sample ht).1⟩

theorem v_mod (hk : h.OK i x s m) (hs : Spin.Ready i s m) :
    (c).Modest x.l.v (fun p => weight i s h p) := by
  refine ⟨fun p => ((lift s p * h.factor p : 𝓡) : 𝓒), (hk.ang.mul hk.regFactor).ofReal,
    ?_, ?_, fun θ ψ p hp ht => (hk.vel θ ψ p hp.active.1 hp.sample ht).2.1⟩
  · intro p hp
    simp only [hk.perAng _ hp, hk.perFactor _ hp]
  · intro p hp
    have e := hk.evidence hs hp.1 (active hp)
    have f := (hk.jetFactor p hp.1).of_sub_one (by tfast)
    exact (e.jet.mul f).ofReal.mono (mul_one _).le

theorem compare (hk : h.OK i x s m) (hs : Spin.Ready i s m) (hp : p ∈ (c).active)
    (a : ℤ) :
    Real.exp (-0.2101) * (c).eff a p ≤ ‖wt i a (h.time p, p.z - p.d)‖ ∧
    ‖wt i a (h.time p, p.z - p.d)‖ ≤ Real.exp 0.12 * (c).eff a p := by
  by_cases ha : a = 0
  · rw [Bridge.Chart.eff, ite_eq_left ha, ha, wt_zero_mode, norm_algebraMap']
    constructor <;> tfast
  obtain ⟨_, hc⟩ := hk.center hp.1 (active hp)
  have e := hk.evidence hs hp.1 (active hp)
  have he : (c).eff a p = weight i s h p := ite_eq_right ha
  have hback : ‖Q i (h.time p, p.z - p.d)‖ = ‖Q i (p.t, p.z)‖ :=
    back_Q hp.1 hc (hk.jetTau p hp.1) (norm_le_lag hp.1.2.2.2.2.2) (by rw [sub_self]; tfast)
  rw [norm_wt, ite_eq_right ha, hback, he]
  exact ⟨by trop [e.swing.lo, e.swing.hi], by trop [e.swing.lo, e.swing.compare]⟩

theorem prime (hk : h.OK i x s m) (hp : p ∈ domain) :
    PositiveOrderJetBound (Bridge.cap p) (Jac.prime c) p Jac.macroCap := by
  have f := frame hp
  have ht := clock hp (hk.jetTau p hp) f.d (norm_le_lag hp.2.2.2.2.2)
  exact ((ht.prod_same (f.z.sub_same f.d)).mono (by tfast)).toMap.prod
    (f.y.mono (by tfast)).toMap

theorem chartOK (hk : h.OK i x s m) (hs : Spin.Ready i s m) :
    Jac.ChartOK i x.l c where
  good := hk.good hs
  dens := fun _ _ => rfl
  vel y hy := by
    obtain ⟨θ, ψ, p, hp, ht, rfl⟩ := hy
    obtain ⟨hu, hv, hw⟩ := hk.vel θ ψ p hp.active.1 hp.sample ht
    refine ⟨_, _, _, ?_, hu, hv, hw⟩
    change velocity x (h.foot s θ ψ p) = _
    rw [velocity, hu, hv, cre_ofReal, cre_ofReal]
  primeMap _ hp := hk.prime hp.1
  u_mod := hk.u_mod
  v_mod := hk.v_mod hs
  compare a _ hp := hk.compare hs hp a

end OK

/-- Passing occupied-spin data at the section to ray kernel bounds.
We supply all the hypotheses of the Jacobi ray interface. -/
public theorem deriveChart {i x b v s m}
    (hr : Ready i x b v s m) (hs : Spin.Ready i s m) :
    ∃ k, Jac.ChartOK i x.l k := by
  obtain ⟨_, hk⟩ := hr.paths
  exact ⟨_, hk.chartOK hs⟩

end Paths

end HarmonicTransfer.BroadInversion

end

end OAI.MathematicalPhysics.NavierStokes
