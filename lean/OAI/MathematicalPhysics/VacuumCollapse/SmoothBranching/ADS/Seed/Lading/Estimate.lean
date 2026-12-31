module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Lading.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Stability of compact end lifting

(ADS seed.) We compare two lifts on a monad. The reference lift benefits
from plain bounded jets and a good limiting value. The error may spend
a (uniform) rate T per derivative, with losses in a budget. We spend
three such factors T to transfer the estimate from end metrics to the
full CEFE fields:

* two for curvature;
* one for division through scri, via mean value across a radial
  segment in the monad;
* no additional cost for manufacturing.

See `Compare`, `Compare.rect`, `Compare.error`, `Compare.again`.
Residual comparison for lifts without the equations is also recorded.

As a first application, lift the radiation rectangles (`rig`). The
geometric conditions (threading, spacelike gates) only use the order
zero control. On the late tail we have all jets, and compare with the
flat model. Assertions using the manufacturing formula take that
slot recipe as input; it will be supplied for final assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Lading

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix PolyFamily

open _root_.Set _root_.Filter _root_.Matrix Ultra CEFE
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Two-field estimates -/

variable {b : Budget} {T A B : Hy ℝ} {x z : Hy (V 4)} {x₀ z₀ : V 4}

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma near_add_small {p q : Hy E} {y : E}
    (hp : Near (𝓝 y) p) (h : ‖q - p‖ ≺ 1) : Near (𝓝 y) q := by
  have e : Near (𝓝 0) (q - p) := near_nhds_iff.mpr (by simpa only [dist_zero_right])
  simpa only [sub_add_cancel, zero_add] using e.add hp

lemma near_exists [ProperSpace E] {p : Hy E}
    (h : ‖p‖ ≲ 1) : ∃ y, Near (𝓝 y) p := by
  obtain ⟨C, h⟩ := bound_one_iff.mp h
  exact exists_near_of_norm_le (h.mono fun a => (le_abs_self _).trans a)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- A bounded jet and an error with bounds A (cost T per derivative). -/
structure PairAt (b : Budget) (T A : Hy ℝ) (f g : Hy (V 4 → E)) (x : Hy (V 4)) : Prop where
  base : AllJetAt .base 1 f x
  error : TiltAt b A (fun _ => T) (g - f) x

namespace PairAt

variable {f g f' g' : Hy (V 4 → E)}

lemma mono (h : PairAt b T A f g x) (hle : A ≲[b] B) :
    PairAt b T B f g x :=
  ⟨h.base, h.error.mono hle⟩

lemma step (h : PairAt b T A f g x) (hT : 1 ≲[b] T) :
    PairAt b T (A * T) f g x :=
  h.mono (by simpa only [mul_one] using (Budget.Bound.refl A).mul hT)

lemma congr (h : PairAt b T A f g x)
    (hf : Ev (f' =ᶠ[𝓝 x] f)) (hg : Ev (g' =ᶠ[𝓝 x] g)) :
    PairAt b T A f' g' x :=
  ⟨h.base.congr hf, h.error.congr ((hg.and hf).mono fun e => e.1.sub e.2)⟩

lemma shadow [ProperSpace E] (h : PairAt b T A f g x) :
    ∃ y, Near (𝓝 y) (f x) :=
  near_exists (Budget.bound_base.mp h.base.val)

lemma near (h : PairAt b T A f g x) {y : E} (hs : A ≺[b] 1) (hf : Near (𝓝 y) (f x)) :
    Near (𝓝 y) (g x) :=
  near_add_small hf (Budget.strict_base.mp ((h.error.val.trans_strict hs).antitone b.base_le))

lemma left (h : PairAt b T A f g x) (hT : 1 ≲[b] T) :
    TiltAt b 1 (fun _ => T) f x :=
  .of_all (h.base.mono_budget b.base_le) (fun _ => hT)

lemma right (h : PairAt b T A f g x) (hT : 1 ≲[b] T) (hs : A ≲[b] 1) :
    TiltAt b 1 (fun _ => T) g x := by
  simpa only [Pi.sub_apply, sub_add_cancel] using (h.error.mono hs).add (h.left hT)

lemma fixed {p : V 4 → E} (hp : ContDiffAt ℝ ∞ p x₀)
    (hx : Near (𝓝 x₀) x) (hT : 1 ≲[b] T) :
    PairAt b T A p p x := by
  refine ⟨.of_near hp hx, ?_⟩
  simp only [sub_self]
  exact TiltAt.zero ((hT.nz (.of_forall one_ne_zero)).mono fun hz _ => hz)

lemma pre {p : Hy (V 4 → V 4)} (h : PairAt b T A f g (p x))
    (hT : 1 ≲[b] T) (hp : AllJetAt .base 1 p x) :
    PairAt b T A (f ∘ p) (g ∘ p) x :=
  ⟨hp.comp_left h.base, .of_jet (h.error.nz.mono fun a => a 0) fun k =>
    (hp.mono_budget b.base_le k).comp_left (h.error.jet (fun _ => .refl _) hT k) (.const _)⟩

lemma prodMk {f' g' : Hy (V 4 → F)} (h : PairAt b T A f g x) (h' : PairAt b T A f' g' x) :
    PairAt b T A (fun y => (f y, f' y)) (fun y => (g y, g' y)) x :=
  ⟨h.base.prodMk h'.base, h.error.prodMk h'.error⟩

lemma post [CompleteSpace F] {p : E → F} (h : PairAt b T A f g x)
    (hT : 1 ≲[b] T) (hs : A ≺[b] 1)
    {y : E} (hf : Near (𝓝 y) (f x)) (hp : ContDiffAt ℝ ∞ p y) :
    PairAt b T A (p ∘ f) (p ∘ g) x := by
  refine ⟨h.base.comp_left (.of_near hp hf), TiltAt.of_zoom h.error.nz ?_⟩
  exact AllJetAt.comp_sub_of_near h.error.zoom (h.right hT hs.bound).zoom (h.left hT).zoom hp
    (by simpa only [mul_zero, add_zero] using h.near hs hf)
    (by simpa only [mul_zero, add_zero] using hf)

lemma post' [ProperSpace E] [CompleteSpace F] {p : E → F}
    (h : PairAt b T A f g x) (hT : 1 ≲[b] T) (hs : A ≺[b] 1)
    (hp : ∀ y, ContDiffAt ℝ ∞ p y) :
    PairAt b T A (p ∘ f) (p ∘ g) x := by
  obtain ⟨_, hf⟩ := h.shadow
  exact h.post hT hs hf (hp _)

protected lemma pd (i : Fin 4) (h : PairAt b T A f g x) :
    PairAt b T (A*T) (pd i f) (pd i g) x := by
  refine ⟨h.base.pd i, (h.error.pd i).congr ?_⟩
  filter_upwards [(h.base 1).cd, h.error.cd 1] with _ hf he
  have hg : ContDiffAt ℝ (1 : ℕ) g x := by
    simpa only [Pi.sub_apply, sub_add_cancel] using he.add hf
  filter_upwards [hg.eventually (by decide), hf.eventually (by decide)] with _ hg hf
  exact (pd_sub (hg.differentiableAt (by decide)) (hf.differentiableAt (by decide))).symm

protected lemma parts (h : PairAt b T A f g x) :
    PairAt b T (A*T) (parts f) (parts g) x :=
  ⟨.pi fun i => (h.pd i).base, .pi h.error.nz fun i => (h.pd i).error⟩

end PairAt
end

lemma ev_germ (P : Hy (V 4 → Prop)) (hx : Near (𝓝 x₀) x)
    (h : ∀ y : Hy (V 4), Near (𝓝 x₀) y → Ev (P y)) :
    Ev (∀ᶠ y in 𝓝 x, P y) := by
  obtain ⟨s, hs, he⟩ := exists_set_of_near P h
  have h : ∀ᶠ y in 𝓝 x₀, y ∈ s := hs
  filter_upwards [hx.ev h.eventually_nhds, he] with _ hs h
  exact hs.mono h

lemma ev_eq {E : Type} {f g : Hy (V 4 → E)} (hx : Near (𝓝 x₀) x)
    (h : ∀ y : Hy (V 4), Near (𝓝 x₀) y → Ev (f y = g y)) :
    Ev (f =ᶠ[𝓝 x] g) :=
  ev_germ _ hx h

/-! ## Division estimate -/

namespace Divide

def rim (z : V 4) : V 4 := tx (z 0) (dir (sp z))

def radial (z : V 4) : V 4 := tx 0 (dir (sp z))

lemma v_rim {z : V 4} (hr : 0 < rad (sp z)) : Align.v (rim z) = 0 := by
  rw [Align.v, rim, sp_tx, rad_dir (rad_pos_iff.mp hr), sub_self]

lemma sub_rim (z : V 4) : z - rim z = Align.v z • radial z := by
  nth_rw 1 [← tx_sp z]
  rw [rim, radial, ← tx_sub, sub_self, ← tx_smul, mul_zero,
    Align.v, sub_smul, one_smul, rad_smul_dir]

lemma rim_eq {z : V 4} (hz : Align.v z = 0) : rim z = z :=
  (sub_eq_zero.mp ((sub_rim z).trans (by rw [hz, zero_smul]))).symm

lemma cd_rim (hr : 0 < rad (sp z₀)) : ContDiffAt ℝ ∞ rim z₀ :=
  (contDiffAt_pi.mp contDiffAt_id 0).tx
    ((contDiffAt_dir (rad_pos_iff.mp hr)).comp z₀ contDiffAt_id.sp)

lemma cd_radial (hr : 0 < rad (sp z₀)) : ContDiffAt ℝ ∞ radial z₀ :=
  contDiffAt_const.tx ((contDiffAt_dir (rad_pos_iff.mp hr)).comp z₀ contDiffAt_id.sp)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Divides (f d : V 4 → E) (z : V 4) : Prop where
  rad_pos : 0 < rad (sp z)
  eq : f z = Align.v z • d z
  rim : Align.v z = 0 → d z = fderiv ℝ f z (radial z)
  cd : ContDiffAt ℝ 1 f z

lemma Divides.sub {f d f' d' : V 4 → E} {z : V 4}
    (h : Divides f d z) (h' : Divides f' d' z) :
    Divides (f - f') (d - d') z where
  rad_pos := h.rad_pos
  eq := by rw [Pi.sub_apply, Pi.sub_apply, h.eq, h'.eq, smul_sub]
  rim he := by
    rw [Pi.sub_apply, h.rim he, h'.rim he,
      fderiv_sub (h.cd.differentiableAt (by decide)) (h'.cd.differentiableAt (by decide))]
    rfl
  cd := h.cd.sub h'.cd

lemma divides {g : Metric} {z : V 4} (h : Regular g z) :
    Divides (Coord.weyl g) (rescaled g) z :=
  ⟨h.self_of_nhds.radius, h.self_of_nhds.weyl,
    fun he => by rw [rescaled, ite_eq_left he]; rfl, (cd_weyl h).of_le (by decide)⟩

variable [CompleteSpace E]

private lemma via_chord {f d : V 4 → E} {z : V 4}
    (h : ∀ y ∈ segment ℝ z (rim z), Divides f d y) :
    d z = chord f (z, rim z) (radial z) := by
  have h₁ := h z (left_mem_segment ..)
  by_cases he : Align.v z = 0
  · rw [h₁.rim he, rim_eq he, chord_diag]
  · apply smul_right_injective _ he
    have h₂ := h _ (right_mem_segment ..)
    beta_reduce
    rw [← map_smul, ← sub_rim, chord_apply_sub (fun y hy => (h y hy).cd),
      h₁.eq, h₂.eq, v_rim h₁.rad_pos, zero_smul, sub_zero]

variable [Align.EndAPI] {f d : Hy (V 4 → E)}

lemma jet (k : ℕ)
    (hz : Near (𝓝 z₀) z)
    (hd : ∀ y : Hy (V 4), Near (𝓝 z₀) y → Ev (Divides f d y))
    (hj : ∀ y : Hy (V 4), Near (𝓝 z₀) y → JetAt b (k+1) A f y) :
    JetAt b k A d z := by
  have hr : 0 < rad (sp z₀) :=
    ev_const.mp ((hd z₀ (.const z₀)).mono fun h => h.rad_pos)
  by_cases he : Align.v z₀ = 0
  · have hm {y : Hy (V 4)} (hy : Near (𝓝 z₀) y) : Near (𝓝 z₀) (rim y) := by
      simpa only [rim_eq he] using hy.map_nhds (cd_rim hr).continuousAt
    have hc : JetAt b k A (chord f) (z, rim z) :=
      .chord fun _ hs => hj _ (hz.of_segment (hm hz) hs)
    have hj := ((AllJetAt.of_near (contDiffAt_id.prodMk (cd_rim hr)) hz k).comp_left hc
      (.const _)).clm_apply (AllJetAt.of_near (cd_radial hr) hz k) (.const _)
    simp only [mul_one] at hj
    refine hj.congr (ev_eq hz fun y hy => ?_)
    have h : Ev (∀ p ∈ segment ℝ y (rim y), Divides f d p) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun hs => hd _ (hy.of_segment (hm hy) hs)
    exact h.mono via_chord
  · have hij := (AllJetAt.of_near ((Align.EndAPI.smooth_v hr).inv he) hz k).smul
      ((hj z hz).of_le (.of_forall k.le_succ)) (.const _)
    simp only [one_mul] at hij
    refine hij.congr (ev_eq hz fun y hy => ?_)
    filter_upwards [hd y hy, hy.ev (Align.continuous_v.continuousAt.eventually_ne he)] with _ h hv
    rw [h.eq, Pi.inv_apply, inv_smul_smul₀ hv]

lemma pair {f' d' : Hy (V 4 → E)} (hz : Near (𝓝 z₀) z) (hT : 1 ≲[b] T)
    (hd : ∀ y : Hy (V 4), Near (𝓝 z₀) y → Ev (Divides f d y))
    (hd' : ∀ y : Hy (V 4), Near (𝓝 z₀) y → Ev (Divides f' d' y))
    (hp : ∀ y : Hy (V 4), Near (𝓝 z₀) y → PairAt b T A f f' y) :
    PairAt b T (A*T) d d' z where
  base k := jet k hz hd fun y hy => (hp y hy).base (k+1)
  error := by
    refine .of_jet (hT.nz (.of_forall one_ne_zero)) fun k => jet k hz
      (fun y hy => ((hd' y hy).and (hd y hy)).mono fun p => p.1.sub p.2) ?_
    intro y hy
    simpa only [pow_succ', mul_assoc] using (hp y hy).error.jet (fun _ => .refl _) hT (k+1)

end Divide

/-! ## Metric comparisons -/

variable {f g : Hy Metric} {L : Metric} {D : Deck}

lemma near_port (d : D.Geometry) (hx₀ : x₀ ∈ D.domain) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (D.port x₀)) (D.port x) :=
  hx.map_nhds (d.port hx₀).cd.continuousAt

lemma near_fromEnd (d : D.Geometry) (hx₀ : x₀ ∈ D.domain) (hx : Near (𝓝 x₀) x)
    (hg : Near (𝓝 (L (D.port x₀))) (g (D.port x))) :
    Near (𝓝 (D.fromEnd L x₀)) (D.fromEnd g x) :=
  let hj := hx.map_nhds ((d.port hx₀).cd.jacmat (show ∞+1 ≤ ∞ from le_rfl)).continuousAt
  ((hx.map_nhds (cd_radius d hx₀).continuousAt).pow 2).smul
    ((hg.prodMk hj).map_nhds (f := fun p => pull p.1 p.2) (by
      exact (contDiffAt_id.fst.pull contDiffAt_id.snd).continuousAt (n := ∞)))

lemma floats_of_near (d : D.Geometry) (hx₀ : x₀ ∈ D.domain) (hx : Near (𝓝 x₀) x)
    {m : Mat 4 4} (hg : Ev (Regular g (D.port x)))
    (hn : Near (𝓝 m) (D.fromEnd g x)) (ht : Threads m) :
    Ev (Floats D g x) := by
  filter_upwards [hx.open d.open_domain hx₀, hg, hn.ev ht.open] with _ hx hg hn
  exact ⟨hx, hg, hn (fromEnd_metric d hx hg).isSymm⟩

abbrev RegularHalo (z₀ : V 4) (g : Hy Metric) : Prop :=
  ∀ z : Hy (V 4), Near (𝓝 z₀) z → Ev (Regular g z)

/-- Comparing two lifts throughout a monad (base f with limit L and perturbed g).
The smallness condition includes three derivatives (for rescaled Weyl). -/
structure Compare (D : Deck) (x₀ : V 4) (L : Metric) (b : Budget) (T A : Hy ℝ)
    (f g : Hy Metric) : Prop where
  geo : D.Geometry
  normal : Floats D L x₀
  freq : 1 ≲[b] T
  cost : A * T * T * T ≺[b] 1
  limit (z : Hy (V 4)) : Near (𝓝 (D.port x₀)) z → Near (𝓝 (L (D.port x₀))) (f z)
  left : RegularHalo (D.port x₀) f
  right : RegularHalo (D.port x₀) g
  mets (z : Hy (V 4)) : Near (𝓝 (D.port x₀)) z → PairAt b T A f g z

lemma compare_fixed (d : D.Geometry) (hn : Floats D L x₀)
    (hT : 1 ≲[b] T) (hs : A*T*T*T ≺[b] 1)
    (hg : RegularHalo (D.port x₀) g)
    (he : ∀ z : Hy (V 4), Near (𝓝 (D.port x₀)) z →
      TiltAt b A (fun _ => T) (g - L) z) :
    Compare D x₀ L b T A L g :=
  let hc := hn.regular.self_of_nhds.cd
  ⟨d, hn, hT, hs, fun _ hz => hz.map_nhds hc.continuousAt,
    fun _ hz => hz.ev hn.regular.eventually_nhds, hg,
    fun z hz => ⟨.of_near hc hz, he z hz⟩⟩

lemma compare_unit (d : D.Geometry) (hn : Floats D L x₀)
    (hs : A ≺[b] 1) (hg : RegularHalo (D.port x₀) g)
    (he : ∀ z : Hy (V 4), Near (𝓝 (D.port x₀)) z → AllJetAt b A (g - L) z) :
    Compare D x₀ L b 1 A L g :=
  compare_fixed d hn (.refl _) (by simpa) hg fun z hz => TiltAt.unit_iff.mpr (he z hz)

namespace Compare

variable (h : Compare D x₀ L b T A f g)
include h

private lemma cheaper (hs : B*T ≺[b] 1) : B ≺[b] 1 :=
  (by simpa only [mul_one] using ((Budget.Bound.refl B).mul h.freq).trans_strict hs)

lemma cost₂ : A*T*T ≺[b] 1 := h.cheaper h.cost
lemma cost₁ : A*T ≺[b] 1 := h.cheaper h.cost₂
lemma cost₀ : A ≺[b] 1 := h.cheaper h.cost₁

lemma port (hx : Near (𝓝 x₀) x) : Near (𝓝 (D.port x₀)) (D.port x) :=
  near_port h.geo h.normal.chart hx

lemma det : (L (D.port x₀)).det ≠ 0 :=
  h.normal.regular.self_of_nhds.lorentz.det_ne

lemma limit' (hz : Near (𝓝 (D.port x₀)) z) : Near (𝓝 (L (D.port x₀))) (g z) :=
  (h.mets z hz).near h.cost₀ (h.limit z hz)

lemma near (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (D.fromEnd L x₀)) (D.fromEnd f x) :=
  near_fromEnd h.geo h.normal.chart hx (h.limit _ (h.port hx))

lemma near' (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (D.fromEnd L x₀)) (D.fromEnd g x) :=
  near_fromEnd h.geo h.normal.chart hx (h.limit' (h.port hx))

lemma floats_left (hx : Near (𝓝 x₀) x) : Ev (Floats D f x) :=
  floats_of_near h.geo h.normal.chart hx (h.left _ (h.port hx)) (h.near hx) h.normal.thread

lemma floats (hx : Near (𝓝 x₀) x) : Ev (Floats D g x) :=
  floats_of_near h.geo h.normal.chart hx (h.right _ (h.port hx)) (h.near' hx) h.normal.thread

lemma christ (hz : Near (𝓝 (D.port x₀)) z) :
    PairAt b T (A*T) (Coord.christ f) (Coord.christ g) z := by
  have m := h.mets z hz
  obtain ⟨_, hn⟩ := m.parts.shadow
  exact ((m.step h.freq).prodMk m.parts).post h.freq h.cost₁
    ((h.limit z hz).prodMk hn) (Coord.contDiffAt_christAlg h.det)

lemma weyl (hz : Near (𝓝 (D.port x₀)) z) :
    PairAt b T (A*T*T) (Coord.weyl f) (Coord.weyl g) z := by
  have c := h.christ hz
  have p := (c.step h.freq).prodMk c.parts
  have m := ((h.mets z hz).step h.freq).step h.freq
  obtain ⟨_, hn⟩ := p.shadow
  exact (m.prodMk p).post h.freq h.cost₂ ((h.limit z hz).prodMk hn) (cd_weylAlg h.det)

lemma divweyl [Align.EndAPI] (hz : Near (𝓝 (D.port x₀)) z) :
    PairAt b T (A*T*T*T) (rescaled f) (rescaled g) z :=
  Divide.pair hz h.freq
    (fun y hy => (h.left y hy).mono Divide.divides)
    (fun y hy => (h.right y hy).mono Divide.divides)
    (fun _ => h.weyl)

private lemma inputs (hx : Near (𝓝 x₀) x) :
    PairAt b T B
      (fun y => (radius D y, jacmat D.port y))
      (fun y => (radius D y, jacmat D.port y)) x :=
  PairAt.fixed (A := B)
    ((cd_radius h.geo h.normal.chart).prodMk
      ((h.geo.port h.normal.chart).cd.jacmat le_rfl)) hx h.freq

lemma cap_g (hx : Near (𝓝 x₀) x) :
    PairAt b T A (D.fromEnd f) (D.fromEnd g) x :=
  let hm := (h.mets _ (h.port hx)).pre h.freq
    (.of_near (h.geo.port h.normal.chart).cd hx)
  (hm.prodMk (h.inputs hx)).post'
    (p := fun y : Mat 4 4 × ℝ × Mat 4 4 => y.2.1 ^ 2 • pull y.1 y.2.2)
    h.freq h.cost₀ fun _ =>
    (contDiffAt_id.snd.fst.pow 2).smul (contDiffAt_id.fst.pull contDiffAt_id.snd.snd)

lemma cap_d [Align.EndAPI] (hx : Near (𝓝 x₀) x) :
    PairAt b T (A*T*T*T) (D.rectCap f).d (D.rectCap g).d x :=
  let hw := (h.divweyl (h.port hx)).pre h.freq
    (.of_near (h.geo.port h.normal.chart).cd hx)
  (hw.prodMk (h.inputs hx)).post'
    (p := fun y : T4 4 × ℝ × Mat 4 4 => y.2.1 • pull4 y.1 y.2.2)
    h.freq h.cost fun _ =>
    contDiffAt_id.snd.fst.smul (cd_pull4 contDiffAt_id.fst contDiffAt_id.snd.snd)

end Compare

/-! ## The manufactured slots and the full comparison

We will use the slots from Sweep's ManufacturingAPI. Isolate here
the formula needed, the vacuum lift.
-/

open CEFE Cartan

abbrev One (E : Type) := E × Frm E
abbrev TwoJet (E : Type) := One (One E)

def one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : V 4 → E) :
    V 4 → One E :=
  fun y => (g y, parts g y)

abbrev Slots := TwoJet (Mat 4 4) × TwoJet ℝ × T4 4

def slots (c : Cap) (x : V 4) : Slots :=
  (one (one c.g) x, one (one c.Ω) x, c.d x)

/-- Smooth second-order formula (algebraic in d), used where sliced. -/
structure Recipe where
  formula : Slots → Raw
  cd {s : Slots} : Sliced s.1.1.1 → ContDiffAt ℝ ∞ formula s
  eq {c : Cap} {x : V 4} : Sized c x → makeVac c x = formula (slots c x)

protected lemma PairAt.one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Hy (V 4 → E)} (h : PairAt b T A f g x) (hT : 1 ≲[b] T) :
    PairAt b T (A*T) (one f) (one g) x :=
  (h.step hT).prodMk h.parts

section Manufacture

variable [Align.EndAPI]

namespace Compare

variable (h : Compare D x₀ L b T A f g)
include h

lemma pair_slots (hx : Near (𝓝 x₀) x) :
    PairAt b T (A*T*T*T) (slots (D.rectCap f)) (slots (D.rectCap g)) x :=
  let r := h.freq
  let o := PairAt.fixed (A := A) h.geo.cd_defining.contDiffAt hx r
  ((((h.cap_g hx).one r).one r).step r).prodMk
    ((((o.one r).one r).step r).prodMk (h.cap_d hx))

variable [ConformalAPI] [CurvatureAPI]

/-- Stability of the full lift. -/
lemma rect (r : Recipe) (hx : Near (𝓝 x₀) x) :
    PairAt b T (A*T*T*T) (D.rectRaw f) (D.rectRaw g) x := by
  have p := h.pair_slots hx
  obtain ⟨y, hy⟩ := p.shadow
  have h₀ : y.1.1.1 = D.fromEnd L x₀ := hy.fst.fst.fst.unique (h.near hx)
  have hs : Sliced y.1.1.1 := h₀.symm ▸ h.normal.thread.1
  exact (p.post h.freq h.cost hy (r.cd hs)).congr
    (ev_eq hx fun _ hz => (h.floats_left hz).mono fun hf => r.eq (hf.sized h.geo))
    (ev_eq hx fun _ hz => (h.floats hz).mono fun hf => r.eq (hf.sized h.geo))

end Compare

lemma Compare.error [ConformalAPI] [CurvatureAPI]
    (h : Compare D x₀ L b 1 A f g) (r : Recipe) (hx : Near (𝓝 x₀) x) :
    AllJetAt b A (D.rectRaw g - D.rectRaw f) x := by
  simpa only [mul_one] using TiltAt.unit_iff.mp (h.rect r hx).error

end Manufacture

/-! ## Application: lifting radiation rectangles -/

section Families
variable {P : Type} [TopologicalSpace P] {G : P → Metric} {w : ℝ}

private lemma tends_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P → V 4 → E} {p : P} (h : TendsCAt ∞ (𝓝 p) f (f p) x₀) :
    TendsCAt ∞ (𝓝 p) (fun i => one (f i)) (one (f p)) x₀ :=
  h.prodMk (tends_parts h)

lemma tends_rect [Align.EndAPI] [CurvatureAPI] [ConformalAPI]
    (r : Recipe) (d : D.Geometry)
    (hz : D.port x₀ ∈ harbor w) (hs : ∀ p, Sails w (G p))
    (h : ∀ᶠ x in 𝓝 x₀, ∀ p, Floats D (G p) x)
    {p : P} (hc : TendsCAt ∞ (𝓝 p) G (G p) (D.port x₀)) :
    TendsCAt ∞ (𝓝 p) (fun i => D.rectRaw (G i)) (D.rectRaw (G p)) x₀ := by
  have hx := h.self_of_nhds p
  have ht : TendsCAt ∞ (𝓝 p) (fun i => slots (D.rectCap (G i)))
      (slots (D.rectCap (G p))) x₀ :=
    (tends_one (tends_one (tends_fromEnd d hx.chart hc))).prodMk
      ((tends_one (tends_one d.cd_defining.contDiffAt.tendsCAt)).prodMk
        (tends_d d hx.chart hz hs hc))
  exact (ht.post (r.cd hx.thread.1)).congr
    ((tendsto_snd.eventually h).mono fun _ hy => (r.eq ((hy _).sized d)).symm)
    (h.mono fun _ hy => (r.eq ((hy p).sized d)).symm)

end Families

lemma ev_compact {s : Set (V 4)} (hs : IsCompact s) (P : Hy (V 4 → Prop))
    (h : ∀ x₀ ∈ s, ∀ x : Hy (V 4), Near (𝓝 x₀) x → Ev (P x)) :
    Ev (∀ᶠ x in 𝓝ˢ s, P x) := by
  simp only [eventually_nhdsSet_iff_forall]
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨x₀, hx₀, hx⟩ := hs.exists_near hx
  exact ev_germ P hx (h x₀ hx₀)

lemma runs_rect [Align.EndAPI] [CurvatureAPI] [ConformalAPI]
    (r : Recipe) (d : D.Geometry) {P : Type} [TopologicalSpace P] {G : P → Metric}
    {w : ℝ} {s a : Set (V 4)} (hs : ∀ p, Sails w (G p)) (hc : Runs G a)
    (hz : MapsTo D.port s (a ∩ harbor w))
    (hx : s ⊆ D.domain)
    (h : ∀ᶠ x in 𝓝ˢ s, ∀ p, Floats D (G p) x) :
    Runs (fun i => D.rectRaw (G i)) s := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx₀ => ?_
  have ht := (d.port (hx hx₀)).cd.continuousAt
  filter_upwards [(eventually_nhdsSet_iff_forall.mp h x hx₀).eventually_nhds,
    ht.eventually (open_harbor.eventually_mem (hz hx₀).2),
    ht.eventually (eventually_nhdsSet_iff_forall.mp hc _ (hz hx₀).1)] with _ hy hz hc
  exact fun p => tends_rect r d hz hs hy (hc p)

/-! ### Tails -/

private lemma cd_vec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {a b : E → V 4} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun y => vecMulVec (a y) (b y)) x :=
  contDiffAt_matrix.mpr fun _ _ => (contDiffAt_pi.mp ha _).mul (contDiffAt_pi.mp hb _)

lemma cd_tail [Align.EndAPI] (p : V 4) (hz : 0 < R z₀) :
    ContDiffAt ℝ ∞ (Function.uncurry tailEnd) (p, z₀) :=
  let cp : V 3 →L[ℝ] V 3 →L[ℝ] V 3 :=
    LinearMap.toContinuousLinearMap <|
      LinearMap.toContinuousLinearMap.toLinearMap.comp crossProduct
  let i : ContDiffAt ℝ ∞ id (p, z₀) := contDiffAt_id
  let hn := rad_pos_iff.mp hz
  let y := contDiffAt_const (c := (0:ℝ)) |>.tx
    ((((contDiffAt_rad hn).comp (p, z₀) i.snd.sp).inv hz.ne').smul
      ((cp.contDiff.contDiffAt.comp (p, z₀) i.fst.sp).clm_apply
        ((contDiffAt_dir hn).comp (p, z₀) i.snd.sp)))
  (((Align.EndAPI.smooth_v hz).comp (p, z₀) i.snd).pow 3).smul
    ((((contDiffAt_pi.mp i.fst 0).smul contDiffAt_const).add (cd_vec contDiffAt_const y)).add
      (cd_vec y contDiffAt_const))

lemma cd_vaidya [Align.EndAPI] (a : ℝ) (hz : 0 < R z₀) :
    ContDiffAt ℝ ∞ (vaidyaEnd a) z₀ :=
  (Align.EndAPI.smooth_schwEnd hz).add ((cd_tail (tx (2*a-2) 0) hz).comp z₀
    ((contDiffAt_const (c := tx (2*a-2) (0 : V 3))).prodMk contDiffAt_id))

lemma jet_tail [Align.EndAPI] (p : Hy Tap)
    (hr : 0 < R z₀) (hz : Near (𝓝 z₀) z) :
    AllJetAt .base 1 (tailEnd p.val) z := by
  obtain ⟨q, hp⟩ := exists_near_of_compactSpace p
  have hu : ‖p.val‖ ≲[.base] 1 :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall p.property)
  exact ((AllJetAt.const hu).prodMk (.of_near contDiffAt_id hz)).comp_left
    (.of_near (cd_tail q.val hr)
      ((hp.map_nhds continuous_subtype_val.continuousAt).prodMk hz))

lemma v_pos (d : D.Geometry) (hx : x₀ ∈ D.domain) (ho : 0 < D.omg x₀) :
    0 < Align.v (D.port x₀) := by
  rw [d.port_v hx]
  exact div_pos ho hx.1

lemma native_tail [SlabAPI] (d : D.Geometry) (p : V 4)
    (hx : x₀ ∈ D.domain) (ho : 0 < D.omg x₀) :
    D.fromNative (tailVar p) x₀ = D.fromEnd (tailEnd p) x₀ := by
  rw [← d.fromEnd_scriPull _ hx ho]
  simp only [Deck.fromEnd, Coord.pullback, SlabAPI.scriPull_tailVar p (v_pos d hx ho)]

lemma jet_pull_small (hx : Near (𝓝 x₀) x)
    {s : V 4 → ℝ} {p : V 4 → V 4}
    (hs : ContDiffAt ℝ ∞ s x₀) (hp : ContDiffAt ℝ ∞ p x₀)
    (hg : AllJetAt b A g (p x)) (ha : A ≺[b] 1) :
    AllJetAt b A (fun y => s y • Coord.pullback p g y) x := by
  have hi := PairAt.fixed (b := b) (A := A) (hs.prodMk (hp.jacmat le_rfl)) hx (.refl _)
  have hj : PairAt b 1 A 0 (g ∘ p) x :=
    ⟨.zero, by
      simp only [sub_zero]
      exact TiltAt.unit_iff.mpr ((AllJetAt.of_near hp hx).comp_left hg)⟩
  have h := (hi.prodMk hj).post' (p := fun w : (ℝ × Mat 4 4) × Mat 4 4 =>
    w.1.1 • pull w.2 w.1.2) (.refl _) ha fun _ =>
      contDiffAt_id.fst.fst.smul (contDiffAt_id.snd.pull contDiffAt_id.fst.snd)
  apply (TiltAt.unit_iff.mp h.error).congr
  refine .of_forall ?_
  intro
  exact Eventually.of_forall fun y => by
    simp only [Coord.pullback, Pi.sub_apply, Function.comp_apply, Pi.zero_apply,
      zero_pull, smul_zero, sub_zero]

lemma tail_transfer [SlabAPI] (d : D.Geometry) (p : Hy (V 4)) (δ : Hy ℝ)
    (hx₀ : x₀ ∈ D.domain) (ho : 0 < D.omg x₀) (hx : Near (𝓝 x₀) x)
    (hg : AllJetAt b A (g - vaidyaEnd 0 - δ • tailEnd p) (D.port x)) (ha : A ≺[b] 1) :
    AllJetAt b A (D.fromEnd g - D.flat - δ • D.fromNative (tailVar p)) x := by
  apply (jet_pull_small hx ((cd_radius d hx₀).pow 2) (d.port hx₀).cd hg ha).congr
  refine ev_eq hx fun y hy => ?_
  filter_upwards [hy.open d.open_domain hx₀,
    (hy.map_nhds d.cd_omg.continuous.continuousAt).ev_pos ho] with _ hy ho
  rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, native_tail d p hy ho, ← fromEnd_zero d hy]
  simp only [Deck.fromEnd, Coord.pullback, radius, Pi.sub_apply, Pi.smul_apply,
    sub_pull, smul_pull, smul_sub]
  rw [smul_comm δ]

lemma ev_spacelike (d : D.Geometry) {k a : ℝ} (hk : k ∈ Ioc 0 0.01) (ha : a ∈ Icc 0 1)
    (hx₀ : x₀ ∈ D.early) (hx : Near (𝓝 x₀) x)
    {m : Hy (Mat 4 4)} (hm : Near (𝓝 (D.vaidya a x₀)) m) :
    Ev (D.Spacelike k x m) := by
  have hs : D.Spacelike k x₀ (D.vaidya a x₀) := by
    by_contra! e
    exact (mul_nonneg (sq_nonneg _) (not_lt.mp e)).not_gt <|
      (d.model.gate hx₀ ha ⟨hk.1.le, hk.2⟩).2.trans_lt (neg_neg_of_pos hk.1)
  have hc : ContDiffAt ℝ ∞ (D.dgate k) x₀ :=
    contDiffAt_pi.mpr fun i => (d.cd_gate k (d.early hx₀).domain.1).pd i le_rfl
  have hn := hx.map_nhds hc.continuousAt
  have hb : ContDiffAt ℝ ∞ (fun y => bil y.1⁻¹ y.2 y.2) (D.vaidya a x₀, D.dgate k x₀) :=
    (contDiffAt_id.fst.matrix_inv (by exact (d.model.vaidya hx₀ ha).1.det_ne)).bil
      contDiffAt_id.snd contDiffAt_id.snd
  exact ((hm.prodMk hn).map_nhds hb.continuousAt).ev_lt (.const 0) hs

/-! ### Rigging -/

structure Rig (D : Deck) (U : ℝ) (eps : Hy ℝ) (G : Hy (Tap → Metric)) : Prop where
  good : D.Good
  span : D.Span U
  drum : Drum U eps G

namespace Rig

variable {U : ℝ} {eps : Hy ℝ} {G : Hy (Tap → Metric)}
variable (h : Rig D U eps G)
include h

lemma range : Span D (9.99*U) :=
  ⟨h.good, mul_pos (by norm_num) h.span.1, by linarith [h.span.1, h.span.2]⟩
lemma width : 9.99 * U < 10 * U := by linarith [h.span.1]

lemma rpow {a b : ℝ} (hab : b ≤ a) :
    eps ^ a ≲[.base] eps ^ b := by
  have hn := near_zero_iff.mpr h.drum.tiny
  refine .of_le (h.drum.pos.mono fun hp => (Real.rpow_pos_of_pos hp _).le) ?_
  filter_upwards [h.drum.pos, hn.ev_lt (.const 1) zero_lt_one] with _ hp he
  exact Real.rpow_le_rpow_of_exponent_ge hp he.le hab

lemma small {a : ℝ} (ha : 1 ≤ a) : eps ^ a ≺[.base] 1 :=
  (h.rpow ha).trans_strict (by simpa only [Real.rpow_one, Budget.strict_base] using h.drum.tiny)

variable [SlabAPI]

lemma harbor (hx₀ : x₀ ∈ D.sector (9.99*U)) : D.port x₀ ∈ Seed.harbor (10*U) :=
  h.range.in_harbor hx₀ h.width

lemma regular (hx₀ : x₀ ∈ D.sector (9.99*U)) (p : Hy Tap) :
    RegularHalo (D.port x₀) (G p) := by
  intro z hz
  filter_upwards [hz.open open_harbor (h.harbor hx₀), h.drum.wake] with _ hz hw
  exact (sails_perfect (hw p).toSails hz).regular

variable [Align.EndAPI]

lemma float (hx₀ : x₀ ∈ D.sector (9.99*U)) (hx : Near (𝓝 x₀) x) (p : Hy Tap) :
    Ev (Floats D (G p) x ∧ D.Spacelike (U/100) x (D.fromEnd (G p) x)) := by
  have d := h.good.geometry
  have hx' := h.range.chart hx₀
  have he := h.range.early hx₀
  have hn := near_port d hx' hx
  obtain ⟨a, ha, hm⟩ := h.drum.models p (hn.open open_harbor (h.harbor hx₀))
  have hl := hn.map_nhds (cd_vaidya a (radius_harbor (h.harbor hx₀))).continuousAt
  have hg : Near (𝓝 (D.vaidya a x₀)) (D.fromEnd (G p) x) := by
    rw [← d.model.end_vaidya a hx']
    exact near_fromEnd d hx' hx (near_add_small hl hm)
  have hk : U/100 ∈ Ioc (0 : ℝ) 0.01 :=
    ⟨by linarith [h.span.1], by linarith [h.span.2, h.good.delta.2]⟩
  exact (floats_of_near d hx' hx (h.regular hx₀ p _ hn) hg (d.model.vaidya he ha)).and
    (ev_spacelike d hk ha he hx hg)

lemma uniform :
    Ev (∀ᶠ y in 𝓝ˢ (D.sector (9.99*U)), ∀ p,
      Floats D (G p) y ∧ D.Spacelike (U/100) y (D.fromEnd (G p) y)) :=
  ev_compact (compact_sector h.good) _ fun _ hx₀ _ hx => ev_forall.mpr (h.float hx₀ hx)

omit [Align.EndAPI] in
lemma late (hx₀ : x₀ ∈ D.sector (9.99*U) ∩ D.late (5.2*U))
    (hz : Near (𝓝 (D.port x₀)) z) :
    Ev (z ∈ Seed.harbor (10*U) ∧ 5*U < z 0) :=
  (hz.open open_harbor (h.harbor hx₀.1)).and <|
    (Near.const _).ev_lt (hz.apply 0) <|
      lt_of_lt_of_le (by linarith [h.span.1]) (h.range.late hx₀.1 hx₀.2 (by linarith [h.span.1]))

variable [CurvatureAPI] [ConformalAPI]

lemma runs (r : Recipe) :
    Ev (Runs (fun p => D.rectRaw (G p)) (D.sector (9.99*U) ∩ D.late (6.1*U))) := by
  filter_upwards [h.drum.wake, h.drum.runs, h.uniform] with _ hw hc hf
  apply runs_rect r h.good.geometry (fun p => (hw p).toSails) hc
  · intro x hx
    have hz := h.harbor hx.1
    have hr := h.range.late hx.1 hx.2 (by linarith [h.span.1])
    exact ⟨⟨hz, by linarith [h.span.1]⟩, hz⟩
  · exact fun _ hx => h.range.chart hx.1
  · exact (hf.filter_mono (nhdsSet_mono inter_subset_left)).mono fun _ hy p => (hy p).1

lemma compare (hx₀ : x₀ ∈ D.sector (9.99*U) ∩ D.late (5.2*U)) (p : Hy Tap) :
    Compare D x₀ (vaidyaEnd 0) .base 1 (eps ^ (2.1 : ℝ)) (vaidyaEnd 0) (G p) := by
  have d := h.good.geometry
  have hx := h.range.chart hx₀.1
  have ht : Threads (D.fromEnd (vaidyaEnd 0) x₀) := by
    rw [fromEnd_zero d hx]
    exact d.model.positive hx₀.1.1
  refine compare_unit d ⟨hx, regular_zero d hx, ht⟩ (h.small (by norm_num))
    (h.regular hx₀.1 p) ?_
  intro z hz
  have he := (h.drum.tail p (h.late hx₀ hz)).mono
    (h.rpow (show (2.1 : ℝ) ≤ 2.2 by norm_num))
  have hl := (jet_tail p (radius_harbor (h.harbor hx₀.1)) hz).const_smul
    (.refl (eps ^ (2.1 : ℝ)))
  simp only [mul_one] at hl
  apply (he.add hl).congr
  exact .of_forall (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

variable [BridgeAPI]

theorem cloth [GeometryAPI] [GaugeAPI] [TransformAPI] (r : Recipe) :
    Cloth D U eps G where
  deck := h.good
  span := h.span
  pos := h.drum.pos
  tiny := h.drum.tiny
  flat := hung_mink h.good.geometry
  rect := by
    filter_upwards [h.uniform, h.drum.wake] with _ hf hw
    exact fun p => h.range.hung (hw p) h.width fun x hx =>
      ((eventually_nhdsSet_iff_forall.mp hf x hx).self_of_nhds p).1.thread
  spacelike := by
    filter_upwards [h.uniform] with _ hf
    intro p x hx
    obtain ⟨hf, hs⟩ := (eventually_nhdsSet_iff_forall.mp hf x hx).self_of_nhds p
    rw [Deck.rectRaw, (hf.sized h.good.geometry).metric_made]
    exact hs
  runs := h.runs r
  close p hx := by
    obtain ⟨x₀, hx₀, hn⟩ := ((compact_sector h.good).inter_right (closed_late h.good)).exists_near hx
    apply ((h.compare hx₀ p).error r hn).congr
    exact hx.mono fun hx =>
      EventuallyEq.sub .rfl (rect_zero h.good.geometry (h.range.chart hx.1)).symm
  tail p hx := by
    have hn := (compact_sector (u := 9.99*U) h.good).inter_right
      (closed_late (u := 5.2*U) h.good)
    obtain ⟨x₀, hx₀, hz⟩ := hn.exists_near (hx.mono And.left)
    have ht := (hz.apply 0).eq_of_const (hx.mono And.right)
    have d := h.good.geometry
    have ho : 0 < D.omg x₀ := (d.peel.positive hx₀.1.1 (by rw [ht]; norm_num)).1.2
    have hx := h.range.chart hx₀.1
    exact tail_transfer d p.val _ hx ho hz
      (h.drum.tail p (h.late hx₀ (near_port d hx hz))) (h.small (by norm_num))

end Rig

theorem rig [Align.EndAPI] [SlabAPI] [BridgeAPI] [ConformalAPI] [CurvatureAPI]
    [GeometryAPI] [GaugeAPI] [TransformAPI] (r : Recipe) : RigAPI where
  mink h := hung_mink h.geometry
  rig hd hs hg := Rig.cloth ⟨hd, hs, hg⟩ r

/-! ## Addendum: residual comparison for non-exact lifts -/

def residual (u : V 4 → Raw) (y : V 4) : Res × ℝ :=
  (unsplitAt u y 0, (u y).I.dot (u y).I)

private abbrev ResSlots := Raw × Frm Tcr × Frm (Frm TAlg) × Frm (Two LorAlg)

private def resAlg (w : ResSlots) : Res × ℝ :=
  (unsplit w.1 w.2.1 (d₁ w.2.2.1) (d₂ w.2.2.2) 0, w.1.I.dot w.1.I)

private lemma cd_res (w : ResSlots) : ContDiffAt ℝ ∞ resAlg w := by
  poly_fam

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  {f g : Hy (V 4 → E × F)}

lemma PairAt.fst (h : PairAt b T A f g x) :
    PairAt b T A (fun y => (f y).1) (fun y => (g y).1) x :=
  ⟨h.base.fst, h.error.fst⟩

lemma PairAt.snd (h : PairAt b T A f g x) :
    PairAt b T A (fun y => (f y).2) (fun y => (g y).2) x :=
  ⟨h.base.snd, h.error.snd⟩

end

variable {u v : Hy (V 4 → Raw)}

lemma residual_pair (h : PairAt b T A u v x)
    (hT : 1 ≲[b] T) (hs : A*T ≺[b] 1) :
    PairAt b T (A*T) (residual u) (residual v) x :=
  ((h.step hT).prodMk (h.fst.parts.prodMk
    (h.snd.fst.parts.prodMk h.snd.snd.parts))).post' hT hs cd_res

lemma residual_exact {κ : Hy ℝ} (hu : Ev (∀ᶠ y in 𝓝 x, TrueAt κ u y))
    (hk : κ ≲[b] A) :
    AllJetAt b A (residual u) x := by
  have hr : ‖κ‖ ≲[b] A :=
    .trans (.of_abs_le (.of_forall (by intro; simp))) hk
  apply (AllJetAt.prodMk (E := V 4) (x := x) (f := fun _ => (0 : Res))
    .zero (.const hr)).congr
  exact hu.mono fun hu => hu.mono fun _ hy => Prod.ext hy.exact.eqn hy.exact.normEq

lemma Compare.raw_pair [ConformalAPI] [CurvatureAPI] [Align.EndAPI]
    (h : Compare D x₀ L b 1 A f g) (r : Recipe) (hx : Near (𝓝 x₀) x) :
    PairAt b 1 A (D.rectRaw f) (D.rectRaw g) x := by
  simpa only [mul_one] using h.rect r hx

lemma Compare.residual_est [ConformalAPI] [CurvatureAPI] [Align.EndAPI]
    (h : Compare D x₀ L b 1 A f g) (r : Recipe) (hx : Near (𝓝 x₀) x)
    (hf : Ev (∀ᶠ y in 𝓝 x, TrueAt 0 (D.rectRaw f) y)) :
    AllJetAt b A (residual (D.rectRaw g)) x := by
  have hp := residual_pair (h.raw_pair r hx) h.freq h.cost₁
  simp only [mul_one] at hp
  simpa only [Pi.sub_apply, sub_add_cancel] using
    (TiltAt.unit_iff.mp hp.error).add (residual_exact hf .zero)

/-! ## Upgrading to bounded jets -/

lemma all_base {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (V 4 → E)}
    (h : AllJetAt b A f x) (hs : A ≺[b] 1) :
    AllJetAt .base 1 f x :=
  fun k => ⟨(h k).cd, (((h k).bound.trans_strict hs).antitone b.base_le).bound⟩

lemma PairAt.right_base {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Hy (V 4 → E)} (h : PairAt b 1 A f g x) (hs : A ≺[b] 1) :
    AllJetAt .base 1 g x := by
  simpa only [Pi.sub_apply, sub_add_cancel] using
    (all_base (TiltAt.unit_iff.mp h.error) hs).add h.base

lemma Compare.again {g' : Hy Metric} (h : Compare D x₀ L b 1 A f g)
    (hs : B ≺[b] 1) (hg' : RegularHalo (D.port x₀) g')
    (he : ∀ z : Hy (V 4), Near (𝓝 (D.port x₀)) z → AllJetAt b B (g' - g) z) :
    Compare D x₀ L b 1 B g g' :=
  ⟨h.geo, h.normal, h.freq, by simpa, fun _ => h.limit', h.right, hg',
    fun z hz => ⟨(h.mets z hz).right_base h.cost₀, TiltAt.unit_iff.mpr (he z hz)⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Lading
