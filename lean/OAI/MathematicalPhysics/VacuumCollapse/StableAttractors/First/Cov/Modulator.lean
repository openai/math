module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov.Pickup
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ClosePacket
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ClosePass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.BankAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveLawGas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity

/-!
# Rough-insertion cancellation at the detector

[V] D3. `Pickup` established high precision in the row comparison
of beam stamps for the high metric insertion against a stencil prediction. Here
we transport that comparison to the *detector* quantities: model field equation error
and paired stress. Crucially it is a comparison in coordinates with the
modulation already peeled off the waves.

Use the product rule for stencil comparison. Products of deviations
from the base are within even the sharp target. Work slotwise first
(with `bits` reading row prices). For sharp comparison one factor
can always be handled pointwise, with the other paying a slice price
(work on `antenna`).

* `Ticket.comparison`: sharp stencil comparison for both defect
  and meter.
* `LiveShow.calibrated` and `LiveShow.mean`: extrapolate from
  precise results on reference tabs, concluding detector defect
  estimate and comparator stress cancellation up to passing.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov

set_option autoImplicit false

open scoped Dominance StableAttractors.Price
open Beam Gauge Filter Stat Tay Roll
open scoped Accelerate
attribute [local instance] Run.curr slot_nonempty finite_mat4

/-! ## A product algebra for stencil comparisons

All at one House (= event). The four tabs give the full quantity, the
low-insertion one, the dry (zero-insertion) one, and the collection of
stencil samples. We track three prices: the quantity itself; departure
from dry (crude); failure of match = the stencil gap (fine).
-/

variable [Run]

/-- Stencil weights (`p`) and gap budget (`c`) for comparison at one event. -/
structure House where
  p : ℋ Rack
  c : ℋ ℝ
  soft : SoftRack p
  budget (t : Tab) : N.g.Dom ((N.val ^ t.drop)^2) c

section
variable {H : House} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Tab comparison with weight `b`, for use with `bits`. -/
structure Settle (H : House) (f : ℋ (Tab → E)) (b : ℋ ℝ) : Prop where
  cost (t : Tab) : N.g.Dom (f t) b
  fee (t : Tab) : N.g.Dom (f t - f .dry) (N.val ^ t.drop * b)
  fine : N.g.Dom (gap H.p f) (H.c * b)

namespace Settle
variable {a b : ℋ ℝ} {f g : ℋ (Tab → E)}

lemma const {x : ℋ E} (h : N.g.Dom x b) : Settle H (fun _ => x) b :=
  ⟨fun _ => h, fun _ => by simp only [sub_self]; exact .zero,
    by simp only [gap_const]; exact .zero⟩

lemma add (h : Settle H f b) (k : Settle H g b) : Settle H (fun t => f t + g t) b := by
  refine ⟨fun t => (h.cost t).add (k.cost t), fun t => ?_, ?_⟩
  · simp only [add_sub_add_comm]
    exact (h.fee t).add (k.fee t)
  · exact (h.fine.add k.fine).congr (Ev.all (map_add (gap H.p) f g).symm)

lemma clm (h : Settle H f b) (L : E →L[ℝ] F) : Settle H (fun t => L (f t)) b :=
  ⟨fun t => (h.cost t).clm L,
    fun t => by simpa only [map_sub] using (h.fee t).clm L,
    (h.fine.clm L).congr (Ev.all (gap_map H.p L.toLinearMap f).symm)⟩

variable {J : Type} [Fintype J]

lemma sum {u : ℋ (Tab → J → E)} (h : ∀ j, Settle H (fun t => u t j) b) :
    Settle H (fun t => ∑ j, u t j) b := by
  conv => enter [2, c]; rw [← Finset.sum_fn]
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ (fun v => Settle H v b) (fun _ _ => add) (.const .zero) fun j _ => h j

lemma entry {u : ℋ (Tab → J → E)} (h : Settle H u b) (j : J) :
    Settle H (fun t => u t j) b :=
  h.clm (ContinuousLinearMap.proj j)

lemma pi {u : ℋ (Tab → J → E)} (h : ∀ j, Settle H (fun t => u t j) b) : Settle H u b :=
  ⟨fun t => .pi fun j => (h j).cost t,
    fun t => .pi fun j => (h j).fee t, .pi fun j => by simp only [gap_apply]; exact (h j).fine⟩

lemma congr (h : Settle H f b) (he : Ev (f = g)) : Settle H g b := by
  refine ⟨fun t => (h.cost t).congr ?_, fun t => (h.fee t).congr ?_, h.fine.congr ?_⟩ <;>
    evt [he] with he <;> rw [he]

variable {R : Type} [RCLike R] {u v : ℋ (Tab → R)}

/-- Product rule for stencil comparison. For the gap the nonlinear remainder
costs two deviations, fitting our house budget. -/
lemma mul (h : Settle H u a) (k : Settle H v b) :
    Settle H (fun t => u t * v t) (a * b) := by
  have product_rule (t : Tab) {p : ℋ ℝ} {x y : ℋ R}
      (hx : N.g.Dom x (p*a)) (hy : N.g.Dom y (p*b)) :
      N.g.Dom (u t * y + x * v .dry) (p * (a*b)) := by
    dominance only [h.cost t, hy, hx, k.cost .dry]
  refine ⟨fun t => (h.cost t).mul (k.cost t), fun t => ?_, ?_⟩
  · refine (product_rule t (h.fee t) (k.fee t)).congr ?_
    evt []; rw [mul_sub, sub_mul, sub_add_sub_cancel]
  · refine Dom.congr ?_ (Ev.all (gap_bilin H.p (LinearMap.mul ℝ R) u v).symm)
    refine (product_rule .dry h.fine k.fine).add (H.soft.dom fun t => ?_)
    change N.g.Dom ((u t - u .dry) * (v t - v .dry)) _
    dominance only [H.budget t, h.fee t, k.fee t]

lemma premul (h : Settle H u 1) (k : Settle H v b) :
    Settle H (fun t => u t * v t) b := by simpa using h.mul k

lemma postmul (h : Settle H u b) (k : Settle H v 1) :
    Settle H (fun t => u t * v t) b := by simpa using h.mul k

end Settle

end

namespace Settle

variable {H : House} {g : ℋ (Jt ℝ)} (hg : Chord g)
  {w : ℋ (Tab → Jt ℝ)} (hw : Settle H w 1)

include hg hw

lemma settled_beta (j k : Tay.Slot) (r s : Fin 4) :
    Settle H (fun t => beta g (w t) j k r s) 1 := by
  unfold beta
  refine .add (.const ((hg.q_sym j k).val.entry₂ r s))
    (premul (.const (.const _)) (.sum fun i => (hw.entry i).postmul ?_))
  exact .const ((hg.t_sym i j k).val.entry₂ r s)

lemma settled_alpha (j : Tay.Slot) (r s : Fin 4) :
    Settle H (fun t => alpha g (w t) j r s) 1 := by
  unfold alpha
  refine .add (.const ((hg.l_sym hg j).val.entry₂ r s))
    (.sum fun i => (hw.entry i).postmul ?_)
  exact .add (.const ((hg.q_sym i j).val.entry₂ r s))
    (settled_beta hg hw i j r s)

variable {J : ℋ (Tab → Jt ℂ)} {b : ℋ ℝ} (hJ : Settle H J b)
include hJ

lemma sharp : Settle H (fun t => sharp g (w t) (J t)) b := by
  refine .pi fun r => .pi fun s => ?_
  simp only [sharp_entry]
  exact .sum fun j => (hJ.entry j).postmul ((settled_alpha hg hw j r s).clm Complex.ofRealCLM)

lemma watt : Settle H (fun t => watt g (w t) (J t)) (b^2) := by
  refine .pi fun r => .pi fun s => ?_
  simp only [watt_entry, sq]
  refine .sum fun j => .sum fun k =>
    postmul (premul (.const (.const _)) ?_) (settled_beta hg hw j k r s)
  have hk := (hJ.entry k).clm Complex.conjCLE.toContinuousLinearMap
  exact ((hJ.entry j).mul hk).clm Complex.reCLM

end Settle

/-! ## Stencil comparison for the metric jet -/

lemma sup_off {w : ℋ Met} {a b q : ℝ} (hp : Packet a b w)
    (h : ∀ x : ℋ (X 4), Ev (x ≠ 0) → N.Bd q (w x)) : Cost a b .sup q w := by
  refine voiceD_sup (I := Unit) (fun _ => hp) fun x hx => ?_
  simp only [rss_unique]
  dominance only [h x hx]

lemma sample_cost (k : Mass.Index) : Cost 0 0 .sup radExp (sampleCell k).g := by
  have h := sample_variation k
  unfold Variation at h
  exact sup_off (.of_sym h.per_g h.zero radExp le_rfl (by simpa using h.metric))
    (fun x hx => by dominance only [(h.metric x hx).val, nfreq])

/-- Wavelength-scaled symmetrized insertion jet. -/
def socket [Trial] (y : X 4) : Met →ₗ[ℝ] Jt ℝ := (symj_linear.mk' _).comp (tap y)

lemma socket_cost {b e : ℝ} {m : Mode} {w : ℋ Met}
    (h : Cost 0 b m e w) (i : Tay.Slot) :
    Cost 0 b m (e + (b-1) * deg i) (fun y => socket y w i) := by
  have ht (j k : Fin 4) :
      Cost 0 b m (e + (b-1) * deg i) (fun y => tap y w (i.1, j, k)) := by
    have hl : Cost 0 b m (e + b * deg i) (fun y => jetop y w (i.1, j, k)) :=
      Price.jetop h (.const _) (.const _) (i.1, j, k)
    exact (hl.smul (tick_mag.pow (deg i)).bd).up (by linarith only)
  refine (((ht i.2.1 i.2.2).add (ht i.2.2 i.2.1)).mul_real 2⁻¹).congr (Ev.all ?_)
  intro
  funext y
  exact (div_eq_inv_mul _ _).symm

lemma socket_value {b : ℝ} {w : ℋ Met} (h : Packet 0 b w)
    {i : Tay.Slot} (hi : deg i = 0) (y : ℋ (X 4)) :
    Ev (socket y w i = Tay.sym (w y) i.2.1 i.2.2) := by
  have hw : i.1.word = [] := List.length_eq_zero_iff.mp hi
  evt [h.jetop_eq] with he
  change symj (Tay.scale tick (jetop y w)) i = _
  simp [he, symj, Tay.sym, mat, atx, Tay.jet, Tay.scale, deg, hw]

/-- Positive-order component: dyadic slice costs have one derivative to spare. -/
lemma Hiss.socket_read {e : ℝ} {v : ℋ Met} (h : Hiss e v)
    {i : Tay.Slot} (hd : 1 ≤ (deg i : ℝ)) :
    Cost 0 Iexp .slice (e-1) (fun y => socket y v i) := by
  obtain ⟨s, f, hc, he, hh⟩ := h
  refine Cost.congr (Cost.sum (u := fun j y => socket y (f j) i) hc fun j hj => ?_) ?_
  · obtain ⟨b, _, hb, _, hg⟩ := hh j hj
    exact (socket_cost hg i).mono le_rfl hb (by nlinarith only [hd, hb.trans I_one.le])
  · evt [he] with he
    funext y
    rw [he, map_sum, Finset.sum_apply, Finset.sum_apply]

variable {τ : ℝ}

section
omit [Run]
variable [Trial]

/-- The actual metric knob at each tab. Passed into the actual wave/stress
equations without symmetrizing; the detectors themselves only see the
symmetric part. -/
def knob (τ : ℝ) (x : Input) : Tab → Met
  | .dry => 0
  | .test k => (sampleCell k).g
  | .low => (lowCell τ x.1).g
  | .full => material x

def plug (τ : ℝ) (x : Input) (y : X 4) (t : Tab) := socket y (knob τ x t)

lemma plug_dry (x : Input) (y : X 4) : plug τ x y .dry = 0 := map_zero _

lemma plug_gap (x : Input) (y : X 4) (p : Rack) (i : Tay.Slot) :
    gap p (plug τ x y) i =
      stepSize • socket y (needle τ x) i -
        ∑ k, p k • socket y (sampleCell k).g i := by
  rw [gap_eval, plug_dry]
  have full_knob : knob τ x .full - knob τ x .low = high τ x := rfl
  simp only [plug, ← map_sub, full_knob, needle_eq, map_smul, sub_zero,
    Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
  rfl

lemma sample_sym (k : Mass.Index) {y : X 4} (hy : y ≠ 0) :
    Tay.sym ((sampleCell k).g y) = stepSize • stencil k := by
  change Tay.sym (stepSize • (dab k).g y) = _
  rw [dab_metric, ite_eq_right hy]
  funext i j
  simp only [Tay.sym, Pi.smul_apply, stencil_symm k j i, add_self_div_two]

lemma stencil_exact (x : Input) (y : X 4) (hy : y ≠ 0) (i j : Fin 4) :
    stepSize • Tay.sym (needle τ x y) i j =
      ∑ k, houseRack τ x y k • Tay.sym ((sampleCell k).g y) i j := by
  rw [← stencil_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum,
    sample_sym _ hy, houseRack]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

end

namespace Ticket
variable [Cut] {s : ℋ (Studio τ)} {x : ℋ Input} (h : Ticket s x)
include h

lemma knob_cost (t : Tab) : Cost 0 Iexp .sup radExp (knob τ x t) := by
  cases t with
  | dry => exact .zero
  | test k => exact (sample_cost k).band_mono le_rfl I_nn
  | low =>
    exact (h.feeds.baseAt h.split.pos.le (h.split.hi.trans I_top)).band_mono le_rfl h.split.hi
  | full => exact h.material_cost

lemma plug_bd (t : Tab) (y : ℋ (X 4)) : N.g.Dom (plug τ x y t) (N.val^radExp) := by
  refine Dom.pi fun i => ((socket_cost (h.knob_cost t) i).up ?_).bd y |>.dom
  exact add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr I_one.le) (Nat.cast_nonneg _))

lemma house_fee (y : ℋ (X 4)) (k : Mass.Index) :
    N.g.Dom (houseRack τ x y k) (N.val ^ hush τ) :=
  (h.hiss.cost.bd y).dom.entry₂ _ _

lemma house_soft (y : ℋ (X 4)) : SoftRack (houseRack τ x y) :=
  fun k => (h.house_fee y k).trans (by dominance only [h.split.hush.2])

/-- Sharp plug comparison. Value component matches exactly. For derivative
components the high insertion already has the sharp slice price. -/
lemma plug_event : ∀ᶠ r in antenna,
    N.g.Dom (gap (houseRack τ x r.x) (plug τ x r.x)) (N.val ^ goalExp τ * r.b) := by
  refine (eventually_all.mpr (fun i => ?_)).mono fun r hi => Dom.pi hi
  by_cases hi : deg i = 0
  · filter_upwards [on_air] with r hr
    refine Dom.congr .zero ?_
    evt [hr, socket_value h.hiss.cost.packet hi r.x,
      Ev.forall_finite.mpr (fun k => socket_value (sample_cost k).packet hi r.x)] with hr hu hk
    simp only [plug_gap, hu, hk]
    rw [stencil_exact _ _ hr, sub_self]
  · have hd : 1 ≤ (deg i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
    filter_upwards [(antenna_cost.mp (h.hiss.socket_read hd)).2] with r hr
    simp only [plug_gap]
    refine Dom.sub ?_ (.sum _ fun k _ => ?_)
    · unfold goalExp
      dominance only [step_mag, hr]
    · have htest := (socket_cost (sample_cost k) i).bd r.x
      unfold goalExp
      dominance only [htest, hd, h.house_fee r.x k, r.ok]

end Ticket

/-! ## Detector comparison -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℋ (Tab → Wire → E)} {H : House}

lemma bits_settle (h : ∀ t, Row (f t) 1 ∧ Row (f t - f .dry) (N.val^t.drop))
    (hg : Row (gap H.p f) H.c) :
    ∀ᶠ r in bits Wire, Settle H (fun t => f t r.i) r.b := by
  filter_upwards [eventually_all.mpr (fun t => (h t).1.play),
    eventually_all.mpr (fun t => (h t).2.play), hg.play] with r ht hf hg
  exact ⟨by simpa only [one_mul] using ht, hf, by simpa only [gap_apply] using hg⟩

lemma settle_glitch (h : ∀ᶠ r in bits Wire, Settle H (fun t => f t r.i) r.b)
    (g : ℋ (Wire → E)) :
    (∀ t, Row (f t + g - (f .dry + g)) (N.val^t.drop)) ∧
      Row (gap H.p (fun t => f t + g)) H.c := by
  simp only [gap_eval, add_sub_add_right_eq_sub]
  exact ⟨fun t => row (h.mono fun _ hr => hr.fee t),
    show Row (gap H.p f) H.c from row (h.mono fun _ hr => by simp only [gap_apply]; exact hr.fine)⟩

end

def glitches [Trial] (s : Studio τ) (x : Input) (y : X 4) (t : Tab) :=
  glitch s.toStage (knob τ x t) (rollCall s x t) y

def readings [Trial] (s : Studio τ) (x : Input) (y : X 4) (t : Tab) :=
  meter s.b.g (knob τ x t) (rollCall s x t) y

/-- Input bounds for detector comparison at one event: background jet bound,
plug comparison and message comparison (`bits` tests ℓ² row cost).
Then propagate through sharp and watt vertices. For stress the final
summation over slots is paid by the ℓ² budget entering twice. -/
structure Inspection (H : House) (s : ℋ (Studio τ)) (x : ℋ Input) (y : ℋ (X 4)) : Prop where
  chord : Chord (panel s.b.g y)
  knob : Settle H (plug τ x y) 1
  bits : ∀ᶠ r in bits Wire, Settle H (fun t => report (rollCall s x t) y r.i) r.b

namespace Inspection
variable {H : House} {s : ℋ (Studio τ)} {x : ℋ Input} {y : ℋ (X 4)}
  (h : Inspection H s x y)
include h

lemma stress : N.g.Dom (gap H.p (readings s x y)) H.c := by
  unfold readings meter
  simp only [gap_sum]
  refine bit_sum (h.bits.mono fun r hr => Settle.fine ?_)
  exact (Settle.watt h.chord h.knob hr).congr (Ev.all (funext fun t => watt_mid ..))

lemma defect :
    (∀ t, Row (glitches s x y t - glitches s x y .dry) (N.val^t.drop)) ∧
      Row (gap H.p (glitches s x y)) H.c := by
  refine settle_glitch (f := fun t => alarm s.b.g (Cov.knob τ x t) (rollCall s x t) y) ?_
    (tick^2 • sendWeight s.toStage y)
  exact h.bits.mono fun r hr =>
    (Settle.sharp h.chord h.knob hr).congr (h.chord.valid.mono fun hv =>
      funext fun t => sharp_mid _ hv _)

end Inspection

namespace Ticket
variable [Cut] {s : ℋ (Studio τ)} {x : ℋ Input} (h : Ticket s x)
include h

lemma inspect {H : House} {y : ℋ (X 4)} (hy : Ev (y ≠ 0))
    (hp : N.g.Dom (gap H.p (plug τ x y)) H.c)
    (hb : ∀ d : Dr, Row (gap H.p (table s x d.word y)) H.c) :
    Inspection H s x y := by
  refine ⟨panel_chord h.ready.bg.climate hy, ⟨fun t => ?_, fun t => ?_, ?_⟩, ?_⟩
  · exact (h.plug_bd t y).trans (by dominance only [t.fee.1, t.small])
  · simp only [plug_dry, sub_zero]
    exact (h.plug_bd t y).trans (by dominance only [t.fee.1])
  · simpa using hp
  · filter_upwards [eventually_all.mpr (fun d => bits_settle (h.table_pair _ _) (hb d))] with r hr
    exact Settle.pi fun i => ((hr i.1).entry i.2.1).entry i.2.2

/-- Coarse: pointwise deviation of glitch. Here use unit budget on gaps. -/
lemma departure {y : ℋ (X 4)} (hy : Ev (y ≠ 0)) (t : Tab) :
    Row (glitches s x y t - glitches s x y .dry) (N.val^t.drop) := by
  let H : House := {
    p := houseRack τ x y
    c := 1
    soft := h.house_soft y
    budget u := by dominance only [u.small]
  }
  have hi : Inspection H s x y :=
    h.inspect hy
      (H.soft.dom fun u =>
        (h.plug_bd u y).trans (by change N.g.Dom _ 1; dominance only [u.fee.1, u.small]))
      (fun d => H.soft.row fun u => (h.table_pair _ _ u).1)
  exact hi.defect.1 t

/-- Sharp: stencil comparison in slice for both detectors. Here use sharp gap
budget with slice loss. -/
lemma comparison : ∀ᶠ r in antenna,
    N.g.Dom (gap (houseRack τ x r.x) (readings s x r.x)) (N.val ^ goalExp τ * r.b) ∧
      Row (gap (houseRack τ x r.x) (glitches s x r.x)) (N.val ^ goalExp τ * r.b) := by
  filter_upwards [on_air, h.plug_event,
    eventually_all.mpr (fun d : Dr => h.table_gap d.word)] with r hr hp hg
  let H : House := {
    p := houseRack τ x r.x
    c := N.val ^ goalExp τ * r.b
    soft := h.house_soft r.x
    budget t := by dominance only [h.split.twice t, r.ok]
  }
  have hi : Inspection H s x r.x := h.inspect hr hp hg
  exact ⟨hi.stress, hi.defect.2⟩

end Ticket

/-! ## Green light

Extrapolate the small errors from reference tabs (other than full)
to the full tab. For gas, do *not* extrapolate its response to high
insertions. Instead, use a forecast for comparison with stress:
this is the gas with the corresponding variations on reference tabs,
and is extended to the full tab by a pure stencil formula to have gap
zero. Will check the mismatch against target gas passes.
-/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℋ Rack} (hp : SoftRack p) {b : ℋ ℝ}
include hp

lemma SoftRack.recover {f : ℋ (Tab → E)} (hg : N.g.Dom (gap p f) b)
    (h : ∀ t, t ≠ .full → N.g.Dom (f t) b) : N.g.Dom (f .full) b := by
  simp only [gap_eval, sub_sub] at hg
  refine (hg.add ?_).congr (Ev.all (sub_add_cancel _ _))
  refine (h .low (by simp)).add (.sum _ fun k _ => ?_)
  simpa using (hp k).smul ((h (.test k) (by simp)).sub (h .dry (by simp)))

lemma SoftRack.recover_row {f : ℋ (Tab → Wire → E)} (hg : Row (gap p f) b)
    (h : ∀ t, t ≠ .full → Row (f t) b) : Row (f .full) b := by
  refine Cov.row ?_
  filter_upwards [hg.play, eventually_all.mpr fun t : {t // t ≠ Tab.full} =>
    (h t t.2).play] with r hg ht
  simp only [gap_apply] at hg
  exact hp.recover hg fun t h => ht ⟨t, h⟩

end

section
omit [Run]
variable [Trial]

def token (b : Cell) (j : Cell) : Met := Red.G b + Red.dG b j

def spread (b : Cell) (k : Mass.Index) : Met := token b (sampleCell k) - token b 0

def subscribe (k : Mass.Index) (v g : Met) : Met :=
  fun y => v y k.1 k.2 • g y

/-- Add-on to the low gas: sample variations times high metric coefficients. -/
def addon (s : Studio τ) (x : Input) : Met :=
  ∑ k, subscribe k (needle τ x) (spread s.b k)

/-- Forecast for the gas matching the stress. -/
def forecast (s : Studio τ) (x : Input) : Tab → Met
  | .dry => token s.b 0
  | .test k => token s.b (sampleCell k)
  | .low => token s.b (lowCell τ x.1)
  | .full => token s.b (lowCell τ x.1) + addon s x

lemma gap_forecast (s : Studio τ) (x : Input) (y : X 4) :
    gap (houseRack τ x y) (fun t => forecast s x t y) = 0 := by
  simp only [gap_eval, forecast, Pi.add_apply, addon, Finset.sum_apply, add_sub_cancel_left]
  exact sub_self _

end

lemma green_use {s : ℋ Stage} {j : ℋ Cell} {D : ℋ (ℤ → Spool)}
    (hg : Ev (Green s j D)) {y : ℋ (X 4)} (hy : Ev (y ≠ 0)) :
    Row (glitch s j.g D y) (N.val ^ greenExp) ∧
      N.g.Dom (meter s.b.g j.g D y + token s.b j y) (N.val ^ (-1.9 : ℝ)) := by
  refine ⟨Dom.of_le ?_, Dom.of_le ?_⟩
  · evt [hg, hy, nfreq] with hg hy he
    rw [Real.norm_of_nonneg (rss_nonneg _), ← he]
    exact (hg.glitch y hy).trans (le_abs_self _)
  · evt [hg, hy, nfreq] with hg hy he
    rw [← he]
    exact (hg.mean y hy).trans (le_abs_self _)

omit [Run] in
lemma Splits.green (h : Splits τ) : greenExp ≤ goalExp τ ∧ goalExp τ ≤ -1.9 := by
  unfold goalExp greenExp radExp
  constructor <;> price [h.hush.1, h.hush.2]

namespace LiveShow
variable [Cut] {s : ℋ (Studio τ)} {x : ℋ Input} (h : LiveShow s x)
include h

lemma reference {y : ℋ (X 4)} (hy : Ev (y ≠ 0)) (t : Tab) (ht : t ≠ .full) :
    Row (glitches s x y t) (N.val ^ greenExp) ∧
      N.g.Dom (readings s x y t + forecast s x t y) (N.val ^ (-1.9 : ℝ)) := by
  cases t with
  | dry =>
    obtain ⟨a, ha⟩ := h.banked
    refine ⟨(h.ready.dry.glitch_row hy).up ?_, (h.ready.dry.cancellation hy ha).trans ?_⟩
    · unfold greenExp
      dominance only [nfreq]
    · dominance only [tick_mag]
  | test k => exact green_use (h.test k) hy
  | low => exact green_use h.low hy
  | full => cases ht rfl

/-- Glitch estimates for comparator: rough by departure from dry,
sharp now by extrapolation from reference values. -/
public lemma calibrated :
    Calibrated s.toStage (material x) (whole s x) (goalExp τ) := by
  constructor
  · intro y hy
    have he := h.departure hy .full
    change Row (glitches s x y .full) tick
    simpa only [sub_add_cancel] using
      (he.up (show N.g.Dom _ tick by dominance only [Tab.small .full, tick_mag])).add
        ((h.reference hy .dry (by simp)).1.up (by unfold greenExp; dominance only [tick_mag]))
  · filter_upwards [on_air, h.comparison] with r hr hc
    change Row (glitches s x r.x .full) _
    exact (h.house_soft r.x).recover_row hc.2 fun t ht =>
      (h.reference hr t ht).1.up (by dominance only [h.split.green.1, r.ok])

lemma stress : ∀ᶠ r in antenna,
    N.g.Dom (readings s x r.x .full + forecast s x .full r.x) (N.val ^ (-1.9 : ℝ) * r.b) := by
  filter_upwards [on_air, h.comparison] with r hr hc
  refine (h.house_soft r.x).recover
    (f := readings s x r.x + (fun t => forecast s x t r.x)) ?_
    (fun t ht => (h.reference hr t ht).2.trans (by dominance only [r.ok]))
  simp only [map_add, gap_forecast, add_zero]
  exact hc.1.trans (by dominance only [h.split.green.2])

end LiveShow

/-- Sharper calibration at blank for line moments. -/
public lemma Fund.calibrate_blank {s : ℋ (Studio τ)} (h : Fund s) :
    Calibrated s.toStage (material 0) (whole s 0) (-3) := by
  have he [Cur] : whole s 0 = dye s.toStage := by funext i; rw [whole, LinearMap.map_zero, add_zero]
  simp only [he, LinearMap.map_zero]
  constructor
  · exact fun y hy => (h.ready.dry.glitch_row hy).up (by dominance only [nfreq, tick_mag])
  · filter_upwards [on_air] with r hr
    exact (h.ready.dry.glitch_row hr).up (by dominance only [nfreq, r.ok])

/-! ## True target

At full tab, the forecast gas is the low gas plus a sum of terms:
high metric stencil coefficient times variation on a sample.
That variation (`spread`) is slow, so each term passes by slice prices
on the coefficient (use a derivative's gain, dyad by dyad).

The comparator stress plus forecast is a packet through the hard
frequency; passes by the sharp estimate on the detector. Therefore
we can switch from forecast to low gas. The omitted high gas variation
also passes by smoothing. Thus we meet the whole target here. -/

/-- On a slow input (pure metric variation), dG is slow at the same cost. -/
lemma slow_gas {b : ℋ Cell} {a : ℋ Red.Anchor} (ha : Red.Banked a b)
    {j : ℋ Cell} (hj : Cost 0 0 .sup radExp j.g) (hz : Ev (j.β = 0)) :
    Cost 0 0 .sup radExp (Red.dG b j) := by
  let f : ℋ Met := Red.dG b j
  have hr (t : ℝ) (ht : 0 ≤ t) :
      Ev (Gear.Has per t f) ∧ N.Bd radExp (DSS.hnorm per t f) := by
    obtain ⟨K, hK, he⟩ := ha.dG_bound t ht
    have hu : Ev (Gear.Bd per t f (K * DSS.hnorm per (t+1) j.g)) := by
      evt [he, hz, hj.packet.zero, hj.packet.has (max (20 : ℝ) ⌈t⌉₊ + 1 : ℝ)] with he hz zo hc
      have hg := he.2 j (.inl hz) ⟨zo, hc⟩ (by rw [hz]; exact Gear.has_zero)
      rw [hz, Gear.norm_zero, add_zero] at hg
      exact hg.lower (by price)
    refine ⟨hu.mono And.left, ?_⟩
    dominance only [(show Ev (DSS.hnorm per t f ≤ _) from hu.mono And.right),
      Ev.all (DSS.hnorm_nonneg per t f), hK, hj.toSlice.toSlab.sob (t+1)]
  refine sup_off (.of_sob_upper le_rfl ((hr 0 le_rfl).1.mono And.left) radExp (fun t ht =>
    ⟨(hr t ht).1.mono And.right, (hr t ht).2.mono (by price)⟩)) ?_
  intro x hx
  obtain ⟨C, _, he⟩ := DSS.ub_embed 4 (Mat 4) 3 0 (by norm_num)
  obtain ⟨hg, hh⟩ := hr 3 (by norm_num)
  have : Ev (‖f x‖ ≤ C * DSS.hnorm per 3 f) := by
    evt [hg, hx]
    exact (he (hg.2.bd.ub (Nat.succ_pos _))).eval hx
  change N.Bd radExp (f x)
  dominance only [this, hh]

lemma subscribe_cost {b e : ℝ} {v f : ℋ Met}
    (hv : Cost 0 b .slice e v) (hf : Cost 0 0 .sup radExp f) (k : Mass.Index) :
    Cost 0 b .slice (radExp + e) (subscribe k v f) := by
  let L : Mat 4 →L[ℝ] ℝ := (ContinuousLinearMap.proj k.2 : X 4 →L[ℝ] ℝ).comp (.proj k.1)
  exact Price.clmField (hv.clm L) (hf.clm (ContinuousLinearMap.lsmul ℝ ℝ).flip)

variable [Cut]

lemma subscribe_pass {e : ℝ} (he : e < 0) {v f : ℋ Met} (hv : Hiss e v)
    (hf : Cost 0 0 .sup radExp f) (k : Mass.Index) (g : ℋ Met) :
    Pass g (subscribe k v f) := by
  obtain ⟨s, u, hc, heq, hu⟩ := hv
  refine Pass.congr (Pass.sum (a := fun i => subscribe k (u i) f) hc fun i hi => ?_) ?_
  · obtain ⟨b, hb, hb', _, hi⟩ := hu i hi
    refine Pass.direct _ hb (subscribe_cost hi hf k).toSlab ?_
    rw [max_eq_right (sub_nonpos.mpr (hb'.trans I_one.le))]
    price only [hb, he]
  · evt [heq] with heq
    funext y
    rw [heq]
    simp only [Finset.sum_apply, subscribe, Finset.sum_smul]

namespace LiveShow
variable {s : ℋ (Studio τ)} {x : ℋ Input} (h : LiveShow s x)
include h

lemma spread_cost (k : Mass.Index) : Cost 0 0 .sup radExp (spread s.b k) := by
  simp only [spread, token, add_sub_add_left_eq_sub]
  obtain ⟨a, ha⟩ := h.banked
  exact (slow_gas ha (sample_cost k) (Ev.all (smul_zero ..))).sub (slow_gas ha Cost.zero (Ev.all rfl))

lemma correction : Packet 0 Iexp (addon s x) ∧ Pass s.b.g (addon s x) := by
  unfold addon
  rw [← Finset.sum_fn]
  refine Finset.sum_induction_nonempty _ (fun z => Packet 0 Iexp z ∧ Pass s.b.g z)
    (fun _ _ a b => ⟨a.1.add b.1, a.2.add b.2⟩) (Finset.univ_nonempty (α := Mass.Index)) fun k _ => ?_
  exact ⟨(subscribe_cost h.hiss.cost.toSlice (h.spread_cost k) k).packet,
    subscribe_pass h.split.hush.2 h.hiss (h.spread_cost k) k _⟩

/-- Stress estimate for the comparator. Takes two inputs from gas smoothing:
packet through low cutoff and passing of the tail. -/
public lemma mean (hp : Packet 0 τ (Red.G s.b + Red.dG s.b (lowCell τ x.1)))
    (ht : Pass s.b.g (Red.dG s.b (Inlet.cell x.1) - Red.dG s.b (lowCell τ x.1))) :
    Pass s.b.g (gauge s.b.g (material x) (whole s x) + Red.G s.b + Red.dG s.b (Inlet.cell x.1)) := by
  obtain ⟨ha, hb⟩ := h.correction
  have hf : Packet 0 1 (forecast s x .full) :=
    ((hp.mono le_rfl h.split.hi).add ha).mono le_rfl I_one.le
  have hc : Cost 0 1 .slice (-1.9) (gauge s.b.g (material x) (whole s x) + forecast s x .full) := by
    refine antenna_cost.mpr ⟨h.gauge_packet.add hf, ?_⟩
    filter_upwards [on_air, h.stress] with r hr hm
    refine hm.congr ?_
    evt [hr, h.airplay.reception h.ready.bg.climate] with hr hg
    rw [Pi.add_apply, (hg _ hr).reading]
    rfl
  -- `gauge + forecast` passes; replace forecast by true target.
  refine ((Pass.direct _ zero_le_one hc.toSlab (by norm_num [radExp])).add (ht.sub hb)).congr ?_
  evt []
  rw [forecast, token]
  abel

end LiveShow

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov
