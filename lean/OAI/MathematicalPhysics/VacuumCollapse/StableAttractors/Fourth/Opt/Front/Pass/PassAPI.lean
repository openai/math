module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Pass.Pass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Assembly -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Install -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice

-- internal

/-!
# Preparing a panel from through-sheet axis matching

Proof of the protocol in `Pass`: a readable venue (with aperture
estimates) suffices to prepare every chart request, and in crossings
we can additionally calibrate directions near any point of strong
force.

* Price the shutter, even through stencils. Get `Path.setup`.
* At a `Focus`, estimate the transition to tape through the hem.
* Make the `Lift.Stripe`: phase mismatch is quadratic even under
  differentiation with the parabolic costs; a key Taylor argument
  transverse to the axis sheet (`Focus.radial`).
* Read off the panel result. Estimate the through-ribbon directions
  of a strong crossing (`Close.calibrate`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Pass

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section

-- begin internal

open Ep (K H rates shutter)
open Set ER Ribbon Kit Assembly Axial Filter Topology
open scoped Accelerate

section
open scoped Dominance
variable [Epoch] {R : Region} {j : Task}

/-- A requested panel. -/
structure Path (o : Office R j) (v : ℋ Site)
    (V : ℋ (Set (X 4))) (s : ℋ Shape) : Prop extends
    March o v s, Valid o, Readable R j v V, Request o v V s where
  installed : Ep.Fill.Installed R

variable [Ladder] {o : Office R j} {v : ℋ Site} {V : ℋ (Set (X 4))}
  {s : ℋ Shape} {x y z : ℋ (X 4)}

structure Actual (o : Office R j) (v : ℋ Site)
    (V : ℋ (Set (X 4))) (s : ℋ Shape) : Prop extends Path o v V s where
  actual : Ev (v.dummy = false)

structure Spot (o : Office R j) (v : ℋ Site) (V : ℋ (Set (X 4))) (s : ℋ Shape)
    (x : ℋ (X 4)) : Prop extends Actual o v V s where
  dom : Ev (x ∈ s.dom)

local notation "P" => (Office.panel o v s)
local notation "χ" => (Frame.Pack.χ (Warp.Panel.toPack P))
local notation "ℓ" => (Deck.ℓ (Frame.Pack.toDeck (Warp.Panel.toPack P)))
local notation "μ" => (Lift.middle P)
local notation "ξ" => (Lift.read R P v.lens)
local notation "ν" => (Lift.ratio R P v.lens)
local notation "F" => (read R j v)
local notation "τ" => (Lift.transverse P)
local notation "L" => (light R)
local notation "B" => (Office.B o)
local notation "J" => (Ledger.loss B)
local notation "S" => (Case.s (R.roster v.lens))

/-! ## Pricing the shutter

The width choice even pays for stencil clearance. In particular
we get `Path.off`, hence `Path.setup`, even before we have verified
the stripe estimates.
-/

omit [Ladder] in
lemma Spot.place_clear (h : Spot o v V s x) : Clear R j v (s.q x) :=
  h.clear _ (by evt [h.venue, h.dom] with g e; exact g e) h.actual

omit [Ladder] in
lemma shutter_ok : Ev (0 < shutter) ∧ K.Mag (-Ep.a * Ep.dr) shutter :=
  ⟨.all (Real.rpow_pos_of_pos H.pos _), by dominance⟩

lemma save : K.g.Dom L⁻¹ (shutter ^ 2) := by
  cases R <;> simp only [light, reduceCtorEq, ↓reduceIte] <;> dominance only

lemma Spot.label_bound (h : Spot o v V s x) (hn : Ev (near R j v.a (s.q x))) :
    K.g.Dom (x 0) shutter := by
  obtain ⟨a, e⟩ := h.place_clear.centered hn
  have zero : Ev (innerRange 0) := by
    unfold innerRange; evt [shutter_ok.1] with p
    rw [abs_zero]; positivity
  have cmp := (h.active a).compare x 0 h.dom zero
  simp only [sub_zero, dist_eq_norm] at cmp
  have bound : K.g.Dom (v.ν * x 0) shutter :=
    (cmp.clm (Axes.coord 0)).trans (by
      apply e.norm.add
      change K.g.Dom (ℓ ^ 3) _
      dominance only [h.waist_prices])
  dominance only [h.label, bound]

lemma Actual.shutter_cost (h : Actual o v V s) : K.g.Dom (P).w shutter ∧
    Ev (shutter ≤ (P).w ∧ ∀ z ∈ s.dom, near R j v.a (s.q z) → |z 0| ≤ (P).w) := by
  obtain ⟨c, hc, hu⟩ := Gauge.Dom.uniform (x := fun z : X 4 => z 0) (a := fun _ => shutter)
    (p := fun z => z ∈ s.dom ∧ near R j v.a (s.q z)) (G := K.g)
    fun z hz => Spot.label_bound ⟨h, hz.mono (·.1)⟩ (hz.mono (·.2))
  have paid : Ev (‖(P).w‖ ≤ c * |shutter| ∧ shutter ≤ (P).w ∧
      ∀ z ∈ s.dom, near R j v.a (s.q z) → |z 0| ≤ (P).w) := by
    change Ev (‖v.width s‖ ≤ _ ∧ shutter ≤ v.width s ∧ ∀ z ∈ s.dom, _ → |z 0| ≤ v.width s)
    evt [h.actual, h.width, shutter_ok.1, hu] with d e pos u
    rw [e, Pass.width, ite_eq_right (by simp [d])]
    let T := insert shutter {m | ∃ z ∈ s.dom, near R j v.a (s.q z) ∧ m = |z 0|}
    have b : ∀ m ∈ T, m ≤ c * |shutter| := by
      rintro m (rfl | ⟨z, hz, g, rfl⟩)
      · rw [abs_of_pos pos]; exact le_mul_of_one_le_left pos.le u.1
      · exact u.2 z ⟨hz, g⟩
    have bd : BddAbove T := ⟨_, fun _ hm => b _ hm⟩
    have mem : shutter ∈ T := Or.inl rfl
    have low := le_csSup bd mem
    exact ⟨(Real.norm_of_nonneg (pos.le.trans low)).le.trans (csSup_le ⟨_, mem⟩ b),
      low, fun z hz n => le_csSup bd (Or.inr ⟨z, hz, n, rfl⟩)⟩
  exact ⟨hc.apply (paid.mono (·.1)), paid.mono (·.2)⟩

lemma Path.shutter_size (h : Path o v V s) :
    K.Mag (-Ep.a * Ep.dr) (P).w ∧ Ev (0 < (P).w) := by
  have e : K.g.Dom (P).w shutter ∧ Ev (shutter ≤ (P).w) := by
    rcases split_dummy v with d | d
    · obtain ⟨cost, g⟩ := Actual.shutter_cost ⟨h, d⟩
      exact ⟨cost, g.mono (·.1)⟩
    · have eq : Ev (shutter = (P).w) := by
        evt [d, h.width] with d w; change shutter = v.width s
        rw [w, Pass.width, ite_eq_left d]
      exact ⟨.congr .refl eq, eq.mono (·.le)⟩
  exact ⟨by dominance only [e, shutter_ok], e.2.mp (shutter_ok.1.mono fun p => p.trans_le)⟩

namespace Spot

variable (h : Spot o v V s x)
include h

lemma watch (hm : K.Negl (y - (P).host.y x)) :
    Ev (y ∈ R.seen → |x 0| ≤ (P).w) := by
  refine Ev.imp_iff.mpr fun hy => ?_
  evt [h.dom, h.shutter_cost.2, h.place_clear.stencil y hm hy] with e g n
  exact g.2 x e n

lemma sees (r : R = .interior) (hm : K.Negl (y - (P).host.y x)) :
    Profile.sees y ∧ Ev ((P).w < |x 0| → y ∉ Region.interior.seen) := by
  obtain ⟨_, _, pos, stencil⟩ := (h.place x h.dom).stencil
  have g := ((stencil (s.q x) (by simpa using pos.mono (·.le)) y hm).2 r).2
  subst R
  exact ⟨g.imp_right And.left, (h.watch hm).mono fun g lt hy => lt.not_ge (g hy)⟩

lemma lift : Ev (Lift.Spot R P v.lens x) := by
  have basics := h.place_clear.ambient
  have dry : Ev (¬ Lift.hit R P x → x ∈ interior {z | ¬Lift.hit R P z}) := by
    evt [basics, h.shape, h.dom] with g a e
    intro hz
    exact mem_interior_iff_mem_nhds.mpr <| (a.smooth _ e).continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp (g.2.2.2.2 hz))
  by_cases hit : Ev (Lift.hit R P x)
  · evt [hit, basics, dry, (h.place_clear.record hit).tape,
      h.watch (y := (P).host.y x) (by simp only [sub_self]; dominance only)] with e g d t w
    exact ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, d, fun _ =>
      ⟨t.2.1, t.2.2.1, w e, t.2.2.2⟩⟩
  · evt [Ev.not_iff.mpr hit, basics, dry] with e g d
    exact ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, d, fun hz => (e hz).elim⟩

end Spot

omit [Ladder] in
lemma Actual.act_eq (h : Actual o v V s) : Ev ((P).act.g = R.actual) :=
  h.actual.mono (fun e => ite_eq_right (by simp [e]))

lemma Path.off (h : Path o v V s) :
    Ev (∀ z ∈ (P).dom, (P).w < |z 0| →
      (P).act.g ((P).host.y z) = (P).host.g ((P).host.y z)) := by
  refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun e => Ev.imp_iff.mpr fun far => ?_
  rcases split_dummy v with d | d
  case inr =>
    evt [d] with d
    rw [show (P).act.g = R.host from ite_eq_left d]; rfl
  have g : Spot o v V s z := ⟨⟨h, d⟩, e⟩
  have avoid : Ev (∀ y ∈ Metric.closedBall ((P).host.y z) Ep.glossRad, y ∉ R.seen) := by
    refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
    simp only [Metric.mem_closedBall, dist_eq_norm] at hy
    evt [far, g.watch (y := y) (by dominance only [hy, Ep.glossRad_negl])] with f w
    exact fun yt => f.not_ge (w yt)
  evt [g.act_eq, g.lift, h.installed.off, avoid] with eq a e avoid
  rw [eq]
  exact e _ a.visible (disjoint_left.mpr fun _ => avoid _)

lemma Path.setup (h : Path o v V s) : Lift.SetUp B R P :=
  h.pave h.off

/-! ## Focusing in an aperture -/

def rest [Cur] (R : Region) (j : Task) (v : Site) (diag : X 2) (z : X 4) :=
  xx (read R j v z) - diag * X.tail (X.tail z)

/-- A focus with a choice of the diagonal part of the transition
as in `Aperture.high`. -/
structure Focus (o : Office R j) (v : ℋ Site) (V : ℋ (Set (X 4))) (s : ℋ Shape)
    (x : ℋ (X 4)) (diag : ℋ (X 2)) : Prop extends Spot o v V s x where
  focus : Ev (Lift.focus R (o.panel v s) v.lens x)
  diag_ok : K.g.Dom diag 1
  high (z : ℋ (X 4)) : Ev (dist z (s.q x) ≤ (Real.sqrt (light R))⁻¹) →
      K.g.Sym ⊤ (read R j v) z (fun _ => light R) 1 ∧
      K.g.Drift ⊤ (rest R j v diag) z (fun _ => light R) (j.d v.a (s.q x 0) ^ (0.6 : ℝ))

omit [Ladder] in
lemma Spot.focus (h : Spot o v V s x) (f : Ev (Lift.focus R P v.lens x)) :
    ∃ diag, Focus o v V s x diag := by
  obtain ⟨d, ok, high⟩ := ((h.place_clear.record (f.mono (·.1))).focused (f.mono (·.2))).high
  exact ⟨_, h, f, ok, high⟩

variable {diag : ℋ (X 2)}

local notation "d" => (Frame.Pack.d (Warp.Panel.toPack P) x)
local notation "δ" => (Span.d S (ξ x 3))
local notation "T" => (Span.ti S (ξ x 3))
local notation "m" => (‖xx (ξ x)‖)

namespace Focus
variable (h : Focus o v V s x diag)
include h

section
omit [Ladder]

lemma spot : Spotted R j v (s.q x) :=
  h.place_clear.record (h.focus.mono (·.1))

lemma aperture : Aperture R j v (s.q x) :=
  h.spot.focused (h.focus.mono (·.2))

lemma active_eq : Ev (v.active = true) :=
  h.spot.tape.mono (·.1)

lemma hemmed : Hemmed o v V s :=
  h.active h.active_eq

lemma depths : K.g.Dom δ d ∧ K.g.Dom d δ :=
  ⟨h.spot.depth.1.congr_right (h.d_eq h.dom), h.spot.depth.2.congr (h.d_eq h.dom)⟩

lemma d_size : Ev (0 < d) ∧ K.g.Dom d 1 ∧ K.g.Dom d⁻¹ j.heavy := h.d_cost h.dom

lemma ti_tape (i) :
    K.g.Dom (χ i * (P).T (x 1) i) (T i) ∧
    K.g.Dom (d ^ (0.6 : ℝ)) (T i) ∧ K.g.Dom (T i) 1 := by
  have eq : Ev (T i = δ ^ (0.5 - Wedge.αs rates i)) := by cases R <;> exact .all rfl
  have pos : Ev (0 < δ) := .all (Real.exp_pos _)
  refine ⟨(h.gain h.dom i).1.2.trans ?_, ?_, ?_⟩ <;>
    dominance only [eq, pos, h.depths, h.d_size, h.alpha i]

lemma chi_ok (i) : Ev (0 < χ i) ∧ K.g.Dom (χ i) 1 ∧ K.g.Dom (χ i)⁻¹ j.heavy := by
  exact ⟨h.T_pos.1.mono (· i), (h.gain h.dom i).2.1,
    by dominance only [h.d_size, h.gain h.dom i]⟩

lemma ratio_eq : Ev (ν = v.ν) := by
  evt [h.spot.tape, h.waist_prices.1] with e hp
  change 0 < v.ℓ at hp
  have b : (S).B = Ep.diffB := by cases R <;> rfl
  have pos : 0 < Ep.diffB := Real.rpow_pos_of_pos H.pos _
  change v.ν / (Ep.diffB * v.ℓ ^ 2) * ((S).B * (S).ℓ ^ 2) = _
  rw [b, ← e.2.2.1, div_mul_cancel₀]
  positivity

lemma ratio_mag : K.Mag 0 ν := by dominance only [h.label, h.ratio_eq]

lemma size : Ev (|ξ x 0| ≤ 7.2 * shutter ∧ m ≤ 0.95 * Ep.R0 ^ (-0.1 : ℝ)) := by
  cases R <;> exact h.focus.mono (·.2)

lemma cmp :
    K.g.Dom (X.cons (ν * x 0 - ξ x 0) (τ x)) (m + ℓ ^ 3) := by
  have e : Ev (innerRange (ξ x 0)) := by
    evt [h.size, shutter_ok.1] with e p
    unfold innerRange; exact e.1.trans (by linarith only [p])
  have g := h.hemmed.compare x (ξ x 0) h.dom e
  simp only [dist_eq_norm] at g
  refine Gauge.Dom.congr (g.trans ?_) ?_
  · refine h.aperture.attention.norm.add ?_
    change K.g.Dom (ℓ ^ 3) (m + ℓ ^ 3)
    dominance only [h.waist_prices]
  · evt [h.ratio_eq] with e; rw [e]; rfl

lemma transverse : K.g.Dom (τ x) (m + ℓ ^ 3) :=
  .pi fun i => h.cmp.clm (Axes.coord i.succ)

end

lemma ibound (hy : K.g.Dom (y 0 - x 0) L⁻¹) :
    Ev (innerRange (v.ν * y 0)) := by
  have near : K.g.Dom (ν * x 0 - ξ x 0) (m + ℓ ^ 3) := h.cmp.clm (Axes.coord 0)
  have drift : K.g.Dom (ν * y 0 - ξ x 0) (shutter ^ 2) := by
    rw [show (fun [Cur] => ν * y 0 - ξ x 0) =
      (fun [Cur] => ν * (y 0 - x 0) + (ν * x 0 - ξ x 0)) by funext; ring]
    apply Gauge.Dom.add
    · dominance only [hy, save (R := R), h.ratio_mag]
    · dominance only [near, h.size.mono (·.2), h.waist_prices, shutter_ok]
  have small : Ev (|ν * y 0 - ξ x 0| ≤ shutter / 5) := by
    dominance only [drift, shutter_ok]
  evt [h.ratio_eq, h.size, small] with eq sz e
  rw [← eq]
  unfold innerRange
  rw [← sub_add_cancel (ν * y 0) (ξ x 0)]
  refine (abs_add_le ..).trans ((add_le_add e sz.1).trans ?_)
  linarith only

end Focus

/-! ## Hem geometry

`Reach` is a packet of physical displacements (in particular, the
angular displacement here already includes χ). Even in short crossings
the hem has this physical room.
-/

structure Reach (o : Office R j) (v : ℋ Site) (s : ℋ Shape)
    (x z : ℋ (X 4)) : Prop where
  label : K.g.Dom (z 0 - x 0) (light R)⁻¹
  time : K.g.Dom (z 1 - x 1) (light R)⁻¹
  side (i) : K.g.Dom ((z (screen i) - x (screen i)) * (o.panel v s).χ i) (light R)⁻¹

local notation "reach" => (Reach o v s x)

namespace Reach
omit [Ladder]

lemma self : reach x := by
  constructor
  · simp only [sub_self]; exact Gauge.Dom.zero
  · simp only [sub_self]; exact Gauge.Dom.zero
  · intro; simp only [sub_self, zero_mul]; exact Gauge.Dom.zero

lemma chord (g : reach z) (hy : Ev (y ∈ segment ℝ x z)) : reach y := by
  have bd (i) : K.g.Dom (y i - x i) (z i - x i) := by
    refine Gauge.Dom.refl.mono_left ?_
    evt [hy] with e
    obtain ⟨a, b, ha, hb, eq, pt⟩ := e
    exact norm_sub_le_of_mem_segment ⟨a, b, ha, hb, eq, congrFun pt i⟩
  exact ⟨(bd _).trans g.label, (bd _).trans g.time,
    fun i => ((bd _).mul_right _).trans (g.side i)⟩

lemma transverse (g : reach z) : K.g.Dom (τ z - τ x) L⁻¹ := by
  refine Gauge.Dom.pi fun i => (g.side i).congr (.all ?_)
  intro
  rw [screen.eq_succ i]
  change _ = χ i * (z i.succ.succ - s.mid i) - χ i * (x i.succ.succ - s.mid i)
  ring

lemma middle (g : reach z) (ht : K.g.Dom (τ x) L⁻¹) :
    reach (μ z) := by
  refine ⟨g.label, g.time, fun i => ?_⟩
  refine (ht.clm (Axes.coord i)).neg.congr (.all ?_)
  intro
  rw [screen.eq_succ i]
  change -(χ i * (x i.succ.succ - s.mid i)) = (s.mid i - _) * _
  ring

end Reach

lemma within {E : Type} [SeminormedAddCommGroup E] {a b : ℋ E}
    (g : K.g.Dom (a - b) L⁻¹) :
    Ev (dist a b ≤ (√L)⁻¹) := by
  simp only [dist_eq_norm]; dominance only [g, light_ok R]

namespace Focus

variable (h : Focus o v V s x diag)
include h

lemma hem_ok (g : reach z) : Ev (z ∈ hem R j v s) := by
  evt [h.dom, within g.label, within g.time, within g.transverse] with e f n t
  exact ⟨x, e, f, n, t⟩

lemma sewn (g : reach z) : Sewn j v s B z :=
  h.hemmed.sewn z (h.hem_ok g)

lemma q_smooth (g : reach z) : UCAt ⊤ s.q z := by
  simpa only [Ledger.order_coarse] using ((h.sewn g).path .coarse).uc

lemma column (g : reach z) (i) : K.g.Dom (pd i s.q z) 1 :=
  (h.sewn g).jac.tp.clm (.proj i)

lemma shift (g : reach z) : K.g.Dom (s.q z - s.q x) L⁻¹ := by
  refine Gauge.dom_segment_coord fun y e => ?_
  have k := g.chord e
  refine ⟨(h.q_smooth k).diff le_top, fun i => ?_⟩
  change K.g.Dom ((z i - x i) • pd i s.q y) _
  cases i using Fin.cases with
  | zero => simpa using g.label.smul (h.column k 0)
  | succ i => cases i using Fin.cases with
    | zero => simpa using g.time.smul (h.column k 1)
    | succ i =>
      rw [← screen.eq_succ i]
      exact (Gauge.Dom.refl.smul ((h.sewn k).first i)).trans (g.side i)

lemma depth_near (g : reach z) :
    K.g.Dom (j.d v.a (s.q z 0)) (j.d v.a (s.q x 0)) :=
  (March.d_near _ _ (fun _ => by
    have small : K.g.Dom (s.q z 0 - s.q x 0) L⁻¹ := (h.shift g).clm (Axes.coord 0)
    dominance only [small, light_ok R])).1

lemma error_scale (g : reach z) : K.g.Dom (j.d v.a (s.q z 0) ^ (0.6 : ℝ)) (d ^ (0.6 : ℝ)) := by
  dominance only [March.d_pos j v.a (s.q z 0), h.d_size, h.d_eq h.dom, h.depth_near g]

omit [Ladder] in
lemma fee_order (t) : K.g.Dom L (J t 500) :=
  h.light_fee.trans (((B).rich t 0).trans ((B).growth t (by decide)))

lemma straight (g : reach z) : (B).Route 37 500 s.q z 1 1 :=
  .of_stroke (h.sewn g).path (by intro; simp only [Pi.one_apply, mul_one]; exact Gauge.Dom.refl)

lemma aperture_read (g : reach z) : (B).Ink 37 500 F (s.q z) 1 1 := by
  intro t
  refine (((h.high _ (within (h.shift g))).1.lower le_top).mono ?_).cost ?_
  · dominance only [(B).paid t 500]
  · simpa using fun (_ : Fin 4) => h.fee_order t

lemma raw (g : reach z) : (B).Ink 37 501 ξ z 1 1 :=
  (h.aperture_read g).comp (h.straight g)

lemma chain (i) :
    Ev (pd i ξ x = (jac F (s.q x)).mv (pd i s.q x)) := by
  evt [(h.aperture_read Reach.self).uc.diff le_top,
    (h.q_smooth Reach.self).diff le_top] with a b
  rw [jac_mv]
  exact pd_chain _ a b

lemma read_bound (i) : K.g.Dom (pd i ξ x) 1 := by
  have g := h.aperture.jac.mv (h.column Reach.self i)
  simp only [mul_one] at g
  exact g.congr ((h.chain i).mono Eq.symm)

/-! ## Making the stripe

Two mismatches: Φ (phase coordinates), offset (transverse coordinates,
after a diagonal change). On the axial sheet to within negligible errors,
Φ vanishes to second order; offset vanishes, and even off-axis there
is a depth gain on all derivatives of offset. Work across the packet.
-/

local notation "Φ" => (Lift.phase ν ξ)
local notation "E₀" => (error j v s)

def offset (p : Warp.Panel) (diag : X 2) (f : X 4 → X 4) (i : Fin 2) (z : X 4) :=
  f z (tx i) - diag i * Lift.transverse p z i

local notation "O" => (offset P diag ξ)
local notation "rest'" => (rest R j v diag)
local notation "zeta" => (d ^ (0.6 : ℝ))

lemma remd (g : reach z) : (B).Stroke 37 500 rest' (s.q z) 1 zeta := by
  intro t
  refine (((h.high _ (within (h.shift g))).2.lower le_top).mono ?_).cost ?_
  · dominance only [h.error_scale Reach.self, (B).paid t 500]
  · simpa using fun (_ : Fin 4) => h.fee_order t

lemma tail (g : reach z) : (B).Stroke 37 500 E₀ z 1 zeta :=
  (h.sewn g).tail.mono (h.error_scale g)

omit h [Ladder] in
lemma offset_eq [Cur] (i) : O i = fun y => rest' (s.q y) i + diag i * E₀ y i := by
  ext y
  let a := X.tail (X.tail (s.q y)) i
  change ξ y (tx i) - diag i * τ y i = (ξ y (tx i) - diag i * a) + diag i * (a - τ y i)
  ring

lemma cross (g : reach z) (i) : (B).Stroke 37 501 (O i) z 1 zeta := by
  intro t
  simp only [offset_eq]
  exact ((((h.remd g).comp (h.straight g)) t).clm (Axes.coord i)).add
    (((((h.tail g).tick (by decide : 500 ≤ 501)) t).clm (Axes.coord i)).smul_const
      (h.diag_ok.clm (Axes.coord i)))

lemma phase (g : reach z) : (B).Stroke 37 501 Φ z 1 1 := by
  intro t
  refine ((h.raw g t).drift.clm (Axes.coord 0)).sub ?_
  have ratio : K.g.Dom ν 1 := by dominance only [h.ratio_mag]
  refine (Gauge.Drift.coord_self (0 : Fin 4) ?_).smul_const ratio
  simp only [Pi.one_apply, mul_one]
  change K.g.Dom _ (J t 501 * J t 501)
  dominance only [(B).paid t 501]

/-! ### Retaining transverse gains -/

omit h [Epoch] [Ladder] in
lemma pd2 {f : X 4 → ℝ} {q : X 4 → X 4} {u : X 4}
    (a : CAt 2 f (q u)) (b : CAt 2 q u) (i k : Fin 4) :
    pd i (pd k (fun y => f (q y))) u =
      ∑ r, (pd i (pd k q) u r * pd r f (q u) +
        pd k q u r * pd i (fun y => pd r f (q y)) u) := by
  have sp : splits [i] = [([i], []), ([], [i])] := by simpa [splits_nil] using splits_snoc [] i
  simpa only [sp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using!
    pds_comp_snoc [i] k a b

local notation "fee" => (J Tier.sharp)

lemma first_pd (g : reach z) {f : ℋ (X 4 → ℝ)} {w : ℋ ℝ} {n k : ℕ}
    (a : (B).Stroke (n+1) k f (s.q z) 1 w) (i : Fin 2) :
    K.g.Dom (pd (screen i) (fun y => f (s.q y)) z) (χ i * (fee (k+1) * w)) := by
  have eq : Ev (pd (screen i) (fun y => f (s.q y)) z =
      ∑ r, pd (screen i) s.q z r * pd r f (s.q z)) := by
    evt [(h.q_smooth g).diff le_top, (a .coarse).uc.diff (by simp [Ledger.order_coarse])]
      with b a
    exact pd_comp _ a b
  refine Gauge.Dom.congr (.sum _ fun r _ => ?_) (eq.mono Eq.symm)
  exact (((h.sewn g).first i).clm (Axes.coord r)).mul_real
    (by simpa only [Pi.one_apply, mul_one] using (a.pd r).val)

local notation "row" => (fun y => F y 0)

lemma root (g : reach z) : (B).Stroke 37 500 row (s.q z) 1 1 :=
  ((h.aperture_read g).apply _).stroke

lemma phase_local (g : reach z) (i) :
    Ev (pd (screen i) Φ =ᶠ[𝓝 z] pd (screen i) (fun y => F (s.q y) 0)) := by
  evt [(h.raw g).uc 1 le_top] with e
  filter_upwards [e.ev_nat] with u a
  rw [show pd (screen i) Φ u = _ from Lift.pd_phase _ a.diff1 _, ← pd_apply _ a.diff1 0]
  have : axis (X 4) (screen i) 0 = 0 := by fin_cases i <;> rfl
  rw [this, mul_zero, sub_zero]
  rfl

lemma phase_second (g : reach z) (i k) :
    K.g.Dom (pd (screen i) (pd (screen k) Φ) z) (fee 502 * (χ i * χ k)) := by
  have e : Ev (pd (screen i) (pd (screen k) Φ) z =
      ∑ r, (pd (screen i) (pd (screen k) s.q) z r * pd r row (s.q z) +
        pd (screen k) s.q z r * pd (screen i) (fun y => pd r row (s.q y)) z)) := by
    evt [h.phase_local g k, (h.q_smooth g) 2 le_top,
      (h.root g .coarse).uc 2 (by simp [Ledger.order_coarse])] with e b a
    exact (pd_congr _ e).trans (pd2 a b _ _)
  refine Gauge.Dom.congr (.sum _ fun r _ => Gauge.Dom.add ?_ ?_) (e.mono Eq.symm)
  · refine ((((h.sewn g).second i k).clm (Axes.coord r)).mul_real
      ((h.root g).pd r).val).trans ?_
    change K.g.Dom (fee 500 * χ i * χ k * (fee 501 * (1 * 1))) _
    have gap : K.g.Dom ((fee 501)^100) (fee 502) := (B).wide .sharp 501
    dominance only [(B).growth .sharp (by decide : 500 ≤ 501), gap, (B).paid .sharp 501]
  · refine ((((h.sewn g).first k).clm (Axes.coord r)).mul_real
      (h.first_pd g ((h.root g).pd r).stroke i)).trans ?_
    change K.g.Dom (χ k * (χ i * (fee 502 * (1 * 1)))) _
    dominance only

lemma cross_first (g : reach z) (i k) :
    K.g.Dom (pd (screen k) (O i) z) (fee 501 * (zeta * χ k)) := by
  have a := (h.remd g).clm (Axes.coord i)
  have eq : Ev (pd (screen k) (O i) z =
      pd (screen k) (fun y => rest' (s.q y) i) z +
        diag i * pd (screen k) E₀ z i) := by
    evt [((a.comp (h.straight g)) .coarse).uc.diff (by simp [Ledger.order_coarse]),
      (h.tail g .coarse).uc.diff (by simp [Ledger.order_coarse])] with a b
    have c : DifferentiableAt ℝ (fun y => E₀ y i) z := by fun_prop
    change DifferentiableAt ℝ (fun y => rest' (s.q y) i) z at a
    rw [offset_eq, pd_add _ a (by fun_prop), pd_mul _ (by fun_prop) c,
      pd_const, zero_mul, zero_add, pd_apply _ b]
  refine Gauge.Dom.congr (.add ((h.first_pd g a k).trans ?_) ?_) (eq.mono Eq.symm)
  · change K.g.Dom (χ k * (fee 501 * zeta)) _
    dominance only
  · refine ((h.diag_ok.clm (Axes.coord i)).mul_real
      (((h.sewn g).tail_first k).clm (Axes.coord i))).trans ?_
    change K.g.Dom (1 * (fee 500 * _ * χ k)) _
    dominance only [(B).growth .sharp (by decide : 500 ≤ 501), h.error_scale g]

/-! ### Keeping the χ gains by renewal

In quick tasks the rough high estimates go up to all orders in both
tiers. In other tasks we simply have χ=1. Thus to keep the χ gains
in the ink estimates, it's enough to obtain them at the value level
(as just done).
-/
lemma reach_move (t) (g : reach z) (box : K.g.Box (fun _ => J t 600) (y-z) 1) :
    reach y := by
  have shift (i) : K.g.Dom (y i - z i) L⁻¹ := by
    have a : K.g.Dom (J t 600 * (y i - z i)) 1 := box i
    dominance only [a, light_ok R, h.fee_order t, (B).growth t (by decide : 500 ≤ 600)]
  refine ⟨((shift 0).add g.label).congr (.all (sub_add_sub_cancel ..)),
    ((shift 1).add g.time).congr (.all (sub_add_sub_cancel ..)), fun i => ?_⟩
  have a : K.g.Dom ((y (screen i) - z (screen i)) * χ i) L⁻¹ := by
    dominance only [shift (screen i), h.chi_ok i]
  exact (a.add (g.side i)).congr (.all (by intro; ring))

lemma renew {t : Tier} {f : ℋ (X 4 → ℝ)} {w a : ℋ ℝ}
    (g : reach z)
    (rough : ∀ y : ℋ (X 4), reach y →
      K.g.Drift ⊤ f y (fun _ => J t 600) w)
    (value : ∀ y : ℋ (X 4), reach y → K.g.Dom (f y) a)
    (gap : ∃ b : ℝ, K.g.Dom w (a * K.val ^ b)) :
    K.g.Sym ⊤ f z (fun _ => J t 600) a := by
  obtain ⟨b, hb⟩ := gap
  refine Gauge.renew_box (fun _ => (h.large _ _).1.mono fun e => (zero_lt_one.trans_le e).ne')
    ⟨max 0 b, ?_⟩ (fun y box => value y (h.reach_move t g box))
  intro y box
  have ye := h.reach_move t g box
  exact ((rough y ye).mono (by dominance only [hb, le_max_right 0 b])).sym
    (by dominance only [value y ye, le_max_left 0 b])

lemma keep {n : ℕ} {f : ℋ (X 4 → ℝ)} {w a : ℋ ℝ}
    (g : reach z)
    (rough : ∀ y : ℋ (X 4), reach y →
      (B).Ink n 600 f y 1 w)
    (value : ∀ y : ℋ (X 4), reach y → K.g.Dom (f y) (fee 600 * a))
    (gap : K.g.Dom w (a * j.heavy ^ 2))
    (long : ¬ j.quick → K.g.Dom w a) :
    (B).Ink n 600 f z 1 a := by
  by_cases q : j.quick
  case neg => exact (rough z g).mono (long q)
  intro t
  have top : (B).order t n = ⊤ := ite_eq_left (.inl (h.full.trans q))
  simp only [top, Pi.one_apply, mul_one]
  refine h.renew (w := J t 600 * w) (a := J t 600 * a) g ?_ ?_ ?_
  · intro y ye
    simpa only [top, Pi.one_apply, mul_one] using (rough y ye t).drift
  · intro y ye
    exact (value y ye).trans (((B).rich t _).mul_right _)
  · obtain ⟨b, hb⟩ := (heavy_ok j).2.1
    exact ⟨2*b, by dominance only [gap, hb]⟩

omit [Ladder] in
lemma chi_range (i) : K.g.Dom (1 : ℋ ℝ) (χ i * j.heavy) ∧ (¬j.quick → Ev (χ i = 1)) := by
  refine ⟨by dominance only [h.chi_ok i], ?_⟩
  intro q
  change Ev (j.χ v.a s i = 1)
  simp [Task.χ, q]

lemma twice (g : reach z) (i k) : (B).Ink 35 600
    (pd (screen i) (pd (screen k) Φ)) z 1 (χ i * χ k) := by
  refine h.keep (w := 1) g ?_ ?_ ?_ ?_
  · intro y e
    simpa using (((h.phase e).pd (screen k)).pd (screen i)).tick (j := 600) (by decide)
  · intro y e
    exact (h.phase_second e i k).trans (((B).growth _ (by decide)).mul_right _)
  · dominance only [(h.chi_range i).1, (h.chi_range k).1]
  · intro q; dominance only [(h.chi_range i).2 q, (h.chi_range k).2 q]

lemma cross_pd (g : reach z) (i k) :
    (B).Ink 36 600 (pd (screen k) (O i)) z 1 (T i * χ k) := by
  refine h.keep (w := zeta) g ?_ ?_ ?_ ?_
  · intro y e
    simpa using ((h.cross e i).pd (screen k)).tick (j := 600) (by decide)
  · intro y e
    exact (h.cross_first e i k).trans
      (((B).growth _ (by decide)).mul_real ((h.ti_tape i).2.1.mul_right _))
  · dominance only [(h.ti_tape i).2.1, (h.chi_range k).1, heavy_ok j]
  · intro q; dominance only [(h.ti_tape i).2.1, (h.chi_range k).2 q]

/-! ### Matching on the sheet

On middle projections through the packet (when allowed), the ray
matching pins phase and position. It also pins the once transverse
phase via the contact test; renewal then gives all derivatives of
these traces to negligible error.
-/

omit h [Ladder] in
lemma mid [Cur] (z : X 4) : X.tail (X.tail (μ z)) = s.mid := by
  ext i
  simp [Lift.middle, X.tail, X.cons]
  rfl

lemma matching (g : reach z) (center : Ev (X.tail (X.tail z) = s.mid)) :
    (∀ i, K.Negl (O i z)) ∧ K.Negl (Φ z) ∧
    ∀ i, K.Negl (pd (screen i) Φ z) := by
  let u : ℋ ℝ := v.ν * z 0
  have rng := h.ibound g.label
  obtain ⟨line, test⟩ := h.hemmed.middle z (h.hem_ok g) (center.and rng)
  have clear := h.clear (s.q z) (by
    evt [h.hemmed.venue, h.hem_ok g] with e hm; exact e hm) h.actual
  obtain ⟨lab, ang, row_error⟩ := clear.contact_test u h.active_eq rng line
  refine ⟨?_, lab.congr ?_, ?_⟩
  · intro i b
    refine Scale.Bd.of_dom (((ang b).dom.clm (Axes.coord i)).congr ?_)
    evt [center] with e
    change ξ z (tx i) = _ - diag i * τ z i
    have midzero : τ z = 0 := by
      unfold Lift.transverse
      rw [e, show s.mid = (P).mid from rfl, sub_self, mul_zero]
    rw [midzero, Pi.zero_apply, mul_zero, sub_zero]
  · evt [h.ratio_eq] with e; change _ = ξ z 0 - ν * z 0
    rw [e]; rfl
  intro i
  refine ((row_error _ (h.column g (screen i))).sub (test i)).congr ?_
  evt [h.phase_local g i, (h.aperture_read g).uc.diff le_top, (h.q_smooth g).diff le_top]
    with eq a b
  have ab : DifferentiableAt ℝ (fun y => F (s.q y)) z := a.comp _ b
  rw [add_sub_cancel_right, eq.eq_of_nhds, pd_apply _ ab, pd_chain _ a b]

/-! ### Radial estimate

First the trace jet after projection to the middle, then integration
along the transverse chord.
-/

open Lift.SetUp Ledger

local notation "b" => (Frame.b P x)
local notation "N" => (Sheaf.note P x)

def spoke (p : Warp.Panel) (t : ℝ) (x : X 4) : X 4 :=
  Lift.middle p x + t • delta p x

section
omit h [Ladder] [Epoch]

lemma spoke_zero (p : Warp.Panel) : spoke p 0 = Lift.middle p := by
  ext; simp [spoke]

lemma spoke_one (p : Warp.Panel) : spoke p 1 = id := by
  ext; simp [spoke, delta]

lemma spoke_mem (p : Warp.Panel) {t : ℝ} (ht : t ∈ Icc 0 1) (y : X 4) :
    spoke p t y ∈ segment ℝ y (Lift.middle p y) := by
  refine ⟨t, 1-t, ht.1, sub_nonneg.mpr ht.2, by ring, ?_⟩
  rw [sub_smul, one_smul, spoke, delta, smul_sub]
  abel

end

variable {t : ℋ ℝ}

omit [Epoch] h [Ladder] in
lemma bounded (ht : Ev (t ∈ Icc 0 1)) : K.g.Dom t 1 := by
  change Ev (0 ≤ t ∧ t ≤ 1) at ht
  dominance only [Ev.and_iff.mp ht]

omit h [Ladder] in
lemma spoke_route (y : ℋ (X 4)) (ht : Ev (t ∈ Icc 0 1)) :
    (B).Route 35 0 (spoke P t) y 1 1 := by
  intro i
  refine ⟨1, ?_, by simpa using Gauge.Dom.refl (G := K.g) (a := (1 : ℋ ℝ))⟩
  change (B).Stroke _ _ (fun z => spoke P t z i) _ _ _
  have col : (B).Stroke 35 0 (fun z => z i) y 1 1 :=
    .coord_self i (by simpa using (B).paid .sharp 0)
  simp only [spoke, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases e : i.val < 2
  · simp only [delta_u _ _ _ e, mul_zero, add_zero]
    fin_cases i <;> first | exact col | contradiction
  obtain ⟨k, rfl⟩ := unscreen i e
  simp only [middle_scr, delta_scr, sub_eq_add_neg]
  exact .add (fun _ => .const _)
    ((Lift.stroke_scale (col.add (fun _ => .const _)) t).mono (by simpa using bounded ht))

lemma spoke_route_x (ht : Ev (t ∈ Icc 0 1)) :
    (B).Route 35 0 (spoke P t) x N 1 :=
  (spoke_route x ht).weaken le_rfl le_rfl (h.setup.note_lo h.dom) (fun _ => .refl)

omit h [Ladder] in
lemma mid_route (y : ℋ (X 4)) : (B).Route 35 0 μ y 1 1 := by
  simpa only [spoke_zero] using! (spoke_route (o := o) (s := s) (v := v)
    (t := 0) y (.all (by simp)))

/-- The middle trace after projection has negligible jet. We only
need a common size here, d times two widths. -/
lemma faint (trans : K.g.Dom (τ x) L⁻¹) {f : ℋ (X 4 → ℝ)}
    (rough : ∀ z : ℋ (X 4), reach z → (B).Stroke 35 599 f z 1 1)
    (neg : ∀ z : ℋ (X 4), reach z → Ev (X.tail (X.tail z) = s.mid) → K.Negl (f z)) :
    (B).Ink 35 0 (f ∘ μ) x N (d * b^2) := by
  obtain ⟨w, bd⟩ := h.moderate .coarse 600
  have sym (a : ℝ) : K.g.Sym ⊤ (f ∘ μ) x (fun _ => J .coarse 600) (K.val ^ a) := by
    refine h.renew (w := J .coarse 600) Reach.self ?_ ?_ ?_
    · intro y g
      simpa only [Pi.one_apply, mul_one, Ledger.order_coarse] using!
        ((rough _ (g.middle trans)).comp (mid_route y) .coarse)
    · intro y g
      exact (neg _ (g.middle trans) (.all (mid y)) a).dom
    · exact ⟨w-a, by dominance only [bd]⟩
  obtain ⟨p, hp⟩ := h.setup.dpay h.dom
  obtain ⟨q, hq⟩ := h.setup.bpay x
  apply Ink.of_sym
  refine (Lift.sym_rapid (a := 1) (r := K.val⁻¹)
    (c := fun _ => J .coarse 600) ?_ ?_ ?_ (-p-2*q)).mono ?_
  · intro n
    exact (sym (-n)).mono (by dominance only)
  · dominance only
  · intro i
    exact ⟨w, by dominance only [bd, h.setup.note_lo h.dom i]⟩
  · dominance only [hp, hq, h.d_size, h.setup.b_pos x]

local notation "CloseToAxis" => (K.g.Dom b L⁻¹)

omit h in
lemma narrow (close : CloseToAxis) : Ev (b < 1) := by
  dominance only [close, light_ok R]

lemma trans (close : CloseToAxis) : K.g.Dom (τ x) L⁻¹ :=
  (h.setup.trans_lt (narrow close)).trans close

lemma packet (close : CloseToAxis) (ht : Ev (t ∈ Icc 0 1)) :
    reach (spoke P t x) :=
  (Reach.self.middle (h.trans close)).chord (ht.mono fun e => spoke_mem _ e _)

/-- Radial estimate to any point on the spoke; jets are always taken
after parametrizing by x. The traces at center provide our starting
data; the derivative estimate must retain a χ in the corresponding
screen direction. -/
lemma radial (close : CloseToAxis) {w : ℋ ℝ} {i : ℕ} {f : ℋ (X 4 → ℝ)}
    (size : K.g.Dom (d*b) w)
    (rough : ∀ z : ℋ (X 4), reach z → (B).Stroke 35 599 f z 1 1)
    (neg : ∀ z : ℋ (X 4), reach z → Ev (X.tail (X.tail z) = s.mid) → K.Negl (f z))
    (der : ∀ r : ℋ ℝ, Ev (r ∈ Icc 0 1) → ∀ k,
      (B).Ink 35 i (pd (screen k) f ∘ spoke P r) x N (χ k * w))
    (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 1)) :
    (B).Ink 35 (i+2) (f ∘ spoke P t) x N (b*w) := by
  have mo : UCAt ⊤ μ x := by
    simpa only [order_coarse] using
      ((mid_route (o := o) (s := s) (v := v) x).fits .coarse).uc
  have vd : UCAt ⊤ (fun z => t • delta P z) x := by
    intro k hk
    evt [mo k hk] with hm
    exact contDiffAt_const.fun_smul (contDiffAt_id.sub hm)
  have rtm (r : ℋ ℝ) (hr : Ev (r ∈ Icc 0 1)) : Ev (r*t ∈ Icc 0 1) := by
    evt [ht, hr] with ht hr
    exact ⟨mul_nonneg hr.1 ht.1, (mul_le_of_le_one_left ht.1 hr.2).trans ht.2⟩
  refine Lift.ink_line mo vd ?_ ?_ ?_
  · intro r hr
    simp only [smul_smul]
    simpa only [order_coarse] using! (rough _ (h.packet close (rtm r hr)) .coarse).uc
  · exact ((h.faint (h.trans close) rough neg).tick (Nat.zero_le _)).mono
      (by dominance only [size])
  intro r hr j
  simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
  by_cases e : j.val < 2
  · simp only [delta_u _ _ _ e, mul_zero, zero_mul]
    exact .const' .zero
  obtain ⟨k, rfl⟩ := unscreen j e
  have v := h.setup.delta_ink (n := 35) h.dom (narrow close) k
  exact ((((Ink.hyper t).mul v).mul (der _ (rtm r hr) k)).tick (by omega)).mono
    (by dominance only [bounded ht])

/-! ### Stripe conclusion

Two cases: `CloseToAxis`, when radial integration is available;
or else an easy payment (`far`).
-/

lemma far (g : ¬ CloseToAxis) :
    K.g.Dom (1 : ℋ ℝ) (fee 599 * b^2) := by
  have jump : K.g.Dom ((fee 0)^100) (fee 599) := o.step 0 599
  dominance only [g, jump, light_ok R, h.light_fee]

lemma once (g : CloseToAxis) (i) (ht : Ev (t ∈ Icc 0 1)) :
    (B).Ink 35 603 (pd (screen i) Φ ∘ spoke P t) x N (b * χ i) := by
  refine h.radial g ?_ ?_ (fun _ a e => (h.matching a e).2.2 i) ?_ t ht
  · dominance only [h.gain h.dom i, h.setup.b_small x]
  · intro z a
    simpa using ((((h.phase a).pd (screen i)).stroke.lower (show 35 ≤ 36 by decide)).tick
      (show _ ≤ 599 by decide))
  · intro r hr k
    exact (h.twice (h.packet g hr) k i).comp (h.spoke_route_x hr)

/-- Phase bound in unit-cost ink before taking gains. -/
lemma mismatch : (B).Ink 35 598 Φ x 1 1 := by
  refine (((h.phase Reach.self).lower (by decide)).tick (by decide)).ink ?_
  have gap : K.g.Dom (ν*x 0 - ξ x 0) (‖xx (ξ x)‖ + (P).ℓ^3) := h.cmp.clm (Axes.coord 0)
  unfold Lift.phase
  refine Gauge.Dom.trans ?_ (by simpa using (B).paid .sharp 598 :
    K.g.Dom (1 : ℋ ℝ) _)
  have a := gap.neg
  simp only [neg_sub] at a
  exact a.trans (by dominance only [h.size.mono (·.2), h.waist_prices])

lemma phase_pair :
    (B).Ink 34 620 Φ x N (b^2) ∧
    ∀ j, (B).Ink 34 620 (pd j Φ) x N b := by
  by_cases g : CloseToAxis
  · have step := h.radial g (w := b) (by dominance only [h.d_size])
      (fun _ a => ((h.phase a).lower (by decide)).tick (by decide))
      (fun _ a e => (h.matching a e).2.1)
      (fun _ hr i => (h.once g i hr).mono (by dominance only))
      1 (.all (by simp))
    simp only [spoke_one, Function.comp_id, ← sq] at step
    refine ⟨(step.lower (by decide)).tick (by decide), fun j => ?_⟩
    by_cases e : j.val < 2
    · refine ((step.pd j).mono ?_).tick (by decide)
      simp only [note_lot _ _ e]
      dominance only [h.setup.b_small x]
    obtain ⟨i, rfl⟩ := unscreen j e
    have p := h.once g i (t := 1) (.all (by simp))
    simp only [spoke_one, Function.comp_id] at p
    exact ((p.lower (by decide)).mono (by dominance only [h.chi_ok i])).tick (by decide)
  · have p := (h.mismatch.tick (show _ ≤ 599 by decide)).pay (h.far g)
    refine ⟨(((p.lower (by decide)).tick (by decide)).cost (h.setup.note_lo h.dom)), fun j => ?_⟩
    refine (((p.pd j).mono ?_).tick (by decide)).cost (h.setup.note_lo h.dom)
    simp only [Pi.one_apply]
    dominance only [h.setup.b_small x]

lemma offset_gain (g : CloseToAxis) (i) :
    (B).Ink 34 620 (O i) x N (b * T i) := by
  have step : (B).Ink 35 603 (O i ∘ spoke P 1) x N (b * T i) := by
    refine h.radial g ?_ ?_ (fun _ a e => (h.matching a e).1 i) ?_ _ (.all (by simp))
    · dominance only [h.gain h.dom i, h.ti_tape i, h.setup.b_small x]
    · intro z a
      exact (((h.cross a i).lower (by decide)).tick (by decide)).mono
        (by dominance only [h.d_size])
    · intro r hr k
      exact (((h.cross_pd (h.packet g hr) i k).lower (by decide)).comp
        (h.spoke_route_x hr)).mono (by dominance only)
  simp only [spoke_one, Function.comp_id] at step
  exact (step.lower (by decide)).tick (by decide)

lemma stripe_pair (i) :
    (B).Ink 34 620 (fun z => ξ z (tx i)) x N b ∧
    (B).Stroke 34 620 (fun z => ξ z (tx i)) x N (b * T i) := by
  have hi : K.g.Dom (diag i) 1 := h.diag_ok.clm (.proj i)
  have main : (B).Stroke 34 620 (fun z => diag i * τ z i) x N (b * T i) :=
    ((Lift.stroke_scale (h.setup.transverse_stroke h.dom i) _).tick (by decide)).mono
      (by dominance only [hi, h.ti_tape i])
  have eq : (fun [Cur] z => ξ z (tx i)) =
      (fun [Cur] z => O i z + diag i * τ z i) := by
    simp only [offset, sub_add_cancel]
  by_cases g : CloseToAxis
  · rw [eq]
    have off := h.offset_gain g i
    refine ⟨?_, off.stroke.add main⟩
    stain [h.setup.trans_ink (n := 34) h.dom (narrow g)] using [h.ti_tape i, hi]
  · have read := ((h.raw Reach.self).apply (tx i)).tick (show _ ≤ 599 by decide)
    have off := (h.cross Reach.self i).tick (show _ ≤ 599 by decide)
    constructor
    · refine ((((read.lower (by decide)).pay ?_).tick (by decide)).cost (h.setup.note_lo h.dom))
      dominance only [h.far g, h.setup.b_small x]
    · rw [eq]
      refine .add ?_ main
      refine ((((off.lower (by decide)).pay ?_).tick (by decide)).cost (h.setup.note_lo h.dom))
      dominance only [h.far g, h.setup.b_small x, h.ti_tape i]

/-- Stripe estimate at a focus in the tape aperture. -/
theorem stripe : Lift.Stripe B P T ν ξ x where
  width := h.transverse.trans (by dominance only [h.waist_prices])
  first i := h.read_bound _
  ratio := h.ratio_mag
  raw := ((h.raw Reach.self).lower (by decide)).tick (by decide)
  phase := h.phase_pair.1
  pd := h.phase_pair.2
  transverse i := (h.stripe_pair i).1
  stripe i := (h.stripe_pair i).2

end Focus

/-! ## Panel result -/

lemma Actual.found (h : Actual o v V s) : Lift.Found B R P v.lens where
  host := .all rfl
  act := h.act_eq
  room := Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun e => Spot.lift ⟨h, e⟩
  master _ e := (Spot.place_clear ⟨h, e⟩).master
  patch _ e f := by
    obtain ⟨_, g⟩ := Spot.focus ⟨h, e⟩ f
    exact ⟨g.depths.1, g.depths.2, g.stripe⟩

lemma Path.result (h : Path o v V s) : Result o v s :=
  h.toValid.run _ _ {
    toFits := h.toFits
    toQuality := h.toQuality
    toExtended := h.toExtended
    width := h.shutter_size
    off := h.off
    ribbon e := Actual.found ⟨h, e⟩
    sees r _ a _ _ e hm := Spot.sees ⟨⟨h, a⟩, e⟩ r hm }

/-! ## Strong-force events and fan directions -/

local notation "D" => (Office.deck o v s)

structure Close (o : Office R j) (v : ℋ Site) (V : ℋ (Set (X 4))) (s : ℋ Shape)
    (x : ℋ (X 4)) (diag : ℋ (X 2)) : Prop extends Focus o v V s x diag where
  close : Ev (Lift.close R (o.panel v s) v.lens x)

lemma Actual.close (h : Actual o v V s) (hy : Ev (y ∈ (D).strong)) :
    ∃ point : ℋ (X 4), ∃ diag : ℋ (X 2), Close o v V s point diag ∧
      Ev (y ∈ (P).target) ∧ K.g.Dom (point - y) (√ℓ) := by
  let point : ℋ (X 4) := (o.move v s).shift y
  have facts : Ev (y ∈ (P).target ∧ point ∈ (P).dom ∧ Lift.close R P v.lens point) := by
    evt [h.actual, hy, h.result.in_place] with e g k
    change y ∈ v.set R P _ at g
    rw [Site.set, ite_eq_right (by simp [e])] at g
    exact ⟨g.1, k.inside _ g.1, g.2.2⟩
  have tar := facts.mono (·.1)
  have see : Spot o v V s point := ⟨h, facts.mono (·.2.1)⟩
  obtain ⟨axisDiag, g⟩ := see.focus (facts.mono (·.2.2.1))
  refine ⟨point, _, ⟨g, facts.mono (·.2.2)⟩, tar, (h.result.near y tar).1.trans ?_⟩
  have d_ok : K.g.Dom ((P).d y) 1 := (h.result.input.gain y tar).1
  dominance only [d_ok]

omit [Ladder] in
lemma Close.bend (h : Close o v V s x diag) :
    j ≠ .short ∧ R = .interior ∧ (j = .crossing → AtBend R j v (s.q x)) :=
  h.spot.bend (h.close.mono (·.2.2))

lemma Path.empty (h : Path o v V s) (q : j = .short) :
    Ev ((D).strong = ∅) := by
  rcases split_dummy v with e | e
  · have g : Actual o v V s := ⟨h, e⟩
    simp only [Set.eq_empty_iff_forall_notMem]
    refine Ev.forall_iff.mpr fun y => Ev.not_iff.mpr fun hy => ?_
    obtain ⟨_, _, c, _⟩ := g.close hy
    exact c.bend.1 q
  · exact e.mono fun b => ite_eq_left b

namespace Close
variable (h : Close o v V s x diag)
include h

lemma tiny : K.g.Dom (Frame.b P x) (√ℓ) := by
  have near : Ev (m < ℓ ^ (0.995 : ℝ)) := h.close.mono (·.2.1)
  have high : Ev (Frame.b P x ≤ ℓ + ‖τ x‖) := .all (min_le_right ..)
  dominance only [high, h.transverse, near, h.waist_prices, h.setup.b_pos x]

lemma loss : K.g.Dom (√ℓ * J .sharp 621) shutter := by
  have g := ((B).growth .sharp (by decide : 621 ≤ 980)).trans h.setup.rp
  change K.g.Dom (J .sharp 621) (Lift.loss R) at g
  dominance only [g, h.waist_prices, loss_ok R]

lemma width_price : K.g.Dom (J .sharp 621 * Frame.b P x) shutter := by
  dominance only [h.tiny, h.loss]

lemma price : K.g.Dom (√ℓ) L⁻¹ := by
  dominance only [h.waist_prices, loss_ok R, light_ok R]

lemma reaches (gap : K.g.Dom (y - x) (√ℓ)) : reach y := by
  refine ⟨(gap.trans h.price).clm (Axes.coord 0), (gap.trans h.price).clm (Axes.coord 1),
    fun i => ?_⟩
  have g := ((gap.trans h.price).clm (Axes.coord (screen i))).mul_real (h.chi_ok i).2.1
  simpa only [mul_one] using! g

lemma jet_gap (gap : K.g.Dom (y - x) (√ℓ)) (i) :
    K.g.Dom (pd i s.q y - pd i s.q x) shutter := by
  refine Gauge.dom_segment_coord fun z e => ?_
  have g := ((h.sewn ((h.reaches gap).chord e)).path.pd i).tick (show _ ≤ 620 by decide)
  refine ⟨g.uc.diff le_top, fun k => ((gap.clm _).smul (g.pd k).val).trans ?_⟩
  simpa only [Pi.one_apply, mul_one] using! h.loss

lemma label_approx (i) : K.g.Dom (pd i ξ x 0 - ν * axis (X 4) i 0) shutter := by
  have g := (h.stripe.pd i).tick (show _ ≤ 621 by decide)
  refine (g.val.trans h.width_price).congr ?_
  evt [h.stripe.raw.uc.diff le_top] with a
  exact Lift.pd_phase _ a _

lemma screen_approx (i : Fin 4) (hi : i.val < 2) (k) :
    K.g.Dom (pd i ξ x (tx k)) shutter := by
  refine (((h.stripe.transverse k).pd i).val.trans ?_).congr ?_
  · simpa only [Lift.SetUp.note_lot _ _ hi, mul_one] using! h.width_price
  · evt [h.stripe.raw.uc.diff le_top] with a
    exact pd_apply i a _

lemma column_approx (i : Fin 4) (hi : i.val < 2) :
    K.g.Dom (pd i ξ x - ((ν * axis (X 4) i 0) • axis (X 4) 0 +
      pd i ξ x 3 • axis (X 4) 3)) shutter := by
  refine Gauge.Dom.pi fun k => ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  fin_cases k
  · simpa using h.label_approx i
  · simpa using! h.screen_approx i hi 0
  · simpa using! h.screen_approx i hi 1
  · simpa using (Gauge.Dom.zero (G := K.g) (a := shutter) (E := ℝ))

lemma recover {mat : ℋ (Mat 4)} (inverse : Ev (mat.mm (jac F (s.q x)) = Mat.one _))
    (small : K.g.Dom mat 1) (i : Fin 4) (hi : i.val < 2) :
    K.g.Dom (pd i s.q x - ((ν * axis (X 4) i 0) • mat.tp 0 +
      pd i ξ x 3 • mat.tp 3)) shutter := by
  have a := small.mv (h.column_approx i hi)
  simp only [one_mul] at a
  refine a.congr ?_
  evt [inverse, h.chain i] with id e
  have col (k) : mat.mv (axis (X 4) k) = mat.tp k :=
    funext fun _ => Mat.mv_axis_apply ..
  rw [Mat.mv_sub, Mat.mv_add, Mat.mv_smul, Mat.mv_smul, col, col]
  rw [e, ← Mat.mm_mv, id, Mat.one_mv]

variable (crossing : j = .crossing)
include crossing

omit [Ladder] in
lemma clock (i) : Ev (pd i s.q x 0 = axis (X 4) i 1) := by
  evt [h.dom, h.shape] with e a
  have eq : (fun z => s.q z 0) =ᶠ[𝓝 x] (fun z => s.lag + z 1) :=
    Eventually.mono (a.open_dom.mem_nhds e) fun _ g => a.clock _ g (by simp [crossing])
  rw [← pd_apply i ((a.smooth _ e).diff le_top), pd_congr _ eq,
    pd_add _ (by fun_prop) (by fun_prop), pd_const, zero_add]
  exact pd_of i (Axes.coord (1 : Fin 4)).hasFDerivAt

omit h crossing [Ladder] in
lemma scale_error {u : ℋ (X 4)} {t : ℋ ℝ} (a : K.g.Dom t 1) (b : K.g.Dom u shutter) :
    K.g.Dom (t • u) shutter := by simpa using a.smul b

omit h crossing [Ladder] in
lemma project {col wave u : ℋ (X 4)} {t c : ℋ ℝ}
    (mc : K.Mag 0 (col 0)) (bc : K.g.Dom col 1)
    (waveEq : K.g.Dom (col - col 0 • wave) shutter)
    (bt : K.g.Dom t 1) (time : Ev (u 0 = t))
    (approx : K.g.Dom (u - c • col) shutter) :
    K.g.Dom (u - t • wave) shutter := by
  have a : K.g.Dom (t - c * col 0) shutter :=
    (approx.clm (Axes.coord 0)).congr (time.mono (fun e => congrArg (· - _) e))
  have b : K.g.Dom (col 0 • (u - t • wave)) shutter := by
    have prod := a.smul bc
    simp only [mul_one] at prod
    refine (((scale_error ((bc.clm (Axes.coord 0))) approx).sub prod).add
      (scale_error bt waveEq)).congr (.all (by intro; ext; simp; ring))
  have g := b.norm
  simp only [norm_smul] at g
  dominance only [g, mc]

def wave [Cur] (i : Lens) := Ray.event 1 (Ray.rhs Ep.stationI 0 i.t i.z)

def fan [Cur] (i : Lens) (θ : ℝ) :=
  Ray.event 1 (Ray.rhs Ep.stationI 0 i.t (Cast.fan i θ).z)

lemma calibrate :
    K.g.Dom (pd 1 s.q x - wave v.lens) shutter ∧
    ∃ t θ : ℋ ℝ, K.Mag 0 t ∧ Ev (0 < t ∧ θ ∈ Icc 0 1) ∧
      K.g.Dom (pd 0 s.q x + t • pd 1 s.q x - t • fan v.lens θ) shutter := by
  obtain ⟨mat, inv, bd, m3, m0, pos, drift, θ, span, movement⟩ := (h.bend.2.2 crossing).fan
  have one := h.recover inv bd 1 (by decide)
  have zero := h.recover inv bd 0 (by decide)
  have col := bd.tp.clm (.proj 3)
  change K.g.Dom (mat.tp 3) 1 at col
  simp only [Fin.isValue, axis_apply, zero_ne_one, ↓reduceIte, mul_zero, zero_smul, zero_add,
    mul_one] at one zero
  have tilt : K.g.Dom (pd 1 s.q x - wave v.lens) shutter := by
    simpa using! project (col := mat.tp 3) m3 col drift .refl (h.clock crossing 1) one
  let t : ℋ ℝ := ν * mat 0 0
  have mag : K.Mag 0 t := by unfold t; dominance only [h.ratio_mag, m0]
  refine ⟨tilt, t, θ, mag, ?_, ?_⟩
  · evt [h.ratio_eq, h.label.2, pos, span] with e a b c
    exact ⟨mul_pos (e.symm ▸ a) b, c⟩
  have bt : K.g.Dom t 1 := by dominance only [mag]
  have line : K.g.Dom ((pd 0 s.q x - ν • mat.tp 0) - (-t) • wave v.lens) shutter := by
    refine project (c := pd 0 ξ x 3) (col := mat.tp 3) m3 col drift bt.neg ?_ ?_
    · evt [h.clock crossing 0] with clk
      change pd 0 s.q x 0 - t = _
      rw [clk]; simp
    · simpa only [sub_sub] using zero
  have small : K.g.Dom ν 1 := by dominance only [h.ratio_mag]
  refine ((line.add (scale_error bt tilt)).add (scale_error small movement)).congr (.all ?_)
  intro
  ext
  simp [t, fan]
  ring

end Close

lemma Actual.pins (h : Actual o v V s) (crossing : j = .crossing) :
    Pins R (v.lens.ruling R) D := by
  refine ⟨v.lens, (h.crossing crossing h.actual).mono fun a => ⟨a, rfl⟩, fun p hp => ?_⟩
  obtain ⟨u, _, close, tar, dist⟩ := h.close hp
  have gap : K.g.Dom (p - u) (√ℓ) := by simpa using dist.neg
  obtain ⟨tilt, t, θ, mag, pos, line⟩ := close.calibrate crossing
  have save : K.g.Dom shutter (shutter ^ (0.05 : ℝ)) := by dominance only [shutter_ok]
  refine ⟨close.bend.2.1, Gauge.Dom.trans ?_ save, Gauge.Dom.trans ?_ save,
    t, θ, mag, pos, Gauge.Dom.trans ?_ save⟩
  · have reach_p : K.g.Dom (s.q p - s.q u) shutter :=
      (close.shift (close.reaches gap)).trans (by
        dominance only [shutter_ok, Pass.save (R := R)])
    refine (reach_p.add (close.bend.2.2 crossing).point).congr ?_
    subst j; exact .all (sub_add_sub_cancel ..)
  · refine ((close.jet_gap gap 1).add tilt).congr ?_
    evt [tar, h.result.input.valid (k_min _)] with hp val
    rw [sub_add_sub_cancel, Box.gen,
      show (D).host.D p = axis (X 4) 1 from val.2.2 _ hp, Box.J, jac_mv]
    subst j; rfl
  · have bt : K.g.Dom t 1 := by dominance only [mag]
    refine (((close.jet_gap gap 0).add (Close.scale_error bt (close.jet_gap gap 1))).add
      line).congr (.all ?_)
    intro
    have eq : X.cons 1 (X.cons t 0) = axis (X 4) 0 + t • axis (X 4) 1 := by
      ext i
      fin_cases i <;> simp [X.cons] <;> rfl
    rw [eq, Mat.mv_add, Mat.mv_smul, Box.J, jac_mv, jac_mv, smul_sub,
      ← add_sub_add_comm, sub_add_sub_cancel]
    subst j; rfl

end

-- end internal

public theorem through : Usually Through := /-impl-/ by
  refine Usually.mono (ladder.and (weather.and Ep.Fill.installed)) ?_
  rintro _ ⟨lad, good, install⟩ region task office valid site venue read
  refine ⟨read.toQuality, read.permit, fun panel req => ?_⟩
  have fits : Fits region task site.a panel office.B :=
    ⟨req.shape, fun p e => read.permit _ (by
      evt [req.venue, e] with g ep; exact g ep), req.builds⟩
  have path : Path office site venue panel := {
    toMarch := ⟨⟨good, valid.toPaid, valid.ambient⟩, fits, req.toExtended, read.toQuality⟩
    run := valid.run
    width := read.width
    crossing := read.crossing
    permit := read.permit
    clear := read.clear
    venue := req.venue
    active := req.active
    installed := install region }
  exact ⟨fits, path.result, path.empty, fun crossing a => Actual.pins ⟨path, a⟩ crossing⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Pass
