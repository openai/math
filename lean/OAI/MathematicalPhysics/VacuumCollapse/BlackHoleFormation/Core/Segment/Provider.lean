module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment.Desk
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Long.Stability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow

/-!
# The solver in the frozen camera

Proof of `Segment.API`.

* Select cutoff and two orders as in `Long.stability`, from the short
  theory. At either order, obtain the one-cycle and block conclusions
  of the long theory when the precision exponent is nonstandard.
  Underspill to one standard exponent working for both.
* Bring in the ordinary-real theorem `openDesk` at our late scale.
  We have coefficient and residual tests on every cycle and the
  scale is constant; thus we get full nonlinear synchronization.
* Supply all the parameters and other camera bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment

set_option autoImplicit false

noncomputable section

section
open SmoothBranching
open scoped SmoothBranching.FilterAll

open Filter Set SmoothBranching.PDE SmoothBranching.Interior SmoothBranching.Ultra SmoothBranching.CPU
open SmoothBranching.Param (YY)
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

open scoped SmoothBranching.FastInstances.Normed
open SmoothBranching.Interior.Camera

attribute [local instance] cassette_dim

section
variable [Clock] [ClockOK] [Scale] {c : Hy Camera} {F : Hy (Short.Frame Cassette)}
  (frozen : Ev (∀ t, Param.Y ≤ yr t ∧ hc t = hh))

include frozen

lemma alive (t : Hy ℝ) : Alive t := by
  have eq : Ev (hc t = hh) := filter_all _ => ((¡frozen) t).2
  refine alive_iff.mpr ⟨Param.late_Y.mono ?_, ?_,
    Budget.of_bound _ (.of_ev_eq (eq.mono Eq.symm)), Budget.of_bound _ (.of_ev_eq eq)⟩
  · exact filter_all _ => ((¡frozen) t).1
  · exact filter_all _ => (¡(hc_pos t)).trans_eq ¡eq

variable (tests : Long.Tests (c.rig reset) F c.U c.accel)
include tests

/-- Invoke the needed part (single-cycle and block, not all-orders `Higher`)
of the long theory in the fixed year. -/
lemma far (action : Action c) {χ : Hy (V 3 → ℝ)} {j d : Hy ℕ}
    (sc : Std YY χ) (sj : Std YY j) (cut : Ev (Short.Cutoff χ)) (order : Ev (10 ≤ j))
    (eff : Ev (Short.Effective F c.hardware χ j)) (high : ¬ Std YY d) :
    Ev (Arm c χ j d hh) := by
  obtain ⟨u, close, drive⟩ := action.drive
  let s : Hy (Plant Cassette) := Long.installed c.hardware c.program χ j d
  have reach : Ev (∀ᶠ b : ℕ in atTop, Param.Y ≤ yr (b*s.T) ∧
      2 * (Short.span (hc (b*s.T)))^5 ≤ (b : ℝ)) :=
    filter_all _ => (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2 * (Short.span hh)^5))).mono fun _ hb =>
        ⟨((¡frozen) _).1, by rw [((¡frozen) _).2]; exact hb⟩
  let S : Long.Setting s :=
    ⟨_, _, _, _, _, Long.install tests χ j d, close, drive, reach, eff, cut, order, sc, sj, high,
      .of_forall fun _ => rfl⟩
  filter_upwards [frozen, S.short, S.blocks] with _ f short blocks
  have e : hc = fun _ => hh := funext fun t => (f t).2
  change s.Blocks (fun b => Long.back b (hc (b*s.T))) at blocks
  simp only [s, Long.installed, e] at short blocks
  exact ⟨short, blocks⟩

lemma select [Short.API] (action : Action c) (m : ℕ)
    {b : Hy Book} (sb : Std YY b) (bk : Ev (b.Ok c.toConsole)) :
    ∃ f : Hy Format, Std YY f ∧
      Ev (f.book = b ∧ Ready c.toConsole F f ∧ m + ⌈c.T⌉₊ + 100 ≤ f.k ∧
        Arm c f.χ f.j f.d hh ∧ Arm c f.χ f.k f.d hh) := by
  -- Provisional format, testing only cutoff and orders.
  have sh : Std YY c.hardware := tests.hardware
  obtain ⟨p, sp, chosen⟩ := (sh.map₂ tests.frame
      (fun H G (p : Format) => Short.Cutoff p.χ ∧
        (50 ≤ p.k ∧ m + ⌈H.T⌉₊ + 100 ≤ p.k ∧ p.k+20 ≤ p.j) ∧
        Short.Effective G H p.χ p.j ∧ Short.Effective G H p.χ p.k)).ev_exists.mp
    (filter_all _ => by
      obtain ⟨χ, cut, eff⟩ := Short.API.choose c.hardware F ¡tests.valid
      obtain ⟨k, ek, hk, lo⟩ := (eff.and ((eventually_ge_atTop 50).and
        (eventually_ge_atTop (m + ⌈c.T⌉₊ + 100)))).exists
      obtain ⟨j, ej, hj⟩ := (eff.and (eventually_ge_atTop (k+20))).exists
      exact ⟨⟨b, χ, j, k, 0⟩, cut, ⟨hk, lo, hj⟩, ej, ek⟩)
  obtain ⟨cut, more⟩ := ev_and.mp chosen
  obtain ⟨ord, eff⟩ := ev_and.mp more
  obtain ⟨ej, ek⟩ := ev_and.mp eff
  have sc := sp.map Format.χ
  have sj := sp.map Format.j
  have sk := sp.map Format.k
  have hk : Ev (10 ≤ p.k) := ord.mono fun o => le_trans (by decide) o.1
  have hj : Ev (10 ≤ p.j) :=
    filter_all _ => (¡hk).trans ((Nat.le_add_right ..).trans (¡ord).2.2)

  -- Underspill the needed conclusions jointly.
  obtain ⟨d, sd, both⟩ := Long.underspill (fun d =>
    (p.j+1)*p.j ≤ d ∧ Arm c p.χ p.j d hh ∧ Arm c p.χ p.k d hh) fun d high =>
      ((not_std_iff.mp high _ (sj.map fun j => (j+1)*j)).mono le_of_lt).and
        ((far frozen tests action sc sj cut hj ej high).and
          (far frozen tests action sc sk cut hk ek high))

  refine ⟨_, (sp.map₂ sb (fun p b d => Format.mk b p.χ p.j p.k d)).app sd, ?_⟩
  exact filter_all _ => ⟨rfl,
    ⟨¡bk, ¡tests.valid, ¡cut, (¡ord).1, (¡ord).2.2, (¡both).1⟩,
    (¡ord).2.1, (¡both).2⟩

lemma broadcast [WaveAPI] [FinitePropagation] [Target]
    {s : Hy Stockroom} {β : Hy ℝ} (shine : Shine c s β)
    {f : Hy Format} (sf : Std YY f) (stock : Ev (f.book.toStockroom = s))
    (ready : Ev (Ready c.toConsole F f))
    (goal : Ev (Merger.reserve Target.r + ⌈c.T⌉₊ + 100 ≤ f.k))
    (arms : Ev (Arm c f.χ f.j f.d hh ∧ Arm c f.χ f.k f.d hh)) :
    Ev (OnAir c f hh β) := by
  have ok := (alive frozen 0).ok

  -- Ordinary-real result at the late scale, which is near zero.
  have near : NearAt YY (𝓝 0) hh := by
    refine (nearAt_real_iff (.const 0)).mpr ?_
    simp only [sub_zero]
    exact fun e => ok.strict (e.mono level_le_sub)
  have desk : Ev (Desk c.toConsole F f hh) := by
    have std := ((shine.console.map₂ tests.frame Desk).app sf).map
      (fun p h => 0 < h → p h)
    have e := near.ev std (ready.mono fun r =>
      eventually_nhdsWithin_iff.mp (openDesk r))
    exact ok.pos.mp e

  -- Tests and bounds at every cycle.
  have sj := sf.map Format.j
  have live (i : Hy ℕ) := alive frozen (i * c.T)
  have coeff : Ev (∀ i, Short.Coeff (c.rig reset) F i hh f.j) :=
    ev_forall.mpr fun i => tests.coeff i (live i) _ sj
  have defect : Ev (∀ i, ∀ x ∈ slab c.I,
      jnorm f.j ((c.rig reset).defect i) x ≤ f.ε hh ^ 20) := by
    refine ev_forall.mpr fun i => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have e := ok.powb_strict_iff.mp (tests.residual i (live i) _ sj x hx) _
      (sf.map fun f => ((f.d * 20 : ℕ) : ℝ))
    simp only [Real.rpow_natCast, pow_mul] at e
    exact e.mono fun q => (le_abs_self _).trans q.le

  have low : Ev (∀ i, c.Exposed s i ∧ c.Window i (Merger.reserve Target.r) s.B) :=
    ev_forall.mpr fun i => shine.lowChart (live i).late
  have read : Ev (∀ i, |c.b i 0| ≤ hh ^ β) := by
    refine ev_forall.mpr fun i => ?_
    filter_upwards [shine.reading (live i).late, frozen] with _ h e
    rwa [(e _).2] at h
  have main : Ev (∀ i, c.Window i (f.j + 2) (f.ε hh)⁻¹) := by
    refine ev_forall.mpr fun i => ?_
    have j1 : Ev (1 ≤ f.j) := ready.mono fun p =>
      (Nat.succ_pos _).trans_le p.gap
    filter_upwards [shine.mainChart (live i).late sj j1, ready, ok.pos, ok.lt_one, frozen]
      with _ h p hp le e
    rw [(e _).2] at h
    have jd : f.j ≤ f.d := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans p.power
    exact fun _ hx => (h _ hx).trans (inv_anti₀ (pow_pos hp f.d)
      (pow_le_pow_of_le_one hp.le le.le jd))

  exact filter_all _ => by
    have low' := ¡low
    rw [← ¡stock] at low'
    have p := ¡ready
    have both := ¡arms
    have ex := fun i => (low' i).1
    exact ⟨p.book, p.cutoff, ⟨¡goal, p.gap⟩, p.positive,
      ⟨¡ok.pos, ¡ok.lt_one⟩, ¡shine.range, ¡shine.smooth,
      ex, fun i => (low' i).2, ¡main, ¡read,
      (¡desk) c rfl both.1 both.2 ex ¡coeff ¡defect⟩

end

public theorem provider [WaveAPI] [FinitePropagation] [Short.API] : API where
  openLines := by
    intro _ _ _ _ frozen c s β shine action
    obtain ⟨w, sky⟩ := action.sky
    obtain ⟨b, sb, bk⟩ := (shine.stock.map₂ shine.console
        (fun s g b => b.toStockroom = s ∧ Book.Ok b g)).ev_exists.mp
      (filter_all _ => (¡shine.cabinet).issue ¡shine.ok)
    have tests := shine.tests sb bk sky
    obtain ⟨f, sf, t⟩ := select frozen tests action (Merger.reserve Target.r)
      sb (ev_and.mp bk).2
    obtain ⟨e, t⟩ := ev_and.mp t
    obtain ⟨r, t⟩ := ev_and.mp t
    obtain ⟨g, arms⟩ := ev_and.mp t
    have stock : Ev (f.book.toStockroom = s) :=
      filter_all _ => (congrArg Book.toStockroom ¡e).trans (¡bk).1
    exact ⟨f, sf, stock.and (broadcast frozen tests shine sf stock r g arms)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Segment.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment
