module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PlantOps.FifthPlantMachineSharp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctGeo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistSingle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistPlant
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BP.FifthBeamPriceWitness
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamPasteAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpaceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensDuctGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthPathRadiusAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthRefineBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCloseFields
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PowerBall.FifthPlotOn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra

/-!
# Analysis of the interference: component method

This file does the functional analysis and error accounting for a
decomposition of the interference (Plant.3).
Here we specify what is needed, and prove `Interference` (base and
step) from it.

Working on a disk in LF of cost .01b. Each component:

* has a claimed cost, preserves adequate caps, and is analytic
  in the arc sense;
* even at high derivative order (`root`), has good cost when
  input does. This uses a range of finer caps;
* on the input variation of interest, thus gains the smallness of
  that variation;
* likewise for the error due to replacing the variation by an
  Approximant;
* likewise for nonlinear Taylor errors evaluated at the approximant.

Thus for the step test on the critical component, keep just
the first Taylor term on the approximant. We still need the NoEntry test on
this coefficient. Cost and location suffice elsewhere.

Then in this file we construct the pieces. Channels are the cutoff
choices controlling location and cost (proved: channels); tunes are
the comparison signal laws on cells (proved: tunes). This includes
the fine-cap argument and a reduction to single-slot contributions
by price witness analysis. Thus we establish everything for
interference except the one critical NoEntry test (solo).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PlantOps.Audio

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Price Tactic.Generic

open Fifth ER
open scoped CircuitArithmetic

local notation "whole" => View.all K (X 4)
local notation "Ω" => workV 20

section Decomposition
variable [Epoch]

@[expose] public section

/-- One contribution; defined on LF and used after `monitor`. -/
abbrev Sound := LF → TenF

def total [Cur] (W : Witness) : Sound :=
  fun f => paste (compareCell (plantRun W f 0))

def rise [Cur] (G : Sound) (h : TenF) : TenF :=
  K.pcoeff .arc (fun t => G (monitor (t • h))) 1

def Track (h : ℋ TenF) : Prop :=
  (Ω).Band root 0.051 (-1.69*b) h

def Silent (h : ℋ TenF) : Prop :=
  ∀ i, NoEntry 1.04 (fun y => h y i)

/-- Domain at roughest cap. -/
abbrev On (f : ℋ LF) : Prop := LFGood 0.051 (0.01*b) f

/-- Basic estimates for one component, **before** composing with `monitor`. -/
structure Audible (c : ℝ) (G : ℋ Sound) : Prop where
  cost {f : ℋ LF} : On f → (whole).Bd (-c) (G f)
  fine {x : ℝ} {f : ℋ LF} : 2*a ≤ x → x ≤ 0.051 → LFGood x (0.01*b) f →
    (whole).Cap x (G f)
  plots {f : ℋ (ℝ → LF)} : (∀ t : ℋ ℝ, K.Bd 0 t → On (f t)) → lfView.Plot .arc f →
    (whole).Plot .arc (fun t => G (f t))

def In (p : (ℋ (X 4)) → Prop) (G : ℋ Sound) : Prop :=
  ∀ f : ℋ LF, On f → Located p (G f)

def Still (G : ℋ Sound) : Prop :=
  (whole).Cap a (G 0)

/-- A critical source with safe wavefronts. -/
structure Solo (G : ℋ Sound) : Prop extends Audible (1.99*b) G where
  loc : In Clear G
  still : Still G
  silent (h : ℋ TenF) : Track h → Silent h → Silent (rise G h)

/-- Acceptable remainder (finite decomposition). Away from bends we
charged strictly extra; bends are safe even at basic cost. In `bent`,
d marks **cell** remaining duration (in b units); we charge according
to d and require **bend** remaining duration at most d+.004. -/
inductive Backing : (ℋ Sound) → Prop where
  | away {G : ℋ Sound} :
      Audible (2.3*b) G → In Clear G → Still G → Backing G
  | bent {G : ℋ Sound} (d : ℝ) :
      0 ≤ d → d ≤ 1.09 →
      Audible (1.99*(1+d)*b) G → In (NearBend (d+0.004) (bendRadius/2)) G → Backing G
  | tail {G : ℋ Sound} :
      Audible (4.11*b) G → Backing G
  | add {F G : ℋ Sound} : Backing F → Backing G → Backing (F + G)
  | congr {F G : ℋ Sound} : Backing F → Ev (F = G) → Backing G

end

open Zoom

/-! ## Recovering order-s estimates -/

variable {c : ℝ} {G : ℋ Sound}

namespace Audible
variable [WiredUp] (aG : Audible c G)
include aG

theorem lip {f f' : ℋ LF} (hf : On f) (hf' : On f')
    {z : ℝ} (d : lfView.Bd (-(0.01*b)-z) (f-f')) :
    (whole).Bd (-c-z) (G f - G f') := by
  let u : ℋ (ℝ → LF) := line z f f'
  have disk : ∀ t : ℋ ℝ, K.Bd 0 t → On (u t) :=
    fun _ ht => line_lf hf hf' d ht
  have p := aG.plots disk (plot_lf hf hf' z)
  have h := difference_view (z := z) whole p (fun t ht => aG.cost (disk t ht))
  exact h.congr (by
    evt []
    change G (line _ _ _ _) - G (line _ _ _ _) = _
    rw [line_tiny, line_zero])

theorem full {f : ℋ LF} (hf : lfView.Band root 0.051 (-(0.01*b)) f) :
    (whole).Band root 0.051 (-c+0.001*b) (G f) := by
  have onF := hf.lower (Nat.zero_le _)
  refine (View.all_reg.refine_band (x := 2*a) (n := root)
    (by shop) (by shop) (aG.fine (by shop) le_rfl onF) (aG.cost onF) ?_).grow (by shop)
  intro r hr hy
  obtain ⟨g, hg, d⟩ := ExtLFKit.approx hf (r := r) (by shop [hr])
  have onG := hg.lower (Nat.zero_le _)
  exact ⟨G g, aG.fine hr hy.le onG, (aG.lip onF (onG.widen hy.le) d).mono (by shop)⟩

theorem at0 : (Ω).Band root 0.0501 (-c+0.001*b) (G (monitor 0)) := by
  have q := (aG.full (f := 0) View.Band.zero).low
  have cap := aG.fine (x := 0.0501) (f := 0) (by shop) (by shop) View.Band.zero
  exact ((View.all_reg.renew cap q).restrict View.of_sub_all).congr
    (monitor_zero.mono fun h => congrArg G h.symm)

end Audible

/-! ## Line test -/

-- Helper estimates for h on a slightly larger disk.

abbrev Room (h : ℋ TenF) : Prop := (Ω).Band root 0.051 (-0.012*b) h

section

variable [WiredUp] {h : ℋ TenF}

theorem Track.room (h : ℋ TenF) (hh : Track h) : Room h :=
  View.Band.grow hh (by shop)

theorem Room.rough (hh : Room h) : (Ω).Band 0 1 (-10) h :=
  ((hh.lower (Nat.zero_le _)).widen (by norm_num)).grow (by shop)

theorem Room.on (hh : Room h) : On (monitor h) :=
  (monitor_band (by norm_num) hh).lower (Nat.zero_le _)

-- Also public for the WKB analysis.

public theorem track_on_mul (hh : Track h) (t : ℋ ℝ) (ht : K.Bd 0 t) : On (monitor (t • h)) :=
  Room.on (by
    have r := Track.room h hh
    exact (r.const_smul ht).grow (by rw [zero_add]))

theorem monitor_plot {h : ℋ (ℝ → TenF)}
    (hh : ∀ t : ℋ ℝ, K.Bd 0 t → (Ω).Band 0 1 (-10) (h t))
    (p : (Ω).Plot .arc h) :
    lfView.Plot .arc (fun t => monitor (h t)) := by
  have po := ExtLFKit.outward_plot (k := .arc) (fun t ht => (hh t ht).cap) p
  refine (LFKit.fullLF_plot (v := fun t => outward (h t)) (fun t ht =>
    (ExtLFKit.outward_band (hh t ht)).restrict View.of_sub_all)
    (po.mono (fun _ _ => trivial))).sub ?_
  exact fun y hy =>
    .const_bd (LFKit.fullLF_base_sup.bare_val (d := lfView) y hy)

public theorem track_plot (hh : Track h) : lfView.Plot .arc (fun t => monitor (t • h)) := by
  have r := (Track.room h hh).rough
  refine monitor_plot (fun _ ht => (r.const_smul ht).grow (by rw [zero_add])) ?_
  exact fun y hy => (K.plot_id _).smul (.const_bd (r.bd.bare_val (d := Ω) y hy))

end

abbrev OutBall := View.ball (Ten ℝ) whole root 0.051

theorem weaken {u : ℋ TenF} {r s : ℝ} (hu : OutBall.Bd r u) (e : r ≤ s) :
    (Ω).Band root 0.053 s u :=
  ((View.Band.widen hu (by norm_num)).restrict View.of_sub_all).grow e

-- Through-s pricing and arc preservation after monitor.

theorem Audible.vary [WiredUp] (aG : Audible c G) :
    ((Ω).ball (Ten ℝ) root 0.051).On OutBall (-0.012*b) (-c+0.001*b) (G ∘ monitor) := by
  have cost {h : ℋ TenF} (hh : Room h) := aG.full (monitor_band (by norm_num) hh)
  refine ⟨fun hh => cost hh, fun p => ?_⟩
  have disk := p.bd
  have q := monitor_plot (fun t ht => Room.rough (disk t ht)) (View.of_ball_plot p.plot rfl)
  exact (aG.plots (fun t ht => Room.on (disk t ht)) q).ball_n _ rfl (Sat.const True)
    View.all_reg (fun t ht => (cost (disk t ht)).cap)

def jump [Cur] (G : Sound) (h : TenF) : TenF := G (monitor h) - G (monitor 0)

section

variable [WiredUp] {h h' : ℋ TenF}

private theorem jump_price (aG : Audible c G) (hh : Track h) :
    (Ω).Band root 0.053 (-c-1.67*b) (jump G h) ∧
    (Ω).Band root 0.053 (-c-3.34*b) (jump G h - rise G h) := by
  have e : -1.69*b ≤ -0.012*b := by shop
  refine ⟨weaken (aG.vary.lip_zero hh e) (by shop), ?_⟩
  refine (weaken (aG.vary.linear View.ball_handles e .zero hh) (by shop)).congr ?_
  evt []
  simp only [rise, jump, zero_add, Function.comp_apply]

theorem critical_step (main : Solo G) (hh : Track h) (ap : Approximant h h') :
    (Ω).Band root 0.053 (-3.4*b) (rise G h') ∧ Located Clear (rise G h') ∧
    Silent (rise G h') ∧
    (Ω).Band root 0.053 (-3.92*b) (jump G h - rise G h') := by
  obtain ⟨j, k⟩ := jump_price main.toAudible ap.band
  refine ⟨?_, ?_, main.silent h' ap.band ap.quiet, ?_⟩
  · refine ((j.grow (by shop)).sub (k.grow (by shop))).congr ?_
    exact Ev.all (sub_sub_cancel _ _)
  · exact View.Null.pcoeff (m := .arc) (f := fun t => G (monitor (t • h')))
      (fun t ht => main.loc _ (track_on_mul ap.band t ht)) 1
  · have d := main.vary.lip (Track.room h hh) (Track.room h' ap.band) ap.close
    refine ((weaken d (by shop)).add (k.grow (by shop))).congr ?_
    evt []
    change ((G ∘ monitor) h - _ : TenF) + (_ - _) = _
    simp only [Function.comp_apply, jump]
    abel

end

/-! ## Summing the components -/

def Home (G : ℋ Sound) : Prop :=
  ∃ s : ℋ TenF, Primary bendRadius s ∧
    (Ω).Band root 0.0501 (-4.1*b) (G (monitor 0) - s)

local notation "near" => NearBend 1.1 (4*bendRadius)

def Behind (G : ℋ Sound) : Prop :=
  ∀ h : ℋ TenF, Track h →
    ∃ t : ℋ TenF, (Ω).Band root 0.053 (-3.4*b) t ∧ Located near t ∧
    (Ω).Band root 0.053 (-3.92*b) (jump G h - t)

theorem Home.full (p : Primary bendRadius (G (monitor 0))) : Home G :=
  ⟨_, p, View.Band.zero.congr (Ev.all (sub_self _).symm)⟩

theorem Home.add {F : ℋ Sound} (f : Home F) (g : Home G) : Home (F+G) := by
  obtain ⟨s, p, e⟩ := f
  obtain ⟨t, q, d⟩ := g
  exact ⟨_, p.add q, (e.add d).congr (Ev.all (sub_add_sub_comm ..))⟩

theorem Home.congr {F : ℋ Sound} (f : Home F) (e : Ev (F = G)) : Home G := by
  obtain ⟨s, p, d⟩ := f
  exact ⟨s, p, d.congr (by evt [e] with e; rw [e])⟩

theorem Behind.add {F : ℋ Sound} (f : Behind F) (g : Behind G) : Behind (F+G) := by
  intro h hh
  obtain ⟨s, p, l, e⟩ := f h hh
  obtain ⟨t, q, m, d⟩ := g h hh
  refine ⟨s+t, p.add q, View.Null.add l m, (e.add d).congr ?_⟩
  evt []
  change (_ - _ : TenF) + (_ - _) = _
  rw [sub_add_sub_comm, jump, jump, jump, sub_add_sub_comm]; rfl

theorem Behind.congr {F : ℋ Sound} (f : Behind F) (e : Ev (F = G)) : Behind G := by
  intro h hh
  obtain ⟨s, p, l, d⟩ := f h hh
  exact ⟨s, p, l, d.congr (by evt [e] with e; rw [e])⟩

variable [WiredUp]

private theorem on_base : On (monitor 0) := Room.on View.Band.zero

theorem Home.clear (aG : Audible c G) (cmin : 1.99*b ≤ c)
    (l : In Clear G) (still : Still G) : Home G := by
  refine .full (.clear (aG.at0.grow (by shop [cmin])) (l _ on_base) ?_)
  have cap : (whole).Cap a (G (monitor 0)) :=
    View.Cap.congr still (monitor_zero.mono fun e => congrArg G e.symm)
  exact (cap.mono (by shop)).restrict (View.restrict_sub.trans View.of_sub_all)

theorem Behind.discard (aG : Audible c G) (cmin : 2.3*b ≤ c) : Behind G := by
  intro h hh
  exact ⟨0, View.Band.zero, View.Null.zero, ((jump_price aG hh).1.grow (by shop [cmin])).congr
    (Ev.all (sub_zero _).symm)⟩

private theorem near_mono {d : ℝ} (hi : d ≤ 1.09) {x : ℋ (X 4)}
    (hx : NearBend (d+0.004) (bendRadius/2) x) : near x := by
  evt [hx] with h
  obtain ⟨w, m, r, p⟩ := h
  refine ⟨w, m, r.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by shop [hi]) (by shop))
    (Real.log_pos K.one_lt).le), ?_⟩
  price only [p, dist_nonneg (x := x) (y := w.pt)]

theorem Backing.spec (bg : Backing @G) : Home @G ∧ Behind @G := by
  induction bg with
  | away a l s => exact ⟨.clear a (by shop) l s, .discard a le_rfl⟩
  | @bent G d lo hi a l =>
    refine ⟨.full (.bend d lo (by shop [hi]) (a.at0.grow (by shop [lo])) (l _ on_base)), ?_⟩
    intro h hh
    refine ⟨jump G h, ((jump_price a hh).1).grow (by shop [lo]), ?_,
      View.Band.zero.congr (Ev.all (sub_self _).symm)⟩
    exact (View.Null.sub (l _ ((Track.room h hh).on)) (l _ on_base)).restrict
      (fun _ hx => ⟨⟨hx.1, fun n => hx.2 (near_mono hi n)⟩, .refl⟩)
  | tail a =>
    refine ⟨⟨0, .clear View.Band.zero View.Null.zero View.Cap.zero, ?_⟩, .discard a (by shop)⟩
    exact (a.at0.grow (by shop)).congr (Ev.all (sub_zero _).symm)
  | add _ _ f g => exact ⟨f.1.add g.1, f.2.add g.2⟩
  | congr _ e f => exact ⟨f.1.congr e, f.2.congr e⟩

/-- Auditing the decomposition suffices. -/
theorem sufficient {W : ℋ Witness} (cert : Cert layout W)
    {F G : ℋ Sound} (solo : Solo F) (bg : Backing G)
    (sum : Ev (total W = F + G)) (x : ℝ) (hx : Closing x) :
    Interference bendRadius x (noise W) where
  cap _ := noise_cap cert hx
  base := by
    exact ((Home.clear solo.toAudible le_rfl solo.loc solo.still).add bg.spec.1).congr
      (sum.mono Eq.symm)
  step h h' hh ap := by
    have hh' : Track h := hh.widen (by shop [hx.2])
    obtain ⟨p, l, n, e⟩ := critical_step solo hh' ap
    obtain ⟨t, q, m, d⟩ := bg.spec.2 h hh'
    refine ⟨_, t, p, l, n, q, m, (e.add d).congr ?_⟩
    evt [sum] with s
    change (_ - _ : TenF) + (_ - _) = jump (total W) h - _ - _
    rw [sub_add_sub_comm, s, jump, jump, jump, sub_add_sub_comm, ← sub_sub]
    rfl

end Decomposition

section Reduction
variable [Epoch]

/-! ## Producing components by localizing emissions

We now reduce interference to three tasks:

* cell signal laws, including a gain on the multi-slot remainder;
* masks to locate bend interference with the right remaining
  duration (using geographic estimates);
* WKB test for the critical masked single-slot signal.

These are isolated here. In particular the first two tasks
do not require any WKB analysis.
-/

@[expose] public section

/-- Cells which can be relevant. All tracks here are regular. -/
structure Active (c : ℋ Cell) : Prop where
  pump : ∃ g, OverGate c g ∧ Ev g.Pumped
  input : ∃ i : ℋ Addr, Ev (i ∈ c.inputs)

abbrev Signal := Cell → Sound

def pump [Cur] (W : Witness) : Signal := fun c f =>
  compareCell (plantRun W f 0) c

/-- Region for a fine-cap bound: whole view when y≥2a, off-bend
otherwise. -/
def fineView (c : ℋ Cell) (y : ℝ) :=
  (Cell.view c).restrict (fun x => 2*a ≤ y ∨ OffBend x)

/-- Laws of the low pump signal and its slot sum approximation.
All spatial fields real. -/
structure Melody (u : ℋ Signal) : Prop where
  cost {c : ℋ Cell} {f : ℋ LF} : Ev c.Ok → On f →
    (Cell.viewGainSq c).Band 0 0.051 (-(1.99*b)) (u c f)
  fine {c : ℋ Cell} {y : ℝ} {f : ℋ LF} : Ev c.Ok →
    FineCap y → LFGood y (0.01*b) f →
    (fineView c y).Band 0 y (-(1.99*b)) (u c f)
  off {c : ℋ Cell} {f : ℋ LF} : Ev c.Ok → On f → ¬ Active c →
    (Cell.view c).Null (u c f)
  plots {c : ℋ Cell} {f : ℋ (ℝ → LF)} : Ev c.Ok →
    (∀ t : ℋ ℝ, K.Bd 0 t → On (f t)) → lfView.Plot .arc f →
    (Cell.view c).Plot .arc (fun t => u c (f t))

structure Tunes (W : ℋ Witness) (u : ℋ Signal) : Prop where
  total : Melody (pump W)
  single : Melody u
  cross {c : ℋ Cell} {f : ℋ LF} : Ev c.Ok → On f →
    (Cell.view c).Bd (-(2.3*b)) (pump W c f - u c f)

abbrev Channel := Cell → X 4 → ℝ

/-- A filtered sound. -/
def listen [Cur] (u : Signal) (l : Channel) : Sound :=
  fun f => paste (fun c x => l c x • u c f x)

/-- Active cell and in its view, where filter isn't identically
zero as a germ. -/
structure Hit (l : ℋ Channel) (c : ℋ Cell) (x : ℋ (X 4)) : Prop where
  active : Active c
  view : (Cell.view c).has x
  nz : ¬ Ev (l c =ᶠ[nhds x] 0)

/-- Mask for cell remaining duration at least d (d in units b). -/
structure Level (d : ℝ) (l : ℋ Channel) : Prop where
  band {c : ℋ Cell} : Ev c.Ok → (whole).Band 0 0 0 (l c)
  weight {c : ℋ Cell} {x : ℋ (X 4)} : Hit l c x →
    K.Bd (-2*d*b) ((Cell.viewGainSq c).w x)

def ClearDay (l : ℋ Channel) : Prop :=
  ∀ (c : ℋ Cell) (x : ℋ (X 4)), Hit l c x → Clear x ∧ OffBend x

/-- The WKB-critical cutoff. -/
structure Front (l : ℋ Channel) : Prop where
  level : Level 0 l
  clear : ClearDay l
  short {c : ℋ Cell} {x : ℋ (X 4)} : Hit l c x →
    Ev (c.hi - x 0 ≤ 0.6*b*Real.log K.val)

/-- Masks of the following form suffice:

* lead: away from bend, short
* far: away from bend, long
* bins(j): near bends, cell remaining duration from j/500 onwards.

Long means from around 0.5. -/
structure SetList (lead far : ℋ Channel) (bins : ℕ → (ℋ Channel)) : Prop where
  sum : Ev (lead + far + bins 0 = 1)
  front : Front lead
  level : Level 0.5 far
  clear : ClearDay far
  tail : Level 1.07 (bins 535)
  slices (j : ℕ) : j < 535 →
    Level (j/500) (bins j - bins (j+1)) ∧
    ∀ (c : ℋ Cell) (x : ℋ (X 4)), Hit (bins j - bins (j+1)) c x →
      NearBend (j/500 + 0.004) (bendRadius/2) x

def Channels : Prop := ∃ lead far bins, SetList lead far bins

def SafeSolo (u : ℋ Signal) : Prop :=
  ∀ l : ℋ Channel, Front l →
    ∀ h : ℋ TenF, Track h → Silent h → Silent (rise (listen u l) h)

end

variable {d : ℝ} {l : ℋ Channel} {u v : ℋ Signal}

theorem Melody.sub (h : Melody u) (k : Melody v) : Melody (u - v) where
  cost hc hf := (h.cost hc hf).sub (k.cost hc hf)
  fine hc a hf := (h.fine hc a hf).sub (k.fine hc a hf)
  off hc hf ha := (h.off hc hf ha).sub (k.off hc hf ha)
  plots hc hf p := (h.plots hc hf p).sub (k.plots hc hf p)

@[expose] public def tune [Cur] (u : Signal) (l : Channel) (f : LF) (c : Cell) : TenF :=
  fun x => l c x • u c f x

namespace Level
variable (L : Level d l) (M : Melody u) {c : ℋ Cell} {f : ℋ LF}
include L M

public theorem erased (hc : Ev c.Ok) (hf : On f) :
    ((Cell.view c).restrict (fun x => ¬ Hit l c x)).Null (tune u l f c) := by
  by_cases ac : Active c
  · refine View.Null.zero.germ fun x hx => ?_
    have g : Ev (l c =ᶠ[nhds x] 0) := by
      by_contra g
      exact hx.2 ⟨ac, hx.1, g⟩
    evt [g] with g
    exact g.mono fun y e => (by rw [tune, e]; exact (zero_smul ℝ _).symm)
  · exact ((M.off hc hf ac).smul_left
      ((L.band hc).cap.restrict View.bare_sub_all)).restrict View.restrict_sub

theorem size (hc : Ev c.Ok) (hf : On f) :
    (Cell.view c).Bd (-(1.99*b+2*d*b)) (tune u l f c) := by
  refine (View.bd_bare (d := Cell.view c)).mpr fun x hx => ?_
  by_cases h : Hit l c x
  · have uc := Scale.of_dom_bd ((M.cost hc hf).bd x hx) ((L.weight h).mul (K.pow_mag _).bd)
    exact (((L.band hc).bd.all_val x).smul uc).mono (by price only)
  · exact View.bd_bare (d := (Cell.view c).restrict (fun x => ¬ Hit l c x))
      |>.mp ((L.erased M hc hf).bd _) x ⟨hx, h⟩

variable [WiredUp]

theorem cap {y : ℝ} (hy : FineCap y) (hf : LFGood y (0.01*b) f)
    (hit : ∀ c x, Hit l c x → (fineView c y).has x) :
    (whole).Cap y (listen u l f) := by
  refine (paste_band₀ hy.1 (u := tune u l f) (b := -(1.99*b+2*d*b)) ?_).cap
  intro c hc
  have on : On f := View.Band.widen hf hy.2
  refine ((Cell.view_reg c).mono hy.1).renew_bd ?_ (L.size M hc on)
  -- Either a hit (fine cap) or the coefficient was erased.
  obtain ⟨r, h⟩ := (M.fine hc hy hf).cap.smul_left
    (((L.band hc).cap.mono (by shop [hy.1])).restrict View.bare_sub_all)
  refine ⟨r, fun j x hx => ?_⟩
  by_cases q : Hit l c x
  · exact h j x (hit c x q)
  · exact L.erased M hc on j _ x ⟨hx, q⟩

theorem audible : Audible (1.99*b+2*d*b) (listen u l) where
  cost hf := paste_bd (fun _ hc => L.size M hc hf)
  fine lo hi hf := L.cap M ⟨by shop [lo], hi⟩ hf fun _ _ h => ⟨h.view, .inl lo⟩
  plots {f} hf p :=
    paste_plot (u := fun t c => tune u l (f t) c) fun _ hc x hx =>
      (Scale.Plot.const_bd ((L.band hc).bd.all_val x)).smul (M.plots hc hf p x hx)

theorem image {p : (ℋ (X 4)) → Prop}
    (loc : ∀ c x, Hit l c x → p x) :
    In p (listen u l) := by
  intro f hf
  have n := paste_null (p := fun x => ¬ p x) (u := tune u l f)
    (fun c hc => (L.erased M hc hf).restrict
      fun x hx => ⟨⟨hx.1, fun g => hx.2 (loc c x g)⟩, .refl⟩)
  exact n.restrict fun _ hx => ⟨⟨trivial, hx.2⟩, .refl⟩

theorem day (day : ClearDay l) : In Clear (listen u l) :=
  L.image M (fun c x h => (day c x h).1)

theorem still (day : ClearDay l) : Still (listen u l) :=
  L.cap M ⟨le_rfl, by shop⟩ View.Band.zero fun c x h => ⟨h.view, .inr (day c x h).2⟩

end Level

/-! ## Checking the decomposition -/

section
variable [Cur]

theorem listen_sub (u v : Signal) (l : Channel) :
    listen (u-v) l = listen u l - listen v l := by
  ext1 f
  rw [Pi.sub_apply, listen, listen, listen, ← (paste_linear (E := Ten ℝ)).map_sub]
  exact congrArg paste (funext fun c => funext fun x => smul_sub ..)

theorem listen_add (u : Signal) (l m : Channel) :
    listen u (l+m) = listen u l + listen u m := by
  ext1 f
  rw [Pi.add_apply, listen, listen, listen, ← (paste_linear (E := Ten ℝ)).map_add]
  exact congrArg paste (funext fun c => funext fun x => add_smul ..)

theorem listen_total (W : Witness) :
    listen (pump W) 1 = total W :=
  funext fun _ => congrArg paste (funext fun _ => funext fun _ => one_smul ℝ _)

end

theorem Audible.mono {G : ℋ Sound} {c e : ℝ} (h : Audible c G) (he : e ≤ c) :
    Audible e G where
  cost hf := (h.cost hf).mono (neg_le_neg he)
  fine := h.fine
  plots := h.plots

namespace Tunes

variable [WiredUp] {W : ℋ Witness} (t : Tunes W u)

include t

theorem solo (ok : SafeSolo u) (h : Front l) : Solo (listen u l) where
  toAudible := (h.level.audible t.single).mono (by shop)
  loc := h.level.day t.single h.clear
  still := h.level.still t.single h.clear
  silent := ok l h

theorem front (h : Front l) : Backing (listen (pump W - u) l) := by
  have M := t.total.sub t.single
  refine .away ⟨?_, (h.level.audible M).fine, (h.level.audible M).plots⟩
    (h.level.day M h.clear) (h.level.still M h.clear)
  intro f hf
  refine paste_bd (u := tune (pump W - u) l f) fun c hc =>
    (View.bd_bare (d := Cell.view c)).mpr fun x hx => ?_
  exact (((h.level.band hc).bd.all_val x).smul
    ((t.cross hc hf).bare_val (d := Cell.view c) x hx)).mono (by shop)

variable {lead far : ℋ Channel} {bins : ℕ → (ℋ Channel)} (s : SetList lead far bins)
include s

theorem bins_all {j : ℕ} (hj : j ≤ 535) : Backing (listen (pump W) (bins j)) := by
  induction hj using Nat.decreasingInduction with
  | self => exact .tail ((s.tail.audible t.total).mono (by shop))
  | of_succ j hj next =>
    obtain ⟨L, h⟩ := s.slices j hj
    have lo : 0 ≤ (j : ℝ)/500 := by positivity
    have hi' : (j : ℝ)/500 ≤ 1.09 := by
      have : (j : ℝ) < 535 := by exact_mod_cast hj
      price only [this]
    have now : Backing (listen (pump W) (bins j - bins (j+1))) :=
      .bent _ lo hi' ((L.audible t.total).mono (by shop [lo])) (L.image t.total h)
    refine (now.add next).congr (Ev.all ?_)
    intro _
    rw [← listen_add, sub_add_cancel]

theorem far_all : Backing (listen (pump W) far) :=
  .away ((s.level.audible t.total).mono (by shop)) (s.level.day t.total s.clear)
    (s.level.still t.total s.clear)

end Tunes

/-- Reduction to mask geometry, signal laws and the single-slot test. -/
public theorem noising [WiredUp] (filt : Channels)
    (signals : ∀ W : ℋ Witness, Cert layout W → ∃ u : ℋ Signal, Tunes W u ∧ SafeSolo u) :
    Noising := by
  intro W cert
  obtain ⟨lead, far, bins, s⟩ := filt
  obtain ⟨u, t, ok⟩ := signals W cert
  refine sufficient cert (t.solo ok s.front)
    (((t.front s.front).add (t.far_all s)).add (t.bins_all s (Nat.zero_le _))) ?_
  evt [s.sum] with eq
  rw [listen_sub, ← add_assoc, ← add_assoc,
    add_sub_cancel, ← listen_add, ← listen_add, eq, listen_total]

end Reduction

section Masks
open Filter Topology
variable [Epoch]

/-! ## Construction of the channels

First the geographic facts about an active cell. Each channel
estimate only matters where an active cell is in view.
-/

variable {c : ℋ Cell} {x : ℋ (X 4)}

section
variable [BeamOK]

omit [BeamOK] in
public theorem Active.ok (hc : Active c) : Ev c.Ok := by
  obtain ⟨_, h, _⟩ := hc.pump
  exact h.1

public theorem Active.clean (hc : Active c) :
    Ev (∀ p, c.Has p → board.Regular p) := by
  obtain ⟨_, h, hp⟩ := hc.pump
  exact bus_or_pumped_clean h.gate h.vertex (.inr hp)

variable {i : ℋ Addr}

public theorem Active.in_port (hc : Active c) (hi : Ev (i ∈ c.inputs)) :
    Ev (c.Has (c.port i)) := by
  evt [cellNet, hc.ok, hi] with _net ok hi
  exact ok.has (c.inputs_sub hi)

theorem arrival (hc : Ev c.Ok) (hi : Ev (i ∈ c.inputs)) :
    Ev (c.birthEp (c.port i) + board.shift (c.port i) = c.outEp) := by
  evt [cellNet, hc, hi] with _net hc hi
  have m := c.inputs_sub hi
  have p := hc.has m
  by_cases h : c.leg = none
  · have g := (p.slot_input.mp (by rwa [hc.slot m])).resolve_left (not_not.mpr h)
    rw [Cell.birthEp, ite_eq_right g, Cell.outEp_none h, sub_add_cancel]
  · rw [Cell.birthEp, Cell.outEp, p.leg h]
    dsimp only
    split
    · rfl
    · exact sub_add_cancel ..

variable [DuctRegions]

theorem by_stop (hc : Ev c.Ok) (hi : Ev (i ∈ c.inputs)) :
    Cell.By (c.tube (c.port i)).stop c.hi := by
  have o : Ev (board.HasOut (c.port i)) := by
    evt [cellNet, hc, hi] with _net hc hi
    exact (hc.has (c.inputs_sub hi)).out
  obtain ⟨r, d⟩ := (DuctRegions.geo (c.birthEp (c.port i)) o).stop
  refine Cell.By.trans (Cell.By.of_bdd r ?_)
    (Cell.By.of_rev (SceneOK.bounds hc).hi_epoch.lo)
  evt [arrival hc hi, d] with h d
  rw [h, Real.norm_eq_abs, abs_one, mul_one] at d
  exact (le_abs_self _).trans d

omit [Epoch] [BeamOK] [DuctRegions] in
theorem by_time {s t : ℋ ℝ} {ε : ℝ} (h : Cell.By s t) (he : 0 < ε) :
    Ev (s - t ≤ ε*Real.log K.val) := by
  evt [h ε he] with g
  rwa [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_def_of_pos K.pos,
    Real.exp_le_exp, mul_comm] at g

theorem clear (hc : Active c) (hx : (Cell.view c).has x) (off : OffBend x) :
    Clear x := by
  obtain ⟨i, hi⟩ := hc.input
  have p := hc.in_port hi
  have o := DuctRegions.geo (c.birthEp (c.port i)) (p.mono Cell.Has.out)
  exact (o.regular (Cell.view_inside hx p) (p.mp (hc.clean.mono fun g => g _))).2 off

public theorem Front.stop {l : ℋ Channel} (f : Front l) (h : Hit l c x)
    (hi : Ev (i ∈ c.inputs)) {y : ℋ (X 4)} (dy : K.Bd (-a) (x-y)) :
    Ev ((c.tube (c.port i)).stop - y 0 ≤ 0.8*b*Real.log K.val) := by
  have p : 0 < 0.1*b := by shop
  evt [by_time (by_stop h.active.ok hi) p, f.short h, by_time (Cell.by_ball dy) p] with t u v
  price only [t, u, v]

-- A radius for adapter estimates, chosen existentially.

structure Rim (ρ : ℋ ℝ) : Prop where
  pos : Ev (0 < ρ)
  lo : K.Lo 0 ρ
  radius : Ev (2*ρ ≤ bendRadius/2)
  adapter {c : ℋ Cell} {x : ℋ (X 4)} {w : ℋ Scan.Bend} :
    Active c → (Cell.view c).has x → Ev (w ∈ bends) → Ev (dist x w.pt < 2*ρ) →
    Ev (w.remaining - (c.hi - x 0) ≤ 0.001*b*Real.log K.val)

theorem rim (m : Fourth.Margin bendRadius) : ∃ ρ : ℋ ℝ, Rim ρ := by
  obtain ⟨δ, p, d, k⟩ := DuctRegions.adapter
  let ρ : ℋ ℝ := 0.2 * min δ bendRadius
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · evt [p, m.1] with p b
    exact mul_pos (by norm_num) (lt_min p b.1)
  · have l : K.Lo 0 (min δ bendRadius) := by
      intro r hr
      evt [d.lo r hr, m.2 r hr] with a b
      rcases min_choice δ bendRadius with h | h <;> rwa [h]
    exact ((K.const_mag (by norm_num : (0.2 : ℝ) ≠ 0)).lo.mul l).mono (by norm_num)
  · evt [m.1] with b
    dsimp only [ρ]
    price only [min_le_right δ bendRadius, b.1]
  intro c x w hc hx hw dst
  obtain ⟨i, hi⟩ := hc.input
  have q := hc.in_port hi
  have near : Ev (dist x w.pt ≤ δ) := by
    evt [p, dst] with p h
    dsimp only [ρ] at h
    price only [min_le_left δ bendRadius, p, h]
  have a := Cell.By.of_rev (k (q.mono Cell.Has.out) (Cell.view_inside hx q) hw near).lo
  have t := by_stop hc.ok hi
  have l : 0 < 0.0005*b := by shop
  evt [by_time a l, by_time t l] with h g
  rw [Cell.tube] at g
  price only [h, g]

end

/-! ### Mask calculus -/

variable {d e : ℝ} {l m : ℋ Channel}

theorem Hit.fst (h : Hit (l*m) c x) : Hit l c x :=
  ⟨h.active, h.view, fun g => h.nz (g.mono fun g => g.mono fun y ey =>
    show _ * _ = (0 : ℝ) from by rw [ey]; exact zero_mul _)⟩

theorem Hit.snd (h : Hit (l*m) c x) : Hit m c x :=
  ⟨h.active, h.view, fun g => h.nz (g.mono fun g => g.mono fun y ey =>
    show _ * _ = (0 : ℝ) from by rw [ey]; exact mul_zero _)⟩

theorem Hit.sub (h : Hit (l-m) c x) : Hit l c x ∨ Hit m c x := by
  by_cases g : Ev (l c =ᶠ[𝓝 x] 0)
  · refine Or.inr ⟨h.active, h.view, fun k => h.nz ?_⟩
    evt [g, k] with g k
    exact (g.and k).mono fun y ey => sub_eq_zero.mpr (ey.1.trans ey.2.symm)
  · exact Or.inl ⟨h.active, h.view, g⟩

theorem Level.mul (h : Level d l) (k : Level e m) : Level d (l*m) where
  band hc := ((h.band hc).mul_right (k.band hc)).grow (by norm_num)
  weight g := h.weight g.fst

theorem Level.sub [Ladder] (h : Level d l) (k : Level e m) (le : d ≤ e) : Level d (l-m) where
  band hc := (h.band hc).sub (k.band hc)
  weight g := g.sub.elim h.weight (fun g => (k.weight g).mono (by shop [le]))

theorem level_zero [BeamOK] (h : ∀ c : ℋ Cell, (whole).Band 0 0 0 (l c)) : Level 0 l where
  band _ := h _
  weight g := ((Cell.viewGain_bd g.view).pow 2).mono (by norm_num)

theorem level_one [BeamOK] : Level 0 1 := level_zero fun _ =>
  View.Band.const (K.const_bd (1 : ℝ))

theorem Hit.lit (h : Hit (1-l) c x) : Ev (¬ l c =ᶠ[𝓝 x] 1) :=
  Ev.not_iff.mpr fun k => h.nz (k.mono fun g => g.mono fun _ e => sub_eq_zero.mpr e.symm)

/-! ### Time cutoff -/

/-- Filter for long remaining time (from d). -/
def late [Cur] (d : ℝ) : Channel :=
  if d = 0 then 1 else
    fun c => fog {x | (d+0.0005)*b*Real.log K.val ≤ c.hi - x 0} 1

theorem late_full [Cur] {c : Cell} {x : X 4}
    (h : (d+0.0005)*b*Real.log K.val ≤ c.hi - x 0) : late d c =ᶠ[𝓝 x] 1 := by
  unfold late
  split
  · exact .rfl
  · exact fog_eventually_one zero_lt_one (y := x) h (by simp)

theorem level_late [BeamOK] : Level d (late d) := by
  unfold late
  by_cases z : d = 0
  · subst d
    simpa only [ite_true] using level_one
  simp only [ite_eq_right z]
  refine ⟨fun _ => fog_band (Ev.all zero_lt_one)
    ((K.const_mag (one_ne_zero' ℝ)).lo.mono (by simp)) _, fun {c x} h => Scale.Bd.of_le ?_⟩
  have room := by_time (s := 2) (t := 0) (ε := 0.0005*b)
    (Cell.By.of_bdd 2 (Ev.all (by norm_num))) (by shop)
  evt [room, Ev.not_iff.mpr h.nz] with g nz
  have low : d*b*Real.log K.val ≤ c.hi - x 0 := by
    by_contra! l
    apply nz
    refine fog_eventually_zero zero_lt_one (fun y hy => ?_)
    change _ ≤ c.hi - y 0 at hy
    have coord : x 0 - y 0 ≤ dist x y := (le_abs_self _).trans (dist_le_pi_dist x y 0)
    price only [coord, hy, g, l]
  change ‖Real.exp (x 0 - c.hi) ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.exp_nat_mul, Real.rpow_def_of_pos K.pos,
    Real.exp_le_exp]
  push_cast
  price only [low]

theorem both_late [Ladder] (le : d ≤ e) (h : Hit (late d - late e) c x) :
    Ev (c.hi - x 0 ≤ (e+0.0005)*b*Real.log K.val) := by
  evt [Ev.not_iff.mpr h.nz] with nz
  by_contra! l
  have g := late_full (d := d) ((mul_le_mul_of_nonneg_right
    (show (d+0.0005)*b ≤ (e+0.0005)*b by shop [le]) (Real.log_pos K.one_lt).le).trans l.le)
  exact nz ((g.and (late_full l.le)).mono fun _ hs =>
    sub_eq_zero.mpr (hs.1.trans hs.2.symm))

/-! ### Bend cutoff -/

def bend [Cur] (ρ : ℝ) : Channel := fun _ =>
  fog {x | ∃ w ∈ bends, x = w.pt} ρ

variable {ρ : ℋ ℝ}

namespace Rim

variable (r : Rim ρ)
include r

theorem band [BeamOK] : Level 0 (bend ρ) :=
  level_zero fun _ => fog_band r.pos (r.lo.mono (by simp)) _

theorem day [BeamOK] [DuctRegions] : ClearDay (1 - bend ρ) := by
  intro c x h
  suffices off : OffBend x from ⟨clear h.active h.view off, off⟩
  intro w hw
  refine r.lo.mono_left ?_
  evt [r.pos, hw, h.lit] with p hw n
  rw [Real.norm_of_nonneg p.le, ← dist_eq_norm]
  by_contra! d
  exact n (fog_eventually_one p ⟨w, hw, rfl⟩ d.le)

theorem bin_slice [BeamOK] {d e : ℝ} (step : e = d + 1/500) :
    let diff : ℋ Channel := late d * bend ρ - late e * bend ρ
    Level d diff ∧ ∀ (c : ℋ Cell) (x : ℋ (X 4)), Hit diff c x →
      NearBend (d+0.004) (bendRadius/2) x := by
  simp only [← sub_mul]
  have le : d ≤ e := by rw [step]; price only
  refine ⟨(level_late.sub level_late le).mul r.band, ?_⟩
  intro c x h
  have found : Ev (∃ w ∈ bends, dist x w.pt < 2*ρ) := by
    evt [Ev.not_iff.mpr h.snd.nz, r.pos] with nz p
    by_contra! g
    apply nz
    apply fog_eventually_zero p
    rintro _ ⟨w, hw, rfl⟩
    exact g w hw
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp found
  have t := r.adapter h.active h.view (hw.mono And.left) (hw.mono And.right)
  have s := both_late le h.fst
  subst e
  evt [hw, t, s, r.radius] with hw t s bnd
  refine ⟨w, hw.1, ?_, hw.2.le.trans bnd⟩
  price only [t, s, mul_nonneg (show 0 ≤ b by shop) (Real.log_pos K.one_lt).le]

theorem set [BeamOK] [DuctRegions] : Channels := by
  have off_level := level_one.sub r.band le_rfl
  refine ⟨(1 - late 0.5) * (1 - bend ρ), late 0.5 * (1 - bend ρ),
    fun j => late (j/500) * bend ρ, ?_, ?_, level_late.mul off_level,
    fun _ _ h => r.day _ _ h.snd, ?_, fun _ _ => r.bin_slice (by push_cast; ring)⟩
  · evt []
    simp only [Nat.cast_zero, zero_div]
    rw [show late 0 = 1 by rw [late, ite_eq_left rfl]]
    rw [← add_mul, sub_add_cancel, one_mul, one_mul, sub_add_cancel]
  · refine ⟨(level_one.sub level_late (by norm_num)).mul off_level,
      fun _ _ h => r.day _ _ h.snd, ?_⟩
    intro c x h
    evt [h.fst.lit] with nz
    by_contra! l
    apply nz
    apply late_full
    exact (mul_le_mul_of_nonneg_right
      (show (0.5 + 0.0005)*b ≤ 0.6*b by shop) (Real.log_pos K.one_lt).le).trans l.le
  · rw [show (↑(535 : ℕ) : ℝ) / 500 = 1.07 by norm_num]
    exact level_late.mul r.band

end Rim

end Masks

/-- The channel masks can be chosen. -/
public theorem channels : Usually Channels := by
  generic e =>
    have : WiredUp := demand% wiredUp
    have : DuctRegions := demand% ductRegions
    obtain ⟨_, r⟩ := rim (demand% bendZones).margin
    exact r.set

section CellLaws
variable [Epoch]

/-! ## Propagating the fine cap

Propagate through the bank circuit from the certified fine
oscillator cuts. The comparison signal takes input tapes only
from the bank. Cell by cell, PlantTwist applies to the raw solves
producing the comparison, even though ordinary cell bounds are at
larger caps. This gives the fine cap on the outgoing traces;
moreover in the bank itself the same holds for the actual solver,
by diagonality.
-/

variable {y : ℝ}

-- A trace carries a fine cap in powers.

def Finer (y : ℝ) (u : ℋ HTrace) : Prop :=
  ∃ (v : ℋ HTrace) (c : ℝ), Safe (y-a) c v ∧ K.TrSimilar u v

namespace Finer
variable {u v : ℋ HTrace} {d p : ℝ}

theorem of_safe (h : Safe (y-a) p u) : Finer y u :=
  ⟨_, _, h, .refl⟩

theorem similar (h : Finer y u) (e : K.TrSimilar u v) : Finer y v := by
  obtain ⟨_, _, s, g⟩ := h
  exact ⟨_, _, s, e.symm.trans g⟩

theorem better (h : Finer y u) (hu : Safe d p u) : Safe (y-a) p u := by
  obtain ⟨_, _, s, g⟩ := h
  exact (s.of_similar hu g.symm).renew hu.pays

end Finer

variable {c : ℋ Cell} {g : ℋ Gate} {i : ℋ Addr} {r : ℋ Run}

theorem stage [BeamOK] (hg : OverGate c g) (hp : Ev g.Pumped) : FineScene c := by
  by_cases l : Ev (c.leg = none)
  · left
    evt [l, hg.vertex] with l e
    exact ⟨l, _, e⟩
  · right
    have clean := bus_or_pumped_clean hg.gate hg.vertex (.inr hp)
    evt [Ev.not_iff.mpr l, clean, hg.ok] with l k hc
    obtain ⟨p, e⟩ := Option.ne_none_iff_exists'.mp l
    exact ⟨p, e, k p (hc.leg e)⟩

public theorem Active.stage [BeamOK] (hc : Active c) : FineScene c := by
  obtain ⟨_, hg, hp⟩ := hc.pump
  exact Audio.stage hg hp

@[expose] public def mute (q : Addr → Bool) (u : Feed) : Feed :=
  fun i => if q i then u i else 0

-- The reference inputs (even if some are muted) are pump-only.

theorem stage_pump (r : ℋ Run) (s : FineScene c) (q : ℋ (Addr → Bool)) :
    PumpOnly c (mute q (r.reference c)) := by
  refine ⟨s, fun h _ _ w => ?_⟩
  refine Scale.TrVanish.zero.congr ?_
  evt [h, w] with h w
  simp [mute, Run.reference, Cell.useCmp, h.1, Cell.pumps, w]

def Slim (y : ℝ) (r : ℋ Run) (c : ℋ Cell) : Prop :=
  Cell.disk c y (r.reference c)

structure Sparse (y : ℝ) (r : ℋ Run) : Prop where
  cap : FineCap y
  exec : Exec 0.051 r
  fine : LFGood y 1.001 r.lf
  cuts {s : ℋ Socket} : CutOf .bank layout s → ∀ n : ℋ ℤ, Finer y (s.raw (r.take s n))

def ThinTake (y : ℝ) (r : ℋ Run) (s : ℋ Socket) : Prop :=
  ∀ n : ℋ ℤ, Finer y (s.raw (r.take s n))

def ThinGive (y : ℝ) (r : ℋ Run) (s : ℋ Socket) : Prop :=
  ∀ n : ℋ ℤ, Finer y (s.raw (r.give s n))

def ThinStart (y : ℝ) (r : ℋ Run) (g : ℋ Gate) : Prop :=
  ∀ i : ℋ Addr, Ev (i ∈ g.ins) → Ev ((g.consumes i).strong = true) →
    ThinTake y r (g.consumes i)

theorem journal_raw [Cur] (r : Run) (c : Cell) :
    r.journal c .cmp = c.raw r.lf (r.reference c) :=
  Cell.run_cmp ..

namespace Sparse
open scoped EvRW

variable [Powered] [PlantTwist] (s : Sparse y r)
include s

omit [PlantTwist] in
theorem slim_of (hc : Ev c.Ok)
    (h : ∀ i : ℋ Addr, Ev (i ∈ c.inputs) → Finer y (r.reference c i)) :
    Slim y r c :=
  fun i hi => (h i hi).better ((s.exec.running hc).cmp i hi)

theorem endcap (hc : Ev c.Ok) (st : FineScene c) (h : Slim y r c)
    (hi : Ev (i ∈ c.slots)) :
    Finer y (c.give (r.journal c .cmp) i) := by
  have law : PlantCapLaw c y (r.journal c .cmp) := by
    simp only [journal_raw]
    exact PlantTwist.raw hc s.cap s.fine h (stage_pump r st (fun _ => true))
  exact Finer.of_safe (law.give hi (Cell.give_safe hc s.exec.cap
    ((s.exec.journal_bounds hc).at_field .cmp).env i hi))

theorem slim_cell (hg : OverGate c g) (hp : Ev g.Pumped) (start : ThinStart y r g) :
    Slim y r c := by
  have fine (i : ℋ Addr) (hi : Ev (i ∈ c.root.inputs)) :
      Finer y (r.reference c.root i) := by
    evrw [hg.inputs] at hi
    change Finer _ (c.pumps (r.loading c) i)
    rcases socket_strength_cases (g.consumes i) with t | t
    · evrw [hg.strong_keep t (r.loading c), Run.loading_gate r hg]
      exact start i hi t _
    · evrw [hg.weak_zero t (r.loading c)]
      exact .of_safe (p := 0) .zero
  refine s.slim_of hg.ok fun i hi => ?_
  by_cases hl : Ev (c.leg = none)
  · have e := hl.mono Cell.root_eq
    evrw [← e] at hi
    evrw [← e]
    exact fine i hi
  have root := s.slim_of hg.root.ok fine
  have leg := Ev.not_iff.mpr hl
  refine (s.endcap hg.root.ok (stage hg.root hp) root
    ((Cell.edge_root hg.ok leg hi).mono fun e => e.slot)).similar (.of_eq ?_)
  evt [leg]
  rw [Run.reference, Cell.useCmp, ite_eq_right leg]
  rfl

theorem step (hg : OnBoard g) (hz : Ev (g.zone = .bank)) (start : ThinStart y r g)
    (hi : Ev (i ∈ g.links)) : ThinGive y r (g.sends i) := by
  intro n
  let m : ℋ ℤ := n - g.shift i
  have h := over_flight hg (hi.mono fun h => (Gate.mem_links.mp h).1) m
  have hp : Ev g.Pumped := hz.mono Or.inl
  have k := s.endcap h.ok (stage h hp) (s.slim_cell h hp start) Cell.flight_slot
  -- In the bank there is no comparison distinction in powers.
  have twin := Cell.give_eq h.ok ((s.exec.running h.ok).diagonal (h.bank_pumps hz)).1
  have k' := k.similar (twin i Cell.flight_slot).symm
  simpa only [m, sub_add_cancel] using k'.similar (s.exec.journal_socket_give hg hi m)

theorem bank {σ : ℋ Socket} (l : Live σ) (z : Ev (σ.zone = .bank)) :
    ThinTake y r σ := by
  refine (propagate Initial.bank (ThinTake y r) (ThinGive y r) ?_ ?_ ?_ ?_ σ l z).1
  · intro σ τ h e n
    exact (h n).similar (.of_eq (by evt [e] with e; rw [e]))
  · intro σ z o
    refine s.cuts ?_
    evt [o.1, o.2, z] with l o z
    rcases o with h | h
    · exact ⟨l, h, z⟩
    · cases z.symm.trans h.1
  · intro _ hz hg t _ hi
    exact s.step hg hz (fun i hi _ => t i hi) hi
  · intro σ l o h n
    exact (h n).similar (l.core_sim_raw (s.exec.join l o n).symm)

theorem slim (hc : Active c) : Slim y r c := by
  obtain ⟨g, hg, hp⟩ := hc.pump
  refine s.slim_cell hg hp fun i hi t => ?_
  have l := hg.gate.consumes hi
  exact s.bank l (t.mp (l.emit.mono fun d => d.strong))

end Sparse

variable [Powered] {W : ℋ Witness} (cert : Cert layout W) {f : ℋ LF}

include cert in
theorem ok (hf : On f) : PlantOK 0.051 W f 0 where
  cert := cert
  cap := ⟨by shop, le_rfl⟩
  lf := hf
  cuts _ _ := ⟨.zero, .zero⟩

include cert in
theorem exec (hf : On f) : Exec 0.051 (plantRun W f 0) :=
  (ok cert hf).disk_exec

include cert in
theorem sparse (hy : FineCap y) (hf : LFGood y (0.01*b) f) :
    Sparse y (plantRun W f 0) where
  cap := hy
  exec := exec cert (View.Band.widen hf hy.2)
  fine := View.Band.grow hf (by shop)
  cuts {s} cut n := by
    have l : Live s := cut.mono And.left
    have t := cert.bank.ok hy
      (View.Band.grow hf (show _ ≤ -(1.005) by shop)) s cut n
    refine (Finer.of_safe (t.safe.smul l.core_raw)).similar (.of_eq ?_)
    evt [take_plug (.inl rfl) cut] with h
    rw [h]; rfl

/-! ## Total and single signals -/

@[expose] public section

def onlySlot (i j : Addr) : Bool := decide (j = i)

/-- Partial comparison load. -/
def clip [Cur] (W : Witness) (q : Addr → Bool) (c : Cell) (f : LF) : Feed :=
  mute q ((plantRun W f 0).reference c)

/-- Low solver output with selected input slots muted. -/
def voice [Cur] (W : Witness) (q : Addr → Bool) : Signal := fun c f =>
  unC (c.raw f (clip W q c f)).low

/-- Sum over single slots. -/
def single [Cur] (W : Witness) : Signal := fun c f x =>
  ∑ i ∈ c.inputs, voice W (onlySlot i) c f x

end

omit [Powered] in
theorem voice_all [Cur] (W : Witness) : voice W (fun _ => true) = pump W := by
  funext c f
  rw [pump, compareCell, journal_raw]
  rfl

variable (q : ℋ (Addr → Bool))

omit [Powered] in
theorem muted {u : ℋ Feed} {s : ℋ (Finset Addr)} {p : ℝ} (hu : Fed s y p u) :
    Fed s y p (mute q u) := by
  intro i hi
  by_cases t : Ev (q i = true)
  · exact (hu i hi).congr (t.mono fun h => (ite_eq_left h).symm)
  · exact Safe.zero.congr ((Ev.not_iff.mpr t).mono fun h => (ite_eq_right h).symm)

public theorem feedLF (hf : On f) : BeamLF 0.051 f :=
  ⟨⟨by shop, le_rfl⟩, View.Band.grow hf (by shop)⟩

omit [Powered] in
/-- Off-bend is stable at scale a. -/
public theorem off_close {x z : ℋ (X 4)} (hx : OffBend x) (dz : K.Bd (-a) (z-x)) :
    OffBend z := by
  have g : ¬ K.Lo 0 (z-x) := fun h => (neg_lt_zero.mpr a_pos).not_ge (h.le dz)
  intro w hw
  refine ((hx w hw).add g).congr ?_
  evt []; abel

theorem fine_reg : (fineView c y).Reg a :=
  Cell.reg_of_ball _ _ fun _ _ hx dy =>
    ⟨⟨Cell.view_ball hx.1 dy, hx.2.imp_right (fun h => off_close h dy)⟩, .refl⟩

section
include cert

theorem clip_rich (hf : On f) (hc : Ev c.Ok) :
    Fed c.inputs 0.051 (b-stepLoss + Cell.duration c) (clip W q c f) :=
  muted q ((exec cert hf).rich hc).comparison

public theorem clip_disk (hf : On f) (hc : Ev c.Ok) :
    Cell.disk c 0.051 (clip W q c f) :=
  muted q ((exec cert hf).running hc).cmp

theorem clip_plot {f : ℋ (ℝ → LF)} (d : ∀ t : ℋ ℝ, K.Bd 0 t → On (f t))
    (p : lfView.Plot .arc f) (hc : Ev c.Ok) :
    FedPlots c.inputs .arc (fun t => clip W q c (f t)) := by
  have plot := PlantOps.plots (m := .arc) (d := 0) (fun t ht => ok cert (d t ht)) p (fun _ _ => .zero)
  intro i hi
  by_cases t : Ev (q i = true)
  · exact (plot.reference_cell (fun t ht => exec cert (d t ht)) hc i hi).congr
      (fun _ _ => t.mono fun h => (ite_eq_left h).symm)
  · exact Scale.TrPlots.zero.congr
      (fun _ _ => (Ev.not_iff.mpr t).mono fun h => (ite_eq_right h).symm)

theorem voice_off (hc : Ev c.Ok) (hf : On f) (ha : ¬ Active c) :
    (Cell.view c).Null (voice W q c f) := by
  have e : FedEq c.inputs ((plantRun W f 0).reference c) 0 := by
    rcases Exec.pumped_case hc with h | h
    · intro i hi
      exact (ha ⟨h, i, hi⟩).elim
    exact (exec cert hf).reference_null hc h
  refine (Cell.raw_null_of_feed hc (feedLF hf) (clip_disk cert q hf hc) ?_).low.map reCL
  intro i hi
  by_cases t : Ev (q i = true)
  · exact (Scale.TrSimilar.of_eq (t.mono fun h => ite_eq_left h)).trans (e i hi)
  · exact .of_eq ((Ev.not_iff.mpr t).mono fun h => ite_eq_right h)

variable [PlantTwist]

theorem clip_fine (hc : Active c) (hy : FineCap y) (hf : LFGood y (0.01*b) f) :
    Cell.disk c y (clip W q c f) :=
  muted q ((sparse cert hy hf).slim hc)

omit [PlantTwist] in
theorem voice_band (hc : Ev c.Ok) (hf : On f) :
    (Cell.viewGainSq c).Band 0 0.051 (-(1.99*b)) (voice W q c f) := by
  have law := Cell.raw_cost hc (feedLF hf) (by shop) (clip_rich cert q hf hc)
  exact (law.bounds.low.map reCL).grow (by shop)

theorem voice_melody : Melody (voice W q) where
  cost hc hf := voice_band cert q hc hf
  plots {c f} hc d p := by
    have raw := Cell.raw_plots (m := .arc) (u := fun t => clip W q c (f t)) hc
      (fun t ht => feedLF (d t ht)) (fun t ht => clip_disk cert q (d t ht) hc)
      (p.mono (fun _ hx => (Cell.view_sub c _ hx).1))
      (clip_plot cert q d p hc)
    exact fun x hx => (raw.low x hx).map reCL
  off hc hf ha := voice_off cert q hc hf ha
  fine {c y f} hc hy hf := by
    have on : On f := View.Band.widen hf hy.2
    refine (fine_reg.mono hy.1).renew_bd ?_
      (((voice_band cert q hc on).restrict (Cell.view_sub_sq c)).bd.restrict View.restrict_sub)
    by_cases ha : Active c
    · have law := PlantTwist.raw hc hy (sparse cert hy hf).fine (clip_fine cert q ha hy hf)
        (stage_pump _ ha.stage q)
      by_cases lo : 2*a ≤ y
      · exact ((law.low.1.mono (max_le le_rfl lo)).map reCL).restrict View.restrict_sub
      · exact (law.low.2.map reCL).restrict fun _ hx => ⟨⟨hx.1, hx.2.resolve_left lo⟩, .refl⟩
    · exact (voice_off cert q hc on ha).cap.restrict View.restrict_sub

end

public theorem count_slots (hc : Ev c.Ok) :
    K.Bd 0 (c.inputs.card : ℋ ℝ) :=
  BP.inputs_small hc

include cert in
theorem single_melody [PlantTwist] : Melody (single W) where
  cost {c f} hc hf :=
    (View.Band.hsum (a := fun i => voice W (onlySlot i) c f)
      (count_slots hc) (fun _ _ => (voice_melody cert _).cost hc hf)).grow (by rw [add_zero])
  fine {c y f} hc hy hf :=
    (View.Band.hsum (a := fun i => voice W (onlySlot i) c f)
      (count_slots hc) (fun _ _ => (voice_melody cert _).fine hc hy hf)).grow (by rw [add_zero])
  plots {c f} hc d p x hx :=
    Scale.Plot.hsum (f := fun i t => voice W (onlySlot i) c (f t) x)
      (count_slots hc) (fun _ _ => (voice_melody cert _).plots hc d p x hx)
  off {c f} hc hf ha :=
    View.Null.hsum (a := fun i => voice W (onlySlot i) c f)
      (count_slots hc).modt (fun _ _ => (voice_melody cert _).off hc hf ha)

include cert in
public theorem solo_load [PlantTwist] {f : ℋ (ℝ → LF)}
    (d : ∀ t : ℋ ℝ, K.Bd 0 t → On (f t)) (p : lfView.Plot .arc f)
    (z : LFGood a (0.01*b) (f 0))
    (hc : Active c) (hi : Ev (i ∈ c.inputs)) :
    SingleLoad c a (c.port i) (fun t => clip W (onlySlot i) c (f t)) where
  bound := ⟨_, fun t ht => clip_rich cert _ (d t ht) hc.ok⟩
  plots := clip_plot cert _ d p hc.ok
  only _ _ j _ e := by
    refine Scale.TrVanish.zero.congr ?_
    evt [cellNet, hi, hc.ok, e] with _net hi hc e
    rw [hc.slot (c.inputs_sub hi)] at e
    simp [clip, mute, onlySlot, e]
  zero := ⟨_, clip_fine cert _ hc ⟨le_rfl, by shop⟩ z⟩

end CellLaws

open BP
variable [Epoch]

/-! ## Price of the multi-slot remainder

Price witness bookkeeping: high cost with three or more leaves;
lists shorter than this (producing neutral) cancel in the
difference, as they use only one slot.
-/

def spots (i : Addr) : Set BP.Spot := {v | v.1 = i}

omit [Epoch] in
theorem muted_keep (u : Feed) (i : Addr) :
    keep (fun _ => u) (spots i) true = mute (onlySlot i) u := by
  funext j n
  rw [keep_apply]
  by_cases h : j = i <;> simp [spots, h, mute, onlySlot]

variable [Powered] {c : ℋ Cell}

theorem cheap_leaf (hc : Ev c.Ok) {u : ℋ Feed}
    (hu : Fed c.inputs 0.051 (b-stepLoss + Cell.duration c) u)
    {n : ℕ} {w : ℋ (Fin n → BP.Spot)}
    (leaf : Bill c 0 (fun _ => u) (2.3*b) w) :
    Ev (∃! i, i ∈ c.inputs ∧ ∀ j, w j ∈ spots i) := by
  have few : n = 1 ∨ n = 2 := by
    have low := leaf.cost (fun _ => b-stepLoss + Cell.duration c) fun i _ =>
      (hu _ (leaf.mem i)).pays _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at low
    have lt : n < 3 := by
      by_contra! big
      have big' : (3 : ℝ) ≤ n := by exact_mod_cast big
      refine low.not_ge (le_trans ?_ (mul_le_mul_of_nonneg_right big' ?_)) <;>
        rw [add_sub_add_right_eq_sub] <;> shop
    have pos := leaf.pos
    omega
  rcases few with rfl | rfl
  · evt [leaf.mem 0] with m
    exact ⟨_, ⟨m, fun j => by rw [Subsingleton.elim j 0]; rfl⟩, fun _ h => Eq.symm (h.2 0)⟩
  · evt [cellNet, hc, leaf.mem 0, (leaf.tone 0).nonzero, leaf.word] with _net hc m nz e
    rw [letters, Fin.sum_univ_two, Far.Recipe.proj_add] at e
    have h : (w 0).1 = (w 1).1 := by
      refine ((CellNet.book_ok.recipe hc.vertex).single_unique
        (n := -(w 1).2) ?_).2 nz
      rw [Finsupp.single_neg, Far.Recipe.proj_neg]
      exact eq_neg_of_add_eq_zero_left e
    refine ⟨_, ⟨m, fun j => ?_⟩, fun _ g => Eq.symm (g.2 0)⟩
    fin_cases j
    · rfl
    · exact h.symm

variable {W : ℋ Witness} (cert : Cert layout W)
include cert

/-- Comparison signals with their singleton approximation, completing
all the estimates except the WKB test (`SafeSolo`). -/
public theorem tunes [PlantTwist] : Tunes W (single W) where
  total := by
    simpa only [voice_all] using voice_melody cert (fun _ => true)
  single := single_melody cert
  cross {c f} hc hf := by
    refine (View.bd_bare (d := Cell.view c)).mpr fun x hx => ?_
    let u : ℋ Feed := (plantRun W f 0).reference c
    have disk : Disk c 0.051 (fun _ => u) :=
      fun _ => ((exec cert hf).running hc).cmp
    have test := (lf_obs hx).raw hc (feedLF hf)
    have bd := test.split disk (count_slots hc) spots
      (cheap_leaf hc ((exec cert hf).rich hc).comparison)
    have map {z : ℋ (Ten ℂ)} (hz : K.Bd (-(2.3*b)) z) : K.Bd (-(2.3*b)) (reCL z) := by
      refine hz.mono_left (Ev.all ?_)
      intro _
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i =>
        (Complex.abs_re_le_norm _).trans (norm_le_pi_norm z i)
    refine (map bd).congr ?_
    evt []
    simp only [muted_keep]
    rw [map_sub, map_sum, ← voice_all]
    rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PlantOps.Audio
