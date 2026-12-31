module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Hull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Shift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroBoxCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroPatchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Box.OptInverseLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Along a mild sector (EDrop)

Transfer to optical coordinates. Establish WKB host hypotheses
plus the bridge conditions for crossing the short optical window.

The calculation of coefficients is a two-step pullback of the
physical PDE: first wide coordinates, then the relative change
(optical to wide). *Principal*: go directly optical by the frame
normalization; here it's important our PDE normalization is on
the correct scale throughout the box. *First order*: wide pull
bounds as in deep sectors; then relative coordinate change using
inverse-Jacobian bounds and the null structure (no second longitudinal
derivative needed in low estimates).

We assemble the common interface `Spar`,
both for deep and mild sectors. Main result `Spar.obtainable`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance EvRW

set_option synthInstance.maxSize 512
open scoped Accelerate
open Slab Win Gauge Filter Topology Opt.Mild
open Ep (K p)

variable [Epoch] {k : Shape} {t : Embarked k}

/-- Our chart through a mild wide sector. -/
structure Coast (c : WideSector t) where
  D : ℋ Deck
  mild : MildSide c.w
  opt : Short c.w.center c.w.s D

variable {c : WideSector t} {y : ℋ (X 4)}

namespace Coast

variable (g : Coast c)

/-- Host relative chart, optical to wide. -/
def shore [Cur] : Map :=
  ⟨c.w.coord ∘ g.D.host.y, g.D.host.inv ∘ c.w.event⟩

/-- P: host operator in optical coordinates. -/
def coast [Cur] : Pair k.Idx :=
  (wide t.toVoyage .host c.w).pull g.shore

/-- Direct pull of actual operator in optical coordinates. -/
def present [Cur] : Pair k.Idx :=
  c.w.z • (t.pipes .act).pull (mapBox g.D.act)

/-- Q: actual; we may just take the host operator off the shutter. -/
def lee [Cur] : Pair k.Idx :=
  fun y => if g.D.w < |y 0| then g.coast y else g.present y

/-! ## Consistency of presentations -/

lemma valid : Ev g.D.Valid := g.opt.valid

lemma warm : Warm g.D :=
  ⟨c.w, c.good, g.mild, g.opt⟩

lemma ticket : Ticket g.D := .inr g.warm

lemma dom : Ev (g.D.dom = rect 0.5 1 shortTimes) :=
  g.opt.size_act.mono fun a => a.dom

lemma bounded (hy : Ev (y ∈ g.D.dom)) : ordinary.Dom y 1 := by
  refine ⟨1, ?_⟩
  evt [g.dom, hy] with dom hy
  rw [dom] at hy
  rw [← X.cons_tail y, X.norm_cons, ← X.cons_tail (X.tail y), X.norm_cons]
  simpa using! max_le (hy.1.le.trans (by norm_num : (0.5:ℝ) ≤ 1))
    (max_le (abs_lt.mpr hy.2.1).le hy.2.2.le)

lemma host (hy : Ev (y ∈ g.D.dom)) : Ev (y ∈ g.D.host.dom) :=
  g.ticket.host hy

variable [Ground]

lemma at_shore :
    Ev (∀ y ∈ g.D.dom, g.shore.At y) := by
  evt [c.good.fullMap, c.good.right, g.valid] with f r v
  have a (z : X 4) : Map.At ⟨c.w.coord, c.w.event⟩ z := by
    rw [← r z]
    exact (f (c.w.coord z)).inverse
  intro y hy
  have b := (a _).comp (box_at (y := y) v.host (by rwa [v.same]))
  simpa only [shore, Map.comp, mapBox] using b

lemma settle : Ev (c.w.map.comp g.shore = mapBox g.D.host) := by
  evt [c.good.right] with h
  simp only [mapBox, shore, Map.comp, Win.map, Function.comp_def, h _]

lemma shows :
    Ev (∀ y ∈ g.D.dom, Presents g.coast (t.pipes .host) (mapBox g.D.host) c.w.z y) := by
  evt [wide_presents t.toVoyage c.good .host, g.at_shore, g.settle] with s f e
  intro y hy
  simpa only [e, one_mul] using! (s _).comp (Presents.pull (f _ hy))

omit [Ground] in
lemma agree (hy : Ev (y ∈ g.D.dom)) (h : Ev (g.D.w < |y 0|)) :
    Ev (g.D.act.y =ᶠ[𝓝 y] g.D.host.y) := by
  evt [g.valid, hy, h] with v hy h
  filter_upwards [v.act.open_dom.mem_nhds hy,
    (continuous_apply 0).abs.continuousAt.eventually (eventually_gt_nhds h)]
    with z hz e
  exact (v.off z hz e).1

lemma presents [Ladder] [Anchored] :
    Ev (∀ y ∈ g.D.dom, Presents g.lee (t.pipes .act) (mapBox g.D.act) c.w.z y) := by
  refine Ev.forall_imp.mpr fun y hy => ?_
  by_cases h : Ev (g.D.w < |y 0|)
  · evt [hy, h, g.valid, g.shows, g.agree hy h, (t.pipe_ok.pair _ g.ticket).off]
      with hy h v s a p
    exact (s _ hy).agree (box_at v.act hy) a (ite_eq_left h) (p _ hy h)
  · evt [hy, Ev.not_iff.mpr h, g.valid] with hy h v
    have e := (Presents.pull (P := t.pipes .act) (box_at v.act hy)).scale c.w.z
    rw [mul_one] at e
    exact e.agree e.chart (EventuallyEq.refl _ _) (ite_eq_right h) rfl

end Coast

/-! ## The principal part -/

namespace Coast

open ER

/-- PDE z-normalization relative to the box metric. -/
def normal [Cur] (B : Box) (y : X 4) : ℝ :=
  (step y)⁻¹ * ((tensor B.g (B.y y)).inv 0 0)⁻¹

def level [Cur] (B : Box) (y : X 4) : ℝ :=
  normal B y * (-(B.lapse y)⁻¹)

variable [Ground] [Anchored] (g : Coast c)

/-- Straight-frame formulas for P's diagonal principal part. -/
private lemma law :
    Ev (∀ y ∈ g.D.dom, Box.InverseLaw g.D.host y (g.coast.a y) (normal g.D.host y)) := by
  evt [g.shows, g.valid, g.opt.depth, c.good.center, g.opt.host, Anchored.ax.temporal]
    with p v d cl e h
  intro y hy
  have hp := (p y hy).metric (h .host _)
  have m : keel.bed .host = g.D.host.g := e.1.symm
  have hw : g.D.host.depth y = c.w.z * step y := by
    rw [(d y hy).1, z, ← cl.2.1, mul_assoc]
    unfold Center.d
    rw [depth_shift]
  have u : g.coast.a y = normal g.D.host y • (g.D.host.metric y).inv := by
    simp only [hp, weight, metal, m, normal, Box.metric, Box.J, hw, Mat.inv_smul,
      inv_inv, smul_smul, pullMetric, mapBox]
    have : step y ≠ 0 := Real.exp_ne_zero _
    congr 1
    field_simp
  rw [u]
  exact Box.inverse_law v.host (v.same.symm ▸ hy) (v.straight y hy) _

private lemma law_germ (hy : Ev (y ∈ g.D.dom)) :
    Ev (∀ᶠ z in 𝓝 y, Box.InverseLaw g.D.host z (g.coast.a z) (normal g.D.host z)) := by
  evt [hy, g.ticket.opened, g.law] with hy op h
  exact eventually_of_mem (op.mem_nhds hy) h

end Coast

namespace Plank

variable {s r : ℋ ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ℋ (X 4 → E)}

lemma congr (h : Plank f y s) (e : Ev (g =ᶠ[𝓝 y] f)) : Plank g y s :=
  ⟨h.1.congr e, h.2.congr e⟩

lemma mono (h : Plank f y s) (m : ordinary.Dom s r) : Plank f y r :=
  ⟨h.1.mono m, h.2⟩

lemma neg (h : Plank f y s) : Plank (fun z => -f z) y s :=
  ⟨h.1.neg, h.2.neg⟩

end

variable {f g : ℋ (X 4 → ℝ)}

lemma mul (h : Plank f y 1) (j : Plank g y s) :
    Plank (fun z => f z * g z) y s := by
  simpa only [one_mul] using! And.intro (h.1.mul j.1) (h.2.mul j.2)

lemma const (v : ℝ) : Plank (fun _ => v) y 1 :=
  ⟨.fixed v, .fixed v⟩

lemma step_inv (hy : ordinary.Dom y 1) :
    Plank (fun z => (step z)⁻¹) y 1 := by
  have h := (Good.step_sym hy).inv (by dominance only [(step_dom hy).2])
    (Ev.all (Real.exp_ne_zero _))
  simp only [inv_one] at h
  exact ⟨(h.lower le_top).mask le_top, h.of_ordinary.cost fun _ => one_loss⟩

lemma spatial (h : Plank f y s) (m : ordinary.Dom s r) : Spatial f y r :=
  Spatial.of_tang ((h.1.mono m).lower (by decide))

end Plank

lemma WideSector.slim (c : WideSector t) [Ground] :
    ordinary.Dom (c.w.center.d c.w.s ^ (0.1:ℝ)) (t.r ^ 1000) := by
  dominance only [c.good.center.mono (fun h => h.2.1), c.thin, c.good.pos, t.margin.pos, t.small]

namespace Coast

variable (g : Coast c) (hy : Ev (y ∈ g.D.dom))
include hy

lemma planks : Plank (normal g.D.host) y 1 :=
  (Plank.step_inv (g.bounded hy)).mul (g.opt.wide.inv00 y (g.host hy))

lemma levels : Plank (level g.D.host) y 1 :=
  (g.planks hy).mul (Plank.neg (g.opt.wide.lapse_inv y (g.host hy)))

lemma strong : ordinary.Dom (1:ℋ ℝ) (level g.D.host y) := by
  have v := g.host hy
  have i := (((g.opt.wide.inv y v).1.apply 0).apply 0).val
  have l := (g.opt.wide.lapse y v).1.val
  have e : Ev ((ER.tensor g.D.host.g (g.D.host.y y)).inv 0 0 < 0 ∧ 0 < g.D.host.lapse y) := by
    evt [g.valid, v] with g v
    exact ⟨g.host.temporal _ ⟨_, v, rfl⟩, inv_pos_of_pos (g.host.L_U _ v)⟩
  obtain ⟨a, b⟩ := Ev.and_iff.mp e
  unfold level normal
  dominance! only [i, l, a.mono (fun h => h.ne), b, (step_dom (g.bounded hy)).1, step_pos y]

variable [Ground]

lemma shift (i : Fin 2) : Plank (g.D.host.shift i) y (t.r ^ 1000) :=
  Plank.mono (g.opt.wide.shift i y (g.host hy)) c.slim

lemma slide : Plank g.D.host.v y (t.r ^ 1000) :=
  Plank.mono (g.opt.wide.v y (g.host hy)) c.slim

variable [Anchored]

lemma tt : Plank (fun z => g.coast.a z 1 1) y (t.r ^ 1000) :=
  (((Plank.const 2).mul (g.levels hy)).mul (g.slide hy)).congr
    ((g.law_germ hy).mono fun h => h.mono fun _ a => a.tt)

lemma ty (i : Fin 2) :
    Plank (fun z => g.coast.a z 1 i.succ.succ) y (t.r ^ 1000) :=
  ((g.levels hy).mul (g.shift hy i)).congr
    ((g.law_germ hy).mono fun h => h.mono fun _ a => a.ty i)

lemma first (j : Fin 4) :
    Ev ((fun z => g.coast.a z 0 j) =ᶠ[𝓝 y] fun z => if j = 1 then level g.D.host z else 0) :=
  (g.law_germ hy).mono fun h => h.mono fun _ a => a.row j

lemma quiet :
    Ev ((fun z => g.coast.a z 0 0) =ᶠ[𝓝 y] fun _ => 0) := by
  simpa using g.first hy 0

lemma span (i j : Fin 4) : Plank (fun z => g.coast.a z i j) y 1 := by
  let P (i j) := Plank (fun z => g.coast.a z i j) y 1
  have h := g.law_germ hy
  have swap {i j} (e : P j i) : P i j :=
    Plank.congr e (h.mono fun h => h.mono fun _ a => a.symm _ _)
  have z (i) : P 0 i := by
    refine Plank.congr ?_ (g.first hy i)
    split_ifs
    · exact g.levels hy
    · exact Plank.const _
  have m : ordinary.Dom (t.r ^ 1000) 1 := by dominance only [t.small]
  cases i using Fin.cases with
  | zero => exact z _
  | succ i =>
    cases j using Fin.cases with
    | zero => exact swap (z _)
    | succ j =>
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (g.tt hy).mono m
      · exact (g.ty hy _).mono m
      · exact swap ((g.ty hy _).mono m)
      · rename_i i j
        exact ((g.planks hy).mul (g.opt.wide.gamma i j y (g.host hy))).congr
          (h.mono fun h => h.mono fun _ a => a.yy i j)

lemma whole : Plank g.coast.a y 1 :=
  ⟨Sym.pi fun i => Sym.pi fun j => (g.span hy i j).1,
   Sym.pi fun i => Sym.pi fun j => (g.span hy i j).2⟩

end Coast

/-! ## Bends and connection terms -/

namespace Bend

lemma congr {f g : ℋ (X 4 → X 4)} (h : Bend f y)
    (e : Ev (g =ᶠ[𝓝 y] f)) : Bend g y where
  smooth := by
    evt [e, h.smooth] with e a
    exact a.congr e
  time := by
    evt [e, h.time] with e t
    filter_upwards [e, t] with z a b
    rw [a, b]
  jacobian := by
    have w : Ev (jac g =ᶠ[𝓝 y] jac f) := by
      evt [e]
      filter_upwards [e.eventuallyEq_nhds] with z ez
      exact jac_congr ez
    exact h.jacobian.congr w

lemma straight (y : ℋ (X 4)) : Bend id y where
  smooth := Ev.all contDiffAt_id
  time := Ev.all (Eventually.of_forall (fun _ => rfl))
  jacobian := by
    have e : jac (id : X 4 → _) = fun _ => Mat.one _ := funext jac_id
    rw [e]
    exact ⟨.fixed _, .fixed _⟩

variable {f : ℋ (X 4 → X 4)} (h : Bend f y)
include h

/-- Hessian components except pure longitudinal are controlled:
use a tangential derivative, commuting derivatives if needed. -/
lemma conn {i j : Fin 4} (n : i ≠ 0 ∨ j ≠ 0) (k : Fin 4) :
    ordinary.Dom (pd i (jac f) y k j) 1 := by
  have c {i : Fin 4} (j : Fin 4) (e : i ≠ 0) : ordinary.Dom (pd i (jac f) y k j) 1 := by
    have b := h.jacobian.1.bound [i] (by norm_num) (show 0 ∉ [i] by simp [Ne.symm e])
    simpa using! b.clm (entry k j)
  rcases n with a | a
  · exact c j a
  · have e := h.smooth.mono (fun h => (pd_jac h i j k).trans
      ((congrFun (pd_comm i j (h.lower le_top)) k).trans (pd_jac h j i k).symm))
    evrw [e]
    exact c i a

end Bend

namespace Coast

variable [Ground] (g : Coast c) (hy : Ev (y ∈ g.D.dom))
include hy

lemma toW : ordinary.Dom (g.shore.event y) 1 :=
  (c.good.sized g.opt.size_host (g.host hy)).1.bounds

lemma through : Ev (∀ᶠ z in 𝓝 y, g.shore.At z) := by
  evt [hy, g.ticket.opened, g.at_shore] with hy op a
  exact eventually_of_mem (op.mem_nhds hy) a

omit hy in
lemma jac_eq :
    Ev (wideJac c.w.center c.w.s g.D.host = jac g.shore.event) := by
  evt [c.good.center] with cl
  rw [wideJac, cl.2.2.2]
  rfl

lemma bend : Bend g.shore.event y where
  smooth := (g.through hy).mono fun a => a.self_of_nhds.event
  time := by
    evt [g.valid, g.host hy, c.good.close g.opt.size_host] with v hy cl
    exact eventually_of_mem (v.host.open_dom.mem_nhds hy) fun _ h => (cl _ h).2.2.2.1
  jacobian := by
    apply Plank.congr (g.opt.wide.jac y (g.host hy))
    exact g.jac_eq.mono fun h => EventuallyEq.of_eq h.symm

lemma backward :
    Plank (jac g.shore.coord ∘ g.shore.event) y 1 := by
  apply Plank.congr (g.opt.wide.jac_inv y (g.host hy))
  evt [g.jac_eq, g.through hy] with e a
  rw [e]
  exact a.mono fun _ h => h.jac_inv.symm

end Coast

namespace Slab.Raw

omit [Epoch]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : ℋ Map} {A : ℋ (X 4 → Raw ι)}
  {n : ℕ∞} {u : ℋ (X 4)} {G : Gauge} {s : ℋ ℝ}

/-- For the lower coefficients use `inverse_trace`, the contraction
by forward Hessians (`conn`). Free argument `r` to cover both the
pointwise bound (freeze the point) and full symbols (`r` = id). -/
lemma change_lower (r : ℋ (X 4 → X 4)) (f : Ev (∀ᶠ z in 𝓝 y, F.At (r z)))
    (low : G.Sym n (fun z => (A z).2) y u s)
    (conn : ∀ i j k, G.Sym n (fun z =>
      ((A z).change F.coord (F.event (r z))).a i j * pd i (jac F.event) (r z) k j) y u s)
    (ji : G.Sym n (jac F.coord ∘ F.event ∘ r) y u 1) :
    G.Sym n (fun z => ((A z).change F.coord (F.event (r z))).2) y u s := by
  refine Sym.prodMk (Sym.pi fun i => Sym.pi fun k => Sym.pi fun l => ?_) low.snd
  refine Sym.add ?_ (Sym.sum _ fun m _ => ((((low.fst.apply m).apply k).apply l).mul
    ((ji.apply i).apply m)).mono (by dominance only))
  split_ifs
  · apply (Sym.sum Finset.univ fun j _ =>
      (((Sym.sum Finset.univ fun a _ => Sym.sum Finset.univ fun b _ => conn a b j).mul
        ((ji.apply i).apply j)).mono (by dominance only))).neg.congr
    evt [f]
    exact f.mono fun z h => inverse_trace _ h i
  · exact Sym.zero

end Slab.Raw

/-! ## All host coefficients -/

namespace Coast

variable [Ground] (g : Coast c) (hy : Ev (y ∈ g.D.dom))
include hy

lemma stow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Trip E)} (h : Cargo 0.05 f) :
    Steady (f .host ∘ c.w.event ∘ g.shore.event) y := by
  apply (h.warm _ g.warm y hy).congr
  evt [g.settle] with e
  exact EventuallyEq.of_eq (congrArg (fun F => f .host ∘ F.event) e)

lemma spring (i k j : Fin 4) :
    K.g.Sym ⊤ (fun z => pd i (jac g.shore.event) z k j) y (fun _ => loss) loss :=
  ((((g.bend hy).jacobian.2.pd i le_top).apply k).apply j).mono (by dominance only)

variable [Ladder]

lemma off_high :
    K.g.Sym ⊤ (fun z => (g.coast z).2) y (fun _ => loss) 1 := by
  have v := g.toW hy
  have f := (g.bend hy).fits Dom.refl
  have o := wide_off t.toVoyage ((c.good.wjac v).high.comp f) ((c.good.hess v).high.comp f)
    c.good (g.stow hy t.loose_ok).high
  have j := (g.backward hy).2
  have p : K.g.Sym ⊤ (fun z => (g.coast z).2.a) y (fun _ => loss) (K.val ^ (-0.3:ℝ)) :=
    (o.fst.pull j.tp).mono (by dominance only)
  have one : K.g.Dom (K.val ^ (-0.3:ℝ)) 1 := by dominance
  refine Sym.prodMk (p.mono one) (Raw.change_lower id (g.through hy) (o.snd.mono one) ?_ j)
  exact fun a b k => (((p.apply a).apply b).mul (g.spring hy a k b)).mono
    (by dominance only [loss_funds])

variable [Anchored]

lemma smooth : Ev (CAt ⊤ g.coast y) := by
  evt [g.through hy, c.good.fullMap, (g.stow hy t.pipe_ok).smooth] with s f p
  let a := s.self_of_nhds
  let b := f (g.shore.event y)
  exact Pair.pull_smooth a
    ((wide_smooth t.toVoyage _ _ _ b ((b.comp a).uncompose p)).chain a.event)

lemma lower_high :
    K.g.Sym ⊤ (fun z => (g.coast z).1.2) y (fun _ => loss) loss := by
  have v := g.toW hy
  have f := (g.bend hy).fits Dom.refl
  have o := wide_lower t.toVoyage ((c.good.wjac v).high.comp f) ((c.good.hess v).high.comp f)
    c.good (g.stow hy t.pipe_ok).high.fst
  refine Raw.change_lower id (g.through hy) (o.mono one_loss) ?_ (g.backward hy).2
  exact fun a b k => ((g.span hy a b).2.mul (g.spring hy a k b)).mono (by dominance only)

lemma lower_val : ordinary.Dom (g.coast y).1.2 1 := by
  have o := wide_bound t.toVoyage c.good (g.toW hy) (g.stow hy t.pipe_ok).size
  refine (Raw.change_lower (n := 0) (y := y) (u := 1) (F := g.shore)
    (fun _ => y)
    (A := fun _ => (wide t.toVoyage .host c.w (g.shore.event y)).1)
    ((g.through hy).mono fun h => Eventually.of_forall (fun _ => h.self_of_nhds))
    (Sym.const o) ?_ (Sym.const (g.backward hy).1.val)).val
  intro i j k
  refine Sym.const ?_
  change ordinary.Dom (g.coast.a y i j * _) 1
  by_cases n : i ≠ 0 ∨ j ≠ 0
  · simpa only [one_mul] using! (g.span hy i j).1.val.mul ((g.bend hy).conn n k)
  push Not at n
  obtain ⟨rfl, rfl⟩ := n
  evrw [(g.quiet hy).mono fun h => h.eq_of_nhds]
  dominance only

/-- Use ordinary size and pay the possible extra factor `loss`
for lower coefficients into the rate. -/
lemma high :
    K.g.Sym ⊤ g.coast y (fun _ => loss ^ 2) 1 := by
  have l : K.g.Dom loss (loss ^ 2) := by dominance only [one_loss]
  refine Sym.prodMk (Sym.prodMk ((g.whole hy).2.cost fun _ => l) ?_)
    ((g.off_high hy).cost fun _ => l)
  exact ((g.lower_high hy).drift.reprice (fun _ => l) (fun _ => by dominance only)).sym
    (by dominance only [g.lower_val hy])

end Coast

namespace Coast

variable [Ground] [Ladder] [Anchored]

lemma coeffs (g : Coast c) (hy : Ev (y ∈ g.D.dom)) :
    Coeffs c.s g.coast y := by
  have h := (g.high hy).cost (c.s.rate_compare loss_sq)
  have f := g.smooth hy
  refine {
    symm := (g.law_germ hy).mono (fun a => a.self_of_nhds.symm)
    sm := f.mono (fun a => a.fst.fst)
    mixed := ?_
    spa := fun i j => (g.span hy i j).spatial Dom.refl
    tt := (g.tt hy).spatial c.aperture.2
    ty := fun i => (g.ty hy i).spatial c.aperture.1
    stress := ?_
    high := h.fst.fst
    fast := Sym.zero.congr (g.quiet hy)
    all_sm := f
    bound := (g.whole hy).1.val.prodMk (g.lower_val hy)
    all_high := h }
  · have e : Ev (g.coast.a y 0 1 = level g.D.host y) := by
      simpa using (g.first hy 1).mono (fun h => h.eq_of_nhds)
    evrw [e]
    exact g.strong hy
  · evrw [(g.quiet hy).mono (fun a => a.eq_of_nhds)]
    dominance only

end Coast

/-! ## Actual coefficients through the window -/

namespace Coast

local notation "I" => Region.interior

variable (g : Coast c)

lemma frozen_eq : Ev (g.D.act.frozen = (I).frozen) := by
  evt [g.opt.act] with e
  rw [Box.frozen, Region.frozen, e.2.1]

variable [Ground] [Anchored] [Ladder]

lemma presentsBox :
    Ev (∀ y ∈ g.D.dom, PresentsBox g.lee (coupler t.f) g.D.act y c.w.z) := by
  evt [g.presents, g.frozen_eq, g.opt.act] with p e a
  intro y hy u hu
  have b := (p y hy).twin u hu
  have m : g.D.act.g = keel.bed .act := a.1
  rw [Box.wave, e, m]
  exact b

omit [Ladder] in
lemma vacuum (hy : Ev (y ∈ g.D.dom)) :
    K.Negl (g.D.act.error (g.D.act.y y)) := by
  have foot := c.good.foot g.mild g.opt.size_act hy
  have cl := Anchored.ax.vacc foot
  have f := Anchored.ax.vacf foot
  unfold Box.error
  evrw [g.frozen_eq, g.opt.act.mono (fun a => a.1)]
  intro b a ha
  evt [cl b a ha, f b a ha] with cl f
  refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg K.pos.le _)).mpr ?_
  rintro (i|i)
  · exact (norm_le_pi_norm _ i).trans cl
  · exact (norm_le_pi_norm _ i).trans f

omit [Ground] [Anchored] in
lemma inv (hy : Ev (y ∈ g.D.dom)) :
    K.Tame (g.D.act.y y) funds 0 g.D.act.inv :=
  (g.ticket.surfaces hy).2.inv (by dominance only [g.bounded hy])

lemma moderate_now (hy : Ev (y ∈ g.D.dom)) :
    K.Modt (g.present y) := by
  have e := (t.pipe_ok.pair _ g.ticket).env.val hy
  have j : K.Tame (g.D.act.y y) funds (0+funds) (jac g.D.act.inv) :=
    .pi fun _ => .pi fun i => ((g.inv hy).pd i).apply _
  have h : K.Tame (g.D.act.y y) funds (0+funds+funds)
      (fun x i => pd i (jac g.D.act.inv) x) :=
    .pi fun i => j.pd i
  have cl : K.g.Dom (1:ℋ ℝ) (K.val^(0+funds+funds)) := by dominance
  have b := j.sym.mono (show K.g.Dom (K.val^(0+funds)) (K.val^(0+funds+funds))
    by dominance)
  have v := (Raw.tilt_sym ((Sym.const e).fst) b h.sym cl).val
  have l := (Raw.tilt_sym ((Sym.const e).snd) b h.sym cl).val
  have m : K.g.Dom (g.present y) (c.w.z * (K.val ^ (0.05:ℝ) * (K.val ^ (0+funds+funds)) ^ 2)) :=
    Dom.refl.smul (v.prodMk l)
  dominance only [m, c.good.zsmall]

lemma moderate (hy : Ev (y ∈ g.D.dom)) : K.Modt (g.lee y) := by
  by_cases e : Ev (g.D.w < |y 0|)
  · have v : Ev (g.lee y = g.coast y) := e.mono (fun h => ite_eq_left h)
    evrw [v]
    dominance only [(g.high hy).val]
  · have v : Ev (g.lee y = g.present y) := (Ev.not_iff.mpr e).mono (fun h => ite_eq_right h)
    evrw [v]
    exact g.moderate_now hy

end Coast

/-! ## Bridging -/

namespace Slab.Scales
omit [Epoch]
variable (s : Scales)

lemma thin : Ev (s.w < 1/100) := by dominance only [s.w_small]

private lemma pack {a b : ℝ} {y : X 4}
    (p : |y 0| < a) (q : ‖X.tail y‖ < b) (h : b ≤ 1) :
    y ∈ rect a b shortTimes := by
  rw [← X.cons_tail (X.tail y), X.norm_cons, max_lt_iff] at q
  exact ⟨p, abs_lt.mp (q.1.trans_le h), q.2⟩

lemma big_rect : Ev (s.big ⊆ rect 0.5 1 shortTimes) := by
  evt [s.thin] with w
  intro y hy
  exact pack (hy.1.trans (by norm_num)) (hy.2.trans (by linarith only [w])) le_rfl

lemma room_rect : Ev (Metric.ball 0 (8*s.w) ⊆ rect 0.5 1 shortTimes) := by
  evt [s.thin] with w
  intro y hy
  have a : ‖y‖ < 0.5 := lt_trans (mem_ball_zero_iff.mp hy) (by linarith only [w])
  rw [← X.cons_tail y, X.norm_cons, max_lt_iff] at a
  exact pack a.1 (a.2.trans (by norm_num)) le_rfl

lemma inner_big : Ev (Metric.ball 0 s.w ⊆ s.big) := by
  evt [s.thin] with w
  intro y hy
  have a := mem_ball_zero_iff.mp hy
  rw [← X.cons_tail y, X.norm_cons, max_lt_iff] at a
  exact s.box_subset_big ⟨a.1.trans (w.trans (by norm_num)), a.2⟩

lemma hatch_rect : Ev (hatch s.r ⊆ rect 0.49 0.5 shortTimes) := by
  evt [s.door, s.thin] with h w
  intro y hy
  have e := h hy
  exact pack (e.1.trans (by norm_num)) (e.2.trans (w.trans (by norm_num))) (by norm_num)

end Slab.Scales

namespace Coast
open scoped Price

variable [Ground] [Ladder] (g : Coast c)

/-- Actual relative chart to wide. -/
def turn [Cur] := c.w.coord ∘ g.D.act.y

omit [Ladder] in
lemma turn_eq : Ev (g.D.act.y = c.w.event ∘ g.turn) := by
  evt [c.good.right] with h
  exact funext fun _ => (h _).symm

lemma through_big : Ev (c.s.big ⊆ g.D.dom) := by
  evrw [g.dom]
  exact c.s.big_rect

lemma pilot {y : ℋ (X 4)} (h : Ev (y ∈ c.s.big)) : Ev (y ∈ g.D.dom) := by
  evt [g.through_big, h] with d h
  exact d h

omit [Ladder] in
lemma near_turn : Ev (∀ y ∈ g.D.dom, CloseTo t.r y (g.turn y)) := by
  have small : Ev (c.w.d ^ (0.1:ℝ) ≤ t.r ^ 130) := by
    dominance only [c.thin, c.good.pos, t.margin.pos, t.small]
  evt [c.good.close g.opt.size_act, small, t.margin.pos] with cl small p
  intro y e
  obtain ⟨_, _, a, b, d⟩ := cl _ e
  refine ⟨a, ?_⟩
  rw [← X.cons_tail (X.tail _ - X.tail _), X.norm_cons]
  refine max_le ?_ (d.trans small)
  change ‖c.w.coord (g.D.act.y y) 1 - y 1‖ ≤ _
  rw [b, sub_self, norm_zero]
  exact pow_nonneg p.le _

lemma hatch_image :
    Ev (∀ Y ∈ hatch c.s.r, c.w.event Y ∈ g.D.act.y '' c.s.box) := by
  evt [g.opt.size_act, c.s.hatch_rect, c.s.back, c.good.center, c.good.left, g.near_turn]
    with d r b cl l n
  intro Y e
  have h := d.cover (r e)
  rw [cl.2.2.1] at h
  obtain ⟨y, m, f⟩ := h
  have a : g.turn y = Y := by simpa [turn, f] using l Y
  exact ⟨y, b _ e _ (a ▸ n _ m), f⟩

lemma close_big : Ev (∀ y ∈ c.s.big, CloseTo t.r y (g.turn y)) := by
  evt [g.near_turn, g.through_big] with n b
  exact fun _ e => n _ (b e)

lemma banked (h : Ev (y ∈ c.s.big)) : Ev (g.turn y ∈ bank t.r) := by
  evt [h, g.close_big, c.s.front] with h n f
  exact f _ h _ (n _ h)

lemma inside (h : Ev (y ∈ c.s.big)) : Ev (g.D.act.y y ∈ Ep.wedge 50) := by
  evrw [g.turn_eq]
  exact c.mem (g.banked h)

def bay [Cur] : Window :=
  ⟨g.D, c.s.w, t.a.M, -3*g.D.w, loss, Opt.Mild.price⟩

lemma landing (e : Ev (y ∈ g.bay.patch)) : Ev (y ∈ c.s.big) := by
  evt [e, c.s.inner_big] with e i
  exact i e

lemma smooth_C :
    Ev (COn ⊤ ((coupler t.f).actual ∘ g.D.act.y) g.bay.patch) := by
  refine Ev.forall_imp.mpr fun y e => ?_
  have h : Ev (y ∈ c.s.big) := g.landing e
  evt [t.cargo.discount.smooth _ (g.inside h), g.valid, g.through_big, h]
    with a v d h
  exact a.chain (v.act.smooth_y y (d h))

private abbrev charge := Ep.a * Epoch.big 47_200_000

omit [Ground] in
private lemma lapse (hy : Ev (y ∈ g.D.dom)) : K.Bd charge (g.D.act.L y 0)⁻¹ := by
  have h := (g.opt.wide.lapse y (g.host hy)).1.val
  have e : K.g.Dom (g.D.act.lapse y - g.D.host.lapse y) (loss * g.D.ℓ) :=
    g.opt.lapse.env.val hy
  have el := g.opt.scales.mono fun a => a.2.1
  have ep := g.opt.scales.mono fun a => a.1
  change K.Bd charge (g.D.act.lapse y)
  unfold loss at e
  unfold charge
  dominance only [h, e, el, ep, soft_hi]

private def theater {h : ℝ} (hw : K.Mag h g.D.ℓ) :
    Window.Scene g.bay where
  K := K
  m := t.m
  δ := Ep.a * Ep.dr
  h := -h
  σ := Region.interior.soft
  c := charge
  pos := toll_pos
  shutter_le := by simp only [Region.soft, Region.mesh, Region.base, Ep.dr]; price
  soft_le := by price only [t.base, Region.interior.base_pos]
  waist_ge := by price only [hw.lo.le g.opt.waist.1, Region.interior.base_le]
  cost_ge := by unfold charge; price only [g.opt.waist.2.le hw.bd]
  table := g.opt.toTable
  carrier := t.freq
  shutter := by rw [← neg_mul]; exact g.opt.width
  waist := by rwa [neg_neg]
  loss := by change K.Mag _ loss; unfold loss; dominance
  cost := price_mag
  small := by
    change Ev (0 < c.s.w ∧ 10*c.s.w ≤ 1)
    exact Ev.and_iff.mpr ⟨c.s.tiny.1, c.s.thin.mono fun e => by linarith only [e]⟩
  room := by
    change Ev (_ ⊆ g.D.dom)
    evrw [g.dom]
    exact c.s.room_rect
  radius := c.s.w_mag
  entry := by
    evt [g.opt.scales] with e
    have p := e.2.2.1
    change 2*g.D.w ≤ |-3*g.D.w| ∧ |-3*g.D.w| ≤ 5*g.D.w
    rw [abs_of_neg (by linarith only [p])]
    constructor <;> linarith only [p]

theorem bridge [Anchored] : Nonempty (Bridge c.s g.coast g.lee t.m funds) := by
  obtain ⟨h, wg⟩ := g.opt.waist.1.modt.mag g.opt.waist.2.not_negl
  have land {y : ℋ (X 4)} (e : Ev (y ∈ g.bay.patch)) := g.pilot (g.landing e)
  refine ⟨{
    soft := Ev.all (le_of_eq (ite_eq_left g.mild))
    W := g.bay
    scene := g.theater wg
    scale := rfl
    freq := rfl
    charge := by change charge ≤ funds; unfold charge; price
    anglesβ := ?_
    size := Ev.all rfl
    C := coupler t.f
    admits := pair_mono (t.cargo.discount.pair _ g.ticket)
      (by change K.g.Dom _ Opt.Mild.price; dominance only [price_mag])
    smooth := g.smooth_C
    clear := Ev.all fun _ _ h => ite_eq_left h
    null := ?_
    modt := fun _ e => ?_
    presents := ?_
    lapse := fun _ e => g.lapse (land e)
    vacuum := fun _ e => g.vacuum (land e) }⟩
  · exact {
      mag := c.s.β_mag
      shift := fun _ e i => (g.shift e i).1.val.trans c.aperture.1
      v := fun _ e => (g.slide e).1.val.trans c.aperture.2
      lapse := fun y e => (g.opt.wide.lapse y (g.host e)).1.val
      lapse_inv := fun y e => (g.opt.wide.lapse_inv y (g.host e)).1.val
      gamma := fun y e i j => (g.opt.wide.gamma i j y (g.host e)).1.val
      ell := g.opt.wide.ell }
  · evt [g.law, g.through_big] with law b
    intro y e j n
    rw [(law y (b (c.s.box_subset_big e))).row j, ite_eq_right n]
  · change K.Modt _
    dominance only [g.moderate (land e)]
  · intro y e
    refine ⟨c.w.z, ⟨_, c.mag_z⟩, ?_⟩
    evt [g.presentsBox, land e] with p a
    exact p _ a

end Coast

/-! ## Spars -/

namespace WideSector

variable [Ground] [Ladder] [Anchored] (c : WideSector t)

/-- In low or very deep positions we have exact coefficient agreement.
Used to preserve incoming phase. -/
lemma frozen (e : Ev (y ∈ bank t.r)) (h : Ev (y 0 ≤ -0.11 ∨ 1.2*p ≤ c.q)) :
    Ev (t.pipes .act (c.w.event y) = t.pipes .reg (c.w.event y)) := by
  have z := c.sees e
  refine t.pipe_ok.frost _ ⟨z.near, ?_, c.mem e⟩ z.not_flat
  rcases Ev.or_iff.mp h with u | u
  · exact Ice.of_le (by norm_num) (z.below u (show _ < -0.1 by norm_num)).1
  · have d : 1.2*p ≤ c.q := by simpa using u
    exact z.ice (by dominance only [c.depth, d])

lemma deep_sector (u : ¬ MildSide c.w) : Nonempty (Spar c) := by
  have d : Ev (c.w.d ≤ threshold) := (Ev.not_iff.mpr u).mono fun a => (lt_of_not_ge a).le
  have rate : Ev (c.s.S = fast) := Ev.all (ite_eq_right u)
  have into {y : ℋ (X 4)} (e : Ev (y ∈ c.s.big)) : Ev (y ∈ bank t.r) := by
    evt [c.s.branch, e] with a e; exact a e
  have deep {y : ℋ (X 4)} (e : Ev (y ∈ c.s.big)) : Deep c.w y :=
    ⟨c.good, d, t.bounded (into e), e.mono fun h => h.1.le.trans (by norm_num)⟩
  have coeffs (y : ℋ (X 4)) (e : Ev (y ∈ c.s.big)) :=
    Hull.deep_coeffs t.toVoyage (deep e) c.s rfl loss_meter rate
  refine ⟨{
    F := c.w.map
    turn := id
    P := wide t.toVoyage .act c.w
    Q := wide t.toVoyage .act c.w
    B := wide t.toVoyage .reg c.w
    via := Ev.all rfl
    close := c.s.self_close.mono fun e y _ => e y
    reaches := c.s.door.mono fun e y h => ⟨y, e h, rfl⟩
    bend := fun _ _ => .straight _
    straight := fun _ => Ev.all rfl
    inverse := fun _ e => c.good.inv (deep e).bounds c.q c.depth.2
    presents := (wide_presents t.toVoyage c.good .act).mono fun h y _ => h y
    host := fun y e => (coeffs y e).1
    mode := .inl (Ev.all rfl)
    lower := (wide_presents t.toVoyage c.good .reg).mono fun h y _ => ⟨rfl, h y⟩
    cold := ?_
    difference := fun y e => (coeffs y e).2 }⟩
  refine Ev.forall_imp.mpr fun y e => Ev.imp_iff.mpr fun h => ?_
  have f := c.frozen (into e) (h.mono fun a =>
    a.imp_left fun r => r.le.trans (by norm_num))
  evt [f]
  change Pair.ofTwin _ (c.w.map.event y) = Pair.ofTwin _ (c.w.map.event y) at f
  simp only [wide, Pi.smul_apply, Pair.pull, Voyage.pipes, f]

end WideSector

namespace Coast

variable (g : Coast c) [Ground] [Ladder]

include g

lemma high_mode : c.High := c.mild_high g.mild

lemma below (h : Ev (y ∈ c.zone)) : Ev (g.D.w < |y 0|) := by
  have z : Ev (g.D.w < 1/10) := by dominance only [g.opt.width, toll_pos]
  evt [z, h]
  linarith only [z, h.2 g.high_mode, neg_le_abs (y 0)]

variable [Anchored]

lemma low (h : Ev (y ∈ c.zone)) :
    Ev (g.lee y = g.coast y ∧ Presents g.coast (t.pipes .reg) (mapBox g.D.act) c.w.z y) := by
  have e := h.mono fun a => a.1
  have f : Ev (t.pipes .act (g.D.act.y y) = t.pipes .reg (g.D.act.y y)) := by
    evrw [g.turn_eq]
    refine c.frozen (g.banked e) ?_
    evt [g.close_big, h] with n h
    left
    linarith only [h.2 g.high_mode, (abs_le.mp (n _ h.1).1).2]
  evt [g.presents, g.pilot e, g.below h, f] with p d b f
  have a := p y d
  have hl : g.lee y = g.coast y := ite_eq_left b
  exact ⟨hl, a.agree a.chart (EventuallyEq.refl _ _) hl.symm f.symm⟩

lemma mild_sector : Nonempty (Spar c) := by
  refine ⟨{
    F := mapBox g.D.act
    turn := g.turn
    P := g.coast
    Q := g.lee
    B := g.coast
    via := g.turn_eq
    close := g.close_big
    reaches := g.hatch_image
    bend := ?_
    straight := fun u => (u g.high_mode).elim
    inverse := fun _ h => (g.inv (g.pilot h)).cap (le_add_of_nonneg_left c.lower)
    presents := by
      evt [g.presents, g.through_big] with p d
      exact fun _ e => p _ (d e)
    host := fun _ h => g.coeffs (g.pilot h)
    mode := .inr ⟨g.bridge, g.high_mode⟩
    lower := Ev.forall_imp.mpr fun _ => g.low
    cold := Ev.all fun _ _ _ => rfl
    difference := by intros; simp only [sub_self]; exact Sym.zero }⟩
  intro y h
  have hy := g.pilot (h.mono fun a => a.1)
  exact (g.bend hy).congr
    ((g.agree hy (g.below h)).mono fun a => a.fun_comp c.w.coord)

end Coast

/-- Availability of the final charts in all sectors, using mild optics
when we're across the mild threshold. -/
theorem Spar.obtainable [Ground] [Ladder] [Anchored]
    {η v : ℋ ℝ} {short long} (h : Both [] η v short long) (r : Ev (t.r ≤ η))
    (c : WideSector t) : Nonempty (Spar c) := by
  by_cases m : MildSide c.w
  · apply Coast.mild_sector
    have e : Ev (c.w.d ≤ η) := by dominance only [c.thin, t.small, t.margin.pos, r]
    refine ⟨_, m, h.crossing _ _ ?_⟩
    evt [c.good.center, m, e] with z m e
    rw [← z.2.1] at m e
    exact ⟨z.1, m, e⟩
  · exact c.deep_sector m

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop
