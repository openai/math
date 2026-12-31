module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Orchard.OrchardListener
public import OAI.NumberTheory.Langlands.FundamentalCurve.Global.Room.Scene.SceneFocus
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.StencilReturn
import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove.GroveOscillation
import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Lab.Transfer

/-!
# Repricing and refining scenes along orchard grades

* Send the scene as a stencil to a replay state and back.
* Obtain a scene of price computed at the chosen grade. No convergence
  assumption on intermediate states.
* Choose a grade attaining any strict upper bound from the audience.
* Alternatively, with some uniform price bound, choose a grade at
  which all coefficients have small oscillation.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

open CategoryTheory Global Via Measured Sites Filter Topology

variable {k : Type} [Field k] [Points k] {X : Desk k} [X.Geared]
  [Points.HeightAPI k]

open Stencil

omit [Points k] [Points.HeightAPI k] in
lemma see_faithful (A : X.B.State) : Function.Injective (X.see A).eval := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨a,b,hb,e⟩ := (X.see A).surj x
  have ha : a = 0 := X.gear.observe_injective A (by
    erw [← (X.see A).eval_inc a, ← e,map_mul,hx,zero_mul,map_zero])
  rw [ha,map_zero] at e
  exact (((X.see A).unit_inc b).mpr hb).mul_left_eq_zero.mp e

omit [Points k] [Points.HeightAPI k] in
lemma side_faithful {A : X.B.State} {x} (h : IsUnit ((X.see A).inc x)) :
    Function.Injective (side (X.see A).inc h) := by
  let g := side (X.see A).inc h
  refine (injective_iff_map_eq_zero g.hom).mpr fun y hy => ?_
  obtain ⟨a,n,e⟩ := principal_surj (principal_toAway _ x) y
  have j : (X.see A).inc a = g.hom (toAway _ x a) :=
    ConcreteCategory.congr_hom (side_comm _ h).symm a
  have ha : a = 0 := X.gear.observe_injective A (by
    erw [← (X.see A).eval_inc a, j, ← e, map_mul, hy, zero_mul, map_zero,map_zero])
  rw [ha,map_zero,map_pow] at e
  exact ((toAway_unit _ x).pow n).mul_left_eq_zero.mp e

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

namespace Orchard
variable {A : X.B.State} {O : X.Orchard A}

omit [Points k] [Points.HeightAPI k] in
lemma Replay.kernel {g : O.H} (r : O.Replay g) (x) (hx : x ∈ O.grove.ann g) : r.map x = 0 :=
  see_faithful r.B (by
    rw [map_zero]
    change ((X.see _).eval.comp r.map.hom) x = _
    rw [r.intertwine]
    exact (O.ann ..).mp hx)

namespace Hall

variable [RatPSD.StepAction] (H : O.Hall)

open Classical in
def node (g : O.H) : X.P →L[ℂ] (O.q g).H :=
  if r : O.grove.Reach O.root g then down H r else 0

lemma lift {g} (r : O.grove.Reach O.root g) : O.Lift g (node H g) := by
  rw [node,dite_eq_left r]
  exact lift_down H r

omit [RatPSD.StepAction] in
lemma cost_q (O : X.Orchard A) (p) : O.grove.Cost O.root (fun g => O.q g p) := by
  simp only [O.q_fee]
  exact (Lab.cost_q ⟨O.grove,O.root,O.fee,O.heat,
    (X.see A).manyUnits (X.gear.rational_see A)⟩ p)

lemma cost (x : X.P) : O.grove.Cost O.root (fun g => ‖node H g x‖^2) := by
  induction x using X.q.denseRange_of.induction_on with
  | hp => exact O.grove.energy_closed _ (fun g => (node H g).restrictScalars ℝ)
  | ih p => exact (cost_q O _).congr (fun _ r => by rw [lift H r _, RatPSD.norm_of_sq])

lemma cost_sum {σ : Type} (x : σ → X.P) (s : Finset σ) :
    O.grove.Cost O.root (fun g => ∑ i ∈ s, ‖node H g (x i)‖^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const le_rfl
  | @insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (cost H (x i)).add ih

variable [X.Working] {z : Col ι X.d.O}

def spend (p : X.room.Scene z n) (g : O.H) :=
  ∑ e, ‖node H g (p.entry e)‖^2

variable {p : X.room.Scene z n} {s : Stencil X.d ι n p.pieces} {h : s.Covers X.inc}

lemma bill {g : O.H} (r : O.Replay g) (hr : O.grove.Reach O.root g)
    (hs : ∀ e, Tendsto (fun l => X.q.of (h.seq e l)) atTop (𝓝 (p.entry e))) :
    Tendsto (((h.push (X.put_ok A) (X.put_roll A).extn.comm).push r.ok r.extends_total.comm).charge
      (X.see r.B).q) atTop (𝓝 (spend H p g)) := by
  unfold Covers.charge spend
  refine tendsto_finsetSum _ fun e _ => ?_
  refine ((((node H g).continuous.tendsto _).comp (hs e)).norm.pow 2).congr fun l => ?_
  rw [(h.push (X.put_ok A) (X.put_roll A).extn.comm).push_seq r.ok r.extends_total.comm,
    h.push_seq (X.put_ok A) (X.put_roll A).extn.comm]
  erw [r.iso, Function.comp_apply, lift H hr _,RatPSD.norm_of_sq]

variable [HaveOmega k] [Points.AccessAPI k] [HaveComponent k] [ClockRead k]

lemma walk (hz : X.invariant z) (showing : s.Show z)
    (hs : ∀ e, Tendsto (fun l => X.q.of (h.seq e l)) atTop (𝓝 (p.entry e)))
    {g : O.H} (r : O.Replay g) (hr : O.grove.Reach O.root g) {δ : ℝ}
    (hf : ∀ t i j, Flat ((((s.map (X.put_ok A)).map r.ok).page t).ink i j) δ) :
    ∃ q : X.room.Scene z n, q.Flat δ ∧ q.price = spend H p g := by
  have show' : ((s.map (X.put_ok A)).map r.ok).Show (X.placed r.B z) :=
    ((showing.map _).map _).change (hz.placed r.spectator)
  obtain ⟨_,showing,hprof⟩ := return_chart hz show' (ε := δ)
    (P := fun w => Tendsto w atTop (𝓝 (spend H p g))) ⟨(h.push _ (X.put_roll A).extn.comm).push _ r.extends_total.comm,bill H r hr hs,hf⟩
  obtain ⟨q,_,hq,eq,lim⟩ := stencil_scene hz showing hprof p.pos p.le
  exact ⟨q,hq,tendsto_nhds_unique lim eq⟩

public lemma squeeze (hz : X.invariant z) (p : X.room.Scene z n) {C : ℝ}
    (hc : p.priceObs (listener H) < C) :
    ∃ q : X.room.Scene z n, q.price < C := by
  by_contra! hq
  obtain ⟨s,h,showing,hs⟩ := scene_stencil p
  rw [Room.Scene.priceObs, p.cost_entry] at hc
  refine hc.not_ge (lower H _ _ _ fun g hr => ?_)
  obtain ⟨r⟩ := O.replay g
  obtain ⟨q,_,eq⟩ := walk H (h := h) hz showing hs r hr (δ := 1)
    (fun _ _ _ => ⟨0,by rw [map_zero,sub_zero]; exact Ink.bound ..⟩)
  have h' := hq q
  rw [eq,spend,node,dite_eq_left hr] at h'
  exact h'

include H in
public lemma fine (hz : X.invariant z) (p : X.room.Scene z n) :
    ∀ ε : ℝ, 0 < ε → ∃ q : X.room.Scene z n, q.Fine ε := by
  obtain ⟨s,h,showing,hs⟩ := scene_stencil p
  let q := s.map (X.put_ok A)
  have cover : q.Covers (X.see A).inc := h.push _ (X.put_roll A).extn.comm
  let a (e : Fin p.pieces × ι × Fin n) :=
    glaze (side _ (cover e.1)) ((q.page e.1).ink e.2.1 e.2.2)
  have hc : O.grove.Cost O.root (spend H p) := cost_sum ..
  refine Room.Scene.fine_of_flat (spend H p O.root + 1) fun δ hδ => ?_
  obtain ⟨g,hr,hg,hf⟩ := hc.flat (lt_add_one _) a hδ
  obtain ⟨r⟩ := O.replay g
  have hf := hf r.map r.kernel
  have w := walk H (h := h) hz showing hs r hr (δ := δ)
  obtain ⟨p',hf',eq⟩ := w (by
    intro t i j
    have u : IsUnit ((X.see _).inc (r.f (q.x t))) :=
      cover.push r.ok r.extends_total.comm t
    have e : awayMap r.f (q.x t) ≫ side _ u = side _ (cover t) ≫ r.map := by
      rw [← cancel_epi (toAway _ _),toAway_awayMap_assoc,side_comm,
        ← Category.assoc,side_comm,r.extends_total.comm]
    refine Flat.reflect ?_ (side_faithful u)
    change Flat (glaze (awayMap r.f (q.x t) ≫ side _ u) ((q.page t).ink i j)) δ
    rw [e]
    exact hf (t,i,j))
  exact ⟨p',hf',eq.trans_le hg.le⟩

end Hall
end Orchard
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk
