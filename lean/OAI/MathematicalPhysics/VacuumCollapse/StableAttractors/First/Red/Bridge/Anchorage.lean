module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Bridge.RecipeRaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Bridge.Ripple
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Based
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionNormalization
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Anchor

/-!
# From dock to divergence operators; anchored estimates
The amplitude model (`Flight`), with its calculus (`Ripple`) and solving kernel
(`RecipeRaw`), all with finite derivative budgets. This file applies the calculus
to that explicit kernel at anchors. See `AnchorAPI` and `BankAPI` for results.

* `Canvas`, `Weft`: the entrywise description of a tensor operator.
  `Hoist`: Sobolev gain in Gear language.
* `Freeze`, `Ice`, `Coat`: compactness hypotheses allowing application to
  the specific `spread` operator and to differences.
* `Freeze.cv_spread`: pointwise convergence.
* `issue`, `exposed`: geometric hypotheses in the recipe at docked anchors;
  `load`, `slots` track enough regularity for the desired gain.
* `coat`: compactness hypotheses at moored anchors, via rescalings.
* `B_hoist`, `B_hoist_sub`: Gear estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Bridge

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastGear

open Filter Topology MeasureTheory

section Weaving
open scoped EO Est

open Torus

/-! ## Tensor assembly -/

def Echo (k : ℕ) (A : Signal) :=
  ∀ x t v, A ((2 : ℝ)^k • x) t v = A x t v

theorem Echo.act {k A} (h : Echo k A) {f} (hf : DSS.Per k f) :
    DSS.Per k (act A f) := by
  intro x
  unfold Bridge.act
  simp_rw [foot_scale (show 0 < (2 : ℝ)^k by positivity), hf _, h _]

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

structure Lift (s t : ℝ) (k : ℕ) (T : Vec → Pt → F) (C : ℝ) : Prop where
  total {f r} : Gear.Has k 6 f → Gear.Bd k s f r → Gear.Bd k t (T f) (C * r)
  uloc {f r} : Gear.Has k 6 f → Gear.Ub s f r → Gear.Ub t (T f) (C * r)

def Hoist (s t : ℝ) (k : ℋ ℕ) (T : ℋ (Vec → Pt → F)) (a : ℋ ℝ) :=
  ∃ K : ℝ, 0 ≤ K ∧ Ev (Lift s t k T (K * |a|))

theorem bridge_has {s k} {f : Pt → F} (h : Gear.Has k s f) : DSS.Has k s f := h.2

theorem bridge_bd {s k} {f : Pt → F} {r} :
    Gear.Bd k s f r ↔ f 0 = 0 ∧ DSS.Bd k s f r := and_assoc

theorem bridge_ub {s} {f : Pt → F} {r} :
    Gear.Ub s f r ↔ f 0 = 0 ∧ DSS.Ub s f r := .rfl

variable {s t : ℝ} {k : ℋ ℕ} {T U : ℋ (Vec → Pt → F)} {a : ℋ ℝ}

theorem Hoist.congr (h : Hoist s t k T a) (he : Ev (∀ f, Soft f → T f = U f)) :
    Hoist s t k U a := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨K, hK, ?_⟩
  evt [h, he]
  constructor
  · intro f r hf hr; rw [← he _ (soft_of_has (bridge_has hf))]
    exact h.total hf hr
  · intro f r hf hr; rw [← he _ (soft_of_has (bridge_has hf))]
    exact h.uloc hf hr

theorem Hoist.add (h : Hoist s t k T a) (g : Hoist s t k U a) :
    Hoist s t k (fun f => T f + U f) a := by
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨L, hL, g⟩ := g
  refine ⟨K+L, by positivity, ?_⟩
  evt [h, g]
  constructor
  · intro f r hf hr; rw [add_mul, add_mul]
    exact (h.total hf hr).add (g.total hf hr)
  · intro f r hf hr; rw [add_mul, add_mul]
    exact (h.uloc hf hr).add (g.uloc hf hr)

theorem Hoist.zero : Hoist s t k (fun _ => (0 : Pt → F)) a := by
  refine ⟨0, le_rfl, .all ?_⟩
  intro
  rw [zero_mul]
  constructor <;> intro f r hf hr <;> rw [zero_mul]
  · exact Gear.bd_zero ..
  · exact Gear.ub_zero ..

theorem Hoist.sum {ι : Type} {T : ℋ (ι → Vec → Pt → F)} (S : Finset ι)
    (h : ∀ i, Hoist s t k (T i) a) :
    Hoist s t k (fun f => ∑ i ∈ S, T i f) a := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Hoist.zero
  | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem Glide.hoist {n r : ℕ} {A : ℋ Signal} (h : Glide n r A a)
    (hs : t ≤ s + r + 1) (ht : slots t r ≤ n) (he : Ev (Echo k A))
    (P : Pt →L[ℝ] ℝ) (Q : ℝ →L[ℝ] F) :
    Hoist s t k (fun f x => Q (act A (fun y => P (f y)) x)) a := by
  obtain ⟨K, hK, hup⟩ := h.upgrade hs ht
  refine ⟨‖Q‖*K*‖P‖, by positivity, ?_⟩
  evt [h.body, he, hup] with h he hu
  constructor
  · intro f r hf hr
    have hp := (bridge_has hf).clm P
    refine bridge_bd.mpr ⟨by rw [h.origin, map_zero], ?_⟩
    exact ((hu.total hp (he.act hp.per) ((bridge_bd.mp hr).2.clm P)).clm Q).mono
      (le_of_eq (by ring))
  · intro f r hf hr
    have hp := (bridge_has hf).clm P
    refine bridge_ub.mpr ⟨by rw [h.origin, map_zero], ?_⟩
    exact ((hu.uloc hp ((bridge_ub.mp hr).2.clm P)).clm Q).mono (le_of_eq (by ring))

end

def lane (l : IX) : Pt →L[ℝ] ℝ := ContinuousLinearMap.proj l

def inject (i j : IX) : ℝ →L[ℝ] Ten :=
  (ContinuousLinearMap.single ℝ _ i).comp (ContinuousLinearMap.single ℝ (fun _ => ℝ) j)

def fetch (i j : IX) : Ten →L[ℝ] ℝ := (lane j).comp (ContinuousLinearMap.proj i)

theorem lane_soft {f : Vec} (hf : Soft f) (l) : Soft (fun x => f x l) :=
  fun x hx => (lane l).contDiff.contDiffAt.comp x (hf x hx)

abbrev Grid := IX → IX → IX → Signal

/-- An operator given entrywise by amplitudes. -/
structure Canvas (k : ℕ) (T : Vec → Met) (G : Grid) : Prop where
  body (i j l) : Body (G i j l)
  echo (i j l) : Echo k (G i j l)
  eq {f} : Soft f → ∀ x i j, T f x i j = ∑ l, act (G i j l) (fun x => f x l) x

structure Weft (n : ℕ) (k : ℋ ℕ) (T : ℋ (Vec → Met)) (G : ℋ Grid) (a : ℋ ℝ) : Prop where
  shape : Ev (Canvas k T G)
  joint (i j l : IX) : Joint n (G i j l) a

def fringe (G : Grid) (i j : IX) (f : Vec) (x : Pt) : ℝ :=
  ∑ l, act (cut (G i j l) tailFactor) (fun y => f y l) x

section

variable {k : ℕ} {T U : Vec → Met} {G H : Grid}

theorem Canvas.build (h : Canvas k T G) {f} (hf : Soft f) :
    T f = ∑ i, ∑ j, ∑ l, (fun x => inject i j (act (G i j l) (fun y => lane l (f y)) x)) := by
  funext x i j
  simp [Finset.sum_apply, h.eq hf, inject, Pi.single_apply, lane,
    ite_apply, Finset.sum_ite_irrel]

theorem Canvas.sub (h : Canvas k T G) (h' : Canvas k U H) :
    Canvas k (T-U) (G-H) where
  body i j l := (h.body i j l).sub (h'.body i j l)
  echo i j l x t v := by simp [h.echo i j l x, h'.echo i j l x]
  eq {f} hf x i j := by
    simp only [Pi.sub_apply, h.eq hf, h'.eq hf, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [(h.body i j l).act_sub (h'.body i j l) (lane_soft hf _)]
    rfl

theorem Canvas.lin (h : Canvas k T G) {f g} (hf : Soft f) (hg : Soft g) (s t : ℝ) :
    T (s • f + t • g) = s • T f + t • T g := by
  have hs : Soft (s • f + t • g) := fun x hx =>
    (contDiffAt_const.smul (hf x hx)).add (contDiffAt_const.smul (hg x hx))
  funext x i j
  rw [h.eq hs]
  simp only [Pi.add_apply, Pi.smul_apply, h.eq hf, h.eq hg, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ =>
    congrFun ((h.body i j l).lin (lane_soft hf l) (lane_soft hg l) s t) x

theorem Canvas.op_diff (h : Canvas k T G) {f : Vec} (hf : ∀ x, x ≠ 0 → CAt 5 f x)
    (x i j) :
    T f x i j - ∑ l, DSS.op (mark (G i j l)) (fun x => f x l) x = fringe G i j f x := by
  rw [h.eq (fun x hx => (hf x hx).lower bot_le), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => (h.body i j l).op_diff (fun x hx =>
    (lane l).contDiff.contDiffAt.comp x (hf x hx)) x

end

section

variable {n : ℕ} {k : ℋ ℕ} {T : ℋ (Vec → Met)} {G : ℋ Grid} {a : ℋ ℝ} {s t : ℝ}

theorem Weft.glide (h : Weft n k T G a) (i j l : IX) :
    Glide n 0 (G i j l) a where
  toRipple := (h.joint i j l).ripple
  body := h.shape.mono (fun e => e.body ..)

theorem Weft.hoist (h : Weft n k T G a) (hs : t ≤ s + 1) (ht : slots t 0 ≤ n) :
    Hoist s t k T a := by
  refine Hoist.congr (T := fun f => ∑ i, ∑ j, ∑ l,
    (fun x => inject i j (act (G i j l) (fun y => lane l (f y)) x))) ?_
      (h.shape.mono fun e _ hf => (e.build hf).symm)
  exact Hoist.sum _ fun i => Hoist.sum _ fun j => Hoist.sum _ fun l =>
    (h.glide i j l).hoist (by simpa) ht (h.shape.mono fun e => e.echo _ _ _) (lane l) (inject i j)

theorem Weft.fringe_hoist {r : ℕ} (h : Weft n k T G a)
    (hs : t ≤ s + r + 1) (ht : slots t r ≤ n) (i j : IX) :
    Hoist s t k (fringe G i j) a := by
  refine Hoist.congr (T := fun f => ∑ l, act (cut (G i j l) tailFactor)
      (fun y => lane l (f y))) ?_ (.all ?_)
  · refine Hoist.sum _ fun l => (h.glide i j l).tail.hoist hs ht
      (h.shape.mono fun e => ?_) (lane l) (ContinuousLinearMap.id ..)
    intro x t v; simp [cut, e.echo i j l x]
  · intro _ f _
    funext x; simp [fringe, Finset.sum_apply, lane]

theorem Weft.suppoint (h : Weft n k T G 1) (hn : slots 3 20 ≤ n)
    {f : ℋ Vec} {M u ε : ℋ ℝ}
    (hf : Ev (DSS.Has k 6 f)) (hb : Ev (DSS.Ub (-1) f u))
    (hm : Ev (∀ x, ‖f x‖ ≤ M)) (he : Ev (0 < ε ∧ ε ≤ 1)) (x : ℋ Pt) :
    ordinary.Dom (T f x) (ε * M + ε⁻¹ ^ 20 * u) := by
  refine Gauge.Dom.congr (x := ∑ i, ∑ j, ∑ l, inject i j (act (G i j l)
    (fun y => lane l (f y)) x)) ?_ ?_
  swap
  · evt [h.shape, hf] with h hf
    simpa only [Finset.sum_apply] using! congrFun (h.build (soft_of_has hf)).symm x
  refine .sum _ fun i _ => .sum _ fun j _ => .sum _ fun l _ => ?_

  apply Gauge.Dom.clm
  let d := ‖lane l‖
  refine ((h.glide i j l).suppoint (k := k) (u := d*u) (M := d*M) hn
    (hf.mono fun e => e.clm (lane l)) (hb.mono fun e => e.clm (lane l))
    (hm.mono fun e x => ((lane l).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (e x) (norm_nonneg _))) he x).trans ?_
  exact (Gauge.Dom.refl.const_mul d).congr (.all (by intro; ring))

end

/-! ## Applying the estimates to `spread`

It suffices that after arbitrary zooms, the anchor converges at positive
radii (with witnesses) and the same compactness holds for an anchor
perturbation direction when studying secants.
-/

def chart (a : Anchor) (ν : Pt) : Grid :=
  fun i j l y t v => amp a ν (unit l) y t v i j

section

variable {a : Anchor} {ν : Pt}

theorem Global.amp_reg {j : ℕ∞} (h : Global (j+24) a)
    {x : Pt} (hx : x ≠ 0) (ν p t v) :
    CAt j (fun z : Pt × ℝ × Pt => amp a ν p z.1 z.2.1 z.2.2) (x, t, v) :=
  ((Cold.fixed h.ready).floe_amp₂ (q := (x, t, v)) h ν p
    (y := fun z => z.1) (t := fun z => z.2.1) (v := fun z => z.2.2)
    (by est) (by est) (by est) hx).reg

theorem Global.body (h : Global 25 a) (hn : Lateral ν) (p) :
    Body (amp a ν p) where
  cont hx := (h.lower (m := 0+24) (by decide)).amp_reg hx ν p
  zero t v := amp_zero ..
  reach ht ha := (amp_supp h hn ht ha).1

theorem Global.canvas (h : Global 25 a) (hn : Lateral ν) {k : ℕ}
    (hp : DSS.Per k a.g) : Canvas k (spread a ν) (chart a ν) where
  body i j l := (h.body hn _).clm (fetch i j)
  echo i j l x t v := by
    have he : zoom a ((2 : ℝ)^k) = a := by
      unfold zoom; rw [funext hp]
    unfold chart; rw [← amp_zoom, he]; positivity
  eq {f} hf x i j := by
    change fetch i j (spread a ν f x) = _
    rw [spread, map_sum]
    exact Finset.sum_congr rfl fun l _ =>
      (h.body hn (unit l)).act_clm (fetch i j) (lane_soft hf l) x

theorem Global.chart_ok {j : ℕ} (h : Global (j+25) a) (hn : Lateral ν) (i k l) :
    SignalOK j (chart a ν i k l) where
  reg hx t v := (fetch i k).contDiff.contDiffAt.comp _
    ((h.lower (m := j+24) (by enat_omega)).amp_reg hx ν (unit l) t v)
  vel ht ha := (((h.lower (by enat_omega)).body hn (unit l) |>.clm (fetch i k)).reach ht ha).vel

end

abbrev Chilled (n : ℕ∞) (g : ❄ Met) := ∀ x : Pt, x ≠ 0 → Floe n g x

structure Freeze (n : ℕ∞) (a : ❄ Anchor) : Prop where
  global : Global n (@a noon)
  e : Cv a.e (@a noon).e
  d : Cv a.d (@a noon).d
  g : Chilled n a.g

def slide (a : Anchor) (g : Met) (s : ℝ) : Anchor :=
  {a with g := a.g + s • g}

@[simp] theorem slide_zero (a g) : slide a g 0 = a := by simp [slide]

section

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    {a : ❄ Anchor} {g : ❄ Met} {n : ℕ∞}

theorem Freeze.cold (h : Freeze n a) (p : E) : Cold n (fun _ => a) p := by
  refine ⟨h.global.ready, .const h.e, .const h.d, fun y hy => ?_⟩
  exact (Floe.fixed (x := (p, y)) (f := Prod.snd) (n := n) (by est)).chain (h.g y hy)

theorem Freeze.slide_cold (h : Freeze n a) (hg : Chilled n g) :
    Cold n (slide a g) 0 := by
  refine ⟨by simpa using h.global.ready, .const h.e, .const h.d, fun y hy => ?_⟩
  have hp : Floe n Prod.snd ((0 : ℝ), y) := by est
  exact (hp.chain (h.g y hy)).add
    ((Floe.fixed (f := Prod.fst) (by est)).smul (hp.chain (hg y hy)))

abbrev Zone := ((Pt × Pt) × ℝ) × ℝ

def stripChart (a : Anchor) (g : Met) (ν : Pt) (i j l : IX) (q : Zone) :=
  unroll (chart (slide a g q.2) ν i j l) q.1

theorem Freeze.slide_chart (h : Freeze (n+24) a) (hg : Chilled (n+24) g)
    {x : Pt} (hx : x ≠ 0) (ν i j l v t) :
    Floe n (stripChart a g ν i j l) (((x, v), t), 0) := by
  let q : Zone := (((x, v), t), 0)
  have hs : Floe (n+24) Prod.snd q := by est
  have hc := Cold.chain hs (h.slide_cold hg)
  have hh : Global (n+24) (slide (@a noon) (@g noon) q.2) := by
    unfold q; dsimp only; rw [slide_zero]; exact h.global
  unfold stripChart unroll chart
  have ht := ((hc.floe_amp₂ (n := n) hh ν (unit l)
    (y := fun z => z.1.1.1) (t := fun z => z.1.2) (v := fun z => z.1.1.2)
    (by est) (by est) (by est) hx).apply i).apply j
  exact ht

end

def Ice (n : ℕ∞) (a : ℋ Anchor) :=
  ∀ b : ℋ ℝ, Ev (0 < b) → ∃ a₀, Freeze n (snow (zoom a b) a₀)

def Slush (n : ℕ∞) (g : ℋ Met) :=
  ∀ b : ℋ ℝ, Ev (0 < b) → ∃ g₀, Chilled n (snow (fun x => g (b • x)) g₀)

structure Coat (n : ℕ) (k : ℋ ℕ) (a : ℋ Anchor) : Prop where
  ice : Ice (n+25) a
  ok : Ev (Global (n+25) a)
  per : Ev (DSS.Per k a.g)

abbrev jointCost (x : Pt) : (Fin 4 ⊕ Fin 4) ⊕ Unit → ℝ :=
  Sum.elim (cost x 1) (fun _ => 1)

abbrev zoneCost (x : Pt) : ((Fin 4 ⊕ Fin 4) ⊕ Unit) ⊕ Unit → ℝ :=
  Sum.elim (jointCost x) (fun _ => 1)

variable {n : ℕ} {k : ℋ ℕ} {a b : ℋ Anchor} {ν : Pt}

theorem Coat.canvas (h : Coat n k a) (hn : Lateral ν) :
    Ev (Canvas k (spread a ν) (chart a ν)) :=
  (h.ok.and h.per).mono fun e => (e.1.lower (by enat_omega)).canvas hn e.2

theorem zone_drift {q : ℋ Zone} {x : ℋ Pt} (m : ℕ∞) :
    ordinary.Drift m
      (fun z : Zone => ((((len x)⁻¹ • z.1.1.1, z.1.1.2), z.1.2), z.2)) q (zoneCost x) 1 :=
  (((((drift_scale.comp fits_fst).prodMk (drift_id.comp fits_snd)).comp fits_fst).prodMk
    (drift_id.comp fits_snd)).comp fits_fst).prodMk (drift_id.comp fits_snd)

theorem Coat.zone_sym (h : Coat n k a) {g : ℋ Met} (hg : Slush (n+25) g)
    {x v : ℋ Pt} {t s : ℋ ℝ}
    (hx : Ev (x ≠ 0)) (ht : Ev (t ∈ unitInterval)) (hv : Ev (v ∈ wide)) (hs : Cv s 0)
    (ν i j l) :
    ordinary.Sym (n+1) (stripChart a g ν i j l) (((x, v), t), s) (zoneCost x) 1 := by
  let b : ℋ ℝ := len x
  have hb := hx.mono (fun hx => len_pos.mpr hx)
  obtain ⟨a₀, ha⟩ := h.ice b hb
  obtain ⟨g₀, hg⟩ := hg b hb
  obtain ⟨t₀, _, ht⟩ := exists_cv_mem isCompact_Icc ht
  obtain ⟨v₀, _, hv⟩ := exists_cv_mem wide_cpt hv
  have hn : Ev (b⁻¹ • x ∈ ringBand) := by
    evt [hb]
    have : len (b⁻¹ • x) = 1 := by
      rw [len_smul, abs_of_pos (inv_pos.mpr hb), inv_mul_cancel₀ hb.ne']
    exact ⟨this.ge, this.le.trans (by norm_num)⟩
  obtain ⟨x₀, hx₀, hc⟩ := exists_cv_mem ring_cpt hn
  have hne : x₀ ≠ 0 := len_pos.mp (one_pos.trans_le hx₀.1)
  rw [show (n : ℕ∞) + 25 = n + 1 + 24 by rw [add_assoc]; rfl] at ha hg
  have he := ha.slide_chart hg hne ν i j l v₀ t₀
  let read : ℋ (Zone → Zone) := fun z => (((b⁻¹ • z.1.1.1, z.1.1.2), z.1.2), z.2)
  have hy := (he (read (((x, v), t), s)) (((hc.prodMk_nhds hv).prodMk_nhds ht).prodMk_nhds hs)).sym
  have hd := hy.comp (f := read) (x := (((x, v), t), s)) (zone_drift _).fits_one
  refine hd.congr ?_
  evt [hb]
  refine .of_forall fun z => ?_
  dsimp only [instFlakeOfCur, snow, Function.comp_apply, stripChart, unroll, read, chart]
  rw [show slide (zoom a b) (fun x => g (b • x)) z.2 = zoom (slide a g z.2) b from rfl,
    amp_zoom (r := b) _ _ _ _ _ _ hb, smul_inv_smul₀ hb.ne']

theorem Coat.weft (h : Coat n k a) (hn : Lateral ν) :
    Weft n k (spread a ν) (chart a ν) 1 where
  shape := h.canvas hn
  joint i j l := {
    ok := h.ok.mono fun e => e.chart_ok hn i j l
    jet := by
      intro x v t hx ht hv
      -- Use perturbation by the metric itself.
      have hg : Slush (n+25) a.g := by
        intro b hb
        obtain ⟨a₀, h₀⟩ := h.ice b hb
        refine ⟨a₀.g, fun y hy => ?_⟩
        exact fun _ hz => h₀.g y hy _ hz
      have hd := (h.zone_sym hg hx ht hv (s := 0) cv_const ν i j l).comp
        (f := fun z => (z, 0)) (x := ((x, v), t)) (m := ⊤) (.prodMk .id (.const _))
      simpa only [Function.comp_def, stripChart, slide_zero] using! hd.lower (l := n) (by enat_omega)
  }

theorem Coat.weft_sub {d : ℋ ℝ} (ha : Coat n k a) (hb : Coat n k b) (hn : Lateral ν)
    {g : ℋ Met} (hg : Slush (n+25) g) (he : Ev (a = slide b g d)) :
    Weft n k (spread a ν - spread b ν) (chart a ν - chart b ν) d where
  shape := ((ha.canvas hn).and (hb.canvas hn)).mono fun h => h.1.sub h.2
  joint i j l := {
    ok := (ha.ok.and hb.ok).mono fun h => (h.1.chart_ok hn i j l).sub (h.2.chart_ok hn i j l)
    jet := by
      intro x v t hx ht hv
      by_cases hz : Cv d 0
      swap
      -- At least order one: bound the two terms separately.
      · exact ((((ha.weft hn).joint i j l).jet hx ht hv).sub
          (((hb.weft hn).joint i j l).jet hx ht hv)).mono (by
            by_contra hc; apply hz
            exact cv_zero_iff.mpr fun hh => hc (hh.mono (.all (by simp))))
      -- Infinitesimal: traverse the segment near parameter-value zero.
      have path (s : ℋ ℝ) (hs : Ev (s ∈ segment ℝ 0 d)) : Cv s 0 := by
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        evt [hs, hz.ev (Metric.ball_mem_nhds _ hε)] with hs hd
        exact (convex_ball 0 ε).segment_subset (Metric.mem_ball_self hε) hd hs
      have hp := sym_path_diff (t := d)
        (fun s hs => hb.zone_sym hg hx ht hv (path s hs) ν i j l)
      simp only [stripChart, slide_zero, one_mul] at hp
      refine hp.congr (he.mono fun he => .of_forall fun z => ?_)
      rw [he]; rfl
  }

section

variable {a : ❄ Anchor}

/-! ## Pointwise continuity -/

theorem Freeze.floe_cell (h : Freeze 25 a) {x : Pt} (hx : x ≠ 0) (p : ℝ × Pt)
    (ν u) :
    Floe 0 (fun p : ℝ × Pt => amp a ν u x p.1 p.2) p :=
  ((h.cold p).floe_amp₂ (n := 1) h.global ν u
    (y := fun _ => x) (t := Prod.fst) (v := Prod.snd)
    (by est) (by est) (by est) hx).lower bot_le

theorem cv_two {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ❄ (ℝ × Pt → F)} (hf : ∀ p, Floe 0 f p) :
    Cv (∫ t in unitInterval, ∫ v in wide, f (t, v)) (∫ t in unitInterval, ∫ v in wide, @f noon (t, v)) := by
  have h : Floe 0 (fun _ : ℝ => ∫ t in unitInterval, ∫ v in wide, f (t, v)) 0 := by
    refine .integral isCompact_Icc (fun t _ => .integral wide_cpt (fun v _ => ?_))
    exact (Floe.fixed (f := fun z : (ℝ × ℝ) × Pt => (z.1.2, z.2)) (by est)).chain (hf _)
  exact (h 0 cv_const).val

theorem Freeze.cv_mark (h : Freeze 25 a) (z) (ν i j l) :
    Cv (mark (chart a ν i j l) z) (mark (chart (@a noon) ν i j l) z) := by
  by_cases hx : z.1 = 0
  · simp [mark, chart, hx]
  apply cv_two (f := fun p => wave (-(p.1 • z.2)) p.2 * chart a ν i j l z.1 p.1 p.2)
  intro p
  exact (Floe.fixed (contDiffAt_wave (by fun_prop) (by fun_prop))).mul
    ((((h.floe_cell hx p ν (unit l)).apply i).apply j).clm Complex.ofRealCLM)

theorem Freeze.cv_act (h : Freeze 25 a) (he : Ev (Global 25 a)) (hn : Lateral ν)
    {f : ❄ (Pt → ℝ)} (hf : ∀ x, x ≠ 0 → Floe 0 f x) (p x) :
    Cv (act (amp a ν p) f x) (act (amp (@a noon) ν p) (@f noon) x) := by
  by_cases hx : x = 0
  · simp [hx, act]
  obtain ⟨g, hg, heq⟩ := floe_plug hf hx
  have hEq [Flake] (ha : Global 25 a) : act (amp a ν p) f x = act (amp a ν p) g x :=
    act_local fun _ ht _ hv => heq.self_of_nhds _ (amp_supp ha hn ht hv).1.lower
  rw [@hEq noon h.global]
  refine Cv.congr_ev (cv_two (f := fun z => g (foot x z.1 z.2) • amp a ν p x z.1 z.2) ?_)
    (he.mono fun e => (hEq e).symm)
  intro z
  exact ((Floe.fixed (f := fun z : ℝ × Pt => foot x z.1 z.2)
    (by unfold foot; est)).chain (hg _)).smul (h.floe_cell hx z ν p)

theorem Freeze.cv_spread (h : Freeze 25 a) (he : Ev (Global 25 a)) (hn : Lateral ν)
    {f : ❄ Vec} (hf : ∀ x, x ≠ 0 → Floe 0 f x) (x) :
    Cv (spread a ν f x) (spread (@a noon) ν (@f noon) x) := by
  unfold Cv spread
  refine tendsto_finsetSum _ (fun i _ => ?_)
  exact h.cv_act he hn (f := fun x => f x i) (fun y hy => (hf y hy).apply i) (unit i) x

end

end Weaving

/-! ## Applying the recipe at anchors -/

theorem B_op (a : Anchor) : a.B = spread a east := by rfl

theorem symbol_op_raw (a : Anchor) (i j l) : a.symbol i j l = mark (chart a east i j l) := by rfl

section Exposure

variable {n k : ℕ} {K : ℝ} {a : Anchor}

/-- Derivative budget after Sob embedding, then reserve for the operator amplitude. -/
def load (n : ℕ) := 3*n+200

theorem load_ok : (4 : ℝ) + ↑(load n + 25) < fuel n := by
  unfold load fuel; push_cast; linarith

theorem slots_ok {s : ℝ} (hs : |s| ≤ n + 20) : slots (s+1) 0 ≤ load n := by
  have : ⌈|s+1|⌉₊ ≤ n+21 := by
    rw [Nat.ceil_le]
    push_cast
    linarith [abs_add_le s 1, abs_one (α := ℝ)]
  unfold slots load; omega

theorem north_cons : north = X.cons 1 0 := by
  funext i
  cases i using Fin.cases <;> simp [north]

theorem issue {q : ℕ∞} (hq : 11 ≤ q) (hl : Layout a)
    (hg : ∀ x, x ≠ 0 → CAt q a.g x) (ht : Temp a.g) (hp : Pole a.g) :
    Global q a := by
  intro r hr
  have hm (x : Pt) (hx : x ≠ 0) : MetricAt q (zoom a r).g x := by
    apply TemporalAt.metricAt
    constructor
    · change CAt _ (fun y => a.g (r • y)) _
      exact (hg _ (smul_ne_zero hr.ne' hx)).chain (f := fun y => r • y)
        (by unfold CAt; fun_prop)
    · filter_upwards [eventually_ne_nhds hx] with y hy
      exact ht _ (smul_ne_zero hr.ne' hy)
  refine ⟨⟨hl.pos, hl.gap, hl.last⟩, hm, div_pos ?_ (by norm_num)⟩
  have he : tucked (zoom a r) =ᶠ[𝓝 north] (zoom a r).g := by
    filter_upwards [Metric.closedBall_mem_nhds north collar.rIn_pos] with y hy
    rw [tucked, tuck_eq collar hy]
  rw [spark, End.spark_congr _ he]
  apply End.spark_pos ((hm north (len_pos.mp (by simp))).lower hq)
  rw [north_cons]
  exact hp _ hr

theorem layout_of (hk : 1 ≤ K) (he : 1/K ≤ a.e) (hd : a.e + 1/K ≤ a.d)
    (hd' : a.d ≤ 1 - 1/K) : Layout a := by
  have : 0 < 1/K := one_div_pos.mpr (one_pos.trans_le hk)
  exact ⟨this.trans_le he, (lt_add_of_pos_right _ this).trans_le hd,
    hd'.trans_lt (sub_lt_self _ this)⟩

theorem layout (h : Dock n k a K) : Layout a := layout_of h.one_le h.outer h.gap h.inner

theorem high_load : 11 ≤ (load n : ℕ∞) + 25 :=
  le_trans (by decide : (11 : ℕ∞) ≤ 25) le_add_self

theorem dock_global (h : Dock n k a K) : Global (load n + 25) a := by
  apply issue high_load (layout h) _ h.temp h.pole
  have hh := (h.has.c load_ok).2
  simpa only [Nat.cast_add, Nat.cast_ofNat] using! hh

theorem exposed (h : Dock n k a K) : Global 25 a :=
  (dock_global h).lower le_add_self

theorem canvas (h : Dock n k a K) {ν : Pt} (hn : Lateral ν) :
    Canvas k (spread a ν) (chart a ν) :=
  (exposed h).canvas hn (bridge_has h.has).per

end Exposure

/-! ## Compactness and continuity -/

section

variable {n : ℕ} {k : ℋ ℕ} {a : ℋ Anchor}

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : ℋ (Pt → F)} {s : ℝ}

theorem crystal (hf : Gear.Bounded k s f) (hs : 4 + n < s) :
    ∃ g : Pt → F, g 0 = 0 ∧ ∀ x, x ≠ 0 → Floe n (snow f g) x := by
  have hs' : (4 : ℕ) / (2 : ℝ) + n < s := by push_cast; linarith
  obtain ⟨_, h⟩ := Gear.normalized hf (by linarith)
  obtain ⟨g, -, hg, -, hg'⟩ := h 1 (Ev.all one_pos)
  refine ⟨g, hg.1, ?_⟩
  change Frost _ f g
  simpa only [Gear.scale_one] using hg' n hs'

theorem crystal_known (hf : Gear.Bounded k s f) (hs : 4 + n < s)
    {g : Pt → F} (hc : ∀ x, Cv (f x) (g x)) :
    ∀ x, x ≠ 0 → Floe n (snow f g) x := by
  obtain ⟨g', hz, hg⟩ := crystal hf hs
  suffices g = g' by subst g'; exact hg
  funext x
  apply tendsto_nhds_unique (hc x)
  by_cases hx : x = 0
  · subst x; rw [hz]
    exact cv_const.congr_ev (hf.has.mono (fun h => h.1.symm))
  · exact (hg x hx x cv_const).cv [] (by simp)

end

theorem moor_crystal (ha : Moored n k a) : ∃ a₀, Freeze (load n + 25) (snow a a₀) := by
  have hb := ha.based
  obtain ⟨g, -, hg⟩ := crystal hb.bounded load_ok
  push_cast at hg
  have ht : Temp g := by
    have hw := hb.wild_lim (g₀ := g) (by unfold fuel; push_cast; linarith)
      (fun x hx y hy => (hg x hx y hy).lower
        (le_trans (by decide : (2 : ℕ∞) ≤ 11) high_load))
    exact fun x hx => (hw.good x hx).eventually_temporal.self_of_nhds
  have hp := ha.pole_lim (g₀ := g) (fun x hx y hy => (hg x hx y hy).lower high_load)
  obtain ⟨K, h⟩ := ha
  have hl := h.mono (fun h => layout h)
  obtain ⟨e, -, he⟩ := exists_cv_mem (isCompact_Icc (a := 0) (b := 1))
    (hl.mono (fun h => ⟨h.pos.le, h.gap.le.trans h.last.le⟩))
  obtain ⟨d, -, hd⟩ := exists_cv_mem (isCompact_Icc (a := 0) (b := 1))
    (hl.mono (fun h => ⟨h.pos.le.trans h.gap.le, h.last.le⟩))
  refine ⟨⟨e, d, g⟩, ?_, he, hd, ?_⟩
  · apply issue (a := ⟨e, d, g⟩) (q := load n + 25) high_load _ (fun x hx => (hg x hx x cv_const).reg) ht hp
    apply layout_of (a := ⟨e, d, g⟩) (K := K) (Ev.const_iff.mp (h.mono (fun h => h.one_le)))
      (ge_of_tendsto he (h.mono (fun h => h.outer)))
      (le_of_tendsto_of_tendsto (Tendsto.add_const _ he) hd (h.mono (fun h => h.gap)))
      (le_of_tendsto hd (h.mono (fun h => h.inner)))
  · exact fun x hx y hy => hg x hx y hy

theorem coat (ha : Moored n k a) : Coat (load n) k a := by
  refine ⟨fun b hb => moor_crystal (ha.scale hb), ?_, ?_⟩ <;> obtain ⟨K, h⟩ := ha
  · exact h.mono (fun h => dock_global h)
  · exact h.mono (fun h => (bridge_has h.has).per)

end

section Family

variable {Y : Type} [TopologicalSpace Y]
    {k : ℕ} {e d K : ℝ} {g : Y → Met}
    (ha : ∀ y, Dock 1 k ⟨e, d, g y⟩ K)
    (hg : ∀ x, Continuous (fun y => g y x))
include ha hg

theorem family_freeze {y : ℋ Y} {z : Y} (hy : Cv y z) :
    Freeze 25 (snow ⟨e, d, g y⟩ ⟨e, d, g z⟩) := by
  have hm : Moored 1 k ⟨e, d, g y⟩ := ⟨K, Ev.all (ha _)⟩
  have hc := crystal_known (n := 25) hm.based.bounded (by unfold fuel; norm_num)
    (g := g z) (fun x => hy.post (hg x).continuousAt)
  exact ⟨exposed (ha z), cv_const, cv_const, fun x hx v => hc x hx v⟩

end Family

/-! ## Mapping estimates -/

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {s t : ℝ}

theorem Lift.mono {k : ℕ} {T : Vec → Pt → F} {c d}
    (h : Lift s t k T c) (hl : c ≤ d) : Lift s t k T d :=
  ⟨fun hf h' => (h.total hf h').mono (mul_le_mul_of_nonneg_right hl h'.nonneg),
   fun hf h' => (h.uloc hf h').mono (mul_le_mul_of_nonneg_right hl h'.nonneg)⟩

theorem Lift.has {k : ℕ} {T : Vec → Pt → F} {c}
    (h : Lift s t k T c) {f : Vec} (hf : Gear.Has k 6 f) (hf' : Gear.Has k s f) :
    Gear.Has k t (T f) :=
  (h.total hf ⟨hf', le_rfl⟩).1

theorem Lift.level {k : ℕ} {T : Vec → Pt → F} {c r} {m}
    (h : Lift s t k T c) {f : Vec} (hf : Gear.Has k 6 f) (hf' : Gear.Level m k s f r) :
    Gear.Level m k t (T f) (c*r) := by
  cases m
  · exact ⟨h.has hf hf'.1, h.uloc hf hf'.2⟩
  · exact h.total hf hf'

variable {k : ℋ ℕ} {T : ℋ (Vec → Pt → F)} {c : ℋ ℝ}

theorem Hoist.pace (h : Hoist s t k T c) (hc : Ev (0 ≤ c))
    {m b} {r : ℋ ℝ} {f : ℋ Vec} (hf : Ev (Gear.Has k 6 f)) (hf' : Gear.Pace m b k s f r) :
    Gear.Pace m b k t (T f) (c*r) := by
  obtain ⟨K, hK, h⟩ := h
  refine Gear.Pace.relax (C := K+1) (hf'.map (q := (K+1)*(c*r)) ?_) (by positivity) (Ev.all le_rfl)
  intro M _ he
  evt [h, hf, he, hc]
  rw [abs_of_nonneg hc] at h
  replace h := h.mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hc)
  convert h.level hf he using 1
  ring

theorem Hoist.flat (h : Hoist s t k T 1) : ∃ C : ℝ, Ev (Lift s t k T C) := by
  obtain ⟨C, -, h⟩ := h
  exact ⟨_, h⟩

end

variable {s : ℝ} {n : ℕ}

section

variable {k : ℋ ℕ} {a b : ℋ Anchor}

theorem B_weft (ha : Moored n k a) : Weft (load n) k a.B (chart a east) 1 := by
  simpa only [B_op] using (coat ha).weft east_ok

theorem B_hoist (ha : Moored n k a) (hs : |s| ≤ n + 20) : Hoist s (s+1) k a.B 1 :=
  (B_weft ha).hoist le_rfl (slots_ok hs)

theorem slush {g : ℋ Met} (h : Gear.Bounded k (fuel n) g) :
    Slush (load n + 25) g := by
  intro r hr
  obtain ⟨g', -, hg⟩ := crystal (h.scale hr) load_ok
  push_cast at hg
  exact ⟨g', hg⟩

theorem peel (hk : Ev (0 < k)) {f : ℋ Met} {r : ℋ ℝ} (h : Gear.UO k s f r) :
    ∃ g : ℋ Met, Gear.Bounded k s g ∧ Ev (f = r • g) := by
  refine ⟨r⁻¹ • f, (h.smul r⁻¹).mono ?_, ?_⟩
  · evt [h.nn] with hr
    rw [abs_of_nonneg (inv_nonneg_of_nonneg hr)]
    by_cases he : r = 0
    · simp [he]
    · rw [inv_mul_cancel₀ he]
  · obtain ⟨_, -, hb⟩ := h.globalize
    evt [hb, hk]
    by_cases he : r = 0
    · rw [he, mul_zero, mul_zero] at hb
      rw [he, zero_smul]
      exact Gear.Bd.eq_zero hb hk
    · rw [smul_smul, mul_inv_cancel₀ he, one_smul]

theorem anchor_ext {a b : Anchor} (he : a.e = b.e) (hd : a.d = b.d) (hg : a.g = b.g) :
    a = b := by cases a; cases b; congr

theorem B_hoist_sub (ha : Moored n k a) (hb : Moored n k b)
    (he : Ev (a.e = b.e)) (hd : Ev (a.d = b.d))
    {r : ℋ ℝ} (hr : Gear.UO k (fuel n) (a.g - b.g) r)
    (hs : |s| ≤ n + 20) :
    Hoist s (s+1) k (a.B - b.B) r := by
  simp only [B_op]
  obtain ⟨g, hg, h⟩ := peel ha.based.pos hr
  refine ((coat ha).weft_sub (coat hb) east_ok (slush hg) ?_).hoist le_rfl (slots_ok hs)
  evt [he, hd, h]
  exact anchor_ext he hd (sub_eq_iff_eq_add'.mp h)

end

section

variable {k : ℕ} {a : Anchor} {K : ℝ}

theorem spread_lift (ha : Dock n k a K) {ν : Pt} (hn : Lateral ν) (hs : |s| ≤ n+20) :
    ∃ C : ℝ, Lift s (s+1) k (spread a ν) C := by
  obtain ⟨C, h⟩ := (((coat ha.moored).weft hn).hoist le_rfl (slots_ok hs)).flat
  exact ⟨C, Ev.const_iff.mp h⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Bridge
