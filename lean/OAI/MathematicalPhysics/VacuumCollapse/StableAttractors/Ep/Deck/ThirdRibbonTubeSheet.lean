module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck.ThirdRibbonTubeSignal

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Extensions.Filter.Tendsto
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd

/-!
# Early sheet and stairs

Continues Signal. We analyze the embedding also in the tail region.
The *unfolded sheet* is the ribbon in comoving coordinates, before
composing with the tail chart.

* `Early`: motion (`ping`, `jog`, `side`) and the unfolded
  sheet `front`: transfer estimates from `Raw`. The tail formula
  only needs to hold on germs. `Early.air`: isotropic estimates
  on the embedding in master coordinates, allowing noncompact time.
* `Early.contact`: on axis, comoving momentum pulls back to `-du`.
* `Early.fits`: matching the angular derivative costs. The transverse
  part of the unfolded sheet is the sum (`leeway`) of three pieces:
  lateral motion (power gain in depth), transverse tail label
  (stationary to the waist-scale precision), and exactly the transverse
  coordinate.
* `Look.air`, `Ride.fast`: embedding estimates assembled/upgraded.

Second part: the Stair argument (scalar MVT after triangularizing).
Two staircases: one for the early sheet (`Early.route`), one in
master coordinates on macro arcs (`Late.route`). `Look.injective`:
global embeddedness under `NoLoop` on the reference fan.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate

open Rig (spindle)

open Ribbon Set Filter Function Topology

variable [Epoch] {n : ℕ} {D : Reed n} {A : ℋ Rail}

variable {σ : ℋ (X n → Seed)} {u t : ℋ ℝ} {x : ℋ (X 4)}

@[expose] section
open StableAttractors.Extensions
open scoped Dominance Price

/-! ## The unfolded sheet -/

/-- Position (spatial) and momentum in the early comoving chart. -/
def point (L : Launch) (σ : Seed) (x : X 4) : Wind := L.Z (x 3) (σ.label (x 0))

/-- Unfolded embedding. The affine transverse front. -/
def sheet (L : Launch) (σ : Seed) (x : X 4) :=
  stage L (x 3) (σ.label (x 0)) (xx x)

section
variable (D A σ)

/-- Unfolded embedding in the plotted family. -/
def front : ℋ (X n → X 4 → X 4) := fun q => sheet (D.plot A q) (σ q)
def ping : ℋ (X n → X 4 → Wind) := fun q => point (D.plot A q) (σ q)
/-- Difference from launch. -/
def jog : ℋ (X n → X 4 → Wind) := fun q x => ping D A σ q x - (σ q).label (x 0)
/-- Lateral motion (from launch). -/
def side : ℋ (X n → X 4 → X 2) := fun q x => X.tail (jog D A σ q x).1

end

omit [Epoch] in
theorem sheet_clock (L : Launch) (σ : Seed) (y : X 4) : sheet L σ y 0 = y 3 := by
  rw [sheet, stage_eq]; rfl

theorem front_clock [Cur] (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed))
    (q : X n) (y : X 4) : front D A σ q y 0 = y 3 :=
  sheet_clock ..

namespace Early

variable [Ladder] [Steering] (h : Early D A σ x)
include h

omit [Steering] in
/-- Use raw estimates at seed. Still in early chart. -/
theorem transfer {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℋ (X n → Port → F)} {s : ℋ ℝ} {j : ℕ∞}
    (hg : ({ raw D A (x 3) (labelAt D σ x) with j } : Scope n Port Side).Glide D.R g s)
    (hj : 1 ≤ j) :
    (here D A x).Glide D.R (fun q y => g q (y 3, (σ q).label (y 0))) s := by
  have hp : Weaker (bill D A (x 3)) (here D A x).pc :=
    weaker (show pen ≤ eye by norm_num [pen, eye]) (.refl _)
  exact (h.tail_path h.berth).glide (hg.read hp (show (120 : ℕ∞) ≤ 190 by decide) hj)

theorem motion : (here D A x).Glide D.R (jog D A σ) (A.c.s.d (x 3) ^ liftGain) :=
  h.transfer h.sample.motion le_rfl

theorem lateral : (here D A x).Glide D.R (side D A σ) (A.c.s.d (x 3) ^ (0.8 : ℝ)) :=
  h.transfer h.sample.lateral le_rfl

theorem phase : (here D A x).Glide D.R (ping D A σ) 1 :=
  h.transfer h.sample.z (by decide)

theorem struts : (here D A x).Glide D.R (fun q y => strut (ping D A σ q y)) 1 :=
  h.transfer h.sample.struts (by decide)

/-- Estimates on the spatial part, including bounded value. -/
theorem position : (here D A x).Glide D.R (fun q y => X.tail (front D A σ q y)) 1 := by
  exact (h.phase.pair (h.struts.pair (h.xx_glide h.berth))).post
    (fun z => z.1.1 + X.tail (z.2.1 z.2.2)) (by fun_prop)

/-- Estimates on the unfolded embedding. -/
theorem fast : (here D A x).Fast D.R (front D A σ) := by
  have ht := (h.slot_slow (e := pen) 3).to_fast h.coupon (h.time h.berth.reach)
  apply ((ht.pair h.position.fast).clm (X.consEquiv 3).toContinuousLinearMap).congr
  evt []
  refine Eventually.of_forall fun z => ?_
  simpa only [front_clock] using! (X.cons_tail (front D A σ z.1 z.2)).symm

theorem gear_halo : Fleck (front D A σ D.p x) (Ray.event (x 3) (A.zed (x 3))) :=
  (h.sample.stage_near (h.room_xx h.room)).trans
    ((Fleck.refl _).cons h.sample.halo.fst)

theorem gear : D.TailGear A (x 3) (front D A σ D.p x) :=
  h.eligible.tailGear h.room.reach h.sample.early h.gear_halo

end Early

/-! ## Refolding in master coordinates -/

/-- Return trip to master coordinates. -/
abbrev refold (D : Reed n) (A : ℋ Rail) : ℋ (X n → X 4 → X 4) :=
  fun q => A.map (D.L q)

namespace Early

variable (h : Early D A σ x)
include h

/-- No clock modifier, no transition weight. -/
theorem initial :
    Ev (∀ᶠ t : ℝ in 𝓝 (x 3),
      (∀ W : Seed, ∀ u : ℝ, W.slide A.c.s u t = t) ∧ weight A.mast t = 0) := by
  evt [h.pilot.order, h.early, h.narrow.ev zero_lt_one, h.r_pos] with ho he hr hp
  filter_upwards [gt_mem_nhds (show x 3 < A.mast + 0.25 by price only [he])] with t ht
  refine ⟨fun W u => Slide.outside W _ _ _ hp ?_, deep ht.le⟩
  price only [ht, ho.2.1, hr]

theorem unfold_germ :
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x),
      emb D A σ z.1 z.2 = refold D A z.1 (front D A σ z.1 z.2)) := by
  evt [h.initial] with hi
  have hc : ContinuousAt (fun z : X n × X 4 => z.2 3) (D.p, x) := by fun_prop
  filter_upwards [hc.eventually hi] with z hz
  have hw : Rig.weight (D.plot A z.1) (z.2 3) = 0 := hz.2
  rw [emb, Rig.embedding, hz.1, Rig.sail, hw, zero_smul, sub_zero, one_smul, zero_add, deepWall_eq]
  rfl

theorem shape :
    Ev (emb D A σ D.p x = refold D A D.p (front D A σ D.p x)) :=
  h.unfold_germ.mono fun h => h.self_of_nhds

variable [Ladder] [Steering]

theorem refold_air :
    ((here D A x).into (front D A σ) (fun _ => D.R) 1).Air (refold D A) := by
  have hp : Gap D.R (D.high A (x 3)).pc (here D A x).pc :=
    h.gap (e := 1e-3) (e' := pen) (by norm_num [pen]) (.refl _)
  have hb := (h.gear.map.2 [] (by simp)).1
  have hd := h.gear.map.1.of_ordinary.lower (P := K.g) (show (120 : ℕ∞) ≤ 214 by decide)
  obtain ⟨high, low⟩ := gap_cut h.unit hp (by decide) .refl hb (hd.sym hb.val)
  exact ⟨high, low, h.gear.map.1.lower (show (1 : ℕ∞) ≤ 214 by decide)⟩

/-- Estimates on the refolded embedding. -/
theorem air : (here D A x).Air (emb D A σ) :=
  (h.fast.path.air h.refold_air).congr h.unfold_germ

theorem halo : Fleck (emb D A σ D.p x) (A.nominal.E (x 3) A.key) :=
  (Fleck.of_eq h.shape).trans h.gear.halo

end Early

/-! ## Exact clock and columns -/

omit [Epoch] in
theorem time_column {f : X 4 → X 4} {y : X 4} (hf : DifferentiableAt ℝ f y)
    (he : ∀ᶠ z in 𝓝 y, f z 0 = z 3) (j : Fin 4) :
    pd j f y 0 = if 3 = j then 1 else 0 := by
  rw [← pd_apply j hf 0, pd_congr j he]
  rw [pd_apply j (f := fun y => y) differentiableAt_id 3, pd_id, axis_pi, Pi.single_apply]

namespace Early

variable [Ladder] [Steering] (h : Early D A σ x)
include h

/-- Trace the equivalence through the chart. -/
theorem trace_chart :
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x),
      (D.plot A z.1).Chart (front D A σ z.1 z.2) ∧
      A.unmap (D.L z.1) (emb D A σ z.1 z.2) = front D A σ z.1 z.2) := by
  evt [h.fast.high.uc.continuous, h.unfold_germ, h.gear.move] with hc he hm
  filter_upwards [he, (continuousAt_fst.prodMk hc).eventually hm] with z he hm
  rw [he]
  exact hm

theorem chart :
    Ev ((boat D A).Chart (front D A σ D.p x)) :=
  h.trace_chart.mono fun h => h.self_of_nhds.1

theorem clock_germ :
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x),
      emb D A σ z.1 z.2 0 = z.2 3) := by
  evt [h.unfold_germ, h.trace_chart] with hu hm
  filter_upwards [hu, hm] with z hz hm
  rw [hz]
  exact hm.1.time.self_of_nhds.trans (sheet_clock ..)

theorem clock : Ev (emb D A σ D.p x 0 = x 3) :=
  h.clock_germ.mono fun h => h.self_of_nhds

theorem diff : Ev (DifferentiableAt ℝ (front D A σ D.p) x) :=
  (slice_diff h.fast.high.uc).mono fun h => h.self_of_nhds

theorem jac_eq : Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x),
    jac (emb D A σ z.1) z.2 =
      (jac (refold D A z.1) (front D A σ z.1 z.2)).mm (jac (front D A σ z.1) z.2)) := by
  evt [h.unfold_germ, h.trace_chart, slice_diff h.fast.high.uc] with he hc hd
  filter_upwards [he.eventually_nhds, hc, hd] with z he hc hd
  have hg : emb D A σ z.1 =ᶠ[𝓝 z.2] refold D A z.1 ∘ front D A σ z.1 :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he
  rw [jac_congr hg]
  exact jac_comp (hc.1.smooth.differentiableAt (by decide)) hd

theorem speed : Ev (forward D A σ x = 1) := by
  evt [h.clock_germ, h.shape, h.chart, slice_diff h.air.high.uc] with hc he hm hd
  have hp := time_column hd.self_of_nhds
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hc) 3
  change (boat D A).T (emb D A σ D.p x) ⬝ᵥ pd 3 (emb D A σ D.p) x = 1
  have ht : (boat D A).T (emb D A σ D.p x) = dtCov := he.symm ▸ hm.clock.self_of_nhds
  rw [ht, dtCov, single_dotProduct, one_mul]
  exact hp

theorem forward_ok : Forward D A σ x :=
  ⟨h.speed.mono (fun a => by rw [a]; norm_num), by dominance only [h.speed]⟩

end Early

section

omit [Epoch]

/-- Exact transverse columns: the early front is affine in the transverse variables. -/
theorem strut_column {L : Launch} {σ : Seed} {x : X 4}
    (hd : DifferentiableAt ℝ (sheet L σ) x) (i : Fin 2) :
    pd (tx i) (sheet L σ) x = strut (point L σ x) (axis (X 2) i) := by
  have hh := hd.along_path (hasDerivAt_ixt_tx (x 0) (xx x) (x 3) i 0)
    (by rw [zero_smul, add_zero, ixt_xx])
  simp only [sheet, xx_ixt, stage] at hh
  have h := (strut (point L σ x)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_affine (xx x) (axis (X 2) i) 0)
  exact hh.unique (h.const_add (perch L (x 3) (σ.label (x 0))))

theorem sheet_base (L : Launch) (σ : Seed) (u t : ℝ) :
    sheet L σ (ax u t) = perch L t (σ.label u) := by
  rw [sheet, ax, xx_ixt, stage_zero]; rfl

/-- Contact also for the unfolded sheet. Change chart at the sample. -/
theorem Tide.sheet_contact {L : Launch} {σ : Seed} {s : Span} {u t : ℝ}
    (h : Tide L s σ u t) (ht : σ.slide s u t = t) (hw : Rig.weight L t = 0)
    (hf : DifferentiableAt ℝ (Rig.embedding L s σ) (ax u t))
    (hj : jac (Rig.embedding L s σ) (ax u t) =
      (jac L.C (sheet L σ (ax u t))).mm (jac (sheet L σ) (ax u t)))
    (j : Fin 4) :
    needle L t (σ.label u) ⬝ᵥ pd j (sheet L σ) (ax u t) =
      if j = 0 then -1 else 0 := by
  have hc := h.sample
  rw [ht] at hc
  have hi := hc.ice (by simp [hw])
  rw [sheet_base] at hj
  have hp : pd j (Rig.embedding L s σ) (ax u t) =
      (chart L t (σ.label u)).mv (pd j (sheet L σ) (ax u t)) :=
    congrArg (fun M => M.tp j) hj
  rw [← h.contact hf j, ht, hp, deep_dot hi.deep]

end

/-- Ruling momentum in the comoving chart (early timeline). -/
def primary (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) :
    ℋ (X n → X 4 → X 4) :=
  fun q y => needle (D.plot A q) (y 3) ((σ q).label (y 0))

/-- In comoving chart, momentum again pulls back to `-du` on axis. -/
theorem Early.contact [Ladder] [Steering] (h : Early D A σ (ax u t)) :
    Ev (∀ᶠ z : X n × ℝ × ℝ in 𝓝 (D.p, u, t), ∀ j : Fin 4,
      primary D A σ z.1 (ax z.2.1 z.2.2) ⬝ᵥ pd j (front D A σ z.1) (ax z.2.1 z.2.2) =
        if j = 0 then -1 else 0) := by
  evt [h.tide, h.initial, slice_diff h.air.high.uc, h.jac_eq] with ht hi hd hj
  have hc : ContinuousAt (fun z : X n × ℝ × ℝ => z.2.2) (D.p, u, t) := by fun_prop
  have hb := board D.p u t
  filter_upwards [ht, hc.eventually hi, hb.eventually hd, hb.eventually hj] with z ht hi hd hj
  exact ht.sheet_contact (hi.1 _ _) hi.2 hd hj

theorem Early.primary_sym [Ladder] [Steering] (h : Early D A σ x) :
    ordinary.Sym 1 (primary D A σ D.p) x 1 1 :=
  (h.tail_path h.berth).compact.postSym (needle_sym h.sample.calm.deep h.sample.calm.z)

/-! ## The two transverse tariffs -/

/-- High spatial costs with transverse directions upgraded to `min(R/ti, 1/ℓ)`. -/
def slowness (D : Reed n) (A : ℋ Rail) (x : ℋ (X 4)) : ℋ (X 4) :=
  A.c.s.slow D.R x

namespace Ready

variable (h : Ready D A)
include h

theorem charge (ht : Rail.Reach A t) {e e' : ℝ} (he : e ≤ e') :
    ordinary.Dom (A.c.s.d t ^ e') (A.c.s.d t ^ e) := by
  dominance only [he, h.depth ht, d_pos A t]

theorem ti (ht : Rail.Reach A t) (i : Fin 2) :
    Ev (0 < A.c.s.ti t i) ∧
    ordinary.Dom (A.c.s.d t ^ (0.5 : ℝ)) (A.c.s.ti t i) ∧
    ordinary.Dom (A.c.s.ti t i) 1 := by
  simp only [Span.ti, @h.α_eq]
  exact ⟨(d_pos A t).mono (fun a => Real.rpow_pos_of_pos a _),
    h.charge ht (by price only [(h.range i).1]), h.power ht (by price only [(h.range i).2])⟩

variable [Ladder]

theorem ℓ_pos : Ev (0 < A.c.s.ℓ) :=
  h.goodSpan.pos.mono fun a => a.2.2.2.2

omit [Ladder] in
theorem tail_cap [Cur] (x : ℋ (X 4)) (i : Fin 2) :
    D.tailCap A (x 3) i.succ.succ = slowness D A x (tx i) := by
  unfold Reed.tailCap slowness Wedge.twoCap Span.slow Span.cap
  rw [X.cons_succ, X.cons_succ, ixt_tx, min_comm]
  congr 2
  unfold Span.ti Wedge.tVec
  rw [h.α_eq, show (1 / 2 : ℝ) = 0.5 by norm_num]; rfl

/-- The transverse costs tighten the isotropic cost, still affordable with
large enough depth gain or a waist-scale gain. -/
theorem pay_tx (ht : Rail.Reach A (x 3)) (i : Fin 2) :
    K.g.Dom D.R (slowness D A x (tx i)) ∧
    K.g.Dom A.c.s.ℓ (slowness D A x (tx i))⁻¹ ∧
    K.g.Dom (A.c.s.d (x 3) ^ (0.8 : ℝ) * D.R⁻¹) (slowness D A x (tx i))⁻¹ := by
  simp only [slowness, Span.slow, Span.cap, ixt_tx]
  obtain ⟨hp, hlo, hhi⟩ := h.ti ht i
  refine ⟨?_, ?_, ?_⟩
  · dominance +defeq only [h.ℓ_pos, h.R_pos, hp, h.ℓ_budget, hhi]
  · dominance +defeq only [h.ℓ_pos, h.R_pos, hp]
  · dominance +defeq only [h.ℓ_pos, h.R_pos, hp, hlo, h.depth ht, d_pos A (x 3)]

theorem slow (ht : Rail.Reach A (x 3)) (i : Fin 4) :
    K.g.Dom D.R (slowness D A x i) := by
  cases i using tx_cases with
  | zero => exact .refl (a := D.R)
  | tx j => exact (h.pay_tx ht j).1
  | last => exact .refl (a := D.R)

end Ready

/-- Exact decomposition of the transverse coordinates in unfolded sheet. -/
theorem leeway [Cur] (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed))
    (q : X n) (z : X 4) (i : Fin 2) :
    front D A σ q z i.succ.succ =
      side D A σ q z i + (σ q).y i + z (tx i) := by
  unfold front sheet stage
  rw [strut_apply]
  change (ping D A σ q z).1 i.succ + z (tx i) =
    (ping D A σ q z).1 i.succ - (σ q).y i + (σ q).y i + z (tx i)
  rw [sub_add_cancel]

/-- Full high costs with transverse directions upgraded. -/
def railcap (D : Reed n) (A : ℋ Rail) (x : ℋ (X 4)) :
    ℋ ((Fin n ⊕ Fin 4) → ℝ) :=
  Sum.elim (here D A x).pc (slowness D A x)

theorem Look.slow_cap [Ladder] (h : Look D A σ x) (i : Fin n ⊕ Fin 4) :
    K.g.Dom (Sum.elim (here D A x).pc (here D A x).c i) (railcap D A x i) := by
  cases i with
  | inl i => exact Gauge.Dom.refl (a := (here D A x).pc i)
  | inr i => exact h.slow h.berth.reach i

namespace Early
variable [Ladder] [Steering] (h : Early D A σ x)
include h

/-- The transverse decomposition gives the extra gain on positive order derivatives. -/
theorem lean_side (i : Fin 2) :
    K.g.Drift ⊤ (fun z : X n × X 4 => front D A σ z.1 z.2 i.succ.succ)
      (D.p, x) (railcap D A x) (slowness D A x (tx i))⁻¹ Mask.simple.left := by
  obtain ⟨hr, hℓ, hd⟩ := h.pay_tx h.berth.reach i
  simp only [leeway]
  refine (((h.lateral.glide.apply i).cost h.slow_cap).mono hd).add
    ((((h.freeze x).apply i).cost h.slow_cap).mono hℓ) |>.add ?_
  exact Gauge.Drift.coord_self (Sum.inr (tx i)) (by
    change K.g.Dom _ (_ * slowness D A x (tx i))
    dominance only [hr, h.unit])

/-- With angular tariff matched, the unfolded sheet fits even
the full tariff of the tail chart. -/
theorem fits :
    K.g.Fits ⊤ (uncurry (front D A σ)) (D.p, x) (railcap D A x)
      (D.tailCap A (x 3)) Mask.simple.left := by
  refine .of_coord (fun j => ⟨(D.tailCap A (x 3) j)⁻¹, ?_, by dominance only⟩)
  have hf := h.fast.glide.cost h.slow_cap
  revert j
  refine Fin.cases (hf.apply _) (Fin.cases (hf.apply _) (fun i => ?_))
  simp only [@h.toReady.tail_cap]
  exact h.lean_side i

end Early

/-! ## Embedding estimates everywhere -/

namespace Look
variable [Ladder] [Steering] (h : Look D A σ x)
include h

theorem air : (here D A x).Air (emb D A σ) :=
  h.region.elim (fun he => he.air) fun hl => hl.solid.air

theorem diff : Ev (DifferentiableAt ℝ (emb D A σ D.p) x) :=
  (slice_diff h.air.high.uc).mono fun h => h.self_of_nhds

theorem halo : Fleck (emb D A σ D.p x) (A.nominal.E (x 3) A.key) :=
  h.region.elim (fun he => he.halo) Late.halo

theorem gear (hw : ¬ Frost A (x 3)) :
    D.Gear A (x 3) (emb D A σ D.p x) (fun _ => D.R) (fun _ => id) :=
  h.eligible.gear h.room.reach hw h.halo

theorem time_bd : ordinary.Dom (emb D A σ D.p x 0 - x 3) 1 := by
  rcases h.region with he | hl
  · have : Ev (emb D A σ D.p x 0 - x 3 = 0) := he.clock.mono fun a => sub_eq_zero.mpr a
    dominance only [this]
  · exact (hl.solid.compact.apply 0).val.sub hl.time_bd

theorem forward_ok : Forward D A σ x :=
  h.region.elim Early.forward_ok Late.forward_ok

omit [Ladder] [Steering] in
theorem winter (hf : Frost A (x 3)) : Early D A σ x :=
  h.region.resolve_right fun hl => hl.warm hf

end Look

namespace Ride
variable [Ladder] (h : Ride D A σ)
include h

omit [Ladder] in
theorem look (hx : On A x) : Look D A σ x := ⟨h, h.on_berth hx⟩

/-- Get `Fast` everywhere (on the box) by interpolation. -/
theorem fast [Steering] (hx : Box A x) :
    (here D A x rig).Fast D.R (emb D A σ) := by
  have hg := h.gap (show rig + 10⁻¹ ^ 8 ≤ pen by norm_num [rig, pen])
    (Weaker.refl (spend D A (x 3)))
  have hx' : Look D A σ x := ⟨h, h.berth hx⟩
  refine ⟨hx'.air.weaken (hg.incl h.unit), ?_⟩
  have hs (y : ℋ (X 4)) (hy : K.g.Dom (y - x) D.R⁻¹) :
      Look D A σ y :=
    ⟨h, h.berth_close hx (by dominance only [hy, h.less])⟩
  simpa only [one_mul] using!
    (gap_glide h.unit h.cost hg (fun y hy =>
      ⟨((hs y hy).air.weaken (h.near_zero hy)).high,
       (hs y hy).air.wind.of_ordinary⟩))

end Ride

/-! ## Placement in the cold region

When depth factor is power-small, we can use the label itself instead of
the nominal line in the early unfolded placement. -/

omit [Epoch] in
theorem frost_power (hf : Frost A t) {e : ℝ} (he : 0 < e) :
    ¬ K.Lo 0 (A.c.s.d t ^ e) := by
  unfold Frost at hf
  dominance only [hf, he, Ready.d_pos A t]

namespace Moon

variable [Steering] {w : ℋ Wind} (h : Moon D A t w)
include h

theorem frozen [Ladder] (hf : Frost A t) :
    Fleck ((boat D A).Z t w) A.key := by
  refine Fleck.trans (Fleck.of_not_lo ?_) h.near
  have : ordinary.Dom ((boat D A).Z t w - w) (A.c.s.d t ^ liftGain) :=
    h.motion.val
  dominance only [this, frost_power hf h.lift_pos]

end Moon

theorem Early.frozen [Steering] [Ladder] (h : Early D A σ x) (hf : Frost A (x 3)) :
    Fleck (front D A σ D.p x) (X.cons (x 3) A.key.1) :=
  (h.sample.stage_near (h.room_xx h.room)).trans
    ((Fleck.refl _).cons (h.sample.frozen hf).fst)

/-! ## The refolding determinant in warm regions -/

namespace Early
variable [Ladder] [Steering] (h : Early D A σ x)
include h

theorem refold_lower {G : Gauge} (ht : G.Dom (1 : ℋ ℝ) (A.c.s.d (x 3))) :
    G.Dom (1 : ℋ ℝ) (jac (refold D A D.p) (front D A σ D.p x)).det := by
  exact h.chart_lower h.gear (by simpa only [front_clock])

theorem refold_bd (ht : ordinary.Dom (x 3) 1) :
    ordinary.Dom (1 : ℋ ℝ) (jac (refold D A D.p) (front D A σ D.p x)).det :=
  h.refold_lower (h.depth_lo ht)

theorem refold_warm (hw : ¬ Frost A (x 3)) :
    K.g.Dom (1 : ℋ ℝ) (jac (refold D A D.p) (front D A σ D.p x)).det :=
  h.refold_lower (not_not.mp hw)

end Early

/-! # Global injectivity via stairs

Why not just apply an inverse function theorem? Two nearby chart inputs
have u coordinates differing by a power-small amount (indeed the
whole ribbon has power-small extent in `u`), but this need not be nearly as small as
the inverse of the available Hessian bound. We exploit the *column
structure*: even where the Jacobian changes fast along the segment,
its rows (in an adapted coframe) straighten to a common
lower-triangular pattern with diagonal bounded away from zero. This
lets us use scalar MVT, independently on each row!
-/

variable {y : ℋ (X 4)}

section
omit [Epoch]

/-- Matrix lower triangular in the limit w.r.t. a grading, with all
diagonal entries nonzero in the limit. -/
structure Stair (g : Fin 4 → ℕ) (M : ℋ (Mat 4)) : Prop where
  bd : ordinary.Dom M 1
  diag (i : Fin 4) : ordinary.Dom (1 : ℋ ℝ) (M i i)
  above (i j : Fin 4) (hne : i ≠ j) (hle : g i ≤ g j) : Cv (M i j) 0

variable {g : Fin 4 → ℕ} {M M' N N' : ℋ (Mat 4)}

theorem entry {W : Mat 4} (h : Cv M W) (i j : Fin 4) : Cv (M i j) (W i j) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j

namespace Stair

theorem nonzero (h : Stair g M) {W : Mat 4} (hw : Cv M W) : W.det ≠ 0 := by
  apply Mat.det_ne_of_ker
  intro x hx
  suffices ht : ∀ n i, g i = n → x i = 0 by ext i; exact ht _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi
    have : ∑ j, W i j * x j = 0 := congrFun hx i
    rw [Finset.sum_eq_single i] at this
    · exact (mul_eq_zero.mp this).resolve_left (cv_ne (entry hw i i) (h.diag i))
    · intro j _ he
      rcases lt_or_ge (g j) n with hl | hl
      · rw [ih _ hl j rfl, mul_zero]
      · rw [tendsto_nhds_unique (entry hw i j) (h.above i j he.symm (hi ▸ hl)), zero_mul]
    · simp

theorem det (h : Stair g M) : ordinary.Dom (1 : ℋ ℝ) M.det := by
  obtain ⟨W, hw⟩ := h.bd.exists_cv
  exact dom_ne (hw.post Mat.continuous_det.continuousAt) (h.nonzero hw)

theorem limit (h : Stair g M) {W : Mat 4} (hm : Cv M W) (hn : Cv N W) :
    Stair g N where
  bd := hn.dom
  diag i := dom_ne (entry hn i i) (cv_ne (entry hm i i) (h.diag i))
  above i j hne hle := by
    have he := tendsto_nhds_unique (entry hm i j) (h.above i j hne hle)
    exact he ▸ entry hn i j

theorem move (h : Stair g (M.mm N))
    (hm : ordinary.Dom M 1) (hn : ordinary.Dom N 1)
    (hm' : Fleck M' M) (hn' : Fleck N' N) :
    Stair g (M'.mm N') := by
  obtain ⟨U, hu⟩ := hm.exists_cv
  obtain ⟨V, hv⟩ := hn.exists_cv
  exact h.limit (hu.mm hv) ((hm'.cv_of hu).mm (hn'.cv_of hv))

/-- The triangular pattern allows choosing each row separately! -/
theorem rows {L : Fin 4 → ℋ (Mat 4)} (h : ∀ i, Stair g (L i)) :
    Stair g (fun i => L i i) where
  bd := Gauge.Dom.pi fun i => (h i).bd.clm (ContinuousLinearMap.proj i)
  diag i := (h i).diag i
  above i := (h i).above i

/-- The coframe and Jacobian were square factors; recover
nondegeneracy of the Jacobian. -/
theorem rhs (h : Stair g (M.mm N)) (hm : ordinary.Dom M 1) :
    ordinary.Dom (1 : ℋ ℝ) N.det := by
  have hb : ordinary.Dom M.det 1 := by simpa only [one_pow] using hm.det
  have hd := h.det
  simp only [Mat.det_mm] at hd
  dominance only [hb, hd]

theorem of_one (h : Ev (M = Mat.one 4)) : Stair g M := by
  have hh : Cv M (Mat.one 4) := (Fleck.of_eq h).cv_of cv_const
  exact {
    bd := hh.dom
    diag := fun i => dom_ne (entry hh i i) (by simp [Mat.one_apply])
    above := fun i j hij _ => by simpa [Mat.one_apply, hij] using entry hh i j
  }

end Stair

theorem bd_mv (hm : ordinary.Dom M 1) {s : ℋ ℝ} (hx : ordinary.Dom x s) :
    ordinary.Dom (M.mv x) s := by
  simpa only [one_mul] using! hm.mv hx

theorem Stair.recover (h : Stair g M) (hn : ordinary.Dom N 1)
    (he : Ev (M.mv x = N.mv y)) : ordinary.Dom x ‖y‖ := by
  have hy : ordinary.Dom y ‖y‖ := by dominance only
  refine (bd_mv (bd_inv h.bd h.det) (bd_mv hn hy)).congr ?_
  have hn : Ev (M.det ≠ 0) := by dominance only [h.det]
  evt [he, hn]
  rw [← he, Mat.inv_mv_mv hn]

/-- Componentwise scalar MVT after testing by a fixed coframe. -/
theorem mean_steps {f : X 4 → X 4} {x y : X 4}
    (hf : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z) (M : Mat 4) :
    ∃ z : Fin 4 → X 4, ∀ i : Fin 4, z i ∈ segment ℝ x y ∧
      (M.mm (jac f (z i))).mv (y - x) i = M.mv (f y - f x) i := by
  suffices ∀ i : Fin 4, ∃ z ∈ segment ℝ x y,
      (M.mm (jac f z)).mv (y - x) i = M.mv (f y - f x) i from Classical.skolem.mp this
  intro i
  let L : X 4 →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp M.clm
  obtain ⟨z, hz, he⟩ := domain_mvt (f := L ∘ f) (f' := fun z => L.comp (fderiv ℝ f z))
    (fun z hz => (L.hasFDerivAt.comp z (hf z hz).hasFDerivAt).hasFDerivWithinAt)
    (convex_segment ..) (left_mem_segment ..) (right_mem_segment ..)
  refine ⟨z, hz, ?_⟩
  rw [Mat.mm_mv, jac_mv]
  change L _ = L _
  rw [map_sub L (f y)]
  exact he.symm

/-- Inverse secant by straightened rows. -/
theorem stair_mvt {f : ℋ (X 4 → X 4)} (hm : ordinary.Dom M 1)
    (h : ∀ z : ℋ (X 4), Ev (z ∈ segment ℝ x y) →
      Ev (DifferentiableAt ℝ f z) ∧ Stair g (M.mm (jac f z))) :
    ordinary.Dom (y - x) ‖f y - f x‖ := by
  have hd : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z) :=
    Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => (h z hz).1
  have ht := hd.mono fun h => mean_steps h M
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp ht
  have hs (i : Fin 4) : Stair g (M.mm (jac f (z i))) :=
    (h _ (hz.mono fun a => (a i).1)).2
  refine (Stair.rows hs).recover hm ?_
  exact hz.mono fun a => funext fun i => (a i).2

theorem segment_fleck {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (X 4 → F)}
    (he : Fleck y x) (h : ∀ z : ℋ (X 4), OnWay x y z → ordinary.Drift 1 f z 1 1) :
    Fleck (f y) (f x) :=
  (Tiny.one he).move fun z hz => (h z hz).of_ordinary

/-- Uniformly conditioned in rows that move Lipschitz-continuously. -/
structure Route (g : Fin 4 → ℕ) (f : ℋ (X 4 → X 4))
    (M : ℋ (X 4 → Mat 4)) (x : ℋ (X 4)) : Prop where
  chart : ordinary.Drift 1 f x 1 1
  coframe : ordinary.Sym 1 M x 1 1
  stair : Stair g ((M x).mm (jac f x))

namespace Route

variable {f : ℋ (X 4 → X 4)} {m : ℋ (X 4 → Mat 4)}

/-- Lower bound on stretch for nearby inputs, using `stair_mvt`:
the coframe changes slowly along this route, so freezing at one
endpoint doesn't affect the pattern. -/
theorem secant (he : Fleck x y)
    (h : ∀ z : ℋ (X 4), OnWay x y z → Route g f m z) :
    ordinary.Dom (y - x) ‖f y - f x‖ := by
  refine stair_mvt (g := g) (h x (Ev.all (left_mem_segment ..))).coframe.val ?_
  intro z hz
  have hr := h z hz
  have hh : Fleck (m z) (m x) :=
    segment_fleck (he.seg hz) fun w hw => (h _ (OnWay.trans hz hw)).coframe.drift
  exact ⟨(hr.chart.uc 1 le_rfl).mono (fun a => a.differentiableAt (by decide)),
    hr.stair.move hr.coframe.val (jac_bd hr.chart) hh.symm (.refl _)⟩

/-- From axis out across the tube (our coframes freeze
exactly, the Jacobian will freeze via `Tiny.jac_move`). -/
theorem up (h : Route g f m (center x))
    (hf : ordinary.Drift 1 f x 1 1) (hm : ordinary.Sym 1 m x 1 1)
    (he : Ev (m x = m (center x))) (hj : Fleck (jac f x) (jac f (center x))) :
    Route g f m x where
  chart := hf
  coframe := hm
  stair := h.stair.move h.coframe.val (jac_bd h.chart) (Fleck.of_eq he) hj

end Route

/-- Also apply the argument with simpler hypotheses: one more
compact derivative, hence just need degeneracy excluded at one endpoint.
For refolding through compact times. -/
theorem calm_secant {f : ℋ (X 4 → X 4)} (he : Fleck x y)
    (hd : ordinary.Dom (1 : ℋ ℝ) (jac f x).det)
    (h : ∀ z : ℋ (X 4), OnWay x y z → ordinary.Drift 2 f z 1 1) :
    ordinary.Dom (y - x) ‖f y - f x‖ := by
  have hj := jac_bd ((h x (Ev.all (left_mem_segment ..))).lower (by decide))
  have hb := bd_inv hj hd
  have hs : Stair (fun _ => 0) ((jac f x).inv.mm (jac f x)) := by
    have : Ev ((jac f x).det ≠ 0) := by dominance only [hd]
    exact Stair.of_one (this.mono fun a => Mat.inv_mm_self a)
  refine stair_mvt (g := fun _ => 0) hb fun z hz =>
    ⟨((h z hz).uc 1 (by decide)).mono (fun a => a.differentiableAt (by decide)),
     hs.move hb hj (.refl _) ?_⟩
  exact (Tiny.one (he.seg hz)).jac_move fun _ hw => (h _ (OnWay.trans hz hw)).of_ordinary

end

omit [Epoch] in
theorem secant_cancel {a b : ℋ (X 4)} (h : ordinary.Dom (y - x) ‖b - a‖)
    (he : Ev (a = b)) : Ev (x = y) := by
  have hz : Ev (b - a = 0) := he.mono fun e => sub_eq_zero.mpr e.symm
  have : Ev (y - x = 0) := by dominance only [hz, h]
  exact this.mono fun e => (sub_eq_zero.mp e).symm

omit [Epoch] in
theorem Stair.exactly {g : Fin 4 → ℕ} {M : ℋ (Mat 4)} (d : ℋ (X 4))
    (hb : ordinary.Dom M 1)
    (hd : ∀ i, ordinary.Dom (1 : ℋ ℝ) (d i))
    (he : Ev (∀ i j, g i ≤ g j → M i j = if j = i then d i else 0)) :
    Stair g M where
  bd := hb
  diag i := by
    have : Ev (M i i = d i) := he.mono fun a => by simpa using a i i le_rfl
    dominance only [hd i, this]
  above i j hij hg :=
    (Fleck.of_eq (x := M i j) (y := 0)
      (he.mono fun a => by rw [a i j hg, ite_eq_right hij.symm])).cv_of cv_const

/-! ## Stair on the early sheet

Grade: time and `u`, then transverse. Test in comoving coordinates
with time, momentum, transverse coordinates. Exact triangular
pattern on axis (`lock_slot`) from contact and the strut. -/

def lock (n : X 4) : Mat 4 :=
  ixt n (fun i => Pi.single i.succ.succ 1) (Pi.single 0 1)

def latchKey (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) : ℋ (X 4 → Mat 4) :=
  fun y => lock (primary D A σ D.p y)

namespace Early

def grade : Fin 4 → ℕ := ixt 0 (fun _ => 1) 0
def dial : X 4 := ixt (-1) (fun _ => 1) 1

omit [Epoch] in
theorem lock_slot {L : Launch} {σ : Seed} {x m : X 4}
    (hd : DifferentiableAt ℝ (sheet L σ) x)
    (hc : ∀ j, m ⬝ᵥ pd j (sheet L σ) x = if j = 0 then -1 else 0)
    (i j : Fin 4) (hg : grade i ≤ grade j) :
    (lock m).mm (jac (sheet L σ) x) i j = if j = i then dial i else 0 := by
  change lock _ i ⬝ᵥ pd j (sheet L σ) x = _
  cases i using tx_cases with
  | zero => exact hc j
  | tx i =>
    have : ∃ k : Fin 2, j = tx k := by
      cases j using tx_cases with
      | zero => simp [grade, ixt_tx, ixt_zero] at hg
      | tx k => exact ⟨k, rfl⟩
      | last => simp [grade, ixt_tx, ixt_last] at hg
    rcases this with ⟨k, rfl⟩
    rw [lock, ixt_tx, dial, ixt_tx, single_dotProduct, one_mul, strut_column hd, strut_apply,
      X.cons_succ, X.cons_succ, axis_pi, Pi.single_apply]
    simp [tx_inj, eq_comm]
  | last =>
    rw [lock, ixt_last, dial, ixt_last, single_dotProduct, one_mul,
      time_column hd (Eventually.of_forall fun z => sheet_clock ..)]
    simp [eq_comm]

variable [Ladder] [Steering]

theorem lock_sym (h : Early D A σ x) :
    ordinary.Sym 1 (latchKey D A σ) x 1 1 := by
  let c : (Fin 2 → X 4) × X 4 := (fun i => Pi.single i.succ.succ 1, Pi.single 0 1)
  exact (h.primary_sym.prodMk (.const (.const c))).clm (ixtCLM (X 4))

theorem axis_route (h : Early D A σ (ax u t)) :
    Route grade (front D A σ D.p) (latchKey D A σ) (ax u t) where
  chart := h.fast.wind
  coframe := h.lock_sym
  stair := by
    refine Stair.exactly dial ?_ ?_ ?_
    · simpa only [one_mul] using! h.lock_sym.val.mm (jac_bd h.fast.wind)
    · intro i
      cases i using tx_cases <;> simp only [dial, ixt_zero, ixt_tx, ixt_last] <;> dominance only
    · evt [h.diff, h.contact] with hd hc
      exact lock_slot hd hc.self_of_nhds

theorem route (h : Early D A σ x) :
    Route grade (front D A σ D.p) (latchKey D A σ) x :=
  h.axis.axis_route.up h.fast.wind h.lock_sym (Ev.all rfl)
    (h.tiny.jac_move fun _ hy =>
      (h.across hy).fast.base.drift.lower (show (2 : ℕ∞) ≤ 120 by decide))

theorem det (h : Early D A σ x) :
    ordinary.Dom (1 : ℋ ℝ) (jac (front D A σ D.p) x).det :=
  h.route.stair.rhs h.lock_sym.val

theorem secant (h : Early D A σ x) (h' : Early D A σ y) (he : Fleck x y) :
    ordinary.Dom (y - x) ‖front D A σ D.p y - front D A σ D.p x‖ :=
  Route.secant he fun _ hz => (h.along h' (he.coord 3) hz).route

/-- Through compact times the lower stretch bound renormalizes
to master coordinates. -/
theorem folded_secant (h : Early D A σ x) (h' : Early D A σ y) (he : Fleck x y)
    (ht : ordinary.Dom (x 3) 1) :
    ordinary.Dom (y - x) ‖emb D A σ D.p y - emb D A σ D.p x‖ := by
  have hf : Fleck (front D A σ D.p y) (front D A σ D.p x) :=
    segment_fleck he.symm fun _ hz => (h.along h' (he.coord 3) hz).fast.wind
  have hd := calm_secant hf.symm (h.refold_bd ht)
    (fun z hz => (h.eligible.tailGear h.room.reach h.sample.early
      ((hf.symm.seg hz).trans h.gear_halo)).map.1.lower (show (2 : ℕ∞) ≤ 214 by decide))
  have hr : Ev (emb D A σ D.p y - emb D A σ D.p x =
      refold D A D.p (front D A σ D.p y) - refold D A D.p (front D A σ D.p x)) := by
    evt [h'.shape, h.shape] with hy hx
    rw [hy, hx]
  dominance only [hr, hd, h.secant h' he]

theorem unmap (h : Early D A σ x) :
    Ev (A.unmap (D.L D.p) (emb D A σ D.p x) = front D A σ D.p x) :=
  h.trace_chart.mono fun h => h.self_of_nhds.2

theorem injective (h : Early D A σ x) (h' : Early D A σ y)
    (he : Ev (emb D A σ D.p x = emb D A σ D.p y)) : Ev (x = y) := by
  have ht : Ev (x 3 = y 3) := by
    evt [he, h.clock, h'.clock] with he hx hy
    rw [← hx, ← hy, he]
  apply secant_cancel (h.secant h' (h.fleck h'.toLook (Fleck.of_eq ht)))
  evt [h.unmap, h'.unmap, he] with hx hy he
  rw [← hx, ← hy, he]

end Early

/-! ## Stair on the macro arc

Grade: `u` before transverse before ruling parameter.
Test with momentum, bilinear pairing with spindle vectors, mixed clock,
all evaluated at the ruling sample. See `index` for this coframe at an
arbitrary ruling input. Exact triangular pattern on axis
(`Tide.macro_chart`) from contact and the cross pairing. -/

def drawer (n : X 4) (g : Mat 4) (e : Mat 4 2) (τ : X 4) : Mat 4 :=
  ixt n (fun i => g.tp.mv (e.tp i)) τ

def index (L : Launch) (s : ℝ) (w : Wind) :=
  drawer (L.N s w) (backdrop L s w) (spindle L s w) (L.T (L.E s w))

omit [Epoch] in
theorem drawer_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : X 4 × Mat 4 × Mat 4 2 × X 4 =>
      drawer z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold drawer Mat.mv Mat.tp
  apply contDiff_ixt <;> fun_prop

namespace Tide

variable {L : Launch} {s : Ribbon.Span} {W₀ : Seed} {a b : ℝ}

omit [Epoch] in
theorem macro_chart (h : Tide L s W₀ a b) :
    let Emb := Rig.embedding L s W₀
    let S := W₀.slide s a b
    let W := W₀.label a
    DifferentiableAt ℝ Emb (ax a b) → High L S W →
    ∀ i j : Fin 4, i ≤ j →
      (index L S W).mm (jac Emb (ax a b)) i j =
      if j = i then ixt (-1) (pivot L S W) (deriv (W₀.slide s a) b) i else 0 := by
  intro Emb S W hd hg
  have slot (i : Fin 2) (j : Fin 4) :
      (index L S W).mm (jac Emb (ax a b)) (tx i) j =
        (backdrop L S W).bil ((spindle L S W).tp i) (pd j Emb (ax a b)) := by
    change index L S W (tx i) ⬝ᵥ pd j Emb (ax a b) = _
    rw [index, drawer, ixt_tx, dotProduct_comm, Mat.dot_tp_mv, Mat.bil_eq_dot]
  intro i j he
  cases i using tx_cases with
  | zero => exact h.contact hd j
  | tx i =>
    rw [slot, ixt_tx]
    cases j using tx_cases with
    | zero => exact ((tx_ne_zero i) (Fin.le_zero_iff.mp he)).elim
    | tx j =>
      have hj : i ≤ j := Nat.le_of_succ_le_succ he
      rw [h.slot hd, hg.cross _ i j hj]
      simp [tx_inj, eq_comm]
    | last =>
      rw [h.velocity hd, Mat.bil_smul_right, (metric hg.runs).symm.bil,
        Deck.contact hg.runs, hg.spindle_frame.normal, mul_zero, smul_zero,
        ite_eq_right (Ne.symm (tx_ne_last _))]
  | last =>
    have he' : j = 3 := by omega
    subst j
    have := h.clock hd
    rw [h.base] at this; exact this

end Tide

theorem Sun.index_solid [Ladder] [Steering] {w : ℋ Wind} (h : Sun D A t w) :
    (raw D A t w).Solid (fun q => uncurry (index (D.plot A q))) 1 := by
  have hc : (raw D A t w).Solid (fun q y => (D.plot A q).T ((D.plot A q).E y.1 y.2)) 1 :=
    h.E.path.next (h.toReady.field (h.gear.clock.high [] (by simp)) h.gear.clock.low).down
  exact (h.N.pair (h.g.pair (h.spindle_solid.pair hc))).post _ drawer_smooth

namespace Late

def coframe (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) : ℋ (X 4 → Mat 4) :=
  fun y => uncurry (index (boat D A)) (tag A σ D.p y)

variable [Ladder] [Steering]

theorem coframe_sym (h : Late D A σ x) :
    ordinary.Sym 1 (coframe D A σ) x 1 1 :=
  (h.tag_path.read h.sample.index_solid h.pay
    (show (120 : ℕ∞) ≤ 190 by decide) (show (1 : ℕ∞) ≤ 3 by decide)).compact

theorem axis_route (h : Late D A σ (ax u t)) :
    Route Fin.val (emb D A σ D.p) (coframe D A σ) (ax u t) where
  chart := h.air.wind
  coframe := h.coframe_sym
  stair := by
    refine Stair.exactly (ixt (-1)
      (pivot (boat D A) (slideAt D A σ (ax u t)) (labelAt D σ (ax u t)))
      (deriv ((σ D.p).slide A.c.s u) t)) ?_ ?_ ?_
    · simpa only [one_mul] using! h.coframe_sym.val.mm (jac_bd h.air.wind)
    · intro i
      cases i using tx_cases with
      | zero => simp only [ixt_zero]; dominance only
      | tx i => simp only [ixt_tx]; exact h.sample.pivot_lower i
      | last => exact h.tick_ok.2
    · evt [h.tide, h.diff, h.sample.flag] with ht hd hf
      exact ht.self_of_nhds.macro_chart hd hf.self_of_nhds

theorem route (h : Late D A σ x) :
    Route Fin.val (emb D A σ D.p) (coframe D A σ) x :=
  h.axis.axis_route.up h.air.wind h.coframe_sym (Ev.all rfl)
    (h.tiny.jac_move fun _ hy => (h.across hy).drift)

theorem det (h : Late D A σ x) :
    ordinary.Dom (1 : ℋ ℝ) (jac (emb D A σ D.p) x).det :=
  h.route.stair.rhs h.coframe_sym.val

theorem secant (h : Late D A σ x) (h' : Late D A σ y) (he : Fleck x y) :
    ordinary.Dom (y - x) ‖emb D A σ D.p y - emb D A σ D.p x‖ :=
  Route.secant he fun _ hz => (h.along h' (he.coord 3) hz).route

end Late

/-! ## Global chart

The key step is `Look.secant`: image points agreeing to powers
in master, bounded clock ⇒ stretch lower bound on the secant.
Use proximity to the nominal rail and no loops to force the clocks,
hence also the inputs, to be power close; apply stairs.

Exact injectivity then follows even at escaping times
(reduce to `Early.injective` then, where we could unfold). -/

/-- No loops on compact macro arcs of a nominal fan. -/
def NoLoop (A : ℋ Rail) : Prop :=
  ∀ t s : ℋ ℝ, Rail.At A t → Rail.At A s →
    ordinary.Dom t 1 → ordinary.Dom s 1 →
    Fleck (A.line t) (A.line s) → Fleck t s

namespace Look

variable [Ladder] [Steering]

theorem stamp (h : Look D A σ x) :
    ∃ t : ℋ ℝ, Rail.At A t ∧ Fleck (x 3) t ∧
      Fleck (emb D A σ D.p x + A.c.offset) (A.line t) := by
  obtain ⟨t, ht, he⟩ := h.berth.reach
  exact ⟨t, ht, he, (h.halo.add (.refl _)).trans (h.pilot.halo ht he)⟩

theorem finite (h : Look D A σ x) (h' : Look D A σ y)
    (ht : ordinary.Dom (x 3) 1)
    (he : Fleck (emb D A σ D.p x) (emb D A σ D.p y)) :
    ordinary.Dom (y 3) 1 := by
  have hx : ordinary.Dom (emb D A σ D.p x 0) 1 := by dominance only [ht, h.time_bd]
  dominance only [(he.symm.coord 0).bounded hx, h'.time_bd]

theorem secant (h : Look D A σ x) (h' : Look D A σ y)
    (hn : NoLoop A) (ht : ordinary.Dom (x 3) 1)
    (he : Fleck (emb D A σ D.p x) (emb D A σ D.p y)) :
    ordinary.Dom (y - x) ‖emb D A σ D.p y - emb D A σ D.p x‖ := by
  have hf : Fleck x y := by
    obtain ⟨a, ha, hxa, hea⟩ := h.stamp
    obtain ⟨b, hb, hyb, heb⟩ := h'.stamp
    have hl := hea.symm.trans ((he.add (.refl _)).trans heb)
    have hd := hn a b ha hb (hxa.symm.bounded ht)
      (hyb.symm.bounded (h.finite h' ht he)) hl
    exact h.fleck h' (hxa.trans (hd.trans hyb.symm))
  rcases h.fellow h' hf with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ha.folded_secant hb hf ht
  · exact ha.secant hb hf

theorem injective (h : Look D A σ x) (h' : Look D A σ y)
    (hn : NoLoop A) (he : Ev (emb D A σ D.p x = emb D A σ D.p y)) :
    Ev (x = y) := by
  by_cases ht : ordinary.Dom (x 3) 1
  · exact secant_cancel (h.secant h' hn ht (Fleck.of_eq he)) he
  · exact (h.region.resolve_right fun ha => ht ha.time_bd).injective
      (h'.region.resolve_right fun hb =>
        ht (h'.finite h hb.time_bd (Fleck.of_eq he).symm)) he

end Look

theorem Early.factored [Ladder] [Steering] (h : Early D A σ x) :
    Ev ((jac (emb D A σ D.p) x).det =
      (jac (refold D A D.p) (front D A σ D.p x)).det * (jac (front D A σ D.p) x).det) :=
  h.jac_eq.mono fun a => by rw [a.self_of_nhds, Mat.det_mm]

namespace Look

variable [Ladder] [Steering] (h : Look D A σ x)
include h

/-- Compact lower bound at bounded times. -/
theorem compact_det (ht : ordinary.Dom (x 3) 1) :
    ordinary.Dom (1 : ℋ ℝ) (jac (emb D A σ D.p) x).det := by
  rcases h.region with he | hl
  · dominance only [he.factored, he.refold_bd ht, he.det]
  · exact hl.det

/-- Lower bound up to subpowers throughout warm region. -/
theorem warm_det (hw : ¬ Frost A (x 3)) :
    K.g.Dom (1 : ℋ ℝ) (jac (emb D A σ D.p) x).det := by
  rcases h.region with he | hl
  · dominance only [he.factored, he.refold_warm hw, he.det]
  · exact hl.det.of_ordinary

/-- Nonvanishing throughout the construction. -/
theorem regular : Ev ((jac (emb D A σ D.p) x).det ≠ 0) := by
  rcases h.region with he | hl
  · have : Ev ((jac (front D A σ D.p) x).det ≠ 0) := by dominance only [he.det]
    evt [this, he.factored, he.chart] with hd ha hc
    rw [ha]
    exact mul_ne_zero hc.det hd
  · dominance only [hl.det]

end Look

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck
