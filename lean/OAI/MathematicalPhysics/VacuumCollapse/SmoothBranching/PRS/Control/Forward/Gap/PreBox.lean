module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap.Bell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Plate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Adj

/-!
# At the listening boxes

## Sweeping to regular collars

We prepare the application of `Shard.pre_box` in three steps.

1. Get constants for the shadow geometry and raw chamber operator,
   uniformly in the packet. It suffices to seek constants on the
   fundamental packets: use time translation.
2. Apply transfer. Since the shadow data are standard at level one,
   so is the cost by which we multiply the given bounds on the
   solution and forcing (also the threshold of closeness required of
   the coefficients).
3. Sync the actual box with its shadow by comparing the affine zooms.

In addition, we prepare a cutoff rising early on these collars,
for use in chopping the field before listening to it.

## The radar chart

The second part of this file (`Carton`) feeds local geometry and
coefficient bounds to `Alcove`. We check that the operator
pulled back to radar coordinates is close to the flat wave
operator, with conormal derivatives to every ordinary order.
The tiny width compared with the raw lower-order coefficients
is used here.

## Testing a box

Finally we bundle hypotheses as `Concert` and verify the box
gap using the listening theorem (`Alcove`).

See PRS III.H.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

section
namespace Pre

open Ultra EAlg WJ _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "Sys" => LC SymIx ℝ

/-! ## Uniform cost -/

section

def SweepCost (W : Way) (i : UnitID) (p₀ : X → Sys) (j : ℕ) (C ε : ℝ) : Prop :=
  let Ω := W.boxPath i
  ∀ (p : X → Sys) (u : X → Ten ℝ) (M : ℝ), 0 ≤ M →
    ContDiffOn ℝ ∞ p Ω →
    (∀ x ∈ Ω, jnorm (Shard.preLoss j) (p - p₀) x ≤ ε) →
    ContDiffOn ℝ ∞ u Ω →
    (∀ x ∈ Ω ∩ Way.boxExit, u x = 0) →
    (∀ x ∈ Ω, ‖u x‖ ≤ M) →
    (∀ x ∈ Ω, jnorm (Shard.preLoss j) (Shard.act p u) x ≤ M) →
    ∀ x ∈ W.boxEdge i, jnorm j u x ≤ C * M

variable {W : Way} {i : UnitID} {p₀ : X → Sys} {j : ℕ} {C ε : ℝ}

lemma SweepCost.mono (h : SweepCost W i p₀ j C ε) {C' ε'} (hc : C ≤ C') (he : ε' ≤ ε) :
    SweepCost W i p₀ j C' ε' := fun p u M hm hp hn hu hz hb hf x hx =>
  (h p u M hm hp (fun y hy => (hn y hy).trans he) hu hz hb hf x hx).trans
    (mul_le_mul_of_nonneg_right hc hm)

variable (s : W.Sound)
include s

def slide (W : Way) (z : ℤ) : X := tx (Cyl.shift (z * W.ticks)) 0

lemma zoom_shift (hi : W.has i) (z : ℤ) (x : X) :
    W.zoom (i.shift (z * W.ticks)) (x + slide W z) = W.zoom i x := by
  have e : W.event (i.shift (z * W.ticks)) = W.event i + slide W z := by
    rw [Way.event, s.node_echo hi]
    rfl
  simp only [Way.zoom, Way.ζ, Way.basis, e, s.w_echo hi, slide, s.met_shift, UnitID.shift_origin,
    add_sub_add_right_eq_sub]

lemma shift_path (z : ℤ) {x : X} (hx : x ∈ W.boxPath i) :
    x + slide W z ∈ W.boxPath (i.shift (z * W.ticks)) := by
  refine ⟨?_, ?_, fun j hj b => ?_⟩
  · simpa [slide, sp_add] using hx.1
  · convert hx.2.1 using 1
    simp [UnitID.age, slide, Cyl.shift, add_mul]
  · let l := j.shift (-z * W.ticks)
    have hl : W.has l := (s.has_echo ..).mpr hj
    have el : j = l.shift (z * W.ticks) := by simp [l, ← UnitID.shift_add]
    rw [el, zoom_shift s hl]
    exact hx.2.2 l hl b

lemma SweepCost.shift (h : SweepCost W i p₀ j C ε) (hi : W.has i) (z : ℤ)
    (periodic : Function.Periodic p₀ (slide W z)) :
    SweepCost W (i.shift (z * W.ticks)) p₀ j C ε := by
  intro p u M hm hp hn hu hz hb hf
  let d := slide W z
  have shift : MapsTo (· + d) (W.boxPath i) (W.boxPath (i.shift (z * W.ticks))) :=
    fun _ => shift_path s z
  have H := h (fun x => p (x + d)) (fun x => u (x + d)) M hm
    (hp.comp (contDiffOn_id.add contDiffOn_const) shift) (fun x hx => by
      rw [show (fun y => p (y + d)) - p₀ = fun y => (p - p₀) (y + d) from
        funext fun y => by rw [Pi.sub_apply, Pi.sub_apply, periodic y],
        jnorm_comp_add_right]
      exact hn _ (shift hx))
    (hu.comp (contDiffOn_id.add contDiffOn_const) shift)
    (fun x hx => hz _ ⟨shift hx.1, by simpa [Way.boxExit, d, slide, sp_add] using hx.2⟩)
    (fun _ hx => hb _ (shift hx)) (fun x hx => by
      rw [funext (Shard.act_translate p u d), jnorm_comp_add_right]
      exact hf _ (shift hx))
  rintro _ ⟨y, hy, rfl⟩
  have g := H _ ⟨y, hy, rfl⟩
  have e : W.blow i y + d = W.blow (i.shift (z * W.ticks)) y :=
    calc _ = _ := (s.blow_zoom ((s.has_echo ..).mpr hi) _).symm
         _ = _ := by rw [zoom_shift s hi, s.zoom_blow hi]
  rwa [jnorm_comp_add_right, e] at g

end

section

open Boiler

/-- Remove the potential term. -/
def trim : Sys →L[ℝ] Sys :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (p.1, p.2.1, 0)
      map_add' := fun _ _ => Prod.ext rfl (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun a _ => Prod.ext rfl (Prod.ext rfl (smul_zero a).symm) }

def ref (b : Bool) (g : Cyl.Fabric) (d : Render.VField) := trim ∘ Pof b g d

variable {W : Way} (s : W.Safe) {b : Bool}

lemma decoded (h : W.Sound) {x : X} (hx : rad (sp x) ≤ 0.1385) :
    Reduced.decode (torU b W.g x) = W.met b x := by
  rw [(torU_near _ _ hx).self_of_nhds]
  exact Reduced.decode_encode_sliced (h.sliced b (hx.trans (by norm_num)))

variable {d : Render.VField} {j : ℕ}
  (pan : Boiler.Pan (Shard.preLoss j) W.ticks b W.g d)
include s pan

omit s in
lemma periodic (z : ℤ) : Function.Periodic (ref b W.g d) (slide W z) := by
  intro x
  have h := congrFun (pan.pde.time.zsmul z (x 0)) (sp x)
  change Pof _ _ _ (tx _ _) = Pof _ _ _ (tx _ _) at h
  rw [tx_sp, ← add_zero (sp x), tx_add, tx_sp] at h
  exact congrArg trim (by simpa [slide, Cyl.shift, mul_assoc] using h)

lemma single [Shard.PreAPI] {i} (hi : W.has i) (hb : b = i.origin) :
    ∃ C > 0, ∃ ε > 0, SweepCost W i (ref b W.g d) j C ε := by
  subst b
  have slice x (hx : x ∈ W.boxPath i) :=
    s.sliced i.origin (hx.1.le.trans (by norm_num))
  have dec x (hx : x ∈ W.boxPath i) :=
    decoded (b := i.origin) s.toSound (hx.1.le.trans (by norm_num))
  obtain ⟨C, hc, ε, he, h⟩ := Shard.pre_box j (s.boxPath_open hi) Way.open_boxExit
    (W.boxEdge_compact i) (fun x hx => by
      have nh : ∀ᶠ y in 𝓝 x, y ∈ W.boxPath i := (s.boxPath_open hi).mem_nhds hx
      refine ⟨(Reduced.decode_cd ((pan.u.cd.of_le ?_).contDiffAt)).congr_of_eventuallyEq
        (nh.mono fun y hy => (dec y hy).symm), nh.mono slice⟩
      exact le_add_self)
    (trim.contDiff.comp pan.pde.cd).contDiffOn (fun x hx => by
      refine ⟨_, inv_pos.mpr (neg_pos.mpr (slice x hx).inv_neg), ?_⟩
      change Reduced.psym (torU i.origin W.g x) = _
      rw [Reduced.psym_decode, dec x hx]) (s.sweep hi)
  exact ⟨C, hc, ε, he, fun p u M _ => h p u M⟩

def Uniform (W : Way) (b : Bool) (d : Render.VField) (j : ℕ) (C ε : ℝ) : Prop :=
  ∀ i, W.has i → b = i.origin → SweepCost W i (ref b W.g d) j C ε

lemma uniform [Shard.PreAPI] : ∃ C > 0, ∃ ε > 0, Uniform W b d j C ε := by
  have each (a : Set UnitID) (ha : a.Finite) (h : ∀ i ∈ a, W.has i ∧ b = i.origin) :
      ∃ C > 0, ∃ ε > 0, ∀ i ∈ a, SweepCost W i (ref b W.g d) j C ε := by
    induction a, ha using Set.Finite.induction_on with
    | empty => exact ⟨1, one_pos, 1, one_pos, fun _ hx => hx.elim⟩
    | @insert i a _ _ ih =>
      rw [forall_mem_insert] at h
      obtain ⟨C, hc, ε, he, h₁⟩ := single s pan h.1.1 h.1.2
      obtain ⟨D, _, δ, hd, h₂⟩ := ih h.2
      exact ⟨max C D, hc.trans_le (le_max_left ..), min ε δ, lt_min he hd,
        forall_mem_insert.mpr ⟨h₁.mono (le_max_left ..) (min_le_left ..),
          fun l hl => (h₂ l hl).mono (le_max_right ..) (min_le_right ..)⟩⟩
  obtain ⟨C, hc, ε, he, h⟩ := each _ (s.finite.sep (fun i => b = i.origin))
    (fun _ hi => ⟨hi.1.1, hi.2⟩)
  refine ⟨C, hc, ε, he, fun i hi hb => ?_⟩
  have hi' : W.has (i.reduce W.ticks) := by
    rwa [← s.has_echo _ (i.epoch W.ticks), i.shift_reduce]
  rw [← i.shift_reduce W.ticks]
  exact (h _ ⟨⟨hi', i.reduce_home (by linarith only [s.ticks_two])⟩, hb⟩).shift
    s.toSound hi' _ (periodic pan _)

end

/-! ## Hyper setting -/

local notation "tier" => Budget.level 1

/-- Data common to both geometry and the wave estimate. -/
structure Built (w : Theater) (W : Hy Way) : Prop extends Theater.ShadowData w W where
  ok : w.desk.RawOK
  pantry : Boiler.Pantry w.desk
  rig : Way.Rig w.site.way w.site.K w.site.H

lemma event_dist {w : Theater} (rig : Way.Rig w.site.way w.site.K w.site.H)
    {i : Hy UnitID} (hi : Ev (w.site.way.has i))
    {x : Hy X} (hx : ‖w.site.way.zoom i x‖ ≲[tier] 1) :
    ‖x - w.site.way.event i‖ ≲[tier] 1 := by
  refine Budget.Bound.trans (.of_ev_eq ?_) ((rig.fare hi).blow hx).jet.val
  filter_upwards [hi, rig.good] with _ hi G
  rw [G.blow_zoom hi]

namespace Built

variable {w : Theater} {W : Hy Way} (g : Built w W)
include g

lemma clearing [Shard.PreAPI] (b : Bool) (j : ℕ) :
    ∃ C ε : Hy ℝ, Std 1 C ∧ Std 1 ε ∧
      Ev (0 < ε ∧ Uniform W b w.desk.dRaw j C ε) := by
  obtain ⟨z, hs, hz⟩ := (g.std.map₂ g.ok.dRaw_std (fun W d (z : ℝ × ℝ) =>
    0 < z.2 ∧ Uniform W b d j z.1 z.2)).ev_exists.mp (by
      filter_upwards [g.safe, g.pantry.raw.pan b (Shard.preLoss j), g.raw, g.ticks]
        with _ s pan er et
      obtain ⟨C, -, ε, he, h⟩ := uniform (j := j) s (d := w.desk.dRaw) (b := b)
        (by rw [er, et]; exact pan)
      exact ⟨(C, ε), he, h⟩)
  exact ⟨z.1, z.2, hs.map Prod.fst, hs.map Prod.snd, hz⟩

variable {b : Bool} {j : ℕ} {p : Hy (X → Sys)} {x : Hy X}

lemma cleared (hp : Ev (ContDiffAt ℝ ∞ p x))
    (h : jnorm j (p - ref b w.site.g w.site.T) x ≺[tier] 1) :
    jnorm j (p - ref b W.g w.desk.dRaw) x ≺[tier] 1 := by
  have hz := (g.pantry.base_near.pde b).jets j x
  refine Budget.Bound.trans_strict (.of_le (.of_forall (jnorm_nonneg ..)) ?_) (h.add
    (((Budget.Bound.const ‖trim‖).mul_left .rfl).trans_strict hz))
  filter_upwards [g.raw, hp, g.pantry.base.pan b j, g.pantry.raw.pan b j] with _ er hp h₁ h₂
  rw [er]
  have c₁ := h₁.pde.cd.contDiffAt (x := x)
  have c₂ := h₂.pde.cd.contDiffAt (x := x)
  have c := (hp.of_le (WithTop.coe_le_coe.mpr le_top)).sub (trim.contDiff.contDiffAt.comp x c₁)
  have e : p - ref b w.anchor.raw w.desk.dRaw =
      (p - ref b w.desk.base w.desk.d) +
        trim ∘ (Boiler.Pof b w.desk.base w.desk.d - Boiler.Pof b w.desk.raw w.desk.dRaw) := by
    funext y
    simp only [ref, Function.comp_apply, Pi.sub_apply, Pi.add_apply, map_sub, sub_add_sub_cancel]
    rfl
  rw [e]
  exact (jnorm_add c (trim.contDiff.contDiffAt.comp x (c₁.sub c₂))).trans
    (add_le_add le_rfl (jnorm_clm_comp trim (c₁.sub c₂)))

/-- Edge estimate. `p` is close to the reference for the actual,
not shadow, geometry. -/
lemma edge [Shard.PreAPI] {β : Budget} {i : Hy UnitID} {u : Hy (X → Ten ℝ)} {M : Hy ℝ}
    (le : tier ≤ β) (hi : Ev (W.has i)) (hb : Ev (b = i.origin))
    (hu : Ev (ContDiff ℝ ∞ u))
    (hz : Ev (∀ y ∈ Way.boxExit, u y = 0))
    (pay : ∀ y : Hy X, Ev (y ∈ W.boxPath i) →
      Ev (ContDiffAt ℝ ∞ p y) ∧ ‖u y‖ ≲[β] M ∧
      (∀ j : ℕ, jnorm j (p - ref b w.site.g w.site.T) y ≺[tier] 1) ∧
      (∀ j : ℕ, jnorm j (Shard.act p u) y ≲[β] M))
    (hx : Ev (x ∈ W.boxEdge i)) :
    SmoothJetAt β M u x := by
  refine ⟨fun j => ⟨hu.mono (fun h => h.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), ?_⟩,
    fun _ => hu.mono fun h => h.contDiffAt⟩
  obtain ⟨C, ε, cs, es, s⟩ := g.clearing b j
  have close : Ev (∀ y ∈ W.boxPath i, ContDiffAt ℝ ∞ p y ∧
      jnorm (Shard.preLoss j) (p - ref b W.g w.desk.dRaw) y ≤ ε) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨cp, -, near, -⟩ := pay y hy
    have h := Budget.infinitesimal_level_iff.mp
      (g.cleared cp (near (Shard.preLoss j))) ε es s.left
    exact cp.and (h.mono fun r => (le_abs_self _).trans r.le)
  obtain ⟨D, dc, dp, dh⟩ := β.uniform (· ∈ W.boxPath i)
    (fun y => max ‖u y‖ (jnorm (Shard.preLoss j) (Shard.act p u) y)) (fun _ => M)
    fun y hy => (pay y hy).2.1.max ((pay y hy).2.2.2 _)
  refine Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_)
    ((cs.level_bound.mono le).mul_left ((β.bound_one.mpr dc).mul_left (.abs .rfl)))
  filter_upwards [hi, hb, hu, hz, s, close, dp, dh, hx] with _ hi hb hu hz s close dp dh hx
  exact s.2 i hi hb p u _ (mul_nonneg dp.le (abs_nonneg _))
    (fun y hy => (close y hy).1.contDiffWithinAt) (fun y hy => (close y hy).2)
    hu.contDiffOn (fun y hy => hz y hy.2)
    (fun y hy => (max_le_iff.mp ((le_abs_self _).trans (dh y hy))).1)
    (fun y hy => (max_le_iff.mp ((le_abs_self _).trans (dh y hy))).2) x hx

/-! ## Nearby geometry -/

open Boiler
variable {i : Hy UnitID}

lemma has_actual (hi : Ev (W.has i)) : Ev (w.site.way.has i) := by
  filter_upwards [hi, g.has] with _ hi h using h ▸ hi

lemma has_shadow (hi : Ev (w.site.way.has i)) : Ev (W.has i) := by
  filter_upwards [hi, g.has] with _ hi h using h.symm ▸ hi

lemma event (hi : Ev (W.has i)) :
    ‖W.event i - w.site.way.event i‖ ≺[tier] 1 := by
  refine Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) ?_) (g.node i hi)
  filter_upwards with _
  rw [← dist_eq_norm, Prod.dist_eq]
  exact le_max_left ..

lemma codes {y : Hy X} (h : ‖x - y‖ ≺[tier] 1) :
    ‖torU b W.g x - torU b w.site.g y‖ ≺[tier] 1 := by
  have h₁ : ‖torU b W.g x - torU b w.site.g x‖ ≺[tier] 1 := by
    refine Budget.Bound.trans_strict (.of_ev_eq ?_) ((g.pantry.base_near.u b).jets 0 x)
    filter_upwards [g.raw] with _ er
    rw [er, jnorm_zero, norm_sub_rev]
    rfl
  refine h₁.norm_gap_trans ?_
  obtain ⟨C, hc, -, bound⟩ := (tier).uniform (fun _ => True)
    (jnorm 1 (torU b w.site.g)) (fun _ => 1) fun x _ => (g.pantry.base.u b).jets 1 x
  refine Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) ?_)
    ((((tier).bound_one.mpr hc).mul_left .rfl).trans_strict h)
  filter_upwards [(g.pantry.base.u b).clear 1, bound] with _ cu cb
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ => cu.cd.contDiffAt.differentiableAt (by decide))
    (fun x _ => le_trans (fderiv_le_jnorm le_rfl) ?_) (mem_univ _) (mem_univ _)
  simpa only [abs_one, mul_one] using (le_abs_self _).trans (cb x trivial)

lemma metrics {y : Hy X}
    (hx : Ev (rad (sp x) ≤ 0.1385)) (hy : Ev (rad (sp y) ≤ 0.1385))
    (h : ‖x - y‖ ≺[tier] 1) :
    ∃ G : Hy (Mat 4 4), Ev (Sliced G) ∧ NearStd 1 G (W.met b x) ∧
      NearStd 1 G (w.site.way.met b y) := by
  obtain ⟨s, hs, cs⟩ := g.rig.cabinet
  obtain ⟨G, hg, Gy⟩ := NearStd.of_compact hs cs.left (x := w.site.way.met b y)
    (filter_all _ => (¡cs).2.2 b y ((¡hy).trans (by norm_num)))
  have sl : Ev (Sliced G) := filter_all _ => (¡cs).2.1 ¡hg
  refine ⟨G, sl, ?_, Gy⟩
  have cont : Ev (ContinuousAt Reduced.encode G) := sl.mono fun hg =>
    (Reduced.encode_cd (n := 0) contDiffAt_id (Reduced.sliced_entry hg).ne').continuousAt
  have cy : NearStd 1 (Reduced.encode G) (torU b w.site.g y) :=
    (Gy.map (.const _) cont).congr
      (hy.mono fun hy => (torU_near b w.site.g hy).self_of_nhds.symm)
  have cx := cy.of_close (y := torU b W.g x) (by simpa only [dist_eq_norm] using g.codes (b := b) h)
  refine (NearStd.iff_dist Gy.std).mpr ?_
  have cd : Continuous Reduced.decode :=
    continuous_iff_continuousAt.mpr fun _ => (Reduced.decode_cd (n := 0) contDiffAt_id).continuousAt
  have close := (cx.map_const cd).close
  refine Budget.Bound.trans_strict (.of_ev_eq ?_) close
  filter_upwards [g.safe, hx, sl] with _ s hx sl
  rw [decoded s.toSound hx, Reduced.decode_encode_sliced sl]

lemma basis [Way.API] (hi : Ev (W.has i)) (hb : Ev (b = i.origin)) :
    ∃ B : Hy (Mat 4 4), NearStd 1 B (W.basis i)⁻¹ ∧ NearStd 1 B (w.site.way.basis i)⁻¹ := by
  obtain ⟨G, sl, x, y⟩ := g.metrics (b := b)
    (filter_all _ => ((¡(g.safe)).near ¡hi _ (by simp)).le.trans (by norm_num))
    (filter_all _ => ((¡(g.rig.good)).near ¡(g.has_actual hi) _ (by simp)).le.trans (by norm_num))
    (g.event hi)
  have c : Ev (ContinuousAt (fun M => (Way.basisMatrix M)⁻¹) G) :=
    sl.mono fun sl => (Way.basisMatrix_cd sl).continuousAt.matrix_inv (Way.basisMatrix_det sl)
  refine ⟨_, (x.map (.const _) c).congr ?_, (y.map (.const _) c).congr ?_⟩ <;>
    filter_upwards [hb] with _ hb <;> rw [hb, Way.basis]

lemma sync [Way.API] (hi : Ev (W.has i)) (hb : Ev (b = i.origin))
    (hx : ‖w.site.way.zoom i x‖ ≲[tier] 1) :
    ‖W.zoom i x - w.site.way.zoom i x‖ ≺[tier] 1 := by
  have ha := g.has_actual hi
  have f := g.rig.fare ha
  obtain ⟨B, bx, by'⟩ := g.basis hi hb
  obtain ⟨z, zy⟩ := NearStd.of_bounded
    (show ‖(w.site.way.ζ i)⁻¹‖ ≲[tier] 1 by ugrow [f.ζ])
  have zx : NearStd 1 z (W.ζ i)⁻¹ :=
    zy.congr (by
      filter_upwards [hi, g.width] with _ hi ww
      simp only [Way.ζ, ww i hi]; rfl)
  obtain ⟨d, dy⟩ := NearStd.of_bounded (event_dist g.rig ha hx)
  have dx : NearStd 1 d (x - W.event i) :=
    dy.of_close (by simpa only [dist_eq_norm, sub_sub_sub_cancel_left] using
      (g.event hi).norm_gap_symm)
  have c : Continuous fun p : ℝ × Mat 4 4 × X => p.1 • (p.2.1 *ᵥ p.2.2) := by fun_prop
  have x' := ((zx.prod (bx.prod dx)).map_const c).close
  have y' := ((zy.prod (by'.prod dy)).map_const c).close
  simp only [dist_eq_norm] at x' y'
  exact x'.norm_gap_trans y'.norm_gap_symm

lemma path_avoids [Way.API] (hb : Ev (b = i.origin)) (hx : Ev (x ∈ W.boxPath i)) :
    Ev (∀ j, w.site.has j → b = j.origin → 0.3 * Way.L < ‖w.site.way.zoom j x‖) := by
  refine ev_forall.mpr fun j => ev_imp.mpr fun hj => ev_imp.mpr fun bj => ?_
  by_contra h
  have small : Ev (‖w.site.way.zoom j x‖ ≤ 0.3 * Way.L) :=
    (ev_not.mpr h).mono fun e => not_lt.mp e
  have hw := g.has_shadow hj
  have near := (g.sync hw bj ((Budget.Bound.of_le (.of_forall (norm_nonneg _)) small).trans
    (.const _))).strict.lt_mul (by norm_num [Way.L] : 0 < 0.05 * Way.L)
  refine h ?_
  filter_upwards [hb, bj, hx, near, hw] with _ hb bj hx d hw
  have gt := hx.2.2 j hw (bj.symm.trans hb)
  rw [abs_one, mul_one, abs_norm] at d
  linarith only [gt, d, norm_sub_norm_le (W.zoom j x) (w.site.way.zoom j x), Way.L_pos]

end Built

/-! ## Chopping the listening field -/

open Way (L L_pos)

def timeCut : ContDiffBump (1.25 * L) :=
  ⟨1.8 * L, 2 * L, by linarith [L_pos], by linarith [L_pos]⟩

def spaceCut : ContDiffBump (0 : X) :=
  ⟨11 * L, 12 * L, by linarith [L_pos], by linarith [L_pos]⟩

def curtain (x : X) : ℝ := timeCut (x 0) * spaceCut x

lemma curtain_cd : ContDiff ℝ ∞ curtain :=
  (timeCut.contDiff.comp (contDiff_apply ℝ ℝ 0)).mul spaceCut.contDiff

def mark (W : Way) (i : UnitID) := curtain ∘ W.zoom i

lemma mark_cd (W : Way) (i : UnitID) : ContDiff ℝ ∞ (mark W i) :=
  curtain_cd.comp (W.cd_zoom i)

lemma mark_supp {W : Way} {i : UnitID} {x}
    (hx : x ∈ tsupport (mark W i)) :
    ‖W.zoom i x‖ ≤ 12 * L ∧ -0.75 * L ≤ W.zoom i x 0 := by
  have h : W.zoom i x ∈ tsupport curtain :=
    tsupport_comp_subset_preimage curtain (W.cd_zoom i).continuous hx
  have ht : W.zoom i x 0 ∈ tsupport timeCut :=
    show W.zoom i x ∈ (fun y : X => y 0) ⁻¹' tsupport timeCut from
      tsupport_comp_subset_preimage timeCut (continuous_apply 0) (tsupport_mul_subset_left h)
  have hs := tsupport_mul_subset_right h
  rw [timeCut.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
  rw [spaceCut.tsupport_eq, Metric.mem_closedBall, dist_zero_right] at hs
  change -(2 * L) ≤ _ ∧ _ at ht
  exact ⟨hs, by linarith only [ht.1]⟩

lemma mark_on {W : Way} {i : UnitID} {x}
    (hx : ‖W.zoom i x‖ ≤ 10 * L) (ht : W.zoom i x 0 ∈ Icc (-0.5 * L) (3 * L)) :
    mark W i =ᶠ[𝓝 x] 1 := by
  have gs := spaceCut.eventuallyEq_one_of_mem_ball (x := W.zoom i x) (by
    rw [Metric.mem_ball, dist_zero_right]
    change _ < 11 * L; linarith only [hx, L_pos])
  have gt := timeCut.eventuallyEq_one_of_mem_ball (x := W.zoom i x 0) (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change -(1.8 * L) < _ ∧ _ < 1.8 * L
    constructor <;> linarith only [ht.1, ht.2, L_pos])
  refine (W.cd_zoom i).continuous.continuousAt.eventually
    (show ∀ᶠ y in 𝓝 (W.zoom i x), curtain y = 1 from ?_)
  have cont : Continuous (fun y : X => y 0) := continuous_apply 0
  filter_upwards [gs, cont.continuousAt.eventually gt] with y s t
  exact (congrArg₂ (· * ·) t s).trans (one_mul _)

lemma mark_compact {W : Way} (s : W.Sound) {i} (hi : W.has i) :
    HasCompactSupport (mark W i) :=
  (s.tile_compact hi).of_isClosed_subset (isClosed_tsupport _) fun _ hx =>
    (mark_supp hx).1.trans (by norm_num [Way.L])

lemma mark_cost {w : Theater} (rig : Way.Rig w.site.way w.site.K w.site.H)
    {i : Hy UnitID} (hi : Ev (w.site.way.has i))
    {x : Hy X} (hx : Ev (x ∈ tsupport (mark w.site.way i))) :
    SmoothJetAt tier 1 (mark w.site.way i) x := by
  have n := hx.mono fun hx => (mark_supp hx).1
  have z := (rig.fare hi).zoom (event_dist rig hi
    ((Budget.Bound.of_le (.of_forall (norm_nonneg _)) n).trans (.const _)))
  refine ⟨z.jet.comp_left (AllJetAt.of_compact (isCompact_closedBall 0 (12 * L))
    (fun _ _ => curtain_cd.contDiffAt) ?_),
    fun _ => .of_forall (mark_cd _ _).contDiffAt⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using n

lemma lip {x y : X} (norm : ‖x‖ ≤ 12 * L) (lower : -0.75 * L ≤ x 0) (upper : x 0 ≤ 3 * L)
    (off : ¬(‖x‖ ≤ 10 * L ∧ -0.5 * L ≤ x 0)) (d : ‖y - x‖ ≤ 0.1 * L) :
    y ∈ Way.boxLip := by
  have dt := (norm_le_pi_norm (y-x) 0).trans d
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at dt
  have tt : |y 0| ≤ 3.1 * L :=
    abs_le.mpr ⟨by linarith only [dt.1, lower, L_pos], by linarith only [dt.2, upper]⟩
  have sy := norm_sp_le y
  have dn := abs_le.mp ((abs_norm_sub_norm_le y x).trans d)
  have n : ‖sp y‖ ≤ 21 * L := by linarith only [sy, dn.2, norm, L_pos]
  rcases not_and_or.mp off with a | b
  · refine .inr ⟨tt, ?_, n⟩
    have ny : 9 * L ≤ ‖y‖ := by linarith only [a, dn.1, L_pos]
    rw [← tx_sp y, norm_tx, Real.norm_eq_abs, le_max_iff] at ny
    exact ny.resolve_left (by linarith only [tt, L_pos])
  · exact .inl ⟨⟨by linarith only [dt.1, lower, L_pos], by linarith only [dt.2, b, L_pos]⟩, n⟩

lemma Built.at_edge {w : Theater} {W : Hy Way} (g : Built w W) [Way.API]
    {i : Hy UnitID} (hi : Ev (W.has i)) {b : Bool} (hb : Ev (b = i.origin))
    {x : Hy X} (hx : Ev (x ∈ tsupport (mark w.site.way i)))
    (ht : Ev (w.site.way.zoom i x 0 ≤ 3 * L))
    (hoff : ¬ Ev (mark w.site.way i =ᶠ[𝓝 x] 1)) :
    Ev (x ∈ W.boxEdge i) := by
  have n := hx.mono fun hx => (mark_supp hx).1
  have d := g.sync hi hb ((Budget.Bound.of_le (.of_forall (norm_nonneg _)) n).trans (.const _))
  have e := Budget.infinitesimal_level_iff.mp d (0.1 * L) (.const _)
    (.of_forall (mul_pos (by norm_num) L_pos))
  filter_upwards [hi, hx, ht, ev_not.mpr hoff, g.safe, e] with _ hi hx ht hoff s d
  refine ⟨_, lip (mark_supp hx).1 (mark_supp hx).2 ht ?_ ((le_abs_self _).trans d.le),
    s.blow_zoom hi _⟩
  exact fun ⟨a, b⟩ => hoff (mark_on a ⟨b, ht⟩)

end Pre
end

/-! ## Carton: preparing a listening box with its radar chart -/

section

open Ultra WJ Stab.Laser Stab.Laser.Focus Turn EAlg
open Way (L L_pos)
open Alcove (porch)
open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

def zoomScale (W : Way) (i : UnitID) : ℝ :=
  W.span i ^ 2 * |(zoomJac W i).det|

def radio (s : Hy Site) (b : Bool) (P : Hy Pattern) (i : Hy UnitID) (r : Hy Forward.Radar)
    (u : Hy (X → Ten ℝ)) (B : Hy (X × ℝ → Ten ℝ)) : Alcove SymIx where
  χ := r.χ s.way i
  κ := r.κ s.way i
  s := zoomScale s.way i
  a := P.g
  b := drift s b
  u := u
  B := B
  m := Pre.mark s.way i

variable {l : Loc} {i : Hy UnitID} {r : Hy Forward.Radar} {b : Bool} {P : Hy Pattern}
variable {u : Hy (X → Ten ℝ)} {B : Hy (X × ℝ → Ten ℝ)}

/-- Data at a box, including its radar chart. -/
structure Carton (l : Loc) (b : Bool) (P : Hy Pattern) (i : Hy UnitID)
    (r : Hy Forward.Radar) : Prop extends Radar.Clear l b P i r where
  rig : Way.Rig l.site.way l.site.K l.site.H
  has : Ev (l.site.has i)
  origin : Ev (b = i.origin)

local notation "W" => l.site.way
local notation "sub" => l.scale.sub
local notation "χ" => r.χ l.site.way i
local notation "κ" => r.κ l.site.way i
local notation "β" => r.β l.site.way i
local notation "Z" => radio l.site b P i r u B

namespace Carton

lemma close {f : X → X} (c : Radar.Close f) (x : X) :
    ‖f x - x‖ ≤ 0.002 * ‖sp x‖ := by
  have h := rad_le (sp x)
  change radius x ≤ Real.sqrt 3 * ‖sp x‖ at h
  have d := mul_le_mul_of_nonneg_right (show Real.sqrt 3 ≤ 2 by
    norm_num [Real.sqrt_le_iff]) (norm_nonneg (sp x))
  linarith only [h, d, c.near x]

lemma small {f : X → X} (c : Radar.Close f) (x : X) :
    ‖f x‖ ≤ 1.002 * ‖x‖ := by
  linarith only [close c x, norm_sub_norm_le (f x) x, norm_sp_le x]

variable (c : Carton l b P i r) {x y : Hy X}
include c

lemma pair : Ev r.Pair := c.globe.tuning.pair

lemma fare : Way.Fare W i := c.rig.fare c.has

lemma good : Ev (W).Good := c.rig.good

lemma view (hy : Ev (y ∈ porch)) : Radar.View l i r y :=
  c.globe.view y (hy.mono fun hy => le_trans (LT.lt.le hy) (by norm_num))

lemma patch : Ev (Patch porch (χ '' porch) χ κ) := by
  have v : Ev (∀ y ∈ porch, κ (χ y) = y ∧ ContDiffAt ℝ ∞ χ y ∧
      ContDiffAt ℝ ∞ κ (χ y)) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => (c.view hy).left_inv.and (c.view hy).cd
  exact v.mono fun h => Patch.make (isOpen_lt continuous_norm continuous_const)
    (fun y hy => (h y hy).1) (fun y hy => (h y hy).2.1) (fun y hy => (h y hy).2.2)

lemma tile (hy : Ev (y ∈ porch)) : Ev (χ y ∈ (W).tile i) := by
  filter_upwards [hy, c.pair, c.good, c.has] with _ hy pair g hi
  have n : ‖y‖ < 0.05 := hy
  have m := small pair.back y
  exact le_trans (g.chart_bound hi (by linarith only [n, m])) (by linarith only [n, m])

lemma field (hy : Ev (y ∈ porch)) : Ev (χ y ∈ Way.field) :=
  filter_all _ => (¡c.good).tile_field ¡c.has ¡(c.tile hy)

lemma time (hy : Ev (y ∈ porch)) :
    Ev (|(W).zoom i (χ y) 0 - y 0| ≤ 0.01 * L) := by
  obtain ⟨e, he, hy', -⟩ := (c.view hy).tiny
  have d := ((Budget.bound_base.mp hy'.value).trans_strict he).lt_mul
    (by linarith [L_pos] : 0 < 0.01 * L)
  filter_upwards [c.good, c.has, d] with _ g hi d
  rw [abs_norm, abs_one, mul_one] at d
  have h := (norm_le_pi_norm _ (0 : Fin 4)).trans d.le
  change |(W).zoom i (χ y) 0 - ((W).turn i *ᵥ y) 0| ≤ _ at h
  rwa [g.turn_time hi] at h

lemma marked (hx : Ev (x ∈ tsupport (Pre.mark W i))) :
    Ev (‖κ x‖ ≤ 0.035 ∧ χ (κ x) = x) := by
  filter_upwards [hx, c.pair, c.has, c.good, c.globe.right_inv] with _ hx p hi g inv
  have n := (Pre.mark_supp hx).1
  refine ⟨(small p.front _).trans ?_, inv _ (n.trans (by norm_num [Way.L]))⟩
  have m := g.loc_bound hi (n.trans (by norm_num [Way.L]))
  unfold Way.L at n
  linarith only [n, m]

lemma support : Ev (tsupport (Pre.mark W i) ⊆ χ '' porch) :=
  ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    (c.marked hx).mono fun m => ⟨_, m.1.trans_lt (by norm_num), m.2⟩

lemma floor : Ev (∀ y ∈ (Z).floor, ‖y‖ ≤ 0.035 ∧ -L < y 0) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  filter_upwards [hy, c.time hy.left, c.marked (x := χ y) hy.right, (c.view hy.left).left_inv]
    with _ hy t m e
  have h := (Pre.mark_supp («W» := W) (x := χ y) hy.2).2
  rw [e] at m
  exact ⟨m.1, by linarith only [h, (abs_le.mp t).2, L_pos]⟩

lemma boxed : Ev (∀ z x, ‖z‖ ≤ L / 16 → x = (W).chart i z →
    x ∈ (W).tile i ∧ Pre.mark W i x = 1 ∧ ‖κ x‖ ≤ L / 8 ∧ x ∈ χ '' porch) := by
  filter_upwards [c.good, c.pair, c.has, c.globe.right_inv] with _ g p hi inv
  rintro z _ n rfl
  have abs0 (z : X) : |z 0| ≤ ‖z‖ := norm_le_pi_norm z 0
  have a := g.chart_bound hi (n.trans (by norm_num [Way.L]))
  have y : ‖κ ((W).chart i z)‖ ≤ L / 8 := by
    rw [Radar.κ, Function.comp_apply, g.loc_chart hi ((abs0 z).trans
      (n.trans (by norm_num [Way.L])))]
    linarith only [small p.front z, n, L_pos]
  have b := a.trans (show _ ≤ 0.1 by unfold Way.L at n; linarith only [n])
  refine ⟨b.trans (by norm_num), (Pre.mark_on (a.trans (by linarith only [n, L_pos])) ?_).eq_of_nhds,
    y, _, y.trans_lt (by norm_num [Way.L]), inv _ b⟩
  constructor <;> linarith only [abs_le.mp ((abs0 _).trans a), n, L_pos]

/-! ### Pulled-back coefficients -/

omit c in
lemma det_one {f : Hy (X → Mat 4 4)} {e : Hy ℝ}
    (he : e ≺ 1) (h : SmoothJetAt Budget.base e (fun z => f z - 1) 0) :
    SmoothJetAt Budget.base e (fun z => |(f z).det| - 1) 0 := by
  have near : Near (𝓝 1) (f 0) := near_nhds_iff.mpr (by
    simpa only [dist_eq_norm] using (Budget.bound_base.mp h.val).trans_strict he)
  have k : SmoothJetAt Budget.base 1 (fun _ : X => (1 : Mat 4 4)) 0 :=
    .const (.const _)
  have hf : SmoothJetAt Budget.base 1 f 0 := by
    simpa only [sub_add_cancel] using (h.mono (Budget.bound_base.mpr he.bound)).add k
  have d : ContDiff ℝ ∞ (Matrix.det : Mat 4 4 → ℝ) := contDiff_id.matrix_det
  have s : SmoothJetAt Budget.base e (fun z => (f z).det - Matrix.det (1 : Mat 4 4)) 0 :=
    ⟨h.jet.comp_sub_of_near hf.jet k.jet d.contDiffAt near
      tendsto_const_nhds, fun _ =>
        hf.sm.mono fun g => (d.contDiffAt.comp _ g).sub contDiffAt_const⟩
  apply s.congr
  have pos := near.ev ((d.continuous.continuousAt).eventually
    (lt_mem_nhds (show 0 < Matrix.det (1 : Mat 4 4) by simp)))
  filter_upwards [hf.sm, pos] with _ sm pos
  filter_upwards [((d.contDiffAt.comp _ sm).continuousAt).eventually (lt_mem_nhds pos)]
    with z hz
  rw [abs_of_pos (show 0 < (f z).det from hz), Matrix.det_one]

local notation "R" => rr l.scale.K y
local notation "MG" => Magnify Budget.base 1 (rr l.scale.K y) y

lemma turn : ‖((W).turn i)ᵀ‖ ≲ 1 := by
  simpa only [Matrix.norm_transpose] using c.fare.turn

lemma density (hy : Ev (y ∈ porch)) :
    Softly l.scale y (fun z => Turn.jac β z - 1) := by
  obtain ⟨e, he, -, j, -⟩ := (c.view hy).tiny
  let T : Hy (Mat 4 4) := ((W).turn i)ᵀ
  have m : MG e (fun z => T * (jacmat β z - (W).turn i)) := by
    change MG e (fun z => jacmat β z - (W).turn i) at j
    have t : MG 1 (fun _ => T) := .const (Budget.bound_base.mpr c.turn)
    simpa only [one_mul] using! t.bilinear FCalc.mulMat j
  have n : MG e (fun z => T * jacmat β z - 1) := by
    refine Magnify.local_eq m (c.globe.turn.mono fun g => .of_forall fun z => ?_)
    dsimp only
    rw [mul_sub, show T * (W).turn i = 1 from g.1]
  have d : MG e (fun z => |(T * jacmat β z).det| - 1) := det_one he n
  refine ⟨e, he, Magnify.local_eq d (c.globe.turn.mono fun g => .of_forall fun z => ?_)⟩
  have q := congrArg Matrix.det g.1
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_one] at q
  have abs : |T.det| = 1 := by
    dsimp only [T]
    rw [Matrix.det_transpose]
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_one] using! congrArg Real.sqrt q
  dsimp only
  rw [Turn.jac, Matrix.det_mul, abs_mul, abs, one_mul]

lemma volume :
    Ev (∀ z ∈ porch,
      vol (zoomScale W i) χ z = Turn.jac β z * (W).span i ^ 2) := by
  filter_upwards [c.patch] with _ p z hz
  have h : jacmat β z = zoomJac W i * jacmat χ z := by
    rw [Radar.β, jacmat_comp, (W).jacmat_zoom]
    · rfl
    · exact ((W).cd_zoom i).differentiable (by decide) _
    · exact (p.cd z hz).differentiableAt (by decide)
  rw [vol, zoomScale, Turn.jac, Turn.jac, h, Matrix.det_mul, abs_mul]
  ring

lemma wall_flat (hy : Ev (y ∈ porch)) :
    Softly l.scale y (fun z => pullA (zoomScale W i) χ P.g z - eta 4) := by
  let G : Hy (X → Mat 4 4) := r.G W i P
  obtain ⟨f, hf, g⟩ := (c.flat y (hy.mono fun h => le_trans (LT.lt.le h)
    (by norm_num))).tiny
  obtain ⟨e, he, d⟩ := c.density hy
  change MG f (fun z => G z - eta 4) at g
  have k : MG 1 G := by
    simpa only [sub_add_cancel] using (g.mono (Budget.bound_base.mpr hf.bound)).add
      (.const (Budget.Bound.const ‖eta 4‖))
  have m := d.smul k
  obtain ⟨a, ha, ea, fa⟩ : ∃ a : Hy ℝ, a ≺ 1 ∧ e ≲[Budget.base] a ∧ f ≲[Budget.base] a :=
    (Budget.base.total e f).elim (fun h => ⟨f, hf, h, .rfl⟩) (fun h => ⟨e, he, .rfl, h⟩)
  have M : MG a (fun z => (Turn.jac β z - 1) • G z + (G z - eta 4)) :=
    (m.mono (ea.mul_right .rfl)).add (g.mono fa)
  refine ⟨a, ha, Magnify.local_eq M ?_⟩
  filter_upwards [c.volume, c.patch, hy] with _ v p hy
  filter_upwards [p.open_src.mem_nhds hy] with z hz
  rw [sub_smul, one_smul, sub_add_sub_cancel,
    pullA, (p.prop hz).2, v z hz, mul_smul]
  rfl

lemma beta_est (hy : Ev (y ∈ porch)) : MG 1 β := by
  obtain ⟨e, he, m, -⟩ := (c.view hy).tiny
  have v : MG 1 (fun z => z) := Magnify.of_sj
    (.id (Budget.bound_base.mpr (Alcove.price hy))) .rfl
    (Budget.bound_base.mpr (Alcove.porch_rr hy l.scale))
  have k : MG 1 (fun z => Radar.turn W i *ᵥ z) := by
    simpa only [one_mul] using!
      JAt.bilinear FCalc.mulVec (.const (Budget.bound_base.mpr c.fare.turn)) v
  simpa only [sub_add_cancel] using (m.mono (Budget.bound_base.mpr he.bound)).add k

local notation "ζ" => (l.site.way.ζ i)
variable {A : Hy ℝ}

lemma chart (hy : Ev (y ∈ porch)) (ba : ‖(W).basis i‖ ≲ A) (a : ζ * A ≲ 1) :
    MG 1 (fun z => χ z - (W).event i) := by
  have k := JAt.bilinear FCalc.mulVec (.const (Budget.bound_base.mpr ba)) (c.beta_est hy)
  have M : MG 1 (fun z => ζ • ((W).basis i *ᵥ β z)) :=
    ((JAt.const (.abs (Budget.Bound.refl ζ))).smul k).mono
      (Budget.bound_base.mpr (by simpa only [mul_one] using a))
  refine Magnify.local_eq M ?_
  filter_upwards [c.good, c.has] with _ g hi
  filter_upwards with z
  exact sub_eq_iff_eq_add.mpr ((g.blow_zoom hi _).symm.trans (add_comm ..))

omit c in
lemma drift_sj (h : SJ Budget.base A (House.outP b l.site.g l.site.T) x) :
    SJ Budget.base A (drift l.site b) x := by
  have g : SJ Budget.base A (House.outA b l.site.g) x := h.fst
  exact h.snd.fst.sub (by fjgrow [g.grad])

omit c in
lemma centered (d : MG 1 (fun z => χ z - (W).event i)) :
    MG 1 (fun z => χ z - χ y) := by
  simpa only [sub_sub_sub_cancel_right] using d.sub (.const d.value)

omit c in
lemma drifting (d : MG 1 (fun z => χ z - (W).event i))
    (h : SJ Budget.base A (drift l.site b) (χ y)) :
    MG A (drift l.site b ∘ χ) := by
  let f : Hy (X → X) := χ ∘ zoom 1 R y
  exact JAt.comp_centered (f := f) (by simpa only [f, Function.comp_apply, zoom_zero])
    (by simpa only [f, Function.comp_apply, zoom_zero] using! centered d)

lemma J_eq : Ev (∀ z ∈ porch, J χ z =
    jacmat (r.invβ W i) (β z) * zoomJac W i) := by
  filter_upwards [c.patch, c.good, c.has] with _ p g hi z hz
  have e : κ = r.invβ W i ∘ (W).zoom i := by
    funext x
    simp only [Radar.invβ, Function.comp_apply, g.blow_zoom hi]
  have k : DifferentiableAt ℝ κ ((W).blow i (β z)) := by
    change DifferentiableAt ℝ κ ((W).blow i ((W).zoom i (χ z)))
    rw [g.blow_zoom hi]
    exact (p.cd' _ (p.fwd hz)).differentiableAt (by decide)
  rw [(p.prop hz).2, e, jacmat_comp, (W).jacmat_zoom]
  · rfl
  · exact k.comp _ (((W).cd_blow i).differentiable (by decide) _)
  · exact ((W).cd_zoom i).differentiable (by decide) _

lemma J_est (hy : Ev (y ∈ porch)) (bi : ‖((W).basis i)⁻¹‖ ≲ A) :
    MG (ζ⁻¹ * A) (J χ) := by
  obtain ⟨e, he, -, -, inv⟩ := (c.view hy).tiny
  change MG e (fun z => jacmat (r.invβ W i) (β z) - ((W).turn i)ᵀ) at inv
  have k : MG 1 (jacmat (r.invβ W i) ∘ β) := by
    simpa only [sub_add_cancel] using! (inv.mono (Budget.bound_base.mpr he.bound)).add
      (.const (Budget.bound_base.mpr c.turn))
  have q : MG (ζ⁻¹ * A) (fun _ => zoomJac W i) :=
    (JAt.const (.abs .rfl)).smul (.const (Budget.bound_base.mpr bi))
  have m : MG (ζ⁻¹ * A) (fun z => jacmat (r.invβ W i) (β z) * zoomJac W i) := by
    simpa only [one_mul] using! k.bilinear FCalc.mulMat q
  refine Magnify.local_eq m ?_
  filter_upwards [c.J_eq, c.patch, hy] with _ h p hy
  filter_upwards [p.open_src.mem_nhds hy] with z hz using h z hz

lemma volume_est (hy : Ev (y ∈ porch)) :
    MG ((W).span i ^ 2) (vol (zoomScale W i) χ) := by
  obtain ⟨e, he, d⟩ := c.density hy
  have k : MG 1 (Turn.jac β) := by
    simpa only [sub_add_cancel] using (d.mono (Budget.bound_base.mpr he.bound)).add
      (.const (.const ‖(1 : ℝ)‖))
  have m : MG ((W).span i ^ 2) (fun z => Turn.jac β z * (W).span i ^ 2) := by
    fjgrow [k]
  refine Magnify.local_eq m ?_
  filter_upwards [c.volume, c.patch, hy] with _ h p hy
  filter_upwards [p.open_src.mem_nhds hy] with z hz using h z hz

/-- The pulled-back drift has size `O(ζ A⁴)` with conormal derivatives. -/
lemma lower (hy : Ev (y ∈ porch)) (tiny : Way.Tiny W l.site.T) :
    Softly l.scale y (pullB (zoomScale W i) χ (drift l.site b)) ∧
      MG 1 (fun z => χ z - χ y) := by
  obtain ⟨A, -, t, ba, bill⟩ := tiny.price i c.has
  have ba' : ‖(W).basis i‖ ≲ A :=
    Bound.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (le_add_of_nonneg_right (norm_nonneg _)))) ba
  have bi : ‖((W).basis i)⁻¹‖ ≲ A :=
    Bound.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (le_add_of_nonneg_left (norm_nonneg _)))) ba
  have d := c.chart hy ba' (by unfold Way.ζ; ugrow [t 0, t 1])
  have bj := drifting d (drift_sj (bill b _ ((c.field hy).mono
    fun h => le_trans (LT.lt.le h) (by norm_num))))
  refine ⟨⟨ζ * A ^ 4, by unfold Way.ζ; ugrow [t 0, t 4], ?_⟩, centered d⟩
  have b0 : (W).basis i 0 0 ≲ A := Bound.trans (.of_abs_le (.of_forall
    ((Matrix.norm_entry_le_entrywise_sup_norm ((W).basis i) (i := 0) (j := 0)).trans (le_abs_self _)))) ba'
  have sp : (W).span i ≲ ζ * A := .mul .rfl b0
  have nz := (c.has.and c.good).mono fun h => (h.2.ζ_pos h.1).ne'
  simp only [Function.comp_def] at bj
  unfold pullB
  have mix : MG (ζ⁻¹ * A * A) (fun z a =>
      ∑ j, J χ z a j • drift l.site b (χ z) j) := by
    refine .pi fun a => JAt.sum (f := fun j z => J χ (zoom 1 R y z) a j •
      drift l.site b (χ (zoom 1 R y z)) j) fun j _ =>
        ((c.J_est hy bi).apply a |>.apply j).smul (bj.apply j)
  refine ((c.volume_est hy).smul mix).mono (Budget.bound_base.mpr ?_)
  ugrow [sp, nz]

lemma walls (tiny : Way.Tiny W l.site.T) (hy : Ev (y ∈ porch))
    (sm : Ev (ContDiffAt ℝ ∞ P.g (χ y) ∧ (P.g (χ y)).IsSymm)) :
    (Z).Walls l.scale y := by
  obtain ⟨d, m⟩ := c.lower hy tiny
  obtain ⟨A, -, -, -, h⟩ := tiny.price i c.has
  have sm' := drift_sj (h b _ ((c.field hy).mono fun h => le_trans (LT.lt.le h)
    (by norm_num)))
  exact ⟨sm.left.and sm'.sm, sm.right, c.wall_flat hy, d, m.mono_budget (Budget.base_le _),
    (c.view hy).grad_χ⟩

lemma scale : zoomScale W i ≲[sub] 1 := by
  simp only [zoomScale, zoomJac, Matrix.det_smul, Matrix.det_nonsing_inv,
    Fintype.card_fin, Ring.inverse_eq_inv]
  apply Budget.Bound.mono _ l.level_le_sub
  ugrow [c.fare.span, c.fare.ζ, c.fare.basis_det]

end Carton
end

/-! ## The physical setting -/

open Ultra WJ Stab.Laser Stab.Laser.Focus EAlg
open Way (L L_pos)
open Alcove (porch)
open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

def pristine (s : Site) (b : Bool) (x : X) : Prop :=
  x ∈ domain s ∧ ∀ i, ¬ boxed s b i (L / 100) x

lemma pristine.outer {s : Site} {b : Bool} {x : X} (h : pristine s b x) : ¬ ThinBox s b x := by
  rintro ⟨i, z, hi, e, m, f⟩
  exact h.2 i ⟨⟨hi, e⟩, z, m.le.trans (by norm_num [Way.L]), f⟩

lemma vacuous {l : Loc} {u : Hy (X → Ten ℝ)} {c φ : Hy (X → ℝ)}
    (h : Ev (∀ x ∈ tsupport c, u x = 0)) : silent l u c φ := by
  intro z
  have k : Ev ((∫ x, (c x * Real.cos (l.scale.K * φ x + z)) • u x) = 0) := by
    filter_upwards [h] with n h
    have f (x : X) : (c x * Real.cos (l.scale.K * φ x + z)) • u x = 0 := by
      by_cases e : c x = 0
      · rw [e, zero_mul, zero_smul]
      · rw [h x (subset_tsupport _ e), smul_zero]
    simp only [f, MeasureTheory.integral_zero]
  vgrow [k]

/-- The setting for gap propagation, common to boxes and lanes. -/
structure Concert (w : Theater) (b : Bool) (P : Hy Pattern) (D : Hy (UnitID → Forward.Radar))
    (u f : Hy (X → Ten ℝ)) (B : Hy (X × ℝ → Ten ℝ)) (M : Hy ℝ) : Prop
    extends Plays w.toLoc b P D u f B M where
  online : w.Online
  canon : Pattern.Canon w.toLoc b P
  radar : Radar.All w.toLoc b P D
  ref : RefBounds w.toLoc b P

variable {w : Theater} {b : Bool} {P : Hy Pattern} {D : Hy (UnitID → Forward.Radar)}
variable {u f : Hy (X → Ten ℝ)} {B : Hy (X × ℝ → Ten ℝ)} {M : Hy ℝ}
variable {i : Hy UnitID} {x y : Hy X}

local notation "s" => w.site
local notation "β" => w.scale.sub
local notation "Q" => reference w.site b P

lemma field_open : IsOpen Way.field :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

namespace Concert

variable (c : Concert w b P D u f B M)
include c

lemma outer (hx : Ev (pristine s b x)) : RefOuter w.toLoc b P x :=
  c.ref.outer x (hx.mono fun h => ⟨h.1.1, h.outer⟩)

lemma wave (hx : Ev (∀ᶠ z in 𝓝 x, pristine s b z)) : SJ β M (wc Q u) x := by
  apply (c.slow x (hx.mono fun h => h.self_of_nhds.1)).congr
  filter_upwards [hx, c.eqn, c.src] with n hx e src
  filter_upwards [hx] with z hz
  rw [e z hz.1, show B (z, 0) = 0 from ?_, add_zero]
  by_contra b0
  obtain ⟨i, k⟩ := src z hz.1 0 b0
  exact hz.2 i k

lemma sm (hx : Ev (x ∈ Way.field)) :
    Ev (ContDiffAt ℝ ∞ P.g x ∧ (P.g x).IsSymm) := by
  filter_upwards [c.ref.smooth, hx] with n sm hx
  exact ⟨(sm x hx).1.fst, (sm x hx).2⟩

lemma cost (hx : Ev (pristine s b x)) : SJ β 1 P.g x := (c.outer hx).cost.fst

lemma drift_cost (hx : Ev (pristine s b x)) : SJ β 1 (drift s b) x :=
  (c.ref.drift_bound _ (hx.mono fun h => h.1.1)).mono_budget w.level_le_sub

lemma near (hx : Ev (pristine s b x)) : SJ β (w.scale.a ^ 2) (Q - Pre.ref b w.site.g w.site.T) x := by
  have a := (c.outer hx).a
  have b' := (c.outer hx).lower
  have h : SJ β (w.scale.a ^ 2) (fun y => (P.g y - House.outA b w.site.g y,
      (Q y).b - (House.outP b w.site.g w.site.T y).b, (0 : Square SymIx))) x := by
    fjgrow [a, b']
  apply h.congr
  filter_upwards [hx] with n hx
  filter_upwards [field_open.mem_nhds hx.1.1] with y hy
  rw [Pi.sub_apply, Pre.ref, Function.comp_apply, Boiler.Pof_apply _ _ _
    (le_trans (LT.lt.le hy) (by norm_num))]
  exact Prod.ext rfl (Prod.ext rfl (sub_zero (0 : Square SymIx)))

end Concert

/-! ## Testing a box -/

def early (t : Site) (j : UnitID) : Prop :=
  ∀ z : ℝ, j.age z < 0.95 → z < 3 * t.period

section Day

variable {t : Site} {j : UnitID} {z : X}

lemma daybreak (g : t.way.Good) (reg : t.Regular) (h : active t b j)
    (tile : z ∈ t.way.tile j) (ht : z 0 ≤ 2 * t.period) : early t j := by
  have a := (g.tile_slot h.1 tile).1
  intro z' h'
  unfold UnitID.age at a h'
  linarith only [ht, a, h', reg.one_le_period]

lemma morning (h : early t j) (g : t.way.Good) (hi : t.has j) (tile : z ∈ t.way.tile j) :
    ∀ᶠ x in 𝓝 z, x ∈ domain t := by
  have a := (g.tile_slot hi tile).2
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  filter_upwards [field_open.mem_nhds (g.tile_field hi tile),
    (continuous_apply 0).continuousAt.eventually (gt_mem_nhds (h (z 0) (by
      linarith only [a, b])))] with x hx ht
  exact ⟨hx, ht.le⟩

end Day

structure Session (w : Theater) (b : Bool) (P : Hy Pattern) (D : Hy (UnitID → Forward.Radar))
    (u f : Hy (X → Ten ℝ)) (B : Hy (X × ℝ → Ten ℝ)) (M : Hy ℝ) (W : Hy Way) (i : Hy UnitID) :
    Prop extends Concert w b P D u f B M where
  built : Pre.Built w W
  has : Ev (w.site.has i)
  origin : Ev (b = i.origin)
  day : Ev (early w.site i)

variable {W : Hy Way}

local notation "χ" => Radar.χ (D i) w.site.way i
local notation "κ" => Radar.κ (D i) w.site.way i
local notation "Z" => radio w.site b P i (D i) u B

namespace Session
variable (c : Session w b P D u f B M W i)
include c

lemma cart : Carton w.toLoc b P i (D i) :=
  ⟨c.radar.clear _ (c.has.and c.origin), c.online.climate.rig, c.has, c.origin⟩

lemma hw : Ev (W.has i) := c.built.has_shadow c.has

lemma path [Way.API] : Ev (∀ x ∈ W.boxPath i, pristine s b x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  filter_upwards [hx, c.day, c.built.path_avoids c.origin hx, c.cart.good]
    with n hx day k g
  refine ⟨⟨hx.1.trans (by norm_num), (day _ (hx.2.1.trans (by norm_num))).le⟩, ?_⟩
  rintro j ⟨h, z, nz, e⟩
  apply (k j h.1 h.2).not_ge
  rw [e]
  exact (g.chart_bound h.1 (nz.trans (by norm_num [Way.L]))).trans
    (by linarith only [nz, L_pos])

lemma edge [Way.API] [Shard.PreAPI] (hx : Ev (x ∈ W.boxEdge i)) :
    Ev (pristine s b x) ∧ SJ β M u x := by
  refine ⟨?_, c.built.edge (p := Q) w.level_le_sub c.hw c.origin c.smooth ?_ ?_ hx⟩
  · filter_upwards [c.built.safe, c.hw, c.path, hx] with n safe hi k hx
    exact k _ (safe.edge_subset hi hx)
  · exact c.rim.mono fun h x hx => h x (lt_trans (by norm_num) (show 0.133 < _ from hx))
  · intro y hy
    have m : Ev (∀ᶠ z in 𝓝 y, pristine s b z) := by
      filter_upwards [hy, c.path, c.hw, c.built.safe] with n hy k hi safe
      filter_upwards [(safe.boxPath_open hi).mem_nhds hy] using k
    have k := m.mono fun h => h.self_of_nhds
    refine ⟨(c.toConcert.outer k).cost.sm, (c.bound _ k.left).1, fun j => ?_,
      fun j => ((c.toConcert.wave m).jet j).bound⟩
    have a := ((c.toConcert.near k).jet j).bound
    exact fun r => w.scale.a_sub (by
      ugrow [a, r.mono w.level_le_sub, w.scale.a_sub])

lemma dawn (hy : Ev (y ∈ porch)) : Ev (∀ᶠ x in 𝓝 (χ y), x ∈ domain s) :=
  filter_all _ => morning ¡c.day ¡c.cart.good ¡c.has ¡(c.cart.tile hy)

lemma dom (hy : Ev (y ∈ porch)) : Ev (χ y ∈ domain s) :=
  (c.dawn hy).mono fun h => h.self_of_nhds

lemma mark (hy : Ev (y ∈ (Z).floor)) : SJ β 1 (Z).m (χ y) :=
  (Pre.mark_cost c.cart.rig c.has hy.right).mono_budget w.level_le_sub

lemma noise [Way.API] [Shard.PreAPI] (hy : Ev (y ∈ (Z).floor)) (ht : Ev (y 0 ≤ 2.5 * L)) :
    SJ β M (Z).noise (χ y) := by
  refine Alcove.smooth_noise Z ?_ (c.slow _ (c.dom hy.left)) (c.mark hy) (or_iff_not_imp_left.mpr ?_)
  · filter_upwards [c.dawn hy.left, c.eqn] with n d e
    filter_upwards [d] with x hx
    exact e x hx
  · intro off
    have t : Ev (w.site.way.zoom i (χ y) 0 ≤ 3 * L) := by
      filter_upwards [ht, c.cart.time hy.left] with n ht t
      linarith only [ht, (abs_le.mp t).2, L_pos]
    obtain ⟨k, j⟩ := c.edge (c.built.at_edge c.hw c.origin hy.right t off)
    exact ⟨c.toConcert.cost k, c.toConcert.drift_cost k, j⟩

lemma offbeat : Ev (∀ y ∈ porch, L / 8 < ‖y‖ → ∀ θ, B (χ y, θ) = 0) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  filter_upwards [c.dom hy, c.src, c.cart.tile hy, c.cart.good, c.has, c.origin,
    (c.cart.view hy).left_inv, c.cart.boxed]
    with n d src tile g hi e eq box m θ
  by_contra h
  obtain ⟨j, k, z, nz, ez⟩ := src _ d θ h
  have t : χ y ∈ w.site.way.tile j := by
    rw [ez]
    exact (g.chart_bound k.1 (nz.trans (by norm_num [Way.L]))).trans
      (by unfold Way.L at nz; linarith only [nz])
  obtain rfl : j = i := g.tile_unique k.1 hi (k.2.symm.trans e) t tile
  apply m.not_ge
  rw [← eq]
  exact (box _ _ (nz.trans (by norm_num [Way.L])) ez).2.2.1

lemma hits [Way.API] [Shard.PreAPI] (hy : Ev (y ∈ (Z).floor)) (ht : Ev (y 0 ≤ 2.5 * L)) :
    (Z).Hits w.scale M y := by
  have d := c.dom hy.left
  refine ⟨c.noise hy ht, filter_all _ => (¡c.even) _ ¡d, fun θ => ?_⟩
  by_cases n : Ev (‖y‖ ≤ L / 8)
  · exact c.demod i y θ ((c.has.and c.origin).and (n.and d))
  · apply Magnify.local_eq (u := 0) JAt.zero
    filter_upwards [hy.left, ev_not.mpr n, c.offbeat] with j a n k
    filter_upwards [continuous_norm.continuousAt.eventually
      (Ioo_mem_nhds (not_le.mp n) a)] with z hz
    exact k z hz.2 hz.1 _

lemma holds [Way.API] [Shard.PreAPI] : (Z).Holds w.scale L M where
  pos := L_pos
  patch := c.cart.patch
  «s» := c.cart.scale
  sm := c.smooth
  sm_m := .of_forall (Pre.mark_cd _ _)
  compact := by
    filter_upwards [c.cart.good, c.has] with n g hi
    exact Pre.mark_compact g.toSound hi
  supp := c.cart.support
  floor := c.cart.floor
  jet _ := c.mark
  cost _ hy :=
    have h := c.bound _ (c.dom hy.left)
    ⟨(h.1.mono w.scale.sub_le).trans c.poly, (h.2.mono w.scale.sub_le).trans c.poly⟩
  walls _ hy := c.cart.walls c.online.climate.tiny hy (c.toConcert.sm (c.cart.field hy))
  poly := c.poly
  hits _ h := c.hits h.left h.right

end Session

variable {r A : Hy ℝ} {m : Hy (X → ℝ)}

lemma Session.silent [Way.API] [Shard.PreAPI] (c : Session w b P D u f B M W i)
    (t : BoxTest w.toLoc b D r A m i) :
    silent w.toLoc u m (fun x => κ x 0) := by
  have k : Ev (∀ x ∈ tsupport m, (Z).m x = 1 ∧ ‖κ x‖ ≤ L / 8) := by
    filter_upwards [t.zone, c.cart.boxed] with n zone box x hx
    obtain ⟨-, z, nz, e⟩ := zone x hx
    exact ⟨(box _ _ nz e).2.1, (box _ _ nz e).2.2.1⟩
  refine c.holds.quiet t.rates.pos ⟨t.rates.high.bound, t.rates.low⟩ t.rates.poly
    t.smooth t.compact ?_ ?_
  · filter_upwards [k] with n k x hx
    exact ⟨(k x hx).1, (le_abs_self _).trans ((norm_le_pi_norm (κ x) 0).trans
      ((k x hx).2.trans (by norm_num [Way.L])))⟩
  · intro y hy
    apply t.jet
    filter_upwards [hy, (c.cart.view hy.left).left_inv, k] with n hy e k
    refine ⟨?_, hy.2⟩
    rw [← e]
    exact (k _ hy.2).2

lemma Concert.box [Way.API] [Shard.PreAPI] [Boiler.PlateAPI] (c : Concert w b P D u f B M)
    (sh : w.Shadow) (t : BoxTest w.toLoc b D r A m i) :
    silent w.toLoc u m (fun x => κ x 0) := by
  obtain ⟨W, sh⟩ := sh
  have reg := c.online.cert.toRawOK
  have rig := c.online.climate.rig
  by_cases k : Ev (active s b i ∧ early s i)
  · exact Session.silent ⟨c, ⟨sh, reg, Boiler.PlateAPI.pantry reg, rig⟩,
      k.left.left, k.left.right, k.right⟩ t
  · apply vacuous
    filter_upwards [ev_not.mpr k, rig.good, c.online.climate.regular, t.zone, t.early]
      with n k g reg zone e x hx
    obtain ⟨h, z, nz, eq⟩ := zone x hx
    refine False.elim (k ⟨h, daybreak g reg h ?_ (e _ hx)⟩)
    rw [eq]
    exact (g.chart_bound h.1 (nz.trans (by norm_num [Way.L]))).trans
      (by unfold Way.L at nz; linarith only [nz])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap
