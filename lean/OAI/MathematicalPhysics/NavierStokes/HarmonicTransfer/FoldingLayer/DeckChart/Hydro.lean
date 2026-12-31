module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.DeckChart
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ShellVector
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix

/-!
# Biot–Savart on a folding layer

The three tests we'll use for kernel estimates (Paper II A5.2):

* Analytic families at full parameter scale -- even if not analytic in
  fixed spatial coordinates.
* Conormal bounds, given a sup norm bound.
* Smallness from mass, at distance.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.StandardScale

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.FoldingLayer.DeckChart
open Analysis.AsymptoticField Set Filter Metric
open scoped FastCol Topology Matrix.Norms.Elementwise

variable [Scale]

@[expose] public section

lemma Good.bounded_push {c : DeckChart} (hc : c.Good) {Y : Type} [Zero Y] (f : Lab → Y) :
    BoundedSupport (c.push f) :=
  ⟨1, fun _ hy => by_contra fun hn => hy.not_ge
    (mem_closedBall_zero_iff.mp (hc.support_push f hn))⟩

/-- Distance from labels with a given level of clearance. -/
def Far (c : DeckChart) (a : 𝓡) (y : AsymptoticVector3) : Prop :=
  ∀ x, a ≤ c.level x → 1 ≤ ‖y - c.site x‖

/-- Source on labels, supported well within the clear region. -/
structure Active (c : DeckChart) (f : Lab → AsymptoticVector3) : Prop where
  good : c.Good
  ink : c.Ink f
  deep {x} (hx : c.level x < 60) : f x = 0

/-- A family of charts and sources, analytic in label coordinates. -/
structure Test (c : 𝓡 → DeckChart) (f : 𝓡 → Lab → AsymptoticVector3) : Prop where
  active ⦃z⦄ : ‖z‖ < 1 → (c z).Active (f z)
  level ⦃z⦄ : ‖z‖ < 1 → (c z).level = (c 0).level
  site (x) : Disc fun z => (c z).site x
  source (x) : Disc fun z => f z x

/-- Physical field with a majorant on labels. -/
structure Small (c : DeckChart) (m : Lab → 𝓡) (f : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : Regular f
  detect {y} (hy : f y ≠ 0) :
    ∃ x, 2 ≤ c.level x ∧ c.site x = y ∧ ‖f y‖ ≤ ‖m x‖

namespace Small

variable {c : DeckChart} {m} {f} (h : c.Small m f)
include h

lemma supp (hc : c.Good) (y) (hy : 1 < ‖y‖) : f y = 0 := by
  by_contra hn
  obtain ⟨x, _, rfl, _⟩ := h.detect hn
  exact hy.not_ge (hc.bound x)

lemma bounded (hc : c.Good) : BoundedSupport f := ⟨1, h.supp hc⟩

lemma le (hm : ∀ x, ‖m x‖ ≤ 1) (y) : ‖f y‖ ≤ 1 := by
  rcases eq_or_ne (f y) 0 with hy | hy
  · simp [hy]
  obtain ⟨x, _, _, hx⟩ := h.detect hy
  exact hx.trans (hm x)

end Small
end

/-!
## The kernel deformation test

We use this for both full-scale analytic plots and conormal estimates.
Despite holes and the covering symmetries, all kernel estimates can
use a single analytic deformation of physical space. It matches the
given one at high-clearance labels, tapers off across a lower band and
then (in particular outside the chart) agrees with identity.
-/

lemma disc_move {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [IsUltrametricDist Y] [CompleteSpace Y]
    {p : 𝓡 → Y} (hp : Disc p) (hb : ∀ z, ‖z‖ < 1 → ‖p z‖ ≤ 1)
    {z} (hz : ‖z‖ < 1) : ‖p z - p 0‖ < 1 :=
  (WDisc.of_bdisc (hp.bdisc hb) rfl).lt zero_lt_one hz

/-- Deform `c.site` analytically to `ψ z`, with accompanying physical-space
source `F z` analytic on pullback. For either use of the kernel test. -/
public structure Deformation (c : DeckChart) (ψ : 𝓡 → Lab → AsymptoticVector3)
    (F : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  good : c.Good
  center : ψ 0 = c.site
  reg ⦃z⦄ : ‖z‖ < 1 → Regular (ψ z)
  per ⦃z⦄ : ‖z‖ < 1 → Per (ψ z)
  even ⦃z⦄ : ‖z‖ < 1 → ∀ x, ψ z (blink x) = ψ z x
  bl ⦃z⦄ : ‖z‖ < 1 → BL (ψ z)
  disc (x) : Disc fun z => ψ z x
  source ⦃z⦄ : ‖z‖ < 1 → Regular (F z)
  near {z} (hz : ‖z‖ < 1) {y} (hy : F z y ≠ 0) :
    ∃ x, 60 ≤ c.level x ∧ ‖y - c.site x‖ < 1
  pull {x} (hx : 4 ≤ c.level x) : Disc fun z => F z (ψ z x)

namespace Deformation

variable (c : DeckChart) (ψ : 𝓡 → Lab → AsymptoticVector3)

/-- Extend the displacement by zero. -/
def patch (z : 𝓡) (x : Lab) : AsymptoticVector3 := c.mask 2 x • (ψ z x - c.site x)

def shift (z : 𝓡) : AsymptoticVector3 → AsymptoticVector3 := c.push (patch c ψ z)

def map (z : 𝓡) (y : AsymptoticVector3) : AsymptoticVector3 := y + shift c ψ z y

variable {c ψ} {F} (h : Deformation c ψ F) {z : 𝓡} (hz : ‖z‖ < 1)
include h

lemma shift_zero (y) : shift c ψ 0 y = 0 := by
  unfold shift push
  split
  · rw [patch, h.center, sub_self, smul_zero]
  · rfl

lemma map_zero : map c ψ 0 = id := funext fun y => by
  rw [map, h.shift_zero, add_zero]; rfl

lemma disc_shift (y) : Disc (fun z => shift c ψ z y) := by
  unfold shift push
  split
  · exact (Disc.const _).smul ((h.disc _).sub (.const _))
  · exact Disc.const _

lemma disc_map (y) : Disc (fun z => map c ψ z y) :=
  (Disc.const _).add (h.disc_shift y)

include hz

lemma ink : c.Ink (patch c ψ z) where
  reg := (h.good.regular_mask _).smul ((h.reg hz).sub h.good.reg)
  per x k hk := by rw [patch, patch, h.good.per_mask _ _ _ hk, h.per hz _ _ hk, h.good.per _ _ hk]
  even x := by rw [patch, patch, h.good.even_mask, h.even hz, h.good.even]
  supp hx := by rw [patch, mask_zero hx.le, zero_smul]

lemma bl_shift : BL (shift c ψ z) :=
  (h.ink hz).bl_push h.good ((h.good.bl_mask _).smul ((h.bl hz).sub h.good.bl))

lemma lip_map : NL (map c ψ z) :=
  NL.id.add (h.bl_shift hz).lip

lemma regular_map : Regular (map c ψ z) :=
  RegularOn.id.add ((h.ink hz).regular_push h.good)

lemma move (y) : ‖map c ψ z y - y‖ < 1 := by
  have ht := disc_move (h.disc_shift y) (fun _ ha => (h.bl_shift ha).bound y) hz
  rw [h.shift_zero, sub_zero] at ht
  rwa [map, add_sub_cancel_left]

lemma bijective : Function.Bijective (map c ψ z) := by
  refine (um_perturb hz (g := shift c ψ z) fun x y => ?_).2
  have hd := ((h.disc_shift x).sub (h.disc_shift y)).norm_sub_center (R := ‖x - y‖)
  simp only [h.shift_zero, sub_zero] at hd
  exact hd (fun _ ha => (h.bl_shift ha).lip x y) hz

lemma det (y) : 0 < (jacobianWithin univ (map c ψ z) y).det := by
  have hd := (Disc.cjac (x := y) (Eventually.of_forall h.disc_map)
    (fun _ ha => (h.regular_map ha).regAt univ_mem)).det
  have ht := disc_move hd (fun _ ha => (norm_det_le _).trans
    (pow_le_one₀ (norm_nonneg _) ((h.lip_map ha).cjac y))) hz
  rw [h.map_zero, jacobianWithin_id, Matrix.det_one, norm_sub_rev] at ht
  exact sub_lt_self_iff _ |>.mp (lt_of_not_ge fun hn => ht.not_ge
    (by simpa using norm_mono zero_le_one hn))

lemma eval {x} (hx : 4 ≤ c.level x) : map c ψ z (c.site x) = ψ z x := by
  rw [map, shift, (h.ink hz).eval h.good (le_trans (by norm_num) hx), patch,
    mask_one (le_trans (by norm_num) hx), one_smul, add_sub_cancel]

lemma bounded : BoundedSupport (F z) := by
  refine ⟨1, fun y hy => ?_⟩
  by_contra hn
  obtain ⟨x, _, hx⟩ := h.near hz hn
  have hh := um_add hx.le (h.good.bound x)
  rw [sub_add_cancel] at hh
  exact hy.not_ge hh

lemma covered {y} (hy : F z (map c ψ z y) ≠ 0) : ∃ x, 22 ≤ c.level x ∧ c.site x = y := by
  obtain ⟨x, hx, hd⟩ := h.near hz hy
  have h₁ : ‖y - c.site x‖ < 1 := by
    exact um_trans_lt (um_symm_lt (h.move hz y)) hd
  obtain ⟨w, e, d⟩ := h.good.reach (le_trans (by norm_num) hx) h₁
  exact ⟨w, (h.good.move' (d.trans_lt h₁) (le_trans (by norm_num) hx)).le, e⟩

omit hz

lemma chart : NearlyInternal.KernelChart univ (map c ψ) F := by
  refine NearlyInternal.KernelChart.global_chart (fun _ ha => h.source ha) (fun _ ha => h.bounded ha)
    (fun _ ha => h.regular_map ha) (fun _ ha => h.bijective ha) (fun _ ha => h.det ha)
    h.disc_map (fun y => ?_)
  by_cases hy : ∃ z, ‖z‖ < 1 ∧ F z (map c ψ z y) ≠ 0
  · obtain ⟨z, ha, hn⟩ := hy
    obtain ⟨x, hx, rfl⟩ := h.covered ha hn
    have hx' : 4 ≤ c.level x := le_trans (by norm_num) hx
    exact (h.pull hx').congr fun _ ha => by rw [h.eval ha hx']
  · exact (Disc.const 0).congr fun z ha => (not_ne_iff.mp fun hn => hy ⟨z, ha, hn⟩).symm

variable [NearlyInternal.ColKernelTheory]

public lemma disc_site {x} (hx : 4 ≤ c.level x) :
    Disc (fun z => NearlyInternal.cBs (F z) (ψ z x)) := by
  refine h.chart.disc_cBs (x := fun z => ψ z x) (fun y _ _ => ?_) []
  refine ⟨(h.disc _).sub (h.disc_map y), fun z ha => ?_⟩
  beta_reduce
  rw [← h.eval ha hx, h.map_zero, h.center]
  exact h.lip_map ha _ _

public lemma disc_far {w} (hw : c.Far 22 w) {y} (hy : WDisc w 1 y) :
    Disc (fun z => NearlyInternal.cBs (F z) (y z)) := by
  refine h.chart.disc_cBs (x := y) ?_ []
  rintro q _ ⟨z, ha, hn⟩
  have hd : 1 ≤ ‖w - q‖ := by
    obtain ⟨x, hx, rfl⟩ := h.covered ha hn
    exact hw x hx
  refine ⟨hy.disc.sub (h.disc_map q), fun z hz => ?_⟩
  rw [h.map_zero, id_eq, hy.center, ← sub_add_sub_cancel (y z) w]
  apply um_add ((hy.width hz).trans hd)
  exact um_trans le_rfl ((norm_sub_rev ..).trans_le ((h.move hz q).le.trans hd))

end Deformation

lemma Active.high {c : DeckChart} {f} (h : c.Active f)
    {y} (hy : c.push f y ≠ 0) : ∃ x, 60 ≤ c.level x ∧ c.site x = y := by
  obtain ⟨x, _, e, hn⟩ := push_ne hy
  exact ⟨x, le_of_not_gt fun hx => hn (h.deep hx), e⟩

public lemma Test.deformation {c} {f} (h : Test c f) :
    Deformation (c 0) (fun z => (c z).site) (fun z => (c z).push (f z)) where
  good := (h.active (by simp)).good
  center := rfl
  reg _ hz := (h.active hz).good.reg
  per _ hz := (h.active hz).good.per
  even _ hz := (h.active hz).good.even
  bl _ hz := (h.active hz).good.bl
  disc := h.site
  source _ hz := (h.active hz).ink.regular_push (h.active hz).good
  near hz _ hy := by
    obtain ⟨x, hx, rfl⟩ := (h.active hz).high hy
    rw [h.level hz] at hx
    exact ⟨x, hx, disc_move (h.site x) (fun _ ha => (h.active ha).good.bound x) hz⟩
  pull hx := (h.source _).congr fun z hz =>
    ((h.active hz).ink.eval (h.active hz).good
      (by rw [h.level hz]; exact le_trans (by norm_num) hx)).symm

/-!
## Conormal kernel estimate

For each letter and target label we test analyticity on the letter flow.
To obtain a simultaneous deformation throughout the layer we modify the
flow time: multiply by a scalar depending on initial position, so that
this motion respects both deck actions and is the original motion at the
target.
-/

section

section

lemma anchor_odd {c : DeckChart} (hc : c.Base) {x} (hx : 1 ≤ c.level x) :
    ∃ a : Lab → 𝓡, Regular a ∧ Per a ∧ BL a ∧ a x = 1 ∧ ∀ y, a (blink y) = -a y := by
  -- Normalize a component of the last derivative.
  let v := vv c.site
  have ve : v = dirDerivWithin univ (asymptoticUnitVec 2) c.site :=
    funext fun _ => (dirDerivWithin_univ ..).symm
  have vr : Regular v := by
    rw [ve]
    exact hc.reg.cds_univ isOpen_univ [_]
  have vj (y) : JetBound {d | ‖d‖ ≤ 1} v y 1 := by
    rw [ve]
    simpa only [norm_asymptoticUnitVec, mul_one] using (hc.jet y).unit_dirDerivWithin
      (asymptoticUnitVec 2)
  have vx : ‖v x‖ = 1 := by rw [ve, hc.good.iso hx, norm_asymptoticUnitVec]
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ ‖v x i‖ := by
    by_contra! hw
    exact (pi_norm_lt_iff zero_lt_one |>.mpr hw).ne vx
  let d := (v x i)⁻¹
  refine ⟨fun y => d * v y i, (RegularOn.const d).mul (vr.apply i),
    hc.per.vv.map (fun t => d * t i), ?_,
    inv_mul_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hi)), ?_⟩
  · exact (BL.const (by simpa [d] using inv_le_one_of_one_le₀ hi)).smul
      (BL.of_jet (vr.apply i) (fun y => (vj y).apply i))
  · intro y; beta_reduce
    rw [show v (blink y) = -v y from vv_of_even hc.reg hc.even y, Pi.neg_apply, mul_neg]

variable {b : Lab → 𝓡} {K} (hb : Frame b K) {v} (hv : v ∈ alf b K)

structure Anchor (v : Lab → Lab) (a : Lab → 𝓡) : Prop where
  reg : Regular a
  per : Per a
  bl : BL a
  parity : ∃ s : 𝓡, (∀ y, v (blink y) = s • blink (v y)) ∧
    ∀ y, s * a (blink y) = a y

include hb hv in
lemma choose_anchor {c : DeckChart} (hc : c.Base) {x} (hx : 1 ≤ c.level x) :
    ∃ a, Anchor v a ∧ a x = 1 := by
  obtain ⟨a, hr, hp, hl, he, ho⟩ := anchor_odd hc hx
  have han y : -1 * a (blink y) = a y := by rw [ho, neg_one_mul, neg_neg]
  simp only [alf, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · refine ⟨a, ⟨hr, hp, hl, -1, ?_, han⟩, he⟩
    intro y; simp [leaf_eq, hb.even]
  · exact ⟨fun _ => 1, ⟨RegularOn.const 1, Per.const 1, BL.const (norm_one.le),
      1, by simp, by simp⟩, rfl⟩
  · exact ⟨a, ⟨hr, hp, hl, -1, by simp, han⟩, he⟩

def run (v : Lab → Lab) (a : Lab → 𝓡) (z : 𝓡) (y : Lab) : Lab :=
  coFlow v (a y * z) y

variable {a : Lab → 𝓡} (ha : Anchor v a) {z : 𝓡} (hz : ‖z‖ < 1)
include ha

include hz in
lemma time (y) : ‖a y * z‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha.bl.bound y)).trans_lt hz

include hb hv

include hz in
lemma move (y) : ‖run v a z y - y‖ < 1 :=
  (hb.chart.norm_move hv trivial (time ha hz y)).trans_lt
    ((mul_one _).trans_lt (time ha hz y))

lemma disc {f : Lab → AsymptoticVector3} {A} (hf : Con b K f A) (y) :
    Disc (fun z => f (run v a z y)) := by
  intro z hz
  simpa only [run, mul_assoc] using hf.disc hb hv y _ (time ha hz y)

section
include hz

lemma lip : NL (run v a z) := by
  intro x y
  refine hb.chart.norm_sub_flow hv trivial trivial (time ha hz x) (time ha hz y) ?_
  rw [mul_one, ← sub_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hz.le).trans (ha.bl.lip x y)

lemma reg : Regular (run v a z) :=
  hb.chart.regular_coFlow_at hv (ha.reg.mul (.const _)) (time ha hz)

lemma period (x k) (hk : Period k) : run v a z (x + k) = run v a z x + k := by
  unfold run
  rw [ha.per _ _ hk]
  simpa only [one_mul, ContinuousLinearMap.id_apply] using
    hb.chart.affine hv (.id _ _) k 1
      (fun y => by rw [one_smul]; exact (hb.fields hv).per y k hk) x
      (time ha hz x) (by rw [one_mul]; exact time ha hz x)

lemma reflection (x) : run v a z (blink x) = blink (run v a z x) := by
  obtain ⟨s, hs, hs'⟩ := ha.parity
  have e : s * (a (blink x) * z) = a x * z := by rw [← mul_assoc, hs']
  simpa only [run, blinkL_apply, add_zero, e] using
    hb.chart.affine hv blinkL 0 s (by simp only [blinkL_apply, add_zero]; exact hs) x
      (time ha hz (blink x)) (by rw [e]; exact time ha hz x)

end

variable {c : DeckChart} {f} (h : c.Active f)
  (hsite : Con b K c.site 1) {A} (hf : Con b K f A)
include h hsite hf

lemma deformation :
    Deformation c (fun z x => c.site (run v a z x)) (fun _ => c.push f) where
  good := h.good
  center := by simp only [run, mul_zero, coFlow_zero]
  reg _ hz := h.good.reg.after (reg hb hv ha hz)
  per _ hz x k hk := by
    beta_reduce
    rw [period hb hv ha hz x k hk, h.good.per _ _ hk]
  even _ hz x := by rw [reflection hb hv ha hz, h.good.even]
  bl _ hz := h.good.bl.comp (lip hb hv ha hz)
  disc := disc hb hv ha hsite
  source _ _ := h.ink.regular_push h.good
  near _ _ hy := by
    obtain ⟨x, hx, rfl⟩ := h.high hy
    exact ⟨x, hx, by simp⟩
  pull {x} hx := (disc hb hv ha hf x).congr fun z hz =>
    (h.ink.eval h.good (h.good.move' (move hb hv ha hz x)
      (le_trans (by norm_num) hx)).le).symm

end

variable [NearlyInternal.ColKernelTheory]

/-- Conormal estimate for kernel: only some conormal bound needed on
source, if we have the good sup bound on the velocity. -/
public lemma Active.con {c : DeckChart} {f} (h : c.Active f)
    {b K} (hb : Frame b K) (hsite : Con b K c.site 1)
    {A} (hf : Con b K f A)
    (hbase : ∃ p : DeckChart, p.Base ∧ p.level = c.level)
    (hbound : ∀ y, ‖NearlyInternal.cBs (c.push f) y‖ ≤ 1)
    {g : Lab → 𝓡} (hg : Con b K g 1) (hmask : ∀ x, c.level x < 6 → g x = 0) :
    Con b K (fun x => g x • NearlyInternal.cBs (c.push f) (c.site x)) 1 := by
  apply con_of_disc hb
  · exact hg.reg.smul
      ((NearlyInternal.cBs_op.reg (h.ink.regular_push h.good) (h.good.bounded_push f)).after
      h.good.reg)
  · intro x k hk
    beta_reduce
    rw [hg.per x k hk, h.good.per x k hk]
  · intro x
    rw [norm_smul]
    exact ProductBound.le_one (hg.le x) (norm_nonneg _) (hbound _)
  intro v hv x
  rcases lt_or_ge (c.level x) 4 with hx | hx
  · apply (Disc.const 0).congr
    intro z hz
    have ht : ‖x - coFlow v z x‖ < 1 := by
      rw [norm_sub_rev]
      exact (hb.chart.norm_move hv trivial hz).trans_lt ((mul_one _).trans_lt hz)
    have hy : c.level (coFlow v z x) < 6 :=
      (h.good.move ht).trans ((add_lt_add_left hx 1).trans (by norm_num))
    rw [hmask _ hy, zero_smul]
  · obtain ⟨p, hp, e⟩ := hbase
    have hp1 : 1 ≤ p.level x := by rw [e]; exact le_trans (by norm_num) hx
    obtain ⟨a, ha, he⟩ := choose_anchor hb hv hp hp1
    apply (hg.disc hb hv x).smul
    simpa only [run, he, one_mul] using (deformation hb hv ha h hsite hf).disc_site hx

end

/-!
## Kernel bound away from the layer

Here it suffices to use one shell at a time, nonsingular at any point
contributing. We get the Newton field estimate through unit jet width,
from the L² bound in labels.
-/

section

abbrev U : Set AsymptoticVector3 := {v | ‖v‖ ≤ 1}

lemma jet_curl {f : AsymptoticVector3 → AsymptoticVector3} {w A} (hf : JetBound U f w A) :
    JetBound U (ccurl univ f) w A := by
  have hd i := hf.cd (v := asymptoticUnitVec i) (norm_asymptoticUnitVec i).le
  refine JetBound.pi hf.nonneg (fun i => ?_)
  simp only [ccurl_apply]
  exact ((hd _).apply _).sub_same ((hd _).apply _)

variable [NearlyInternal.ColKernelTheory]

public lemma distant {c : DeckChart} (hc : c.Good)
    {m} {f} (hf : c.Small m f)
    (hp : Per m) (hm : NearlyInternal m) {w} (hw : c.Far 2 w) :
    ‖NearlyInternal.cBs f w‖ ≤ mass m ∧ ‖NearlyInternal.cLeray f w‖ ≤ mass m := by
  have hb := hf.bounded hc
  suffices h : JetBound U (NearlyInternal.vNewton f) w (mass m) by
    rw [← NearlyInternal.ccurl_cBs hf.reg hb, ← NearlyInternal.ccurl_vNewton hf.reg hb]
    exact ⟨(jet_curl h).norm, (jet_curl (jet_curl h)).norm⟩
  refine JetBound.pi (mass_nonneg _) fun i => ?_
  have hr := hf.reg.apply i
  have hb' : BoundedSupport (fun x => f x i) := ⟨1, fun y hy => congrFun (hf.supp hc y hy) i⟩
  refine ⟨(NearlyInternal.cNewton_op.reg hr hb').regAt univ_mem,
    fun vs hvs => NearlyInternal.norm_cds_cNewton hr hb' fun r hpr => ?_⟩
  -- Transfer the shell integral bound to label space.
  let g y := cds univ vs (NearlyInternal.cAnn r) (w - y) * f y i
  have ha := (NearlyInternal.regular_cAnn hpr).cds_univ isOpen_univ vs
  have hg : Spaceable g :=
    (show Spaceable (fun y => f y i) from ⟨hr.ni, hb'⟩).smul_left
      (ha.ni.after ((NearlyInternalOn.const w).sub NearlyInternalOn.id))
  have hd (x) : ‖fderiv 𝓡 c.site x‖ ≤ 1 :=
    norm_fderiv_le_of_lipschitz _ hc.bl.lip.lipschitz
  refine (torus_integral_transfer hc.reg hc.per hd hm.abs (hp.map _) (fun _ => abs_nonneg _)
    hg zero_le_one ?_).trans ?_
  · intro y hy
    obtain ⟨hker, hf'⟩ := mul_ne_zero_iff.mp hy
    obtain ⟨x, hx, rfl, hb'⟩ := hf.detect (y := y) (fun h => hf' (congrFun h i))
    refine ⟨x, rfl, ?_⟩
    rw [one_mul, norm_abs_eq_norm]
    have h1 : ‖w - c.site x‖ = ‖r‖ := by_contra fun h => hker (NearlyInternal.cds_cAnn_zero _ hpr h)
    have h2 := (NearlyInternal.cjet_cds_cAnn hpr vs hvs (w - c.site x)).norm.trans
      (inv_le_one_of_one_le₀ (one_le_pow₀ ((hw x hx).trans_eq h1)))
    unfold g
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans ((norm_le_pi_norm _ i).trans hb')
  · have oneNI : NearlyInternal (fun _ : Lab => (1 : 𝓡)) := NearlyInternalOn.const _
    rw [one_mul]
    have h := torus_cauchy hm.abs oneNI
    simp only [mul_one] at h
    exact h.trans ((mul_le_of_le_one_right (mass_nonneg _)
      (mass_le oneNI fun _ => norm_one.le)).trans
        (mass_mono hm.abs hm fun _ => (norm_abs_eq_norm _).le))

end

/-!
## Pushing families from the cover

Two tests on a family of deck charts make this construction behave well
even with parameter dependence.

* NI: push is nearly internal in parameters. Here we avoid having to
  produce parameter-dependent selections of inverse germs: use a global
  minimization over labels, with clearance penalty to separate from
  points not covered.
* Analytic: if sites vary at a controlled width and family sends tests at
  this width to analytic discs, push preserves this. Here we do use a local
  inverse, via a small disc contraction around the site.
-/

@[expose] public section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

section NI

private def residue (c : DeckChart) (y : AsymptoticVector3) (x : Lab) : 𝓡 :=
  max (cmag (y - c.site x)) (1 - c.level x)

private lemma residue_nonneg (c : DeckChart) (y : AsymptoticVector3) (x : Lab) :
    0 ≤ residue c y x :=
  le_max_of_le_left (cmag_nonneg _)

private lemma residue_le_zero (c : DeckChart) (y : AsymptoticVector3) (x : Lab) :
    residue c y x ≤ 0 ↔ y = c.site x ∧ 1 ≤ c.level x := by
  rw [residue, max_le_iff, sub_nonpos, ← sub_eq_zero (a := y), ← cmag_eq_zero]
  exact and_congr ⟨fun h => le_antisymm h (cmag_nonneg _), le_of_eq⟩ Iff.rfl

private lemma claim_min {c : DeckChart} (hc : c.Good) {f : Lab → Y} (hf : c.Ink f)
    {d : 𝓡} (hd : 0 < d) (he : ‖d‖ < 1) (y : AsymptoticVector3) (x)
    (hx : ∀ x' ∈ cube, residue c y x ≤ residue c y x') :
    max 0 (1 - residue c y x / d) • f x = c.push f y := by
  by_cases h : ∃ w, y = c.site w ∧ 1 ≤ c.level w
  · obtain ⟨w, hw⟩ := h
    obtain ⟨z, hz, hp⟩ := mod_period w
    rw [hc.per.sub hp, hc.per_level.sub hp] at hw
    have r := (hx z hz).trans ((residue_le_zero ..).mpr hw)
    obtain ⟨rfl, hx₁⟩ := (residue_le_zero ..).mp r
    rw [le_antisymm r (residue_nonneg ..), zero_div, sub_zero, max_eq_right zero_le_one,
        one_smul, hf.eval hc hx₁]
  rw [show c.push f y = 0 from by_contra fun hh =>
    let ⟨w, hw, e, _⟩ := push_ne hh
    h ⟨w, e.symm, hw⟩]
  rcases le_or_gt d (residue c y x) with hx' | hx'
  · rw [max_eq_left (sub_nonpos.mpr ((one_le_div hd).mpr hx')), zero_smul]
  rcases lt_or_ge (c.level x) 2 with hx₂ | hx₂
  · rw [hf.supp hx₂, smul_zero]
  have hn : ‖y - c.site x‖ < 1 := by
    rw [← norm_cmag]
    exact (norm_mono (cmag_nonneg _) ((le_max_left ..).trans hx'.le)).trans_lt he
  obtain ⟨w, hw, e⟩ := hc.near hx₂ hn
  exact (h ⟨_, e.symm, hw.le⟩).elim

lemma ni_push [ModelVectorSpace Y Y₀] {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    {c : Z → DeckChart} {D}
    (hc : ∀ z ∈ D, (c z).Good)
    (hl : NearlyInternalOn (fun p => (c p.1).level p.2) (D ×ˢ univ))
    (hs : NearlyInternalOn (fun p => (c p.1).site p.2) (D ×ˢ univ))
    {f : Z → Lab → Y}
    (hf : ∀ z ∈ D, (c z).Ink (f z))
    (hn : NearlyInternalOn (fun p => f p.1 p.2) (D ×ˢ univ)) :
    NearlyInternalOn (fun p => (c p.1).push (f p.1) p.2) (D ×ˢ univ) := by
  let d := cpowN (-1)
  have hd : 0 < d := cpowN_pos _
  have he : ‖d‖ < 1 := by
    rw [norm_cpowN]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr zero_lt_one)
  let C : Set ((Z × AsymptoticVector3) × Lab) := (D ×ˢ univ) ×ˢ cube
  have hp : NearlyInternalOn (fun z => (z.1.1, z.2)) C :=
    NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd
  have hm : MapsTo (fun z => (z.1.1, z.2)) C (D ×ˢ univ) :=
    fun _ hz => ⟨hz.1.1, trivial⟩
  have hr : NearlyInternalOn (fun z => residue (c z.1.1) z.1.2 z.2) C :=
    (ni_cmag.after (NearlyInternalOn.id.fst.snd.sub (hs.comp hp hm))).max
      ((NearlyInternalOn.const _).sub (hl.comp hp hm))
  exact kSet_cube.ni_argmin cube_nonempty hr
    (((NearlyInternalOn.const 0).max ((NearlyInternalOn.const 1).sub
      (hr.div (NearlyInternalOn.const d) (fun _ _ => hd.ne')))).smul (hn.comp hp hm))
    (fun z hz x _ => claim_min (hc _ hz.1) (hf _ hz.1) hd he z.2 x)

end NI

/-- A family varying on discs of width `r`. -/
structure Plot (c : 𝓡 → DeckChart) (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1
  good ⦃z⦄ : ‖z‖ < 1 → (c z).Good
  level ⦃z⦄ : ‖z‖ < 1 → (c z).level = (c 0).level
  site {x p} (hp : WDisc x r p) :
    WDisc ((c 0).site x) r (fun z => (c z).site (p z))

namespace Plot

variable {c : 𝓡 → DeckChart} {r : ℝ}

lemma center (h : Plot c r) : (c 0).Good := h.good (by simp)

/-! ### Inverting the family on these discs

Approximate the lift by successively correcting using the *center* derivative.
`approx` gives the strict gain: variations in the derivative are themselves
small (test on discs).
-/

private lemma patch_line {z : 𝓡} {x y : Lab} (hr : 0 < r)
    (hy : ‖y - x‖ ≤ ‖z‖ * r) : ∃ p, WDisc x r p ∧ p z = y := by
  rcases eq_or_ne z 0 with rfl | hz
  · have e : y = x := by simpa [sub_eq_zero] using hy
    exact ⟨_, .const _ hr.le, e.symm⟩
  refine ⟨_, WDisc.line x (v := z⁻¹ • (y - x)) ?_, ?_⟩
  · rw [norm_smul, norm_inv]
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hz)).mpr hy
  · rw [smul_inv_smul₀ hz, add_sub_cancel]

private lemma approx_d (h : Plot c r) {z} (hz : ‖z‖ < 1)
    {x y : Lab} (hy : ‖y - x‖ ≤ ‖z‖ * r) (v) :
    ‖dirDerivWithin univ v (c z).site y - dirDerivWithin univ v (c 0).site x‖ ≤ ‖z‖ * ‖v‖ := by
  obtain ⟨p, hp, rfl⟩ := patch_line h.pos hy
  have hd : Disc (fun t => dirDerivWithin univ v (fun w => (c t).site (w + p t)) 0) :=
    Disc.cd (.of_forall (fun w => (h.site (hp.const_add w)).disc))
      (fun _ ht => ((h.good ht).reg.regAt univ_mem).comp (RegularAt.id.add (.const _))) v
  have hb : BDisc (fun t => dirDerivWithin univ v (c t).site (p t)) ‖v‖ := by
    refine Disc.bdisc ?_ (fun _ ht => (h.good ht).deriv ..)
    simpa only [dirDerivWithin_univ, fderiv_comp_add_right, zero_add] using hd
  simpa only [sub_zero, hp.center] using hb.norm_sub_le hz (y := 0) (by simp)

private lemma approx (h : Plot c r) {z} (hz : ‖z‖ < 1)
    {x a b : Lab} (ha : ‖a - x‖ ≤ ‖z‖ * r) (hb : ‖b - x‖ ≤ ‖z‖ * r) :
    ‖(c z).site b - (c z).site a - fderiv 𝓡 (c 0).site x (b - a)‖ ≤
      ‖z‖ * ‖b - a‖ := by
  rw [← dirDerivWithin_univ]
  apply (h.good hz).reg.approx_sub isOpen_univ (fun _ _ => trivial)
  intro t ht; refine h.approx_d hz ?_ _
  rw [← dist_eq_norm, ← mem_closedBall] at ha hb ⊢
  exact segment_closedBall ha hb ht

private lemma correction (h : Plot c r)
    {x} (hx : 1 ≤ (c 0).level x) {y} (hy : WDisc ((c 0).site x) r y)
    {p} (hp : WDisc x r p) :
    ∃ q, WDisc x r q ∧ ∀ z : 𝓡, ‖z‖ < 1 → ∀ u, ‖u - x‖ ≤ ‖z‖ * r → (c z).site u = y z →
      ‖u - q z‖ ≤ ‖z‖ * ‖u - p z‖ := by
  let L := fderiv 𝓡 (c 0).site x
  let T := LinearEquiv.ofBijective L.toLinearMap (h.center.bijective hx)
  let R := T.symm.toLinearMap.toContinuousLinearMap
  have e v : L (R v) = v := T.apply_symm_apply v
  have iso v : ‖L v‖ = ‖v‖ := by unfold L; rw [← dirDerivWithin_univ]; exact h.center.iso hx v
  let w z := y z - (c z).site (p z)
  have hs := h.site hp
  have dw : WDisc 0 r w := by
    refine ⟨sub_eq_zero.mpr (hy.center.trans hs.center.symm), hy.disc.sub hs.disc, ?_⟩
    intro z hz; rw [sub_zero]
    simpa only [sub_sub_sub_cancel_right] using um_sub (hy.width hz) (hs.width hz)
  have dR := dw.map_unit R fun v => by rw [← iso (R v), e]
  rw [map_zero] at dR
  refine ⟨fun z => p z + R (w z), (add_zero x) ▸ hp.add dR, ?_⟩
  intro z hz u hu he
  dsimp only
  rw [← iso, ← sub_sub, map_sub, e, norm_sub_rev]
  unfold w
  rw [← he]
  exact h.approx hz (hp.lipschitz hz) hu

lemma lift (h : Plot c r) {x} (hx : 1 ≤ (c 0).level x)
    {y} (hy : WDisc ((c 0).site x) r y) :
    ∃ p, WDisc x r p ∧ ∀ z : 𝓡, ‖z‖ < 1 → (c z).site (p z) = y z := by
  have lift_one z (hz : ‖z‖ < 1) :
      ∃ a, (c z).site a = y z ∧ ‖a - x‖ ≤ ‖z‖ * r := by
    have d : ‖y z - (c z).site x‖ ≤ ‖z‖ * r := by
      have hs := h.site (.const x h.pos.le)
      simpa only [sub_sub_sub_cancel_right] using um_sub (hy.lipschitz hz) (hs.lipschitz hz)
    have hx' : 1 ≤ (c z).level x := by rwa [h.level hz]
    obtain ⟨a, ha, m⟩ := (h.good hz).reach hx'
      (d.trans_lt ((mul_lt_of_lt_one_left h.pos hz).trans_le h.small))
    exact ⟨a, ha, m.trans d⟩
  choose! p hp d using lift_one
  have m z hz := (d z hz).trans (mul_le_of_le_one_left h.pos.le hz.le)
  refine ⟨p, ⟨by simpa [sub_eq_zero] using d 0 (by simp), ?_, m⟩, hp⟩
  have app (n : ℕ) :
      ∃ q, WDisc x r q ∧ ∀ z : 𝓡, ‖z‖ < 1 → ‖p z - q z‖ ≤ ‖z‖ ^ n := by
    induction n with
    | zero =>
      refine ⟨_, .const x h.pos.le, fun z hz => ?_⟩
      simpa only [pow_zero] using (m z hz).trans h.small
    | succ n ih =>
      obtain ⟨q, hq, herr⟩ := ih
      obtain ⟨q', hq', hc⟩ := h.correction hx hy hq
      refine ⟨q', hq', fun z hz => ?_⟩
      rw [pow_succ']
      exact (hc z hz _ (d z hz) (hp z hz)).trans
        (mul_le_mul_of_nonneg_left (herr z hz) (norm_nonneg _))
  choose q hq herr using app
  refine Disc.of_tendsto (l := atTop) (fun n => (hq n).disc) fun z hz =>
    tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (norm_sub_rev ..).trans_le (herr n z hz))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz)

lemma push [ModelVectorSpace Y Y₀] (h : Plot c r)
    {f : 𝓡 → Lab → Y} (hf : ∀ z, ‖z‖ < 1 → (c z).Ink (f z))
    (hd : ∀ x p, WDisc x r p → Disc fun z => f z (p z))
    {w y} (hy : WDisc w r y) :
    Disc (fun z => (c z).push (f z) (y z)) := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  by_cases hall : ∀ z, ‖z‖ < 1 → (c z).push (f z) (y z) = 0
  · exact (Disc.const 0).congr fun z hz => (hall z hz).symm
  push Not at hall
  obtain ⟨a, ha, hn⟩ := hall
  obtain ⟨x, hx, e, _⟩ := (hf _ ha).on hn
  rw [h.level ha] at hx
  have near : ‖w - (c 0).site x‖ < 1 := by
    have s := (h.site (.const x h.pos.le)).lt h.pos ha
    change ‖(c a).site x - _‖ < r at s
    rw [e] at s
    exact (um_trans_lt (um_symm_lt (hy.lt h.pos ha)) s).trans_le h.small
  obtain ⟨u, rfl, d⟩ := h.center.reach (one_le_two.trans hx) near
  have clear {v} (hv : ‖v - x‖ < 1) : 1 ≤ (c 0).level v :=
    (h.center.move' hv (by rwa [one_add_one_eq_two])).le
  obtain ⟨p, hp, e⟩ := h.lift (clear (d.trans_lt near)) hy
  refine (hd _ _ hp).congr fun z hz => ?_
  rw [← e z hz]
  symm; apply (hf _ hz).eval (h.good hz)
  rw [h.level hz]
  exact clear (um_trans_lt ((hp.lt h.pos hz).trans_le h.small) (d.trans_lt near))

end Plot
end
end HarmonicTransfer.FoldingLayer.DeckChart

end

end OAI.MathematicalPhysics.NavierStokes
