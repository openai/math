module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import Mathlib.Analysis.Real.Pi.Bounds

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path.HalfPress
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix.HalfLaurent
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfCylinderAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Symbols on the source patch

Chunk cutoffs, Laurent coefficients, frequency support, interaction
with beam plateaus. W is an auxiliary symbol of the left-action
calculation. The key algebra is `via_right` / `via_left` at the end.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix

set_option autoImplicit false

open scoped Dominance Est

open Beam Beam.Path Roll Root Semi Tay.Component
open Filter Topology
open scoped Accelerate
set_option synthInstance.maxSize 512 -- large Pi spaces

/-! ### Cylinder frequencies and plateau radius -/

section
variable [Trial]

lemma covector_tail (z ζ : X 4) : (covector z ζ).tail = ζ.tail := by
  funext i
  simp [covector, X.tail, dir, dotProduct]

lemma covector_neg (z ζ : X 4) : covector z (-ζ) = -covector z ζ := by
  funext i
  simp [covector]

lemma recover_time (z ζ : X 4) :
    c * covector z ζ 0 = ζ 0 - C (z 0) * (z.tail ⬝ᵥ ζ.tail) := by
  rw [covector, dotProduct_comm]
  simp only [dir, ite_eq_left, smul_dotProduct, smul_eq_mul]
  rw [mul_inv_cancel_left₀ c_pos.ne', X.dot_tail]
  simp [smul_dotProduct, sub_eq_add_neg]

lemma root_covector (z ζ : X 4) (g : Met) :
    root (g (pun z)) (covector z ζ) = rootP g (z, ζ.tail) := by
  rw [root, covector_tail]; rfl

lemma gap_cylinder (z ζ : X 4) (g : Met) :
    c * gap (g (pun z)) (covector z ζ) = ζ 0 + Roll.h g (z, ζ.tail) := by
  rw [gap, root_covector, mul_sub, recover_time, h_root]
  ring

end

section
open scoped Sat.Tactic
variable [Run]
attribute [local instance] Run.curr

lemma covector_f {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Axes P ι]
    {x : ℋ P} {z ζ : ℋ (P → X 4)}
    (hz : Fresh x z) (hζ : Fresh x ζ) (hl : Ev (Large (z x))) :
    Fresh x (fun y => covector (z y) (ζ y)) := by
  unfold covector
  apply Gauge.Sym.pi
  exact fun a => hζ.dot (hz.thenDo (dir_f hl a))

/-- Full frequency map preserves magnitude exponent zero. -/
lemma covector_mag {z ζ : ℋ (X 4)} (hl : Ev (Large z)) (hm : N.Mag 0 ζ) :
    N.Mag 0 (covector z ζ) := by
  refine ⟨Scale.Bd.zero_iff.mpr (covector_f (.const (large_soft hl))
    (Fresh.id (Scale.Bd.zero_iff.mp hm.1)) hl).val, ?_⟩
  have hx : N.g.Dom (covector z ζ) ‖covector z ζ‖ := by dominance only
  have ht : N.g.Dom ζ.tail ‖covector z ζ‖ := by
    simpa only [covector_tail] using hx.tail
  have h : N.g.Dom ζ ‖covector z ζ‖ := by
    refine Gauge.Dom.pi fun i => ?_
    cases i using Fin.cases
    · have h₁ := (Scale.Bd.zero_iff.mp c_mag.1).mul (hx.coord 0)
      have h₂ := (C_sym (z 0)).val.mul ((large_soft hl).tail.dot ht)
      simp only [one_mul] at h₁ h₂
      exact (h₁.add h₂).congr (by evt []; rw [recover_time, sub_add_cancel])
    · exact ht.coord _
  dominance only [hm, h]

lemma belt_mag {ζ : ℋ (X 4)} (h : Ev (belt ζ)) : N.Mag 0 ζ := by
  have hlo : Ev (1/2 ≤ ‖ζ‖) := h.mono And.left
  have hhi : Ev (‖ζ‖ ≤ 2) := h.mono And.right
  dominance only [hlo, hhi]

lemma covers_pow (a : ℝ) (ha : 0 < a) : Ev (Covers (N.val ^ a)) := by
  simp only [Covers, Ev.forall_iff, Ev.imp_iff]
  intro z ζ hz hζ e he hs hr
  have hb : InBank e := ⟨he, fun b => b ^ (0.01:ℝ), hs⟩
  have hm := covector_mag hz (belt_mag hζ)
  have hw : Lens (covector z ζ) (fun _ => e) (fun y => y) :=
    ⟨hb, .const hb.safe.dom, .id (Scale.Bd.zero_iff.mp hm.1), hm⟩
  have hn := (hw.morning_zone ((Ev.imp_iff.mpr hr).mono fun h => subset_tsupport _ h)).hard.len
  simp only [covector_tail] at hn
  evt [hn.1 a ha, hn.2 (-a) (neg_neg_of_pos ha)] with h1 h2
  simp only [Real.norm_of_nonneg (len_nonneg _)] at h1 h2
  exact ⟨by rwa [← Real.rpow_neg (show 0 ≤ N.val from (Real.exp_pos _).le)], h1⟩

omit [Run] in
lemma radius_bound [Trial] (r : ℝ) (hr : 1 ≤ r) (hc : Covers r) :
    Covers radius ∧ radius ≤ 1+r := by
  let s := {x | 1 ≤ x ∧ Covers x}
  have hm : r ∈ s := ⟨hr, hc⟩
  have hb : BddBelow s := ⟨1, fun _ h => h.1⟩
  constructor
  · obtain ⟨x, hx, hl⟩ := exists_lt_of_csInf_lt (show s.Nonempty from ⟨_, hm⟩)
      (show sInf s < 1+sInf s by linarith)
    have hx' : x ≤ radius := hl.le.trans (le_max_right ..)
    have hp : 0 < x := zero_lt_one.trans_le hx.1
    intro z ζ hz hζ e he hs hr
    have h := hx.2 z ζ hz hζ e he hs hr
    exact ⟨(inv_anti₀ hp hx').trans h.1, h.2.trans hx'⟩
  exact max_le (by linarith) (by linarith only [csInf_le hb hm])

omit [Run] in
lemma one_radius [Trial] : 1 ≤ radius := le_max_left ..

/-- Our radius covers spatial frequencies on the source morning piece; still soft. -/
lemma radius_facts : Ev (Covers radius) ∧ Soft radius := by
  obtain ⟨r, hr, hs, hc⟩ := soft_choice (fun r => Ev (Covers r)) (by sati) covers_pow
  have h : Ev (Covers radius ∧ radius ≤ 1+r) := by
    evt [hr, hc]
    exact radius_bound _ hr hc
  obtain ⟨hc, hb⟩ := Ev.and_iff.mp h
  refine ⟨hc, ?_⟩
  unfold Soft at hs ⊢
  dominance only [hb, hs, show Ev (1 ≤ radius) from Ev.all one_radius]

end

attribute [local instance] Run.curr
open Gauge

open Set

/-! ### Chunk cutoffs and times -/

section
variable [Trial]

lemma side_zero {x} (h : x ≤ d) : side x = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ d_pos).mpr (by simpa)))

lemma side_one {x} (h : 2*d ≤ x) : side x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [(le_div_iff₀ d_pos).mpr h])

lemma split_over {j x} (h : split j x ≠ 0) : x ∈ j.over := by
  have hp := d_pos
  cases j with
  | center =>
    simp only [split] at h
    constructor
    · by_contra! ht
      exact h (by rw [side_zero (by linarith), side_one (by linarith)]; ring)
    · by_contra! ht
      exact h (by rw [side_one (by linarith), side_zero (by linarith)]; ring)
  | right =>
    exact le_of_not_ge fun ht => h (side_zero ht)
  | left =>
    change x ≤ -d
    exact le_of_not_ge fun ht => h (side_zero (neg_le.mp ht))

omit [Trial] in
lemma sum_chunks {A : Type} [AddCommMonoid A] (f : Chunk → A) :
    ∑ j ∈ chunks, f j = f .center + (f .right + f .left) := by
  simp [chunks]

lemma paper_sum (z) : ∑ j ∈ chunks, paper j z = source z := by
  simp only [sum_chunks, paper, split]
  ring

/-- Mask to working times for defect cancellation. For right, e.g., we want the
mask on from earliest source time onward (`off_work`). -/
def work (j : Chunk) (z : X 4) : ℝ :=
  match j with
  | .center => 1
  | .right => side (2 * Roll.q (z 0))
  | .left => side (-2 * Roll.q (z 0))

lemma work_tsu (j : Chunk) :
    tsupport (work j) ⊆ {z | Roll.q (z 0) ∈ j.working} := by
  refine closure_minimal ?_ (IsClosed.preimage (show Continuous (fun z : X 4 => Roll.q (z 0)) by
      unfold Roll.q; fun_prop) ?_)
  · intro z h
    change _ ≠ 0 at h
    cases j with
    | center => trivial
    | right =>
      change d/2 ≤ _
      exact le_of_not_ge fun ht => h (side_zero (by linarith))
    | left =>
      change _ ≤ -(d/2)
      exact le_of_not_ge fun ht => h (side_zero (by linarith))
  · cases j <;> simp [Chunk.working, isClosed_Ici, isClosed_Iic]

lemma off_work {j z} (h : work j z ≠ 1) {t} (ht : t ∈ uIcc (launch j) (z 0)) :
    Roll.q t ∉ j.over := by
  have hp := d_pos
  rw [mem_uIcc] at ht
  cases j with
  | center => exact (h rfl).elim
  | right =>
    intro he
    change d ≤ Roll.q t at he
    apply h
    apply side_one
    rcases ht with h' | h'
    · linarith only [he, q_strictMono.monotone h'.2]
    · have hx := q_strictMono.monotone h'.2
      simp [launch, q_zero] at hx
      linarith only [hx, he, hp]
  | left =>
    intro he
    change Roll.q t ≤ -d at he
    apply h
    apply side_one
    rcases ht with h' | h'
    · have hx := q_strictMono.monotone h'.1
      simp [launch, q_zero] at hx
      linarith only [hx, he, hp]
    · linarith only [he, q_strictMono.monotone h'.1]

omit [Trial] in
lemma launch_abs (j) : |launch j| ≤ 2.6 := by cases j <;> norm_num [launch]

lemma launch_not {j : Chunk} {z} (h : Region z) (ht : Roll.q (z 0) ∈ j.over) :
    z 0 ≠ launch j := by
  intro hz
  have hp := d_pos
  have h₀ := h.time
  rw [hz] at ht h₀
  cases j with
  | center => norm_num [launch] at h₀
  | right => simp [launch, q_zero, Chunk.over, hp.not_ge] at ht
  | left =>
    change Roll.q 0 ≤ -d at ht
    linarith only [ht, q_zero, hp]

def Hub (z : X 4) : Prop := len (pun z) ∈ Icc (1/3) 3

lemma source_hub : tsupport source ⊆ {z | Hub z} := by
  apply closure_minimal _
    (isClosed_Icc.preimage (continuous_len.comp pun_contDiff.continuous))
  intro z hz
  have h := DSS.tsupport_χ (subset_tsupport _
    (show DSS.χ (pun z) ≠ 0 from fun he => hz (by simp [source, he])))
  change len (pun z) ∈ Icc _ _
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

lemma paper_hub (j) : tsupport (paper j) ⊆ {z | Hub z} :=
  tsupport_mul_subset_left.trans source_hub

lemma paper_over {j z} (hp : paper j z ≠ 0) : Roll.q (z 0) ∈ j.over :=
  split_over (fun h => hp (mul_eq_zero_of_right _ h))

end

section
variable [Run]

lemma hub_region : Ev (∀ z, Hub z → Region z) := by
  evt [region_unit] with h
  exact fun _ hz => h _ ⟨by linarith only [hz.1], by linarith only [hz.2]⟩

lemma zone_region (n) : Ev (∀ z, Region z → zone n z = 1) := by
  evt [zone_spec n] with h
  exact fun _ hz => (h.2.2.1 _ hz).self_of_nhds

lemma hub_q {z : ℋ (X 4)} (hz : Ev (Hub z)) :
    N.Bd 0 (Roll.q (z 0)) := by
  have hx : Ev (‖Roll.q (z 0)‖ ≤ 3) := hz.mono fun hz =>
    calc ‖Roll.q (z 0)‖ = ‖pun z 0‖ := by simp [pun]
      _ ≤ ‖pun z‖ := norm_le_pi_norm _ _
      _ ≤ _ := (norm_le_len _).trans hz.2
  dominance only [hx]

lemma hub_large {z : ℋ (X 4)} (hz : Ev (Hub z)) : Ev (Large z) :=
  (hub_region.and hz).mono fun h => (h.1 _ h.2).large

lemma source_f (z : ℋ (X 4)) : Fresh z source := by
  apply Fresh.of_tsupport
  intro hx
  have hz : Ev (Hub z) := hx.mono fun h => source_hub h
  have hp : Fresh z pun :=
    (pun_sym (hub_large hz)).mono (Scale.Bd.zero_iff.mp (S_mag (hub_q hz)).1)
  unfold source
  apply Fresh.pow
  have hs := (Gauge.Safe.const (G := N.g) (Set.mem_univ (3:ℝ))).of_norm_le
    (hz.mono fun hz => (norm_le_len (pun z)).trans hz.2)
  exact hp.smooth (fun _ _ => DSS.window_χ.smooth.contDiffAt) hs

lemma q_mask {z : ℋ (X 4)} (hz : Soft z) (a : ℝ) (ha : a ≠ 0) :
    Fresh z (fun y => side (a * Roll.q (y 0))) := by
  have hc : Ev (ContinuousAt (fun y : X 4 => a * Roll.q (y 0)) z) := by
    evt []
    unfold Roll.q
    apply Continuous.continuousAt
    fun_prop
  by_cases h₁ : Ev (a * Roll.q (z 0) < d)
  · apply (Fresh.fixed (0:ℝ)).congr
    evt [hc, h₁]
    filter_upwards [hc.eventually (gt_mem_nhds h₁)] with x hx using side_zero hx.le
  by_cases h₂ : Ev (2*d < a * Roll.q (z 0))
  · apply (Fresh.fixed (1:ℝ)).congr
    evt [hc, h₂]
    filter_upwards [hc.eventually (lt_mem_nhds h₂)] with x hx using side_one hx.le
  have h₃ : N.Bd 0 (Roll.q (z 0)) := by
    dominance only [Ev.not_iff.mpr h₁, Ev.not_iff.mpr h₂, d_mag, ha,
      show Ev (0 < d) from Ev.all d_pos]
  have hq : Fresh (z 0) Roll.q :=
    (q_sym _).mono (Scale.Bd.zero_iff.mp (S_mag h₃).1)
  unfold side
  est [Fresh.id hz, hq, Fresh.const (x := z) (Scale.Bd.zero_iff.mp d_mag.1)]
  exact d_mag.2

lemma paper_f (j) (z : ℋ (X 4)) : Fresh z (paper j) := by
  apply (source_f z).masked
  intro ha
  have hz := large_soft (hub_large (ha.mono fun h => source_hub h))
  have hp := q_mask hz 1 one_ne_zero
  have hm := q_mask hz (-1) (by norm_num)
  simp only [one_mul, neg_mul] at hp hm
  cases j
  · exact ((Fresh.fixed _).sub hp).sub hm
  · exact hp
  · exact hm

lemma work_f (j) {z : ℋ (X 4)} (hz : Soft z) : Fresh z (work j) := by
  cases j
  · exact Fresh.fixed _
  · exact q_mask hz 2 (by norm_num)
  · exact q_mask hz (-2) (by norm_num)

end

/-! ### Spacetime symbol bundle -/

section
variable [Trial]

abbrev Cue := ℝ × ((Column → Mat 4) × (Column → Polar → ℝ) × (Column → Polar → ℝ))

/-- Bundle together unmasked symbols. For joint estimates below, we factor
through this map with one extra metric argument. -/
def cues (z ζ : X 4) (e : Mat 4) : Cue :=
  let ξ := covector z ζ
  let b := (u z ^ 2)⁻¹
  let P := frame e ξ.tail
  let M := morning e ξ
  ( rise e ξ,
    fun a => b • route e ξ a,
    M • (fun a i => (w z)⁻¹ * c * b * P i a.1 a.2),
    M • (fun a i => (w z)⁻¹ * Tay.dot (P i) (secant e ξ (unit a))) )

def page (j : Chunk) (p : Stage) : ℝ := paper j p.1 * domeRing p.2

def folder (j : Chunk) (g : Met) (p : Stage) : Cue :=
  page j p • cues p.1 p.2 (g (pun p.1))

/-- Masked periodic symbols. Cf. `script_eq`. -/
def script (j : Chunk) (g : Met) (p : Stage) : Cue :=
  folder j g (torCell p.1, p.2)

/-- Symbol W for the left action calculation. -/
def slips (j : Chunk) (g : Met) (p : Stage) (a : Column) (i : Polar) : ℝ :=
  let z := torCell p.1
  let e := g (pun z)
  let ξ := covector z p.2
  address j p * (morning e ξ * ((w z)⁻¹ *
    Tay.dot (frame e ξ.tail i) (secant e ξ (unit a))))

lemma script_eq (j : Chunk) (g : Met) (p : Stage) :
    script j g p = (claim j g p, direct j g p, via j g p, slips j g p) := rfl

lemma script_zero {j : Chunk} (g) {p} (h : address j p = 0) :
    claim j g p = 0 ∧ direct j g p = 0 ∧ via j g p = 0 ∧ slips j g p = 0 := by
  have hz : script j g p = (0, 0, 0, 0) := by
    have h' : page j (torCell p.1, p.2) = 0 := h
    rw [script, folder, h', zero_smul]
    rfl
  simpa only [script_eq, Prod.mk.injEq] using hz

lemma address_mem {j p} (h : address j p ≠ 0) :
    paper j (torCell p.1) ≠ 0 ∧ belt p.2 :=
  ⟨left_ne_zero_of_mul h, domeRing_loc (right_ne_zero_of_mul h)⟩

lemma page_support {j p} (hp : p ∈ tsupport (page j)) :
    Hub p.1 ∧ belt p.2 := by
  refine closure_minimal ?_
    (((isClosed_Icc.preimage
      (continuous_len.comp pun_contDiff.continuous)).preimage continuous_fst).inter
      (isClosed_Icc.preimage (continuous_norm.comp continuous_snd))) hp
  intro p h
  change paper j p.1 * domeRing p.2 ≠ 0 at h
  exact ⟨paper_hub j (subset_tsupport _ (left_ne_zero_of_mul h)),
    domeRing_loc (right_ne_zero_of_mul h)⟩

lemma claim_pair (j g z ζ) :
    claim j g (z, ζ) + claim j g (z, -ζ) = address j (z, ζ) := by
  simp only [claim, address, domeRing_neg, covector_neg]
  rw [← mul_add, rise_pair, mul_one]

end

variable [Run]

lemma page_f (j) (p) : Fresh p (page j) :=
  Fresh.mul ((paper_f j p.1).comp (x := p) (f := Prod.fst) (fixed_fits (.fst ℝ _ _) p))
    ((domeRing_sym p.2).comp (x := p) (f := Prod.snd) (fixed_fits (.snd ℝ _ _) p))

lemma cues_f {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Axes P ι]
    {x : ℋ P} {z ζ : ℋ (P → X 4)} {e : ℋ (P → Mat 4)}
    (hz : Fresh x z) (hζ : Fresh x ζ) (he : Fresh x e)
    (hHub : Ev (Hub (z x))) (hm : N.Mag 0 (ζ x)) (hb : InBank (e x)) :
    Fresh x (fun y => cues (z y) (ζ y) (e y)) := by
  have hl := hub_large hHub
  have L : Lens x e (fun y => covector (z y) (ζ y)) :=
    ⟨hb, he, covector_f hz hζ hl, covector_mag hl hm⟩
  have hu : Fresh x (fun y => (u (z y) ^ 2)⁻¹) :=
    ((hz.thenDo (u_sym hl)).pow 2).inv (by dominance only [u_mag hl])
  have hm := w_mag (hub_q hHub)
  have hw : Fresh x (fun y => (w (z y))⁻¹) :=
    (hz.thenDo ((w_sym _).mono (Scale.Bd.zero_iff.mp hm.1))).inv hm.2
  dsimp only [cues]
  refine L.rise_f.pair (Fresh.pair ?_ (Fresh.pair
    (L.morning_f.masked ?_) (L.morning_f.masked ?_)))
  · exact Sym.pi fun a => hu.smul (L.route_f a)
  · intro ha
    est [(L.morning_zone ha).frame_f, Fresh.const (x := x) (Scale.Bd.zero_iff.mp c_mag.1)]
  · intro ha
    have H := L.morning_zone ha
    unfold Tay.dot
    est [H.frame_f, fun a => H.secant_f (Fresh.fixed (unit a))]

lemma folder_f {g : ℋ Met} (hg : Climate g) (j) (p) : Fresh p (folder j g) := by
  apply (page_f j p).masked
  intro ha
  obtain ⟨hz, hζ⟩ := Ev.and_iff.mp (ha.mono fun h => page_support h)
  have hl := hub_large hz
  have hm := belt_mag hζ
  have hs : Soft p := (large_soft hl).prodMk (Scale.Bd.zero_iff.mp hm.1)
  have h₀ := (Fresh.id hs).fst
  exact cues_f h₀ (Fresh.id hs).snd
    (h₀.thenDo (hg.metric_sym hl)) hz hm (hg.banked (hl.mono Large.ne))

lemma folder_supp (j) :
    Ev (∀ g p, 2.5 < ‖p.1‖ → folder j g p = 0) := by
  evt [hub_region] with h
  intro g p hp
  have hz : page j p = 0 := by
    by_contra hz
    exact hp.not_ge (h _ (page_support (subset_tsupport _ hz)).1).large.norm_le
  rw [folder, hz, zero_smul]

lemma script_f {g : ℋ Met} (hg : Climate g) (j) (p) : Fresh p (script j g) :=
  cell_air (Ev.all (show 2.5 < Real.pi by linarith [Real.pi_gt_three]))
    ((folder_supp j).mono fun h => h g)
    (folder_f hg j _)

/-! ### Symbol summaries -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Slow and supported in the fixed shell. -/
structure Film (a : ℋ (Stage → E)) : Prop where
  slow : Semi.Slow 0 a
  supp : Ev (∀ p, ¬ belt p.2 → a p = 0)

namespace Film

lemma clm {a : ℋ (Stage → E)} (h : Film a) (L : E →L[ℝ] F) :
    Film (fun p => L (a p)) :=
  ⟨h.slow.clm L, h.supp.mono fun h p hp => by rw [h p hp, map_zero]⟩

lemma left {a : ℋ (Stage → E × F)} (h : Film a) :
    Film (fun p => (a p).1) := h.clm (.fst ℝ E F)

lemma right {a : ℋ (Stage → E × F)} (h : Film a) :
    Film (fun p => (a p).2) := h.clm (.snd ℝ E F)

lemma apply {κ : Type} [Fintype κ] {a : ℋ (Stage → κ → E)}
    (h : Film a) (i : κ) : Film (fun p => a p i) :=
  h.clm (.proj i)

lemma boxed {a : ℋ (Stage → E)} (h : Film a) {ε : ℋ ℝ} {p} (he : WaveLen ε p) :
    Boxed ε (spanBox ε) a where
  slow := h.slow
  wrapped := wrapped_grid he.pos (Dom.const _)
    (h.supp.mono fun h y hy x => h _ (fun hh => hy.not_ge hh.2))
  hard y hn := by
    have hy : Ev (¬ belt y) := Ev.not_iff.mpr fun h => hn (belt_mag h)
    exact (h.supp.and hy).mono fun h x => h.1 _ h.2
  card := grid_card_modt (he.pos.mono fun h => by positivity) (by dominance only [he.mag])

end Film
end

/-- Spacetime shell symbols are film (periodic, slow, shell support). -/
lemma films {g : ℋ Met} (hg : Climate g) (j : Chunk) :
    Film (claim j g) ∧ Film (direct j g) ∧ Film (via j g) ∧ Film (slips j g) := by
  have f : Film (fun p => script j g p) := by
    refine ⟨⟨?_, fun p _ => (breeze_zero _ _).mpr (script_f hg j p)⟩, ?_⟩
    · evt []
      intro ζ x k
      simp only [script, torCell_per x k]
    · evt []
      intro p hp
      have he : page j (torCell p.1, p.2) = 0 := by
        by_contra hx
        exact hp (page_support (subset_tsupport _ hx)).2
      rw [script, folder, he, zero_smul]
  simp only [script_eq] at f
  exact ⟨f.left, f.right.left, f.right.right.left, f.right.right.right⟩

lemma film_shell : Film (fun p => domeRing p.2) := by
  refine ⟨⟨Ev.all fun _ _ _ => rfl, ?_⟩,
    Ev.all fun p h => by_contra fun hx => h (domeRing_loc hx)⟩
  intro p hp
  exact (breeze_zero _ _).mpr
    ((domeRing_sym p.2).comp (f := Prod.snd) (fixed_fits (.snd ℝ _ _) p))

omit [Run] in
lemma room_lt : (2.5 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]

lemma paper_ribbon (j) : Ribbon 0 (tile (paper j)) where
  per := Ev.all (tile_per _)
  calm x := by
    refine (breeze_zero _ _).mpr (sym_tile ?_ (paper_f _ _))
    evt [hub_region] with h
    exact fun z hz => (h _ (paper_hub _ hz)).large.norm_le.trans_lt room_lt

attribute [local instance] matAxes

/-! ### Joint continuity -/

omit [Run] in
lemma cell_continuous {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → X 4 → B} (hf : Continuous (Function.uncurry f))
    {b : B} (hs : ∀ a x, 2.5 < ‖x‖ → f a x = b) :
    Continuous (fun t : A × X 4 => f t.1 (torCell t.2)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : Continuous (fun t : A × X 4 => f t.1 (t.2 + (torCell x.2 - x.2))) :=
    hf.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
  refine hc.continuousAt.congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually (torCell_local room_lt x.2)]
    with t ht
  rcases ht with ht | ⟨h, k⟩
  · rw [ht]
  · rw [hs _ _ h, hs _ _ k]

omit [Run] in
lemma cell_joint {A B P : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace P]
    {f : A → X 4 × P → B} (hf : Continuous (Function.uncurry f))
    {b : B} (hs : ∀ a x, 2.5 < ‖x.1‖ → f a x = b) :
    Continuous (fun t : A × (X 4 × P) => f t.1 (torCell t.2.1, t.2.2)) := by
  have h := cell_continuous (b := b)
    (f := fun t : A × P => fun z => f t.1 (z, t.2))
    (hf.comp (continuous_fst.fst.prodMk
      (continuous_snd.prodMk continuous_fst.snd))) (fun t x => hs _ (x, t.2))
  exact h.comp ((continuous_fst.prodMk continuous_snd.snd).prodMk continuous_snd.fst)

lemma script_continuous {A : ℋ Type} [∀ [Cur], TopologicalSpace A] [∀ [Cur], Nonempty A]
    {g : ℋ (A → Met)} (hg : ∀ a : ℋ A, Climate (g a)) (hc : JMet g)
    (j : Chunk) :
    Ev (Continuous (Function.uncurry fun a => direct j (g a)) ∧
        Continuous (Function.uncurry fun a => via j (g a))) := by
  have hf : Ev (Continuous (Function.uncurry fun a => folder j (g a))) := by
    simp only [continuous_iff_continuousAt, Ev.forall_dep]
    intro t
    by_cases h : Ev (t.2 ∈ tsupport (page j))
    swap
    · evt [Ev.not_iff.mpr h] with h
      apply (continuous_const (y := 0)).continuousAt.congr
      filter_upwards [continuous_snd.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp h)]
        with y hy
      rw [Function.uncurry_apply_pair, folder, hy, Pi.zero_apply, zero_smul]
    obtain ⟨hz, hζ⟩ := Ev.and_iff.mp (h.mono fun ht => page_support ht)
    have hl := hub_large hz
    have hm := belt_mag hζ
    have hb := (hg t.1).banked (hl.mono Large.ne)
    have hs : Soft t.2 := (large_soft hl).prodMk (Scale.Bd.zero_iff.mp hm.1)
    have hi := Fresh.id (hs.prodMk hb.safe.dom)
    have he := cues_f hi.fst.fst hi.fst.snd hi.snd hz hm hb
    evt [hl, he.cont, hc 0, (page_f j t.2).cont] with hl he hc hp
    have hu := hc t.1 (pun t.2.1) hl.ne
    apply (hp.comp continuous_snd.continuousAt).smul
    refine he.comp (f := fun y : A × Stage => (y.2, g y.1 (pun y.2.1))) ?_
    refine continuous_snd.continuousAt.prodMk ?_
    exact hu.continuousAt.comp (f := fun y : A × Stage => (y.1, pun y.2.1))
      (continuous_fst.prodMk (pun_contDiff.continuous.comp continuous_snd.fst)).continuousAt
  evt [hf, folder_supp j] with hf hs
  have h' : Continuous (fun t : A × Stage => script j (g t.1) t.2) :=
    cell_joint hf (fun a => hs (g a))
  simp only [script_eq] at h'
  exact ⟨h'.snd.fst, h'.snd.snd.fst⟩

/-! ### The shell Press -/

lemma radius_good : Radius radius :=
  ⟨Ev.all one_radius, Scale.Bd.zero_iff.mpr radius_facts.2⟩

lemma width_good : Radius width := by
  refine ⟨radius_good.pos.mono (fun h => h.trans (le_max_left ..)), ?_⟩
  unfold width
  dominance only [spread_bd radius_good.bd, radius_good.bd]

omit [Run] in
lemma band_mono {r s : ℝ} (h : 1 ≤ r) (le : r ≤ s) : band r ⊆ band s :=
  fun _ hx => ⟨(inv_anti₀ (zero_lt_one.trans_le h) le).trans hx.1, hx.2.trans le⟩

lemma play {g : ℋ Met} (hg : Climate g) (j : Chunk) :
    Play width (deck j g) := by
  obtain ⟨ha, -, hs, -⟩ := hg.plateau_spec j radius_good.pos radius_good.bd
  refine ⟨width_good, cloud_climate hg, cloud_climate hg, ha,
    fun _ => Sym.zero, fun _ => Sym.zero, ?_⟩
  evt [hs, hg.spread_plateau j radius_good.pos radius_good.bd] with hs hw
  intro p hp
  refine ⟨notMem_tsupport_iff_eventuallyEq.mp (fun ht => hp ?_), EventuallyEq.refl .., EventuallyEq.refl ..⟩
  exact ⟨hs _ ht, band_mono (one_le_spread _) (le_max_right ..) (hw _ ht)⟩

variable {ε : ℋ ℝ} {r : ℝ} {g : ℋ Met}

lemma size_big (he : WaveLen ε r) : Ev (4*width + 1 ≤ ε * size ε) := by
  evt [he.pos, width_good.pos] with hp hw
  exact le_trans (by linarith) ((div_le_iff₀' hp).mp (Nat.le_ceil (20*width/ε)))

lemma size_bd (he : WaveLen ε r) : N.Bd r (Nat.cast (R := ℝ) (size ε)) := by
  have h : Ev (0 ≤ (size ε : ℝ)) := by evt []; positivity
  have le : Ev ((size ε : ℝ) ≤ 20*width / ε + 1) := by
    evt [he.pos, width_good.pos] with hp hw
    have : 0 < width := zero_lt_one.trans_le hw
    exact (Nat.ceil_lt_add_one (by positivity)).le
  dominance only [he.mag, he.exponent, width_good.bd, h, le]

lemma press (he : WaveLen ε r) (hg : Climate g) (j : Chunk) :
    Press (size ε) ε (ε^2) width (deck j g) (spool j g ε) := by
  have hp := play hg j
  refine ⟨hp, ⟨he.pos, he.soft, ?_, Dom.refl⟩, ?_, size_big he, ?_, hp.reel_room⟩
  · dominance only [he.mag, he.exponent]
  · dominance only [he.mag, size_bd he]
  · intro p
    simp only [spool, sub_self]
    exact Sym.zero

/-- Beam defect estimate at working times; only amplitude transport needed. -/
lemma clean (he : WaveLen ε r) (hg : Climate g) (j : Chunk)
    (i : ℋ (Slot (size ε))) (z : ℋ (X 4)) (hw : Ev (Roll.q (z 0) ∈ j.working)) :
    Air z (ε^2) (defect ε g g (spool j g ε) i) := by
  have hp := play hg j
  have h₁ := (hg.plateau_spec j radius_good.pos radius_good.bd).2.2.2.1 (z, η ε i) hw (-r)
  have cost : N.g.Dom (N.val ^ (-r)) (ε^2 / ε) := by dominance only [he.mag]
  have cost₂ : N.g.Dom (1 : ℋ ℝ) (ε^2 / ε^2) := by dominance only [he.mag]
  have ht := (press he hg j).defect_air (z := z) i
    (hp.err1_sym (fun _ => h₁.mono cost)) (hp.err2_sym (fun hv => (hp.bad2_sym hv).mono cost₂))
  simpa [deck, listenF, notes, playF] using ht

/-! ### The two algebraic identities at the source -/

omit [Run] in
/-- Principal of the scaled differential operator in punctured frequencies. -/
def ℓ [Trial] (g : Met) (z ξ : X 4) (b : Mat 4) :=
  (u z)^2 • Tay.lsym (g (pun z)) ξ b

section
open scoped TensRing
variable (hg : Climate g) (j : Chunk) {p : ℋ Stage} (hp : Ev (address j p ≠ 0))
local notation "z" => (torCell (Prod.fst p))
local notation "ζ" => (Prod.snd p)
local notation "ξ" => (covector z ζ)
local notation "e" => (g (pun z))
include hp

lemma address_region : Ev (Region z) := by
  evt [hub_region, hp] with h hp
  exact h _ (paper_hub _ (subset_tsupport _ (address_mem hp).1))

lemma address_large : Ev (Large z) :=
  (address_region j hp).mono Region.large

lemma address_u : Ev (u z ≠ 0) := (u_mag (address_large j hp)).2.ne_zero

include hg

lemma address_lens : Lens ξ (fun _ => e) (fun y => y) := by
  have hl := address_large j hp
  have hb := hg.banked (hl.mono Large.ne)
  have hm := covector_mag hl (belt_mag (hp.mono fun hp => (address_mem hp).2))
  exact ⟨hb, .const hb.safe.dom, .id (Scale.Bd.zero_iff.mp hm.1), hm⟩

lemma address_chart :
    Ev (morning e ξ ≠ 0 → Chart e ξ) :=
  Ev.imp_iff.mpr fun hn => ((address_lens hg j hp).morning_zone
    (hn.mono fun h => subset_tsupport _ h)).chart

/-- Masks are 1 and plateau transport has prescribed value on the morning source. -/
lemma address_day :
    Ev (morning e ξ ≠ 0 →
      (deck j g).a (z, (ζ).tail) = w z ∧
      ∀ ε, (spool j g ε).h (z, (ζ).tail) = Roll.h g (z, (ζ).tail)) := by
  evt [hp, address_region j hp, hg.temporal, radius_facts.1,
    (hg.plateau_spec j radius_good.pos radius_good.bd).2.2.2.2,
    width_good.curtain_eq] with hp hr hg hc ha ht
  intro hn
  obtain ⟨hnp, hb⟩ := address_mem hp
  obtain ⟨he, hs⟩ := hg _ hr.large.ne
  have hf := hc _ _ hr.large hb _ he hs hn
  refine ⟨(ha (z, (ζ).tail) (paper_over hnp)
    (paper_hub _ (subset_tsupport _ hnp)) hf).self_of_nhds, ?_⟩
  intro ε
  have hu := (ht (z, (ζ).tail) hr (band_mono one_radius (le_max_left ..) hf)).self_of_nhds
  simp only [spool, Spool.h, Deck.reel, hu, Pi.one_apply, one_smul]
  rfl

lemma via_packet :
    Ev (∀ a,
      ((u z)^2 * c⁻¹) •
          (∑ i, via j g p a i • (deck j g).B (z, (ζ).tail) i)
        = (address j p * morning e ξ) •
            (∑ i, frame e (ξ).tail i a.1 a.2 • frame e (ξ).tail i)) := by
  evt [address_day hg j hp, address_u j hp] with hd hu
  intro a
  simp only [Finset.smul_sum, via, Deck.B, front, Pi.smul_apply, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [covector_tail]
  congr 1
  by_cases hd' : morning e ξ = 0
  · rw [hd']; ring
  rw [(hd hd').1]
  field_simp [c_pos.ne', (w_pos _).ne']

/-- The right-parametrix identity on the source shell. -/
lemma via_right :
    Ev (∀ a,
      ℓ g z ξ (direct j g p a) +
        ((u z)^2 * c⁻¹) • secant e ξ
          (∑ i, via j g p a i • (deck j g).B (z, (ζ).tail) i)
        = claim j g p • unit a) := by
  evt [address_u j hp, via_packet hg j hp,
    (address_lens hg j hp).action] with hu hf hx
  intro a
  rw [ℓ, direct, smul_smul (address j p), ← (secant_linear _ _).map_smul,
    hf, (secant_linear _ _).map_smul,
    (Tay.lsym_linear _ _).map_smul, smul_smul,
    show u z ^ 2 * (address j p * (u z ^ 2)⁻¹) = address j p by field_simp,
    mul_smul, ← smul_add, hx, claim, mul_smul]

/-- The left action identity. -/
lemma via_left (ε : ℋ ℝ) :
    Ev (∀ a i,
      (∑ b : Column, via j g p b i * ℓ g z ξ (unit a) b.1 b.2) =
        (ζ 0 + (spool j g ε).h (z, (ζ).tail)) * slips j g p a i) := by
  evt [address_u j hp, address_chart hg j hp, address_day hg j hp] with hu hc hd
  intro a i
  simp only [via, ℓ, slips, Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul]
  by_cases h : morning e ξ = 0
  · simp [h]
  rw [(hd h).2, ← gap_cylinder]
  have he := (hc h).dot_lsym_secant (unit a) i
  unfold Tay.dot at he ⊢
  tens_ring [he, inv_mul_cancel₀ (pow_ne_zero 2 hu)]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix
