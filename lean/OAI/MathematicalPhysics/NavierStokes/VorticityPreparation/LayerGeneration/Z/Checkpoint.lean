module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Z.Roadmap
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FrameAnalysis
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Ribbon.Channel
import OAI.Analysis.Calculus.JetBounds.Taylor

/-!
# Checkpoint recovery; Euler plate

The hard part is cooling onto the message. `Cooling` took care
of the vertical heat. Here we harvest:

* **Off** both T and wing, excellent smallness: both base and
  variation. Pays for a physical continuation with gauge reset.
* **On** T, given priors at the more expensive cap (and much
  more expensive size!) and good message spectrum,
  *recoup* — get spectral bounds cheap enough to go on.

For Euler there are no priors or cooling, but we read the
message spectrum directly.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LayerGeneration.Z

open Set Filter VortexLayer Phys
open scoped ContDiff Topology FastVector

open Z.Part

/-!
## Addressing messages

Elementary helpers to apply the envelope theorem to targets;
in particular the quiet spectrum near the quiet room.
-/

variable {d : Rigging} {k : ℕ} {Λ : Carriers} {f : Target}

lemma room_gap (hd : d.OK) {x y} (hx : x ∈ d.plan.A) (hy : y ∈ d.plan.B) :
    5000 < dist (hor x) (hor y) := by
  have le := d.n.T.room_gap hx hy
  have size := hd.chartT.size
  unfold Flat.w at le
  payfund [hd.T_r, size.1, size.2, le]

lemma no_amplitude (hd : d.OK) (hf : TargetOK d.p d.plan Λ k f)
    {a} (ha : a ∈ Λ.base) (nz : a ≠ 0)
    {x} (hx : Reg.near d x 3700) {y} (hy : y ∈ box x 1 4) :
    f a =ᶠ[𝓝 y] 0 := by
  obtain ⟨b, hb, le⟩ := hx
  have mem : box x 1 5 ∈ 𝓝 y := box_nhds hy (by norm_num)
  filter_upwards [mem] with z hz
  by_contra h
  have gap := room_gap hd ((hf.support _ ha z h).resolve_right (nz ∘ And.left)) hb
  have dz : dist (hor z) (hor x) ≤ 5 := by
    rw [dist_eq_norm, ← map_sub]
    exact hor_le_of_mem_box hz
  linarith [dist_triangle (hor z) (hor x) (hor b)]

/-- At each patch use the spell to pay spectrum for the letter
(permitted horizontal carrier costs; others absent on the patch). -/
lemma msg_paid (hd : d.OK) (spell : Spell k d.p) (pal : Palette d.p Λ)
    (hf : TargetOK d.p d.plan Λ k f) {z} (soft : Soft d.p z d.p.mixed)
    {quiet} (fees : Fees d.p Λ quiet) {x}
    (hx : quiet = true → Reg.near d x 3700) :
    Ribbon fees.late (level 6 k) z (msg Λ f) x (d.p.tierBudget 172000) := by
  obtain ⟨u, sm, eq, hu⟩ := (spell pal hf.toBounds soft).proxy
    (fees.late_reg.cap.trans (by payfund [])) fees.late_reg.allows x (by
      intro a ha
      by_cases h : quiet = true → a = 0
      · left; intro j hj
        refine (fees.late_cost a ha h j hj).trans
          (mul_le_mul_of_nonneg_right (by payfund []) ?_)
        exact pow_nonneg (by payfund []) _
      · right
        push Not at h
        exact fun _ => no_amplitude hd hf ha h.2 (hx h.1))
  apply Ribbon.mono _ (show d.p.tierBudget 171000 ≤ _ by payfund [])
  apply Ribbon.map_small _ embed embed_le
  refine Ribbon.order ?_ (show _ ≤ high k - 3 by unfold level high; omega)
  refine (Ribbon.of_vert hu (fun X => sm.comp (contDiff_put.comp
    (contDiff_const.prodMk contDiff_id)))).congr_box (by norm_num) eq.symm

/-!
## The separation checkpoint
-/

section Checkpoint

/-- In U the program is supported in T and wing.
So the expected message vanishes wherever both lights are down. -/
lemma unlit (hd : d.OK) {f g} (h : Area.Lifted d k Λ f g)
    {x} (hx : x ∈ d.U.dom) (t : d.tfire d.b (d.U.F d.b x) ≤ 0.98)
    (w : d.wfire d.b (d.U.F d.b x) ≤ 0.98) :
    msg Λ g x = 0 := by
  have hb : d.b ∈ Icc release d.s := ⟨hd.rb, hd.b_s⟩
  have hb' : d.b ∈ Icc release d.f := ⟨hd.rb, hd.bf⟩
  have cont := (hd.chartU.chart.diff hb hx).continuousAt
  have tc : ContinuousAt (d.tfire d.b) (d.U.F d.b x) :=
    (hd.chartT.fire_jet hb' 0 _ trivial).smooth.continuousAt
  have wc : ContinuousAt (d.wfire d.b) (d.U.F d.b x) :=
    (hd.chartWing.fire_jet hb' 0 _ trivial).smooth.continuousAt
  suffices profile Λ g =ᶠ[𝓝 x] 0 by rw [msg, Function.comp_apply, letter_zero this, map_zero]
  filter_upwards [hd.chartU.chart.dom_open.mem_nhds hx,
    (tc.comp cont) (gt_mem_nhds (t.trans_lt (show _ < 1 by norm_num))),
    (wc.comp cont) (gt_mem_nhds (w.trans_lt (show _ < 1 by norm_num)))]
    with y hy ht hw
  refine profile_zero fun a ha => ?_
  by_contra ne
  rcases h.support a ha y ne with ⟨z, hz, rel⟩|wing
  · have mem := hd.chartT.hot z (hz.symm ▸ zero_lt_one)
    have db := hd.chartU.hot _ ((hd.insertion.bind z mem).symm ▸ zero_lt_one)
    apply ne_of_lt (show d.tfire d.b (d.U.F d.b y) < 1 from ht)
    rw [← (hd.chartU.chart.eqv _ hb _ db _ hy).mpr rel]
    exact (hd.chartT.fire_F hb' mem).trans hz
  · have mem := hd.chartWing.hot y (wing.symm ▸ zero_lt_one)
    exact ne_of_lt hw ((hd.chartWing.fire_F hb' mem).trans wing)

/-- Successfully recovered for one message. -/
structure Cooled (d : Rigging) (k : ℕ) (Λ : Carriers) (j : Part)
    (a : R3 → GS) (f : Target) : Prop where
  low (x) : ‖msg Λ f x‖ ≤ d.p.tierBudget 171000
  column (x) : x ∈ j.hearth d 0.67 →
    Column (level 6 k) (depth d d.b) (a - msg Λ f) x (d.p.D ^ (0.20:ℝ))

lemma Cooled.close {j a f} (h : Cooled d k Λ j a f) {x} (hx : x ∈ j.hearth d 0.67) :
    ‖a x - msg Λ f x‖ ≤ d.p.D ^ (0.20:ℝ) := by
  simpa using (h.column x hx).norm_le

variable {v : Tape} {u : ℝ} {s : Scan}

/-- Cooling in T yields late spectral entrance, via `recoup`. -/
lemma starts (hd : d.OK) (pal : Palette d.p Λ) (spell : Spell k d.p)
    (rules : Ribbon.Budget d.p (level 6 k)) (ck : Checkpoint d k Λ v u)
    (onTarget : ∀ i : Eye, TargetOK d.p d.plan Λ k (i.mail d.p s u) ∧
      Cooled d k Λ T (i.state d.p v.slowT u d.b) (i.mail d.p s u)) :
    Starts d k Λ s u v.slowT d.b (depth d d.b) where
  cold i _ hx := ((onTarget i).2.close (T.sub (by norm_num) hx)).trans (by payfund [])
  paid quiet fees i x hx near := by
    have soft : Soft d.p (depth d d.b) d.p.mixed := by
      refine ⟨?_, ?_, ?_⟩ <;> payfund [hd.r_at_b]
    have trail : box x (depth d d.b) 12 ⊆ T.trail d quiet 0.67 3700 :=
      (box_mono_left soft.1 (by payfund [hd.r_at_b, T.width_bounds d])).trans
        (T.trail_box hd (show x ∈ T.trail d quiet 0.69 3600 from ⟨hx, near⟩) (by norm_num))
    obtain ⟨ok, onTarget⟩ := onTarget i
    refine rules.recoup fees.after_reg fees.late_reg fees.to_late soft.1 ?_
      (fun _ hy => msg_paid hd spell pal ok soft fees (trail hy).2)
      (fun _ hy => (onTarget.column _ (trail hy).1).weaken (by payfund []))
    intro y hy
    obtain ⟨hot, quiet⟩ := trail hy
    exact ((ck.spectrum _ fees i y (T.sub (by norm_num) hot) quiet).order
      (by unfold level; omega)).mono (by payfund [])

/-- Cooling in U pays for reset (transfer from secant to tangent here). -/
lemma paid (hd : d.OK) {u₀} (hv : v.Early d s k u₀)
    (onTarget : ∀ u : ℝ, |u| ≤ 0.80 → ∀ i : Eye, ∃ f g : Target,
      Area.Lifted d k Λ f g ∧ Cooled d k Λ U (i.state d.p v.slowU u d.b) g) :
    Reg.Paid d v.slowU := by
  intro u hu x hx y m
  have hot : x ∈ U.hearth d 0.67 := le_trans (by norm_num) hx
  have lit : x ∈ U.lit d := U.sub (by norm_num) hot
  have err : ‖dParam v.slowU.gs u d.b x - Eye.sec.state d.p v.slowU u d.b x‖ ≤
      (d.p.bond 144500)⁻¹ := by
    rw [norm_sub_rev]
    exact ((access_head d.p k hu).error
      (hv.slowU.works.gs d.b (right_mem_Icc.mpr hd.gb)) x lit).norm_le
  have via (A : ℝ) (hb : ∀ i : Eye, ‖i.state d.p v.slowU u d.b x‖ ≤ A) :
      m ≤ (d.p.bond 144500)⁻¹ + A :=
    max_le ((hb (.side false)).trans (le_add_of_nonneg_left (by payfund [])))
      ((norm_le_norm_sub_add ..).trans (add_le_add err (hb .sec)))
  constructor
  · refine (via (d.p.D ^ (0.20:ℝ) + d.p.tierBudget 171000) (fun i => ?_)).trans (by payfund [])
    obtain ⟨_, _, _, cl⟩ := onTarget u hu i
    exact (norm_le_norm_sub_add ..).trans (add_le_add (cl.close hot) (cl.low x))
  · intro t w
    refine (via (d.p.D ^ (0.20:ℝ)) (fun i => ?_)).trans (by payfund [])
    obtain ⟨_, _, lift, cl⟩ := onTarget u hu i
    simpa only [unlit hd lift (U.lit_chart hd lit) t w, sub_zero] using cl.close hot

public theorem checkpointTheory [CoolTheory] :
    CheckpointTheory where
  recover k := by
    filter_upwards [CoolTheory.cool k, spell k, Ribbon.budget (level 6 k)]
      with p cool spell rules
    rintro d rfl hd Λ D s v u₀ g r K pal hs good hv ck
    -- Same cooling argument for both charts, both sides and secant.
    have chill (u : ℝ) (hu : |u| ≤ 0.80) (j : Part) (i : Eye) {f mixed}
        (letters : Letters d.p k Λ f mixed) (soft : Soft d.p (d.p.V ^ (-0.5:ℝ)) mixed)
        (reported : Reported d.p (select ∘ i.state d.p (j.plot v) u d.g)
          (letter (profile Λ f)) (j.hearth d 0.61)) :
        Cooled d k Λ j (i.state d.p (j.plot v) u d.b) f := by
      have jet := (spell pal letters soft).letter
      refine ⟨(fun x => ?_), cool d rfl hd (playCooling hd hs hv hu j)
        ((ck u hu).1.jets j) i _ (jet.order (by unfold high level; omega)) reported⟩
      rw [msg, Function.comp_apply, norm_embed]
      exact (jet x trivial).norm_le
    -- Plug in U trace with lifted targets; T trace with requested targets.
    constructor
    · refine paid (Λ := Λ) hd hv fun u hu i => ?_
      have ok := (viscAddresses hs).mail hu i
      have lift := (good.paint _ ok).toLifted
      refine ⟨_, _, lift, chill u hu U i lift.letters ?_ ((ck u hu).2.U i)⟩
      refine ⟨?_, ?_, ?_⟩ <;> payfund []
    · intro u hu
      refine starts hd pal spell rules (ck u hu).1 fun i => ?_
      have ok := (viscAddresses hs).mail hu i
      refine ⟨ok, chill u hu T i ok.toBounds ?_ ((ck u hu).2.T i)⟩
      refine ⟨?_, ?_, ?_⟩ <;> payfund []

end Checkpoint

/-!
## Euler plate

The deep launch and its exact message in the longitude frame.
We also supply the size estimates (including a crude
high-order jet allowance) for physical Euler continuation.
-/

namespace Plate

/-- Launch with the prescribed profile: flat impulse, vertical direction. -/
def seed (d : Rigging) (Λ : Carriers) (f : Target) :=
  Blueprint.init d.T d.L d.s (profile Λ f)

def plane (d : Rigging) (Λ : Carriers) (s : Scan) : Plane :=
  ⟨seed d Λ s.base.f, seed d Λ s.tan.f⟩

variable {s : Scan}

lemma atParam (u : ℝ) : (plane d Λ s).atParam u = seed d Λ (s.pt u).f := by
  simp only [Plane.atParam, plane, seed, Scan.pt, profile_add, profile_smul, map_add, map_smul]

section
variable (hd : d.OK) (hf : TargetOK d.p d.plan Λ k f)
include hd hf

lemma core {x} (hx : profile Λ f x ≠ 0) :
    d.n.T.hot x = 1 := by
  by_contra ne
  apply hx
  refine profile_zero fun a ha => ?_
  by_contra nz
  apply ne
  rcases hf.support a ha x nz with mem|⟨_, mem⟩ <;>
    exact hd.insertion.roomsT _ _ mem

lemma blueprint : Blueprint d.T (Icc release d.f) d.p.geo d.L d.s
    (tsupport d.n.T.hot) (profile Λ f) where
  chart := hd.chartT.chart
  fits := hd.chartT.fits
  mem := ⟨hd.rs, hd.sf⟩
  interior := hd.chartT.interior
  support x hx := subset_tsupport _ ((core hd hf hx).trans_ne one_ne_zero)
  periodic x := Finset.sum_congr rfl fun a ha => by
    have : f a (x + d.T.per • ez) = f a x := hf.per _ ha _
    rw [this]
    simp [VortexLayer.wave]

lemma label {y} (hy : seed d Λ f y ≠ 0) :
    ∃ x, d.n.T.hot x = 1 ∧ d.T.LabelAt d.L d.s y x := by
  change d.T.push d.L d.s (Blueprint.seed d.T d.s (profile Λ f)) y ≠ 0 at hy
  unfold Chart.push at hy
  split at hy
  · next h =>
      refine ⟨_, core hd hf (fun z => hy ?_), h.choose_spec⟩
      rw [Blueprint.seed, z, zero_smul]
  · exact (hy rfl).elim

lemma launches : Launches d.plan (profile Λ f) (seed d Λ f) where
  value _ := (blueprint hd hf).pull
  set x hx := by
    by_contra nz
    obtain ⟨y, h, m⟩ := label hd hf nz
    exact hx ⟨_, show 0.99 ≤ d.n.T.hot y by rw [h]; norm_num, m⟩

end

variable (hd : d.OK) (hs : Addresses d k Λ s)
include hd hs

lemma estimates (spell : Spell k d.p) (pal : Palette d.p Λ)
    (small : (level 200 k : ℝ) ≤ d.p.tierBudget 0)
    (budget : d.p.V ^ level 200 k ≤ d.p.tierBudget 260000) {u} (hu : |u| ≤ 1) :
    let m := (plane d Λ s).atParam u
    JetBoundOn (level 200 k) 1 1 m univ (d.p.tierBudget 269000) ∧
    ∀ x, ‖m x‖ ≤ d.p.tierBudget 175000 / d.R d.s ^ 2 ∧
      ‖curl m x‖ ≤ d.p.tierBudget 175000 / d.R d.s := by
  rw [atParam]
  dsimp only
  have soft : Soft d.p (d.R d.s ^ 3)⁻¹ d.p.mixed := by
    refine ⟨?_, ?_, ?_⟩ <;> payfund [hd.r_at_s]
  have hf := hs u hu
  have J := (blueprint hd hf).jet (show _ ≤ d.R d.s by payfund [hd.r_at_s])
    ((spell pal hf.toBounds soft).profile.order (show level 200 k ≤ _ by unfold high level; omega))
  rw [show d.T.R = d.R from rfl] at J
  constructor
  · intro x hx
    refine ((((J x hx).lower 1).scale (show 1 ≤ d.p.V by payfund [])).shrink ?_).weaken ?_
    · payfund [hd.r_at_s, small]
    · payfund [hd.r_at_s, budget]
  · intro x
    have j := (J x trivial).order (show 0+1 ≤ _ by unfold level; omega)
    refine ⟨j.norm_le.trans (by payfund [hd.r_at_s]),
      (j.curl (by payfund [hd.r_at_s])).norm_le.trans ?_⟩
    norm_num [pdCost]
    payfund [hd.r_at_s]

variable {e : Rival} (he : e.Good (plane d Λ s) d s k)
include he

lemma one_side {u} (hu : |u| ≤ 1) {x} (hx : x ∈ T.lit d) :
    e.plot.gs u d.s x = msg Λ (s.pt u).f x := by
  have ht : d.s ∈ d.plan.deep := ⟨le_rfl, hd.sf⟩
  have read := (he.works.reads _ ht u hu).encode x hx
  simp only [Plot.forward, Frame.readState, he.lon_start,
    grad_op.zero, Pi.zero_apply, zero_smul, add_zero] at read
  rw [read, ← he.flows.curl_m _ hu _ ht, he.initial, atParam]
  have hf := hs u hu
  have sm := smooth_profile hf.smooth
  have bp := blueprint hd hf
  refine (bp.state (F := d.slowT) rfl (sm.differentiable (by simp))
    ((bp.smooth sm).of_le (by simp)) (T.lit_chart hd hx)).trans ?_
  simp [GS.pack, Blueprint.whirl, msg, embed_apply, letter]

lemma exact_eye (i : Eye) {x} (hx : x ∈ T.lit d) :
    i.state d.p e.plot 0 d.s x = msg Λ (i.mail d.p s 0) x := by
  have eq b := one_side hd hs he ((access_euler d.p k).one b) hx
  cases i with
  | side b => exact eq b
  | sec =>
    change step d.p (fun b => e.plot.gs (d.p.pair 0 b) d.s) x = msg Λ s.tan.f x
    rw [← hs.step_msg 0]
    simp only [step_apply, eq]

lemma starts (spell : Spell k d.p) (pal : Palette d.p Λ) :
    Starts d k Λ s 0 e.plot d.s (allowance d.p) where
  cold i x hx := by
    rw [exact_eye hd hs he i (T.sub (by norm_num) hx), sub_self, norm_zero]
    payfund []
  paid quiet fees i x hx near := by
    have ok := hs.mail (u := 0) (by norm_num) i
    have near' (hq : quiet = true) : Reg.near d x 3700 := by
      obtain ⟨y, hy, le⟩ := near hq
      exact ⟨_, hy, le.trans (by norm_num)⟩
    refine ((msg_paid hd spell pal ok (soft_allowance _) fees near').mono
      (by payfund [])).congr_box (B := T.width d) (show _ < 2 by norm_num) fun _ hy =>
      exact_eye hd hs he i (T.shift hd hx (by norm_num) hy)

end Plate

open Plate in
public theorem eulerPlateTheory : EulerPlateTheory where
  prepare k := by
    filter_upwards [spell k, pennies (level 200 k), steep (level 200 k)]
      with p spell small budget
    rintro d rfl hd Λ s pal data
    have hs := eulerAddresses data
    have large : d.p.V ^ level 200 k ≤ d.p.tierBudget 260000 := by
      rw [← Real.rpow_natCast]
      exact budget _ _ (by decide)
    have deliver : Delivered d Λ s (plane d Λ s) :=
      ⟨launches hd hs.base, launches hd hs.tan⟩
    refine ⟨_, ?_, deliver, fun _ he => Plate.starts hd hs he spell pal⟩
    exact {
      reg u hu := by rw [atParam]; exact (blueprint hd (hs u hu)).per
      bound _ hu := (estimates hd hs spell pal small large hu).1
      size _ hu := (estimates hd hs spell pal small large hu).2
      support u hu y hy := by
        rw [atParam]
        by_contra nz
        obtain ⟨_, eq, h⟩ := label hd (hs u hu) nz
        exact hy.ne ((hd.chartT.fire_eq ⟨hd.rs, hd.sf⟩ h).trans eq)
      plane _ hx := ⟨_, deliver.base.value _ hx⟩ }

end VorticityPreparation.LayerGeneration.Z

end

end OAI.MathematicalPhysics.NavierStokes
