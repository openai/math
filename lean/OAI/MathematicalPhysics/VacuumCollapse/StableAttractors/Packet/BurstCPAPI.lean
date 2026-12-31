module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorSlot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstRoster
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorWeight

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pour.CalcComplexChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstLane -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstListenAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelTame -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelTravel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI

-- internal

/-!
# Estimates on ensembles of traveling packets

After assembly one gets global Eulerian bands for the weighted argument,
still with gains to spare at low orders. Only one realization of comoving
profiles is ever needed — `CPField` means *there exist* profiles. We keep
statements about them separate (e.g. also to use in the injector and
resolver). Even with a weight growing in epoch time, no summability
issue arises, thanks to actual season locality.

Main steps: `Roll.pd_euler` via shifted frequencies; `verse_band` for a single
contribution; `Sings` estimates on the sum at given comoving profiles;
`CPField` API packaging closure properties and estimates.

Many lemmas assume `[Packet.IsChorale]`, see `isChorale`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped Dominance Price Tactic.Generic

open Filter Set Topology
open Ep (K p rates birth Born root z slotWeight watch nearSlot)
open ER (Ten TenF)

-- begin internal

private structure Score [Epoch] : Prop where
  lad : Ladder
  ear : Ep.IsEar
  maps : Ep.MapBook Ep.uframe Ep.chart Ep.chartInv
  roster : Ep.Roster
  lanes : Ep.Lanes
  good : Source.Good Ep.cfg rates
  kappa : rates.κ = Ep.κ

-- end internal

def ChoraleReady [Epoch] : Prop := /-impl-/ Score

class IsChorale [Epoch] : Prop where
  ready : ChoraleReady

theorem isChorale : Usually IsChorale := /-impl-/ by
  generic e =>
    exact ⟨{
      lad := demand% ladder
      ear := demand% Ep.isEar
      maps := ((demand% Ep.uncutBook) Ep.tuned (.all Ep.tuned_norm)).raw.maps
      roster := demand% Ep.roster
      lanes := demand% Ep.lanes
      good := demand% Ep.rates_good
      kappa := demand% Ep.rates_κ
    }⟩

variable [Epoch]

@[expose] section

/-- One Eulerian summand of chorus. -/
def verse [Cur] (b : Birth) (f : X 4 → Ten ℂ) : TenF :=
  fun x => realPair (f (b.uncom (Ep.chartInv x)))

/-- Profiles witnessing CP; separately recorded as the envelope, or even
the damping factor, may vary per birth. -/
def Sings (h : ℝ) (w : ℋ (BID → ℝ → ℝ))
    (f : ℋ (BID → X 4 → Ten ℂ)) : Prop :=
  ∀ i : ℋ BID, Born i → CPAt (birth i) h (w i) (f i)

/-- Compensated envelope (to cancel the damping inside CPAt). -/
def undamp (γ : ℋ ℝ) (c : ℝ) : ℋ (BID → ℝ → ℝ) :=
  fun i t => slotWeight γ c t * Real.exp (t - (birth i).slot)

end

variable [IsChorale]

variable {E : Type} [NormedAddCommGroup E]

-- begin internal

private theorem score : Score := IsChorale.ready

-- end internal

/-- Generic local fold rule (no spacetime estimates needed). -/
theorem fold_watch :
    Ev (∀ (t : ℝ) (f : BID → E), (∀ i, i.2 ∈ Ep.origins → f i ≠ 0 → i ∈ watch t) →
      fold f = ∑ i ∈ watch t, f i) := /-impl-/ by
  evt [score.roster.keys] with hk
  intro t f hf
  unfold fold
  rw [tsum_eq_sum (s := watch t)]
  · exact Finset.sum_congr rfl fun i hi => ite_eq_left (hk t i hi)
  · intro i hi
    split
    · next h =>
        exact Classical.byContradiction fun hn => hi (hf i h hn)
    · rfl

variable {h h' : ℝ} {w w' : ℋ (ℝ → ℝ)} {γ : ℋ ℝ} {c c' : ℝ}

namespace CPAt

variable [NormedSpace ℂ E] {i : ℋ BID} {f g : ℋ (X 4 → E)}

omit [IsChorale] in
theorem zero {b : ℋ Birth} : CPAt b h w (fun _ => (0 : E)) := /-impl-/ by
  exact ⟨.all (by simp), fun _ => .zero⟩

theorem sub (hf : CPAt (birth i) h w f) (hg : CPAt (birth i) h w g) (hi : Born i) :
    CPAt (birth i) h w (f - g) := /-impl-/ by
  have : Ladder := score.lad
  refine ⟨?_, fun t => (hf.roll t).sub (hg.roll t) (score.roster.proper hi).shape⟩
  evt [hf.supp, hg.supp] with hf hg
  intro x hx
  by_cases he : f x = 0
  · exact hg x (by intro hh; exact hx (by simp [he, hh]))
  · exact hf x he

theorem add (hf : CPAt (birth i) h w f) (hg : CPAt (birth i) h w g) (hi : Born i) :
    CPAt (birth i) h w (f + g) := /-impl-/ by
  have hz : CPAt (E := E) (birth i) h w 0 := CPAt.zero
  simpa only [zero_sub, sub_neg_eq_add] using hf.sub (hz.sub hg hi) hi

theorem smul (hf : CPAt (birth i) h w f) (hi : Born i) {r : ℋ ℝ}
    (hw : ∀ t : ℋ ℝ, K.g.Dom (r * w t) (w' t)) :
    CPAt (birth i) h w' (r • f) := /-impl-/ by
  have : Ladder := score.lad
  refine ⟨?_, fun t => ?_⟩
  · evt [hf.supp] with hs
    exact fun x hx => hs x (by intro he; exact hx (by simp [he]))
  · refine ((hf.roll t).smul (score.roster.proper hi).shape (a := fun _ => r)
      (.const .refl)).mono ?_
    unfold Birth.damp
    dominance only [hw t]

end CPAt

@[expose] section

/-- A birth's spacetime support body, in comoving coordinates. -/
def cpBody [Cur] (b : Birth) : Set (X 4) :=
  {x | X.tail x ∈ b.parcel.cage ∧ x 0 ∈ Icc (b.slot - 1) b.freeze}

end

omit [IsChorale] in
theorem isClosed_cpBody [Cur] (b : Birth) : IsClosed (cpBody b) := /-impl-/ by
  exact ((Parcel.closed_cage _).preimage X.continuous_tail).inter
    (isClosed_Icc.preimage (continuous_apply _))

-- begin internal

omit [IsChorale] in
private theorem body_span [Cur] {b : Birth} {x : X 4} (hx : x ∈ cpBody b) :
    x 0 ∈ b.span := by
  constructor <;> price! only [hx.2.1, hx.2.2]

omit [IsChorale] in
private theorem body_zero [Cur] {b : Birth} {f : X 4 → E}
    (hs : ∀ x, f x ≠ 0 → x ∈ cpBody b)
    {x : X 4} (hx : x ∉ cpBody b) : f =ᶠ[𝓝 x] 0 :=
  Eventually.mono ((isClosed_cpBody _).isOpen_compl.mem_nhds hx) fun x hx =>
    Classical.byContradiction fun h => hx (hs x h)

-- end internal

namespace CPAt

variable [NormedSpace ℂ E] {i : ℋ BID} {f : ℋ (X 4 → E)}

theorem intro_span (hi : Born i)
    (hs : Ev (∀ x, f x ≠ 0 → x ∈ cpBody (birth i)))
    (hr : ∀ t : ℋ ℝ, Ev (t ∈ (birth i).span) →
      Roll (birth i).parcel f t fastT ((birth i).d t ^ h * (birth i).damp w t)) :
    CPAt (birth i) h w f := /-impl-/ by
  have : Ladder := score.lad
  refine ⟨hs, fun t => ?_⟩
  by_cases ht : Ev (t ∈ (birth i).span)
  · exact hr t ht
  apply Roll.zero.congr (score.roster.proper hi).shape
  evt [hs, Ev.not_iff.mpr ht] with hs ht
  exact fun y _ => (body_zero hs (fun hx => ht (body_span hx))).symm

theorem relax (hf : CPAt (birth i) h w f) (hi : Born i)
    (hw : ∀ t : ℋ ℝ, Ev (t ∈ (birth i).span) →
      K.g.Dom ((birth i).d t ^ h * w t) ((birth i).d t ^ h' * w' t)) :
    CPAt (birth i) h' w' f := /-impl-/ by
  refine intro_span hi hf.supp (fun t ht => (hf.roll t).mono ?_)
  unfold Birth.damp
  dominance only [hw t ht]

/-- Despite the Roll hypotheses being local on the parcel box,
get comoving bounds everywhere, thanks to true support. -/
theorem sym (hf : CPAt (birth i) h w f) (hi : Born i) (x : ℋ (X 4)) :
    K.g.Sym ⊤ f x (X.cons fastT fun _ => (birth i).parcel.tone)
      ((birth i).d (x 0) ^ h * (birth i).damp w (x 0)) := /-impl-/ by
  have : Ladder := score.lad
  have hp := (score.roster.proper hi).shape
  by_cases hx : Ev (x ∈ cpBody (birth i))
  · have hb : Ev (X.tail x ∈ (birth i).parcel.box) := by
      evt [hx, hp.cage_box] with hx hc; exact interior_subset (hc hx.1)
    have hs := (hf.roll (x 0)).sym hp hb
    simp only [X.cons_tail] at hs
    exact hs
  refine Gauge.Sym.zero.congr ?_
  evt [hf.supp, Ev.not_iff.mpr hx] with hf hx; exact body_zero hf hx

end CPAt

-- begin internal

omit [Epoch] [IsChorale] in
private theorem decay {x : ℋ ℝ} {a u v : ℝ} (hx : Ev (0 < x)) (hd : K.Bd a x) (ha : a ≤ 0)
    (h : v ≤ u) (hv : 0 ≤ v) : K.Bd (a * v) (x ^ u) := by
  have hu : K.Bd (a * u) (x ^ u) := by dominance only [hx, hd, hv.trans h]
  exact hu.mono (mul_le_mul_of_nonpos_left h ha)

private theorem com_size {b : ℋ Birth} {t : ℋ ℝ}
    (hd : K.Bd (-0.1 * p) (b.d t)) (j : Fin 3) :
    K.Bd (-2 * z) (b.d t ^ Wedge.wt rates j) := by
  have : Ladder := score.lad
  have h : Ep.α / 2 ≤ Wedge.wt rates j := (score.good.wt_range j).1
  have hp : Ev (0 < b.d t) := .all (b.d_pos _)
  exact (decay hp hd (by price only) h (by price only)).mono (by price only)

omit [Epoch] [IsChorale] in
private theorem drift_axis {x : ℋ (X 4)} {C : ℋ (X 4)} {A : ℋ ℝ}
    (i : Fin 4) (h : K.g.Dom (1 : ℋ ℝ) (A * C i)) :
    K.g.Drift ⊤ (fun y => y i) x C A := by
  simpa only [Axes.coord_pi] using
    (Gauge.Drift.coord_self (x := x) (k := ⊤) (m := ⊤) i h)

-- end internal

/-- Pulling back a slow aligned factor gains comoving spatial smallness. -/
theorem tame_com [NormedSpace ℝ E] {b : ℋ Birth} {f : ℋ (X 4 → E)} {x : ℋ (X 4)} {A : ℋ ℝ}
    (hd : K.Bd (-0.1 * p) (b.d (x 0))) (hx : K.Bd 0 (X.tail x))
    (hf : K.g.Sym ⊤ f (b.com x) (fun _ => K.val ^ z) A) :
    K.g.Sym ⊤ (f ∘ b.com) x (X.cons (K.val ^ z) fun _ => K.val ^ (-z)) A := /-impl-/ by
  have : Ladder := score.lad
  let C : ℋ (X 4) := X.cons (K.val ^ z) fun _ => K.val ^ (-z)
  apply hf.comp
  apply Gauge.Drift.fits (s := K.val ^ (-z)) _ (by intro; dominance only)
  apply Gauge.Drift.pi
  intro i
  have ht : K.g.Drift ⊤ (fun y => y 0) x C (K.val ^ (-z)) :=
    drift_axis _ (by simp only [C, X.cons_zero]; dominance only)
  induction i using Fin.cases with
  | zero => exact ht
  | succ j =>
    have he : K.g.Sym ⊤ (fun y => b.d (y 0) ^ Wedge.wt rates j) x C (K.val ^ (-2 * z)) := by
      simp_rw [Birth.d, Wedge.depth_rpow]
      apply Gauge.Drift.exp _
      · simp only [← Wedge.depth_rpow]
        exact (com_size hd j).dom
      · exact ((ht.mono (by dominance only)).sub (.const b.center)).clm
          ((Wedge.wt rates j * rates.κ) • ContinuousLinearMap.id ℝ ℝ)
    have hy : K.g.Sym ⊤ (fun y => y j.succ) x C (K.val ^ z) := by
      apply (drift_axis _ (by simp only [C, X.cons_succ]; dominance only)).sym
      exact (hx.dom.clm (ContinuousLinearMap.proj j)).trans (by dominance only)
    simp only [Birth.com, Wedge.com, X.cons_succ, Pi.add_apply, Wedge.dil_apply, X.tail_apply]
    exact (Gauge.Drift.const _).add ((he.mul hy).drift.mono (by dominance only))

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F]
    {b : ℋ Birth} {f : ℋ (X 4 → E)} {M : ℋ (X 4 → E →L[ℂ] F)} {t A B : ℋ ℝ}
    (hf : Roll b.parcel f t fastT A) (hb : Shape b.parcel)
    (hd : K.Bd (-0.1 * p) (b.d t))

include hf hb hd

/-- An aligned multiplier, slow at rate z, can ride the comoving wave. -/
theorem Roll.factor_com
    (hM : ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) →
      K.g.Sym ⊤ M (b.com (X.cons t x)) (fun _ => K.val ^ z) B) :
    Roll b.parcel (fun x => M (b.com x) (f x)) t fastT (B * A) := /-impl-/ by
  have : Ladder := score.lad
  refine hf.tame hb (L := M ∘ b.com) (show 0 < z by price only) (fun x hx => ?_)
  refine (tame_com (x := X.cons t x) hd (hb.box_size hx) (hM x hx)).cost (fun i => ?_)
  induction i using Fin.cases with
  | zero => simp only [X.cons_zero, fastT]; dominance only
  | succ _ => simp only [X.cons_succ]; exact .refl

/-- An Eulerian multiplier as well. -/
theorem Roll.factor
    (hM : ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) →
      K.g.Sym ⊤ M (Ep.chart (b.com (X.cons t x))) (fun _ => K.val ^ z) B) :
    Roll b.parcel (fun x => M (Ep.chart (b.com x)) (f x)) t fastT (B * A) := /-impl-/ by
  have : Ladder := score.lad
  have : Ep.IsEar := score.ear
  exact hf.factor_com (M := M ∘ Ep.chart) hb hd fun x hx =>
    (hM x hx).comp ((Ep.chart_drift_z _).fits fun _ => by dominance only)

end

-- begin internal

omit [IsChorale] in
private theorem pd_chart [Cur] [NormedSpace ℝ E] {b : Birth} {f : X 4 → E} {x : X 4}
    (hl : Function.LeftInverse Ep.chartInv Ep.chart)
    (hr : Function.RightInverse Ep.chartInv Ep.chart)
    (hback : Differentiable ℝ Ep.chartInv)
    (hf : DifferentiableAt ℝ (f ∘ Ep.chart ∘ b.com) x)
    (i : Fin 4) :
    pd i f (Ep.chart (b.com x)) =
      ∑ j, Axes.coord j (pd i Ep.chartInv (Ep.chart (b.com x))) •
          b.pt j (f ∘ Ep.chart ∘ b.com) x := by
  let F := (f ∘ Ep.chart ∘ b.com) ∘ b.uncom
  have hF : DifferentiableAt ℝ F (Ep.chartInv (Ep.chart (b.com x))) := by
    rw [hl _]
    refine DifferentiableAt.comp _ ?_ ((Wedge.uncom_reg _ _ _ _).diff le_top)
    rwa [Birth.uncom_com]
  have he : (fun y => F (Ep.chartInv y)) = f := by
    funext y; simp [F, Birth.com_uncom, hr _]
  have h := pd_comp i hF (hback _)
  rw [he, hl _] at h
  exact h

-- end internal

/-- Eulerian differentiation of one complex profile: in comoving
coordinates it is still rolling; pay only the shifted central frequency. -/
theorem Roll.pd_euler [NormedSpace ℂ E] {b : ℋ Birth}
    {f : ℋ (X 4 → E)} {t A : ℋ ℝ}
    (hf : Roll b.parcel (f ∘ Ep.chart ∘ b.com) t fastT A)
    (hb : Shape b.parcel) (hd : K.Bd (-0.1 * p) (b.d t)) (i : Fin 4) :
    Roll b.parcel (pd i f ∘ Ep.chart ∘ b.com) t fastT (A * b.L t) := /-impl-/ by
  have : Ladder := score.lad
  have : Ep.IsEar := score.ear
  have hpt (j : Fin 4) :
      Roll b.parcel (b.pt j (f ∘ Ep.chart ∘ b.com)) t fastT (A * b.L t) := by
    have hp : Ev (0 < b.d t) := .all (b.d_pos _)
    induction j using Fin.cases with
    | zero =>
      apply (hf.pt_zero hb).mono
      unfold fastT Birth.L
      dominance only [hp, hd, hb.tone_lo]
    | succ j =>
      apply (hf.pt_succ hb j).mono
      unfold Birth.scale Birth.L
      dominance only [hp, hd, (score.good.wt_range j).2]
  let u : ℋ (Fin 4 → X 4 → E) := fun j x =>
    Axes.coord j (pd i Ep.chartInv (Ep.chart (b.com x))) •
      b.pt j (f ∘ Ep.chart ∘ b.com) x
  have hu (j : Fin 4) : Roll b.parcel (u j) t fastT (A * b.L t) := by
    let C := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℂ E)
    have hM (x : ℋ (X 4)) :=
      ((((Ep.chartInv_drift_z x).pd (l := ⊤) i le_top).mono
        (t := 1) (by dominance only)).coord j).clm C
    exact ((hpt j).factor hb hd (fun _ _ => hM _)).mono (by simp only [one_mul]; exact .refl)
  have hs (s : Finset (Fin 4)) :
      Roll b.parcel (fun x => ∑ j ∈ s, u j x) t fastT (A * b.L t) := by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact .zero
    | @insert j s h ih =>
      simp only [Finset.sum_insert h]
      exact (hu j).add ih hb
  apply (hs Finset.univ).congr hb
  have hback : Ev (Differentiable ℝ Ep.chartInv) := Ev.forall_iff.mpr fun y =>
    ((Ep.chartInv_drift_z y).uc 1 le_top).mono fun hy => hy.diff (by simp)
  refine Ev.forall_imp.mpr fun y hy => ?_
  evt [hf.loc y hy 1 le_top, hback, score.maps.left, score.maps.right] with hf hback hl hr
  filter_upwards [hf.eventually (by simp)] with x hx
  exact (pd_chart hl hr hback (hx.differentiableAt (by simp)) i).symm

-- begin internal

private def front [Cur] (b : Birth) : X 4 → X 4 := Ep.chart ∘ b.com
private def rear [Cur] (b : Birth) : X 4 → X 4 := b.uncom ∘ Ep.chartInv

omit [IsChorale] in
private theorem rear_time [Cur] (b : Birth) (x : X 4) :
    rear b x 0 = x 0 := rfl

private theorem lift_left : Ev (∀ b x, rear b (front b x) = x) := by
  evt [score.maps.left] with h
  intro b x; simp [rear, front, h _, Birth.uncom_com]

private theorem lift_right : Ev (∀ b x, front b (rear b x) = x) := by
  evt [score.maps.right] with h
  intro b x; simp [rear, front, h _, Birth.com_uncom]

private theorem rear_uc (b : ℋ Birth) (x : ℋ (X 4)) : UCAt ⊤ (rear b) x := by
  have : Ep.IsEar := score.ear
  exact (UCAt.of_ev (Ev.all (Wedge.uncom_reg _ _ _ _))).comp (Ep.chartInv_drift_z x).uc

/-- A larger closed support body. -/
private def stage [Cur] (b : Birth) : Set (X 4) :=
  {x | X.tail x ∈ b.parcel.cage ∧ x 0 ∈ b.span ∪ b.flight}

omit [IsChorale] in
private theorem body_subset [Cur] (b : Birth) : cpBody b ⊆ stage b :=
  fun _ hx => ⟨hx.1, .inl (body_span hx)⟩

-- Budget after using d^h to pay for n derivatives. In low orders retain a large gain.

private def Budget (n : ℕ) (q : ℝ) : Prop :=
  (n = root + 500 ∧ q = 1000 * p) ∨ (n = root / 5 ∧ q = -(0.4 * Ep.s * p))

private theorem cost_range (n : ℕ) (q : ℝ)
    (hn : Budget n q)
    {i : ℋ BID} (hi : Born i) {t : ℋ ℝ}
    (hd : K.Bd (-0.65 * p) ((birth i).d t))
    (hl : K.Lo (-1.03 * p) ((birth i).d t))
    (hh : Source.m rates - 1 ≤ h) :
    K.Bd q ((birth i).d t ^ h * (birth i).L t ^ n) := by
  have : Ladder := score.lad
  have hs : rates.s = Ep.s := by
    rw [Cyl.Rates.s, Ep.s, score.kappa]
  have hmin : (root : ℝ) - 2 ≤ h := by
    price! -lex only [hh, hs, score.good.m_bounds.1, (abs_lt.mp Ep.s_close).1]
  have hp : Ev (0 < (birth i).d t) := .all ((birth i).d_pos _)
  have ht := (score.roster.proper hi).shape.tone_hi
  have htone : K.Bd p ((birth i).parcel.tone ^ n) := by
    have hn' : (n : ℝ) ≤ 2 * Ep.s := by
      rcases hn with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> price only
    have ht' : Ep.H.Bd (2 * (2 * Ep.s)) ((birth i).parcel.tone ^ n) :=
      (ht.pow n).mono (by price only [hn'])
    dominance only [ht']
  suffices hpow : K.Bd (q - p) ((birth i).d t ^ (h - n)) by
    unfold Birth.L; dominance only [hp, hl, htone, hpow]
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hm : -502 ≤ h - ((root + 500 : ℕ) : ℝ) := by price only [hmin]
    dominance only [hp, hd, hl, hm]
  · have hm : 0.7 * Ep.s ≤ h - ((root / 5 : ℕ) : ℝ) := by price only [hmin]
    exact (decay hp hd (by price only) hm (by price only)).mono (by price only)

private theorem cost_use (n m k : ℕ) (q : ℝ) (hkm : k ≤ m)
    {d L A : ℋ ℝ}
    (hr : K.Bd q (d * L ^ n)) (hl : K.Lo 0 L) (hb : K.Bd (2 * p) L) :
    K.g.Dom (d * (A * K.val ^ c) * L ^ k)
      (A * K.val ^ ((c + q) + ((m - n : ℕ) : ℝ) * max (2 * p) 0)) := by
  have : Ladder := score.lad
  dominance only [hkm, hr, hl, hb]

private theorem stage_range {i : ℋ BID} {t : ℋ ℝ} (hi : Born i)
    (ht : Ev (t ∈ (birth i).span ∪ (birth i).flight)) :
    K.Bd (-0.65 * p) ((birth i).d t) ∧ K.Lo (-1.03 * p) ((birth i).d t) := by
  have : Ladder := score.lad
  have tm := score.roster.timed hi
  rcases Ev.or_iff.mp ht with h | h
  · obtain ⟨lo, up⟩ := tm.span h
    exact ⟨up, by dominance only [lo]⟩
  · obtain ⟨up, lo⟩ := tm.flight h
    exact ⟨by dominance only [up], lo⟩

private theorem word_roll {b : ℋ Birth}
    {F : ℋ (X 4 → Ten ℂ)} {t A : ℋ ℝ}
    (hf : Roll b.parcel (F ∘ front b) t fastT A)
    (hb : Shape b.parcel) (hd : K.Bd (-0.1 * p) (b.d t)) (v : List (Fin 4)) :
    Roll b.parcel (pds v F ∘ front b) t fastT (A * b.L t ^ v.length) := by
  induction v with
  | nil => simpa [pds_nil] using hf
  | cons j v ih =>
    simpa only [pds_cons, List.length_cons, pow_succ, ← mul_assoc] using! ih.pd_euler hb hd j

/-- Reverse the coordinate composition at a parcel-box point. -/
private theorem recover_value [NormedSpace ℂ E] {b : ℋ Birth} {F : ℋ (X 4 → E)}
    {x : ℋ (X 4)} {A : ℋ ℝ}
    (hf : Roll b.parcel (F ∘ front b) (x 0) fastT A) (hb : Shape b.parcel)
    (hx : Ev (X.tail (rear b x) ∈ b.parcel.cage)) :
    UCAt ⊤ F x ∧ K.g.Dom (F x) A := by
  have : Ladder := score.lad
  have hr := hf.sym hb (by
    evt [hx, hb.cage_box] with hx hc; exact interior_subset (hc hx))
  have hy [Cur] : X.cons (x 0) (X.tail (rear b x)) = rear b x := X.cons_tail (rear b x)
  simp only [hy] at hr
  refine ⟨(hr.uc.comp (rear_uc b x)).congr ?_, hr.val.congr ?_⟩
  · evt [lift_right] with h; exact Eventually.of_forall (fun y => by simp [h])
  · evt [lift_right] with h; simp [h]

private theorem verse_bound {i : ℋ BID} (hi : Born i) {f : ℋ (X 4 → Ten ℂ)}
    {W : ℋ (ℝ → ℝ)}
    (hs : Ev (∀ x, f x ≠ 0 → x ∈ stage (birth i)))
    (hr : ∀ t : ℋ ℝ, Roll (birth i).parcel f t fastT
      ((birth i).d t ^ h * (W t * K.val ^ c)))
    (hh : Source.m rates - 1 ≤ h) {n : ℕ} {q : ℝ}
    (hn : Budget n q) :
    ((View.all K (X 4)).weigh (fun x => W (x 0))).Band n (2 * p) (c + q)
      (verse (birth i) f) := by
  have : Ladder := score.lad
  have hp := (score.roster.proper hi).shape
  intro m x _
  let F : ℋ (X 4 → Ten ℂ) := f ∘ rear (birth i)
  change K.g.Sym _ (fun y => Pour.pairCLM (F y)) _ _ (W (x 0) * _)
  apply Gauge.Sym.clm
  by_cases hx : Ev (rear (birth i) x ∈ stage (birth i))
  · obtain ⟨hd, hl⟩ := stage_range (t := x 0) hi (hx.mono fun h => h.2)
    have hx' : Ev (X.tail (rear (birth i) x) ∈ (birth i).parcel.cage) := hx.mono fun h => h.1
    have hoff : Ev (∀ y, (F ∘ front (birth i)) y = f y) := by
      evt [lift_left] with h; simp [F, h]
    have hF := (hr (x 0)).congr (g := F ∘ front (birth i)) hp (by
      evt [hoff] with he
      exact fun y _ => Eventually.of_forall (fun z => (he z).symm))
    refine .of_one_cost ((recover_value hF hp hx').1.lower le_top) (fun v hv _ => ?_)
    have hvF := word_roll hF hp (by dominance only [hd]) v
    have hb : K.Lo 0 ((birth i).L (x 0)) := by
      unfold Birth.L
      dominance only [hd, hl, hp.tone_lo]
    have hb' : K.Bd (2 * p) ((birth i).L (x 0)) := by
      unfold Birth.L
      dominance only [hl, hp.tone_hi]
    exact (recover_value hvF hp hx').2.trans
      (cost_use n m v.length q (by exact_mod_cast hv)
        (cost_range n q hn hi hd hl hh) hb hb')
  refine Gauge.Sym.zero.congr ?_
  evt [hs, Ev.not_iff.mpr hx, rear_uc (birth i) x 1 le_top] with hs hx hc
  have hc' : IsClosed (stage (birth i)) :=
    ((Parcel.closed_cage _).preimage X.continuous_tail).inter
      ((isClosed_Icc.union isClosed_Icc).preimage (continuous_apply _))
  filter_upwards [hc.continuousAt.preimage_mem_nhds (hc'.isOpen_compl.mem_nhds hx)] with y hy
  exact Classical.byContradiction fun h => hy (hs _ h)

-- end internal

/-- Band for one Eulerian contribution, allowing the wider past interval
of the slot effort. -/
theorem verse_band {i : ℋ BID} (hi : Born i) {f : ℋ (X 4 → Ten ℂ)}
    (hs : Ev (∀ x, f x ≠ 0 →
      X.tail x ∈ (birth i).parcel.cage ∧ x 0 ∈ (birth i).span ∪ (birth i).flight))
    (hr : ∀ t : ℋ ℝ, Roll (birth i).parcel f t fastT ((birth i).d t ^ h * K.val ^ c))
    (hh : Source.m rates - 1 ≤ h) :
    (View.all K (X 4)).Band (root + 500) (2 * p) (c + 1000 * p) (verse (birth i) f) ∧
      (View.all K (X 4)).Band (root / 5) (2 * p) (c - 0.4 * Ep.s * p) (verse (birth i) f) := /-impl-/ by
  have bound {n q} :=
    verse_bound (n := n) (q := q) (c := c) (W := fun _ => 1) hi hs (by simpa using hr) hh
  rw [sub_eq_add_neg]
  exact ⟨bound (.inl ⟨rfl, rfl⟩), bound (.inr ⟨rfl, rfl⟩)⟩

/-- Full CPAt amplitude with envelope slotWeight. -/
@[expose] def slotAmp (b : ℋ Birth) (h : ℝ) (γ : ℋ ℝ) (c : ℝ) : ℋ (ℝ → ℝ) :=
  fun t => b.d t ^ h * b.damp (slotWeight γ c) t

omit [IsChorale] in
theorem slotAmp_move (hg : Ep.Weight γ) (b : ℋ Birth) (h c : ℝ) {s t : ℋ ℝ}
    {C : ℝ} (hs : Ev (|s - t| ≤ C)) :
    K.g.Dom (slotAmp b h γ c s) (slotAmp b h γ c t) := /-impl-/ by
  unfold slotAmp Birth.damp slotWeight
  refine Gauge.Dom.mul ?_ (Gauge.Dom.mul (exp_dom_offset (C := C) ?_)
    ((hg.exp_le (r := C) ?_).mul .refl))
  · simp only [Birth.d, Wedge.depth_rpow]
    refine exp_dom_offset (C := |h * rates.κ| * C) ?_
    evt [hs]
    price only [mul_le_mul_of_nonneg_left hs (abs_nonneg (h * rates.κ))]
  · evt [hs]; price only [hs]
  · evt [hs]; price only [hs]

/-- Improve CP given only an improved value estimate. The profile estimate at
the new price follows by renewing locally in time. -/
theorem CPAt.renew_price [NormedSpace ℂ E] {b : ℋ Birth} {f : ℋ (X 4 → E)}
    (hf : CPAt b h (slotWeight γ c) f) (hb : Shape b.parcel) (hg : Ep.Weight γ)
    (hv : ∀ x : ℋ (X 4), Ev (f x ≠ 0) → Ev (x 0 ∈ Icc (b.slot - 1) b.freeze) →
      Ev (X.tail x ∈ b.parcel.box) → K.g.Dom (f x) (slotAmp b h γ c' (x 0))) :
    CPAt b h (slotWeight γ c') f := /-impl-/ by
  have : Ladder := score.lad
  refine ⟨hf.supp, fun t => ?_⟩
  have day : Thick (Icc t (t + 1)) fastT := by
    refine ⟨.all ordConnected_Icc, t, t + 1, .all (by simp), ?_⟩
    simp only [add_sub_cancel_left, mul_one, fastT]
    dominance only
  have hm (a : ℝ) (u : ℋ ℝ) (hu : Ev (u ∈ Icc t (t + 1))) :=
    slotAmp_move hg b h a (s := u) (t := t) (C := 1) (by evt [hu]; price only [hu.1, hu.2])
  refine Roll.renew hb day (fun u hu => (hf.roll u).mono (hm c u hu))
    (B := slotAmp b h γ c' t) ⟨c - c', ?_⟩ (fun u hu y hy => ?_) (.all (by simp))
  · unfold slotAmp Birth.damp slotWeight
    dominance only
  by_cases z : Ev (f (X.cons u y) = 0)
  · exact Gauge.Dom.zero.congr (z.mono fun e => e.symm)
  refine (hv (X.cons u y) (Ev.not_iff.mpr z) ?_ hy).trans (hm c' u hu)
  evt [hf.supp, Ev.not_iff.mpr z] with h z
  exact (h _ z).2

/-- Improve CP for a slot-localized profile given only an improved *value* estimate,
via packet renewal. -/
theorem CPAt.renew_slot [NormedSpace ℂ E] {b : ℋ Birth} {f : ℋ (X 4 → E)}
    (hf : CPAt b h (fun _ => K.val ^ c) f) (hb : Shape b.parcel)
    (hs : Ev (∀ x, f x ≠ 0 → x 0 ∈ Icc b.slot (b.slot + 1)))
    (hv : ∀ x : ℋ (X 4), Ev (x 0 ∈ Icc b.slot (b.slot + 1)) →
      Ev (X.tail x ∈ b.parcel.box) → K.g.Dom (f x) (b.d (x 0) ^ h * K.val ^ c')) :
    CPAt b h (fun _ => K.val ^ c') f := /-impl-/ by
  have sw (a : ℝ) : Eq (α := ℋ (ℝ → ℝ)) (slotWeight 0 a) (fun _ => K.val ^ a) := by
    funext _ t
    simp [slotWeight]
  rw [← sw] at hf ⊢
  refine hf.renew_price hb .zero fun x nz _ hx => ?_
  have ht : Ev (x 0 ∈ Icc b.slot (b.slot + 1)) := by evt [hs, nz]; exact hs _ nz
  have hl := exp_dom_offset (G := K.g) (s := 0) (t := b.slot - x 0) (C := 1)
    (by evt [ht]; price only [ht.2])
  simp only [slotAmp, Birth.damp, slotWeight, zero_mul, Real.exp_zero, one_mul]
  dominance only [hl, hv x ht hx]

-- begin internal

omit [IsChorale] in
private theorem verse_eq [Cur] (b : Birth) (F : X 4 → Ten ℂ) (x : X 4) :
    verse b F x = Pour.pairCLM (F (rear b x)) := rfl

-- end internal

namespace Sings

variable {u : ℋ (BID → ℝ → ℝ)} {f : ℋ (BID → X 4 → Ten ℂ)}

theorem local_fold (hf : Sings h u f) :
    Ev (∀ (t : ℝ) (x : X 4), |x 0 - t| ≤ 1 →
      chorus f x = ∑ i ∈ watch t, verse (birth i) (f i) x) := /-impl-/ by
  have hs : Ev (∀ i : BID, i.2 ∈ Ep.origins → ∀ x, verse (birth i) (f i) x ≠ 0 →
      x 0 ∈ (birth i).season) := by
    refine Ev.forall_imp.mpr fun i hi => ?_
    evt [(hf i hi).supp, (score.roster.timed hi).time] with hs ht
    intro x hx
    change Pour.pairCLM (f i (rear (birth i) x)) ≠ 0 at hx
    rw [← rear_time (birth i) x]
    exact ht.2.2 (body_span (hs (rear (birth i) x) (fun h => hx (by rw [h, map_zero]))))
  evt [fold_watch (E := Ten ℝ), hs, score.roster.cover] with fw hs hc
  exact fun t x h => fw t _ fun i hi hx => hc i hi _ t h (.inl (hs _ hi x hx))

theorem now (hf : Sings h u f) :
    Ev (∀ x, chorus f x = ∑ i ∈ watch (x 0), verse (birth i) (f i) x) := /-impl-/
  hf.local_fold.mono fun he x => he (x 0) x (by simp)

theorem chorus_sub {u v : ℋ (BID → X 4 → Ten ℂ)} {a b c : ℋ (BID → ℝ → ℝ)}
    (hu : Sings h a u) (hv : Sings h b v) (hd : Sings h c (u - v)) :
    Ev (chorus u - chorus v = chorus (u - v)) := /-impl-/ by
  evt [hu.now, hv.now, hd.now] with hu hv hd
  funext x
  simp only [Pi.sub_apply, hu, hv, hd, verse_eq, map_sub, Finset.sum_sub_distrib]

-- begin internal

private theorem fold_germ (hf : Sings h u f) (x : ℋ (X 4)) :
    Ev (chorus f =ᶠ[𝓝 x]
      fun y => ∑ i ∈ watch (x 0), verse (birth i) (f i) y) := by
  evt [hf.local_fold] with he
  have h : ContinuousAt (fun y => |y 0 - x 0|) x :=
    ((continuous_apply 0).sub continuous_const).abs.continuousAt
  filter_upwards [h.eventually (gt_mem_nhds (a := 1) (by simp))] with y hy
  exact he _ y hy.le

private theorem born_watch {i : ℋ BID} {t : ℋ ℝ} (hi : Ev (i ∈ watch t)) :
    Born i := by
  evt [hi, score.roster.keys] with hi hk; exact hk _ _ hi

-- end internal

theorem dom (hf : Sings h u f) {x : ℋ (X 4)} {A : ℋ ℝ}
    (hb : ∀ i : ℋ BID, Born i → K.g.Dom (verse (birth i) (f i) x) A) :
    K.g.Dom (chorus f x) A := /-impl-/ by
  refine Gauge.Dom.congr ?_ ((hf.fold_germ x).mono fun h => h.self_of_nhds.symm)
  exact (Gauge.Dom.hsum_card fun i hi => hb i (born_watch hi)).trans
    (by dominance only [score.roster.watch (x 0)])

-- begin internal

private theorem off (hf : Sings h u f) {x : ℋ (X 4)}
    (hx : ∀ i : ℋ BID, Born i → ¬ Ev (rear (birth i) x ∈ cpBody (birth i))) :
    Ev (chorus f =ᶠ[𝓝 x] 0) := by
  have hs : Ev (∀ i ∈ watch (x 0), ∀ᶠ y in 𝓝 x, verse (birth i) (f i) y = 0) := by
    refine Ev.forall_imp.mpr fun i hi => ?_
    have hi := born_watch hi
    evt [(hf i hi).supp, Ev.not_iff.mpr (hx i hi), rear_uc (birth i) x 1 le_top] with hs hx hc
    filter_upwards [hc.continuousAt.eventually (body_zero hs hx)] with y hy
    exact (congrArg Pour.pairCLM hy).trans (map_zero _)
  evt [hs, hf.fold_germ x] with hs he
  filter_upwards [he, (eventually_all_finset _).mpr hs] with y he hs
  exact he.trans (Finset.sum_eq_zero hs)

private theorem in_body {i : ℋ BID} {x : ℋ (X 4)} (hi : Born i)
    (hx : Ev (rear (birth i) x ∈ cpBody (birth i))) :
    K.Bd (-0.65 * p) ((birth i).d (x 0)) ∧ Ep.InLane i (Ep.chartInv x) := by
  refine ⟨?_, score.lanes.lane hi (hx.mono fun h => h.1)⟩
  exact ((score.roster.timed hi).span (hx.mono fun h => body_span h)).2

-- end internal

theorem off_near (hf : Sings h u f) {x : ℋ (X 4)} (hx : ¬ nearSlot x) :
    Ev (chorus f =ᶠ[𝓝 x] 0) := /-impl-/ by
  have : Ladder := score.lad
  refine hf.off fun i hi hy => hx ?_
  obtain ⟨hd, hl⟩ := in_body hi hy
  let b : ℋ Birth := birth i
  have he [Cur] : X.tail (Ep.chartInv x) - Cyl.focus =
      Wedge.dil rates (b.d (x 0)) (X.tail (rear b x)) := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (congrArg X.tail (b.com_uncom (Ep.chartInv x))).symm
  unfold nearSlot
  simp only [he]
  refine Scale.Bd.of_dom (Gauge.Dom.pi fun j => ?_)
  simp only [Wedge.dil_apply]
  have hj := com_size (b := b) (t := x 0) (hd.mono (by price only)) j
  exact ((hj.dom.mul (hl.space.dom.clm (ContinuousLinearMap.proj j))).trans
    (by dominance only))

theorem off_wedge (hf : Sings h u f) :
    Ev (∀ a ∈ Icc (0.1 : ℝ) 100, ∀ x ∉ Ep.wedge a, chorus f =ᶠ[𝓝 x] 0) := /-impl-/ by
  have : Ladder := score.lad
  refine Ev.forall_imp.mpr fun a ha =>
    Ev.forall_imp.mpr fun x hx => hf.off fun i hi hy => ?_
  obtain ⟨hd, hl⟩ := in_body hi hy
  have hn : ¬ K.Lo 0 ((birth i).d (x 0)) := by intro he; dominance only [hd, he]
  have he : Ev (x ∈ Ep.wedge a) := by
    evt [ha, hl.wedge hn, score.maps.right] with ha hw hr
    rw [← hr x]
    exact hw a ha
  exact Ev.not_iff.mp hx he

theorem undamped (hf : Sings h (fun _ => slotWeight γ c) f) :
    Sings h (undamp γ c) f := /-impl-/ by
  intro i hi
  refine (hf i hi).relax hi fun t ht => ?_
  have he : Ev (Real.exp (-5) ≤ Real.exp (t - (birth i).slot)) := by
    evt [ht]
    exact Real.exp_le_exp.mpr (by price only [ht.1])
  unfold undamp
  dominance only [he, Real.exp_pos (-5)]

-- begin internal

private theorem rear_uc_watch (hf : Sings h u f) (x : ℋ (X 4))
    (i : ℋ BID) (hi : Ev (i ∈ watch (x 0))) :
    UCAt ⊤ (f i ∘ rear (birth i)) x := by
  have hi := born_watch hi
  exact ((hf i hi).sym hi _).uc.comp (rear_uc (birth i) x)

private theorem ucat (hf : Sings h u f) (x : ℋ (X 4)) :
    UCAt ⊤ (chorus f) x := by
  refine UCAt.congr ?_ (hf.fold_germ x)
  exact UCAt.hsum fun i hi => (hf.rear_uc_watch x i hi).clm Pour.pairCLM

private theorem bound (hf : Sings h (undamp γ c) f) (hh : Source.m rates - 1 ≤ h)
    {n : ℕ} {q : ℝ} (hn : Budget n q) :
    ((View.all K (X 4)).growth γ).Band n (2 * p) (c + q) (chorus f) := by
  intro m x hx
  refine Gauge.Sym.congr ?_ (hf.fold_germ x)
  refine Gauge.Sym.hsum_one (by simpa using (score.roster.watch (x 0)).dom) (fun i hi => ?_)
  have hi := born_watch hi
  refine verse_bound (c := c) (W := fun t => Real.exp (γ * t)) hi ?_ ?_ hh hn m x hx
  · evt [(hf i hi).supp] with hs
    exact fun x hx => body_subset _ (hs x hx)
  · intro t
    apply ((hf i hi).roll t).mono
    unfold Birth.damp undamp slotWeight
    have he : Ev (Real.exp ((birth i).slot - t) * Real.exp (t - (birth i).slot) = 1) := by
      evt []; rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero]
    dominance only [he]

-- end internal

theorem band (hf : Sings h (undamp γ c) f) (hh : Source.m rates - 1 ≤ h) :
    ((View.all K (X 4)).growth γ).Band (root + 500) (2 * p) (c + 1000 * p) (chorus f) := /-impl-/
  hf.bound hh (.inl ⟨rfl, rfl⟩)

theorem deep (hf : Sings h (undamp γ c) f) (hh : Source.m rates - 1 ≤ h) :
    ((View.all K (X 4)).growth γ).Band (root / 5) (2 * p) (c - 0.4 * Ep.s * p) (chorus f) := /-impl-/ by
  rw [sub_eq_add_neg]
  exact hf.bound hh (.inr ⟨rfl, rfl⟩)

end Sings

namespace CPField

variable {f g : ℋ TenF}

-- begin internal

omit [IsChorale] in
private theorem sang (hf : CPField h w f) :
    ∃ F : ℋ (BID → X 4 → Ten ℂ), Ev (f = chorus F) ∧ Sings h (fun _ => w) F := hf

-- end internal

theorem zero : CPField h w 0 := /-impl-/ by
  have hF : Sings h (fun _ => w) (fun _ _ => 0) := fun _ _ => CPAt.zero
  refine ⟨fun _ _ => 0, ?_, hF⟩
  evt [hF.now] with he
  funext x; simp [he, verse_eq]

theorem sub (hf : CPField h w f) (hg : CPField h w g) : CPField h w (f - g) := /-impl-/ by
  obtain ⟨F, he, hF⟩ := hf.sang
  obtain ⟨G, hj, hG⟩ := hg.sang
  have hR : Sings h (fun _ => w) (F - G) :=
    fun i hi => (hF i hi).sub (hG i hi) hi
  refine ⟨F - G, ?_, hR⟩
  evt [he, hj, hF.chorus_sub hG hR] with he hj h
  rwa [he, hj]

theorem add (hf : CPField h w f) (hg : CPField h w g) : CPField h w (f + g) := /-impl-/ by
  simpa only [zero_sub, sub_neg_eq_add] using hf.sub (CPField.zero.sub hg)

theorem smul (hf : CPField h (slotWeight γ c) f) {r : ℋ ℝ} (hr : K.Bd c' r) :
    CPField h (slotWeight γ (c + c')) (r • f) := /-impl-/ by
  obtain ⟨F, he, hF⟩ := hf.sang
  have hR : Sings h (fun _ => slotWeight γ (c + c')) (r • F) :=
    fun i hi => (hF i hi).smul hi fun _ => by unfold slotWeight; dominance only [hr]
  refine ⟨r • F, ?_, hR⟩
  evt [he, hF.now, hR.now] with he h1 h2
  funext x
  simp only [Pi.smul_apply, he, h1, h2, verse_eq, map_smul, Finset.smul_sum]

theorem relax (hf : CPField h w f)
    (hw : ∀ i : ℋ BID, Born i → ∀ t : ℋ ℝ, Ev (t ∈ (birth i).span) →
      K.g.Dom ((birth i).d t ^ h * w t) ((birth i).d t ^ h' * w' t)) :
    CPField h' w' f := /-impl-/ by
  obtain ⟨F, he, hF⟩ := hf.sang
  exact ⟨F, he, fun i hi => (hF i hi).relax hi (hw i hi)⟩

theorem lower_h (hf : CPField h w f) (hh : h' ≤ h) : CPField h' w f := /-impl-/ by
  have : Ladder := score.lad
  refine hf.relax fun i hi t ht => ?_
  have hp : Ev (0 < (birth i).d t) := .all ((birth i).d_pos _)
  dominance only [hp, hh, ((score.roster.timed hi).span ht).2]

theorem grow (hf : CPField h (slotWeight γ c) f) (hc : c ≤ c') :
    CPField h (slotWeight γ c') f := /-impl-/ by
  exact hf.relax fun _ _ _ _ => by unfold slotWeight; dominance only [hc]

theorem off_near (hf : CPField h w f) {x : ℋ (X 4)} (hx : ¬ nearSlot x) :
    Ev (f =ᶠ[𝓝 x] 0) := /-impl-/ by
  obtain ⟨F, he, hF⟩ := hf.sang
  evt [he, hF.off_near hx] with he hx
  rwa [he]

theorem off_wedge (hf : CPField h w f) :
    Ev (∀ a ∈ Icc (0.1 : ℝ) 100, ∀ x ∉ Ep.wedge a, f =ᶠ[𝓝 x] 0) := /-impl-/ by
  obtain ⟨F, he, hF⟩ := hf.sang
  evt [he, hF.off_wedge] with he hx
  rwa [he]

theorem ucat (hf : CPField h w f) (x : ℋ (X 4)) : UCAt ⊤ f x := /-impl-/ by
  obtain ⟨F, he, hF⟩ := hf.sang
  exact (hF.ucat x).congr (he.mono fun h => Eventually.of_forall (congrFun h))

/-- Despite the time-dependent envelope: full reserve with affordable loss. -/
theorem band_growth (hf : CPField h (slotWeight γ c) f) (hh : Source.m rates - 1 ≤ h) :
    ((View.all K (X 4)).growth γ).Band (root + 500) (2 * p) (c + 1000 * p) f := /-impl-/ by
  obtain ⟨F, he, hF⟩ := hf.sang
  intro m x hx
  exact (hF.undamped.band hh m x hx).congr (he.mono fun h => Eventually.of_forall (congrFun h))

/-- Through low reserve: still retain a large gain. -/
theorem deep_growth (hf : CPField h (slotWeight γ c) f) (hh : Source.m rates - 1 ≤ h) :
    ((View.all K (X 4)).growth γ).Band (root / 5) (2 * p) (c - 0.4 * Ep.s * p) f := /-impl-/ by
  obtain ⟨F, he, hF⟩ := hf.sang
  intro m x hx
  exact (hF.undamped.deep hh m x hx).congr (he.mono fun h => Eventually.of_forall (congrFun h))

theorem band_all (hf : CPField h (slotWeight 0 c) f) (hh : Source.m rates - 1 ≤ h) :
    (View.all K (X 4)).Band (root + 500) (2 * p) (c + 1000 * p) f := /-impl-/ by
  rw [← Ep.globalV.zero]
  exact hf.band_growth hh

theorem deep_all (hf : CPField h (slotWeight 0 c) f) (hh : Source.m rates - 1 ≤ h) :
    (View.all K (X 4)).Band (root / 5) (2 * p) (c - 0.4 * Ep.s * p) f := /-impl-/ by
  rw [← Ep.globalV.zero]
  exact hf.deep_growth hh

-- begin internal

private def der [Cur] (j : Fin 4) (b : Birth) (F : X 4 → Ten ℂ) : X 4 → Ten ℂ :=
  pd j (F ∘ rear b) ∘ front b

private theorem cp_der (j : Fin 4) {i : ℋ BID} {F : ℋ (X 4 → Ten ℂ)}
    (hi : Born i) (hF : CPAt (birth i) h (slotWeight γ c) F) :
    CPAt (birth i) (h - 1) (slotWeight γ (c + 10 * Ep.a)) (der j (birth i) F) := by
  have : Ladder := score.lad
  refine CPAt.intro_span hi ?_ ?_
  · refine Ev.forall_iff.mpr fun x => ?_
    evt [hF.supp, lift_left, rear_uc (birth i) (front (birth i) x) 1 le_top] with hs hl hc
    contrapose!
    intro hx
    rw [← hl (birth i) x] at hx
    have he : (F ∘ rear (birth i)) =ᶠ[𝓝 (front (birth i) x)] 0 :=
      hc.continuousAt.eventually (body_zero hs hx)
    exact (pd_congr j he).trans (pd_const ..)
  · intro t ht
    have hp := (score.roster.proper hi).shape
    have hr := (hF.roll t).congr (g := (F ∘ rear (birth i)) ∘ front (birth i)) hp (by
      evt [lift_left] with hl
      exact fun _ _ => Eventually.of_forall (fun _ => by simp [hl]))
    apply (hr.pd_euler hp (by dominance only [((score.roster.timed hi).span ht).2]) j).mono
    unfold slotWeight Birth.L Birth.damp
    have hd : Ev (0 < (birth i).d t) := .all ((birth i).d_pos _)
    dominance only [hd, hp.tone_hi]

-- end internal

/-- Eulerian derivative preserves CP with one power less depth decay and a minor tone cost. -/
theorem pd_field (hf : CPField h (slotWeight γ c) f) (i : Fin 4) :
    CPField (h - 1) (slotWeight γ (c + 10 * Ep.a)) (pd i f) := /-impl-/ by
  obtain ⟨F, he, hF⟩ := hf.sang
  let G : ℋ (BID → X 4 → Ten ℂ) := fun j => der i (birth j) (F j)
  have hG : Sings (h - 1) (fun _ => slotWeight γ (c + 10 * Ep.a)) G :=
    fun j hj => cp_der i hj (hF j hj)
  suffices hd : Ev (∀ x, pd i f x = chorus G x) from
    ⟨G, hd.mono (fun h => funext h), hG⟩
  refine Ev.forall_iff.mpr fun x => ?_
  have hd : Ev (∀ j ∈ watch (x 0), DifferentiableAt ℝ (F j ∘ rear (birth j)) x) :=
    Ev.forall_imp.mpr fun j hj => (hF.rear_uc_watch x j hj 1 le_top).mono (fun h => h.diff (by simp))
  evt [he, hF.fold_germ x, hd, hG.now, lift_right] with he hsum hd hG hr
  rw [he, pd_congr i hsum, hG, pd_sum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [verse_eq]
    simp only [G, der, Function.comp_apply, hr]
    exact pd_clm i Pour.pairCLM (hd j hj)
  · intro j hj
    exact Pour.pairCLM.differentiableAt.comp x (hd j hj)

/-- Slow multiplication preserves CP: complexify the operator to act on profiles. -/
theorem mul_clm (hf : CPField h (slotWeight γ c) f)
    {M : ℋ (X 4 → Ten ℝ →L[ℝ] Ten ℝ)} (hM : (View.all K (X 4)).Band 0 z c' M) :
    CPField h (slotWeight γ (c + c')) (fun x => M x (f x)) := /-impl-/ by
  have : Ladder := score.lad
  obtain ⟨F, he, hF⟩ := hf.sang
  let G : ℋ (BID → X 4 → Ten ℂ) :=
    fun i y => Pour.chord (M (front (birth i) y)) (F i y)
  have hG : Sings h (fun _ => slotWeight γ (c + c')) G := by
    intro i hi
    refine CPAt.intro_span hi ?_ ?_
    · evt [(hF i hi).supp] with hs
      exact fun y hy => hs y (fun h => hy (by simp [G, h]))
    · intro t ht
      refine (Roll.factor
        ((hF i hi).roll t) (score.roster.proper hi).shape
        (by dominance only [((score.roster.timed hi).span ht).2])
        (fun _ _ => (hM.all_sym (by price only) _).clm Pour.chord)).mono ?_
      unfold slotWeight Birth.damp
      dominance only
  refine ⟨G, ?_, hG⟩
  evt [he, hF.now, hG.now, lift_right] with he h1 h2 hr
  funext x
  rw [he, h1, h2, map_sum]
  simp only [verse_eq, G, hr, Pour.pair_chord]

-- begin internal

private theorem word (hf : CPField h (slotWeight γ c) f) (v : List (Fin 4)) :
    CPField (h - v.length) (slotWeight γ (c + v.length * (10 * Ep.a))) (pds v f) := by
  induction v with
  | nil => simpa [pds_nil]
  | cons j v ih =>
    simpa only [pds_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ← sub_sub, add_mul,
      one_mul, ← add_assoc] using ih.pd_field j

-- end internal

end CPField

theorem CPDisp.pds_clm {f : ℋ TenF} (hf : CPDisp (slotWeight γ c) f)
    {M : ℋ (X 4 → Ten ℝ →L[ℝ] Ten ℝ)} (hM : (View.all K (X 4)).Band 0 z c' M)
    (v : List (Fin 4)) (hv : v.length ≤ 2) :
    Ep.Slot γ (c + c' + 2 * p) (fun x => M x (pds v f x)) := /-impl-/ by
  have : Ladder := score.lad
  refine ((hf.word v).mul_clm hM).relax fun i hi t ht => ?_
  obtain ⟨hl, hu⟩ := (score.roster.timed hi).span ht
  have hp : Ev (0 < (birth i).d t) := .all ((birth i).d_pos _)
  unfold slotWeight
  dominance only [hp, hl, hu, hv]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
