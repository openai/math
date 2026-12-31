module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutWharf
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshopAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCenter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Geometry of matching on the deep rectangle

Used throughout Match.

1. For one tape, the estimation domain is a closed rectangle in
   comoving `(t, z, y₁, y₂)`. `Boxed` here means in this domain
   (`Wharf.box`, **different from** the tape domain `Case.box`).
   `Early` is the time-range condition; `Edge` is the subset of
   times when splicing occurs.
2. `Tape.cover`, `Tape.inside`: every point of the rectangle is
   covered by the tape, by longitudinal IVT. Conversely on the tape,
   outside the rectangle (but at an early time), one has power decay
   of the tape weight `rc`.
3. A bootstrapping argument on the rectangle. Abstracted from the
   specific fields of the matching problem.
   * `Tape.restore`: renew comoving-coordinate estimates from plot
     estimates on this rectangle. (Through the bootstrap, no
     enlargement of the domain and no change of symbol class needed.)
   * `amplify`: accuracy theorem from a lossy estimate for ∂z of the
     axial derivative, with initialization below and to the left.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Admiralty

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section
open scoped Dominance EvRW Price VDom
section
open scoped Tactic.Generic VPrice

open Ribbon Wharf Filter Topology

/-- Background assumptions including the tape geometry workshop. -/
class Atlas [Epoch] : Prop where
  good : Source.Good cfg rates
  shop : Workshop

theorem atlas : Usually Atlas := by
  generic e =>
    exact ⟨demand% rates_good, demand% workshop⟩

variable [Epoch]

/-! ## Scales -/

def breadth : ℋ ℝ := R0 ^ (-0.1 : ℝ)

lemma breadth_pos : Ev (0 < breadth) := by
  unfold breadth
  dominance only

lemma shutter_pos : Ev (0 < shutter) := by
  dominance only

lemma breadth_mag : H.Mag (-0.1 * σ0) breadth := by
  unfold breadth
  dominance only

lemma p_pos : 0 < p := Epoch.tiny_pos _

section
variable [Atlas]

lemma κ_pos : 0 < rates.κ := Atlas.good.pos

lemma α_close (i : Fin 2) : |rates.α i - α| < α ^ 3 := Atlas.good.near i

variable [Ladder]

lemma α_low (i : Fin 2) : 0.99 * α ≤ rates.α i := by
  price only [α_close i]

end

variable {l : ℋ Kit.Lens} {t : ℋ ℝ}

def Early (l : ℋ Kit.Lens) (t : ℋ ℝ) : Prop := Ev (time l t)

lemma depth_pos : Ev (0 < depth l t) := Ev.all (Real.exp_pos _)

lemma Early.left (ht : Early l t) : Ev (start l ≤ t) :=
  Ev.mono ht (fun h => h.1)

lemma Early.bound (ht : Early l t) : K.Bd (-0.30 * p) (depth l t) := by
  have : Ev (depth l t ≤ K.val ^ (-0.30 * p)) := Ev.mono ht (fun h => h.2)
  dominance only [this, depth_pos (l := l) (t := t)]

lemma Early.tiny (ht : Early l t) : ¬ K.Lo 0 (depth l t) := by
  dominance only [ht.bound, p_pos]

lemma Early.frost (ht : Early l t) : Frost (rail l) (t - l.t) :=
  Frost.iff.mpr (Fleck.zero_iff.mpr ht.tiny)

lemma Early.pow (ht : Early l t) {b : ℝ} (hb : 0 ≤ b) :
    K.Bd (-0.30 * p * b) (depth l t ^ b) := by
  dominance only [ht.bound, depth_pos (l := l) (t := t), hb]

lemma Early.gain [Ladder] (ht : Early l t) {b : ℝ} (hb : 0.01 * α ≤ b) :
    H.Bd (-Epoch.big 48_000_000) (depth l t ^ b) := by
  have h : K.Bd (-0.30 * p * (0.01 * α)) (depth l t ^ b) :=
    (ht.pow (by price only [hb])).mono (mul_le_mul_of_nonpos_left hb (by price only))
  dominance only [h]

/-- The actual splice range. -/
def Edge (l : ℋ Kit.Lens) (t : ℋ ℝ) : Prop :=
  Ev (depth l t ∈ Set.Icc (K.val ^ (-0.50 * p)) (K.val ^ (-0.30 * p)))

lemma Edge.lower (ht : Edge l t) : K.Lo (-0.50 * p) (depth l t) := by
  have : Ev (K.val ^ (-0.50 * p) ≤ depth l t) := Ev.mono ht (fun h => h.1)
  dominance only [this]

section
variable [Atlas]

lemma depth_strictMono [Cur] (j : Kit.Lens) : StrictMono (depth j) :=
  fun _ _ h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) κ_pos)

lemma Early.mono (ht : Early l t) {a : ℋ ℝ} (ha : Ev (start l ≤ a ∧ a ≤ t)) :
    Early l a := by
  unfold Early at *
  evt [ht, ha]
  exact ⟨ha.1, ((depth_strictMono l).monotone ha.2).trans ht.2⟩

lemma depth_negl : K.Negl (depth l (start l)) := by
  change K.Negl (Real.exp (rates.κ * ((album l).s.lo + l.t - l.t)))
  simp only [add_sub_cancel_right]
  exact Tariff.early_negl κ_pos

lemma depth_two_negl : K.Negl (depth l (start l + 2)) := by
  have : Ev (depth l (start l + 2) = depth l (start l) * Real.exp (rates.κ * 2)) := by
    evt []
    unfold depth Wedge.depth
    rw [← Real.exp_add]
    congr 1
    ring
  dominance only [this, depth_negl (l := l)]

lemma two_early : Early l (start l + 2) := by
  exact Ev.and_iff.mpr ⟨Ev.all (le_add_of_nonneg_right (by norm_num)),
    by dominance only [depth_two_negl (l := l)]⟩

lemma start_early : Early l (start l) :=
  two_early.mono (Ev.all ⟨le_rfl, le_add_of_nonneg_right (by norm_num)⟩)

lemma Edge.left (ht : Edge l t) : Ev (start l + 2 ≤ t) := by
  have : Ev (depth l (start l + 2) ≤ depth l t) := by
    dominance only [ht.lower, depth_two_negl (l := l), depth_pos (l := l) (t := t)]
  exact this.mono fun h => (depth_strictMono l).le_iff_le.mp h

lemma Edge.early (ht : Edge l t) : Early l t := by
  have := ht.left
  unfold Edge at ht
  unfold Early
  evt [ht, this]
  exact ⟨(le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)).trans this, ht.2⟩

/-! ## Cold times -/

lemma cold_lt {s : ℋ ℝ} (hs : Frost (rail l) s) (a : ℝ) : Ev (s < a) :=
  hs.lt (Ev.all κ_pos.le) (show ordinary.Dom rates.κ 1 by dominance only)
    (by dominance only)

lemma cold_mast (ok : Ev l.Ok) {s : ℋ ℝ} (hs : Frost (rail l) s) :
    Ev (s ≤ (rail l).mast) := by
  obtain ⟨c, hc⟩ := (Atlas.shop.per ok).mast
  evt [cold_lt hs c, hc] with lt hc
  exact lt.le.trans hc.1

lemma Early.length (ht : Early l t) : K.Bd 0 (t - start l) := by
  have hleft : Ev (0 ≤ t - start l) := ht.left.mono fun h => sub_nonneg.mpr h
  have : Ev (t - start l ≤ -(-(Real.log K.val) ^ 2)) := by
    evt [cold_lt ht.frost 0] with h
    change t - (-(Real.log K.val) ^ 2 + l.t) ≤ _
    linarith only [h]
  dominance only [hleft, this, Tariff.early_bd]

lemma Early.cold_hi (ht : Early l t) (ok : Ev l.Ok) :
    Ev (t - l.t ≤ (album l).hi - 2 * breadth) := by
  have hw : Ev (breadth < 1) := by
    have : Fleck breadth 0 := Tariff.width
    dominance only [Fleck.zero_iff.mp this]
  evt [cold_lt ht.frost (-2), hw, (Atlas.shop.per ok).terminal] with h hw hi
  linarith only [h, hw, hi.2]

lemma Early.span (ht : Early l t) (ok : Ev l.Ok) :
    Ev (t - l.t ∈ Set.Icc (album l).s.lo (album l).hi) := by
  evt [ht.left, ht.cold_hi ok, breadth_pos] with h hc hw
  exact ⟨le_sub_iff_add_le.mpr h, by linarith only [hc, hw]⟩

end

/-! ## Label -/

variable {σ : ℋ Seed} {R : ℋ ℝ}

def label (σ : Seed) : X 3 := X.cons σ.z σ.y

omit [Epoch] in
lemma label_eq (s : Seed) : (s.label 0).1 = label s := by
  simp only [Seed.label, label, add_zero]

lemma label_near (h : SeedOK (rail l) R σ) : Fleck (label σ) (rail l).key.1 := by
  have h0 : Ev (|(0 : ℝ)| ≤ 16 * shutter) := by dominance only
  simpa only [label_eq] using (h.key _ h0).fst

lemma label_bound [Atlas] (ok : Ev l.Ok) (h : SeedOK (rail l) R σ) :
    ordinary.Dom (label σ) 1 := by
  refine (label_near h).bounded ?_
  vdom [(Atlas.shop.per ok).key.1, Ev.all (norm_fst_le (rail l).key)]

lemma label_off [Atlas] (ok : Ev l.Ok) (h : SeedOK (rail l) R σ) :
    ordinary.Dom (1 : ℋ ℝ) ‖X.tail (label σ)‖ := by
  vdom [(label_near h).tail.not_lo, (Atlas.shop.per ok).label.1]

/-! ## The box -/

def Boxed (l : ℋ Kit.Lens) (σ : ℋ Seed) (u : ℋ (X 4)) : Prop := Ev (Wharf.box l σ u)

variable {u : ℋ (X 4)}

lemma Boxed.early (hu : Boxed l σ u) : Early l (u 0) :=
  Ev.mono hu fun h => h.1

lemma Boxed.long (hu : Boxed l σ u) :
    Ev (|(X.tail u) 0 - σ.z| ≤ 3 * shutter) := Ev.mono hu fun h => h.2.1

lemma Boxed.wide (hu : Boxed l σ u) :
    Ev (‖X.tail (X.tail u) - σ.y‖ ≤ breadth ^ 2 / 4) := Ev.mono hu fun h => h.2.2

lemma Boxed.labelled (hu : Boxed l σ u) : Fleck (X.tail u) (label σ) := by
  have a : Fleck ((X.tail u) 0) σ.z :=
    .of_not_lo (by dominance only [hu.long, Fleck.zero_iff.mp Tariff.narrow])
  have b : Fleck (X.tail (X.tail u)) σ.y := by
    have hb : Fleck breadth 0 := Tariff.width
    exact .of_not_lo (by dominance only [hu.wide, Fleck.zero_iff.mp hb])
  simpa only [X.cons_tail, label] using a.cons b

lemma Boxed.bounded [Atlas] (ok : Ev l.Ok) (h : SeedOK (rail l) R σ)
    (hu : Boxed l σ u) : ordinary.Dom (X.tail u) 1 :=
  hu.labelled.bounded (label_bound ok h)

/-! ## Locating a tape -/

variable {n : ℕ} {r : Reel n}
variable {x y : ℋ (X 4)}

/-- Assumptions on the tape not requiring calibration. -/
structure Tape (r : Reel n) (l : ℋ Kit.Lens) : Prop where
  valid : r.Valid
  ok : Ev l.Ok

lemma Tape.seed (h : Tape r l) : SeedOK (rail l) r.R (r.seed l r.p) :=
  (h.valid.seed h.ok).base

lemma Tape.step (h : Tape r l) (i : Fin n) :
    K.g.StepEnv (fun t => r.pc l t i) :=
  (h.valid.inner h.ok).step i

lemma Tape.product [Atlas] (h : Tape r l) :
    (r.reed l).InnerProduct (rail l) (r.seed l) :=
  Atlas.shop.inner h.ok (h.valid.inner h.ok) (h.valid.seed h.ok)

lemma draw_here (hy : Ev (y ∈ (album l).box)) : On (rail l) y := by
  unfold On
  evt [hy, breadth_pos] with hy hw
  rcases hy with ⟨hc, hlo, hhi⟩
  exact ⟨hc, hlo, hhi.trans (sub_le_self _ hw.le)⟩

lemma on_reed (on : r.On l y x) : On (rail l) y := draw_here on.box

def moving (r : Reel n) (l : ℋ Kit.Lens) : ℋ (X 4 → Ray.Phase 3) :=
  (r.reed l).moving (rail l) (r.seed l) r.p

def point (r : Reel n) (l : ℋ Kit.Lens) : ℋ (X 4 → X 4) := fun y =>
  X.cons (y 3 + l.t) (plane (moving r l y) (xx y))

section

variable [Atlas]

lemma Tape.tail (h : Tape r l) (hy : On (rail l) y) (hc : Frost (rail l) (y 3)) :
    (r.reed l).Tail (rail l) (r.seed l) (r.tube l) y :=
  h.product.drawn.tail hy (cold_mast h.ok hc)

lemma Tape.mapping (h : Tape r l) (hy : On (rail l) y) (hc : Frost (rail l) (y 3)) :
    Ev ((r.reed l).fwd (rail l) (r.tube l) r.p y + (album l).offset = point r l y ∧
      album.place (r.tubes r.p) l y = lab l (r.L l r.p) (point r l y)) := by
  evt [(h.tail hy hc).map] with e
  obtain ⟨e₁, e₂, -⟩ := e.self_of_nhds
  dsimp only [Reel.reed] at e₁ e₂
  change _ ∧ (r.tube l r.p).emb y + _ = _
  have s : X.cons (y 3) (plane (moving r l y) (xx y)) + (album l).offset = point r l y := by
    simp only [Case.offset, ← X.cons_add, add_zero]
    rfl
  constructor
  · exact (congrArg (· + (album l).offset) e₁).trans s
  · rw [e₂, ← s]
    exact ((rail l).map_center ..).symm

lemma Tape.timestamp (h : Tape r l) (on : r.On l y x) (hc : Frost (rail l) (y 3)) :
    Ev (y 3 + l.t = x 0) := by
  evt [on.place, h.mapping (on_reed on) hc] with he hp
  exact congrArg (fun z => z 0) (hp.2.symm.trans he)

lemma Tape.icy (h : Tape r l) (on : r.On l y x) (ht : Early l (x 0)) :
    Frost (rail l) (y 3) := by
  have he : Fleck (x 0) (y 3 + l.t) := by
    refine Fleck.trans (.of_eq ?_) (h.product.placed (on_reed on)).2.2.2
    exact on.place.mono fun e => congrArg (fun z => z 0) e.symm
  refine ht.frost.near (show ordinary.Dom rates.κ 1 by dominance only) ?_
  vdom [he.not_lo]

end

/-! ## Moving launch planes -/

/-- Phase at centered time t and longitudinal coordinate a. -/
private def line (r : Reel n) (l : ℋ Kit.Lens) : ℋ (ℝ → ℝ → Ray.Phase 3) :=
  fun t a => moving r l (ixt a 0 t)

private lemma moving_eq (r : Reel n) (l : ℋ Kit.Lens) [Cur] (y : X 4) :
    moving r l y = line r l (y 3) (y 0) := rfl

/-- At a position a, the phase and its plane are centered accurately. -/
private structure Centered [Cur] (σ : Seed) (a : ℝ) (w : Ray.Phase 3) : Prop where
  nz : w.2 0 ≠ 0
  angular : ‖X.tail w.1 - σ.y‖ ≤ breadth ^ 2 / 8
  long : ∀ x : X 2, ‖x‖ ≤ breadth → |plane w x 0 - (σ.z + a)| ≤ shutter / 2

variable {a : ℋ ℝ}

section
variable [Ladder]

private lemma centered_of {w : ℋ (Ray.Phase 3)} (hw : ordinary.Dom (σ.label a) 1)
    (he : H.Bd (-10) (w - σ.label a))
    (hp : ordinary.Dom (1 : ℋ ℝ) (w.2 0)) :
    Ev (Centered σ a w) := by
  have ang : Ev (‖X.tail w.1 - σ.y‖ ≤ breadth ^ 2 / 8) := by
    have ht : H.Bd (-10) (X.tail w.1 - σ.y) := by
      simpa only [Prod.fst_sub, Seed.label, X.tail_sub, X.tail_cons] using he.fst.tail
    dominance only [ht, breadth_mag]
  have long : Ev (∀ x : X 2, ‖x‖ ≤ breadth → |plane w x 0 - (σ.z + a)| ≤ shutter / 2) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have hz : H.Bd (-10) (w.1 0 - (σ.z + a)) := he.fst.coord 0
    have hw' : ordinary.Dom w 1 := by dominance only [he, hw]
    have hh : K.g.Dom (-(X.tail w.2 ⬝ᵥ x) / w.2 0) breadth := by
      have hd : ordinary.Dom (X.tail w.2 ⬝ᵥ x) (1 * breadth) := hw'.snd.tail.dot (Gauge.Dom.of_le
        (hx.mono fun h => h.trans (le_abs_self _)))
      dominance only [hp, hd]
    have : Ev (plane w x 0 - (σ.z + a) =
        (w.1 0 - (σ.z + a)) + (-(X.tail w.2 ⬝ᵥ x) / w.2 0)) := by
      evt []
      simp only [plane, Pi.add_apply, X.cons_zero]
      abel
    dominance only [hz, hh, this, breadth_mag, shutter_pos]
  have hn : Ev (w.2 0 ≠ 0) := by dominance only [hp]
  evt [hn, ang, long]
  exact ⟨hn, ang, long⟩

private lemma Tape.centered [Atlas] (h : Tape r l) (hy : On (rail l) y)
    (ht : Early l (y 3 + l.t)) :
    Ev (Centered (r.seed l r.p) (y 0) (moving r l y) ∧ ContinuousAt (moving r l) y) := by
  have hc : Frost (rail l) (y 3) := by simpa only [add_sub_cancel_right] using ht.frost
  have g := h.tail hy hc
  have hw : Ev (|y 0| ≤ 16 * shutter) := by
    unfold On at hy
    evt [hy, shutter_pos] with hy hp
    refine hy.1.1.trans ?_
    change 8 * shutter ≤ 16 * shutter
    linarith only [hp]
  have hs := (h.seed.compact _ hw).1
  have hd : ordinary.Sym 1
      (fun x => moving r l x - (r.seed l r.p).label (x 0))
      y (fun _ => 1) (depth l (y 3 + l.t) ^ (0.1 * rates.α 0)) := by
    simp only [depth, Wedge.depth, add_sub_cancel_right]
    exact g.correction.slope
  refine Ev.and_iff.mpr ⟨centered_of hs.val.fst ?_ g.z_mag, ?_⟩
  · have hα : 0.01 * α ≤ 0.1 * rates.α 0 := by price only [α_low 0]
    dominance only [hd.val, ht.gain hα]
  · evt [hs.uc 0 (by simp), hd.uc 0 (by simp)] with hs hd
    have hs' : ContinuousAt (fun x : X 4 => (r.seed l r.p).label (x 0)) y :=
      hs.continuousAt.fst.comp (f := fun x : X 4 => x 0) ((continuous_apply _).continuousAt)
    simpa only [Pi.add_def, sub_add_cancel] using hd.continuousAt.add hs'

end

/-! ## Coverage -/

private lemma exists_plane [Cur] (σ : Seed) (w : ℝ → Ray.Phase 3)
    (h : ∀ a, |a| ≤ 4 * shutter → Centered σ a (w a) ∧ ContinuousAt w a)
    (hs : 0 < shutter) (hb : 0 ≤ breadth) (hbb : breadth ≤ 1)
    (z : X 3) (hz : |z 0 - σ.z| ≤ 3 * shutter)
    (hy : ‖X.tail z - σ.y‖ ≤ breadth ^ 2 / 4) :
    ∃ a : ℝ, ∃ x : X 2,
      |a| ≤ 4 * shutter ∧ ‖x‖ ≤ breadth / 2 ∧ plane (w a) x = z := by
  -- For each choice of a, choose transverse coordinate x exactly.
  -- Now vary a to position the plane longitudinally.
  let l := -(4 * shutter)
  let r := 4 * shutter
  let x := fun a => X.tail z - X.tail (w a).1
  let f := fun a => plane (w a) (x a) 0
  have lt : l ≤ r := _root_.neg_le_self (by positivity)
  have small (a) (ha : a ∈ Set.Icc l r) : ‖x a‖ ≤ breadth / 2 := by
    have ha' := (h a (abs_le.mpr ha)).1.angular
    unfold x
    vprice only [hb, hbb, ha', hy]
  have near (a) (ha : a ∈ Set.Icc l r) : |f a - (σ.z + a)| ≤ shutter / 2 :=
    (h a (abs_le.mpr ha)).1.long _ ((small a ha).trans (half_le_self hb))
  have range : z 0 ∈ Set.Icc (f l) (f r) := by
    have h1 := near l ⟨le_rfl, lt⟩
    have h2 := near r ⟨lt, le_rfl⟩
    unfold l at h1
    unfold r at h2
    unfold l r
    price only [h1, h2, hz]
  have cont : ContinuousOn f (Set.Icc l r) := by
    intro a ha
    obtain ⟨c, hw⟩ := h a (abs_le.mpr ha)
    have nz := c.nz
    apply ContinuousAt.continuousWithinAt
    simp only [f, x, plane, Pi.add_apply, X.cons_zero, dotProduct]
    fun_prop (disch := assumption)
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc lt cont range
  refine ⟨a, x a, abs_le.mpr ha, small a ha, X.ext_tail hfa ?_⟩
  simp only [plane, x, X.tail_add, X.tail_cons]
  abel

section
variable [Atlas] [Ladder]

private lemma Tape.traverse (h : Tape r l) (ht : Early l t) :
    Ev (∀ a, |a| ≤ 4 * shutter →
      Centered (r.seed l r.p) a (line r l (t - l.t) a) ∧
      ContinuousAt (line r l (t - l.t)) a) := by
  refine Ev.forall_iff.mpr fun a => Ev.imp_iff.mpr fun ha => ?_
  let y : ℋ (X 4) := ixt a 0 (t - l.t)
  have hy : On (rail l) y := by
    unfold On
    evt [ha, ht.span h.ok, shutter_pos, breadth_pos] with ha ht hs hb
    refine ⟨⟨?_, ?_⟩, ht⟩
    · change |a| ≤ 8 * shutter
      linarith only [ha, hs]
    · have he : xx y = 0 := by ext i; fin_cases i <;> rfl
      change ‖xx y‖ ≤ breadth
      simpa only [he, norm_zero] using hb.le
  have ht' : Early l (y 3 + l.t) := by
    change Early l (t - l.t + l.t)
    simpa only [sub_add_cancel]
  evt [h.centered hy ht'] with c
  exact ⟨c.1, c.2.comp (f := fun b => ixt b 0 (t - l.t)) (hasDerivAt_ixt_u ..).continuousAt⟩

private lemma Tape.locate (h : Tape r l) (hu : Boxed l (r.seed l r.p) u) :
    Ev (∃ y ∈ (album l).box, (album l).Narrow y ∧
      y 3 = u 0 - l.t ∧ point r l y = u) := by
  have hbb : Ev (breadth ≤ 1) := by dominance only [breadth_mag]
  evt [h.traverse hu.early, shutter_pos, breadth_pos, hbb, hu.long, hu.wide,
    hu.early.span h.ok, hu.early.cold_hi h.ok] with tr hs hb hbb hz hy span hi
  obtain ⟨a, v, ha, hv, e⟩ := exists_plane _ _ tr hs hb.le hbb _ hz hy
  let y := ixt a v (u 0 - l.t)
  have he : xx y = v := by ext i; fin_cases i <;> rfl
  rw [← he] at hv
  refine ⟨y, ?_, ⟨ha, hv⟩, rfl, ?_⟩
  · refine ⟨⟨?_, hv.trans (half_le_self hb.le)⟩, span.1, ?_⟩
    · change |a| ≤ 8 * shutter
      linarith only [hs, ha]
    · change u 0 - l.t ≤ (album l).hi - breadth
      linarith only [hi, hb]
  · rw [point, he, moving_eq]
    change X.cons (u 0 - l.t + l.t) (plane (line r l (u 0 - l.t) a) v) = u
    rw [sub_add_cancel, e, X.cons_tail]

end

/-! ## The nontiny part lies in the matching box -/

private lemma core [Ladder] (h : K.Lo 0 ((album l).s.rc y)) :
    Ev (|y 0| ≤ 2 * shutter ∧ ‖xx y‖ ≤ breadth ^ 2 / 8) := by
  let d : ℋ ℝ := max (|y 0| - shutter) 0 + ‖xx y‖
  have he : Ev (|y 0| - shutter ≤ d ∧ ‖xx y‖ ≤ d) := by
    evt []
    price!
  change K.Lo 0 (1 + R0 ^ (0.25 : ℝ) * d)⁻¹ at h
  have hs : Ev (d ≤ shutter) := by dominance only [h, shutter_pos]
  have hb : Ev (d ≤ breadth ^ 2 / 8) := by dominance only [h, breadth_mag]
  evt [he, hs, hb]
  exact ⟨by linarith only [he.1, hs], he.2.trans hb⟩

section
variable [Atlas] [Ladder]

private lemma Tape.safe_point (h : Tape r l) (hy : On (rail l) y)
    (ht : Early l (y 3 + l.t)) (hn : K.Lo 0 ((album l).s.rc y)) :
    Ev (Wharf.box l (r.seed l r.p) (point r l y) ∧
      (X.tail (point r l y)) 0 ≠ (r.seed l r.p).z - 3 * shutter) := by
  have hc := (h.centered hy ht).mono fun e => e.1
  unfold Early at ht
  unfold On at hy
  evt [ht, hc, hy, core hn, shutter_pos] with ht hc hy hcore hs
  have hz := hc.long (xx y) hy.1.2
  have hz' : |plane (moving r l y) (xx y) 0 - (r.seed l r.p).z| < 3 * shutter := by
    price only [hz, hcore.1, hs]
  simp only [Wharf.box, point, X.tail_cons, X.cons_zero]
  refine ⟨⟨ht, hz'.le, ?_⟩, by price only [hz']⟩
  change _ ≤ breadth ^ 2 / 4
  simp only [plane, X.tail_add, X.tail_cons]
  vprice only [hc.angular, hcore.2]

lemma Tape.inside (h : Tape r l) (on : r.On l y x) (ht : Early l (x 0))
    (hn : K.Lo 0 ((album l).s.rc y)) (hσ : Ev (r.seed l r.p = σ)) :
    ∃ u : ℋ (X 4), Boxed l σ u ∧ Ev (lab l (r.L l r.p) u = x) := by
  have hy := on_reed on
  have hc := h.icy on ht
  have ht' : Early l (y 3 + l.t) := by
    unfold Early at *
    evrw [h.timestamp on hc]
    exact ht
  refine ⟨point r l y, ?_, ?_⟩
  · unfold Boxed
    evrw [← hσ]
    exact (h.safe_point hy ht' hn).mono fun e => e.1
  · evt [h.mapping hy hc, on.place] with e p
    exact e.2.symm.trans p

/-- Exact coverage. -/
lemma Tape.cover (h : Tape r l) (hσ : Ev (r.seed l r.p = σ))
    (hu : Boxed l σ u) :
    ∃ y : ℋ (X 4),
      r.On l y (lab l (r.L l r.p) u) ∧
      Ev ((album l).Narrow y ∧
        y 3 + l.t = u 0 ∧
        y 3 ≤ (rail l).mast ∧
        (r.reed l).fwd (rail l) (r.tube l) r.p y + (album l).offset = u) ∧
      (Ev ((X.tail u) 0 = σ.z - 3 * shutter) → ¬ K.Lo 0 ((album l).s.rc y)) := by
  have hu' : Boxed l (r.seed l r.p) u := by
    unfold Boxed
    evrw [hσ]
    exact hu
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp (h.locate hu')
  have hb : Ev (y ∈ (album l).box) := hy.mono fun e => e.1
  have he : Ev (y 3 = u 0 - l.t) := hy.mono fun e => e.2.2.1
  have he' : Ev (y 3 + l.t = u 0) := he.mono fun e => eq_sub_iff_add_eq.mp e
  have ht : Early l (y 3 + l.t) := by
    unfold Early
    evrw [he']
    exact hu.early
  have hc : Frost (rail l) (y 3) := by simpa only [add_sub_cancel_right] using ht.frost
  have em := h.mapping (draw_here hb) hc
  refine ⟨y, ⟨h.ok, hb, ?_⟩, ?_, ?_⟩
  · evt [em, hy]
    rw [← hy.2.2.2]
    exact em.2
  · evt [em, hy, he', cold_mast h.ok hc] with em hy he' hm
    exact ⟨hy.2.1, he', hm, em.1.trans hy.2.2.2⟩
  · intro hp hn
    have hbad := h.safe_point (draw_here hb) ht hn
    apply Ev.const_iff.mp
    evt [hbad, hp, hσ, hy]
    apply hbad.2
    rw [hσ, hy.2.2.2]
    exact hp

end

end

open StableAttractors.Extensions

/-! ## Amplification on the matching box

The iteration used to match the imprint of a message against the solution
on the tape.

* Horizontal integration (along z, coordinate 1) converts an improvement
  for ∂zY to one for Y.
* Vertical integration (along time, coordinate 0), via propagation for
  the axial coefficient frozen at the base of the plot, converts the
  improvement to one for U, still taking *only plot derivatives*.
* Interpolation restores spatial derivatives, on the rectangle itself.
* Iterate to the target precision.
-/

open Set Gauge Wharf ER _root_.Function

variable {n : ℕ}

variable [Epoch]

/-- Fast cap for through-proof estimates. -/
def speed : ℋ ℝ := H.val ^ Epoch.big 46_000_000

lemma speed_pos : Ev (0 < speed) := Ev.all (Real.rpow_pos_of_pos H.pos _)

lemma speed_mag : H.Mag (Epoch.big 46_000_000) speed := by
  unfold speed
  dominance only

section
variable (r : Reel n)

def fare [Cur] (l : Kit.Lens) (u : X 4) : X n := speed • r.pc l (u 0)

def cap [Cur] (l : Kit.Lens) (u : X 4) : Fin n ⊕ Fin 4 → ℝ :=
  Sum.elim (fare r l u) (fun _ => speed)

variable (l : ℋ Kit.Lens) (u : ℋ (X 4))

/-- Estimate at one comoving point (pure plot). -/
def Slice (U : ℋ (X n → TenF)) (b : ℝ) :=
  K.g.Sym ⊤ (fun q => U q u) r.p (fare r l u) (dt l u * K.val ^ b) Mask.simple

/-- Estimate through derivatives, comoving + plot. -/
def Charted (U : ℋ (X n → TenF)) (b : ℝ) :=
  K.g.Sym ⊤ (uncurry U) (r.p, u) (cap r l u) (dt l u * K.val ^ b) Mask.simple.left

end

variable {r : Reel n} {l : ℋ Kit.Lens} {u v : ℋ (X 4)} {σ : ℋ Ribbon.Seed}
variable {U : ℋ (X n → TenF)} {b : ℝ}

lemma Charted.mono (h : Charted r l u U b) {c : ℝ} (hle : b ≤ c) :
    Charted r l u U c :=
  Sym.mono h (by dominance only [hle])

lemma Slice.mono (h : Slice r l u U b) {c : ℝ} (hle : b ≤ c) :
    Slice r l u U c :=
  Sym.mono h (by dominance only [hle])

private lemma Tape.fare_past (h : Tape r l) (hle : Ev (v 0 ≤ u 0)) (i : Fin n) :
    K.g.Dom (fare r l v i) (fare r l u i) :=
  Dom.mul Dom.refl ((h.step i).past hle)

private lemma Tape.fare_near (h : Tape r l) (near : Fleck (v 0) (u 0)) (i : Fin n) :
    K.g.Dom (fare r l v i) (fare r l u i) :=
  Dom.mul Dom.refl ((h.step i).near
    (show ¬ K.g.Dom (1 : ℋ ℝ) (v 0 - u 0) by dominance only [near.not_lo]))

def rate := rates.κ * Source.m rates

private lemma dt_ratio [Cur] (l : Kit.Lens) (u v : X 4) :
    dt l v = Real.exp (rate * (v 0 - u 0)) * dt l u := by
  simp only [dt, depth, Wedge.depth, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, ← Real.exp_add, rate]
  congr 1
  ring

private lemma dt_near (near : Fleck (v 0) (u 0)) :
    K.g.Dom (dt l v) (dt l u) := by
  have h : Ev (rate * (v 0 - u 0) ≤ 1) := by dominance only [near.not_lo]
  have h1 := h.mono fun h =>
    show 0 < Real.exp (rate * (v 0 - u 0)) ∧ Real.exp _ ≤ Real.exp 1 from
      ⟨Real.exp_pos _, Real.exp_le_exp.mpr h⟩
  have he : Ev (dt l v = Real.exp (rate * (v 0 - u 0)) * dt l u) :=
    Ev.all (dt_ratio l u v)
  vdom [h1, he]

/-! ## Renewal on the rectangle -/

section
omit [Epoch]

private def Hull (p h x y : ℝ) : Prop := y ∈ Icc (min x (p - h)) (max x (p + h))

private lemma Hull.centered {p h x y a : ℝ} (hy : Hull p h x y) (hx : |x - p| ≤ a)
    (hh : h ≤ a) : |y - p| ≤ a := by
  unfold Hull at hy
  price

private def toward (p x : ℝ) : ℝ := if x ≤ p then 0.5 else -0.5

private lemma step_hull {p x h t v : ℝ}
    (hv : dist v (toward p x) ≤ 0.5) (ht : t ∈ Icc 0 h) :
    Hull p h x (x + t * v) ∧ |x + t * v - x| ≤ h := by
  unfold Hull
  unfold toward at hv
  rw [Real.dist_eq] at hv
  split at hv <;> price

end

/- The interpolation cones point inward, using that the rectangle
contains a box around the pivot of at least one cap-step in radius. -/

private def pivot (l : ℋ Kit.Lens) (σ : ℋ Ribbon.Seed) : ℋ (X 4) :=
  X.cons (start l + 1) (label σ)

private lemma hull_box [Atlas] [Ladder] (hu : Boxed l σ u)
    (hy : Ev (∀ i, Hull (pivot l σ i) speed⁻¹ (u i) (v i))) :
    Boxed l σ v := by
  have hi : Ev (speed⁻¹ ≤ 1) := by dominance only [speed_mag]
  have hj : Ev (speed⁻¹ ≤ 3 * shutter) := by dominance only [speed_mag, shutter_pos]
  have hk : Ev (speed⁻¹ ≤ breadth ^ 2 / 4) := by dominance only [speed_mag, breadth_mag]
  have ht : Ev (time l (start l + 2)) := two_early
  unfold Boxed at *
  evt [hu, hy, hi, hj, hk, ht]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact le_trans (le_min hu.1.1 (show start l ≤ start l + 1 - speed⁻¹ by linarith only [hi]))
      (hy 0).1
  · rcases le_max_iff.mp (hy 0).2 with he | he
    · exact ((depth_strictMono l).monotone he).trans hu.1.2
    · have : v 0 ≤ start l + 2 :=
        he.trans (show start l + 1 + speed⁻¹ ≤ start l + 2 by linarith only [hi])
      exact ((depth_strictMono l).monotone this).trans ht.2
  · exact (hy 1).centered hu.2.1 hj
  · have hn : 0 ≤ breadth ^ 2 / 4 := by positivity
    refine (pi_norm_le_iff_of_nonneg hn).mpr fun j => ?_
    have huj := (pi_norm_le_iff_of_nonneg hn).mp hu.2.2 j
    have hw := hy j.succ.succ
    simp only [pivot, label, X.cons_succ] at hw
    exact hw.centered huj hk

private lemma rich [Atlas] [Ladder] {wt : ℋ (X 4 → ℝ)}
    (mild : ∀ x y : ℋ (X 4), Fleck (y 0) (x 0) → K.g.Dom (wt y) (wt x))
    (ε : ℝ) (hε : 0 < ε) :
    K.g.Rich (fun _ => speed * K.val ^ ε) {x | Boxed l σ x} wt := by
  refine rich_cone (by dominance only [speed_pos]) ?_
  intro x hx
  let v : ℋ (X 4) := fun i => toward (pivot l σ i) (x i)
  refine ⟨v, 0.5, Dom.of_le ?_, .all (by norm_num), by dominance only, ?_⟩
  · evt []
    rw [abs_one, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    unfold v toward
    split <;> norm_num
  intro u hu t ht
  let y : ℋ (X 4) := x + t • u
  have he : Ev ((speed * K.val ^ ε)⁻¹ ≤ speed⁻¹) := by dominance only [speed_pos, hε]
  have hy : Ev (∀ i, Hull (pivot l σ i) speed⁻¹ (x i) (y i) ∧ |y i - x i| ≤ speed⁻¹) := by
    evt [hu, ht, he]
    intro i
    exact step_hull ((dist_le_pi_dist u v i).trans hu) ⟨ht.1, ht.2.trans he⟩
  have near := hy.mono fun h => (h 0).2
  exact ⟨hull_box hx (hy.mono fun h i => (h i).1),
    mild x y (.of_not_lo (by dominance only [speed_mag, near]))⟩

/-- Restore all derivatives from pure plot estimates using the rectangle. -/
private lemma Tape.restore [Atlas] [Ladder] (h : Tape r l) {a : ℝ}
    (coarse : ∀ v : ℋ (X 4), Boxed l σ v → Charted r l v U a)
    (each : ∀ v : ℋ (X 4), Boxed l σ v → Slice r l v U b)
    (hu : Boxed l σ u) : Charted r l u U b := by
  refine sym_of_slices (coarse u hu).1 fun w hw => ?_
  let S : Set (ℋ (X 4)) := {v | Boxed l σ v}
  let wt : ℋ (X 4 → ℝ) := fun v => dt l v * K.val ^ b * (w.map (fare r l v)).prod
  have hr (ε : ℝ) (hε : 0 < ε) :
      K.g.Rich (fun _ : Fin 4 => speed * K.val ^ ε) S wt := by
    refine rich ?_ ε hε
    intro x y n
    exact ((dt_near n).mul Dom.refl).mul (Dom.list_prod _ (fun i _ => h.fare_near n i))
  change K.g.Sym _ _ _ _ (wt u)
  have hur : K.g.Sym ⊤
      (fun y => pds (w.map Sum.inl) (uncurry U) (r.p, y))
      u (fun _ => speed) (wt u * 1) := by
    refine renew hr ⟨a - b, ?_⟩ ?_ hu
    · intro y hy
      refine (Sym.slice_left (coarse y hy) w hw).mono ?_
      dsimp only [wt]
      dominance only
    · intro y hy
      have he : Ev (pds w (fun q => U q y) r.p =
          pds (w.map Sum.inl) (uncurry U) (r.p, y)) :=
        ((coarse y hy).1 w.length le_top).mono fun h => pds_left w h
      evrw [← he]
      simp only [wt, mul_one]
      exact (each y hy).2 w le_top hw
  simpa only [mul_one] using hur

/-! ## Moving a slice -/

abbrev Rotor := Ten ℝ →L[ℝ] Ten ℝ

/-- The time derivative adjusted by an axial coefficient. -/
def traceD (A : ℝ → Rotor) (f : TenF) : TenF :=
  fun x => pd 0 f x - A (x 0) (f x)

/-- Forward propagation bound. -/
def Steady (A : ℋ (ℝ → Rotor)) : Prop :=
  ∀ s t : ℋ ℝ, Ev (s ≤ t) →
    K.g.Dom (Ode.prop A s t) (Real.exp (rate * (t - s)))

variable {A : ℋ (ℝ → Rotor)}

/- A symbol estimate at the end of an interval by one at the
start and ones for the derivative. -/

omit [Epoch] in
private theorem along {p : ℋ (X n)} {c : ℋ (X n)} {w a b : ℋ ℝ}
    (F : ℋ (X n → ℝ → Ten ℝ))
    (hab : Ev (a ≤ b)) (len : K.g.Dom (b - a) 1)
    (first : K.g.Sym ⊤ (fun q => F q a) p c w Mask.simple)
    (each : ∀ t : ℋ ℝ, Ev (t ∈ Icc a b) →
      UCAt ⊤ (uncurry F) (p, t) ∧
      K.g.Sym ⊤ (fun q => deriv (F q) t) p c w Mask.simple) :
    K.g.Sym ⊤ (fun q => F q b) p c w Mask.simple := by
  have atParam (s : ℋ ℝ) (hs : Ev (s ∈ Icc 0 1)) :=
    each (a + s • (b - a)) (by evt [hab, hs]; price only [hab, hs])
  have h : K.g.Sym ⊤ (fun q => F q b - F q a) p c w Mask.simple := by
    refine sym_difference (f := F) (a := fun _ => b) (b := fun _ => a)
      (fun s hs => (atParam s hs).1) (.const _) (.const _) ?_
    rintro s hs ⟨⟩
    simp only [Axes.coord_real, pd_real]
    simpa only [one_mul] using (Sym.const len).smul (atParam s hs).2
  simpa only [sub_add_cancel] using h.add first

/-- Plot germ: spatial derivative along an axis. -/
private lemma tangent
    (i : Fin 4) (y : ℋ (ℝ → X 4)) (t : ℋ ℝ)
    (hy : Ev (HasDerivAt y (axis _ i) t))
    (hf : UCAt ⊤ (uncurry U) (r.p, y t)) :
    Ev (∀ᶠ q in nhds r.p,
      HasDerivAt (fun s => U q (y s)) (pd i (U q) (y t)) t) := by
  evt [hy, hf 1 le_top] with hy hf
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually
    (hf.eventually (by norm_num))] with q hq
  exact ((CAt.right hq).diff le_rfl).along_path hy rfl

/-- Improve a quantity at a point by estimating its z derivative
and its port value. All prices are unchanged as z varies. -/
private lemma horizontal (hu : Boxed l σ u)
    (reg : ∀ v : ℋ (X 4), Boxed l σ v → UCAt ⊤ (uncurry U) (r.p, v))
    (hz : ∀ v : ℋ (X 4), Boxed l σ v → Slice r l v (fun q => pd 1 (U q)) b)
    (port : ∀ v : ℋ (X 4), Boxed l σ v → Ev (v 1 = σ.z - 3 * shutter) → Slice r l v U b) :
    Slice r l u U b := by
  let a : ℋ ℝ := σ.z - 3 * shutter
  let p : ℋ (ℝ → X 4) := fun z => X.cons (u 0) (X.cons z (X.tail (X.tail u)))
  obtain ⟨hab, hn⟩ : Ev (a ≤ u 1) ∧ Ev (|u 1 - a| ≤ 6 * shutter) :=
    Ev.and_iff.mp <|
    hu.long.mono fun h => by
      change |u 1 - _| ≤ _ at h
      unfold a
      price only [h]
  have box (z : ℋ ℝ) (hz : Ev (z ∈ Icc a (u 1))) : Boxed l σ (p z) := by
    unfold Boxed at *
    evt [hu, hz]
    refine ⟨hu.1, ?_, ?_⟩
    · change |z - _| ≤ _
      have h : |u 1 - σ.z| ≤ _ := hu.2.1
      unfold a at hz
      price only [h, hz]
    · simpa only [p, X.tail_cons] using hu.2.2
  have box₀ := box a (hab.mono fun h => left_mem_Icc.mpr h)
  have hp : Ev (p (u 1) = u) := Ev.all (by
    intro _
    change X.cons _ (X.cons (X.tail u 0) _) = _
    rw [X.cons_tail, X.cons_tail])
  rw [Slice]
  refine (along (fun q z => U q (p z)) hab ?_ (port _ box₀ (.all rfl)) ?_).congr
    (hp.mono fun e => Filter.Eventually.of_forall fun _ => by rw [e])
  · dominance only [hn, Fleck.zero_iff.mp Tariff.narrow]
  intro z hz'
  have h := box z hz'
  constructor
  · refine (reg _ h).comp (x := (r.p, z)) (f := fun w : X n × ℝ => (w.1, p w.2)) ?_
    exact .of_ev (.all (contDiffAt_fst.prodMk
      (contDiffAt_const.xcons (contDiffAt_snd.xcons contDiffAt_const))))
  · have hp' : Ev (HasDerivAt p (axis _ 1) z) := Ev.all (by
      intro _
      have e : X.cons 0 (axis (X 3) 0) = axis (X 4) 1 := by
        ext j
        fin_cases j <;> rfl
      rw [← e]
      exact (hasDerivAt_const ..).xcons (X.hasDerivAt_time ..))
    refine Sym.congr (hz (p z) h) ?_
    exact (tangent 1 p z hp' (reg _ h)).mono fun he => he.mono fun q e => e.deriv

/-- Move an estimate forward to a later time. -/
private lemma carry (ha : Steady A) (ht : Tape r l) (hp : Ev (v 0 ≤ u 0))
    (g : Slice r l v U b) :
    K.g.Sym ⊤ (fun q => Ode.prop A (v 0) (u 0) (U q v)) r.p (fare r l u)
      (dt l u * K.val ^ b) Mask.simple := by
  refine ((Gauge.Sym.map g (ha _ _ hp)).cost (ht.fare_past hp)).mono ?_
  exact Dom.refl.congr_right (Ev.all (by
    intro _
    rw [← mul_assoc, ← dt_ratio]))

omit [Epoch] in
private lemma back {s t : ℋ ℝ}
    (reg : ∀ x : ℋ ℝ, Ev (x ∈ uIcc s t) → UCAt ⊤ A x) :
    UCAt ⊤ (fun x => Ode.prop A x t) s ∧ Ev (Ode.Coeff A s t) := by
  have seg (k : ℕ) : Ev (∀ x ∈ uIcc s t, CAt k A x) :=
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => reg x hx k le_top
  refine ⟨fun k _ => ?_, seg 0⟩
  evt [seg k] with h
  have hp := Ode.contDiffAt_prop_param (A := fun _ : ℝ => A)
    (a := 0) (s := s) (t := t) (k := k) fun x hx =>
      (h x hx).comp (f := Prod.snd) _ contDiffAt_snd
  exact hp.comp (f := fun x => (0, x, t)) _ (by fun_prop)

/-- Improve a quantity by estimating its trace derivative and its
initial value, transporting along time with the base propagator. -/
private lemma Tape.vertical [Atlas] (h : Tape r l) (ha : Steady A) (hu : Boxed l σ u)
    (initial : ∀ v : ℋ (X 4), Boxed l σ v → Ev (v 0 = start l) → Slice r l v U b)
    (each : ∀ v : ℋ (X 4), Boxed l σ v →
      UCAt ⊤ A (v 0) ∧ UCAt ⊤ (uncurry U) (r.p, v) ∧
      Slice r l v (fun q => traceD A (U q)) b) :
    Slice r l u U b := by
  let p : ℋ (ℝ → X 4) := fun t => X.cons t (X.tail u)
  have box (t : ℋ ℝ) (ht : Ev (t ∈ Icc (start l) (u 0))) : Boxed l σ (p t) := by
    have ht := hu.early.mono ht
    unfold Boxed at *
    unfold Early at ht
    evt [hu, ht]
    refine ⟨ht, ?_⟩
    simpa only [p, X.tail_cons] using hu.2
  have left := hu.early.left
  have first := initial _ (box _ (left.mono fun h => ⟨le_rfl, h⟩)) (.all rfl)
  have carried := carry (u := u) (v := p (start l)) ha h left first

  -- Carry to final time, then use the symbol step along the interval.
  refine Sym.congr (along (fun q t => Ode.prop A t (u 0) (U q (p t))) left
    (by dominance only [hu.early.length]) carried ?_) ?_
  · intro t ht
    obtain ⟨hM, hA⟩ := back (s := t) (t := u 0) fun x hx =>
      (each _ (box x (by
        evt [ht, hx]
        rw [uIcc_of_le ht.2] at hx
        exact ⟨ht.1.trans hx.1, hx.2⟩))).1
    obtain ⟨-, hU, hs⟩ := each _ (box t ht)
    constructor
    · intro k _
      evt [hM k le_top, hU k le_top] with hM hU
      refine (hM.comp (f := Prod.snd) (r.p, t) contDiffAt_snd).clm_apply ?_
      exact hU.comp (f := fun z : X n × ℝ => (z.1, p z.2)) (r.p, t) (contDiffAt_fst.prodMk
        (contDiffAt_snd.xcons contDiffAt_const))
    · refine (carry (u := u) (v := p t) ha h (ht.mono fun e => e.2) hs).congr ?_
      evt [hA, tangent 0 p t (.all (X.hasDerivAt_time ..)) hU] with hA ht
      filter_upwards [ht] with q e
      refine (hA.hasDerivAt_left.clm_apply e).deriv.trans ?_
      simp only [neg_apply, ContinuousLinearMap.comp_apply, traceD, map_sub]
      exact neg_add_eq_sub ..
  · evt []
    simp [p]

/-! ## The iteration -/

/-- Estimate for the plotted axial coefficient, with costs
inflated by H (still far short of the `speed` inflation). -/
def Solo (r : Reel n) (l : ℋ Kit.Lens) (u : ℋ (X 4)) (B : ℋ (X n → ℝ → Rotor)) :=
  K.g.Sym ⊤ (fun z : X n × X 4 => B z.1 (z.2 0)) (r.p, u)
    (Sum.elim (H.val • r.pc l (u 0)) (fun _ => H.val)) 1 Mask.simple.left

lemma into_cap (r : Reel n) (l : ℋ Kit.Lens) (u : ℋ (X 4)) {s : ℋ ℝ} (m : K.g.Dom s speed) :
    ∀ i, K.g.Dom (Sum.elim (s • r.pc l (u 0)) (fun _ => s) i) (cap r l u i)
  | .inl _ => m.mul Dom.refl
  | .inr _ => m

lemma H_speed [Ladder] : K.g.Dom H.val speed := by dominance only [speed_mag]

lemma Charted.slice (h : Charted r l u U b) : Slice r l u U b :=
  Gauge.Sym.graph (g := fun _ => u) h (Fits.const _)

variable {B : ℋ (X n → ℝ → Rotor)}

private lemma Solo.center [Ladder] (h : Solo r l u B) :
    K.g.Sym ⊤ (fun q => B q (u 0) - B r.p (u 0)) r.p
      (fare r l u) (H.val / speed) Mask.simple := by
  refine (((Gauge.Sym.graph (g := fun _ => u) h (Fits.const _)).drift.reprice
    (fun i => into_cap r l u H_speed (.inl i)) ?_).center)
  intro j
  change K.g.Dom (1 * (H.val * r.pc l (u 0) j)) (_ * (speed * r.pc l (u 0) j))
  dominance only [speed_mag]

private lemma Charted.trace [Ladder] (h : Charted r l u U b) (hb : Solo r l u B) :
    K.g.Sym ⊤ (uncurry fun q => traceD (B q) (U q)) (r.p, u)
      (cap r l u) ((dt l u * K.val ^ b) * speed) Mask.simple.left := by
  have hB := Gauge.Sym.cost hb (into_cap r l u H_speed)
  unfold traceD
  exact (Gauge.Sym.pd_fiber h 0 le_top).sub
    ((hB.eval h).mono (by dominance only [speed_mag]))

private lemma freeze [Ladder]
    (hb : Solo r l u B)
    (hs : Slice r l u U (b + a))
    (hy : Slice r l u (fun q => traceD (B q) (U q)) b) :
    Slice r l u (fun q => traceD (B r.p) (U q)) b := by
  refine (Gauge.Sym.add hy ((hb.center.eval hs).mono ?_)).congr ?_
  · dominance only [speed_mag]
  · evt []
    filter_upwards with q
    rw [traceD, traceD, sub_apply]
    abel

private lemma Solo.reg (h : Solo r l u B) : UCAt ⊤ (B r.p) (u 0) := by
  intro k _
  evt [h.1 k le_top] with hf
  -- Vary only time.
  have hc : CAt k (fun t => (r.p, X.cons t (X.tail u))) (u 0) :=
    contDiffAt_const.prodMk (contDiffAt_id.xcons contDiffAt_const)
  exact (CAt.chain (g := fun z : X n × X 4 => B z.1 (z.2 0))
    (by simpa only [X.cons_tail] using hf) hc :)

/-- Pointwise inputs for amplification: aiming at power `target`,
starting from rough power `rough`. -/
structure Supply (r : Reel n) (l : ℋ Kit.Lens) (σ : ℋ Ribbon.Seed)
    (U : ℋ (X n → TenF)) (B : ℋ (X n → ℝ → Rotor)) (rough target : ℝ)
    (u : ℋ (X 4)) : Prop where
  solo : Solo r l u B
  initial : Ev (u 0 = start l) → Slice r l u U target
  port : Ev (u 1 = σ.z - 3 * shutter) → ∀ b, Charted r l u U b
  coarse : Charted r l u U rough
  gain (b : ℝ) : target ≤ b → Charted r l u U (b + a) →
    Slice r l u (fun q => pd 1 (traceD (B q) (U q))) b

/-- The amplifier. Assume that on the matching box:

* the axial ODE is steady,
* U has the needed left and lower boundary accuracy,
* U has initial (rough) bounds,
* writing Y for the axial derivative of U, one controls
  ∂zY with a gain of one H-step over U, until target precision. This only
  needs pure plot symbol bounds of ∂zY; can assume through derivative
  bounds for U at that point.

Then through derivative bounds for U hold at target precision everywhere.
-/
theorem amplify [Atlas] [Ladder] (h : Tape r l) {rough target : ℝ}
    (ha : Steady (B r.p))
    (s : ∀ u : ℋ (X 4), Boxed l σ u → Supply r l σ U B rough target u) :
    ∀ u : ℋ (X 4), Boxed l σ u → Charted r l u U target := by
  let Y : ℋ (X n → TenF) := fun q => traceD (B q) (U q)
  refine arch_back (fun b => ∀ u : ℋ (X 4), Boxed l σ u → Charted r l u U b)
    (show 0 < a from Epoch.tiny_pos _) rough (fun _ e u hu => (s u hu).coarse.mono e) ?_
  intro b hb ih
  have horiz : ∀ u : ℋ (X 4), Boxed l σ u → Slice r l u Y b := by
    intro u hu
    refine horizontal hu
      (fun v hv => ((ih v hv).trace (s v hv).solo).uc)
      (fun v hv => (s v hv).gain b hb (ih v hv)) ?_
    intro v hv hp
    suffices chart : Charted r l v Y b from chart.slice
    refine (((s v hv).port hp (b - 1)).trace (s v hv).solo).mono ?_
    dominance only [speed_mag]
  refine fun _ hu => h.restore ih (fun u hu => ?_) hu
  refine h.vertical ha hu (fun v hv e => ((s v hv).initial e).mono hb) ?_
  intro v hv
  exact ⟨(s v hv).solo.reg, (ih v hv).1, freeze (s v hv).solo (ih v hv).slice (horiz v hv)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Admiralty
