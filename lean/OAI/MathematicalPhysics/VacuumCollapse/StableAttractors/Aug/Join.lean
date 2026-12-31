module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Seam -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Charts.LabCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPaste -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeJets -- internal
import Mathlib.Topology.Order.AtTopBotIxx -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Joining [V F4]

* `Sol.close`: periodic re-gluing.
* `Host.chain_full` (also `chain` and `cycle_high`): bi-infinite joining
  of linearized runs with matching augmented snapshots. We allow locally
  regular forcing: the extensions used on observation blocks needn't agree
  on the ambient space across a seam.

Recall `Seam`: snapshot matching recovers matching of the full jets
through sufficiently many orders. Here we turn this into enough spacetime
regularity for a global solution, using CK regularity through the boundary
and extension.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Set
open Source (Config)

-- begin internal

/-! ## Tiling the line by period blocks -/

namespace Stage

def mark (s : Stage) (i : ℤ) : ℝ := i * s.L
def tile (s : Stage) (i : ℤ) := Icc (s.mark i) (s.mark (i+1))
def index (s : Stage) (t : ℝ) := ⌊t / s.L⌋

variable (s : Stage)

theorem step (i : ℤ) : s.mark (i+1) = s.mark i + s.L := by
  rw [mark, mark, Int.cast_add, Int.cast_one, add_mul, one_mul]

theorem offset (i : ℤ) : s.mark i + s.mark (-i) = 0 := by simp [mark]

theorem offset_succ (i : ℤ) : s.mark (-(i+1)) + s.L = s.mark (-i) := by
  rw [← s.step, neg_add, add_assoc, neg_add_cancel, add_zero]

theorem tile_zero : s.tile 0 = s.block := by simp [tile, mark, block]

theorem reach {t} {i} (ht : t ∈ s.tile i) : t + s.mark (-i) ∈ s.block := by
  rw [tile, s.step] at ht
  constructor <;> linarith only [ht.1, ht.2, s.offset i]

namespace Valid

variable {s} (hs : s.Valid)
include hs

theorem strictMono : StrictMono s.mark :=
  fun _ _ hij => mul_lt_mul_of_pos_right (by exact_mod_cast hij) hs.pos

theorem rise (i : ℤ) : s.mark i < s.mark (i+1) := hs.strictMono (lt_add_one i)

theorem right (i : ℤ) : s.mark (i+1) ∈ s.tile i := ⟨(hs.rise i).le, le_rfl⟩

theorem mem (t : ℝ) : t ∈ s.tile (s.index t) := by
  refine ⟨(le_div_iff₀ hs.pos).mp (Int.floor_le (t/s.L)), ?_⟩
  rw [index, mark, Int.cast_add, Int.cast_one]
  exact (div_lt_iff₀ hs.pos).mp (Int.lt_floor_add_one (t/s.L)) |>.le

theorem advance (t : ℝ) : s.index (t+s.L) = s.index t + 1 := by
  rw [index, index, add_div, div_self hs.pos.ne', Int.floor_add_one]

theorem apart {i j : ℤ} {t} (h : i < j) (hi : t ∈ s.tile i) (hj : t ∈ s.tile j) :
    j = i+1 ∧ t = s.mark (i+1) := by
  have := hs.strictMono.le_iff_le.mp (hj.1.trans hi.2)
  obtain rfl : j = i+1 := by omega
  exact ⟨rfl, le_antisymm hi.2 hj.1⟩

theorem local_tiles : LocallyFinite s.tile := by
  have hm := hs.strictMono.monotone
  have hb := hm.tendsto_atBot_atBot fun t => ⟨_, (hs.mem t).1⟩
  exact locallyFinite_Icc_of_tendsto
    (hm.tendsto_atTop_atTop fun t => ⟨_, (hs.mem t).2⟩)
    (hb.comp (OrderIso.addRight (1 : ℤ)).tendsto_atBot)

end Valid

/-! ## Pasting compatible pieces

Matching of specified total jets at the seams implies interior
regularity, and continuous extension of derivatives to the boundary
(closed domain). No geometry assumption is needed at this step.
-/

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def paste (time : E → ℝ) (f : ℤ → E → F) (x : E) : F :=
  f (s.index (time x)) x

structure Fits (n : ℕ) (time : E → ℝ) (D : Set E) (f : ℤ → E → F) : Prop where
  valid : s.Valid
  clock : Continuous time
  reg : ∀ i x, x ∈ D → time x ∈ s.tile i → CAt n (f i) x
  seam : ∀ i x, x ∈ D → time x = s.mark (i+1) →
    tape n (f i) x = tape n (f (i+1)) x

namespace Fits

variable {s} {n : ℕ} {time : E → ℝ} {D : Set E} {f : ℤ → E → F}
  (h : s.Fits n time D f) {x : E} {i j : ℤ}
include h

theorem tape_agree (hx : x ∈ D) (hi : time x ∈ s.tile i) (hj : time x ∈ s.tile j) :
    tape n (f i) x = tape n (f j) x := by
  rcases lt_trichotomy i j with e | rfl | e
  · obtain ⟨rfl, ht⟩ := h.valid.apart e hi hj
    exact h.seam _ _ hx ht
  · rfl
  · obtain ⟨rfl, ht⟩ := h.valid.apart e hj hi
    exact (h.seam _ _ hx ht).symm

theorem eq (hx : x ∈ D) (hi : time x ∈ s.tile i) : s.paste time f x = f i x :=
  tape_eq_iff.mp (h.tape_agree hx (h.valid.mem _) hi) [] (Nat.zero_le _)

theorem cont (hd : IsClosed D) (w : List ι) (hw : w.length ≤ n) :
    ContinuousOn (s.paste time (fun i => pds w (f i))) D := by
  let piece (i : ℤ) := D ∩ time ⁻¹' s.tile i
  have lf : LocallyFinite piece :=
    (h.valid.local_tiles.preimage_continuous h.clock).subset (fun _ => inter_subset_right)
  have cov : D ⊆ ⋃ i, piece i := fun _ hx => mem_iUnion.mpr ⟨_, hx, h.valid.mem _⟩
  refine (lf.continuousOn_iUnion (fun _ => hd.inter (isClosed_Icc.preimage h.clock)) ?_).mono cov
  intro i
  have hp : COn 0 (pds w (f i)) (piece i) := fun x hx =>
    (h.reg i x hx.1 hx.2).pds w (by rw [zero_add]; exact_mod_cast hw)
  exact hp.continuousOn.congr fun _ hx =>
    tape_eq_iff.mp (h.tape_agree hx.1 (h.valid.mem _) hx.2) w hw

theorem continuousOn (hd : IsClosed D) : ContinuousOn (s.paste time f) D :=
  h.cont hd [] (Nat.zero_le _)

variable [Fintype ι]

theorem inner (hx : x ∈ interior D) :
    CAt n (s.paste time f) x ∧ ∀ w : List ι, w.length ≤ n →
      pds w (s.paste time f) x = pds w (f (s.index (time x))) x := by
  have lf := h.valid.local_tiles.preimage_continuous h.clock
  obtain ⟨hc, hj⟩ := paste_jets (P := fun y i => time y ∈ s.tile i) (f := s.paste time f)
    (g := f) (n := n) (isOpen_interior (s := D)) (fun _ _ => ⟨_, h.valid.mem _⟩)
    (fun y _ => lf.eventually_subset (fun _ => isClosed_Icc.preimage h.clock) y)
    (fun _ hy i => h.reg i _ (interior_subset hy))
    (fun _ hy _ => h.eq (interior_subset hy))
    (fun _ hy _ _ hi hj => tape_eq_iff.mp (h.tape_agree (interior_subset hy) hi hj))
    (fun y _ => lf.point_finite y)
  exact ⟨hc x hx, hj x hx _ (h.valid.mem _)⟩

theorem ckAt [LocallyCompactSpace E] (hd : IsClosed D) (x : E) :
    CKAt n (s.paste time f) D x := by
  obtain ⟨U, hU, hUx⟩ := exists_compact_mem_nhds x
  have hsub : closure (interior (D ∩ U)) ⊆ D :=
    closure_minimal (interior_subset.trans inter_subset_left) hd
  refine ⟨U, hUx, CKOn.of_interior
    (hU.of_isClosed_subset isClosed_closure
      (closure_minimal (interior_subset.trans inter_subset_right) hU.isClosed))
    ((h.continuousOn hd).mono hsub)
    (fun _ hy => (h.inner (interior_mono inter_subset_left hy)).1)
    (fun w hw => ⟨_, (h.cont hd w hw).mono hsub, ?_⟩)⟩
  intro y hy
  exact ((h.inner (interior_mono inter_subset_left hy)).2 w hw).symm

end Fits

theorem Fits.time_on {s : Stage} {n : ℕ} {f : ℤ → ℝ → F}
    (h : s.Fits n id univ f) : COn n (s.paste id f) univ :=
  fun _ ht => (h.inner (by rw [interior_univ]; exact ht)).1

end Stage

section
variable {c : Config} {p : Play c} {n : ℕ}

namespace Stage

def slotPaste (s : Stage) (x : ℤ → Run c ℝ) := s.paste id (fun i => (x i).slots)

def fieldPaste (s : Stage) (x : ℤ → Run c ℝ) :=
  s.paste (fun z : X 4 => z 0) (fun i => (x i).g)

/-- Pieces obtained by translating a single reference piece. -/
def copy (s : Stage) (x : Run c ℝ) (i : ℤ) := x.shift (s.mark (-i))

theorem copy_zero (s : Stage) (x : Run c ℝ) : s.copy x 0 = x := by
  unfold copy mark Run.shift ER.shift
  simp only [neg_zero, Int.cast_zero, zero_mul, X.cons_zero_zero, add_zero]

namespace Valid

variable {s : Stage} (hs : s.Valid)
include hs

theorem slot_period (x : Run c ℝ) : Function.Periodic (s.slotPaste (s.copy x)) s.L := by
  intro t
  dsimp only [slotPaste, paste, copy, id]
  rw [hs.advance]
  exact congrArg x.slots (by rw [add_assoc, add_comm s.L, s.offset_succ])

theorem field_period (x : Run c ℝ) : Cyl.Periodic (s.fieldPaste (s.copy x)) s.L := by
  intro z
  dsimp only [fieldPaste, paste, copy]
  rw [Pi.add_apply, X.cons_zero, hs.advance]
  exact congrArg x.g (by rw [add_assoc, ← X.cons_add, add_zero, add_comm s.L, s.offset_succ])

end Valid
end Stage

/-! ## Sewing runs in the lab domain -/

namespace Play

def RunPeriodic (p : Play c) (y : Run c ℝ) :=
  Function.Periodic y.slots p.L ∧ Cyl.Periodic y.g p.L

/-- Glue slots and fields. Apply CK extension directly in the lab domain
(available because periodic valid charts give uniform cones). The result
agrees with every piece on its slab. If the pieces are copies of a single
run, period preservation of the extension gives ambient periodicity. -/
theorem sew {x : ℤ → Run c ℝ} (hc : p.Charts 1)
    (hs : p.Fits n id univ (fun i => (x i).slots))
    (hg : p.Fits n (fun z : X 4 => z 0) p.domain (fun i => (x i).g)) :
    ∃ y, (∀ i, p.Same (p.tile i) (x i) y) ∧
      COn n y.slots univ ∧ COn n y.g univ ∧
      (∀ z, x = p.copy z → p.RunPeriodic y) := by
  have hd := hc.domain_closed hs.valid
  obtain ⟨δ, hδ, hcone⟩ := hc.domain_cones le_rfl hs.valid
  let r := min δ 1
  have hck : CKCones p.domain univ r r :=
    (hcone.mono (min_le_left ..)).ckCones (lt_min hδ one_pos) (min_le_right ..)
  refine ⟨(ckExtend p.domain univ r r (p.fieldPaste x), p.slotPaste x), ?_, hs.time_on, ?_, ?_⟩
  · intro i
    refine ⟨fun _ ht => (hs.eq trivial ht).symm, ?_⟩
    intro w hw
    obtain ⟨hd, ht⟩ := (Charts.lab _).mp hw
    exact ((hck.ckExtend_eqOn (p.fieldPaste x) (subset_closure hd)).trans (hg.eq hd ht)).symm
  · exact fun w _ => hck.ckExtend_cAt (fun _ => hg.ckAt hd w)
      ((hg.continuousOn hd).mono (fun _ hy => interior_subset hy.1))
  · rintro z rfl
    refine ⟨hs.valid.slot_period z, fun w => ?_⟩
    have hm (y) : y + X.cons p.L 0 ∈ p.domain ↔ y ∈ p.domain := by
      simpa only [Int.cast_one, one_mul] using hc.domain_shift (x := y) hs.valid 1
    exact (hck.ckExtend_period hm _ w).trans
      (congrArg (fun f => ckExtend p.domain univ r r f w)
        (funext (hs.valid.field_period z)))

/-! ## Nonlinear closure

Sew the slots periodically; this gives a global periodic lab domain
agreeing with the original over the block, so the same pasting now
applies to the fields.
-/

theorem close_pieces
    (hs : p.Valid) (ho : p.Ok p.block) (hr : p.Reg p.block n p.path) (hn : 1 ≤ (n : ℕ∞))
    (hm : tape n p.slots 0 = tape n p.slots p.L ∧
      ∀ z ∈ p.lab {0}, tape n p.g z = tape n p.g (z + X.cons p.L 0)) :
    ∃ y, p.Same p.block p.path y ∧ p.RunPeriodic y ∧
      COn n y.slots univ ∧ COn n y.g univ := by
  let x := p.copy p.path
  have fit : p.Fits n id univ (fun i => (x i).slots) := by
    refine ⟨hs, continuous_id, ?_, ?_⟩
    · exact fun i t _ ht => (hr.slots _ (p.reach ht)).comp t
        (f := fun r => r + p.mark (-i)) (contDiffAt_id.add contDiffAt_const)
    · rintro i t _ (ht : t = _)
      change tape n (fun r => p.slots (r + p.mark (-i))) t =
        tape n (fun r => p.slots (r + p.mark (-(i+1)))) t
      rw [tape_comp_add_right, tape_comp_add_right, ht, ← p.offset_succ, ← add_assoc, p.offset,
        zero_add, hm.1]

  let q := p.withVars p.feed (p.g, p.slotPaste x)
  have pose {i t} (ht : t ∈ p.tile i) : q.pose t = p.pose (t + p.mark (-i)) :=
    congrArg Source.Slots.pose (fit.eq trivial ht)
  have hc : q.Charts 1 := by
    refine ⟨?_, ?_, fun t => congrArg Source.Slots.pose (hs.slot_period p.path t)⟩
    · intro t
      have ht := hs.mem t
      rw [pose ht]
      exact ho.pose _ (p.reach ht)
    · exact fun t => ((fit.time_on t trivial).lower hn).fst.fst

  have lab : q.lab p.block = p.lab p.block := by
    refine EqOn.image_eq (f₁ := q.phi) (f₂ := p.phi) (s := p.slab p.block) fun z hz => ?_
    have ep := pose (show z 0 ∈ p.tile 0 by rw [p.tile_zero]; exact hz.2)
    rw [Stage.mark, neg_zero, Int.cast_zero, zero_mul, add_zero] at ep
    unfold phi Source.chart
    rw [ep]
  have off {i} {z : X 4} (hz : z ∈ q.domain) (ht : z 0 ∈ p.tile i) :
      z + X.cons (p.mark (-i)) 0 ∈ p.lab p.block := by
    rw [← lab, Charts.lab, Pi.add_apply, X.cons_zero]
    exact ⟨(hc.domain_shift hs _).mpr hz, p.reach ht⟩
  have fit_g : p.Fits n (fun z : X 4 => z 0) q.domain (fun i => (x i).g) := by
    refine ⟨hs, continuous_apply _, ?_, ?_⟩
    · exact fun i z hz ht => (hr.g _ (off hz ht)).comp z
        (f := fun z => z + X.cons (p.mark (-i)) 0) (contDiffAt_id.add contDiffAt_const)
    · intro i z hz ht
      have hmz : z + X.cons (p.mark (-(i+1))) 0 ∈ p.lab {0} := by
        have in0 : z 0 ∈ p.tile (i+1) := ht ▸ ⟨le_rfl, (hs.rise _).le⟩
        rw [Charts.lab, Pi.add_apply, X.cons_zero, ht, p.offset]
        exact ⟨((Charts.lab _).mp (off hz in0)).1, rfl⟩
      change tape n (fun w => p.g (w + X.cons (p.mark (-i)) 0)) z =
        tape n (fun w => p.g (w + X.cons (p.mark (-(i+1))) 0)) z
      rw [tape_comp_add_right, tape_comp_add_right, hm.2 _ hmz,
        add_assoc, ← X.cons_add, p.offset_succ, add_zero]

  obtain ⟨y, hy, hrs, hrg, hp⟩ := sew hc fit fit_g
  refine ⟨y, ?_, hp p.path rfl, hrs, hrg⟩
  have h0 : q.Same (p.tile 0) (p.copy p.path 0) y := hy 0
  rw [p.tile_zero, p.copy_zero] at h0
  exact ⟨h0.slots, lab ▸ h0.g⟩

end Play
end

-- end internal

namespace Play
open scoped Source.Config

variable {c : Config} [c.Ready] {p : Play c}

/-- Closing a corrected solution after solving on just one block. -/
public theorem Sol.close
    (h : p.Sol p.block) (hs : p.Valid) (hp : p.Settings) (hf : p.feed.Good c)
    (hr : p.Reg p.block (5*c.W) p.path) (he : Cyl.Periodic p.force p.L)
    (hm : Snap.Agree (p.slice 0) (p.snap 0) (p.snap p.L)) :
    ∃ x : Run c ℝ,
      let q := p.withVars p.feed x
      p.Same p.block p.path x ∧ q.Periodic ∧ q.Sol univ ∧ q.Reg univ (4*c.W) x := /-impl-/ by
  obtain ⟨x, hx, hper, hslots, hg⟩ := close_pieces hs h.ok
    (hr.lower (by omega)) (by budget c []) (h.matching hs hp hf hr he hm)
  have hnew : (p.withVars p.feed x).Periodic := ⟨hper.1, hper.2, he⟩
  have hreg : p.Reg p.block (4*c.W) x := ⟨fun _ _ => hslots _ trivial, fun _ _ => hg _ trivial⟩
  exact ⟨x, hx, hnew, h.glued hs hp hf hx (hreg.lower (by omega)) hnew,
    hslots, fun _ _ => hg _ trivial⟩

namespace Host

variable (hp : p.Host) {k : ℕ} (hk : Working c k)
include hp hk

-- begin internal

/-! ## Linear chains -/

/-- Data for sewing across one tile, from one state to another. -/
structure Link (p : Play c) (k : ℕ) (u : Feed ℝ) (i : ℤ) (x : Run c ℝ)
    (v v' : State c) : Prop where
  lin : p.Lin (p.tile i) u x
  reg : p.Reg (p.tile i) (5*c.W) x
  start : Snap.Agree (p.slice (p.mark i)) (p.linSnap u x (p.mark i)).ofReal v.decode
  finish : p.Holds k (p.mark (i+1)) (p.linSnap u x (p.mark (i+1))).ofReal v'

/-- The chosen forcing extension on a tile, in reference block
coordinates, gives us solutions and snapshots on the actual tile. -/
theorem one_link (i : ℤ) {u w : Feed ℝ} {v : State c}
    (hv : v.Has k) (hr : v.Real) (hw : p.Admits k w) (hs : w.speed = u.speed)
    (hq : w.profile = u.profile) (he : EqOn w.force (u.shift (i*p.L)).force (p.lab p.block)) :
    let x := p.copy (p.responseR false 0 p.L w v) i
    Link p k u i x v (p.stepR w v) := by
  intro x
  obtain ⟨hlin, h₀, hreg⟩ := hp.responseR hk (hp.window false) hp.stage.pos hw hv hr
  have hd := hp.holds hk (hp.window false) hp.stage.pos hw hv hlin h₀
    (right_mem_Icc.mpr hp.stage.pos.le)

  let y := p.responseR false 0 p.L w v
  have hnew : p.Lin p.block (u.shift (i*p.L)) y :=
    hlin.change_feed hs he
  have ht : ∀ t ∈ p.tile i, t + ↑(-i)*p.L ∈ p.block := fun _ => p.reach
  have off : i*p.L + ↑(-i)*p.L = 0 := p.offset i
  have unshift := u.shift_cancel off
  have trans (t) (ht : t ∈ p.block) :
      Snap.Agree (p.slice t) (p.linSnap w y t).ofReal (p.linSnap u x (t+i*p.L)).ofReal := by
    have hc := hp.linSnap_congr (v := u.shift (i*p.L))
      hp.stage.pos hw.profile hs hq hlin.reg hnew.reg
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ ht
    have sh := hp.linSnap_shift (-i) (u.shift (i*p.L)) y (t+i*p.L)
    rw [unshift, add_assoc, off, add_zero] at sh
    apply Snap.agree_real.mpr
    rw [show x = y.shift (↑(-i)*p.L) from rfl, sh]
    exact hc
  refine ⟨?_, hreg.shift hp (-i) ht, ?_, ?_⟩
  · have h := hnew.shift hp (-i) ht
    rw [unshift] at h
    exact h
  · have h := (trans 0 (left_mem_Icc.mpr hp.stage.pos.le)).symm.trans h₀
    rw [← (hp.stage.echo.int_mul i) 0, zero_add] at h
    exact h
  · rw [p.toStage.step, add_comm]
    exact (hd.congr (trans p.L (right_mem_Icc.mpr hp.stage.pos.le))).shift hp.stage i

omit hk in
theorem assemble {u : Feed ℝ} {x : ℤ → Run c ℝ} {v : ℤ → State c}
    (hu : Source.Valid u.profile) (hf : COn (5*c.W : ℕ) u.force p.domain)
    (h : ∀ i, Link p k u i (x i) (v i) (v (i+1))) :
    ∃ y, p.Lin univ u y ∧
      (∀ i, p.Holds k (p.mark i) (p.linSnap u y (p.mark i)).ofReal (v i)) ∧
      (∀ z, x = p.copy z → p.RunPeriodic y) ∧ p.Reg univ (4*c.W) y := by
  -- Matching of total jets.
  have ha (i) := hp.matching (hp.stage.rise i) (hp.stage.rise (i+1))
    (fun _ => ⟨_, rfl⟩) (fun _ hz => hf _ ((Charts.lab _).mp hz).1) hu
    (h i).lin (h (i+1)).lin (h i).reg (h (i+1)).reg
    (Snap.agree_real.mp ((h i).finish.agree.trans (h (i+1)).start.symm))

  -- Global sewing.
  have hr (i) := (h i).reg.lower (show 4*c.W ≤ 5*c.W by omega)
  have fit : p.Fits (4*c.W) id univ (fun i => (x i).slots) :=
    ⟨hp.stage, continuous_id, fun i t _ => (hr i).slots t,
      fun i t _ (ht : t = _) => ht.symm ▸ (ha i).1⟩
  obtain ⟨y, hy, hs, hg, hpy⟩ :=
    sew (hp.solves.charts.lower (by budget c [])) fit ⟨hp.stage, continuous_apply _,
      fun i z hz ht => (hr i).g z ((Charts.lab _).mpr ⟨hz, ht⟩),
      fun i z hz ht => (ha i).2 z ((Charts.lab _).mpr ⟨hz, ht⟩)⟩

  -- Solution on each tile, hence globally.
  have hry : p.Reg univ (4*c.W) y := ⟨hs, fun _ _ => hg _ trivial⟩
  have reg := hry.lower (show c.W ≤ 4*c.W by omega)
  have lin (i) : p.Lin (p.tile i) u y :=
    (h i).lin.congr hp (canRead_left hp.stage.pos _ _) (hp.stage.rise i)
      (hy i) (reg.mono (subset_univ _))
  refine ⟨y, ⟨reg, ?_, ?_⟩, ?_, hpy, hry⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (lin _).wave ⟨z, ⟨hz.1, hp.stage.mem _⟩, rfl⟩
  · exact fun t _ => (lin _).slots t (hp.stage.mem _)
  · intro i
    obtain ⟨i, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    refine (h i).finish.congr (Snap.agree_real.mpr ?_)
    exact hp.linSnap_congr (hp.stage.rise i) hu rfl rfl (h i).lin.reg
      (lin i).reg (hy i) (hp.stage.right i)

-- end internal

/-- Join along matching states; if reference pieces repeat we
get periodicity. -/
public theorem chain_full {u : Feed ℝ} {v : ℤ → State c} {w : ℤ → Feed ℝ}
    (hf : COn (5*c.W : ℕ) u.force p.domain)
    (hv : ∀ i, (v i).Has k)
    (hr : ∀ i, (v i).Real)
    (he : ∀ i : ℤ, p.Admits k (w i) ∧ (w i).speed = u.speed ∧ (w i).profile = u.profile ∧
      EqOn (w i).force (u.shift (i*p.L)).force (p.lab p.block) ∧ p.stepR (w i) (v i) = v (i+1)) :
    ∃ x, p.Lin univ u x ∧
      (∀ i : ℤ, p.Holds k (i*p.L) (p.linSnap u x (i*p.L)).ofReal (v i)) ∧
      ((∀ i, w i = w 0) → (∀ i, v i = v 0) →
        Function.Periodic x.slots p.L ∧ Cyl.Periodic x.g p.L) ∧
      p.Reg univ (4*c.W) x := /-impl-/ by
  let x (i : ℤ) := p.copy (p.responseR false 0 p.L (w i) (v i)) i
  have link (i) : Link p k u i (x i) (v i) (v (i+1)) := by
    obtain ⟨ha, hs, hq, heq, hh⟩ := he i
    rw [← hh]
    exact hp.one_link hk i (hv i) (hr i) ha hs hq heq
  have hu : Source.Valid u.profile := by rw [← (he 0).2.2.1]; exact (he 0).1.profile
  obtain ⟨y, hy, hd, hp, hg⟩ := hp.assemble hu hf link
  refine ⟨y, hy, hd, fun sw sv => hp (p.responseR false 0 p.L (w 0) (v 0)) ?_, hg⟩
  funext i
  dsimp only [x]
  rw [sw i, sv i]

/-- Forget the upper regularity and periodicity clause. -/
public theorem chain {u : Feed ℝ} {v : ℤ → State c}
    (hf : COn (5*c.W : ℕ) u.force p.domain)
    (hv : ∀ i, (v i).Has k)
    (hr : ∀ i, (v i).Real)
    (he : ∀ i : ℤ, ∃ w : Feed ℝ, p.Admits k w ∧ w.speed = u.speed ∧ w.profile = u.profile ∧
      EqOn w.force (u.shift (i*p.L)).force (p.lab p.block) ∧ p.stepR w (v i) = v (i+1)) :
    ∃ x, p.Lin univ u x ∧
      ∀ i : ℤ, p.Holds k (i*p.L) (p.linSnap u x (i*p.L)).ofReal (v i) := /-impl-/ by
  choose w hw using he
  obtain ⟨x, hx, hd, _⟩ := hp.chain_full hk hf hv hr hw
  exact ⟨x, hx, hd⟩

/-- From fixed point to periodic linear solution. -/
public theorem cycle_high {u : Feed ℝ} {v : State c}
    (hu : p.Admits k u) (hf : Cyl.Periodic u.force p.L)
    (hv : v.Has k) (hr : v.Real) (he : p.stepR u v = v) :
    ∃ x, p.Lin univ u x ∧ p.Holds k 0 (p.linSnap u x 0).ofReal v ∧
      Function.Periodic x.slots p.L ∧ Cyl.Periodic x.g p.L ∧ p.Reg univ (4*c.W) x := /-impl-/ by
  have hr' : COn (k+500 : ℕ) u.force p.domain := by
    obtain ⟨_, hh⟩ := hu.force
    exact fun _ _ => hh.reg.contDiffAt
  obtain ⟨x, hx, hxy, hpx, hrx⟩ := chain_full (v := fun _ => v) (w := fun _ => u) hp hk
    (fun _ hz => (hr' _ hz).lower (by budget c [hk])) (fun _ => hv) (fun _ => hr)
    (fun i => ⟨hu, rfl, rfl, fun z _ => (hf.int_mul i z).symm, he⟩)
  have h := hxy 0
  rw [Int.cast_zero, zero_mul] at h
  obtain ⟨hs, hg⟩ := hpx (fun _ => rfl) (fun _ => rfl)
  exact ⟨x, hx, h, hs, hg, hrx⟩

end Host
end Play

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
