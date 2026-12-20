module
public import OAI.NumberTheory.BSD.RADCOM.C14.Lodge.Bonus
public import OAI.NumberTheory.BSD.RADCOM.C14.Lodge.LocalMask
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Prism

/-!
# Masked comparison

Start with a bright flag on slots extended over the packet,
invariant under moves. Over the full horizontal register
the early resolution and both the tape and slot comparison
flags are still blind to the mask.

Post a slot flag by penalizing outside the mask; set a tape
target by giving a bonus on the mask. These satisfy all the
compatibilities needed by the lifting inequality. We derive a
price bound on the tape comparison, given a stable cut on the slot.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Lodge
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Drum

set_option linter.unusedSectionVars false

variable {W : Coh} [W.Here] {R : Type} [Fintype R] [AddCommGroup R]
variable (L : Lodge W R) (D : Drum W) (F : ℝ → Thread W)

structure Pitched : Prop where
  lodge : L.Good D.v
  drum : D.Good
  bright : (D.extend L.pkt).Bright F
  fixed (t B w) : L.Fixed (D.S B w) (F t B w)

def over : ℝ → Thread W := cyl (cyl F L.sep) L.Z.E

def maskThread : Thread W := rect D.full (L.I 0)

def posted (e : ℝ) : ℝ → Thread W :=
  fun t => L.over F (e+t) ⊔ L.over F t ⊓ L.maskThread D

theorem over_apply (t B w) : L.over F t B w = L.pad (F t B w) := rfl

theorem maskThread_apply (B w) : L.maskThread D B w = L.mask (D.S B w) 0 := rfl

theorem posted_apply (e t B w) :
    L.posted D F e t B w =
      L.over F (e+t) B w ⊔ L.over F t B w ⊓ L.mask (D.S B w) 0 := rfl

variable [BackAPI] [BackLocal] [DrumAPI]

theorem over_full {t} (l : F t = (D.extend L.pkt).full) :
    L.over F t = (D.extend L.U).full := by
  rw [over,cyl_full (cyl_full l _),extend_extend D,extend_extend D,U]

theorem over_ceil {t} (hi : Ceil F t) : Ceil (L.over F) t :=
  cyl_ceil (cyl_ceil hi _) _

namespace Pitched

variable {L D F} (h : L.Pitched D F)
variable {d e w : ℝ}
include h

theorem reg : W.Register L.U := h.lodge.register_U

theorem pkt : (D.extend L.pkt).Good := h.drum.extend h.lodge.pkt

theorem horiz : W.Register (L.pkt * L.sep) := h.lodge.pkt.mul h.lodge.sep

theorem allGood : (D.extend L.U).Good := h.drum.extend h.reg

private theorem sep : (D.extend (L.pkt * L.sep)).Bright (cyl F L.sep) := by
  rw [← extend_extend]
  exact h.bright.cylinder h.pkt h.lodge.sep

theorem flag : (D.extend L.U).Bright (L.over F) := by
  rw [U,← extend_extend]
  exact h.sep.cylinder (h.drum.extend h.horiz) h.lodge.even.register

theorem blind (t B w) : L.Blind (D.S B w) (L.over F t B w) :=
  (h.fixed t B w).blind

private theorem sends (r) : D.Sends (cyl F L.sep) (cyl F L.sep) (L.g r) :=
  fun t B w => (h.fixed t B w).stable r

theorem mean :
    (D.extend L.U).mean (L.over F) = (D.extend L.pkt).mean F := by
  rw [U,← extend_extend,over,
    h.sep.mean_cyl (h.drum.extend h.horiz) h.lodge.even.register, ← extend_extend]
  exact h.bright.mean_cyl h.pkt h.lodge.sep

private theorem maskStitched :
    (D.extend L.U).Stitched (L.maskThread D) ((D.extend L.U).frac (L.maskThread D)) :=
  (h.drum.coherent_full.rectangle h.drum h.reg (h.lodge.regular_I 0)).canon h.allGood

private theorem posted_stitched (he : 0 ≤ e) (t) :
    (D.extend L.U).Stitched (L.posted D F e t)
      ((D.extend L.U).frac (L.over F (e+t)) * (1-L.theta) +
       (D.extend L.U).frac (L.over F t) * L.theta) where
  stable B := (h.flag.stable _ B).sup
    ((h.flag.stable t B).inf h.allGood (h.maskStitched.stable B))
  up l w := by
    simp only [posted, Pi.sup_apply, Pi.inf_apply,Arr.map_sup]
    exact sup_le_sup ((h.flag.stitched _).up l w) (le_inf
      ((Arr.map_mono _ inf_le_left).trans ((h.flag.stitched t).up l w))
      ((Arr.map_mono _ inf_le_right).trans (h.maskStitched.up l w)))
  len B w := by
    rw [← sub_add_cancel (len (L.posted D F e t B w)) (len (L.over F (e+t) B w)),
      posted_apply,sup_comm,← gap_eq_sup,gap_eq,inf_comm _ (L.over F (e+t) B w),← inf_assoc, inf_of_le_left
        (h.flag.anti (le_add_of_nonneg_left he) B w),
      (h.blind ..).independent h.lodge, (h.blind ..).independent h.lodge,
      (h.flag.stitched _).len,(h.flag.stitched _).len]
    ring

theorem postedChord (he : 0 ≤ e) : (D.extend L.U).Chord (L.posted D F e) where
  stitched t := (h.posted_stitched he t).canon h.allGood
  toLadder := by
    have l := h.flag.toLadder
    have v : Ladder ((D.extend L.U).full ⊓ L.maskThread D)
        (fun t => L.over F t ⊓ L.maskThread D) :=
      l.map _ (fun _ _ h _ => inf_le_inf_right _ h) rfl (bot_inf_eq _)
    have u : Ladder (D.extend L.U).full (fun t => L.over F (e+t)) := by
      convert l.bump_ok (-e) using 1
      funext t
      rw [bump,sub_neg_eq_add,add_comm]
    have z := u.sup v
    rwa [sup_inf_self] at z

theorem posted_le (he : 0 ≤ e) (t) : L.posted D F e t ≤ L.over F t :=
  sup_le (h.flag.anti (le_add_of_nonneg_left he)) inf_le_left

theorem posted_nn (low : F e = (D.extend L.pkt).full) :
    L.posted D F e 0 = (D.extend L.U).full := by
  rw [posted,add_zero,L.over_full D F low]
  exact sup_of_le_left (inf_le_left.trans (h.flag.le 0))

variable [Reception] [FiniteSurvival] [Reel.Entropy]

theorem prism_blind (hd : 0 < d) (m t B w) : L.Blind (D.S B w)
    ((D.extend L.U).prism (L.over F) d m t B w) := by
  refine ⟨(D.extend L.pkt).prism F d m t B w, ⟨?_,fun s => ?_⟩,?_⟩
  · exact (h.bright.prism_chord h.pkt hd m).le t B w
  · have a := h.drum.prism_nat h.horiz h.horiz (h.lodge.on s)
      h.sep h.sep (h.sends s) d m t B w
    rw [← extend_extend,h.bright.prism_cyl h.pkt h.lodge.sep] at a
    exact a
  · rw [U,← extend_extend,over,
      h.sep.prism_cyl (h.drum.extend h.horiz) h.lodge.even.register,
      ← extend_extend,h.bright.prism_cyl h.pkt h.lodge.sep]
    rfl

theorem early_blind (hw : 0 ≤ w) : L.Blind (D.T w) ((D.extend L.U).early (L.over F) w) := by
  refine ⟨(D.extend L.pkt).early F w, ⟨(h.bright.free h.pkt w).le,fun s => ?_⟩,?_⟩
  · have a := h.drum.early_nat h.horiz h.horiz (h.lodge.on s) h.sep h.sep (h.sends s) w
    rw [← extend_extend,h.pkt.early_cyl h.bright h.lodge.sep hw] at a
    exact a
  · rw [U,← extend_extend,over,
      (h.drum.extend h.horiz).early_cyl h.sep h.lodge.even.register hw,
      ← extend_extend,h.pkt.early_cyl h.bright h.lodge.sep hw]
    rfl

variable {z s : ℝ}

private theorem window (hz : 0 ≤ z) (w) : L.Window D.v z (D.T w) :=
  ⟨h.lodge,W.extended _,hz,h.drum.bundle_T w⟩

local notation "Δ" => D.extend L.U

private theorem gate (B w) (he : 0 ≤ e) (hz : 0 ≤ z) (s) :
    (Δ).gate z B (L.posted D F e s B) w (e+s) ≤
      (Δ).gate z B (L.over F (e+s) B) w (e+s) ⊔ L.lmask D.v z (D.S B w) 0 := by
  have a : L.Window D.v z (D.S B w) :=
    ⟨h.lodge,W.extended _,hz,h.drum.bundle_S B w⟩
  unfold Drum.gate
  have bar : (Δ).bar (Δ).p z B w (L.posted D F e s B w) ≤
      (Δ).bar (Δ).p z B w (L.over F (e+s) B w) ⊔ L.lmask D.v z (D.S B w) 0 := by
    change D.v.bar z (D.S B w * L.U) _ ≤ _
    rw [posted_apply,a.bar_bonus (h.blind ..) (h.blind ..)
      (h.flag.anti (le_add_of_nonneg_left he) B w)]
    exact sup_le_sup le_rfl inf_le_right
  refine (inf_le_inf bar le_rfl).trans ?_
  rw [ker,bdel_extend, Place.bredArr_mul _ hz, Place.bredArr_id]
  exact a.ker_mask (h.blind ..)
    (D.v.bredArr_on z (h.drum.bdel_on ..)).1 0

private theorem arrival (B w) (he : 0 ≤ e) (hz : 0 ≤ z) (hs : 0 ≤ s) :
    (Δ).arrival z B (L.posted D F e s B) w (e+s) ≤
      D.v.bar z ((Δ).T w) ((Δ).early (L.over F) w) ⊔ L.lmask D.v z (D.T w) 0 := by
  have a : L.Window D.v z (D.S B w) :=
    ⟨h.lodge,W.extended _,hz,h.drum.bundle_S B w⟩
  rw [Drum.arrival,v_extend]
  refine (Arr.map_mono _ (h.gate B w he hz s)).trans ?_
  rw [Arr.map_sup]
  refine sup_le_sup (h.flag.receives h.allGood B w (add_nonneg he hs) z hz) ?_
  rw [bev_extend,Place.bredArr_mul _ hz,Place.bredArr_id,
    a.map_mask (h.window hz w) (D.v.bredArr_on z (h.drum.bev_on ..))]
  exact inf_le_left

variable [TapeComparison] (hd : 0 < d)
include hd

local notation "xx" => wave (D.extend L.pkt) F d
local notation "yy" => wave Δ (L.over F) d

theorem wave_fixed (t) : L.Fixed (D.T d) ((xx).cut t) where
  le := ((h.pkt.optic hd).test h.bright.toSong).regular t |>.le
  stable s := by
    have a := (h.drum.optic hd).natural h.horiz h.horiz (h.lodge.on s)
      h.sep.toSong h.sep.toSong (h.sends s) t
    rw [← extend_extend,
      (h.pkt.optic hd).cylinder h.bright.toSong h.lodge.sep,NFlag.cut_rr] at a
    exact a

theorem wave_pad (t) : (yy).cut t = L.pad ((xx).cut t) := by
  rw [U,← extend_extend,over,
    ((h.drum.extend h.horiz).optic hd).cylinder h.sep.toSong h.lodge.even.register,
    ← extend_extend,(h.pkt.optic hd).cylinder h.bright.toSong h.lodge.sep,
    NFlag.cut_rr,NFlag.cut_rr]
  rfl

variable {B : Box} (mass : 0 < B.mass)
include mass

local notation "target" => L.bonus (D.T d) xx B.mass

private theorem setup : L.Bonus D.v (D.T d) xx B.mass :=
  ⟨h.lodge,h.drum.register hd,(h.pkt.optic hd).test h.bright.toSong,h.wave_fixed hd,mass⟩

private theorem target_cut (u) :
    (target).cut u = (yy).cut u ⊔ (yy).cut (u-B.mass) ⊓ L.mask (D.T d) 0 := by
  rw [(h.setup hd mass).cut,h.wave_pad hd,h.wave_pad hd]

theorem posts (he : 0 ≤ e) (low : F e = (D.extend L.pkt).full) :
    (Δ).Posts B (L.over F) d e yy target
      (fun z w => L.lmask D.v z (D.T w) 0)
      (fun s => L.posted D F e s B) where
  toGraded := (h.postedChord he).graded _
  nn := congrFun (h.posted_nn low) B
  leFlag s := h.posted_le he s B
  arrival w hz hs := h.arrival B w he hz hs
  put {z w} hz hw := by
    dsimp only
    rw [h.drum.bput_extend h.reg hd.le hw,v_extend,
      Place.bredArr_mul _ hz,Place.bredArr_id]
    have := h.drum
    exact (h.window hz d).pull_mask (h.window hz w) (by wt)
      (h.early_blind (hd.le.trans hw)) 0
  stepF := (h.setup hd mass).step
  bright := by
    apply le_antisymm ((h.setup hd mass).step.regular 0).le
    rw [h.target_cut hd mass,(h.allGood.optic hd).nn h.flag]
    exact le_sup_left
  bonus {z} u hz := by
    have x (t) : L.Blind (D.T d) ((yy).cut t) := by
      rw [h.wave_pad hd]
      exact (h.wave_fixed hd t).blind
    rw [h.target_cut hd mass]
    exact ((h.window hz d).bar_bonus (x u) (x _)
      ((yy).anti (sub_le_self u mass.le)) 0).ge


theorem bound [LiftBound] {T} (ht : 0 < T) (he : 0 ≤ e)
    (depth : T ≤ B.lowDepth D.p e)
    (lo : F e = (D.extend L.pkt).full)
    (ld : F d = (D.extend L.pkt).full)
    {V} (v : (Δ).Stable B V) (k) :
    (Δ).ρ * (B.mass *
      (L.due D.v T (D.T d) (B.mass⁻¹ • (xx).shift k) - W.fee T L.sep L.X)) ≤
      2 / T * ((Δ).cost B V B.mass +
        (Δ).bill B (fun s => (Δ).prism (L.over F) d B.mass s B) V -
        (Δ).bill B (fun s => L.posted D F e s B) V + d * (Δ).rate B V) +
        (Δ).ρ * (B.mass * L.theta + 2*d) - len (V 0) := by
  rw [mul_sub B.mass]
  refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr
    ((h.setup hd mass).price (normal _) ht k)) h.allGood.pos.le).trans ?_
  refine (LiftBound.bound h.allGood h.flag ht hd he depth
    ((h.allGood.optic hd).flood h.flag)
    (h.flag.lantern h.allGood hd B (L.over_full D F ld))
    (h.posts hd mass he lo) v).trans_eq ?_
  rw [(h.setup hd mass).mean,h.mean,(h.pkt.optic hd).mean h.bright.toSong,
    add_sub_cancel_left]

end Pitched
end OAI.NumberTheory.BSD.RADCOM.C14.Lodge
