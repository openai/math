module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Camera.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Camera.Sight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Camera.Multiplier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Slow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.GasFogAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.YFog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio.Exposed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Calendar

/-!
# Splicing the camera reels

Deterministic construction of the hard wave from a tape, given
the layout. We also arrange the transfer of inputs and layers. There are no
probabilistic estimates until the final combination.

The hole seam needs care. We want

* proxy hard wave exactly quiet across the seam;
* harmless commutator errors from cutoff;
* actual and proxy differential equations tested at the
  **same** metric perturbation through the proxy patch.

We therefore use two input masks, backwards in log radius: switch
off launch first (making the wave quiet), then have the seam,
then switch off metric. The quiet and seam tests come from the
(exact, asymmetric) locality of the tape.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Camera

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 40000

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Stat Stat.D Cyl Render Set Filter
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ultra Vacuum Vacuum.Studio Carve

local notation "N" => Freq.N

section
open Cone.Slow Render.Slow

section
variable {n : ℕ}

def bar (l r : ℝ) : V n → ℝ := jump l - jump r

variable {x : V n} {l r : ℝ}

theorem bar_left (h : l ≤ r) (hx : ell x ≤ l) : bar l r x = 0 := by
  rw [bar, Pi.sub_apply, jump_left hx, jump_left (hx.trans h), sub_self]

theorem bar_full (hn : x ≠ 0) (hl : l+1 ≤ ell x) (hr : ell x ≤ r) : bar l r x = 1 := by
  rw [bar, Pi.sub_apply, jump_right hn hl, jump_left hr, sub_zero]

theorem bar_zone (h : l ≤ r) (hx : bar l r x ≠ 0) :
    x ≠ 0 ∧ l ≤ ell x ∧ ell x ≤ r+1 := by
  have hn : x ≠ 0 := fun e => hx (by simp [e, bar, jump_zero])
  refine ⟨hn, le_of_not_gt (fun g => hx (bar_left h g.le)), le_of_not_gt fun g => hx ?_⟩
  rw [bar, Pi.sub_apply, jump_right hn ((by linarith only [h] : l+1 ≤ r+1).trans g.le),
    jump_right hn g.le, sub_self]

theorem jump_zone (hx : jump l x ≠ 0) : x ≠ 0 ∧ l ≤ ell x :=
  ⟨fun e => hx (by rw [e, jump_zero]), le_of_not_gt fun g => hx (jump_left g.le)⟩

end

section
variable (L H : ℝ)

-- Patch partition (deep, center, tail)

def nightMask (H : ℝ) : Mask := puncture 1 - jump (-5*H)
def centerMask : Mask := bar (-5*H) (6*L)
def dayMask : Mask := jump (6*L)

theorem cover (x : V 4) (hx : x ≠ 0) :
    nightMask H x + centerMask L H x + dayMask L x = 1 := by
  simp only [nightMask, centerMask, bar, dayMask, Pi.sub_apply, puncture_eq _ hx, Pi.one_apply]
  abel

-- Proxy masks, for metric, launch.

def pm : Mask := bar (-7*H) (10*L)
def pl : Cap := bar (-3*H) (10*L)

-- Station mask, for metric and launch.

def sm {n : ℕ} : V n → ℝ := jump (2*L)

def pclip := clip (pm L H) (pl L H)
def sclip := clip (sm L) (sm L)

variable [Tape] (n : ℝ) (c : Chart) (P : ℕ) (p s : Core) (ω : Roll n)

def reel (q : Parts) : Tensor :=
  centerMask L H • take n c P ω p (pclip L H q) +
    dayMask L • take n c P ω s (sclip L q)

theorem reel_zero (q : Parts) : reel L H n c P p s ω q 0 = 0 := by
  simp [reel, centerMask, dayMask, bar, jump_zero]

end

structure Format (L H : ℝ) : Prop where
  deep : 100 ≤ H
  long : 100*H ≤ L

namespace Format

variable {L H : ℝ} (h : Format L H)
include h

omit h in
theorem night {x} (hx : nightMask H x ≠ 0) : x ≠ 0 ∧ ell x ≤ -5*H+1 := by
  have hn : x ≠ 0 := fun e => hx (by simp [e, nightMask, jump_zero])
  refine ⟨hn, le_of_not_gt fun g => hx ?_⟩
  rw [nightMask, Pi.sub_apply, puncture_eq _ hn, Pi.one_apply, jump_right hn g.le, sub_self]

theorem center {x} (hx : centerMask L H x ≠ 0) :
    x ≠ 0 ∧ -5*H ≤ ell x ∧ ell x ≤ 6*L+1 :=
  bar_zone (by linarith only [h.deep, h.long]) hx

omit h in
theorem day {x} (hx : dayMask L x ≠ 0) : x ≠ 0 ∧ 6*L ≤ ell x :=
  jump_zone hx

theorem pm_on {x} (hx : x ≠ 0) (hl : -5*H-1 ≤ ell x) (hr : ell x ≤ 10*L) :
    pm L H x = 1 :=
  bar_full hx (by linarith only [h.deep, hl]) hr

theorem sm_on {n : ℕ} {x : V n} (hx : x ≠ 0) (hl : 3*L ≤ ell x) : sm L x = 1 :=
  jump_right hx (by linarith only [h.deep, h.long, hl])

theorem center_on {z} (hz : centerMask L H z ≠ 0) :
    pm L H z = 1 := by
  obtain ⟨hn, hl, hr⟩ := h.center hz
  exact h.pm_on hn (by linarith only [hl]) (by linarith only [h.deep, h.long, hr])

theorem day_on {z} (hz : dayMask L z ≠ 0) :
    sm L z = 1 :=
  h.sm_on (day hz).1 (by linarith only [h.deep, h.long, (day hz).2])

variable [Tape] (n : ℝ) (c : Chart) (P : ℕ) (p s : Core) (ω : Roll n)

theorem quiet (q : Parts) {x : V 4} (hx : rad x ≤ 2 * (Real.exp (-5*H)/2)) :
    reel L H n c P p s ω q x = 0 := by
  by_cases e : x = 0
  · exact e ▸ reel_zero ..
  have hl : ell x ≤ -5*H :=
    (Real.log_le_iff_le_exp (rad_pos_iff.mpr e)).mpr (by linarith only [hx])
  have hc : -5*H ≤ 6*L := by linarith only [h.deep, h.long]
  rw [reel, Pi.add_apply, Pi.smul_apply', Pi.smul_apply', centerMask, dayMask,
    bar_left hc hl, jump_left (hl.trans hc), zero_smul, zero_smul, zero_add]

end Format

theorem clip_fst {η : Mask} {ζ : Cap} {x} (he : η x = 1) (q : Parts) (i) :
    (clip η ζ q).1 i x = q.1 i x := by
  change η x • q.1 i x = _
  rw [he, one_smul]

theorem clip_snd {η : Mask} {ζ : Cap} {y} (he : ζ y = 1) (q : Parts) :
    (clip η ζ q).2 y = q.2 y := by
  change ζ y • q.2 y = _
  rw [he, one_smul]

theorem clip_v {η : Mask} {ζ : Cap} {x} (he : η x = 1) (q : Parts) (n : ℝ) :
    Parts.v n q x = Parts.v n (clip η ζ q) x := by
  simp only [Parts.v_apply, Finset.sum_apply, clip_fst he]

section
variable [Tape]

/-- Setup for the deterministic splice. -/
structure Staged (L H n : ℝ) (c : Chart) (P : ℕ) (p s : Core) : Prop where
  fmt : Format L H
  fore : reach c.B ≤ H/10
  back : reach (c.B+c.D) ≤ L/10
  footage : Footage n c P
  pp : Plays (Tape.engine n c P) p
  ps : Plays (Tape.engine n c P) s
  seam : EqualOn p s (Icc L (12*L))
  hole : ∀ y, y ≠ 0 → ell y ∈ Icc (-L) (-H) → p.launch y = 0

namespace Staged

variable {L H n : ℝ} {c : Chart} {P : ℕ} {p s : Core}
variable (h : Staged L H n c P p s) (ω : Roll n) (q : Parts)
include h

local notation "X" => reel L H n c P p s ω q
local notation "XF" => take n c P ω p (pclip L H q)
local notation "XS" => take n c P ω s (sclip L q)

theorem dark {x} (hx : x ≠ 0) (hl : -5*H-1 ≤ ell x) (hr : ell x ≤ -4*H) :
    XF x = 0 := by
  have hd := h.fmt.deep
  have hw := h.fmt.long
  refine h.footage.dark (l := -L) (u := -3*H) ω h.pp ?_ ?_
    ⟨hx, by linarith only [hl, hd, hw, h.back], by linarith only [hr, hd, h.fore]⟩
  · exact fun y hy => h.hole y hy.1 ⟨hy.2.1.le, by linarith only [hd, hy.2.2]⟩
  · intro y hy
    change pl L H y • q.2 y = 0
    rw [pl, bar_left (by linarith only [hd, hw]) hy.2.2.le, zero_smul]

theorem bright {x} (hx : x ≠ 0) (hl : 6*L-1 ≤ ell x) (hr : ell x ≤ 7*L) :
    XF x = XS x := by
  have hd := h.fmt.deep
  have hw := h.fmt.long
  have rz : Ioo (3*L) (10*L) ⊆ Icc L (12*L) :=
    Ioo_subset_Icc_self.trans
      (Icc_subset_Icc (by linarith only [hd, hw]) (by linarith only [hd, hw]))
  refine h.footage.bright ω h.pp h.ps
    (fun _ hy => h.seam.g _ hy.1 (rz hy.2)) (fun _ hy => h.seam.block _ hy.1 (rz hy.2))
    (fun _ hy => h.seam.stress _ hy.1 (rz hy.2)) (fun _ hy => h.seam.launch _ hy.1 (rz hy.2))
    ?_ ?_ ⟨hx, by linarith only [hl, hd, hw, h.back], by linarith only [hr, hd, hw, h.back]⟩
  · intro i y hy
    have hon := h.fmt.pm_on hy.1 (by linarith only [hy.2.1, hd, hw]) hy.2.2.le
    rw [pclip, clip_fst hon, sclip, clip_fst (h.fmt.sm_on hy.1 hy.2.1.le)]
  · intro y hy
    have hon : pl L H y = 1 := bar_full hy.1 (by linarith only [hy.2.1, hd, hw]) hy.2.2.le
    rw [pclip, clip_snd hon, sclip, clip_snd (h.fmt.sm_on hy.1 hy.2.1.le)]

theorem middle {x} (hx : x ≠ 0) (hl : -5*H-1 ≤ ell x) (hr : ell x ≤ 7*L) :
    X x = XF x := by
  have hn : nightMask H x • XF x = 0 := by
    by_cases hz : nightMask H x = 0
    · rw [hz, zero_smul]
    rw [h.dark ω q hx hl (by linarith only [h.fmt.deep, (Format.night hz).2]), smul_zero]
  have hd : dayMask L x • XS x = dayMask L x • XF x := by
    by_cases hz : dayMask L x = 0
    · rw [hz, zero_smul, zero_smul]
    rw [h.bright ω q hx (by linarith only [(Format.day hz).2]) hr]
  rw [reel, Pi.add_apply, Pi.smul_apply', Pi.smul_apply', hd,
    ← zero_add (centerMask L H x • XF x), ← hn,
    ← add_smul, ← add_smul, cover _ _ _ hx, one_smul]

theorem right {x} (hx : x ≠ 0) (hl : 6*L-1 ≤ ell x) : X x = XS x := by
  have hd := h.fmt.deep
  have hw := h.fmt.long
  rcases le_total (ell x) (7*L) with hr|hr
  · exact (h.middle ω q hx (by linarith only [hd, hw, hl]) hr).trans (h.bright ω q hx hl hr)
  rw [reel, Pi.add_apply, Pi.smul_apply', Pi.smul_apply', centerMask, dayMask, bar, Pi.sub_apply,
    jump_right hx (by linarith only [hd, hw, hr]), jump_right hx (by linarith only [hd, hw, hr]),
    sub_self, zero_smul, zero_add, one_smul]

theorem night {z} (hz : nightMask H z ≠ 0) : EqOn X 0 (lens z) := by
  intro x hx
  have hd := h.fmt.deep
  have hw := h.fmt.long
  have hr : ell x ≤ -4*H := by linarith only [hd, (Format.night hz).2, (abs_lt.mp hx.2).2]
  rcases le_total (-5*H) (ell x) with hl|hl
  · have hl : -5*H-1 ≤ ell x := by linarith only [hl]
    exact (h.middle ω q hx.1 hl (by linarith only [hd, hw, hr])).trans (h.dark ω q hx.1 hl hr)
  exact h.fmt.quiet _ _ _ _ _ ω q (by
    have hm := (Real.log_le_iff_le_exp (rad_pos_iff.mpr hx.1)).mp hl
    linarith only [hm])

theorem center {z} (hz : centerMask L H z ≠ 0) :
    EqOn (Parts.v n q) (Parts.v n (pclip L H q)) (lens z) ∧ EqOn X XF (lens z) := by
  obtain ⟨-, hl, hr⟩ := h.fmt.center hz
  have left {x} (hx : x ∈ lens z) : -5*H-1 ≤ ell x := by linarith only [hl, (abs_lt.mp hx.2).1]
  constructor
  · intro x hx
    exact clip_v (h.fmt.pm_on hx.1 (left hx)
      (by linarith only [hr, h.fmt.deep, h.fmt.long, (abs_lt.mp hx.2).2])) _ _
  · intro x hx
    exact h.middle ω q hx.1 (left hx)
      (by linarith only [hr, h.fmt.deep, h.fmt.long, (abs_lt.mp hx.2).2])

theorem day {z} (hz : dayMask L z ≠ 0) :
    EqOn (Parts.v n q) (Parts.v n (sclip L q)) (lens z) ∧ EqOn X XS (lens z) := by
  have hl := (Format.day hz).2
  have left {x} (hx : x ∈ lens z) : 6*L-1 ≤ ell x := by linarith only [hl, (abs_lt.mp hx.2).1]
  exact ⟨fun _ hx => clip_v (h.fmt.sm_on hx.1
      (by linarith only [left hx, h.fmt.deep, h.fmt.long])) _ _,
    fun _ hx => h.right ω q hx.1 (left hx)⟩

end Staged
end

theorem silent_sub {n : ℕ} {E : Type} [AddGroup E] {f g : V n → E} :
    Silent (f-g) ↔ ∃ l, EqOn f g (tail l) := by
  constructor
  · rintro ⟨R, h⟩
    exact ⟨R, fun x hx => sub_eq_zero.mp (h x
      (hx.2.le.trans ((Real.log_le_sub_one_of_pos (rad_pos_iff.mpr hx.1)).trans
        (sub_le_self _ zero_le_one))))⟩
  · rintro ⟨l, h⟩
    refine ⟨Real.exp (l+1), fun x hx => ?_⟩
    have hp := (Real.exp_pos _).trans_le hx
    rw [Pi.sub_apply, h ⟨rad_pos_iff.mp hp,
      (lt_add_one _).trans_le ((Real.le_log_iff_exp_le hp).mpr hx)⟩, sub_self]

variable [Tape]

theorem Staged.report {L H n : ℝ} {c : Chart} {P : ℕ} {p s : Core}
    (h : Staged L H n c P p s) (ω : Roll n) (t : D.Tune) {y yS : Y}
    (hv : Silent (y.v - yS.v)) (hh : Silent (y.H - yS.H)) :
    Silent (reel L H n c P p s ω (crop (cropFreq n t.beta) y) -
      poster n t c s P ω yS) := by
  let B := cropFreq n t.beta
  obtain ⟨_, hv⟩ := silent_sub.mp hv
  obtain ⟨a, ha⟩ := crop_tail B h.footage.works hv
  obtain ⟨b, hb⟩ := silent_sub.mp hh
  let l := max (3*L) (max a b)
  have hl : 3*L ≤ l := le_max_left ..
  refine silent_sub.mpr ⟨max (6*L-1) (l+reach (c.B+c.D)), fun x hx => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hx.2
  rw [h.right ω _ hx.1 h₁.le]
  refine h.footage.far (p' := crop B yS) ω h.ps ?_ ?_ ⟨hx.1, h₂⟩
  · intro i z hz
    rw [sclip, clip_fst (h.fmt.sm_on hz.1 (hl.trans hz.2.le))]
    exact ha i ⟨hz.1, (max_lt_iff.mp (max_lt_iff.mp hz.2).2).1⟩
  · intro z hz
    rw [sclip, clip_snd (h.fmt.sm_on hz.1 (hl.trans hz.2.le))]
    exact hb ⟨hz.1, (max_lt_iff.mp (max_lt_iff.mp hz.2).2).2⟩

theorem reel_poly {L H n : ℝ} {c : Chart} {P : ℕ} {p s : Core} {ω : Roll n}
    {i j : ℕ} (hp : LinePoly i (take n c P ω p)) (hs : LinePoly j (take n c P ω s)) (B : ℝ) :
    LinePoly (max i j) (fun y => reel L H n c P p s ω (crop B y)) := by
  let m (η : Mask) : Tensor →ₗ[ℝ] Tensor :=
    ⟨⟨fun x => η • x, smul_add η⟩, smul_comm η⟩
  exact (((hp.comp (.linear ((pclip L H).comp (crop B)))).map (m (centerMask L H))).mono
    (by rw [mul_one]; exact le_max_left ..)).add
    (((hs.comp (.linear ((sclip L).comp (crop B)))).map (m (dayMask L))).mono
      (by rw [mul_one]; exact le_max_right ..))

/-! ## Licensing the splice from the layout -/

variable [Freq] [Later] {d f p s : Hy Core} {c : Hy Chart} {P : Hy ℕ} {L H : Hy ℝ}

theorem plays [Play] (h : Guard {d} c P) : Ev (Plays (Tape.engine N c P) d) := by
  obtain ⟨_, _, _, _, he⟩ := (Play.ad h).plan
  obtain ⟨_, he⟩ := he.law
  exact he.mono fun he t => ⟨_, (he d (mem_singleton _) 0 (dvd_zero _)).poly_wave t⟩

namespace Layout

variable (h : Layout d f p s c P L H)
include h

theorem polynomial [Play] (ω : Family Dice) (B : Hy ℝ) :
    ∃ k : ℕ, Ev (LinePoly k (fun y => reel L H N c P p s ω (crop B y))) := by
  obtain ⟨i, hi⟩ := (Play.ad h.proxy).quiet.polynomial
  obtain ⟨j, hj⟩ := (Play.ad h.station).quiet.polynomial
  refine ⟨max i j, ?_⟩
  filter_upwards [hi, hj] with _ hi hj
  exact reel_poly (hi p (mem_singleton _) ω) (hj s (mem_singleton _) ω) B

omit [Tape] in
theorem radius : Real.log N ≺[sharp] L/2 := by
  have hp := h.proxy.reg.size.mono (fun h => h.1)
  ugrow [sharp_huge Later.huge.log, Later.huge.log.pos, hp, h.wide]

omit [Tape] in
theorem format : Ev (Format L H) := by
  have hd : Ev (100 ≤ H) := by
    ugrow [h.deep, h.proxy.valid.bLarge, h.pos.mono And.left]
  have hl : Ev (100*H ≤ L) := by
    ugrow [h.radius, h.old.level_bound, sharp_huge Later.huge.log, h.pos.mono And.right]
  exact (hd.and hl).mono fun h => ⟨h.1, h.2⟩

theorem staged [Play] (hf : Ev (Footage N c P)) :
    Ev (Staged L H N c P p s) := by
  have h₁ : Ev (reach c.B ≤ H/10) := by
    unfold reach
    ugrow [h.deep, h.pos.mono And.left]
  have h₂ : Ev (reach (c.B+c.D) ≤ L/10) := by
    unfold reach
    ugrow [h.radius, h.proxy.valid.bBound, h.proxy.valid.dSize,
      sharp_huge Later.huge.log, h.pos.mono And.right]
  filter_upwards [h.format, h₁, h₂, hf, plays h.proxy, plays h.station, h.seam, h.hole]
    with _ a b c d e f g h using ⟨a, b, c, d, e, f, g, h⟩

end Layout

/-! ## Gates -/

omit [Tape]

section
omit [Later]

theorem jump_cost (n : ℕ) (a : Hy ℝ) (k : ℕ) :
    (jump a : Hy (V n → ℝ)) ≲g[subpow, cdGauge k] 1 := by
  obtain ⟨C, hC⟩ := jump_cd (n := n) k
  exact ⟨C, .of_forall (hC a), by ugrow []⟩

theorem cap_pl : FilterCap (pl L H) := fun k =>
  (cdGauge_valid k).evValid.sub (jump_cost ..) (jump_cost ..)

theorem cap_sm : FilterCap (sm L) := jump_cost _ _

variable [PacketAPI]

theorem mask_jump (a : Hy ℝ) : FilterMask (jump a) :=
  (CNice.of_cdGauge (jump_cost _ _)).stamp .one .one

theorem mask_bar (a b : Hy ℝ) : FilterMask (bar a b) :=
  (mask_jump a).sub (mask_jump b)

theorem mask_night : FilterMask (nightMask H) :=
  ((CNice.const (v := (1 : Hy ℝ)) (by ugrow [])).stamp .one .one).sub (mask_jump _)

theorem mask_center : FilterMask (centerMask L H) := mask_bar ..

theorem mask_day : FilterMask (dayMask L) := mask_jump _

omit [PacketAPI] in
theorem Gate.thin {η ζ : Hy Mask} (hg : Gate η d p)
    (hm : FilterMask ζ) (h : Ev (∀ x, ζ x ≠ 0 → η x = 1)) :
    Gate ζ d p :=
  ⟨hm, hg.l, hg.r, fun _ hx => hg.row
    ((h.and hx).mono fun ⟨h, hx⟩ => (h _ hx).trans_ne one_ne_zero)⟩

end

section
omit [Freq] [Later]

theorem Format.wide_p {L H : ℝ} (h : Format L H) {x}
    (hx : pm L H x ≠ 0) : bar (-8*H) (11*L) =ᶠ[𝓝 x] 1 := by
  have hd := h.deep
  have hw := h.long
  obtain ⟨hn, hl, hr⟩ := bar_zone (by linarith only [hd, hw]) hx
  filter_upwards [lens_open (lens_self hn)] with y hy
  exact bar_full hy.1 (by linarith only [hd, hl, (abs_lt.mp hy.2).1])
    (by linarith only [hd, hw, hr, (abs_lt.mp hy.2).2])

theorem Format.wide_s {L H : ℝ} (h : Format L H) {x : V 4}
    (hx : sm L x ≠ 0) : jump L =ᶠ[𝓝 x] 1 := by
  obtain ⟨hn, hl⟩ := jump_zone hx
  filter_upwards [lens_open (lens_self hn)] with y hy
  exact jump_right hy.1 (by linarith only [h.deep, h.long, hl, (abs_lt.mp hy.2).1])

end

namespace Layout

variable (h : Layout d f p s c P L H)
include h

theorem gate_of {a : Hy Core} {I : Hy (Set ℝ)} {η ξ : Hy Mask}
    (hd : Background d) (ha : Guard {a} c P) (ht : TinyOn f a I)
    (he : FilterMask η) (hk : FilterMask ξ)
    (hw : Ev (∀ x, η x ≠ 0 → ξ =ᶠ[𝓝 x] 1))
    (hz : Ev (∀ x, ξ x ≠ 0 → x ≠ 0 ∧ -8*H ≤ ell x ∧ ell x ∈ I)) :
    Gate η d a := by
  refine .from_near he hd (ha.reg.background (.of_forall (mem_singleton _))) hk hw fun x hx => ?_
  obtain ⟨hn, hz⟩ := ev_and.mp ((hz.and hx).mono fun ⟨h, g⟩ => h x g)
  obtain ⟨hl, hi⟩ := ev_and.mp hz
  simp only [dist_eq_norm]
  have hz := h.outside.and (hn.and hl)
  exact ⟨(ht.g x hn hi).of_eq (hz.mono fun ⟨h, g, k⟩ => by rw [h.g x g k]),
    (ht.block x hn hi).of_eq (hz.mono fun ⟨h, g, k⟩ => by rw [h.block x g k]),
    (ht.stress x hn hi).of_eq (hz.mono fun ⟨h, g, k⟩ => by rw [h.stress x g k])⟩

variable [PacketAPI]

theorem gate_p (hd : Background d) : Gate (pm L H) d p := by
  refine h.gate_of hd h.proxy h.near (mask_bar ..) (mask_bar (-8*H) (11*L))
    (h.format.mono fun g _ => g.wide_p) ?_
  filter_upwards [h.format] with _ g x hx
  obtain ⟨hn, hl, hr⟩ := bar_zone (by linarith only [g.deep, g.long]) hx
  exact ⟨hn, hl, by linarith only [g.deep, g.long, hl], by linarith only [g.deep, g.long, hr]⟩

theorem gate_s (hd : Background d) : Gate (sm L) d s := by
  refine h.gate_of hd h.station h.far (mask_jump _) (mask_jump L)
    (h.format.mono fun g _ => g.wide_s) ?_
  filter_upwards [h.format] with _ g x hx
  obtain ⟨hn, hl⟩ := jump_zone hx
  exact ⟨hn, by linarith only [g.deep, g.long, hl], hl⟩

theorem gate_center (hd : Background d) : Gate (centerMask L H) d p :=
  (h.gate_p hd).thin mask_center (h.format.mono fun g _ => g.center_on)

theorem gate_day (hd : Background d) : Gate (dayMask L) d s :=
  (h.gate_s hd).thin mask_day (h.format.mono fun g _ => g.day_on)

end Layout

end

/-!
## Restoring the gas cost

The layers pay residuals with a particular gas forcing (the
"fog" at the clipped input); we need to justify paying for the
actual gas forcing instead. This uses negligibility, not the
literal gluing of the differential terms.

Across the hole seam we have different inputs in the deep
hole. Thus one first uses blindness (a consequence of how
launch is specified); elsewhere one can rely on approximate
locality with suitable long range. This is on propagating
backgrounds for which we have Reef estimates — not the actual
background but the auxiliary and periodic ones.
-/

section
open Render.Gas Cone.Slow Render.Slow

def fuel (n ag : ℝ) (q : Parts) : Seed := (Parts.lo n ag q, q.2)

theorem fuel_clip (n ag : ℝ) (q : Parts) (η : Mask) (ζ : Cap) :
    fuel n ag (clip η ζ q) = (η • (fuel n ag q).1, ζ • (fuel n ag q).2) :=
  Prod.ext (through_clip ..) rfl

theorem fog_eq (n ag : ℝ) (a : Core) (q : Parts) :
    fog n ag a q = stressSeed a.1 + dStressSeed a.1 (fuel n ag q) := rfl

variable [Freq] {ag δ : ℝ} {B : Hy ℝ} {d : Hy Core} {q : Hy Parts}

variable [Later]

open Stat.D.Err in
theorem fogDir [PacketAPI] [SliceFeeAPI] [Stat.BridgeAPI]
    (h : Allowed d δ B q) (hg : GoodAg ag) : FogDir (fuel N ag q) := by
  have hs : Span ag := ⟨hg.1.le, hg.2.le.trans (by unfold gap; norm_num)⟩
  have hr := (crest_through h (Npow.order ag) hs).stamp.low.reg
  exact ⟨(cd_evValid.prod_iff phaseGauge_valid.evValid).mpr ⟨hr.cdGauge _,
    ((h.launch _).mono subpow_le_poly).trans (radius_tame _).1⟩, hr⟩

/-- On periodic backgrounds we have a band estimate for
the fog. This uses the ordinary bounds in Weather. -/
theorem fog_low [FogAPI] (hw : Weather d) (hg : GoodAg ag)
    (hδ : GoodDelta ag δ) (h : Allowed d δ B q) :
    CLow N (fog N ag d q) := by
  have hb (j : ℕ) : ∃ C : Hy ℝ, C ≲ₛ 1 ∧ Ev (Gas.Bounds 1 j d.1 C) := by
    obtain ⟨_, p, hp, hu⟩ := hw j
    exact ⟨p.2, (show Std 2 p.2 by ustd [hp]).level_bound.mono sharp_le,
      hu.mono fun h => h.2.2.single (subset_tube h.2.1.le h.1)⟩
  apply FogAPI.low hg hδ h
  · intro j
    obtain ⟨C, hC, hd⟩ := hb j
    exact ⟨C, hd.mono (fun h => h.bound.2), hC⟩
  · rintro j e A he ⟨r, hr, hb'⟩
    obtain ⟨C, hC, hd⟩ := hb j
    refine ⟨C*r, ?_, by ugrow [hC, hb']⟩
    filter_upwards [he, hr, hd] with _ he hr hd using (hd.d_bound he hr).2

/-- Compare the fog across experiments, given exact agreement
of inputs and negligible difference of backgrounds on a long
interval around the point of evaluation. -/
theorem compare [FogTheory]
    {d' : Hy Core} {q' : Hy Parts} {R : Hy ℝ} {I : Hy (Set ℝ)}
    (hd : InReef d.1) (hd' : InReef d'.1)
    (hq : FogDir (fuel N ag q)) (hq' : FogDir (fuel N ag q'))
    (hp : Ev (0 < R)) (hR : Real.log N ≺[sharp] R)
    {η : Hy Mask} (hm : FilterMask η) (ht : TinyOn d d' I)
    (he : Ev (∀ x, η x ≠ 0 → x ≠ 0 ∧ (∀ r, |r - ell x| ≤ R → r ∈ I) ∧
      (∀ y, y ≠ 0 → |ell y - ell x| ≤ R → (fuel N ag q).1 y = (fuel N ag q').1 y) ∧
      (∀ y, y ≠ 0 → |ell y - ell x| ≤ R → (fuel N ag q).2 y = (fuel N ag q').2 y))) :
    η • fog N ag d q ≋ η • fog N ag d' q' := by
  have near (x : Hy (V 4)) (hx : Ev (η x ≠ 0)) :
      Ev (x ≠ 0) ∧ FogNear (ell x) R d.1 d'.1 := by
    obtain ⟨hn, he⟩ := ev_and.mp ((he.and hx).mono fun ⟨h, g⟩ => h x g)
    have hw := (ev_and.mp he).1
    exact ⟨hn, fun y hy hr => ht.g y hy ((hw.and hr).mono fun ⟨h, g⟩ => h _ g),
      fun y p hy hr => ht.launch y p hy ((hw.and hr).mono fun ⟨h, g⟩ => h _ g)⟩
  simp only [fog_eq, smul_add]
  refine (Gate.mask_fuzz hm fun x hx => ?_).add (Gate.mask_fuzz hm fun x hx => ?_)
  · simpa only [dist_eq_norm] using FogTheory.stress (near x hx).1 hp hR hd hd' (near x hx).2
  simp only [dist_eq_norm]
  refine FogTheory.d_stress (near x hx).1 hp hR hd hd' (near x hx).2 hq hq' ⟨?_, ?_⟩
  · intro y hy hr
    apply Tiny.of_zero
    filter_upwards [he, hx, hy, hr] with _ he hx hy hr
    rw [(he x hx).2.2.1 _ hy hr, sub_self, norm_zero]
  · intro y p hy hr
    apply Tiny.of_zero
    filter_upwards [he, hx, hy, hr] with _ he hx hy hr
    rw [(he x hx).2.2.2 _ hy hr, sub_self]

/-! ## Working around the quiet hole -/

/-- Proxy clip on the left only. -/
def shadow (H : ℝ) := clip (jump (-7*H)) (jump (-3*H))

section
omit [Freq] [Later]

variable {b R H : ℝ} (hp : 0 < R)
  (hk : ∀ x, rad x ≤ Real.exp (-H) → Carve.radius b x ≤ R/4)
  (hd : 100 ≤ H)
include hp hk hd

/-- Both cuts of the shadow are one above the Shoal threshold. -/
theorem clear_g {x} (hx : R/2 < Carve.radius b x) : jump (-7*H) x = 1 := by
  have hr : Real.exp (-H) < rad x :=
    lt_of_not_ge fun g => (hk x g).not_gt (by linarith only [hp, hx])
  have hn := (Real.exp_pos _).trans hr
  exact jump_right (rad_pos_iff.mp hn)
    ((by linarith only [hd] : -7*H+1 ≤ -H).trans ((Real.le_log_iff_exp_le hn).mpr hr.le))

theorem clear_l {y : V 3} (hy : R ≤ rad y) : jump (-3*H) y = 1 := by
  have hz : rad (tx 0 y) = rad y := by simp [rad_tx, Real.sqrt_sq, rad_nonneg]
  have he : Carve.radius b (tx 0 y) = rad y := by simp [Carve.radius, hz]
  have hr : Real.exp (-H) < rad y := by
    apply lt_of_not_ge
    intro g
    have h := hk _ (hz.trans_le g)
    rw [he] at h
    linarith only [h, hp, hy]
  have hn := (Real.exp_pos _).trans hr
  exact jump_right (rad_pos_iff.mp hn)
    ((by linarith only [hd] : -3*H+1 ≤ -H).trans ((Real.le_log_iff_exp_le hn).mpr hr.le))

end

namespace Layout

variable [GasTheory]
variable {f p s : Hy Core} {c : Hy Chart} {P : Hy ℕ} {L H : Hy ℝ}
variable (h : Layout d f p s c P L H)
include h

omit [Later] in
theorem restore (hq : FogDir (fuel N ag q)) :
    Ev (fog N ag d q = fog N ag f q) := by
  filter_upwards [h.haven, hq.cost.mem] with _ h hm
  exact congrArg₂ (· + ·) (congrArg Prod.snd h.law.output_eq)
    (congrArg Prod.snd (h.law.dOutput_eq hm))

theorem blind (hq : FogDir (fuel N ag q)) (hv : FogDir (fuel N ag (shadow H q))) :
    Ev (fog N ag d q = fog N ag d (shadow H q)) := by
  filter_upwards [h.format, h.haven, h.shoal, hq.cost.mem, hv.cost.mem] with _ g h sh hm hv
  obtain ⟨b, R, hs, hk⟩ := sh
  rw [fog_eq, fog_eq, (h.law.silence hs).blind hm hv]
  · intro x hx
    simp only [shadow, fuel_clip, Pi.smul_apply', clear_g hs.pos hk g.deep hx, one_smul]
  · funext y
    rw [Pi.mul_apply, Pi.mul_apply]
    rcases lt_or_ge (rad y) R with hy|hy
    · rw [hs.off y hy, zero_mul, zero_mul]
    simp only [shadow, fuel_clip, Pi.smul_apply', clear_l hs.pos hk g.deep hy, one_smul]

theorem fog_night (hq : FogDir (fuel N ag q)) :
    nightMask H • fog N ag d q ≋ nightMask H • (0 : Tensor) := by
  apply Fuzz.of_eq
  filter_upwards [h.format, h.haven, h.shoal, hq.cost.mem] with _ g h sh hm
  obtain ⟨b, R, hs, hk⟩ := sh
  funext x
  rw [Pi.smul_apply', Pi.smul_apply']
  by_cases hz : nightMask H x = 0
  · rw [hz, zero_smul, zero_smul]
  obtain ⟨hn, hl⟩ := Format.night hz
  have hr : Carve.radius b x < R := by
    refine (hk x ((Real.log_le_iff_le_exp (rad_pos_iff.mpr hn)).mp ?_)).trans_lt
      (by linarith only [hs.pos])
    exact hl.trans (by linarith only [g.deep])
  have hc := h.law.silence hs
  rw [fog_eq, Pi.add_apply, hc.stress x hr, hc.d_stress hm x hr, zero_add, Pi.zero_apply]

omit [GasTheory] [Later] in
theorem reefs : InReef f.1 ∧ InReef p.1 ∧ InReef s.1 := by
  obtain ⟨S, hS, hm, hr⟩ := h.reef
  obtain ⟨hf, hm⟩ := ev_and.mp hm
  obtain ⟨hp, hs⟩ := ev_and.mp hm
  exact ⟨⟨S, hS, hr, hf⟩, ⟨S, hS, hr, hp⟩, ⟨S, hS, hr, hs⟩⟩

variable [FogTheory] [PacketAPI]

theorem fog_day (hq : FogDir (fuel N ag q)) (hs : FogDir (fuel N ag (sclip L q))) :
    dayMask L • fog N ag d q ≋ dayMask L • fog N ag s (sclip L q) := by
  refine (Fuzz.of_eq ((h.restore hq).mono fun g => congrArg (dayMask L • ·) g)).trans
    (compare h.reefs.1 h.reefs.2.2 hq hs (h.pos.mono fun g => half_pos g.2)
      h.radius mask_day h.far ?_)
  filter_upwards [h.format, h.pos] with _ g hp x hx
  obtain ⟨hn, hl⟩ := Format.day hx
  have hz (r : ℝ) (hr : |r - ell x| ≤ L/2) : 3*L ≤ r := by
    linarith only [hl, hp.2, (abs_le.mp hr).1]
  refine ⟨hn, fun r hr => ((by linarith only [hp.2] : L ≤ 3*L).trans (hz r hr)),
    ?_, ?_⟩ <;>
    intro y hy hr <;>
    simp only [sclip, fuel_clip, Pi.smul_apply', g.sm_on hy (hz _ hr), one_smul]

theorem fog_center [Stat.BridgeAPI] [SliceFeeAPI] (he : Exposure ag δ d B q)
    (hp : FogDir (fuel N ag (pclip L H q))) :
    centerMask L H • fog N ag d q ≋ centerMask L H • fog N ag p (pclip L H q) := by
  have hq := fogDir he.input he.good
  have hv : FogDir (fuel N ag (shadow H q)) :=
    fogDir ((Gate.refl (mask_jump _) he.bg).allowed (jump_cost _ _) he.input) he.good
  have hc := ((h.blind hq hv).and (h.restore hv)).mono fun ⟨a, b⟩ =>
    congrArg (centerMask L H • ·) (a.trans b)
  refine (Fuzz.of_eq hc).trans
    (compare h.reefs.1 h.reefs.2.1 hv hp (h.pos.mono fun g => half_pos g.2)
      h.radius mask_center h.near ?_)
  filter_upwards [h.format, h.pos] with _ g ho x hx
  obtain ⟨hn, hl, hu⟩ := g.center hx
  have hz (r : ℝ) (hr : |r - ell x| ≤ L/2) : r ≤ 10*L := by
    linarith only [hu, g.deep, g.long, (abs_le.mp hr).2]
  refine ⟨hn, fun r hr => ⟨?_, (hz r hr).trans (by linarith only [ho.2])⟩, ?_, ?_⟩
  · linarith only [hl, g.deep, g.long, (abs_le.mp hr).1]
  · intro y _ hr
    simp only [shadow, pclip, fuel_clip, pm, bar, Pi.smul_apply', Pi.sub_apply,
      jump_left (hz _ hr), sub_zero]
  · intro y _ hr
    simp only [shadow, pclip, fuel_clip, pl, bar, Pi.smul_apply', Pi.sub_apply,
      jump_left (hz _ hr), sub_zero]

end Layout

end

/-!
## Assembling the camera
-/

variable [Tape] [Freq] [Later] [Play] {c : Hy Chart} {P : Hy ℕ}

omit [Later] [Play] in
theorem roll [Wave.Data] [Wave.HingeAPI] [Duhamel] [Exposed]
    (hc : Chart.Valid c) : Ev (Footage N c P) := by
  obtain ⟨_, _, _, ho, hR, he⟩ := Exposed.how
  exact hc.works.mono fun hw => footage hw _ (ho _) (hR _ _ hw) (he ..)

variable [PacketAPI] [SliceFeeAPI] [Stat.BridgeAPI]
variable [MusicAPI] [WickTheory] [FogAPI] [YSpaceAPI]

/-- With high probability get a layer on the periodic side whenever
the input on the actual side is taken from the batch. -/
theorem layers {C : Hy Calendar} {d p : Hy Core} {η : Hy Mask} {ζ : Hy Cap} {B : Hy ℝ}
    (hC : Calendar.Good C) (hd : Ev (d ∈ C.K)) (hg : Guard {p} c P)
    (hη : Gate η d p) (hζ : FilterCap ζ) (hB : SlotCut Tape.δ B) :
    ∀ᶠ ω : Family Dice in odds, ∀ q : Hy Parts,
      Ev (q ∈ batch N C.l Tape.δ d) → Allowed p Tape.δ B (clip η ζ q) →
      Layer Tape.δ p B (Parts.v N (clip η ζ q)) (fog N Tape.ag p (clip η ζ q))
        (take N c P ω p (clip η ζ q)) := by
  have had := Play.ad hg
  have hp : Ev (p ∈ ({p} : Set Core)) := .of_forall (mem_singleton _)
  have hs : Pass Tape.ag Tape.δ C d p P
      (fun d => ((Tape.engine N c P).troupe d).wave) (Tape.master N c P) η ζ :=
    ⟨hC, Tape.goodAg, Tape.goodDelta, hd, hg.reg, had.quiet, had.spectral hp, had.loops hp, hη, hζ⟩
  filter_upwards [hs.issue hB] with _ hw q hq ha
  exact hw q hq ha (fog_low (hg.clear hp).weather Tape.goodAg Tape.goodDelta ha)

variable [GasTheory] [FogTheory]

theorem splice {C : Hy Calendar} {d f p s : Hy Core} {L H B : Hy ℝ}
    (hC : Calendar.Good C) (hd : Ev (d ∈ C.K)) (hB : SlotCut Tape.δ B)
    (h : Layout d f p s c P L H) (hs : Ev (Staged L H N c P p s)) :
    ∀ᶠ ω : Family Dice in odds, ∀ q : Hy Parts,
      Ev (q ∈ batch N C.l Tape.δ d) → Allowed d Tape.δ B q →
      Spread Tape.ag Tape.δ d B q (reel L H N c P p s ω q)
        (nightMask H) (centerMask L H) (dayMask L) := by
  have bg := hC.bg hd
  have hz : FilterCap (pl L H) := cap_pl
  have hz₂ : FilterCap (sm L) := cap_sm
  filter_upwards [layers hC hd h.proxy (h.gate_p bg) hz hB,
    layers hC hd h.station (h.gate_s bg) hz₂ hB] with ω hl hr q hm ha
  have he : Exposure Tape.ag Tape.δ d B q :=
    ⟨Tape.goodAg, Tape.goodDelta, bg, hB, ha⟩
  have hq := fogDir ha he.good
  refine ⟨he, ?_, ?_, ?_, .of_forall (cover _ _), .of_forall (reel_zero ..)⟩
  · exact ⟨_, _, _, _, Gate.refl mask_night bg, he.night,
      hs.mono (fun hs _ hz => ⟨fun _ _ => rfl, hs.night _ _ hz⟩), h.fog_night hq⟩
  · have hp := (h.gate_p bg).symm.allowed hz ha
    exact ⟨_, _, _, _, h.gate_center bg, hl q hm hp, hs.mono (fun hs _ => hs.center ω q),
      h.fog_center he (fogDir hp he.good)⟩
  · have hp := (h.gate_s bg).symm.allowed hz₂ ha
    exact ⟨_, _, _, _, h.gate_day bg, hr q hm hp, hs.mono (fun hs _ => hs.day ω q),
      h.fog_day hq (fogDir hp he.good)⟩

omit [Freq] [Later] in
theorem photo [Wave.Data] [Wave.HingeAPI] [Duhamel] [Exposed] : PhotoAPI := by
  refine ⟨?_⟩
  intro _ _ d f p s c P L H l t h hC ht ha hδ
  let B : Hy ℝ := cropFreq N t.beta
  have hd : Ev (d ∈ (Calendar.one l d).K) := .of_forall (mem_singleton _)
  have hB : SlotCut Tape.δ B := hδ ▸ ht.crop_cut
  have hs := h.staged (roll h.proxy.valid)
  filter_upwards [splice hC hd hB h hs] with ω hw
  let X : Hy (Y → Tensor) := fun y => reel L H N c P p s ω (crop B y)
  have good {y : Hy Y} (hy : BudgetY (Calendar.one l d) t d bottomLevel y) :
      Spread t.ag t.δ d B (crop B y) (X y) (nightMask H) (centerMask L H) (dayMask L) := by
    rw [ha, hδ]
    have hm := ht.in_batch hy
    rw [hδ] at hm
    have hg := YSpaceAPI.batch_allowed hC Tape.goodAg Tape.goodDelta hd hm
    exact hw _ hm ⟨hg.launch, hg.slot, .of_forall (crop_stop _ _)⟩
  exact ⟨X, ⟨h.polynomial ω B, h.format.mono (fun g _ _ => g.quiet N c P p s ω _),
    fun hy => (good hy).fade, fun hy => (good hy).deliver⟩,
    hs.mono fun g _ _ => g.report ω t⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Cone.Shell.Camera.photo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Camera
