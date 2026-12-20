module
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.RawLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.Pressure.Slice
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Rank

/-!
# Raw tapes: rank and two-prime estimates

At width `w+b` the tape upper endpoint is a section with
rank ρ times the capacity of the input upper endpoint.
This already suffices to estimate the two-prime defect
using the put `Renew.hiLaw` of that endpoint.
-/

public section

set_option linter.unusedSectionVars false

noncomputable section
open OAI.NumberTheory.BSD.RADCOM Sheet OAI.NumberTheory.HeckeWeil.AR Coh Renew PhaseRF

namespace OAI.NumberTheory.BSD.RADCOM

variable {W : Coh}

namespace Renew

/-- Slope law on the upper endpoint. -/
@[expose] def hiLaw (s : W.C.Slice) :=
  W.slope (W.pre s.host (W.η.slice s).hi)

@[expose] def loLaw (s : W.C.Slice) :=
  W.slope (W.pre s.host (W.η.slice s).lo)

end Renew

namespace Coh.Sat
variable [W.Metric] {s : W.C.Slice} (hs : W.Sat s)

private theorem cap_put {A X} (hx : W.Reg A X) (v : ℝ) :
    W.cap A X v = W.deg A X + v * len X + (W.slope (W.pre A X)).put (-v) := by
  rw [hx.cap_eq, hx.bundle_pre.slope_put, hx.d_pre, hx.r_pre]; ring

include hs

theorem put_hiLaw_le (v : ℝ) :
    (hiLaw s).put v ≤ (loLaw s).put v + (W.slope s.obj).put v := by
  rw [hiLaw,loLaw,hs.reg_hi.slope_pre,hs.reg_lo.slope_pre,hs.slope_eq]
  exact hs.reg_lo.leftSeg.put_subadd hs.segment v

theorem cap_hi (v : ℝ) : W.cap s.host (W.η.slice s).hi v = W.deg s.host (W.η.slice s).hi +
    v * len (W.η.slice s).hi + (hiLaw s).put (-v) := cap_put hs.reg_hi _

theorem cap_lo (v : ℝ) : W.cap s.host (W.η.slice s).lo v = W.deg s.host (W.η.slice s).lo +
    v * len (W.η.slice s).lo + (loLaw s).put (-v) := cap_put hs.reg_lo _

end Coh.Sat

section
variable {X : W.C.Radial} {S : GoodSet} {p q : Nat.Primes} {b u v : ℝ}

private theorem etaCopair {f g : W.C.Arr} (e : f.tgt = g.tgt) :
    (W.η.arr (f.copair g)).im = (W.η.arr f).im ⊔ (W.η.arr g).im := by
  rw [← W.η.cut_imT, Arr.im_copair e, W.η.cut_sup, W.η.cut_imT, W.η.cut_imT]

variable (h : X.IsTape S) (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q)
  (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
include h hp hq hne hb hu hv

local notation "w" => u+v+b
local notation "a" => W.η.arr (X.rad p (u+b) (w))
local notation "e" => W.η.arr (X.rad q (v+b) (w))
local notation "l" => W.η.arr (X.rad q b (u+b))

private theorem incoming_inf :
    (a).im ⊓ (e).im = (a ⊚ l).im := by
  have on := h.valid
  have hmw : 0 ≤ w := by positivity
  have am := h.mono_arr_rad W.η hp (show u+b ≤ w by linarith)
  have em := h.mono_arr_rad W.η hq (show v+b ≤ w by linarith)
  have lm := h.mono_arr_rad W.η hq (show b ≤ u+b by linarith)
  symm
  refine eq_of_len (le_inf (Arr.im_comp_le_im ..) ?_) ?_
  · rwₒ [← W.η.arr_compT, h.rad_comm q p
      (show u+b-b = (w) - (v+b) by ring), W.η.arr_compT]
    exact Arr.im_comp_le_im ..
  · have epi := (h.two hp hq hne (add_nonneg hu hb) hv).epi
    rw [show u+b+v = w by ring] at epi
    have low := (W.η.epi_arrT epi).im
    rwₒ [etaCopair,W.η.tgt_arr,Arr.tgt_copair,(on.rad ..).tgt] at low
    have low' : W.r (X.obj (w)) ≤ len ((a).im ⊔ (e).im) := by
      refine len_mono (low.ge.trans (sup_le_sup_left ?_ _))
      rwₒ [← h.rad_comp q (show v ≤ v+b by linarith) (show v+b ≤ w by linarith),
        W.η.arr_compT]
      exact Arr.im_comp_le_im ..
    have rank (p : Nat.Primes) (i j : ℝ) (hi : 0 ≤ i) :
        (W.η.arr (X.rad p i j)).src.rk = X.mult * i := by
      rw [(W.η.arr_on (on.rad ..)).src, W.rk_eta, h.rank, max_eq_left hi]
    have z := len_val (a).im (e).im
    rw [Arr.len_im, Arr.len_im, am.len_eq, em.len_eq, rank _ _ _ (by positivity),
      rank _ _ _ (by positivity)] at z
    rw [h.rank, max_eq_left hmw] at low'
    rw [Arr.len_im, am.len_comp (by wt), lm.len_eq, rank _ _ _ hb]
    linarith only [z, low']

private theorem incoming_val (Y : ℝ → W.G.Cut)
    (pre : ∀ {p : Nat.Primes}, p ∈ S → ∀ {i j : ℝ}, i ≤ j →
        (W.η.arr (X.rad p i j)).comap (Y j) = Y i) :
    len ((a).map (Y (u+b)) ⊔ (e).map (Y (v+b))) =
      len (Y (u+b)) + len (Y (v+b)) - len (Y b) := by
  have ia : u+b ≤ w := by linarith
  have ie : v+b ≤ w := by linarith
  have il : b ≤ u+b := by linarith
  have am := h.mono_arr_rad W.η hp ia
  have em := h.mono_arr_rad W.η hq ie
  have lm := h.mono_arr_rad W.η hq il
  have mid : (l).tgt = (a).src := by have := h.valid; wt
  rw [← pre hp ia, ← pre hq ie, Arr.map_comap, Arr.map_comap, am.len_comap, em.len_comap,
    ← len_val, inf_inf_inf_comm, inf_idem, incoming_inf h hp hq hne hb hu hv,
    ← (am.comp lm mid).len_comap, Arr.comap_comp mid, pre hp ia, pre hq il]
  ring

end

namespace Sheet.Slice.Over
variable {C : Sheet} {s t : C.Slice} {f g : C.Arr} (h : s.Over t f g)
include h

theorem map_hi_le_pull : f.map s.hi ≤ t.pull g.im := by
  rw [h.im,h.tgt.pull_push',inf_eq_left.mpr h.span.hi]
  exact le_sup_left

variable [C.Length]

private theorem peel {X Y : C.Cut} (hy : Y ≤ t.obj.full) (hle : X ≤ t.pull Y) :
    t.obj.rk - len Y ≤ len t.hi - len X := by
  have le := len_mono hle
  rw [h.tgt.len_pull hy] at le
  rw [h.tgt.rk_obj]
  linarith

theorem target_deficit :
    t.obj.rk - len g.im ≤ len t.hi - len (f.map s.hi) :=
  peel h (h.obj.tgt ▸ g.im_le_full) h.map_hi_le_pull

private theorem sum_deficit {s' : C.Slice} {f' g'} (k : s'.Over t f' g') :
    t.obj.rk - len (g.im ⊔ g'.im) ≤ len t.hi - len (f.map s.hi ⊔ f'.map s'.hi) := by
  refine peel h (sup_le (h.obj.tgt ▸ g.im_le_full) (k.obj.tgt ▸ g'.im_le_full)) ?_
  rw [h.tgt.pull_sup]
  exact sup_le_sup h.map_hi_le_pull k.map_hi_le_pull

end Sheet.Slice.Over

namespace PhaseRF.Ready
variable [EvalTheory] [W.Here] [W.Scaled] [W.TorComplete]
    [InputThm] [KernelTheory] [PrSlotTheory] [C08.SectionTheory] [HatTheory]
    {S : GoodSet} {G : QGroup} {F F' : PhaseRF W S G}
    {R : Rotation (W.evalBase S) G} [R.rotor.Law] [R.rotor.HasTapes]
    (h : F.Ready R) {s : W.C.Slice} (c : Coded R.rotor.action s)
    {p q : Nat.Primes} {b d u v w : ℝ} {B A : Box} {P : Profile G}
include h c

theorem raw_two (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q)
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let X := (F.raw R s b).tape
    let f := W.η.arr ((X.rad p u (u+v)).copair (X.rad q v (u+v)))
    f.tgt.rk - len f.im ≤ F.fam.ρ * (hiLaw s).put (-b) := by
  intro X
  dsimp only
  let w := u+v+b
  let T i := W.η.slice (F.gammaSlice R s i)
  let Y i := (T i).hi
  let Z := (F.fam.right s.host).tape
  have over (p : Nat.Primes) (x : ℝ) :
      (T (x+b)).Over (T w) (W.η.arr (Z.rad p (x+b) w)) (W.η.arr (X.rad p x (u+v))) :=
    (h.rawOver c (.tape ⟨p,x+b,w⟩)).map W.η
  have val := incoming_val (h.rawWeak c).tape hp hq hne hb hu hv Y
    (fun hp _ _ le => h.gammaPreHi c hp le)
  have valid : X.Valid := (h.rawLaws c b).valid.tape
  rw [etaCopair (by wt), W.η.tgt_arr, Arr.tgt_copair, (valid.rad ..).tgt]
  refine ((over p u).sum_deficit (over q v)).trans ?_
  rw [val]
  dsimp only [T,Y,w]
  rw [h.gammaHi c, h.gammaHi c, h.gammaHi c, h.gammaHi c, max_eq_left (by positivity),
    max_eq_left (by positivity), max_eq_left (by positivity), max_eq_left hb,
    ← mul_add, ← mul_sub, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ h.ρ_pos.le
  rw [c.sat.cap_hi,c.sat.cap_hi,c.sat.cap_hi,c.sat.cap_hi]
  linarith only [(hiLaw s).put_monotone (show -(u+v+b) ≤ -(u+b) by linarith),
    (hiLaw s).put_nonneg (-(v+b))]

theorem raw_rank (hw : 0 ≤ w+b) :
    W.r ((F.raw R s b).T w) = F.fam.ρ *
      (W.d s.obj + (w+b)*W.r s.obj + ((hiLaw s).put (-(w+b)) - (loLaw s).put (-(w+b)))) := by
  change W.r (F.gammaSlice R s (w+b)).obj = _
  rw [(h.gammaPlain c _).sat.r_obj,h.gammaHi c,h.gammaLo c,max_eq_left hw,c.sat.cap_hi,
    c.sat.cap_lo,c.sat.d_obj,c.sat.r_obj]
  ring

theorem raw_rank_mono (b) : Monotone fun w => W.r ((F.raw R s b).T w) := by
  intro u v huv
  change W.r (F.gammaSlice R s (u+b)).obj ≤ W.r (F.gammaSlice R s (v+b)).obj
  rw [(h.gammaPlain c _).sat.r_obj,h.gammaHi c,h.gammaLo c,
    (h.gammaPlain c _).sat.r_obj,h.gammaHi c,h.gammaLo c, ← mul_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (c.sat.host.monotone_cap_sub (W.η.slice s).lo_le_hi
    (by gcongr)) h.ρ_pos.le

end PhaseRF.Ready
end OAI.NumberTheory.BSD.RADCOM
