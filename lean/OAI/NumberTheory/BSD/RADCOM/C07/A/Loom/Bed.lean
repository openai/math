module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Warp
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.RFDefs
import OAI.NumberTheory.BSD.RADCOM.C07.E.Bin
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.PeriodGeneric
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sheet
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.MonoScale

/-!
# Grid from a restriction family

Vertical box grid at any root and tape width. Also vertical thread
assuming restriction-compatible fans.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open Cones Arr

variable {W : Coh} [W.Here] {Ps : GoodSet} (R : W.C.RF) {Λ : Type*}

def loomBed (B : Box) (w : ℝ) : LoomBed W where
  B := B
  ρ := R.ρ
  obj := R.S B w
  cut A := (W.η.arr (R.res B A w)).ker

def warp (σ : Box → ℝ → Λ → ℝ → W.G.Cut) (B : Box) (w : ℝ) : Warp W Λ where
  toLoomBed := R.loomBed B w
  vert := σ B w

namespace PeriodRF
variable {R} (h : R.PeriodRF Ps) (s : CombStage W Ps) {B A : Box} (w : ℝ)
include h

theorem stage_epi_res (ha : A ≤ B) : (s.F.arr (R.res B A w)).Epi := by
  cases s with
  | gen => exact h.epi_eta_res ha w
  | loc p d hp hd => exact h.localEpi_res hp ha w d hd

theorem stage_iso_jointRes {ι : Type} [Finite ι] {D : ι → Box} (sp : B.Split D) :
    (s.F.arr (R.jointRes B D w)).Iso := by
  cases s with
  | gen => exact h.iso_jointRes sp w
  | loc p d hp hd => exact h.localIso_jointRes hp sp w d hd

theorem loomBed_host (B A : Box) :
    W.Host (R.S B w) ((R.loomBed B w).cut A) :=
  ⟨h.bundle_S B w, by
    have t := W.η.arr_on (h.valid.res B A w)
    rw [← t.src]
    exact ker_le_full _⟩

theorem loomBed_box (ha : A ≤ B) :
    ((R.loomBed B w).grid s).box A = (s.F.arr (R.res B A w)).ker :=
  s.sp_ker (h.bundle_S B w) (h.bundle_S A w) (h.valid.res B A w)
    (h.stage_epi_res s w ha)

theorem loomBed_box_le (B A : Box) :
    ((R.loomBed B w).grid s).box A ≤ s.hi (R.S B w) :=
  s.sp_le (h.loomBed_host w B A)

theorem loomBed_comap_box (ha : A ≤ B) {D : Box} (hd : D ≤ A) :
    (s.F.arr (R.res B A w)).comap (((R.loomBed A w).grid s).box D) =
      ((R.loomBed B w).grid s).box D := by
  rw [h.loomBed_box s w hd, h.loomBed_box s w (hd.trans ha),
    ← h.res_comp ha hd, s.F.arr_compT, ker_comp]
  · exact (s.F.arr_on (h.valid.res ..)).tgt.trans (s.F.arr_on (h.valid.res ..)).src.symm
  · exact (h.valid.res ..).tgt.trans (h.valid.res ..).src.symm

theorem loomBed_split_root {L M : Box} (sp : B.Bin L M) :
    ((R.loomBed B w).grid s).box L ⊓ ((R.loomBed B w).grid s).box M = ⊥ := by
  apply le_bot_iff.mp
  rw [← (h.stage_iso_jointRes s w sp.split).mono.ker,
    h.valid.ker_arr_jointRes_iff]
  refine ⟨inf_le_left.trans (h.loomBed_box_le ..), ?_⟩
  rw [h.loomBed_box s w sp.left,h.loomBed_box s w sp.right]
  rintro (_|_)
  · exact inf_le_left
  · exact inf_le_right

theorem loomBed_split_inf {L M : Box} (ha : A ≤ B) (sp : A.Bin L M) :
    ((R.loomBed B w).grid s).box L ⊓ ((R.loomBed B w).grid s).box M =
      ((R.loomBed B w).grid s).box A := by
  rw [← h.loomBed_comap_box s w ha sp.left, ← h.loomBed_comap_box s w ha sp.right,
    ← comap_inf, h.loomBed_split_root s w sp, h.loomBed_box s w ha]
  rfl

theorem loomBed_mass (ha : A ≤ B) :
    s.q (s.hi (R.S B w)) - s.q (((R.loomBed B w).grid s).box A) =
      (s.d * R.ρ) * A.mass := by
  have t := s.F.arr_on (h.valid.res B A w)
  rw [h.loomBed_box s w ha, ker, CombStage.q_comap _ t.src, s.q.zero, sub_zero,
    bot_sup_eq, (h.stage_epi_res s w ha).im, t.tgt,
    s.q_hi (h.bundle_S A w), h.rank_S, mul_assoc]

variable [W.TorComplete]

theorem loomBed_basic (B : Box) : ((R.loomBed B w).grid s).Basic B where
  bound _ _ := ⟨bot_le,h.loomBed_box_le ..⟩
  root := by rw [h.loomBed_box s w le_rfl, h.res_self, s.F.arr_idT, Ob.ker_id]; rfl
  zero A ha eq := by
    apply (s.rank (R.S B w)).eq_of_le ⟨bot_le,h.loomBed_box_le ..⟩ ⟨bot_le,le_rfl⟩
      (h.loomBed_box_le ..)
    rw [← sub_nonpos, h.loomBed_mass s w ha, Box.mass, eq]
    simp
  anti D A hd ha := by
    rw [← h.loomBed_comap_box s w ha hd, h.loomBed_box s w ha]
    exact ker_le_comap ..
  split_inf _ _ _ := h.loomBed_split_inf s w
  split_sup A L M ha sp := by
    let g := (R.loomBed B w).grid s
    have le := sup_le (h.loomBed_box_le s w B L) (h.loomBed_box_le s w B M)
    apply (s.rank (R.S B w)).eq_of_le ⟨bot_le,le⟩ ⟨bot_le,le_rfl⟩ le
    have val := s.q.val (g.box L) (g.box M)
    dsimp [g] at val
    rw [h.loomBed_split_inf s w ha sp] at val
    have m := h.loomBed_mass s w ha
    rw [sp.mass] at m
    linarith only [m, val, h.loomBed_mass s w (sp.left.trans ha),
      h.loomBed_mass s w (sp.right.trans ha)]

theorem loomBed_good (B : Box) : (R.loomBed B w).Good Ps where
  bundle := h.bundle_S B w
  host := h.loomBed_host w B
  basic s := h.loomBed_basic s w B
  uniform s := ⟨mul_nonneg s.d_nonneg R.ρ_nonneg, fun _ => h.loomBed_mass s w⟩

end PeriodRF

structure Threaded (Ps : GoodSet) (a : ℝ) (σ : Box → ℝ → Λ → ℝ → W.G.Cut) : Prop where
  rf : R.PeriodRF Ps
  fan (s : CombStage W Ps) (B w) :
    IsFan ⊥ (s.hi (R.S B w)) a (fun g t => s.sp (R.S B w) (σ B w g t))
  map_res (B A : Box) (w g t) : (W.η.arr (R.res B A w)).map (σ B w g t) ≤ σ A w g t

namespace Threaded
variable {R} {a : ℝ} {σ : Box → ℝ → Λ → ℝ → W.G.Cut} (h : R.Threaded Ps a σ)
include h

theorem generic (B w) : IsFan ⊥ (W.η.ob (R.S B w)).full a (σ B w) :=
  h.fan .gen B w

theorem stable (B A w) :
    FanStable ⊥ (W.η.ob (R.S B w)).full a (σ B w) ((R.loomBed B w).cut A) :=
  (FanMap.mk (W.η.arr_on (h.rf.valid.res B A w)) (h.generic B w)
    (h.generic A w) (h.map_res B A w)).ker_stable

theorem good [W.TorComplete] [Infinite Λ] (B w) :
    (R.warp σ B w).Good Ps a where
  toGood := h.rf.loomBed_good w B
  fan s := h.fan s B w
  stable s A _ := (s.monoScale (h.rf.bundle_S B w)).fanStable
    (.ofLen bot_le) (s.rank _).toIsStrictOn (h.generic B w)
    (h.fan s B w) (fun _ _ => rfl) (h.stable B A w)

end Threaded
end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
