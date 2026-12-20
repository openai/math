module

public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI
public import OAI.NumberTheory.BSD.C07.Payload.BoardMask
public import OAI.NumberTheory.BSD.C07.Payload.Rates
import OAI.NumberTheory.BSD.C04.Packet.Slot

/-!
# Length formulas on a board, with masks, at positive diagonal widths

We connect the board length formulas (box laws) to the rate functions,
including for simultaneous and total cones with many pairs along axes.

* Full cones: by BoardAPI; width-dependent formulas are separately affine
  per Rates. These results are independent of masks.
* Mask lengths: the dual range of the mask projector is panel stable and
  band stable. On subboxes its length is the prescribed masked mass times
  the width factor, so we also identify the box measure. Thus the formulas
  also hold on mask images with the projected masked measure (in place
  of volume).

This file depends on Board itself and BoardAPI, not on any coupled-module
or marker-action constructions above it.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits.EC (Geo)
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual MeasureTheory
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD
open C07

variable [_root_.OAI.NumberTheory.BSD.RFClosed]
variable {S : ArithSys} {E : Geo} {G : PhaseGroup}
variable {κ η : Type} [Finite κ] [Finite η]
variable {m : PktMode} {d K : ℝ}

namespace PacketSys

variable (X : PacketSys S E κ) (B : Box) (w : ℝ)
variable {a : κ → ℚ} {c : η → ℚ}

theorem span_board (ha : ∀ i, 0 < a i) (i : κ) (c : η → ℚ) :
    (X.board B w (.diag a) c).span (.axis i) = a i := by
  classical
  change ((Herm.span (.diag a) _ : ℚ) : ℝ) = _
  rw [Herm.span, Herm.inv_diag (fun i => (ha i).ne'), Col.vec_axis,
    Herm.quad_single]
  simp

theorem crit_board (ha : ∀ i, 0 < a i) (i : κ) (j : η) (c : η → ℚ) :
    (X.board B w (.diag a) c).crit (.axis i) j = harm (B.band.lower * a i) (c j) := by
  rw [Board.crit, X.span_board B w ha]

namespace Valid
variable {X} (h : X.Valid m d K)

include h

theorem board_pd {A} (ha : m.PD A) (hc : ∀ j, 0 < c j) : (X.board B w A c).Valid m :=
  ⟨⟨_,_,h⟩, ha, hc⟩

theorem board_diag (ha : ∀ i, 0 < a i) (hc : ∀ j, 0 < c j) :
    (X.board B w (.diag a) c).Valid m :=
  h.board_pd B w (m.pd (Herm.isDiag_diag _) (Herm.pd_diag_iff.mpr ha)) hc

theorem rho_widthProd (ha : ∀ i, 0 < a i) :
    (X.R (.diag a)).rho = d * widthProd a := by
  rw [h.rho, (m.width_diag a).delta, (Herm.pd_diag_iff.mpr ha).delta, cast_det_diag]

end Valid
end PacketSys

variable [BoardAPI]

namespace C07.Board.Masked

variable {T : Board S E κ η} {M : Masks (T.X.R T.a) G}
variable (hm : T.Masked M) (ht : T.Valid m)
include hm ht

theorem bandStable_maskProj (s : Set (Z G)) :
    BandStable T.B T.slot (T.maskProj M s).drange := by
  intro l r hlr
  have he b : (T.maskProj M s).drange ⊓ T.slot b = (T.maskProj M s).dmap (T.slot b) :=
    (inf_comm ..).trans ((hm.stable_slot s b).dmap_eq_inf (T.maskProj_sq ..)).symm
  rw [he, he, ← Hom.dmap_sup, (hlr.isCompl ht.box_generic).sup_eq_top,
    Hom.dmap_top]

theorem vStable_maskProj {u} (hu : m.Column u) (s : Set (Z G)) :
    (ht.vLocal hu).panel.Stable (T.maskProj M s).drange :=
  Panel.Intertwine.stable_drange
    (Q := (ht.vLocal hu).panel) ⟨rfl, fun _ _ =>
      Hom.stable_ofDual_iff.mp (hm.stable_v ..)⟩

omit hm in
theorem hStable_maskProj (j) (s : Set (Z G)) :
    (ht.hLocal j).panel.Stable (T.maskProj M s).drange :=
  Panel.Intertwine.stable_drange
    (Q := (ht.hLocal j).panel) ⟨rfl, fun _ _ =>
      Hom.stable_ofDual_iff.mp (T.maskProj_stable_h ..)⟩

theorem stable_maskProj {u} (hu : m.Column u) (j) (s : Set (Z G)) :
    (ht.vLocal hu).panel.Stable (T.maskProj M s).drange ∧
    (ht.hLocal j).panel.Stable (T.maskProj M s).drange :=
  ⟨hm.vStable_maskProj ht hu s, hStable_maskProj ht j s⟩

variable {s : Set (Z G)}

theorem boxMass_maskProj (hs : MeasurableSet s) :
    boxMass T.B T.slot (T.maskProj M s).drange =
      ENNReal.ofReal ((T.X.R T.a).rho * T.horiz.rank) • M.law.maskedBase T.B s := by
  apply M.law.boxMass_mask T.B hs (mul_nonneg (T.X.R T.a).rho_nonneg T.horiz.rank_nonneg)
  intro b hb
  rw [inf_comm, ← (show (T.res hb).fiber.drange = T.slot b from
      ht.res_drange (S.A.genPoint_good _) hb),
    Hom.len_drange_inf_proj (f := (T.res hb).fiber) (T.maskProj_sq M s)
      (ht.res (S.A.genPoint_good _) hb).surj (hm.res_maskProj hb s)]
  exact (T.sub b).maskProj_rk_of_base M hm.base hs

/-- Length law on a phase mask, for use before specializing the width. -/
theorem len_maskProj {U : T.obj.DCut} {f P}
    (hs : MeasurableSet s) (hl : ConeLen T.B T.slot U f P)
    (hp : P (T.maskProj M s).drange) :
    len (U ⊓ (T.maskProj M s).drange) =
      (T.X.R T.a).rho * T.horiz.rank * ∫ p, f p ∂(M.law.maskedBase T.B s) := by
  rw [hl.len_inf (hm.bandStable_maskProj ht s) hp, hm.boxMass_maskProj ht hs,
    integral_smul_measure, ENNReal.toReal_ofReal
      (mul_nonneg (T.X.R T.a).rho_nonneg T.horiz.rank_nonneg), smul_eq_mul]

end C07.Board.Masked

namespace PacketSys

variable {X : PacketSys S E κ} {B : Box} {w : ℝ}
variable {a : κ → ℚ} {c : η → ℚ}

local notation "T" => X.board B w (Herm.diag a) c

/-- Length formula at positive diagonal widths. -/
structure RateLaw (d : ℝ) (U : (T).obj.DCut) (f : ℝ × ℝ → ℝ) : Prop where
  length : len U = d * (widthProd a * widthProd c * ∫ p, f p ∂B.vol)
  mask {G : PhaseGroup} {M : Masks (X.R (.diag a)) G}
    (hm : (T).Masked M) {s} (hs : MeasurableSet s) :
    len (U ⊓ ((T).maskProj M s).drange) =
      d * (widthProd a * widthProd c * ∫ p, f p ∂(M.law.maskedBase B s))

namespace Valid

variable (h : X.Valid m d K) (B w)
variable (ha : ∀ i, 0 < a i) (hc : ∀ j, 0 < c j)

include h ha hc

theorem rank_board :
    (T).obj.rank = d * (widthProd a * widthProd c) * B.m := by
  let := Fintype.ofFinite η
  rw [(T).rank h.toBase hc, widthProd_eq c]
  change d * (m.delta (.diag a) : ℝ) * B.m * (∏ j, (c j : ℝ)) = _
  rw [(m.width_diag a).delta, (Herm.pd_diag_iff.mpr ha).delta, cast_det_diag,
    mul_right_comm _ B.m, mul_assoc d]

theorem board_factor :
    ((T).X.R (T).a).rho * (T).horiz.rank = d * (widthProd a * widthProd c) := by
  let := Fintype.ofFinite η
  change (X.R (.diag a)).rho * (horizObj S.coord c).rank = _
  rw [h.rho_widthProd ha, rank_horizObj S hc, widthProd_eq c, mul_assoc]

theorem board_maskProj_rk {M : Masks (X.R (.diag a)) G} (hm : (T).Masked M)
    {s} (hs : MeasurableSet s) :
    ((T).maskProj M s).rk =
      d * (widthProd a * widthProd c) * (M.law.project (B.profile G)).real s := by
  rw [(T).maskProj_rk_of_base _ hm.base hs, h.board_factor B w ha hc]

theorem rate_of_coneLen {U : (T).obj.DCut} {f P}
    (hl : ConeLen B (T).slot U f P)
    (hp : ∀ {G : PhaseGroup} {M : Masks (X.R (.diag a)) G},
      (T).Masked M → ∀ s, P ((T).maskProj M s).drange) :
    RateLaw d U f where
  length := by
    rw [hl.len, DCut.total_dcut]
    change (T).obj.rank / _ * _ = _
    rw [h.rank_board B w ha hc, mul_div_cancel_right₀ _ B.m_pos.ne', mul_assoc]
  mask hm _ hs := by
    rw [hm.len_maskProj (h.board_diag B w ha hc) hs hl (hp hm _),
      h.board_factor B w ha hc, mul_assoc]

theorem rate_diag (i : κ) (j : η) (τ : Dyad)
    {l e : ℝ} (hl : B.band.upper ≤ l)
    (he : e ≤ harm (B.band.lower * a i) (c j)) :
    RateLaw d ((T).diag (.axis i) j τ l e) (diagFrac (a i) (c j) l e) := by
  have ht := h.board_diag B w ha hc
  rw [← X.span_board B w ha i c]
  exact h.rate_of_coneLen B w ha hc
    (ht.diag_len_generic (m.column_axis i) j τ hl
      (by rw [crit_board _ _ _ ha]; exact he))
    (fun hm s => hm.stable_maskProj ht (m.column_axis i) j s)

variable {ι : Type} [Fintype ι] {i : ι → κ} {j : ι → η}

theorem rate_cone (hi : Function.Injective i) (hj : Function.Injective j)
    (τ : ι → Dyad) {l e : ℝ} (hl : B.band.upper ≤ l)
    (he : ∀ k, e ≤ harm (B.band.lower * a (i k)) (c (j k))) :
    RateLaw d ((T).cone (fun k => .axis (i k)) j τ l e)
      (coneFrac (fun k => a (i k)) (fun k => c (j k)) l e) := by
  have ht := h.board_diag B w ha hc
  have hi' : m.Frame (T).a (fun k => .axis (i k)) :=
    .axes m (Herm.isDiag_diag _) ht.pd.pd ⟨i, hi⟩
  simp_rw [← X.span_board B w ha _ c]
  exact h.rate_of_coneLen B w ha hc
    (ht.cone_len_generic hi' hj τ hl
      (fun k => by rw [crit_board _ _ _ ha]; exact he k))
    (fun hm s k => hm.stable_maskProj ht (hi'.column k) (j k) s)

theorem rate_diags (hi : Function.Injective i) (hj : Function.Injective j)
    (τ : ι → Dyad) {l e : ι → ℝ} (hl : ∀ k, B.band.upper ≤ l k)
    (he : ∀ k, e k ≤ harm (B.band.lower * a (i k)) (c (j k))) :
    RateLaw d ((T).diags (fun k => .axis (i k)) j τ l e)
      (fun p => ∏ k, diagFrac (a (i k)) (c (j k)) (l k) (e k) p) := by
  have ht := h.board_diag B w ha hc
  have hi' : m.Frame (T).a (fun k => .axis (i k)) :=
    .axes m (Herm.isDiag_diag _) ht.pd.pd ⟨i, hi⟩
  simp_rw [← X.span_board B w ha _ c]
  exact h.rate_of_coneLen B w ha hc
    (ht.diags_len_generic hi' hj τ hl
      (fun k => by rw [crit_board _ _ _ ha]; exact he k))
    (fun hm s k => hm.stable_maskProj ht (hi'.column k) (j k) s)

end Valid
end PacketSys
end OAI.NumberTheory.BSD
