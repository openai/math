module

public import OAI.NumberTheory.BSD.C07.Payload.Kit
public import OAI.NumberTheory.BSD.C04.Packet.Shortening
public import OAI.NumberTheory.BSD.C07.Pair.Plus.AxisStep
public import OAI.NumberTheory.BSD.Prob.Label.Proj
import OAI.NumberTheory.BSD.C07.Payload.BoardMask
import OAI.NumberTheory.BSD.C04.Packet.Slot

/-!
# The common layer law

Before classifying the layer law (or even requiring alignment or
calibration), we show it is independent of the choice of positive
diagonal width. We use packet shortening on a wall.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual MeasureTheory
open scoped HeckeWeil.AR.DualLen

variable {G : PhaseGroup}

theorem LayerLaw.ext_project_box_le {L L' : LayerLaw G}
    (h : ∀ (B : Box) {s}, MeasurableSet s →
      (L.project (B.profile G)).real s ≤ (L'.project (B.profile G)).real s) :
    L = L' := by
  refine ext_project_box fun B =>
    Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.mpr fun s hs =>
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (h B hs)) ?_
  rw [project_univ, project_univ, Box.subgraph_profile, measure_region, measure_region]

namespace C07

variable {κ : Type} [Finite κ]

/-- For equality at positive widths, enough to check single increasing steps. -/
theorem AxisStep.constant_positive {α : Sort*} (f : (κ → ℚ) → α)
    (h : ∀ {i a c}, AxisStep i a c → (∀ k, 0 < a k) → (∀ k, 0 < c k) →
      a i ≤ c i → f a = f c)
    {a c} (ha : ∀ k, 0 < a k) (hc : ∀ k, 0 < c k) : f a = f c := by
  classical
  cases nonempty_fintype κ
  let x (s : Finset κ) k := if k ∈ s then c k else a k
  have hx s k : 0 < x s k := by unfold x; split; exact hc k; exact ha k
  suffices ∀ s, f a = f (x s) by simpa [x] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [x]
  | @insert i s _ ih =>
    apply ih.trans
    have hs : AxisStep i (x s) (x (insert i s)) := fun k hk => by simp [x, hk]
    exact (le_total ..).elim (h hs (hx _) (hx _)) (fun hi => (h hs.symm (hx _) (hx _) hi).symm)

theorem AxisStep.herm_diag {a c : κ → ℚ} {i} (h : AxisStep i a c) :
    Herm.diag c - Herm.diag a = (c i - a i) • (Col.axis i).sq ℚ := by
  classical
  cases nonempty_fintype κ
  rw [← Herm.diag_sub, h.sub, Herm.diag_eq_sum,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, Col.sq, Col.vec_axis]
  · exact fun k _ hk => by simp [hk]

theorem AxisStep.exists_wall {a c : κ → ℚ} {i} (h : AxisStep i a c) (hi : a i ≤ c i)
    (m : PktMode) :
    ∃ p : WallPos κ ℚ, m.Active p ∧ Herm.diag a + WallPos.weight p = Herm.diag c := by
  refine ⟨WallPos.single ((Col.axis i).wall 0) ⟨_, sub_nonneg.mpr hi⟩,
    (m.active_single ..).mpr (.inl ((m.ray_wall 0).mpr (m.ray_axis i))), ?_⟩
  rw [← eq_sub_iff_add_eq', h.herm_diag, WallPos.weight_single, Wall.sq_wall]

end C07

theorem Panel.len_proj_dmap {C : Stage} [C.Full] {X : C.Obj}
    {α : Type*} [Infinite α] (P : Panel X.DCut α)
    {f : X ⟶ₒ X} (hf : f * f = f)
    (h : ∀ g d, f.Stable (ofDual (P.pkt g d))) (g d) :
    len (f.dmap (P.pkt g d)) = f.rk * min 1 (max d 0 / P.width) := by
  have hs : P.Stable f.drange :=
    Panel.Intertwine.stable_drange (Q := P) ⟨rfl, fun _ _ =>
      Hom.stable_ofDual_iff.mp (h ..)⟩
  rw [(h g d).dmap_eq_inf hf, inf_comm, ← Hom.len_drange_eq_rk]
  exact hs.len_inf_pkt g d

namespace C07.Kit.Valid

variable [RFClosed] {S : ArithSys} {E : RankCircuits.EC.Geo} {κ : Type} [Finite κ]
    {D : Kit S E G κ} {K} (h : D.Valid K)

include h

variable {a c : κ → ℚ}

theorem mask_rk (ha : ∀ k, 0 < a k) (B w) {s} (hs : MeasurableSet s) :
    (((D.mask (.diag a)).label B w).proj s).rk =
      widthProd a * ((D.mask (.diag a)).law.project (B.profile G)).real s := by
  rw [Label.proj, Cell.rk_proj, ← h.rho_diag ha]
  exact (h.mask _).len_part B w s hs

theorem len_mask_packet (ha : ∀ k, 0 < a k) (B w) {s} (hs : MeasurableSet s)
    (i : κ) (g) {d : ℝ} (hd : 0 ≤ d) (hle : d ≤ a i) :
    len ((((D.mask (.diag a)).label B w).proj s).dmap
      (D.pkt.Y (.diag a) B w (.axis i) g d)) =
      widthMinor a i * d * ((D.mask (.diag a)).law.project (B.profile G)).real s := by
  have pd := PktMode.axial.pd (Herm.isDiag_diag _) (Herm.pd_diag_iff.mpr ha)
  have p := h.pkt.law pd (PktMode.axial.column_axis i) B w
  refine (p.panel.len_proj_dmap (f := ((D.mask (.diag a)).label B w).proj s)
    (Cell.proj_sq _) (fun _ _ => Cell.preserves_iff_stable.mp (h.mask_pkt _ _ _ _ _ _ s))
    g d).trans ?_
  have he : p.panel.width = a i := by
    classical
    change ((Herm.span (.diag a) _ : ℚ) : ℝ) = _
    rw [Herm.span, Herm.inv_diag (fun j => (ha j).ne'), Col.vec_axis,
      Herm.quad_single]
    simp
  have hi : 0 < (a i : ℝ) := Rat.cast_pos.mpr (ha i)
  rw [h.mask_rk ha B w hs, he, max_eq_left hd, min_eq_right ((div_le_one hi).mpr hle),
    ← widthMinor_mul _ i, mul_right_comm _ _ (_ / _), mul_assoc _ (a i : ℝ),
    mul_div_cancel₀ _ hi.ne']

variable [PacketSys.Shortening]

/-- The law is common across positive diagonal widths. -/
theorem law_diag (ha : ∀ k, 0 < a k) : (D.mask (.diag a)).law = D.law := by
  rw [Kit.law, ← Herm.diag_one]
  refine AxisStep.constant_positive (fun b => (D.mask (.diag b)).law) ?_ ha
    (fun _ => zero_lt_one)
  intro i a c hstep ha hc hi
  obtain ⟨p, hp, he⟩ := hstep.exists_wall hi .axial
  apply LayerLaw.ext_project_box_le
  intro B s hs
  have dpos : 0 < (a i : ℝ) := Rat.cast_pos.mpr (ha i)
  apply le_of_mul_le_mul_left _
    (mul_pos (widthMinor_pos (i := i) (fun j _ => ha j)) dpos)
  rw [← h.len_mask_packet ha B 0 hs i 0 dpos.le le_rfl,
    widthMinor_congr hstep,
    ← h.len_mask_packet hc B 0 hs i 0 dpos.le (Rat.cast_le.mpr hi),
    ← h.pkt.short.dmap_wall p hp he,
    ← Hom.comp_dmap, (h.mask_wall p _ _ B 0).square s, Hom.comp_dmap]
  exact Hom.len_dmap_le _ _

theorem law_eq {A} (ha : (D.pkt.R A).rho ≠ 0) : (D.mask A).law = D.law :=
  h.all_of_diag (p := fun W => (D.pkt.R W).rho ≠ 0 → (D.mask W).law = D.law)
    (fun _ hb _ => h.law_diag hb) (fun _ hz hn => (hn hz).elim) A ha

end C07.Kit.Valid
end OAI.NumberTheory.BSD
