module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Detector
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Clouds

/-!
# Sweeping a wall

Use a detector over the unary cloud of a wall. In residual projection,
if charge exceeds previous thickness by some amount, we get that much
cloud interior (up to span); if charge is covered, we die.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Filter Topology OAI.NumberTheory.HeckeWeil.AR First Jet

variable {s : Study} {x : TI} {l : Wall} {B : Box} {D t : ℝ}

lemma box_of_mass (I : Band) {w : ℝ} (hw : 0 ≤ w) :
    ∃ B : Box, B.band = I ∧ B.mass = w :=
  ⟨⟨I, w / I.ell, div_nonneg hw I.ell_pos.le⟩, rfl,
    div_mul_cancel₀ _ I.ell_pos.ne'⟩

lemma len_at_left {g : ℝ → ℝ} (hg : Continuous g) {b : ℝ} (ht : 0 < t)
    (h : ∀ r, 0 ≤ r → r < t → g r ≤ b) : g t ≤ b := by
  apply le_of_tendsto (hg.continuousWithinAt (s := Set.Iio t))
  filter_upwards [Ioo_mem_nhdsLT ht] with r hr
  exact h r hr.1.le hr.2

namespace Study
variable (s : Study)

abbrev Drops (l : Wall) (k : ℕ) := {P // P ∈ cloud s.E k l}

/-- A batch with one sensor per member of one wall cloud. -/
@[expose] def sweep (I : Band) (l : Wall) (D : ℝ) : Detector s where
  band := I
  ι := s.Drops l
  q _ P := .ray l.1 P
  charge _ _ := D

lemma sweep_valid (I) (hr : Ray s.p.g l.1) (hd : 0 < D) : (s.sweep I l D).Valid where
  test _ P := Query.test_ray hr (cloud_label P.prop)
  pos _ _ := hd
  bound := ⟨D, hd.le, fun _ _ => le_rfl⟩

lemma sweep_bill (w : WI) (l : Wall) :
    ∀ᶠ k in atTop, ∀ P : s.Drops l k, s.bill w k (.ray l.1 P) = w l := by
  filter_upwards [cloud_through (E := s.E) s.p.g w l.1 l.2] with k hk P
  exact hk P P.prop

abbrev Known (i : s.Ω) (l : Wall) :=
  ∀ P : s.Drops l (s.k i), P.val ∈ s.E.rational (s.tape i).K

lemma known (l : Wall) : ∀ᶠ i in s.U, s.Known i l := by
  filter_upwards [s.tall (fun k => (k+1)+(k+1))] with i hi P
  exact s.E.rational_mono hi (s.E.grid_le_packetField _ (cloud_grid P.prop))

/-- Depth requested at each point of a cloud. -/
abbrev layer (i : s.Ω) (t : ℝ) := t / (s.Lk i : ℝ)^2

lemma layer_nonneg (i) (ht : 0 ≤ t) : 0 ≤ s.layer i t :=
  div_nonneg ht (sq_nonneg _)

lemma layer_total (i l t) :
    Fintype.card (s.Drops l (s.k i)) * s.layer i t = t := by
  rw [layer, Fintype.card_coe (cloud ..), cloud_card, Nat.cast_pow]
  exact mul_div_cancel₀ _ (pow_pos (s.Lpos i) 2).ne'

end Study

namespace Hatch
variable (h : Hatch s x)

/-- Full colors, join across one cloud tested on one axis. -/
@[expose] def sheet (i : s.Ω) (B : Box) (l : Wall) (j : s.Ax) (t : ℝ) :
    (h.page i).L (s.p.w x) :=
  ⨆ P : s.Drops l (s.k i),
    (h.page i).front (s.p.w x) B Set.univ j (fun _ => P) (s.layer i t)

@[expose] def veil (B : Box) (l : Wall) (j : s.Ax) (t : ℝ) : h.Y.L :=
  h.Y.cone.lim (fun i => h.sheet i B l j t)

lemma layer_le (i l) {j} (ht : t ≤ h.r.a j) :
    Fintype.card (s.Drops l (s.k i)) * s.layer i t ≤ (h.page i).span j := by
  rw [s.layer_total, h.span]; exact ht

variable [GeometryAPI]

lemma sheet_le (hw : B.mass ≤ s.p.w x) {i} (hi : s.Known i l) (j t) :
    h.sheet i B l j t ≤ (h.page i).packet (s.p.w x) B Set.univ :=
  iSup_le fun P =>
    (h.valid i).geo.event_le_packet hw _ (fun _ _ => hi P) (lower_axisTest _ _)

lemma veil_mono (hw : B.mass ≤ s.p.w x) (l j) :
    Monotone (h.veil B l j) := by
  intro u v huv
  apply h.Y.cone.mono
  filter_upwards [s.known l] with i hi
  refine iSup_mono fun P => ?_
  exact (h.valid i).geo.event_le hw _ (fun _ _ => hi P)
    (lower_axisTest _ _) (lower_axisTest _ _)
    (monotone_axisTest j (div_le_div_of_nonneg_right huv (sq_nonneg _)))

lemma len_veil (hw : B.mass ≤ s.p.w x) (l j) (ht : 0 ≤ t) (ha : t ≤ h.r.a j) :
    len (h.veil B l j t) = s.p.ρ x * B.mass * (t / h.r.a j) := by
  apply tendsto_nhds_unique (h.Y.cone.tendsto_len' _)
  apply tendsto_const_nhds.congr'
  filter_upwards [s.known l] with i hi
  rw [sheet, (h.valid i).geo.len_join_front hw _ j (fun P _ => hi P)
    (fun _ _ => Subtype.val_injective) (s.layer_nonneg i ht) (h.layer_le i l ha),
    s.layer_total, h.span, Page.scale_univ, h.rho]

lemma sheet_eq_pure (hw : B.mass ≤ s.p.w x) {i} (hi : s.Known i l) (j t) :
    h.sheet i B l j t = ⨆ P : s.Drops l (s.k i),
      (Mask.single j P.val).pure (h.page i) (s.p.w x) B Set.univ (s.layer i t) := by
  apply iSup_congr
  intro P
  rw [Mask.pure, Mask.coef_single, (h.valid i).geo.pureCut_single hw _
    (named_const (Mask.all_single (s.E.rational _).zero_mem (hi P) j)), Mask.label_single_self]

private lemma veil_le (hw : B.mass ≤ s.p.w x) {j} {y : h.Y.L}
    (ht : 0 < t) (ha : t ≤ h.r.a j)
    (hy : ∀ u, u < t → h.veil B l j u ≤ y) :
    h.veil B l j t ≤ y := by
  apply inf_eq_left.mp (eq_of_len_eq inf_le_left (le_antisymm (len_mono inf_le_left) ?_))
  calc
    len (h.veil B l j t) = _ := h.len_veil hw l j ht.le ha
    _ ≤ _ := by
      apply len_at_left
        (continuous_const.mul (continuous_id.div_const (h.r.a j))) ht
      intro r hr hrt
      simpa only [Pi.mul_apply, id_eq, h.len_veil hw l j hr (hrt.le.trans ha)] using
        len_mono (le_inf (h.veil_mono hw l j hrt.le) (hy r hrt))

variable [ProjectionAPI]

lemma sweep_kill (I) (hr : Ray s.p.g l.1) (hd : 0 < D) (hx : D ≤ x.1 l) :
    (s.sweep I l D).cut ≤ h.p.ker := by
  apply (s.sweep_valid I hr hd).kill h
  exact (s.sweep_bill x.1 l).mono fun _ he P => hx.trans (he P).ge

lemma sweep_fill (hw : B.mass ≤ s.p.w x) (hr : Ray s.p.g l.1) (hd : 0 < D)
    {j} (hj : h.r.row j = l.1)
    (ht : 0 < t) (ha : t ≤ h.r.a j) (hx : (x.1 l : ℝ) + t ≤ D) :
    h.veil B l j t ≤ h.p.map (s.sweep B.band l D).cut := by
  apply h.veil_le hw ht ha
  intro u hu
  refine le_trans ?_ ((s.sweep_valid B.band hr hd).fill h
    (fun _ P => Mask.single j P.val) (fun _ _ => .inl ⟨j, hj, rfl⟩)
    ((s.sweep_bill x.1 l).mono fun _ he P => (add_le_add (he P).le le_rfl).trans hx)
    hw rfl hu)
  exact (h.Y.cone.congr ((s.known l).mono fun _ hi => h.sheet_eq_pure hw hi j u)).le

lemma sweep_gain (I) (hr : Ray s.p.g l.1) (hd : 0 < D)
    {j} (hj : h.r.row j = l.1)
    (ht : 0 < t) (ha : t ≤ h.r.a j) (hx : (x.1 l : ℝ) + t ≤ D) :
    s.p.ρ x * s.p.w x * (t / h.r.a j) ≤ len (h.p.map (s.sweep I l D).cut) := by
  obtain ⟨B, rfl, hw⟩ := box_of_mass I h.live.pos.le
  have e := len_mono (h.sweep_fill hw.le hr hd hj ht ha hx)
  rwa [h.len_veil hw.le l j ht.le ha, hw] at e

end Hatch
end OAI.NumberTheory.BSD.RADCOM.C04.Raster
