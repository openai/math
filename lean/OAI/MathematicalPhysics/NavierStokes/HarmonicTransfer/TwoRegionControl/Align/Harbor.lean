module
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Align.Device


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

open Set Metric Function

namespace HarmonicTransfer.TwoRegionControl.Align

open Analysis.AsymptoticField
open scoped FastCol Matrix

open Workshop
variable [Scale] [Params] [FarApart] {l : Shore} {x : AsymptoticVector3}

abbrev hole := (e 194.25)⁻¹

lemma flat_bound (hl : l.Good) (hx : x ∈ l.target) : ‖l.flat x‖ ≤ wi 0.9 :=
  (hl.norm_flat x).trans_le (hl.target_norm hx)

/-- Horizontal separation from the amplification workspace. -/
lemma flat_away (hl : l.Good) (hx : x ∈ l.target) :
    hole < ‖l.flat x 0‖ := by
  have e := (norm_le_pi_norm _ 0).trans hx.1
  rw [Pi.sub_apply, ← l.plane_flat, show plane (l.flat x) 0 = l.flat x 0 by simp [plane],
    Pi.single_eq_same] at e
  trop [e, hl.norm_s]

lemma precourse_pier (hl : l.Good) :
    Pier l.target (price 274) l.fromSub (wi 0.82) := by
  have r := hl.regular_fromSub.mono (subset_univ l.target)
  have d := DiscMap.of_cjet (target_basin hl) r fun _ hx =>
    (hl.jet_fromSub hx).mono_set (closedBall_subset_closedBall (by trop []))
  exact ⟨r.ni, fun _ hx _ hv => (d hx (mem_closedBall_zero_iff.mpr hv)).disc,
    fun _ hx => (hl.fromSub_norm hx).le⟩

lemma flat_pier (hl : l.Good) :
    Pier l.target (price 274) l.flat (wi 0.9) :=
  ⟨(hl.regular_flat.mono (subset_univ _)).ni,
    fun _ hx _ hv => by
      simpa only [Shore.fromSub, add_sub_cancel_right] using
        ((precourse_pier hl).tests hx hv).sub (.const toSub),
    fun _ => flat_bound hl⟩

lemma target_pier (hl : l.Good) :
    Pier l.target (price 274) id (wi 0.9) :=
  ⟨.id, tests_id, fun _ => hl.target_norm⟩

omit [FarApart] in
lemma cargo_pier : Here id rad :=
  ⟨.id, tests_id, fun _ => cargo_bound⟩

/-! ### The detour -/

private def detour (l : Shore) (x) (t) := lerp (l.fromSub x) (l.flat x) t

section
omit [FarApart]

private lemma detour_formula (t) :
    detour l x t = l.flat x + (1 - t) • toSub := by
  rw [detour, lerp, Shore.fromSub]
  module

private lemma detour0 (t) : detour l x t 0 = l.flat x 0 := by
  simp [detour_formula, toSub]

private lemma detour2 (t) : detour l x t 2 = l.flat x 2 := by
  simp [detour_formula, toSub]

end

private lemma detour1 (hl : l.Good) (hx : x ∈ l.target) {t} (ht : t ∈ I) :
    |detour l x t 1| ≤ 1.02 * width 0.82 := by
  rw [detour_formula, Pi.add_apply, Pi.smul_apply, toSub, Pi.single_eq_same, smul_eq_mul]
  refine (abs_add_le ..).trans ?_
  have hw : 0 < width 0.82 := cpowN_pos _
  have hx' : |l.flat x 1| ≤ 1 / 50 * width 0.82 :=
    (col_abs_lt (by positivity) (by trop [(norm_le_pi_norm _ 1).trans (flat_bound hl hx)])).le
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hw.le)]
  linarith [mul_nonneg ht.1 hw.le]

omit [FarApart] in
private lemma band (i : Fin 3) {a b : 𝓡} (hab : a < b) (hg : widthJet ≤ ‖b - a‖) :
    ∃ m : Mask widthJet, (∀ x, |x i| ≤ a → m.on x) ∧ (∀ x, ¬m.off x → |x i| ≤ b) := by
  obtain ⟨u, hu, nu⟩ := Mask.above i (neg_lt_neg hab) (show widthJet ≤ _ by rwa [neg_sub_neg])
  obtain ⟨v, hv, nv⟩ := Mask.below i hab hg
  refine ⟨u * v, fun x hx => (hu _ (abs_le.mp hx).1).mul (hv _ (abs_le.mp hx).2), fun x hn => ?_⟩
  exact abs_le.mpr ⟨le_of_not_gt (fun h => hn ((nu x h.le).mul_right _)),
    le_of_not_gt (fun h => hn ((nv x h.le).mul_left _))⟩

private lemma detour_mask (hl : l.Good) :
    ∃ m : Mask widthJet,
      (∀ x ∈ l.target, ∀ t ∈ I, m.on (detour l x t)) ∧
      (∀ x ∈ cargo, m.off x) ∧
      (∀ x, ¬m.off x → thin x) := by
  obtain ⟨u, hu, nu⟩ := Mask.strip 0 (r := widthJet) (R := wi 0.85) (by trop []) (by trop [])
  obtain ⟨w, hw, nw⟩ := Mask.strip 2 (r := widthJet) (R := (e 194.5)⁻¹) (by trop []) (by trop [])
  obtain ⟨v, hv, nv⟩ := band 1 (mul_lt_mul_of_pos_right
    (show (1.02 : 𝓡) < 1.04 by norm_num) (show 0 < width 0.82 from cpowN_pos _))
    (by rw [← sub_mul, show (1.04 : 𝓡) - 1.02 = 1 / 50 by norm_num]; trop [])
  obtain ⟨o, ho, no⟩ := Mask.ball (show 0 < hole by trop []) (show widthJet ≤ _ by trop [])
  refine ⟨(u * v) * (w * o.complement), ?_, ?_, ?_⟩
  · intro x hx t ht
    refine ((hu _ ?_).mul (hv _ (detour1 hl hx ht))).mul ((hw _ ?_).mul (no _ ?_).complement)
    · rw [detour0]
      exact ((norm_le_pi_norm _ _).trans (flat_bound hl hx)).trans_lt (by trop [])
    · rw [detour2]
      exact hx.2.trans_lt (by trop [])
    · apply lt_of_lt_of_le _ (norm_le_pi_norm _ 0)
      rw [detour0]
      exact flat_away hl hx
  · intro x hx
    exact (((ho x ((cargo_bound hx).trans_lt (by trop []))).complement).mul_left _).mul_left _
  · intro x hx
    exact ⟨nu x (fun h => hx ((h.mul_right _).mul_right _)),
      ⟨x 1, nv x (fun h => hx ((h.mul_left _).mul_right _)), by rw [sub_self]; trop []⟩,
      nw x (fun h => hx ((h.mul_right _).mul_left _))⟩

/-- Shift target material along Z via a localized constant field;
leave cargo fixed. -/
lemma clear_lane (hl : l.Good) :
    ∃ v : Wind, Device (fun _ => v) ∧ Thin v ∧ Freight v id id ∧
      Tender l v l.fromSub l.flat := by
  obtain ⟨m, ha, hb, hc⟩ := detour_mask hl
  let s : Screen := ⟨m, fun x hx => by_contra fun hn =>
    hx.not_ge ((IsStrip.thin_norm (hc x hn)).trans (by trop []))⟩
  refine ⟨s.cut (fun _ _ => -toSub),
    fixed (s.constant (budget_translation _ (by trop [norm_toSub]))), s.cut_local hc,
    cargo_pier.rest (by trop []) (fun t _ x hx => s.cut_off (hb x hx) t), ?_⟩
  refine straight (precourse_pier hl) ((flat_pier hl).raise (by trop []))
    (by trop []) (fun x hx t ht => ?_)
  refine (s.cut_on (ha x hx t ht) t).trans ?_
  rw [Shore.fromSub, sub_add_eq_sub_sub, sub_self, zero_sub]

/-! ### The graph move -/

omit [FarApart] in
lemma graph_regular (hl : l.Good) : Regular (graph l) :=
  RegularOn.id.add (hl.reg.clm vertical)

omit [FarApart] in
lemma graph_bound (hl : l.Good) : ‖graph l x‖ ≤ ‖x‖ := by
  rw [graph]
  trop [vertical_norm (l.g x), hl.norm_g x, norm_plane_le x]

def GraphPlay (l : Shore) (v : Wind) :=
  ∀ t ∈ I, ∀ x, ‖x‖ ≤ wi 0.76 → v t x = vertical (l.g x)

/-- Prepare a graph shear on a large core, to finish placement. -/
lemma last_phase (hl : l.Good) : ∃ v : Wind, Device (fun _ => v) ∧ GraphPlay l v := by
  obtain ⟨s, -⟩ := Room.ball (r := wi 0.68) (R := wi 0.76)
    (by trop []) (by trop []) (by trop []) (by trop [])
  refine ⟨s.cut (fun _ x => vertical (l.g x)),
    fixed (s.constant (budget_vertical hl.reg ?_ hl.plane_eq)),
    fun t _ x hx => s.cut_on (s.core hx) t⟩
  exact fun x _ => ((hl.jet x).mono_set (closedBall_subset_closedBall (by trop []))).mono (by trop [])

namespace GraphPlay

variable {v : Wind} (hg : GraphPlay l v)
include hg

lemma move {f g U R A} (hl : l.Good)
    (hf : Pier U A f R) (he : Pier U A g R)
    (hr : R ≤ wi 0.76)
    (eqn : ∀ x ∈ U, graph l (f x) = g x) :
    Pass v U A f g := by
  refine straight hf he (hr.trans (by trop [])) (fun x hx t ht => ?_)
  rw [lerp, hg t ht _ ((seg_box (hf.bound x hx) (he.bound x hx) ht).trans hr), ← eqn x hx,
    graph, add_sub_cancel_left, ← map_smul, ← hl.plane_eq (_ + _), plane_lift, hl.plane_eq]

lemma tender (hl : l.Good) : Tender l v l.flat id :=
  hg.move hl (flat_pier hl) (target_pier hl) (by trop []) (fun x _ => graph_flat hl x)

end GraphPlay

variable {B : ReturnData}

omit [FarApart] in
lemma launch_plane (l B x) : plane (launch l B x) = plane x := plane_lift ..

lemma Ok.launch_pier (h : Ok l B) :
    Here (launch l B) ((e 193)⁻¹) :=
  ⟨NearlyInternalOn.id.add (((NearlyInternalOn.const _).add (NearlyInternalOn.id.clm _)).clm _),
    fun _ hx _ hv =>
      let d := cargo_pier.tests hx hv
      d.add (((Disc.const _).add (d.map _)).map _),
    fun x hx => by
      rw [launch]
      trop [vertical_norm (height l B + readout (slope l B) x),
        h.height_bound, h.slope_bound, cargo_bound hx,
        (readout (slope l B)).le_opNorm x, norm_readout (slope l B)]⟩

lemma placed_pier (h : Ok l B) :
    Here (fun x => graph l (launch l B x)) ((e 193)⁻¹) := by
  refine ⟨(graph_regular h.shore).ni.comp h.launch_pier.ni (mapsTo_univ ..), ?_,
    fun x hx => (graph_bound h.shore).trans (h.launch_pier.bound x hx)⟩
  intro x hx v hv
  have d := h.launch_pier.tests hx hv
  refine d.add ((rig_g h.shore d (fun z hz => ?_)).map vertical)
  exact mem_ball_zero_iff.mpr ((h.launch_pier.bound _
    (cargo_basin.add_smul hx (mem_closedBall_zero_iff.mpr hv) hz)).trans_lt (by trop []))

lemma GraphPlay.freight {v} (hg : GraphPlay l v) (h : Ok l B) :
    Freight v (launch l B) (fun x => graph l (launch l B x)) :=
  hg.move h.shore h.launch_pier (placed_pier h) (by trop [])
    (fun _ _ => rfl)

omit [FarApart] in
lemma restrained {u v} (hu : Thin u) (hg : GraphPlay l v) :
    Restrained l (run u v) (halfClock true) := by
  refine ⟨halfClock_regular _, halfClock_start _,
    halfClock_end _, fun t _ => col_unit_le (halfClock_mem ..),
    fun t _ x hx => ?_⟩
  rw [run_apply, hg _ (halfClock_mem ..) x hx, ← map_smul, smul_eq_mul,
    vertical_apply, (halfClock_deriv ..).deriv]
  by_cases h : u (halfClock false t) x = 0
  · exact .inl (by rw [h, smul_zero, zero_add])
  rcases halves t with e | e
  · exact .inr ⟨e.1, hu _ (halfClock_mem ..) x h⟩
  · exact .inl (by rw [e.2, zero_smul, zero_add])

/-! ### Shear amplification -/

/-- Generator in the amplified frame. -/
private def note (k : Knob) : Wind := fun _ x =>
  vertical (lens ^ 2 * (k.1 + lens * readout k.2.1 x))

private lemma note_price (k) : Budget (note k) (widthJet * (noise * ‖k‖)) := by
  refine budget_vertical
    ((RegularOn.const _).mul ((RegularOn.const _).add ((RegularOn.const _).mul (RegularOn.id.clm _))))
    (fun x hx => ?_) (fun _ => by rw [readout_plane])
  have hi : JetBound (closedBall 0 widthJet) (fun x => x) x 1 :=
    .id hx (fun _ hv => by trop [mem_closedBall_zero_iff.mp hv])
  exact ((JetBound.const _).mul ((JetBound.const _).add ((JetBound.const _).mul (hi.clm _)))).mono
    (by trop [norm_readout k.2.1])

private abbrev aisle := (e 194)⁻¹

private lemma note_device (s : Room aisle) :
    Device (fun k => s.amplify lens (note k)) := by
  refine s.amplify_device _ (s.variable_device note note_price ?_ ?_)
  · intro k k'; funext t x
    simp only [note, Prod.fst_add, Prod.snd_add, Pi.add_apply, readout_apply, add_dotProduct]
    rw [← map_add]
    congr 1; ring
  · intro a k; funext t x
    simp only [note, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, readout_apply, smul_dotProduct]
    rw [← map_smul]
    congr 1; simp only [smul_eq_mul]; ring

private lemma id_staged : Staged aisle lens id where
  base := cargo_pier.raise (by trop [])
  pos := lens_pos
  reach x hx := by
    rw [id_eq]
    trop [(dilate lens).le_opNorm x, dilate_norm lens, cargo_bound hx]

private lemma launch_staged (h : Ok l B) : Staged aisle lens (launch l B) where
  base := h.launch_pier.raise (by trop [])
  pos := lens_pos
  reach x hx := by
    rw [norm_dilate, launch_plane]
    trop [h.launch_pier.bound x hx, norm_le_pi_norm (launch l B x) 2,
      norm_plane_le x, cargo_bound hx]

omit [FarApart] in
private lemma note_line (l B q x t) :
    note (knobs l B q) t (lerp (dilate lens x) (dilate lens (launch l B x)) t) =
      dilate lens (launch l B x - x) := by
  have hp : plane (lerp (dilate lens x) (dilate lens (launch l B x)) t) =
      lens⁻¹ • plane x := by
    rw [lerp, plane_add, plane_smul, plane_sub, dilate_plane, dilate_plane,
      launch_plane, sub_self, smul_zero, add_zero]
  simp only [note, knobs]
  rw [← readout_plane, hp, map_smul, readout_plane, smul_eq_mul, mul_inv_cancel_left₀ lens_pos.ne']
  rw [launch, add_sub_cancel_left, dilate_apply, vertical_last]
  simp [vertical_apply, plane_normal]

private lemma in_hole (hx : ‖x‖ ≤ hole) : thin x :=
  IsStrip.small (hx.trans (by trop [])) (by trop [norm_le_pi_norm x 2, hx])

/-- Play pointed shear on cargo; leave target material fixed. -/
private lemma middle_phase (hl : l.Good) :
    ∃ H : Console, Device H ∧ (∀ k, Thin (H k) ∧ Tender l (H k) l.flat l.flat) ∧
      ∀ B, Ok l B → ∀ q, Freight (H (knobs l B q)) id (launch l B) := by
  obtain ⟨s, hs⟩ := Room.ball (r := hole) (R := aisle)
    (by trop []) (by trop []) (by trop []) (by trop [])
  refine ⟨_, note_device s, (fun k => ?_), fun B h q =>
    s.amplify_freight id_staged (launch_staged h) (fun _ _ _ _ => note_line ..)⟩
  have hu : LocalTo {x | ‖x‖ ≤ hole} (s.amplify lens (note k)) := s.amplify_local hs
  exact ⟨hu.mono (fun _ => in_hole), (flat_pier hl).rest (by trop [])
    (fun t ht x hx => by_contra fun hn =>
      (flat_away hl hx).not_ge ((norm_le_pi_norm _ _).trans (hu t ht _ hn)))⟩

/-- Placement motor: detour, pointed shear, graph. -/
lemma placement (hl : l.Good) : ∃ F : Console, Leaves l F := by
  obtain ⟨u, du, nu, fu, tu⟩ := clear_lane hl
  obtain ⟨H, dH, hH, fH⟩ := middle_phase hl
  obtain ⟨v, dv, hg⟩ := last_phase hl
  exact ⟨_, (du.link dH).finish dv, fun B h q =>
    ⟨(fu.link (fH B h q)).link (hg.freight h),
      (tu.link (hH _).2).link (hg.tender hl), _, restrained (nu.link (hH _).1) hg⟩⟩

end HarmonicTransfer.TwoRegionControl.Align

end

end

end OAI.MathematicalPhysics.NavierStokes
