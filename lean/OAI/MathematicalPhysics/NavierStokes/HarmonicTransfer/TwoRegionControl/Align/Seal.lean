module
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Align.Point
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CW.Solver


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.MotionJet OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

open Set Metric Function

namespace HarmonicTransfer.TwoRegionControl.Align

open Analysis.AsymptoticField
open scoped FastCol Matrix
open Asymptotic.CW

variable [Scale]

/-! ### Knob recoding -/

/-- Height and slope (for placement), mark and dictionary
coefficients (for registration). -/
abbrev Knob := 𝓡 × AsymptoticVector3 × AsymptoticVector3 × GermDictionary.Q

variable [Params]

def knobs (l : Shore) (B : ReturnData) (q : GermDictionary.Q) : Knob :=
  (height l B, slope l B, mark l B, q)

/-- Certificate at normalized scale. -/
structure Seal (l : Shore) (B : ReturnData) (q : GermDictionary.Q) : Prop where
  tiny : Tiny.Good univ univ 1 ‖q‖ (GermDictionary.d.v q)
  matchesMap : EqOn (Tiny.step (GermDictionary.d.v q) 0 1) (targetMap l B) unit

structure Recoding (l : Shore) where
  coeff : ReturnData → GermDictionary.Q
  cert {B} : Ok l B → Seal l B (coeff B)
  disc {U} : Family l U → Disc (fun z => knobs l (U z) (coeff (U z)))
  lip {B B' δ} : Ok l B → Ok l B' → CoveDist B B' δ →
    ‖knobs l B (coeff B) - knobs l B' (coeff B')‖ ≤ price 301 * δ

variable [FarApart] {l : Shore} {B B' : ReturnData} {δ : ℝ}

lemma Seal.knobs_bound (h : Ok l B) {q} (hq : Seal l B q) :
    ‖knobs l B q‖ ≤ 1 := by
  rw [knobs]
  trop [h.height_bound, h.slope_bound, core_iff.mp h.mark_mem, hq.tiny.small]

private abbrev ε := wi 0.1

omit [FarApart] in
private lemma isGoal {F : ReturnData} (hr : RegularOn F unit) (hf : RigOn F unit)
    (hb : ∀ x ∈ unit, ‖F x - x‖ ≤ ε ^ 2) :
    RegSolver.Goal ε F :=
  ⟨hr.sub .id, fun _ => jet_rig_ball one_pos (hr.sub .id) (hf.sub .id) hb⟩

private lemma goal (h : Ok l B) : RegSolver.Goal ε (targetMap l B) :=
  isGoal h.target_reg h.target_rig (fun _ hx => (h.target_bound hx).trans (by trop []))

lemma recoding_exists (l : Shore) : Nonempty (Recoding l) := by
  obtain ⟨s, hg, hs⟩ := RegSolver.solve (show 0 < ε by trop []) (by trop [])
  refine ⟨fun B => s (targetMap l B), ?_, ?_, ?_⟩
  · intro B h
    obtain ⟨hb, he⟩ := hg _ (goal h)
    have hq := hb.trans_lt (show ε ^ 2 < 1 by trop [])
    exact ⟨RegSolver.tiny _ hq,
      he (fun _ hx => h.target_det hx)⟩
  · intro U h
    exact h.height_disc.prodMk (h.slope_disc.prodMk (h.mark_disc.prodMk
      (hs _ (fun z hz => goal (h.ok z hz)) (fun _ => h.target_disc))))
  · intro B B' δ h h' hd
    simp only [knobs, Prod.mk_sub_mk]
    suffices ‖s (targetMap l B) - s (targetMap l B')‖ ≤ price 301 * δ by
      trop [this, h.height_lip h' hd, h.slope_lip h' hd, h.mark_lip h' hd, cove_nonneg hd,
        h.shore.norm_s]
    -- Interpolate between target germs; needn't preserve volume on the line!
    refine le_of_forall_gt_imp_ge_of_dense fun D hD => ?_
    have hp : 0 < D := by trop [hD, cove_nonneg hd]
    refine (BDisc.line_bound 𝓡 s (r := D / ε ^ 2) (by trop [hp])
      (hg _ (goal h)).1 (hg _ (goal h')).1 ?_).trans (by trop [hp])
    intro r hr _
    let f (z : 𝓡) x :=
      targetMap l B' x + z • r⁻¹ • (targetMap l B x - targetMap l B' x)
    have g z (hz : ‖z‖ < 1) : RegSolver.Goal ε (f z) := by
      refine isGoal
        (h'.target_reg.add ((RegularOn.const _).smul
          ((RegularOn.const _).smul (h.target_reg.sub h'.target_reg))))
        (h'.target_rig.add ((RigOn.const _).smul
          ((RigOn.const _).smul (h.target_rig.sub h'.target_rig))))
        (fun x hx => ?_)
      rw [add_sub_right_comm]
      trop [h'.target_bound hx, hz, hr, hp, hD, h.target_lip h' hd hx]
    exact (hs f g (fun x _ => (Disc.const _).add (Disc.id.smul (Disc.const _)))).bdisc
      (fun z hz => (hg _ (g z hz)).1)

/-! ### Matching the endpoints -/

section
omit [Params] [FarApart]

lemma split_eq {x y} (hp : plane x = plane y) (hl : x 2 = y 2) : x = y :=
  (plane_split x).symm.trans (by rw [hp, hl, plane_split])

/-- (For nonzero z) volume-preserving squeeze along the tangent plane. -/
def dilate (z : 𝓡) : AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  z⁻¹ • planeL + vertical.comp (z ^ 2 • last)

lemma dilate_apply (z x) : dilate z x = z⁻¹ • plane x + vertical (z ^ 2 * x 2) := rfl

lemma dilate_plane (z x) : plane (dilate z x) = z⁻¹ • plane x := by
  rw [dilate_apply, plane_lift, plane_smul, plane_plane]

lemma dilate_last (z x) : dilate z x 2 = z ^ 2 * x 2 := by
  rw [dilate_apply, Pi.add_apply, vertical_last, Pi.smul_apply, plane_last, smul_zero, zero_add]

lemma dilate_one (x) : dilate 1 x = x := by
  apply split_eq <;> simp [dilate_plane, dilate_last]

lemma dilate_norm (z) : ‖dilate z‖ ≤ max ‖z‖⁻¹ (‖z‖ ^ 2) := by
  refine (dilate z).opNorm_le_bound (by trop []) fun x => ?_
  rw [plane_split_norm, dilate_plane, dilate_last]
  trop [norm_plane_le x, norm_le_pi_norm x 2]

lemma dilate_mul (a b x) : dilate (a * b) x = dilate a (dilate b x) := by
  apply split_eq
  · rw [dilate_plane, dilate_plane, dilate_plane, mul_inv, smul_smul]
  · rw [dilate_last, dilate_last, dilate_last, mul_pow, mul_assoc]

lemma dilate_close {z : 𝓡} (hz : z ≠ 0) (x) : dilate z⁻¹ (dilate z x) = x := by
  rw [← dilate_mul, inv_mul_cancel₀ hz, dilate_one]

lemma pivot_match {x v k} {z : 𝓡} (hz : z ≠ 0)
    (he : pivot (z ^ 3) k x = z • dilate z v) :
    x = v + vertical (readout k v) := by
  have hp := congrArg plane he
  rw [pivot_plane, plane_smul, dilate_plane, smul_inv_smul₀ hz] at hp
  refine split_eq (hp.trans (plane_lift ..).symm) ?_
  have hd := congrFun he 2
  rw [pivot_last, Pi.smul_apply, dilate_last, smul_eq_mul, ← mul_assoc, ← pow_succ',
    ← readout_plane k x, hp, readout_plane] at hd
  rw [Pi.add_apply, vertical_last]
  exact sub_eq_iff_eq_add.mp (mul_left_cancel₀ (pow_ne_zero _ hz) hd)

def graph (l : Shore) (x : AsymptoticVector3) := x + vertical (l.g x)

end

omit [FarApart] in
lemma graph_flat (hl : l.Good) (x) : graph l (l.flat x) = x := by
  rw [graph, ← hl.plane_eq, l.plane_flat, hl.plane_eq, Shore.flat, vertical_apply,
    sub_add_cancel]

/-- Placement shear. -/
def launch (l : Shore) (B : ReturnData) (x : AsymptoticVector3) :=
  x + vertical (height l B + readout (slope l B) x)

/-- Where the dictionary trajectory must end for packed label x. -/
def dock (l : Shore) : AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  (lens⁻¹ * Nscl) • dilate (m l)

lemma dock_norm (hl : l.Good) : ‖dock l‖ ≤ price 301 := by
  rw [dock]
  trop [hl.norm_s, dilate_norm (m l)]

omit [FarApart] in
lemma dock_close (hl : l.Good) (x) :
    dilate (m l)⁻¹ (lens • dock l x) = Nscl • x := by
  change dilate _ (lens • (lens⁻¹ * Nscl) • dilate (m l) x) = _
  rw [smul_smul, mul_inv_cancel_left₀ lens_pos.ne', map_smul, dilate_close ((m_pos hl).ne')]

lemma Ok.match_target (h : Ok l B) {x y} (hd : targetMap l B y = dock l x) :
    B (zoom l B y) = graph l (launch l B x) := by
  rw [targetMap, profile, map_smul] at hd
  have ht := congrArg (fun v : AsymptoticVector3 => (l.s * lens) • v) hd
  have e : l.s * lens * (lens⁻¹ * Nscl) = m l := by
    rw [mul_assoc, mul_inv_cancel_left₀ lens_pos.ne', m, mul_comm]
  change (l.s * lens) • (l.s * lens)⁻¹ • _ =
    (l.s * lens) • (lens⁻¹ * Nscl) • dilate (m l) x at ht
  rw [smul_inv_smul₀ (mul_ne_zero h.shore.pos_s.ne' lens_pos.ne'), smul_smul, e] at ht
  have hu := pivot_match (m_pos h.shore).ne' ht
  rw [h.surface_base, surface, sub_eq_iff_eq_add, add_assoc, ← map_add,
    add_comm _ (height ..)] at hu
  rw [launch, ← hu, graph_flat h.shore]

/-! ### Backward dictionary path -/

/-- Normalized, before the amplification conjugations are inserted. -/
def route (l : Shore) (q : GermDictionary.Q) : Wind :=
  fun t x => Tiny.step (GermDictionary.d.v q) 1 t (dock l x)

abbrev rad := (price 304)⁻¹

/-- Cargo labels. Larger than `packed`, for analytic estimates. -/
abbrev cargo := ball (0 : AsymptoticVector3) rad

omit [FarApart] in
lemma cargo_bound {x} (hx : x ∈ cargo) : ‖x‖ ≤ rad :=
  (mem_ball_zero_iff.mp hx).le

lemma packed_cargo : packed ⊆ cargo := closedBall_subset_ball (by trop [])

lemma dock_small (hl : l.Good) {x} (hx : x ∈ cargo) : ‖dock l x‖ ≤ (price 303)⁻¹ := by
  trop [dock_norm hl, cargo_bound hx, (dock l).le_opNorm x]

namespace Seal
variable {q : GermDictionary.Q} (hq : Seal l B q) {x : AsymptoticVector3}
include hq

section
omit [FarApart]

lemma finish (x) : route l q 1 x = dock l x :=
  hq.tiny.start trivial trivial

lemma reorder (hx : route l q 0 x ∈ unit) :
    targetMap l B (route l q 0 x) = dock l x := by
  rw [← hq.matchesMap hx]
  exact hq.tiny.back trivial trivial trivial

lemma drives (x) : CTraj (GermDictionary.d.v q) (fun t => route l q t x) univ :=
  hq.tiny.traj trivial trivial

lemma ni : NearlyInternal (uncurry (route l q)) :=
  hq.tiny.step_ni.comp ((NearlyInternalOn.const 1).prod
    ((NearlyInternalOn.id.fst).prod (NearlyInternalOn.id.snd.clm (dock l))))
    (fun _ _ => ⟨trivial, trivial, trivial⟩)

end

lemma in_unit (hl : l.Good) (hx : x ∈ cargo) (t) :
    route l q t x ∈ unit := by
  have hb : ‖route l q t x - dock l x‖ ≤ ‖q‖ :=
    hq.tiny.step_small trivial trivial trivial
  rw [unit_iff]
  trop [hb, dock_small hl hx, hq.tiny.small]

lemma small_start (hl : l.Good) (hx : x ∈ cargo) :
    ‖route l q 0 x‖ ≤ (price 303)⁻¹ := by
  have h0 := hq.matchesMap zero_unit
  rw [target_zero] at h0
  have hi := hq.tiny.step_iso (s := 0) (t := 1) trivial trivial
    (mem_univ (route l q 0 x)) (mem_univ 0)
  have hu := hq.in_unit hl hx 0
  rw [h0, hq.matchesMap hu, hq.reorder hu, sub_zero, sub_zero] at hi
  exact hi.symm.trans_le (dock_small hl hx)

lemma rig (hl : l.Good) (t) : RigOn (route l q t) cargo := by
  intro v hv hm
  have d := hv.map (dock l)
  have h : Disc (fun z => route l q t (v z) - dock l (v z)) := by
    intro _
    exact (Tiny.varying_step (fun _ _ => hq.tiny) (fun _ _ _ _ => .const _) trivial trivial
      d 0 (fun _ _ => trivial) (fun z hz => by
        rw [sub_zero]; exact (dock_small hl (hm z hz)).trans (by trop []))).tate
  simpa only [sub_add_cancel] using! h.add d

end Seal

/-- Registration starting position. -/
def arrival (l : Shore) (B : ReturnData) (q : GermDictionary.Q) (x : AsymptoticVector3) :=
  mark l B + lens • route l q 0 x

lemma Seal.arrival_match (h : Ok l B) {q} (hq : Seal l B q) {x} (hx : x ∈ cargo) :
    arrival l B q x ∈ coveBall ∧
    B (arrival l B q x) = graph l (launch l B x) := by
  have hu := hq.in_unit h.shore hx 0
  refine ⟨?_, h.match_target (hq.reorder hu)⟩
  exact h.zoom_in (unit_wide hu)

end HarmonicTransfer.TwoRegionControl.Align

end

end

end OAI.MathematicalPhysics.NavierStokes
