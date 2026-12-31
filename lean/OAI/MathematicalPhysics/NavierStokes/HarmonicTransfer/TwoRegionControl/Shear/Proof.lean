module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Rule
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.MovingLoop
public import OAI.Analysis.AsymptoticField.Flow.Definition
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CW.Patch.Upgrade
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColLinear
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Shear.Design
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Scene
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.Analysis.AsymptoticField.VectorIdentities


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.TwoRegionControl.Shear

open Analysis.AsymptoticField Set Function Metric Program Asymptotic.CW
open scoped FastCol FastVJet Matrix Matrix.Norms.Elementwise FastMatrix

section Spec

variable [Scale] [p : Params] [Capacity]

/-- Performance of a side pulse (for use in simultaneous interpolation).
In particular we realize the sweep, avoidance and exact-reset geometry with
the velocity given by the interpolator and the input background `b`. -/
public structure Plays (i : Interp) (m : Wave 2) (g : 𝓡 → 𝓡) (b : Wind) (c : Wave 2) : Prop where
  active : Active tTurn tDepart c (e 182)
  form : ∃ L : AsymptoticMatrix3 →L[𝓡] Coef 2, ‖L‖ ≤ 1 ∧ ∀ t ∈ scan,
    c t = L (drive g t) ∧ ∀ x, VJet.ceval (c t) x = drive g t *ᵥ x
  motion : ∃ F, Shape g F ∧ ∀ x ∈ tube, CTraj (i.velocity m c b) (fun t => F t x) window

/-- A prescription for such a pulse, depending tamely on the background. -/
public structure Rule (i : Interp) (m : Wave 2) (g : 𝓡 → 𝓡) where
  control : Wind → Wave 2
  plays {b} : Breeze b → Plays i m g b (control b)
  fixed {b b'} : Breeze b → Breeze b' → ∀ t, t ≤ tReset →
    control b t = control b' t
  lip {b b' A} : Breeze b → Breeze b' → BreezeDist b b' A →
    ∀ t, ‖control b t - control b' t‖ ≤ e 182 * A
  disc {b : 𝓡 → Wind} : (∀ z, ‖z‖ < 1 → Breeze (b z)) → BreezeDisc b →
    ∀ t, Disc (fun z => control (b z) t)

end Spec

section
variable [Scale] [p : Params]

/-! ## Coordinate tools -/

section
omit p

/-- Jacobian after changing both input and output coordinates. -/
lemma jacobianWithin_wrap {M L : AsymptoticMatrix3} {z}
    {f : AsymptoticVector3 → AsymptoticVector3} (hf : RegularAt f (L *ᵥ z)) :
    jacobianWithin univ (fun y => M *ᵥ f (L *ᵥ y)) z = M * jacobianWithin univ f (L *ᵥ z) * L := by
  have h : RegularAt (fun y => L *ᵥ y) z := (RegularAt.const _).mulVec RegularAt.id
  have k := (RegularAt.const (p := f (L *ᵥ z)) M).mulVec RegularAt.id
  change jacobianWithin univ (((fun y => M *ᵥ y) ∘ f) ∘ (fun y => L *ᵥ y)) z = _
  rw [jacobianWithin_comp (k.diff.comp _ hf.diff) h.diff, jacobianWithin_comp k.diff hf.diff,
    jacobianWithin_mulVec_id, jacobianWithin_mulVec_id]

lemma cdiv_wrap {L : AsymptoticMatrix3} {z} {f : AsymptoticVector3 → AsymptoticVector3}
    (hf : RegularAt f (L *ᵥ z)) (hL : IsUnit L.det) :
    cdiv univ (fun y => L⁻¹ *ᵥ f (L *ᵥ y)) z = cdiv univ f (L *ᵥ z) := by
  rw [← trace_jacobianWithin, jacobianWithin_wrap hf, Matrix.trace_mul_comm, ← mul_assoc,
    Matrix.mul_nonsing_inv _ hL, one_mul, trace_jacobianWithin]

lemma norm_matrix_of_length {M L : AsymptoticMatrix3} (h : ∀ v, ‖M *ᵥ v‖ = ‖L *ᵥ v‖) : ‖M‖ = ‖L‖ :=
  eq_of_forall_ge_iff fun _ => by simp only [norm_matrix_le_iff_asymptoticUnitVec, h]

end

/-!
## Certifying a played motion

We keep a simple invariant along each piece:
* regular isometric det-one map with unit jets, in normalized labels;
* off the pause, tiny deviation from identity in these labels;
* intertwining with actual velocity when transformed by the frame.

This suffices to pass metric and angular estimates from the design
to the trajectory data required by Shape.
-/

abbrev tinySize := (e 190)⁻¹

/-- Tiny jets of displacement. -/
def Calm (f : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ z ∈ Patch.B, JetBound Patch.E (fun y => f y - y) z tinySize

section
variable {f g : AsymptoticVector3 → AsymptoticVector3}

lemma Calm.comp (hf : Calm f) (hg : Calm g) (hs : Patch.Plate g) (hm : MapsTo g Patch.B Patch.B) :
    Calm (f ∘ g) := by
  intro z hz
  have h := ((hf _ (hm hz)).comp (hs.maps hz)).add (hg _ hz)
  simpa only [sub_add_sub_cancel, max_self, comp_apply] using h

lemma Calm.dist (hf : Calm f) (hs : Patch.Plate f)
    {x y} (hx : x ∈ Patch.B) (hy : y ∈ Patch.B) :
    ‖f x - f y - (x - y)‖ ≤ ‖x - y‖ * tinySize := by
  rw [sub_sub_sub_comm]
  simpa only [div_one] using (hs.reg.sub RegularOn.id).lip_of_cjet isOpen_ball
    (fun _ => seg_ball' hy hx) zero_lt_one hf

end

/-- Motion in frame coordinates, for side velocity V. -/
structure Path (g : 𝓡 → 𝓡) (V : Wind) (I : Set 𝓡) (W : Wind) : Prop where
  ni : NearlyInternalOn (uncurry W) (I ×ˢ Patch.B)
  slice (t) (ht : t ∈ I) : Patch.Plate (W t)
  calm (t) (ht : t ∈ I) (hn : t ∉ pause) : Calm (W t)
  traj (z) (hz : z ∈ Patch.B) : CTraj V (fun t => frame g t *ᵥ W t z) I

/-- Join two plates over an interval. -/
def Connect (g : 𝓡 → 𝓡) (V : Wind) (a b : 𝓡) (l r : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∃ W, Path g V (Icc a b) W ∧ EqOn (W a) l Patch.B ∧ EqOn (W b) r Patch.B

section
variable {g : 𝓡 → 𝓡} {V W : Wind}

lemma Connect.trans {a b c : 𝓡} {l m r}
    (hl : Connect g V a b l m) (hr : Connect g V b c m r)
    (hab : a ≤ b) (hbc : b ≤ c) : Connect g V a c l r := by
  obtain ⟨X, hx, xa, xb⟩ := hl
  obtain ⟨Y, hy, yb, yc⟩ := hr
  let W (t : 𝓡) := if t ≤ b then X t else Y t
  have wx {t} (ht : t ≤ b) : W t = X t := ite_eq_left ht
  have wy {t} (ht : b ≤ t) : EqOn (W t) (Y t) Patch.B := by
    rcases ht.eq_or_lt with e | h
    · subst t
      rw [wx le_rfl]
      exact xb.trans yb.symm
    · rw [show W t = Y t from ite_eq_right h.not_ge]
      exact fun _ _ => rfl
  refine ⟨W, ⟨?_, ?_, ?_, ?_⟩, (wx hab).symm ▸ xa, (wy hbc).trans yc⟩
  · exact NearlyInternalOn.Icc_prod_union (hx.ni.congr (fun _ h => congrFun (wx h.1.2) _))
      (hy.ni.congr (fun _ h => wy h.1.1 h.2))
  · intro t ht
    unfold W
    split <;> rename_i k
    · exact hx.slice _ ⟨ht.1, k⟩
    · exact hy.slice _ ⟨le_of_not_ge k, ht.2⟩
  · intro t ht
    unfold W
    split <;> rename_i k
    · exact hx.calm _ ⟨ht.1, k⟩
    · exact hy.calm _ ⟨le_of_not_ge k, ht.2⟩
  · intro z hz
    apply CTraj.Icc_union (b := b)
    · exact (hx.traj z hz).congr fun _ ht => by rw [wx ht.2]
    · exact (hy.traj z hz).congr fun _ ht => by rw [wy ht.1 hz]

/-! ### Passing geometry from the design to a played motion

Movement is `x ↦ frame g t *ᵥ (W t (N⁻¹ *ᵥ x))` on the tube.
First get a clean formula for how the map acts on distances.
-/

variable [FarApart]

/-- Position in side coordinates. -/
def pos (g : 𝓡 → 𝓡) (W : Wind) (t : 𝓡) (x : AsymptoticVector3) :=
  frame g t *ᵥ W t (N⁻¹ *ᵥ x)

lemma label_ball {x} (hx : x ∈ tube) : N⁻¹ *ᵥ x ∈ Patch.B :=
  mem_ball_zero_iff.mpr (label_small hx)

namespace Path
variable {t : 𝓡}

lemma frame_dist (h : Path g V window W) (hg : Pilot g) (ht : t ∈ window)
    {x y} (hx : x ∈ Patch.B) (hy : y ∈ Patch.B) :
    ‖frame g t *ᵥ (W t x - W t y)‖ = ‖frame g t *ᵥ (x - y)‖ := by
  by_cases hp : t ∈ pause
  · rw [frame_pause g hp]
    simp [Matrix.smul_mulVec, norm_smul, (h.slice t ht).iso hx hy]
  have h1 := (h.calm _ ht hp).dist (h.slice _ ht) hx hy
  have h2 := norm_le_inv_mulVec (Matrix.nonsing_inv_mul _ (unit_frame _ _))
    (norm_frame_inv hg t) (x - y)
  refine um_eq_rel (r := (e 195)⁻¹) (by trop) ?_
  rw [← Matrix.mulVec_sub]
  exact (norm_mulVec_le _ _).trans (by trop [h1, h2, norm_frame hg t])

lemma pos_dist (h : Path g V window W) (hg : Pilot g) (ht : t ∈ window)
    {x y : AsymptoticVector3} (hx : N⁻¹ *ᵥ x ∈ Patch.B) (hy : N⁻¹ *ᵥ y ∈ Patch.B) :
    ‖pos g W t x - pos g W t y‖ = ‖A g t *ᵥ (x - y)‖ := by
  rw [pos, pos, ← Matrix.mulVec_sub, h.frame_dist hg ht hx hy, ← Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, frame_N_inv]

lemma pos_length (h : Path g V window W) (hg : Pilot g) (ht : t ∈ window)
    {x : AsymptoticVector3} (hx : x ∈ tube) (v : AsymptoticVector3) :
    ‖jacobianWithin univ (pos g W t) x *ᵥ v‖ = ‖A g t *ᵥ v‖ := by
  have hf : RegularAt (fun x => N⁻¹ *ᵥ x) x := (RegularAt.const _).mulVec RegularAt.id
  have hp : RegularAt (pos g W t) x :=
    (RegularAt.const _).mulVec (((h.slice _ ht).atPoint (label_ball hx)).comp hf)
  rw [jacobianWithin_mulVec]
  refine dirDerivWithin_homogeneous hp.diff (p := fun z => ‖A g t *ᵥ z‖)
    (fun _ _ => by rw [Matrix.mulVec_smul, norm_smul]) ?_ v
  exact (hf.diff.continuousAt.eventually (isOpen_ball.eventually_mem (label_ball hx))).mono
    fun _ hy => h.pos_dist hg ht hy (label_ball hx)

lemma jet_label (x : AsymptoticVector3) :
    PositiveOrderJetBound {v | ‖v‖ ≤ (e 195)⁻¹ ^ 2} (fun y => N⁻¹ *ᵥ y) x Patch.E := by
  refine (PositiveOrderJetBound.id ?_ Subset.rfl).clm N⁻¹.mulVecLin.toContinuousLinearMap ?_
  · simpa using sq_nonneg (e 195)⁻¹
  · intro v hv
    change ‖v‖ ≤ _ at hv
    exact mem_closedBall_zero_iff.mpr ((norm_mulVec_le N⁻¹ v).trans (by trop [hv, norm_N_inv]))

lemma close (h : Path g V window W) (hg : Pilot g) (ht : t ∈ scan)
    {x} (hx : x ∈ tube) :
    JetBound {v | ‖v‖ ≤ (e 195)⁻¹ ^ 2} (fun y => pos g W t y - basis g t *ᵥ y) x (e 190)⁻¹ := by
  have hc := h.calm _ (scan_sub ht) (fun hp => reset_patch.not_ge (hp.1.trans (scan_hi ht)))
  have hi := (JetBound.const (frame g t)).mulVec ((hc _ (label_ball hx)).comp (jet_label x))
  refine (hi.mono (by trop [norm_frame hg t])).congr ?_
  filter_upwards with y
  rw [pos, Matrix.mulVec_sub, Matrix.mulVec_mulVec, frame_N_inv, A_scan g ht]

lemma shape (h : Path g V window W) (hg : Pilot g)
    (hl : EqOn (W tTurn) id Patch.B) (hr : EqOn (W tDepart) id Patch.B) :
    Shape g (pos g W) where
  ni := ((regular_frame hg).ni.after NearlyInternalOn.id.fst).mulVec
    (h.ni.comp (NearlyInternalOn.id.fst.prod
      ((NearlyInternalOn.const N⁻¹).mulVec NearlyInternalOn.id.snd))
      (fun _ hx => ⟨hx.1, label_ball hx.2⟩))
  reg t ht := (RegularOn.const _).mulVec
    ((h.slice t ht).reg.comp ((RegularOn.const N⁻¹).mulVec RegularOn.id) (fun _ => label_ball))
  start x hx := by
    rw [pos, hl (label_ball hx), id_eq, Matrix.mulVec_mulVec, frame_N_inv, A_start,
      Matrix.one_mulVec, id_eq]
  finish x hx := by
    rw [pos, hr (label_ball hx), id_eq, Matrix.mulVec_mulVec, frame_N_inv, A_finish,
      Matrix.one_mulVec, id_eq]
  vol t ht x hx := by
    unfold pos
    rw [jacobianWithin_wrap ((h.slice _ ht).atPoint (label_ball hx)), Matrix.det_mul, Matrix.det_mul,
      (h.slice _ ht).det _ (label_ball hx), mul_one, det_frame, ← Matrix.det_mul,
      Matrix.mul_nonsing_inv _ unit_N, Matrix.det_one]
  jet t ht x hx :=
    ((JetBound.const _).mulVec (((h.slice t ht).jetNorm _ (label_ball hx)).comp (jet_label x))).mono
      (by trop [norm_frame hg t])
  bilip t ht _ _ hx hy := by
    rw [h.pos_dist hg ht (label_ball hx) (label_ball hy)]
    exact bilip_A hg _ _
  broad t ht x hx v hv hn := by
    rw [h.pos_length hg ht hx, norm_matrix_of_length (h.pos_length hg ht hx),
      broad_A hg t v hv hn]
  avoid t ht u hl hr hgap x hx := by
    rw [h.pos_length hg ht hx, h.pos_length hg ht hx]
    exact avoid_A hg ht u hl hr hgap
  close _ ht _ hx := h.close hg ht hx

end Path

lemma Connect.motion (hg : Pilot g) (h : Connect g V tTurn tDepart id id) :
    ∃ F, Shape g F ∧ ∀ x ∈ tube, CTraj V (fun t => F t x) window := by
  obtain ⟨W, hw, hl, hr⟩ := h
  exact ⟨pos g W, hw.shape hg hl hr, fun _ hx => hw.traj _ (label_ball hx)⟩

end

/-!
## Actual motion without patch correction

Evolution using simultaneous interpolation plus background induces a
**tiny** vector field in frame coordinates. We analyze this on the whole
window since we need both a forward and a backward map.
-/

lemma window_sub : window ⊆ swTime :=
  Icc_subset_Icc le_rfl ((depart_lt_pack.trans pack_lt_place).trans place_lt_back).le

lemma patch_mem : tPatch ∈ window := pause_sub pause_left
lemma end_mem : tEnd ∈ window := pause_sub pause_right

/-- Data fixed for this window; breeze still to be input. -/
structure Setup [Capacity] where
  i : Interp
  m : Wave 2
  g : 𝓡 → 𝓡
  main : Active tTurn tReset m (e 210)
  pilot : Pilot g

namespace Setup
variable [Capacity]
variable (w : Setup)

/-- Side pulse before any pause modification. -/
def basic : Wave 2 := fun t => VJet.clinear 2 (gen w.g t)

def error (t : 𝓡) (x : AsymptoticVector3) :=
  VJet.ceval (w.i.leak rad (w.m t, w.basic t)) (rad⁻¹ • x)

/-- The tiny wind: pull back to the moving frame; the linear part cancels. -/
def lifted (b : Wind) : Wind :=
  fun t z =>
    let x := frame w.g t *ᵥ z
    (frame w.g t)⁻¹ *ᵥ (w.error t x + b t x)

lemma basic_zero {t} (h : gen w.g t = 0) : w.basic t = 0 := by
  simp [basic, h]

section
variable [HarmCol]

lemma basic_linear (t x) : VJet.ceval (w.basic t) x = gen w.g t *ᵥ x :=
  VJet.ceval_clinear (d := 2) (by decide) (gen_symm _ _) (trace_gen _ _) _

lemma velocity_eq (b t x) :
    w.i.velocity w.m w.basic b t x = gen w.g t *ᵥ x + (w.error t x + b t x) := by
  unfold Interp.velocity Interp.pulse error
  have h := w.i.side rad (w.m t, w.basic t) (rad⁻¹ • x)
  rw [smul_inv_smul₀ rad_ne] at h
  rw [h, basic_linear, add_assoc]

lemma div_error (t x) : cdiv univ (w.error t) x = 0 := by
  unfold error
  rw [← trace_jacobianWithin, jacobianWithin_comp_smul,
    Matrix.trace_smul, trace_jacobianWithin, VJet.cdiv_ceval, smul_zero]

end

variable [FarApart]

lemma basic_active : Active tTurn tDepart w.basic (e 182) where
  reg := (regular_gen w.pilot).clm _
  jet t := by
    have h := (jet_gen w.pilot t).clm (VJet.clinear 2)
    refine (h.mono (by trop [VJet.norm_clinear 2])).mono_set ?_
    intro v hv
    change ‖v‖ ≤ (e 184)⁻¹
    trop [mem_closedBall_zero_iff.mp hv]
  supp h := gen_supp _ fun hz => h (w.basic_zero hz)

lemma leak_bound (t) : ‖w.i.leak rad (w.m t, w.basic t)‖ ≤ (e 182)⁻¹ := by
  trop [w.i.leak_cost (r := rad) (by trop), w.main.norm_le t, w.basic_active.norm_le t]

lemma frame_into (t) : MapsTo (fun z => frame w.g t *ᵥ z) Patch.B swBall :=
  fun z hz => mem_ball_zero_iff.mpr
    ((norm_mulVec_le _ _).trans_lt (by trop [norm_frame w.pilot t, mem_ball_zero_iff.mp hz]))

lemma lifted_disc {b} (hb : BreezeDisc b) (t) (ht : t ∈ window) (z) (hz : z ∈ Patch.B) :
    Disc (fun u => w.lifted (b u) t z) :=
  (Disc.const _).mulVec
    ((Disc.const _).add (hb _ (window_sub ht) _ (w.frame_into _ hz)))

lemma lifted_lip {b b' D} (h : BreezeDist b b' D) (t) (ht : t ∈ window) (z) (hz : z ∈ Patch.B) :
    ‖w.lifted b t z - w.lifted b' t z‖ ≤ e 195 ^ 2 * D := by
  dsimp only [lifted]
  rw [← Matrix.mulVec_sub, add_sub_add_left_eq_sub]
  exact norm_mulVec_le_of_le (norm_frame_inv w.pilot t)
    (h _ (window_sub ht) _ (w.frame_into _ hz))

variable [HarmCol]

lemma traj_actual {b y} (hy : CTraj (w.lifted b) y window) :
    CTraj (w.i.velocity w.m w.basic b) (fun t => frame w.g t *ᵥ y t) window where
  ni := ((regular_frame w.pilot).ni.mono (subset_univ _)).mulVec hy.ni
  deriv t ht := by
    rw [velocity_eq]
    refine (hasDerivWithinAt_cmulVec (cd_frame w.pilot t).hasDerivAt.hasDerivWithinAt
      (hy.deriv t ht)).congr_deriv ?_
    dsimp only [lifted]
    rw [mulVec_inv _ (unit_frame _ _), ← Matrix.mulVec_mulVec]

lemma regular_error : Regular (uncurry w.error) :=
  (VJet.regular_ceval _).after
    ((((w.main.reg.prod w.basic_active.reg).clm (w.i.leak rad)).after RegularOn.id.fst).prod
      ((RegularOn.const rad⁻¹).smul RegularOn.id.snd))

lemma error_slice (t) : Regular (w.error t) :=
  w.regular_error.after ((RegularOn.const t).prod RegularOn.id)

lemma lifted_ni {b} (hb : Breeze b) :
    NearlyInternalOn (uncurry (w.lifted b)) (window ×ˢ Patch.B) := by
  let S := window ×ˢ Patch.B
  have hf : NearlyInternalOn (fun q => frame w.g q.1 *ᵥ q.2) S :=
    ((regular_frame w.pilot).ni.after NearlyInternalOn.id.fst).mulVec NearlyInternalOn.id.snd
  exact ((regular_frame_inv w.pilot).ni.after NearlyInternalOn.id.fst).mulVec
    (((w.regular_error.ni.mono (subset_univ _)).add hb.ni).comp (NearlyInternalOn.id.fst.prod hf)
      (fun _ h => ⟨window_sub h.1, w.frame_into _ h.2⟩))

lemma reg_lifted {b} (hb : Breeze b) (t) (ht : t ∈ window) :
    RegularOn (w.lifted b t) Patch.B := by
  have h := ((w.error_slice t).mono (subset_univ _)).add (hb.reg t (window_sub ht))
  exact (RegularOn.const _).mulVec
    (h.comp ((RegularOn.const (frame w.g t)).mulVec RegularOn.id) (w.frame_into t))

lemma div_lifted {b} (hb : Breeze b) (t) (ht : t ∈ window) (z) (hz : z ∈ Patch.B) :
    cdiv univ (w.lifted b t) z = 0 := by
  have hx := w.frame_into t hz
  have hb' := (hb.reg t (window_sub ht)).regAt (isOpen_ball.mem_nhds hx)
  have he := (w.error_slice t).regAt (x := frame w.g t *ᵥ z) Filter.univ_mem
  refine (cdiv_wrap (f := w.error t + b t) (he.add hb') (unit_frame _ _)).trans ?_
  exact (he.cdiv_add hb').trans (by rw [div_error, hb.div _ (window_sub ht) _ hx, add_zero])

lemma jet_lifted {b} (hb : Breeze b) (t) (ht : t ∈ window) (z) (hz : z ∈ Patch.B) :
    JetBound Patch.E (w.lifted b t) z tinySize := by
  have hid := JetBound.id_closedBall (mem_ball_zero_iff.mp hz).le
  have hf : JetBound Patch.E (fun z => frame w.g t *ᵥ z) z (wi 0.2) :=
    ((JetBound.const _).mulVec hid).mono (by trop [norm_frame w.pilot t])
  have hh := hb.jet _ (window_sub ht) _ (w.frame_into t hz)
  have hb' := hh.comp (hf.map.mono (fun _ hv =>
    mem_closedBall_zero_iff.mpr (le_trans hv (by trop))))
  have hs : JetBound Patch.E (fun z => rad⁻¹ • (frame w.g t *ᵥ z)) z 1 :=
    ((JetBound.const _).smul hf).mono (by trop)
  have he := (VJet.cjet_ceval_unit (w.i.leak rad (w.m t, w.basic t)) hs.norm).comp_ball
    (f := fun z => rad⁻¹ • (frame w.g t *ᵥ z)) hs
  have h := (JetBound.const (frame w.g t)⁻¹).mulVec (he.add hb')
  exact h.mono (by trop [norm_frame_inv w.pilot t, w.leak_bound t])

lemma tiny {b} (hb : Breeze b) : Tiny.Good window Patch.B 1 tinySize (w.lifted b) where
  nonneg := by trop
  small := by trop
  stable hx h := mem_ball_zero_iff.mpr (um_pass_lt h (mem_ball_zero_iff.mp hx))
  interval := ordConnected_Icc
  time ht hn := (hn ⟨(enter_pos.trans watch.enter_turn).le.trans ht.1,
    (window_sub ht).2.trans watch.back_one.le⟩).elim
  ni := w.lifted_ni hb
  reg := w.reg_lifted hb
  jet := w.jet_lifted hb

/-! ### Two-time maps in frame coordinates

In particular we can walk forward from the left to the start of
the pause (`arrive`), and backward from the right to the end of the
pause (`leave`). So set our patch `target`: from pause start, walk
back to the left; identify left and right endpoints; use `leave`.
-/

abbrev walk (b) := Tiny.step (w.lifted b)

abbrev arrive (b) := w.walk b tTurn tPatch
abbrev leave (b) := w.walk b tDepart tEnd

def target (b) := w.leave b ∘ w.walk b tPatch tTurn

variable {b : Wind} {q t : 𝓡}

lemma calm (hb : Breeze b) (hq : q ∈ window) (ht : t ∈ window) : Calm (w.walk b q t) :=
  fun _ => (w.tiny hb).step_jet hq ht

lemma slice (hb : Breeze b) (hq : q ∈ window) (ht : t ∈ window) : Patch.Plate (w.walk b q t) :=
  Patch.plate_step (w.tiny hb) (w.div_lifted hb) hq ht

lemma target_ok (hb : Breeze b) : Patch.Target (w.target b) Scene.tau := by
  have hs := w.slice hb patch_mem window_left
  have hm := (w.tiny hb).step_mapsTo patch_mem window_left
  have hs' := (w.slice hb window_right end_mem).comp hs hm
  have hc := (w.calm hb window_right end_mem).comp (w.calm hb patch_mem window_left) hs hm
  exact ⟨hs'.reg, fun z hz => (hc z hz).mono (by trop), hs'.det⟩

lemma target_lip {b' D} (hb : Breeze b) (hb' : Breeze b') (h : BreezeDist b b' D)
    {z} (hz : z ∈ Patch.B) :
    ‖w.target b z - w.target b' z‖ ≤ e 195 ^ 2 * D := by
  have hv := w.tiny hb
  have hv' := w.tiny hb'
  have hx := hv.step_mapsTo patch_mem window_left hz
  have hx' := hv'.step_mapsTo patch_mem window_left hz
  have hd := w.lifted_lip h
  exact um_trans (hv.lip_step hv' hd window_right end_mem hx)
    ((hv'.step_nonexpanding window_right end_mem hx hx').trans
      (hv.lip_step hv' hd patch_mem window_left hz))

lemma target_disc {b} (hb : ∀ u : 𝓡, ‖u‖ < 1 → Breeze (b u)) (hd : BreezeDisc b)
    {z} (hz : z ∈ Patch.B) :
    Disc (fun u => w.target (b u) z) := by
  have hv u hu := w.tiny (hb u hu)
  have hf := w.lifted_disc hd
  have hp := Tiny.disc_step hv hf patch_mem window_left hz
  have hm u hu := (hv u hu).step_mapsTo patch_mem window_left hz
  have h := Tiny.varying_step hv hf window_right end_mem hp 0 hm
    (fun u hu => by simpa using (mem_ball_zero_iff.mp (hm u hu)).le)
  simpa only [sub_add_cancel] using! h.disc.add hp

end Setup

/-! ## Exact patch bridge and the command rule -/

variable [FarApart]

/-- Check the patch scaling. On the pause, the frame is exactly
`patchRad` times identity, so patch coordinates are already
frame coordinates (ignoring the time change). -/
lemma scene : Scene tPatch tEnd patchRad where
  rlo := by trop
  rhi := by trop
  lt := patch_end
  time := pause_sub.trans window_sub
  len := by rw [pause_len]; trop

namespace Setup
variable [Capacity]
variable [HarmCol] (w : Setup)

def bg (b : Wind) := Scene.toPatch tPatch tEnd patchRad b

abbrev err := Scene.err tPatch tEnd patchRad w.i
abbrev problem := Patch.Steering w.err Scene.tau

variable (P : w.problem)

/-- Pulse from steering to `target` on the pause. -/
def input (b) := P.control (bg b) (w.target b)

/-- Sole modification for exact reset, in side units. -/
def extra (b) := Scene.push tPatch tEnd patchRad (w.input P b)

/-- Final side pulse. -/
def control (b) (t) := w.basic t + w.extra P b t

abbrev field (b) := w.i.velocity w.m (w.control P b) b

variable {b : Wind}

lemma realize (hb : Breeze b) :
    ∃ G, Patch.Realizes w.err (bg b) (w.target b) (w.input P b) G :=
  P.solves (scene.background hb) (w.target_ok hb)

lemma control_disc {b} (hb : ∀ u : 𝓡, ‖u‖ < 1 → Breeze (b u)) (hd : BreezeDisc b) (t) :
    Disc (fun u => w.control P (b u) t) := by
  have h : ∀ t, Disc (fun u => w.input P (b u) t) :=
    P.disc (fun u => bg (b u)) (fun u => w.target (b u))
      (fun _ hu => ⟨scene.background (hb _ hu), w.target_ok (hb _ hu)⟩)
      (scene.background_disc hd) (fun _ hx => w.target_disc hb hd hx)
  exact (Disc.const _).add (Scene.push_disc (c := fun u => w.input P (b u)) h t)

lemma field_pause {t} (ht : t ∈ pause) (x) :
    w.field P b t x = w.i.velocity 0 (w.extra P b) b t x := by
  have h := w.basic_zero (gen_pause _ ht)
  have hm := w.main.after (reset_patch.le.trans ht.1)
  unfold field Interp.velocity Interp.pulse
  simp only [hm, control, h, zero_add, Pi.zero_apply]

variable [HarmColShift]

lemma extra_active (hb : Breeze b) :
    Active tPatch tEnd (w.extra P b) (e 182) := by
  obtain ⟨_, h⟩ := w.realize P hb
  exact scene.active h.pulse zero_lt_one (by trop)

lemma pure (hb : Breeze b) {t} (ht : t ∉ Ioo tPatch tEnd) : w.control P b t = w.basic t := by
  rw [control, (w.extra_active P hb).eq_zero ht, add_zero]

lemma early (hb : Breeze b) {t} (ht : t ≤ tReset) : w.control P b t = w.basic t :=
  w.pure P hb (fun h => (ht.trans reset_patch.le).not_gt h.1)

lemma control_active (hb : Breeze b) :
    Active tTurn tDepart (w.control P b) (e 182) :=
  w.basic_active.add ((w.extra_active P hb).widen turn_patch.le end_depart.le)

lemma control_lip {b' D} (hb : Breeze b) (hb' : Breeze b') (hd : BreezeDist b b' D) (t) :
    ‖w.control P b t - w.control P b' t‖ ≤ e 182 * D := by
  have hD : 0 ≤ D := (norm_nonneg _).trans
    (hd _ (window_sub window_left) 0 (mem_ball_self zero_lt_one))
  have h (t) : ‖w.input P b t - w.input P b' t‖ ≤ (e 194 * D) / Scene.tau ^ 2 :=
    P.lip (scene.background hb) (w.target_ok hb)
      (scene.background hb') (w.target_ok hb')
      (fun _ ht _ hx => scene.background_lip hd ht hx)
      (fun _ hx => (w.target_lip hb hb' hd hx).trans (by trop [hD])) t
  rw [control, control, add_sub_add_left_eq_sub]
  exact (scene.push_lip h t).trans (by trop [hD])

/-! ### Glue in the pause action

* `off`: Either side of the pause, still following the tiny dynamics.
* `bridge`: Using the patch tracks on the pause.
-/

lemma off (hb : Breeze b) {I} (hi : I ⊆ window)
    (ho : ∀ t ∈ I, t ∉ Ioo tPatch tEnd) {q} (hq : q ∈ window) :
    Path w.g (w.field P b) I (w.walk b q) where
  ni := (w.tiny hb).step_ni.comp ((NearlyInternalOn.const _).prod NearlyInternalOn.id)
    (fun _ h => ⟨hq, hi h.1, h.2⟩)
  slice _ ht := w.slice hb hq (hi ht)
  calm _ ht _ := w.calm hb hq (hi ht)
  traj z hz := by
    refine ((w.traj_actual ((w.tiny hb).traj hq hz)).mono hi).congr_field ?_
    intro t ht
    unfold field Interp.velocity Interp.pulse
    rw [w.pure P hb (ho _ ht)]

lemma bridge (hb : Breeze b) :
    Connect w.g (w.field P b) tPatch tEnd (w.arrive b) (w.leave b) := by
  obtain ⟨G, hG⟩ := w.realize P hb
  have hm := (w.tiny hb).step_mapsTo window_left patch_mem
  have ha := w.slice hb window_left patch_mem
  refine ⟨fun t z => G (untick tPatch tEnd t) (w.arrive b z), ?_, ?_, ?_⟩
  · exact {
      ni := hG.chart.ni.comp
        (((ni_untick _ _).after NearlyInternalOn.id.fst).prod
          (ha.reg.ni.comp NearlyInternalOn.id.snd (fun _ h => h.2)))
        (fun _ h => ⟨untick_mem patch_end h.1, hm h.2⟩)
      slice := fun _ ht => (hG.chart.plate _ (untick_mem patch_end ht)).comp ha hm
      calm := fun _ ht hn => (hn ht).elim
      traj := fun z hz => by
        refine CTraj.congr_field (v := w.i.velocity 0 (w.extra P b) b) ?_
          (fun _ ht => w.field_pause P ht _)
        apply (ctraj_tick patch_end).mp
        refine (scene.traj w.i (b := b) (hG.tracks _ (hm hz))).congr ?_
        intro t ht
        dsimp only
        rw [untick_tick patch_end, frame_pause _ (tick_mem patch_end.le ht),
          Matrix.smul_mulVec, Matrix.one_mulVec]
    }
  · intro z hz
    dsimp only
    rw [untick_left]
    exact hG.chart.start (hm hz)
  · intro z hz
    dsimp only
    rw [untick_right patch_end]
    refine (hG.end_eq (hm hz)).trans ?_
    exact congrArg (w.leave b) ((w.tiny hb).back window_left patch_mem hz)

lemma connect (hb : Breeze b) : Connect w.g (w.field P b) tTurn tDepart id id := by
  have L : Connect w.g (w.field P b) tTurn tPatch id (w.arrive b) :=
    ⟨_, w.off P hb (Icc_subset_Icc le_rfl patch_depart.le) (fun _ ht hp => hp.1.not_ge ht.2)
      window_left, fun _ hz => (w.tiny hb).start window_left hz, fun _ _ => rfl⟩
  have R : Connect w.g (w.field P b) tEnd tDepart (w.leave b) id :=
    ⟨_, w.off P hb (Icc_subset_Icc end_mem.1 le_rfl) (fun _ ht hp => hp.2.not_ge ht.1)
      window_right, fun _ _ => rfl, fun _ hz => (w.tiny hb).start window_right hz⟩
  exact (L.trans (w.bridge P hb) turn_patch.le patch_end.le).trans R end_mem.1 end_depart.le

lemma plays (hb : Breeze b) : Plays w.i w.m w.g b (w.control P b) where
  active := w.control_active P hb
  form := by
    refine ⟨VJet.clinear 2, VJet.norm_clinear _, fun t ht => ?_⟩
    rw [w.early P hb (scan_hi ht), ← gen_scan w.pilot ht]
    exact ⟨rfl, w.basic_linear t⟩
  motion := (w.connect P hb).motion w.pilot

lemma result : Nonempty (Rule w.i w.m w.g) := by
  obtain ⟨steering⟩ := Patch.steer (scene.good w.i)
  exact ⟨{
    control := w.control steering
    plays := w.plays steering
    fixed := fun hb hb' _ ht => (w.early steering hb ht).trans (w.early steering hb' ht).symm
    lip := w.control_lip steering
    disc := w.control_disc steering
  }⟩

end Setup
end

/-- Play the shear sweep and exact reset. Needs an interpolation
operator, a simultaneous main pulse and a sweep pilot. -/
public theorem play [Scale] [Params] [FarApart] [Capacity]
    [HarmCol] [HarmColShift]
    (i : Interp) {m g} (hm : Active tTurn tReset m (e 210)) (hg : Pilot g) :
    Nonempty (Rule i m g) :=
  Setup.result ⟨i, _, _, hm, hg⟩

end HarmonicTransfer.TwoRegionControl.Shear

end

end OAI.MathematicalPhysics.NavierStokes
