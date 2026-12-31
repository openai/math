module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.BasicsAndNominalTransport
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.BoxCoordinateEstimates
import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Landing on a new height profile

Geometry is accurate on the inner disks only. We pick a leading term
and cut off *just the oscillation of the remainder*. This gives literal
whole-space bounds for use in trim: no quotient by functions supported
far away, nor do we need compositions that cut off anew after every
nominal propagation.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set Metric Function

/-!
## Near-identity maps in the stitching

`Sway` includes the bounds on the map from nominal frame coordinates
to physical space. Its rate is scaled by the height-near-guide length.
Its inverse need not have such bounds: translation across guides need
not be small even compared to the long length of a marked box.
-/

section
variable [Scale]

namespace Stitch

theorem norm_of_dot {x : AsymptoticVector2} (hx : x ⬝ᵥ x ≤ 1) : ‖x‖ ≤ 1 := by
  have h := norm_mono (asymptoticVector_dot_self_nonneg x) hx
  rw [norm_dotProduct_self] at h
  trop [h]

/-- O(2)-equivariance. -/
def Equivariant (F : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ (g : O2) x, F (g.act x) = g.act (F x)

section
variable {A : ℝ} {F J : AsymptoticVector3 → AsymptoticVector3}

theorem Equivariant.comp (h : Equivariant F) (k : Equivariant J) :
    Equivariant (F ∘ J) := by
  intro g x
  rw [comp_apply, k, h]; rfl

theorem Equivariant.backward (h : Equivariant F)
    (hl : LeftInverse J F) (hr : RightInverse J F) : Equivariant J := by
  intro g x
  apply hl.injective
  rw [h, hr, hr]

theorem Equivariant.identity_plus (h : Equivariant F) :
    Equivariant (id + F) := by
  intro g x
  simp [h g x]

theorem Equivariant.axis (h : Equivariant F) (z : 𝓡) :
    hor (F (mk3 0 z)) = 0 := by
  apply O2.eq_zero_of_invariant
  intro t
  change (O2.proper t).act2 (hor _) = _
  rw [← O2.hor_act, ← h, O2.act_mk3, map_zero]

theorem Equivariant.transverse (h : Equivariant F) (hf : Near A F) (x) :
    ‖hor (F x) - hor x‖ ≤ A * ‖hor x‖ := by
  let y := mk3 0 (x 2)
  have e : ‖x - y‖ = ‖hor x‖ := by simp [y, norm_asymptoticVector3 (x - y)]
  have k := (norm_hor_le _).trans (hf.disp.lip x y)
  simpa only [map_sub, Pi.sub_apply, id_eq, y, h.axis, hor_mk3, sub_zero, e] using k

end

variable [Params] {s : Shape}

/-- Displacement budget in bounded Lipschitz norm. -/
abbrev size := de (-1.66)

omit [Scale] in
theorem size_lt : size < 1 := by trop [d_big]

/-- Frame-type bounds (including rigidity at a rate scaled near guides). -/
structure Sway (s : Shape) (R : ℝ) (F : AsymptoticVector3 → AsymptoticVector3) : Prop where
  good : s.Good
  pace : Pace R
  near : Near size F
  equiv : Equivariant F
  ni : NearlyInternal F
  rig : ∀ x, RigOn F (ball x (s.clip x / R))

namespace Sway

variable {R : ℝ} {F : AsymptoticVector3 → AsymptoticVector3}

theorem max (h : Sway s R F) : Sway s maxRate F :=
  { h with
    pace := .max
    rig := fun x => (h.rig x).mono <| ball_subset_ball <|
      div_le_div_of_nonneg_left (Shape.clip_pos h.good x).le h.pace.pos h.pace.hi }

theorem identity (hs : s.Good) (hr : Pace R) : Sway s R id where
  good := hs
  pace := hr
  near := ⟨size_lt, by rw [sub_self]; exact Soft.zero (Real.exp_pos _).le⟩
  equiv _ _ := rfl
  ni := NearlyInternalOn.id
  rig _ := RigOn.id

theorem fine_pos (h : Sway s R F) : 0 < ‖s.m‖ / R :=
  div_pos (m_pos h.good) h.pace.pos

theorem fine (h : Sway s R F) (x) : RigOn F (ball x (‖s.m‖ / R)) :=
  (h.rig x).mono <| ball_subset_ball <|
    div_le_div_of_nonneg_right (m_clip h.good x) h.pace.pos.le

theorem reg (h : Sway s R F) : Regular F :=
  regular_of_rigOn_ball h.fine_pos h.ni h.fine

theorem ni_inv (h : Sway s R F) : NearlyInternal (invFun F) := by
  let U : Set 𝓡 := univ
  have k : Many U (fun _ => invFun F) :=
    Near.ni_inv (fun _ _ => h.near) (Many.fixed h.ni)
  exact k.slice (mem_univ 0)

theorem regular_inv (h : Sway s R F) : Regular (invFun F) :=
  regular_of_rigOn_ball h.fine_pos h.ni_inv fun _ => h.near.rig_inv h.fine_pos (h.fine _)

end Sway

end Stitch
end

/-!
## Extracting guide graphs

Unscaled horizontal projection and its inverse. On the horizontal
disk of interest, equivariance ensures that we can stay on the right
small ball also in families.
-/

section
namespace Stitch

variable [Scale]

/-- Horizontal projection after moving points on the plane at level z. -/
def plain (F : AsymptoticVector3 → AsymptoticVector3) (z : 𝓡)
    (x : AsymptoticVector2) : AsymptoticVector2 := hor (F (mk3 x z))

/-- Base point on the plane mapping (under F) to above a specified location. -/
def foot (F : AsymptoticVector3 → AsymptoticVector3)
    (z : 𝓡) (x : AsymptoticVector2) : AsymptoticVector3 :=
  mk3 (invFun (plain F z) x) z

/-- Phased relative to the original plane. -/
def extract (s : Shape) (F : AsymptoticVector3 → AsymptoticVector3) : Height :=
  fun b x => F (foot F (guideZ b) (s.span • x)) 2 - guideZ b

variable {s : Shape} {F : AsymptoticVector3 → AsymptoticVector3} {A : ℝ}

private theorem dist_plane (z x y) :
    dist (mk3 x z) (mk3 y z) = dist x y := by
  simp [dist_eq_norm, ← mk3_sub]

theorem near_plain (h : Near A F) (z) : Near A (plain F z) := by
  have e (x) : (plain F z - id : AsymptoticVector2 → AsymptoticVector2) x =
    hor ((F - id : AsymptoticVector3 → AsymptoticVector3) (mk3 x z)) := by
    simp [plain]
  refine ⟨h.lt, ?_, ?_⟩
  · intro x
    rw [e]
    exact (norm_hor_le _).trans (h.disp.bound _)
  · intro x y
    rw [e, e, ← map_sub]
    refine (norm_hor_le _).trans ((h.disp.lip _ _).trans ?_)
    simp [← dist_eq_norm, dist_plane]

@[simp] theorem foot_two (F z x) : foot F z x 2 = z := rfl

theorem hor_foot (h : Near A F) (z x) : hor (F (foot F z x)) = x :=
  (near_plain h z).right x

theorem foot_unique (h : Near A F) {y z x} (hz : y 2 = z) (hx : hor (F y) = x) :
    y = foot F z x := by
  have hy : mk3 (hor y) z = y := ext_hor (by simp) hz.symm
  have he : plain F z (hor y) = x := by rw [plain, hy, hx]
  rw [foot, ← he, (near_plain h z).left, hy]

theorem rig_plain (z x) {r : ℝ} (h : RigOn F (ball (mk3 x z) r)) :
    RigOn (plain F z) (ball x r) := by
  have u : RigOn (fun y => mk3 y z) (ball x r) :=
    ((RigOn.id (s := ball x r)).prodMk (.const z)).map pair3.toContinuousLinearMap
  have v := h.comp u (fun y hy => (dist_plane z y _).trans_lt hy)
  exact v.map hor

private theorem rig_over_foot {r} (hr : 0 < r) (h : Near A F)
    (hf : ∀ y, RigOn F (ball y r)) (z x) :
    RigOn (F ∘ foot F z) (ball x r) := by
  have p := near_plain h z
  have u : RigOn (invFun (plain F z)) (ball x r) :=
    p.rig_inv hr (rig_plain _ _ (hf _))
  have w : RigOn (foot F z) (ball x r) :=
    (u.prodMk (.const z)).map pair3.toContinuousLinearMap
  apply (hf (foot F z x)).comp w
  intro y hy
  rw [mem_ball, foot, foot, dist_plane, p.inv.isometry.dist_eq]
  exact hy

/-- Graph uniqueness from one-way inclusion. -/
theorem extract_eq {G : AsymptoticVector3 → AsymptoticVector3} {B : ℝ}
    (hf : Near A F) (hg : Near B G)
    (h : ∀ x, ∃ y : AsymptoticVector3, y 2 = x 2 ∧ F y = G x) :
    extract s F = extract s G := by
  suffices ∀ z x, F (foot F z x) = G (foot G z x) by
    funext b x
    rw [extract, extract, this]
  intro z x
  obtain ⟨y, hy, e⟩ := h (foot G z x)
  rw [foot_two] at hy
  rw [← e, foot_unique hf hy (by rw [e, hor_foot hg])]

theorem radial_extract (h : Near A F) (he : Equivariant F) (b) :
    Radial (extract s F b) := by
  apply Radial.of_invariant
  intro g x
  have e (z y) : g.act (foot F z y) = foot F z (g.act2 y) :=
    foot_unique h (by simp) (by rw [he, O2.hor_act, hor_foot h])
  rw [extract, extract, ← map_smul, ← e, he, O2.act_two]

private theorem inv_dist (h : Near A F) (he : Equivariant F) (z x) :
    dist (invFun (plain F z) x) x ≤ A * ‖x‖ := by
  have p := near_plain h z
  rw [dist_comm, ← p.isometry.dist_eq, p.right, dist_eq_norm]
  simpa [plain] using he.transverse h (mk3 x z)

variable {J : Type} {J₀ : ℕ → Type} [Model J J₀] {U : Set J}

private theorem many_foot {F : J → AsymptoticVector3 → AsymptoticVector3} (h : ∀ j ∈ U, Near A (F j))
    (hf : Many U F) (z) : Many U (fun j => foot (F j) z) := by
  have w : Many U (fun _ y => mk3 y z) :=
    ((Many.arg (U := U) (X := AsymptoticVector2)).prod (.const z)).clm pair3.toContinuousLinearMap
  have p : Many U (fun j => plain (F j) z) :=
    (hf.chain w).clm hor
  have v : Many U (fun j => invFun (plain (F j) z)) :=
    Near.ni_inv (fun j hj => near_plain (h j hj) z) p
  exact w.chain v

variable [Params] {R : ℝ}

theorem many_extract {F : J → AsymptoticVector3 → AsymptoticVector3}
    {s : J → Shape} (h : ∀ j ∈ U, Near A (F j))
    (hf : Many U F) (hs : Batch U s) :
    Height.Bulk U (fun j => extract (s j) (F j)) := by
  intro b
  have m : Many U (fun j (x : AsymptoticVector2) => (s j).span • x) :=
    (Many.param hs.span).smul (Many.arg (X := AsymptoticVector2))
  have w := hf.chain ((many_foot h hf (guideZ b)).chain m)
  exact (w.apply 2).sub (.const _)

theorem rig_extract (hs : s.Good) (hr : 0 < R) (h : Near A F)
    (hf : ∀ y, RigOn F (ball y (‖s.m‖ / R))) (b x) :
    RigOn (extract s F b) (ball x R⁻¹) := by
  have v := rig_over_foot (div_pos (m_pos hs) hr) h hf (guideZ b) (s.span • x)
  have m : RigOn (fun y => s.span • y) (ball x R⁻¹) :=
    (RigOn.const s.span).smul .id
  have hm : MapsTo (fun y => s.span • y) (ball x R⁻¹) (ball (s.span • x) (‖s.m‖ / R)) := by
    intro y hy
    rw [mem_ball, dist_eq_norm, ← smul_sub, norm_smul, hs.norm_span, div_eq_mul_inv,
      ← dist_eq_norm]
    exact mul_lt_mul_of_pos_left hy (m_pos hs)
  exact ((v.comp m hm).apply 2).sub (.const _)

namespace Sway

theorem ni_extract (h : Sway s R F) (b) : NearlyInternal (extract s F b) :=
  (many_extract (U := (univ : Set 𝓡)) (fun _ _ => h.near)
    (Many.fixed h.ni) (Batch.fixed h.good) b).slice (mem_univ 0)

theorem graph_rig (h : Sway s R F) (b x) :
    RigOn (extract s F b) (ball x R⁻¹) :=
  rig_extract h.good h.pace.pos h.near h.fine b x

end Sway

/-- Vertical displacement at the guide, ignoring horizontal response. -/
def traceHeight (s : Shape) (F : AsymptoticVector3 → AsymptoticVector3) : Height :=
  fun b x => F (atGuide s.span b x) 2 - guideZ b

/-- Cost of the horizontal correction. -/
theorem Sway.extract_error (h : Sway s R F) (b) {x} (hx : ‖x‖ ≤ 1) :
    ‖extract s F b x - traceHeight s F b x‖ ≤ ‖s.m‖ * de (-1.77) := by
  let y := s.span • x
  let u := foot F (guideZ b) y
  let v := atGuide s.span b x
  change ‖(F u 2 - u 2) - (F v 2 - v 2)‖ ≤ _
  refine (norm_le_pi_norm ((F u - u) - (F v - v)) 2).trans
    ((h.near.disp.lip u v).trans ?_)
  have hy : ‖y‖ ≤ ‖s.m‖ := by trop [h.good.norm_span, hx]
  have hd : dist u v ≤ size * ‖y‖ := by
    unfold u v foot atGuide
    rw [dist_plane]
    exact inv_dist h.near h.equiv _ y
  rw [dist_eq_norm] at hd
  trop [hd, d_big, hy]

variable [FarApart]

private theorem disc_over_foot {F : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (h : ∀ w, ‖w‖ < 1 → Sway s R (F w)) (dh : ∀ x, Disc fun w => F w x)
    (z) {y} (hy : ‖y‖ ≤ ‖s.m‖) :
    Disc (fun w => F w (foot (F w) z y) 2 - z) := by
  have hy' w (hw : ‖w‖ < 1) :
      invFun (plain (F w) z) y ∈ ball y (‖s.m‖ / R) :=
    (inv_dist (h w hw).near (h w hw).equiv z y).trans_lt (by
      trop [hy, (h w hw).pace.pos, (h w hw).pace.hi, m_pos (h w hw).good, d_big])
  have dp : Disc (fun w => invFun (plain (F w) z) y) :=
    Near.disc_inv (h 0 (by simp)).fine_pos (fun w hw => near_plain (h w hw).near z)
      (fun w hw => rig_plain z y ((h w hw).fine _))
      (fun _ _ => (dh _).map hor) (.const y) hy'
  have du : Disc (fun w => foot (F w) z y) :=
    (dp.prodMk (.const z)).map pair3.toContinuousLinearMap
  have d := disc_diag_of_rigOn (f := fun w => F w - (id : AsymptoticVector3 → AsymptoticVector3))
    (fun w hw => ((h w hw).fine (mk3 y z)).sub .id)
    (fun x _ => (dh x).sub (.const x))
    (fun w hw x _ => (h w hw).near.disp.bound x) du
    (fun w hw => (dist_plane z _ y).trans_lt (hy' w hw))
  simpa only [Pi.sub_apply, id_eq, foot_two] using d.apply 2

/-- Analyticity needed only on the inner argument disk. -/
theorem disc_extract {F : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (h : ∀ w, ‖w‖ < 1 → Sway s R (F w)) (dh : ∀ x, Disc fun w => F w x)
    (b) {x} (hx : ‖x‖ ≤ 1) :
    Disc (fun w => extract s (F w) b x) :=
  disc_over_foot h dh (guideZ b) (y := s.span • x)
    (by trop [hx, (h 0 (by simp)).good.norm_span])

end Stitch
end

namespace Stitch
variable [Scale]

/-! ## Cutoffs -/

/-- Unit-rate cutoff on the line, supported in [-1, 1]. -/
abbrev band : 𝓡 → 𝓡 := ccut 1

/-- Radial cutoff on the disk. -/
def mask : AsymptoticVector2 → 𝓡 := rCut 2 2

private theorem band_bound (x) : ‖band x‖ ≤ 1 := (cjet_ccut zero_lt_one x).norm

private theorem band_zero_of_norm {x : 𝓡} (hx : 1 < ‖x‖) : band x = 0 :=
  ccut_eq_zero_of_lt zero_lt_one (by simpa)

private theorem rig_band (x) : RigOn band (ball x 1) :=
  rigOn_ball_of_cjet zero_lt_one ((regular_ccut _).mono (subset_univ _)) fun y _ =>
    (cjet_ccut zero_lt_one y).mono_set fun _ hv => by
      simp only [mem_ofPred_eq, norm_one]
      exact le_max_of_le_right hv

private theorem ni_mask : NearlyInternal mask := (regular_rCut _ _).ni

private theorem mask_one {x} (hx : x ⬝ᵥ x ≤ 1 / 2) : mask x = 1 :=
  rCut_one (by linarith)

private theorem mask_support {x} (hx : mask x ≠ 0) : x ⬝ᵥ x ≤ 1 := by
  by_contra! h
  exact hx (rCut_zero (by linarith))

private theorem jet_mask (x) : JetBound {v | ‖v‖ ≤ 1} mask x 1 :=
  cjet_rCut (by simp) (by norm_num) (by simp) x

private theorem rig_mask (x) : RigOn mask (ball x 1) :=
  rigOn_ball_of_cjet zero_lt_one ((regular_rCut _ _).mono (subset_univ _)) fun y _ => jet_mask y

/-! ## Output height -/

/-- Cut off the oscillation around axis. -/
def cutoff (f : Height) : Height :=
  fun b x => f b 0 + mask x * (f b x - f b 0)

/-- New height profile: agree with the extracted graph on the inner disk
and elsewhere privilege the global leading term. -/
def ashore (s : Shape) (F : AsymptoticVector3 → AsymptoticVector3) (lead : Height) : Height :=
  lead + cutoff (extract s F - lead)

theorem ashore_eq {x} (hx : x ⬝ᵥ x ≤ 1 / 2) (s F lead b) :
    ashore s F lead b x = extract s F b x := by
  simp [ashore, cutoff, mask_one hx]

variable [Params]

/-- Graph-height error budget. -/
abbrev graphGain := de (-1.77)

/-- Height adjustment criterion. F would usually be available at the
full pace R; here we only need this of its graph. -/
structure Landing (s : Shape) (R : ℝ)
    (F : AsymptoticVector3 → AsymptoticVector3) (lead : Height) : Prop where
  pace : Pace R
  sway : Sway s maxRate F
  profile : Height.Fits ‖s.m‖ R hBroad lead
  rig : ∀ b x, RigOn (extract s F b) (ball x R⁻¹)
  center : ∀ b, ‖traceHeight s F b 0 - lead b 0‖ ≤ graphGain
  osc : ∀ b x, x ⬝ᵥ x ≤ 1 →
    ‖(traceHeight s F b x - lead b x) - (traceHeight s F b 0 - lead b 0)‖ ≤ ‖s.m‖ * graphGain

variable {s : Shape} {R : ℝ}

namespace Landing
variable {F : AsymptoticVector3 → AsymptoticVector3} {lead : Height}

omit [Params] in
private theorem cutoff_level {m A : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) (hr : 1 ≤ R)
    {f : Height} (b : Bool)
    (nf : NearlyInternal (f b)) (rf : ∀ x, RigOn (f b) (ball x R⁻¹)) (ef : Radial (f b))
    (hc : ‖f b 0‖ ≤ A) (ho : ∀ x, x ⬝ᵥ x ≤ 1 → ‖f b x - f b 0‖ ≤ m * A) :
    Level m R A (cutoff f b) := by
  have ha := (norm_nonneg _).trans hc
  have hv x : ‖mask x * (f b x - f b 0)‖ ≤ m * A := by
    rcases eq_or_ne (mask x) 0 with h | h
    · rw [h, zero_mul, norm_zero]
      exact mul_nonneg hm ha
    · have hb : ‖mask x‖ ≤ 1 := (jet_mask x).norm
      exact um_mul_left hb (ho x (mask_support h))
  exact {
    ni := (NearlyInternalOn.const (f b 0)).add (ni_mask.mul (nf.sub (.const (f b 0))))
    rig := fun x =>
      have k := (rig_mask x).mono (ball_subset_ball (inv_le_one_of_one_le₀ hr))
      (RigOn.const (f b 0)).add (k.mul ((rf x).sub (.const (f b 0))))
    radial := fun x y e => by rw [cutoff, cutoff, mask, rCut, rCut, e, ef x y e]
    bound := fun x => by rw [cutoff]; trop [hc, hv x, ha, hm, hm']
    osc := fun x => by simpa [cutoff] using hv x
  }

theorem error (h : Landing s R F lead) :
    Height.Fits ‖s.m‖ R graphGain (ashore s F lead - lead) := by
  rw [ashore, add_sub_cancel_left]
  intro b
  have hl := h.profile b
  have hf := h.sway
  let f := extract s F - lead
  let r x := traceHeight s F b x - lead b x
  have he {x} (hx : ‖x‖ ≤ 1) : ‖f b x - r x‖ ≤ ‖s.m‖ * graphGain := by
    simpa [f, r] using hf.extract_error b hx
  have he0 := he (x := 0) (by simp)
  refine cutoff_level (norm_nonneg _) hf.good.m_le h.pace.lo (f := f) b
    ((hf.ni_extract b).sub hl.ni)
    (fun x => (h.rig b x).sub (hl.rig x)) ?_ ?_ ?_
  · intro x y e
    simp only [f, Pi.sub_apply, radial_extract (s := s) hf.near hf.equiv b x y e, hl.radial x y e]
  · have hc : ‖r 0‖ ≤ graphGain := h.center b
    exact um_stay hc (he0.trans (mul_le_of_le_one_left (Real.exp_pos _).le hf.good.m_le))
  · intro x hx
    have ho : ‖r x - r 0‖ ≤ ‖s.m‖ * graphGain := h.osc b x hx
    exact um_trans (he (norm_of_dot hx)) (um_trans' ho he0)

theorem fits (h : Landing s R F lead) :
    Height.Fits ‖s.m‖ R hBroad (ashore s F lead) :=
  sub_add_cancel (ashore s F lead) lead ▸
    (h.error.mono (norm_nonneg _) (by trop [d_big])).add h.profile

end Landing

theorem many_ashore {J : Type} {J₀ : ℕ → Type} [Model J J₀] {U : Set J}
    {s : J → Shape} {F : J → AsymptoticVector3 → AsymptoticVector3} {lead : J → Height}
    (h : ∀ j ∈ U, Landing (s j) R (F j) (lead j)) (hs : Batch U s)
    (hf : Many U F) (hl : Height.Bulk U lead) :
    Height.Bulk U (fun j => ashore (s j) (F j) (lead j)) := by
  intro b
  have e := many_extract (fun j hj => (h j hj).sway.near) hf hs b
  have n : Many U (fun j => (extract (s j) (F j) - lead j : Height) b) :=
    e.sub (hl b)
  have c := n.chain (Many.fixed (NearlyInternalOn.const (X := AsymptoticVector2) 0))
  exact (hl b).add (c.add ((Many.fixed ni_mask).mul (n.sub c)))

theorem plot_ashore [FarApart] {F : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {lead : 𝓡 → Height}
    (h : ∀ z, ‖z‖ < 1 → Landing s R (F z) (lead z))
    (hf : ∀ x, Disc fun z => F z x) (hl : Height.Plot lead) :
    Height.Plot (fun z => ashore s (F z) (lead z)) := by
  intro b x
  let f z := extract s (F z) - lead z
  have d {x} (hx : ‖x‖ ≤ 1) : Disc (fun z => f z b x) :=
    (disc_extract (fun z hz => (h z hz).sway) hf b hx).sub (hl b x)
  have d0 := d (x := 0) (by simp)
  suffices k : Disc (fun z => mask x * (f z b x - f z b 0)) from
    (hl b x).add (d0.add k)
  rcases eq_or_ne (mask x) 0 with e | e
  · rw [e]; simp only [zero_mul]; exact Disc.const _
  · exact (Disc.const _).mul ((d (norm_of_dot (mask_support e))).sub d0)

end Stitch

/-! ## The frame at home

A single height on each of two planes. Extend to a displacement.
Keep the constant-height part on a wide band, and the oscillation
on an `m`-wide band.
-/

namespace Stitch
variable [Scale]

namespace Extend

def gap (b : Bool) (x : AsymptoticVector3) : 𝓡 := x 2 - guideZ b

/-- Constant-height part with cutoff. -/
def base (h : Height) (b : Bool) (x : AsymptoticVector3) : 𝓡 :=
  band (gap b x) * h b 0

/-- Finer part (also cut off on the patch scale `m`). -/
def detail (s : Shape) (h : Height) (b : Bool) (x : AsymptoticVector3) : 𝓡 :=
  band (gap b x) * (band (s.m⁻¹ * gap b x) * (h b (s.span⁻¹ • hor x) - h b 0))

def part (s : Shape) (h : Height) (b : Bool) : AsymptoticVector3 → 𝓡 :=
  base h b + detail s h b

def both (s : Shape) (h : Height) : AsymptoticVector3 → 𝓡 :=
  part s h true + part s h false

end Extend

open Extend

/-- Extend guide heights to a displacement. -/
def extension (s : Shape) (h : Height) (x : AsymptoticVector3) : AsymptoticVector3 :=
  both s h x • asymptoticUnitVec 2

/-- Frame at home (map to physical coordinates) for the given height. -/
def home (s : Shape) (h : Height) : AsymptoticVector3 → AsymptoticVector3 :=
  id + extension s h

variable {s : Shape} {h : Height}

theorem home_zero (s : Shape) : home s 0 = id := by
  funext x
  simp [home, extension, both, part, base, detail]

theorem disc_extension {h : 𝓡 → Height} (dh : Height.Plot h) (s x) :
    Disc fun z => extension s (h z) x := by
  have p (b) : Disc (fun z => part s (h z) b x) := by
    have a := Disc.const (band (gap b x))
    have k := Disc.const (band (s.m⁻¹ * gap b x))
    exact (a.mul (dh b 0)).add (a.mul (k.mul ((dh b _).sub (dh b 0))))
  exact ((p true).add (p false)).smul (.const _)

theorem disc_home {h : 𝓡 → Height} (dh : Height.Plot h) (s x) :
    Disc fun z => home s (h z) x :=
  (Disc.const x).add (disc_extension dh s x)

theorem equiv_extension (hh : ∀ b, Radial (h b)) :
    Equivariant (extension s h) := by
  intro g x
  have e (b) : part s h b (g.act x) = part s h b x := by
    simp only [part, Pi.add_apply, base, detail, gap, O2.hor_act, O2.act_two,
      ← map_smul, (hh b).invariant]
  simp [extension, both, e, asymptoticUnitVec_two]

variable [Params]

theorem extension_guide (hs : s.Good) (h b x) :
    extension s h (atGuide s.span b x) = h b x • asymptoticUnitVec 2 := by
  have k : band 0 = 1 := ccut_eq_one zero_lt_one (by norm_num)
  have p : part s h b (atGuide s.span b x) = h b x := by
    simp [part, base, detail, gap, k, inv_smul_smul₀ hs.span_pos.ne']
  have q : part s h (!b) (atGuide s.span b x) = 0 := by
    have e : band (guideZ b - guideZ (!b)) = 0 := by
      apply ccut_eq_zero zero_lt_one
      cases b <;> norm_num [guideZ, topZ]
    simp [part, base, detail, gap, e]
  rw [extension, both, Pi.add_apply]
  cases b <;> simp_all

theorem home_guide (hs : s.Good) (h b x) :
    home s h (atGuide s.span b x) =
      mk3 (s.span • x) (guideZ b + h b x) := by
  rw [home, Pi.add_apply, id_eq, extension_guide hs, atGuide, smul_asymptoticUnitVec_two,
    ← mk3_add_height]

variable {J : Type} {J₀ : ℕ → Type} [Model J J₀] {U : Set J}

theorem many_extension {s : J → Shape} {h : J → Height} (hs : Batch U s)
    (hh : Height.Bulk U h) : Many U (fun j => extension (s j) (h j)) := by
  have i := Many.arg (U := U) (X := AsymptoticVector3)
  have m := hs.m.inv (fun j hj => (hs.good j hj).m_pos.ne')
  have span := hs.span.inv (fun j hj => (hs.good j hj).span_pos.ne')
  have a : Many U (fun j x => (s j).span⁻¹ • hor x) :=
    (Many.param span).smul (i.clm hor)
  have p (b) : Many U (fun j => part (s j) (h j) b) := by
    have c := (hh b).chain (Many.fixed (NearlyInternalOn.const (X := AsymptoticVector3) 0))
    have g : Many U (fun _ => gap b) := (i.apply 2).sub (.const _)
    have ni_band : NearlyInternal band := (regular_ccut _).ni
    have e := (Many.fixed ni_band).chain g
    have k := (Many.fixed ni_band).chain (g := fun j x => (s j).m⁻¹ * gap b x)
      ((Many.param m).mul g)
    exact (e.mul c).add (e.mul (k.mul (((hh b).chain a).sub c)))
  exact ((p true).add (p false)).smul (.const _)

theorem many_home {s : J → Shape} {h : J → Height} (hs : Batch U s)
    (hh : Height.Bulk U h) : Many U (fun j => home (s j) (h j)) :=
  Many.arg.add (many_extension hs hh)

variable {R : ℝ}

section

omit [Params]

private theorem gap_dist (b x y) :
    dist (gap b y) (gap b x) ≤ dist y x := by
  rw [gap, gap, dist_sub_right, dist_eq_norm, dist_eq_norm]
  exact norm_le_pi_norm (y - x) 2

private theorem rig_gap (b) {V : Set AsymptoticVector3} : RigOn (gap b) V :=
  ((RigOn.id (s := V)).apply 2).sub (.const _)

private theorem rig_outer (b x) :
    RigOn (fun y => band (gap b y)) (ball x 1) :=
  (rig_band _).comp (rig_gap b) (fun y hy => (gap_dist b x y).trans_lt hy)

private theorem rig_base (h b x) :
    RigOn (base h b) (ball x 1) :=
  (rig_outer b x).mul (.const _)

end

/-- Away from both guides the detail vanishes. -/
private theorem detail_zero (hs : s.Good) (h b) {x y}
    (hx : ‖s.m‖ < s.clip x) (hy : dist y x < s.clip x) :
    detail s h b y = 0 := by
  have lo : s.clip x ≤ ‖gap b y‖ := by
    by_contra! he
    have d := (gap_dist b x y).trans_lt hy
    rw [dist_eq_norm] at d
    have k : ‖gap b x‖ < s.clip x := by trop [he, d]
    unfold gap at k
    have e := norm_K_gap_of_lt b (k.trans_le (min_le_right ..))
    unfold Shape.clip Shape.height at k hx
    trop [e, k, hx]
  have hi := band_zero_of_norm (x := s.m⁻¹ * gap b y) (by trop [hx, lo, m_pos hs])
  rw [detail, hi, zero_mul, mul_zero]

private theorem rig_detail (hs : s.Good) (hr : Pace R)
    (hh : Height.Fits ‖s.m‖ R hBroad h) (b x) :
    RigOn (detail s h b) (ball x (s.clip x / R)) := by
  have cr : s.clip x / R ≤ s.clip x := div_le_self (Shape.clip_pos hs x).le hr.lo
  rcases lt_or_ge ‖s.m‖ (s.clip x) with hm | hm
  · exact (RigOn.const 0).congr (fun _ hy =>
      (detail_zero hs h b hm ((mem_ball.mp hy).trans_le cr)).symm)
  let B := ball x (s.clip x / R)
  have c := (rig_outer b x).mono (ball_subset_ball (cr.trans (min_le_right ..)))
  have k : RigOn (fun y => band (s.m⁻¹ * gap b y)) B := by
    apply (rig_band (s.m⁻¹ * gap b x)).comp ((RigOn.const s.m⁻¹).mul (rig_gap b))
    intro y hy
    have d := (gap_dist b x y).trans_lt hy
    rw [mem_ball, dist_eq_norm, ← mul_sub]
    rw [dist_eq_norm] at d
    trop [d, cr, hm, m_pos hs]
  have w : RigOn (fun y => h b (s.span⁻¹ • hor y)) B := by
    apply ((hh b).rig (s.span⁻¹ • hor x)).comp
      ((RigOn.const s.span⁻¹).smul ((RigOn.id (s := B)).map hor))
    intro y hy
    have d : ‖hor (y - x)‖ < s.clip x / R :=
      (norm_hor_le _).trans_lt (by rw [← dist_eq_norm]; exact hy)
    rw [mem_ball, dist_eq_norm, ← smul_sub, ← map_sub]
    trop [d, hm, hs.norm_span, m_pos hs, hr.pos]
  exact c.mul (k.mul (w.sub (.const (h b 0))))

omit [Params] in
theorem soft_of_rig {X Y : Type} [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] [IsUltrametricDist X]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [IsUltrametricDist Y] [CompleteSpace Y]
    {r A B : ℝ} {f : X → Y}
    (hr : 0 < r) (hr' : r ≤ 1)
    (hb : ∀ x, ‖f x‖ ≤ A) (hd : ∀ x, RigOn f (ball x r)) (hle : A / r ≤ B) :
    Soft B f := by
  have ha := (norm_nonneg _).trans (hb 0)
  exact ⟨fun x => (hb x).trans (by trop [hle, hr, hr', ha]), (lip_of_rig hr hb hd).mono hle⟩

private theorem rig_extension (hs : s.Good) (hr : Pace R)
    (hh : Height.Fits ‖s.m‖ R hBroad h) (x) :
    RigOn (extension s h) (ball x (s.clip x / R)) := by
  have le : s.clip x / R ≤ 1 := by trop [hr.lo]
  have p (b) := ((rig_base h b x).mono (ball_subset_ball le)).add (rig_detail hs hr hh b x)
  exact ((p true).add (p false)).smul (.const _)

variable [FarApart]

private theorem soft_part (hs : s.Good) (hr : Pace R)
    (hh : Height.Fits ‖s.m‖ R hBroad h) (b) :
    Soft size (part s h b) := by
  have c x : ‖base h b x‖ ≤ hBroad := um_mul_left (band_bound _) ((hh b).bound 0)
  have d x : ‖detail s h b x‖ ≤ ‖s.m‖ * hBroad :=
    um_mul_left (band_bound _) (um_mul_left (band_bound _) ((hh b).osc _))
  refine (soft_of_rig zero_lt_one le_rfl c (rig_base h b) (by trop [d_big])).add ?_
  refine soft_of_rig (div_pos (m_pos hs) hr.pos) (by trop [hs.m_le, hr.lo]) d
    (fun x => (rig_detail hs hr hh b x).mono (ball_subset_ball ?_)) ?_
  · exact div_le_div_of_nonneg_right (m_clip hs x) hr.pos.le
  · trop [m_pos hs, hr.pos, hr.hi, d_big]

private theorem soft_extension (hs : s.Good) (hr : Pace R)
    (hh : Height.Fits ‖s.m‖ R hBroad h) : Soft size (extension s h) := by
  have hb : Soft size (both s h) :=
    (soft_part hs hr hh true).add (soft_part hs hr hh false)
  constructor
  · intro x
    rw [extension, norm_smul, norm_asymptoticUnitVec, mul_one]
    exact hb.bound x
  · intro x y
    rw [extension, extension, ← sub_smul, norm_smul, norm_asymptoticUnitVec, mul_one]
    exact hb.lip x y

theorem sway_home (hs : s.Good) (hr : Pace R)
    (hh : Height.Fits ‖s.m‖ R hBroad h) : Sway s R (home s h) where
  good := hs
  pace := hr
  near := (soft_extension hs hr hh).near size_lt
  equiv := (equiv_extension (s := s) (fun b => (hh b).radial)).identity_plus
  ni := (many_home (U := (univ : Set 𝓡)) (Batch.fixed hs) (h := fun _ => h)
    (fun b => Many.fixed (hh b).ni)).slice (mem_univ 0)
  rig x := RigOn.id.add (rig_extension hs hr hh x)

end Stitch

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
