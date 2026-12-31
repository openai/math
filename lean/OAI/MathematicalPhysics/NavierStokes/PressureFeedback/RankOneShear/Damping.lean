module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Flow
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.ShearDamping
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Packet


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SpatialIntegral
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.LinearAlgebra.CrossProduct

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

/-! ## Equations on an affine tile -/

namespace TrayCoordinates
open scoped MatRules VectorCost
open Packet

variable (g : TrayCoordinates)

/-- Right hand side for the shearing heat system,
with state w, associated velocity v, and curl forcing f. -/
def rhs (w v f : Field3) : Field3 := fun t x =>
  g.M *ᵥ w t x + dx (g.T t *ᵥ axial g.M) v t x +
    Frame.curl (g.T t) (f t) x + g.σ • Frame.lap (g.T t) (w t) x

structure Scene (w v f : Field3) : Prop where
  joint : RegularOn (uncurry w) (g.I ×ˢ univ)
  vel : ∀ ⦃t⦄, t ∈ g.I → Regular (v t)
  source : ∀ ⦃t⦄, t ∈ g.I → Regular (f t)
  sol : ∀ ⦃t⦄, t ∈ g.I → ∀ x, (Frame.J (g.T t) (v t) x).trace = 0
  low : Band g.I 1 (fun t => Frame.curl (g.T t) (v t) - w t)
  equation : ∀ ⦃t⦄, t ∈ g.I → ∀ x, HasDerivWithinAt (w · x) (g.rhs w v f t x) g.I t

/-- Terminal rate, needed just at tile center. -/
def Damped (w : Field3) : Prop :=
  ∀ A, (∀ x, ‖x‖ ≤ 1 → ‖w g.right x‖ ≤ A) →
    JetBound (dirs (g.R ^ 999)) (w g.right) 0 A

/-!
## Frame symbols on packets

Given test budget B (`Checks`) for f at this k, test its derivatives.
One derivative costs tick (max frequency cost). Replacing derivatives
by multiplication by frequency (and a phase shift), errors enjoy an
extra gain A: at least once the derivative hits only the packet mask.
-/

variable {g} {t : 𝓡} {k : AsymptoticVector3} {m : Mask} {B : ℝ}

abbrev tick (g : TrayCoordinates) (k : AsymptoticVector3) := g.D * ‖k‖

section

variable {f : AsymptoticVector3 → AsymptoticVector3}

lemma ni_cd₂ (hf : Regular f) (v) : NearlyInternal
    (dirDerivWithin univ v (dirDerivWithin univ v f)) :=
  ((hf.cd uniqueDiffOn_univ _).cd uniqueDiffOn_univ _).ni

lemma regular_J (hf : Regular f) (T) : Regular (Frame.J T f) :=
  Bi.mat.reg (hf.cjac uniqueDiffOn_univ) (.const _)

lemma regular_curl (hf : Regular f) (T) : Regular (Frame.curl T f) := Lin.ax.reg (regular_J hf T)

variable (ht : t ∈ g.I) (hf : Regular f) (hb : 0 ≤ B) (h : Checks g.A k f B)
include ht hf hb h

lemma symbol_dirDerivWithin {v} (hv : ‖v‖ ≤ 1) (hm : g.A ≤ m.r * ‖k‖) (p) :
    ‖m.see k p (dirDerivWithin univ (g.T t *ᵥ v) f) -
      (g.K k t ⬝ᵥ v) • m.see k (side p) f‖ ≤
      ‖p‖ * m.fee * (g.tick k / g.A * B) := by
  rw [m.see_dirDerivWithin _ _ hf, K, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose,
    sub_right_comm, sub_self, zero_sub, norm_neg]
  trop [h (m.derive (g.T t *ᵥ v)) hm p, hv, hb, hm, g.norm_T ht]

lemma checks_dirDerivWithin {v} (hv : ‖v‖ ≤ 1) :
    Checks g.A k (dirDerivWithin univ (g.T t *ᵥ v) f) (g.tick k * B) := by
  intro m hm p
  trop [symbol_dirDerivWithin ht hf hb h hv hm p, hb, hv, h m hm (side p), g.K_size k ht]

lemma symbol_two {v} (hv : ‖v‖ ≤ 1) (hm : g.A ≤ m.r * ‖k‖) (p) :
    ‖m.see k p (dirDerivWithin univ (g.T t *ᵥ v) (dirDerivWithin univ (g.T t *ᵥ v) f)) +
      (g.K k t ⬝ᵥ v) ^ 2 • m.see k p f‖ ≤
      ‖p‖ * m.fee * (g.tick k ^ 2 / g.A * B) := by
  have i := checks_dirDerivWithin ht hf hb h hv
  have a := symbol_dirDerivWithin ht (hf.cd uniqueDiffOn_univ _) (by trop [hb]) i hv hm p
  have b := symbol_dirDerivWithin ht hf hb h hv hm (side p)
  rw [side_side, m.see_phase _ _ hf.ni, smul_neg, sub_neg_eq_add] at b
  rw [pow_two, mul_smul]
  let mid := (g.K k t ⬝ᵥ v) • m.see k (side p) (dirDerivWithin univ (g.T t *ᵥ v) f)
  rw [← sub_add_cancel (m.see k p _) mid, add_assoc]
  unfold mid
  rw [← smul_add]
  trop [hb, hv, g.K_size k ht, a, b]

lemma symbol_lap (hm : g.A ≤ m.r * ‖k‖) (p) :
    ‖m.see k p (Frame.lap (g.T t) f) + (g.K k t ⬝ᵥ g.K k t) • m.see k p f‖ ≤
      ‖p‖ * m.fee * (g.tick k ^ 2 / g.A * B) := by
  have it (x : AsymptoticVector3) : x ⬝ᵥ x = ∑ i, (x ⬝ᵥ asymptoticUnitVec i) ^ 2 := by
    simp [asymptoticUnitVec, pow_two]
    rfl
  unfold Frame.lap
  rw [m.see_sum, it, Finset.sum_smul, ← Finset.sum_add_distrib]
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by trop [hb])
      (fun i _ => symbol_two ht hf hb h (norm_asymptoticUnitVec i).le hm p)
  · exact fun _ _ => ni_cd₂ hf _

lemma symbol_J (hm : g.A ≤ m.r * ‖k‖) (p) :
    ‖m.see k p (Frame.J (g.T t) f) - Matrix.vecMulVec (m.see k (side p) f) (g.K k t)‖ ≤
      ‖p‖ * m.fee * (g.tick k / g.A * B) := by
  refine norm_matrix_le_iff_asymptoticUnitVec.mpr fun i => ?_
  rw [Matrix.sub_mulVec, outer_mulVec,
    ← m.see_lin _ _ (Bi.mulVec.swap.fix (norm_asymptoticUnitVec i).le) (regular_J hf _).ni]
  simp only [Frame.apply]
  exact symbol_dirDerivWithin ht hf hb h (norm_asymptoticUnitVec i).le hm p

lemma symbol_curl (hm : g.A ≤ m.r * ‖k‖) (p) :
    ‖m.see k p (Frame.curl (g.T t) f) - g.K k t ⨯₃ m.see k (side p) f‖ ≤
      ‖p‖ * m.fee * (g.tick k / g.A * B) := by
  unfold Frame.curl
  rw [m.see_lin _ _ Lin.ax (regular_J hf _).ni, ← axial_vecMulVec, ← Lin.ax.sub]
  exact (Lin.ax.bound _).trans (symbol_J ht hf hb h hm p)

lemma checks_curl : Checks g.A k (Frame.curl (g.T t) f) (g.tick k * B) := by
  intro m hm p
  trop [hb, h m hm (side p), g.K_size k ht, symbol_curl ht hf hb h hm p]

end

/-! ## Recovering velocity packets -/

def Cost (g : TrayCoordinates) (w : Field3) (B : ℝ) : Prop :=
  ∀ ⦃t⦄, t ∈ g.inner → Tail g.N g.A (w t) B

lemma Cost.gauge (w) : AbsorptionTest (g.Cost w) :=
  .all fun _ => .all fun _ => Tail.gauge

namespace Scene
variable {w v f : Field3} (h : g.Scene w v f)
include h

lemma state (ht : t ∈ g.I) : Regular (w t) :=
  h.joint.holdLeft ht

/-- See curl/div of the velocity packet; low curl defect is invisible. -/
lemma curl_div (ht : t ∈ g.I) (hk : g.N < ‖k‖) (hb : 0 ≤ B)
    (hv : Checks g.A k (v t) B) (hm : g.A ≤ m.r * ‖k‖) (p) :
    max ‖g.K k t ⨯₃ m.see k (side p) (v t) - m.see k p (w t)‖
        ‖g.K k t ⬝ᵥ m.see k (side p) (v t)‖ ≤
      ‖p‖ * m.fee * (g.tick k / g.A * B) := by
  refine max_le ?_ ?_
  · obtain ⟨_, j⟩ := h.low ht
    have c := regular_curl (h.vel ht) (g.T t)
    have l : m.see k p (Frame.curl (g.T t) (v t) - w t) = 0 :=
      m.see_zero zero_lt_one ⟨c.sub (h.state ht), j⟩ (k := k) (by trop [hk])
        (by trop [hm]) p
    rw [m.see_sub _ _ c.ni (h.state ht).ni, sub_eq_zero] at l
    rw [← l, norm_sub_rev]
    exact symbol_curl ht (h.vel ht) hb hv hm p
  · have a := (Lin.trace.bound _).trans (symbol_J ht (h.vel ht) hb hv hm p)
    rw [Matrix.trace_sub, ← m.see_lin _ _ Lin.trace (regular_J (h.vel ht) _).ni,
      funext (h.sol ht), Matrix.trace_vecMulVec, dotProduct_comm] at a
    simpa [Mask.see, spaceIntegral_zero] using a

/-- Solve for velocity budget at high k by div-curl and absorption. -/
lemma replace (ht : t ∈ g.I) (hk : g.N < ‖k‖) (hb : 0 ≤ B) (hw : Checks g.A k (w t) B) :
    Checks g.A k (v t) (g.D * B / ‖k‖) := by
  obtain ⟨_, _, bd⟩ := NearlyInternal.ball_bound (h.vel ht).ni 1
  refine Checks.gauge.absorb_max (q := g.D ^ 2 / g.A) (by trop [hb, hk]) (by trop)
    ⟨_, Tail.direct (h.vel ht).ni bd _ hk⟩ ?_
  intro c large vel
  have hc : 0 ≤ c := by trop [hb, hk, large]
  intro m hm p
  rw [← norm_neg (m.see k p (v t)), ← m.see_phase _ _ (h.vel ht).ni, ← side_side]
  trop [h.curl_div ht hk hc vel hm (side p), hw m hm (side p), hc, hb, hk, g.K_size k ht,
    dc_cost (g.K k t) (m.see k (side (side p)) (v t))]

/-! ## Packet clearing across inner times -/

lemma split_rhs (ht : t ∈ g.I) (p) :
    m.see k p (g.rhs w v f t) =
      g.M *ᵥ m.see k p (w t) +
      m.see k p (dirDerivWithin univ (g.T t *ᵥ axial g.M) (v t)) +
      m.see k p (Frame.curl (g.T t) (f t)) +
      g.σ • m.see k p (Frame.lap (g.T t) (w t)) := by
  have L := Bi.mulVec.fix g.norm_M
  have a := (L.reg (h.state ht)).ni
  have b := ((h.vel ht).cd uniqueDiffOn_univ (g.T t *ᵥ axial g.M)).ni
  have c := (regular_curl (h.source ht) (g.T t)).ni
  have d : NearlyInternal (Frame.lap (g.T t) (w t)) :=
    NearlyInternalOn.sum fun _ _ => ni_cd₂ (h.state ht) _
  unfold rhs dx
  rw [m.see_add _ _ ((a.add b).add c) ((NearlyInternalOn.const _).smul d), m.see_add _ _ (a.add b) c,
    m.see_add _ _ a b, m.see_lin _ _ L (h.state ht).ni, m.see_smul _ _ _ d]

omit h in
lemma shuffle (a b c d e z : AsymptoticVector3) :
    a + b + c + d + e - (a + z) = (b - z) + c + (d + e) := by abel

lemma replace_cost (hb : 0 ≤ B) (hw : g.Cost w B) : g.Cost v B :=
  fun _ ht _ hk => (h.replace ht.1 hk hb (hw ht _ hk)).mono (by trop [hb, hk])

lemma evolution (k) (m : Mask) (p) :
    NearlyInternalOn (fun t => m.see k p (w t)) g.I ∧
    ∀ t ∈ g.I, HasDerivWithinAt (fun s => m.see k p (w s))
      (m.see k p (g.rhs w v f t)) g.I t := by
  let F := fun t x => m.window k p x • w t x
  have hf : RegularOn (fun z => F z.1 z.2) (g.I ×ˢ univ) :=
    ((m.window_regular k p).after RegularOn.id.snd).smul h.joint
  have s : UniformSupportOn (uncurry F) g.I := by
    obtain ⟨R, v⟩ := (m.window_space k p).2
    exact ⟨R, fun t _ x hx => show F t x = _ by simp [F, v x hx]⟩
  refine ⟨NearlyInternalOn.spaceIntegral hf.ni s, fun t ht => ?_⟩
  exact within_spaceIntegral (f := F) (.of_convex (convex_Icc ..))
    (col_uniqueDiffOn_Icc g.lt) hf s ht (fun x => (h.equation ht x).const_smul (m.window k p x))

/-- Erasure bootstrap under a small source budget: apply TrayCoordinates.suppress
to the tested equation, using replacement for the velocity. -/
lemma improve (hb : 0 ≤ B)
    (hw : g.Cost w B) (hf : g.Cost f (B / g.R ^ 5000)) :
    g.Cost w (B / g.R) := by
  intro t ht k hk m hm p
  obtain ⟨ni, der⟩ := h.evolution k m p
  refine (g.suppress hk
    (E := ‖p‖ * m.fee * (B / g.R ^ 100))
    (X := fun s => m.see k p (w s))
    (V := fun s => m.see k (side p) (v s))
    (F := fun s => m.see k p (g.rhs w v f s) + g.q k s • m.see k p (w s))
    (by trop [hb]) ni ?_ ?_ t ht).trans (by trop [hb])
  · simpa only [add_sub_cancel_right] using der
  · intro s hs
    have hv := h.replace hs.1 hk hb (hw hs k hk)
    have bn : 0 ≤ g.D * B / ‖k‖ := by trop [hk, hb]
    obtain ⟨c, d⟩ := max_le_iff.mp (h.curl_div hs.1 hk bn hv hm p)
    refine ⟨c.trans (by trop [hb, hk]), d.trans (by trop [hb, hk]), ?_⟩
    rw [h.split_rhs hs.1, shuffle, q, mul_smul, ← smul_add]
    have vel := symbol_dirDerivWithin hs.1 (h.vel hs.1) bn hv (v := axial g.M) (by trop) hm p
    have src := checks_curl hs.1 (h.source hs.1) (by trop [hb]) (hf hs k hk) _ hm p
    trop [vel, src, symbol_lap hs.1 (h.state hs.1) hb (hw hs k hk) hm p, hk, hb]

lemma clear
    (source : ∀ B, 0 ≤ B → g.Cost w B → g.Cost v B → g.Cost f (B / g.R ^ 5000)) :
    g.Cost w 0 := by
  obtain ⟨_, _, bound⟩ := KSet.tube_bound (S := g.I) kSet_Icc h.joint.ni 1
  refine (Cost.gauge _).absorb
    ⟨_, fun t ht => Tail.direct (h.state ht.1).ni (bound t ht.1)⟩
    (fun B hb hw => ⟨B / g.R, by trop [hb], ?_⟩)
  exact h.improve hb.le hw (source B hb.le hw (h.replace_cost hb.le hw))

lemma damped (c : g.Cost w 0) : g.Damped w :=
  fun _ hf => (c g.end_inner).center (by trop) (by trop) (h.state g.end_mem)
    (by trop) hf

end Scene

/-- Use the tame product estimate. First clear the base packet tail by
smallness on the tile. Then the tangent packet tail (no tangent smallness). -/
lemma damp {w v η u}
    (h : g.Scene w v (fun t x => v t x ⨯₃ w t x))
    (d : g.Scene η u (fun t x => u t x ⨯₃ w t x + v t x ⨯₃ η t x))
    (sw : ∀ ⦃t⦄, t ∈ g.I → ∀ x, ‖x‖ ≤ 1 → ‖w t x‖ ≤ g.δ)
    (sv : ∀ ⦃t⦄, t ∈ g.I → ∀ x, ‖x‖ ≤ 1 → ‖v t x‖ ≤ g.δ) :
    g.Damped w ∧ g.Damped η := by
  have ha : 1 < g.A := by trop
  have hn : g.A ≤ g.N := by trop
  have cw : g.Cost w 0 := h.clear fun _ hb hw hv _ ht =>
    (product Bi.cross ha hn (h.vel ht.1) (h.state ht.1) (sv ht.1) (sw ht.1)
      hb hb (hv ht) (hw ht)).mono (by trop [hb])
  have cv := h.replace_cost le_rfl cw
  refine ⟨h.damped cw, d.damped (d.clear fun _ hb he hu _ ht => ?_)⟩
  have ht' := ht.1
  obtain ⟨_, n, su⟩ := NearlyInternal.ball_bound (d.vel ht').ni 1
  obtain ⟨_, m, se⟩ := NearlyInternal.ball_bound (d.state ht').ni 1
  refine Tail.add ?_ ?_ ((d.vel ht').cross (h.state ht')).ni ((h.vel ht').cross (d.state ht')).ni
  · exact (product Bi.cross ha hn (d.vel ht') (h.state ht') su (sw ht')
      hb le_rfl (hu ht) (cw ht)).mono (by trop [hb, n])
  · exact (product Bi.cross ha hn (h.vel ht') (d.state ht') (sv ht') se
      le_rfl hb (cv ht) (he ht)).mono (by trop [hb, m])

end TrayCoordinates

open scoped CostScope MatRules VectorCost TrayCoordinates

/-! ## Affine shear over a Lagrangian trajectory -/

/-- Geometry at a point of the short slit, for damping in the case with heat. -/
structure Tray (w : Window) (z b : Stage) where
  trial : Trial w z b w.heat
  g : TrayCoordinates
  sub : g.I ⊆ w.long
  scale : g.R = w.R
  d : 𝓡
  size : ‖d‖ = w.R ^ 999 / w.L
  heat : g.σ * d ^ 2 = w.heat
  y : 𝓡 → AsymptoticVector3
  reg : RegularOn y g.I
  path : CTraj z.u y g.I
  approx : ∀ t ∈ g.I, ‖jac z.u t (y t) - g.M‖ ≤ w.shearFee

namespace Tray
variable {w : Window} {z b : Stage} (τ : Tray w z b)

attribute [scoped trop_rule] scale size

lemma ne : τ.d ≠ 0 := norm_pos_iff.mp (by trop)

/-- Eulerian point at tray position x. -/
def p (t) (x) := τ.y t + (τ.d • τ.g.S t) *ᵥ x

/-- Residual velocity on the tray. -/
def U (t x) := τ.d⁻¹ • (z.u t (τ.p t x) - z.u t (τ.y t)) - τ.g.M *ᵥ x

def V (t x) := τ.d⁻¹ • z.v t (τ.p t x)
def W (t x) := z.ω t (τ.p t x) - axial τ.g.M
def F (t x) := z.η t (τ.p t x)

lemma center (t) : τ.p t 0 = τ.y t := by simp [p]

lemma regular_p (t) : Regular (τ.p t) := Frame.regAngle _ _

lemma jac_p (t x) : jacobianWithin univ (τ.p t) x * τ.g.T t = τ.d • 1 := by
  unfold p
  rw [Frame.jacAngle, smul_mul_assoc, τ.g.ST]

lemma joint : RegularOn (uncurry τ.p) (τ.g.I ×ˢ univ) := by
  have s : Regular τ.g.S :=
    (RegularOn.const _).add ((RegularOn.id.sub (.const _)).smul (.const _))
  exact (τ.reg.comp RegularOn.id.fst (fun _ h => h.1)).add
    (((RegularOn.const _).smul (s.after RegularOn.id.fst)).mulVec RegularOn.id.snd)

variable {t : 𝓡}

lemma W_joint : RegularOn (uncurry τ.W) (τ.g.I ×ˢ univ) :=
  (τ.trial.ω.joint.comp (RegularOn.id.fst.prod τ.joint)
    (fun _ h => ⟨τ.sub h.1, trivial⟩)).sub (.const _)

lemma F_joint : RegularOn (uncurry τ.F) (τ.g.I ×ˢ univ) :=
  τ.trial.η.joint.comp (RegularOn.id.fst.prod τ.joint)
    (fun _ h => ⟨τ.sub h.1, trivial⟩)

lemma W_regular (ht : t ∈ τ.g.I) : Regular (τ.W t) :=
  τ.W_joint.holdLeft ht

lemma F_regular (ht : t ∈ τ.g.I) : Regular (τ.F t) :=
  τ.F_joint.holdLeft ht

lemma slope (ht : t ∈ τ.g.I) (x) :
    HasDerivWithinAt (τ.p · x) (z.u t (τ.p t x) - τ.d • τ.U t x) τ.g.I t := by
  rw [U, smul_sub, smul_inv_smul₀ τ.ne, sub_sub_eq_add_sub, add_sub_right_comm, sub_sub_cancel]
  simp only [p, TrayCoordinates.S, slant, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  have h := (((hasDerivAt_id' t).sub_const τ.g.right).smul_const
    (τ.g.M *ᵥ x)).const_add x
  rw [one_smul] at h
  exact (τ.path.deriv t ht).add (h.hasDerivWithinAt.const_smul τ.d)

open RankOneShear.Frame

lemma J_out {f} (hf : Regular f) (x) :
    J (τ.g.T t) (fun y => f (τ.p t y)) x = τ.d • jacobianWithin univ f (τ.p t x) :=
  J_comp _ hf (τ.regular_p t) (τ.jac_p t x)

lemma JW (ht : t ∈ τ.g.I) (x) :
    J (τ.g.T t) (τ.W t) x = τ.d • jac z.ω t (τ.p t x) := by
  have h := τ.trial.ω.slice (τ.sub ht)
  refine (J_sub_const _ (fun y => z.ω t (τ.p t y)) _ _).trans ?_
  exact τ.J_out h x

lemma JF (ht : t ∈ τ.g.I) (x) :
    J (τ.g.T t) (τ.F t) x = τ.d • jac z.η t (τ.p t x) :=
  τ.J_out (τ.trial.η.slice (τ.sub ht)) x

lemma trW (ht : t ∈ τ.g.I) (x) :
    (J (τ.g.T t) (τ.W t) x).trace = 0 := by
  rw [τ.JW ht, Matrix.trace_smul, jac, trace_jacobianWithin, τ.trial.ω_sol (τ.sub ht),
    Pi.zero_apply, smul_zero]

lemma trF (ht : t ∈ τ.g.I) (x) :
    (J (τ.g.T t) (τ.F t) x).trace = 0 := by
  rw [τ.JF ht, Matrix.trace_smul, jac, trace_jacobianWithin, τ.trial.η_sol (τ.sub ht),
    Pi.zero_apply, smul_zero]

variable [NearlyInternal.ColKernelTheory]

lemma V_regular (ht : t ∈ τ.g.I) : Regular (τ.V t) :=
  (RegularOn.const _).smul ((τ.trial.tanVel.smooth.slice (τ.sub ht)).after (τ.regular_p t))

lemma U_regular (ht : t ∈ τ.g.I) : Regular (τ.U t) :=
  ((RegularOn.const _).smul
    (((τ.trial.velocity.smooth.slice (τ.sub ht)).after (τ.regular_p t)).sub (.const _))).sub
    ((RegularOn.const _).mulVec .id)

lemma JV (ht : t ∈ τ.g.I) (x) :
    J (τ.g.T t) (τ.V t) x = jac z.v t (τ.p t x) := by
  have h := τ.trial.tanVel.smooth.slice (τ.sub ht)
  refine (J_scale _ (fun y => z.v t (τ.p t y)) _ _).trans ?_
  rw [τ.J_out h x, inv_smul_smul₀ τ.ne]
  rfl

lemma JU (ht : t ∈ τ.g.I) (x) :
    J (τ.g.T t) (τ.U t) x = jac z.u t (τ.p t x) - τ.g.M := by
  have h := τ.trial.velocity.smooth.slice (τ.sub ht)
  have sub := (h.after (τ.regular_p t)).sub (RegularOn.const (z.u t (τ.y t)))
  have full : Regular (τ.d⁻¹ • (fun x => z.u t (τ.p t x) - z.u t (τ.y t))) :=
    (RegularOn.const _).smul sub
  refine (J_sub _ full ((RegularOn.const τ.g.M).mulVec .id) _).trans ?_
  rw [J_scale, J_sub_const,
    τ.J_out h x, inv_smul_smul₀ τ.ne,
    J, jacobianWithin_mulVec_id, TrayCoordinates.T, τ.g.shear.slant_right]
  rfl

lemma trU (ht : t ∈ τ.g.I) (x) :
    (J (τ.g.T t) (τ.U t) x).trace = 0 := by
  rw [τ.JU ht, Matrix.trace_sub, τ.g.shear.trace, τ.trial.velocity.trace (τ.sub ht), sub_self]

lemma trV (ht : t ∈ τ.g.I) (x) :
    (J (τ.g.T t) (τ.V t) x).trace = 0 := by
  rw [τ.JV ht, τ.trial.tanVel.trace (τ.sub ht)]

/-! ## Heat equations on the tray -/

omit [NearlyInternal.ColKernelTheory] in
lemma transport (ht : t ∈ τ.g.I) {f : Field3} (hf : Smooth w.long f)
    (x) {r} (h : parabolic w.heat z.u f t (τ.p t x) = r) :
    HasDerivWithinAt (fun s => f s (τ.p s x))
      (r - J (τ.g.T t) (f t ∘ τ.p t) x *ᵥ τ.U t x +
        τ.g.σ • Frame.lap (τ.g.T t) (f t ∘ τ.p t) x) τ.g.I t := by
  have hi := τ.sub ht
  have reg := hf.slice hi
  have de := follow hf (τ.slope ht x) hi
  rw [← jac_apply, Matrix.mulVec_sub, Matrix.mulVec_smul] at de
  rw [← h, parabolic, ← jac_apply,
    J_comp _ reg (τ.regular_p t) (τ.jac_p t x),
    lap_comp _ reg (τ.regular_p t) (τ.jac_p t), ← mul_smul, τ.heat,
    Matrix.smul_mulVec, sub_right_comm, sub_add_cancel, add_sub_assoc]
  exact de

omit [NearlyInternal.ColKernelTheory] in
lemma W_out (t x) : z.ω t (τ.p t x) = axial τ.g.M + τ.W t x :=
  (add_sub_cancel ..).symm

lemma ju_out (ht : t ∈ τ.g.I) (x) :
    jac z.u t (τ.p t x) = τ.g.M + J (τ.g.T t) (τ.U t) x := by
  rw [τ.JU ht, add_sub_cancel]

lemma eq_base (ht : t ∈ τ.g.I) (x) :
    HasDerivWithinAt (τ.W · x)
      (τ.g.rhs τ.W τ.U (fun s y => τ.U s y ⨯₃ τ.W s y) t x) τ.g.I t := by
  have hi := τ.sub ht
  have h := τ.transport ht τ.trial.ω x (τ.trial.heat hi _)
  rw [τ.ju_out ht, τ.W_out, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
    τ.g.shear.axial_kernel, zero_add,
    ← J_sub_const _ (z.ω t ∘ τ.p t) (axial τ.g.M),
    ← lap_sub_const _ (z.ω t ∘ τ.p t) (axial τ.g.M)] at h
  rw [TrayCoordinates.rhs, dx, ← Frame.apply,
    Frame.curl_cross _ (τ.U_regular ht) (τ.W_regular ht) (τ.trU ht x) (τ.trW ht x),
    ← add_sub_assoc, add_assoc]
  exact h.sub_const (axial τ.g.M)

omit [Scale] [NearlyInternal.ColKernelTheory] in
lemma reorder {G : Type} [AddCommGroup G] (m o p q r s : G) :
    m + o + ((p - q) + (r - s)) = m + r + (o + p) - q - s := by abel

lemma eq_tangent (ht : t ∈ τ.g.I) (x) :
    HasDerivWithinAt (τ.F · x)
      (τ.g.rhs τ.F τ.V (fun s =>
        (fun y => τ.V s y ⨯₃ τ.W s y) + (fun y => τ.U s y ⨯₃ τ.F s y)) t x) τ.g.I t := by
  have h := τ.transport ht τ.trial.η x (τ.trial.heat_tangent (τ.sub ht) _)
  have e : jac z.ω t (τ.p t x) *ᵥ z.v t (τ.p t x) =
      J (τ.g.T t) (τ.W t) x *ᵥ τ.V t x := by
    rw [τ.JW ht, V, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_inv_smul₀ τ.ne]
  rw [e, τ.ju_out ht, ← τ.JV ht, τ.W_out, Matrix.add_mulVec, Matrix.mulVec_add] at h
  rw [TrayCoordinates.rhs, dx, ← Frame.apply,
    Frame.curl_add _ ((τ.V_regular ht).cross (τ.W_regular ht))
      ((τ.U_regular ht).cross (τ.F_regular ht)),
    Pi.add_apply,
    Frame.curl_cross _ (τ.V_regular ht) (τ.W_regular ht) (τ.trV ht x) (τ.trW ht x),
    Frame.curl_cross _ (τ.U_regular ht) (τ.F_regular ht) (τ.trU ht x) (τ.trF ht x), reorder]
  exact h

/-! ## Seating the tile data -/

omit [NearlyInternal.ColKernelTheory] in
lemma bend {f : Field3} (hf : Band w.long w.R f) :
    Band τ.g.I 1 (fun t x => f t (τ.p t x)) := by
  intro t ht
  obtain ⟨_, hf⟩ := hf (τ.sub ht)
  let L := Bi.mulVec.clm (τ.d • τ.g.S t)
  refine ⟨_, fun x => JetBound.comp_affine (τ.y t) L (hf _) ?_⟩
  intro v hv
  change ‖(τ.d • τ.g.S t) *ᵥ v‖ ≤ w.R⁻¹
  change ‖v‖ ≤ (1 : ℝ)⁻¹ at hv
  trop [hv, τ.g.norm_S ht]

lemma approx_near (ht : t ∈ τ.g.I) {x} (hx : ‖x‖ ≤ 1) :
    ‖jac z.u t (τ.p t x) - τ.g.M‖ ≤ w.shearFee := by
  have hi := τ.sub ht
  refine um_trans (y := jac b.u t (τ.y t)) ?_ (um_trans ?_ (τ.approx _ ht))
  · refine (τ.trial.ju_compare hi _ (τ.y t)).trans ?_
    rw [p, add_sub_cancel_left]
    trop [hx, τ.g.norm_S ht]
  · exact um_symm ((τ.trial.ju_error hi _).trans (by trop))

lemma dc_err (ht : t ∈ τ.g.I) (x) :
    Frame.curl (τ.g.T t) (τ.U t) x - τ.W t x =
      axial (jac z.H t (τ.p t x)) := by
  rw [Frame.curl, τ.JU ht, Lin.ax.sub, τ.trial.velocity.ax (τ.sub ht), W]
  abel

lemma JU_size (ht : t ∈ τ.g.I) {x} (hx : ‖x‖ ≤ 1) :
    ‖J (τ.g.T t) (τ.U t) x‖ ≤ w.shearFee := by
  rw [τ.JU ht]
  exact τ.approx_near ht hx

lemma W_size (ht : t ∈ τ.g.I) {x} (hx : ‖x‖ ≤ 1) :
    ‖τ.W t x‖ ≤ τ.g.δ := by
  have e := congrArg norm (τ.dc_err ht x)
  unfold Frame.curl at e
  trop [e, τ.JU_size ht hx, τ.trial.jH_size (τ.sub ht) (τ.p t x)]

lemma U_size (ht : t ∈ τ.g.I) {x} (hx : ‖x‖ ≤ 1) :
    ‖τ.U t x‖ ≤ τ.g.δ := by
  have center : τ.U t 0 = 0 := by simp [U, τ.center]
  rw [← sub_zero (τ.U t x), ← center]
  refine (chord_jac (A := τ.g.δ) (τ.U_regular ht) ?_).trans ?_
  · intro s hs
    rw [zero_add, sub_zero]
    have unit := norm_mono hs.1 hs.2
    have e : J (τ.g.T t) (τ.U t) (s • x) * τ.g.S t = jacobianWithin univ (τ.U t) (s • x) := by
      rw [J, mul_assoc, τ.g.TS, mul_one]
    rw [← e]
    trop [τ.JU_size ht (x := s • x) (by trop [unit, hx]), τ.g.norm_S ht]
  · rw [sub_zero]
    trop [hx]

lemma damped : τ.g.Damped τ.W ∧ τ.g.Damped τ.F :=
  TrayCoordinates.damp (v := τ.U) (u := τ.V) {
    joint := τ.W_joint
    vel := fun _ ht => τ.U_regular ht
    source := fun _ ht => (τ.U_regular ht).cross (τ.W_regular ht)
    sol := fun _ ht => τ.trU ht
    low := (τ.bend (Lin.ax.band (τ.trial.H_band.jac w.R_pos))).congr
      (fun _ ht => funext (τ.dc_err ht))
    equation := fun _ ht => τ.eq_base ht
  } {
    joint := τ.F_joint
    vel := fun _ ht => τ.V_regular ht
    source := fun _ ht =>
      ((τ.V_regular ht).cross (τ.W_regular ht)).add ((τ.U_regular ht).cross (τ.F_regular ht))
    sol := fun _ ht => τ.trV ht
    low := by
      refine (τ.bend (Lin.ax.band (τ.trial.h_band.jac w.R_pos))).congr ?_
      intro t ht
      funext x
      change Frame.curl (τ.g.T t) (τ.V t) x - τ.F t x = _
      rw [Frame.curl, τ.JV ht, τ.trial.tanVel.ax (τ.sub ht), F, add_sub_cancel_right]
    equation := fun _ ht => τ.eq_tangent ht
  } (fun _ ht _ hx => τ.W_size ht hx) (fun _ ht _ hx => τ.U_size ht hx)

end Tray

/-! ## Damping via tile estimates -/

variable {w : Window} {z b : Stage}

lemma tray_exists [NearlyInternal.ColKernelTheory] (h : Trial w z b w.heat)
    {t} (ht : t ∈ w.short.I) (x) :
    ∃ τ : Tray w z b, τ.g.right = t ∧ τ.y t = x := by
  have hi := w.short_sub ht
  let s := -(w.r ^ 4)
  have cost : ‖s‖ = w.R ^ 4 := by unfold s; trop
  have sign : s ≤ 0 := neg_nonpos.mpr (pow_nonneg w.r_pos.le _)
  have lt : s < t := neg_lt_neg_iff.mp (col_lt (neg_nonneg.mpr sign)
    (by trop [cost, w.short_bound ht]))
  have hs : uIcc s t ⊆ w.long := w.long_ord.uIcc_subset (.inl ⟨le_rfl, sign⟩) hi
  have path := (h.flowing.path hi x).mono hs
  obtain ⟨M, sh, a⟩ := h.flowing.shear hs path
  rw [uIcc_of_le lt.le] at hs path a
  obtain ⟨d, hd, size⟩ := exists_col_pos (show 0 < w.R ^ 999 / w.L by trop)
  let g : TrayCoordinates := {
    left := s
    right := t
    lt := lt
    R := w.R
    one_lt_R := w.one_lt_R
    length := show ‖t - s‖ = w.R ^ 4 by trop [cost, w.short_bound ht]
    M := M
    shear := sh
    σ := w.heat / d ^ 2
    pos := div_pos w.heat_pos (pow_pos hd _)
    norm_σ := by trop [size]
  }
  have reg := ((h.flowing.reg.holdLeft hi).holdRight (mem_univ x)).mono hs
  exact ⟨⟨h, g, hs, rfl, d, size, div_mul_cancel₀ _ (pow_ne_zero _ hd.ne'),
    _, reg, path, a⟩, rfl, cflow_self⟩

namespace Tray

variable (τ : Tray w z b)

/-- At terminal time the tray transform has identity shear; read off Eulerian jet. -/
lemma return_jet {f : Field3} (hf : Smooth w.long f) {A}
    (h : JetBound (dirs (τ.g.R ^ 999)) (f τ.g.right ∘ τ.p τ.g.right) 0 A) :
    JetBound (dirs w.L) (f τ.g.right) (τ.y τ.g.right) A := by
  refine JetBound.of_affine _ (Bi.mulVec.clm _) (τ.center _)
    (hf.sliceAt (τ.sub τ.g.end_mem) _) h ?_
  intro v hv
  refine ⟨τ.d⁻¹ • v, ?_, ?_⟩
  · change ‖_‖ ≤ _ at hv ⊢
    trop [hv]
  · change (_ : AsymptoticMatrix3) *ᵥ _ = _
    rw [TrayCoordinates.S, sub_self, slant_zero, Matrix.smul_mulVec, Matrix.one_mulVec, smul_inv_smul₀ τ.ne]

variable [NearlyInternal.ColKernelTheory]

lemma omega_jet :
    JetBound (dirs w.L) (z.ω τ.g.right) (τ.y τ.g.right) 1 := by
  obtain ⟨dw, _⟩ := τ.damped
  have j := dw τ.g.δ fun x hx => τ.W_size τ.g.end_mem hx
  have plus := j.add (.const (axial τ.g.M))
  simp only [W, sub_add_cancel] at plus
  exact τ.return_jet τ.trial.ω (plus.mono (by trop))

lemma eta_jet {A} (h : ∀ x, ‖z.η τ.g.right x‖ ≤ A) :
    JetBound (dirs w.L) (z.η τ.g.right) (τ.y τ.g.right) A := by
  obtain ⟨_, d⟩ := τ.damped
  exact τ.return_jet τ.trial.η (d A fun _ _ => h _)

end Tray

/-- Earn bandwidth for the trial: both state and tangent on the short slit.
Apply damping tile by tile in the branch with heat; otherwise use nominal band. -/
public theorem Trial.damp [NearlyInternal.ColKernelTheory]
    {μ} (h : Trial w z b μ) :
    Band w.short.I w.L z.ω ∧ Band w.short.I w.L z.η := by
  rcases h.either with rfl | ⟨_, rfl⟩
  · constructor
    · intro t ht
      refine ⟨1, fun x => ?_⟩
      obtain ⟨τ, rfl, rfl⟩ := tray_exists h ht x
      exact τ.omega_jet
    · intro t ht
      have hi := w.short_sub ht
      obtain ⟨A, _, bd⟩ := BoundedSupport.spatial_bound (h.η.slice hi).ni (h.η_home.compact hi)
      refine ⟨A, fun x => ?_⟩
      obtain ⟨τ, rfl, rfl⟩ := tray_exists h ht x
      exact τ.eta_jet bd
  · exact ⟨(h.nom.ω_band.shrink w.short_sub).mono w.P_pos (by trop),
      (h.nom.η_band.shrink w.short_sub).mono w.P_pos (by trop)⟩

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
