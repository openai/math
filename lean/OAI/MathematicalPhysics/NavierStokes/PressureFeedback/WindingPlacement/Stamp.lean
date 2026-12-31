module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Pure
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.CircularChartInSharpNorm
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
public import OAI.Analysis.AsymptoticField.MatrixCD

/-!
# Stamps

A stamp records the winding geometry at one stage. Geometry is
exact, on an open set of labels Ω (usually all the way to the
edge of `disk`). We record a vertical scan jet and a formula that
is exactly affine in horizontal slices. Together they give a much
better jet anisotropically than a naive composition through stages.

An ambient leaf takes care of near misses between far-apart labels.
It shadows a shift to another label when the two longitudes are close.
See also the contact property proved below.

Last: applying another winding to a stamp.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.WindingPlacement
open Analysis.AsymptoticField Asymptotic.Wind LaunchLabels LaunchLabels.Address Cadence
open BufferedCylinder LaunchDepth Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section

open Set Filter
open scoped Topology

abbrev vertical (d : ℝ) := (d ^ 2)⁻¹
abbrev scanDirs (d) := {x : 𝓡 | ‖x‖ ≤ vertical d}

def scan (p : AsymptoticVector3) (z : 𝓡) := mk3 (hor p) z

@[simp] theorem scan_self (p : AsymptoticVector3) : scan p (p 2) = p := mk3_hor p

/-- Physical placement from a lifted address `u`. -/
def pose (r : 𝓡) (u : AsymptoticVector3 → AsymptoticVector3) (p : AsymptoticVector3) := r • ring (u p)

/-- Shadow a shift from label q to p by flying along L. -/
def Shadows (Ω : Set AsymptoticVector3) (d : ℝ)
    (u : AsymptoticVector3 → AsymptoticVector3) (k : 𝓡) (L : Leaf) : Prop :=
  ∀ ⦃p q τ⦄, p ∈ Ω → q ∈ Ω → τ = k * (p 2 - q 2) → ‖τ‖ < 1 →
    ‖u p - L.fly τ (u q)‖ ≤ d⁻¹ * ‖p - q‖

structure Stamp (Ω : Set AsymptoticVector3) (d : ℝ)
    (r : 𝓡) (u : AsymptoticVector3 → AsymptoticVector3)
    (f k a : 𝓡) (θ : 𝓡 → 𝓡) : Prop where
  narrow {p} : p ∈ Ω → ‖hor p‖ ≤ 1
  op : IsOpen Ω
  depth : 1 ≤ d
  unit : ‖r‖ = 1
  gear : ‖k‖ = d ^ 2
  width : ‖a‖ = d⁻¹
  positive : 0 < a
  jac : r ^ 3 * (a ^ 2 * k) = 1
  image : MapsTo u Ω rim
  reg : RegularOn u Ω
  axial {p} : p ∈ Ω → u p 2 = k * (p 2 + f)
  horizontal {p q} : p ∈ Ω → q ∈ Ω → p 2 = q 2 →
    hor (u p) - hor (u q) = a • O2.rotate2 (θ (p 2)) (hor p - hor q)
  angle (z) : JetBound (scanDirs d) θ z 1
  scan_jet {p} : p ∈ Ω → CJetOffset (scanDirs d) (u ∘ scan p) (p 2) 1
  inj {p q} : p ∈ Ω → q ∈ Ω → Same (u p) (u q) → p = q
  leaf : ∃ L : Leaf, L.Periodic ∧ Shadows Ω d u k L

variable {Ω : Set AsymptoticVector3} {d : ℝ} {r : 𝓡} {u : AsymptoticVector3 → AsymptoticVector3}
variable {f k a : 𝓡} {θ : 𝓡 → 𝓡} {p q : AsymptoticVector3}

namespace Stamp

variable (s : Stamp Ω d r u f k a θ)
include s

theorem pos : 0 < d := one_pos.trans_le s.depth

theorem vp : 0 < vertical d := inv_pos.mpr (pow_pos s.pos 2)

theorem k_ne : k ≠ 0 := norm_pos_iff.mp ((pow_pos s.pos 2).trans_eq s.gear.symm)

theorem r_ne : r ≠ 0 := norm_pos_iff.mp (one_pos.trans_eq s.unit.symm)

theorem diff₂ (hp : p ∈ Ω) (hq : q ∈ Ω) : u p 2 - u q 2 = k * (p 2 - q 2) := by
  rw [s.axial hp, s.axial hq, ← mul_sub, add_sub_add_right_eq_sub]

theorem diff (hp : p ∈ Ω) (hq : q ∈ Ω) (e : p 2 = q 2) :
    u p - u q = inj2 (a • O2.rotate2 (θ (p 2)) (hor p - hor q)) := by
  apply ext_hor
  · rw [hor_inj2, map_sub, s.horizontal hp hq e]
  · rw [Pi.sub_apply, s.diff₂ hp hq, e, sub_self, mul_zero, inj2_two]

theorem regAt (hp : p ∈ Ω) : RegularAt u p := s.reg.regAt (s.op.mem_nhds hp)

/-- Promote the vertical estimate by exact affinity horizontally. -/
theorem jet (hp : p ∈ Ω) : CJetOffset (window d (vertical d)) u p 1 := by
  let W := window d (vertical d)
  have j := PositiveOrderJetBound.refl p (window_zero s.pos.le s.vp.le)
  have z : PositiveOrderJetBound W (· 2) p (scanDirs d) :=
    j.clm (ContinuousLinearMap.proj _) fun _ h => h.2
  have h : CJetOffset W hor p d :=
    (j.clm hor fun _ h => h.1).toOffset s.pos.le
  have lin := CJet.inj2 ((JetBound.const a).smul (CJet.rotate2 ((s.angle _).comp z) h.offset le_rfl))
  rw [s.width, inv_mul_cancel₀ s.pos.ne'] at lin
  have germ : Tendsto (fun x : AsymptoticVector3 => scan p (x 2)) (𝓝 p) (𝓝 p) := by
    have hz : Continuous (fun x : AsymptoticVector3 => x 2) := continuous_apply 2
    have hc : Continuous (fun x : AsymptoticVector3 => scan p (x 2)) :=
      pair3.continuous.comp ((continuous_const (y := hor p)).prodMk hz)
    simpa only [scan_self] using hc.tendsto p
  refine (lin.toOffset.add_same ((s.scan_jet hp).comp (f := (· 2)) z)).congr ?_
  have nh := s.op.mem_nhds hp
  filter_upwards [nh, germ nh] with x hx hv
  apply sub_eq_iff_eq_add.mp
  have hv' : mk3 (hor p) (x 2) ∈ Ω := hv
  simpa only [hor_mk3, Function.comp_apply, scan] using s.diff hx hv' rfl

theorem hor_jet (hp : p ∈ Ω) : JetBound (window d (vertical d)) (hor ∘ u) p 1 :=
  (CJetOffset.hor (s.jet hp)).cjet (hor_bound_of_rim (s.image hp))

theorem horizontal_dirDerivWithin (hp : p ∈ Ω) {v : AsymptoticVector3} (h : v 2 = 0) :
    dirDerivWithin univ v u p = inj2 (a • O2.rotate2 (θ (p 2)) (hor v)) := by
  let g (x) := mk3 (hor x) (p 2)
  have gp : g p = p := mk3_hor p
  have D : HasRegularDerivAlongAt p v g v :=
    (CDAt.mk3 (HasRegularDerivAlongAt.id.clm hor) (HasRegularDerivAlongAt.const _)).of_eq
    (by rw [← h, mk3_hor])
  have C := D.after u (gp.symm ▸ s.regAt hp)
  have E : (fun x => u (g x)) =ᶠ[𝓝 p] (fun x =>
      inj2 (a • O2.rotate2 (θ (p 2)) (hor x - hor p)) + u p) := by
    have gpΩ : g p ∈ Ω := by rwa [gp]
    filter_upwards [D.reg.diff.continuousAt (s.op.mem_nhds gpΩ)] with x hx
    apply sub_eq_iff_eq_add.mp
    simpa only [g, mk3_two, hor_mk3] using s.diff hx hp rfl
  have Ce := C.eqn
  rw [gp] at Ce
  rw [← Ce, dirDerivWithin_univ, E.fderiv_eq, ← dirDerivWithin_univ]
  chain_cd
  simp only [sub_zero, zero_smul, zero_add, add_zero]

theorem axial_dirDerivWithin (hp : p ∈ Ω) (v : AsymptoticVector3) :
    dirDerivWithin univ v u p 2 = k * v 2 := by
  have e : (fun x => u x 2) =ᶠ[𝓝 p] (fun x => k * (x 2 + f)) := by
    filter_upwards [s.op.mem_nhds hp] with x hx using s.axial hx
  rw [← (((s.regAt hp).cdat v).apply 2).eqn, dirDerivWithin_univ, e.fderiv_eq, ← dirDerivWithin_univ]
  chain_cd
  simp only [zero_mul, add_zero, zero_add]

theorem det (hp : p ∈ Ω) : (jacobianWithin univ u p).det = a ^ 2 * k := by
  rw [Matrix.det_fin_three]
  have h0 := s.horizontal_dirDerivWithin hp (v := asymptoticUnitVec 0) (by simp [asymptoticUnitVec])
  have h1 := s.horizontal_dirDerivWithin hp (v := asymptoticUnitVec 1) (by simp [asymptoticUnitVec])
  simp only [jacobianWithin_apply, h0, h1, inj2_two, mul_zero, sub_zero, add_zero]
  rw [s.axial_dirDerivWithin hp]
  simp [O2.act2_zero, O2.act2_one, asymptoticUnitVec]
  linear_combination a ^ 2 * k * (O2.proper (θ (p 2))).sin_sq_add_cos_sq

theorem pose_jet (hp : p ∈ Ω) : JetBound (window d (vertical d)) (pose r u) p 1 :=
  (JetBound.const_of s.unit.le).smul_one_left ((ring_jet _).comp_offset (s.jet hp))

theorem pose_reg : RegularOn (pose r u) Ω := (RegularOn.const _).smul (ring_regular.after s.reg)

theorem pose_inj : InjOn (pose r u) Ω := by
  intro p hp q hq h
  exact s.inj hp hq ((ring_eq (s.image hp) (s.image hq)).mp ((smul_right_inj s.r_ne).mp h))

theorem pose_det (hp : p ∈ Ω) : (jacobianWithin univ (pose r u) p).det = 1 := by
  have C : jacobianWithin univ (pose r u) p = r • jacobianWithin univ (ring ∘ u) p :=
    jacobianWithin_smul_left _ _
  rw [C, Matrix.det_smul, Fintype.card_fin,
    det_jacobianWithin_comp_left (ring_det (s.image hp)) (s.regAt hp).diff, s.det hp, s.jac]

theorem pose_dist (p q) : ‖pose r u p - pose r u q‖ = ‖ring (u p) - ring (u q)‖ := by
  rw [pose, pose, ← smul_sub, norm_smul, s.unit, one_mul]

theorem restrict {Ω' : Set AsymptoticVector3} (op : IsOpen Ω') (h : Ω' ⊆ Ω) :
    Stamp Ω' d r u f k a θ := { s with
  narrow hp := s.narrow (h hp)
  op := op
  image _ hp := s.image (h hp)
  reg := s.reg.mono h
  axial hp := s.axial (h hp)
  horizontal hp hq := s.horizontal (h hp) (h hq)
  scan_jet hp := s.scan_jet (h hp)
  inj hp hq := s.inj (h hp) (h hq)
  leaf :=
    let ⟨L, hL, t⟩ := s.leaf
    ⟨L, hL, fun _ _ _ hp hq => t (h hp) (h hq)⟩
}

end Stamp

theorem Stamp.print [Address] (s : Stamp disk d r u f0 k a θ) : Print d u k a θ := { s with
  jet := s.hor_jet
  rim := s.image
  k_norm := s.gear
  a_pos := s.positive
  a_norm := s.width
}

/-! ## Re-centering in the other room, or changing longitude origin -/

theorem same_of_sub {c : AsymptoticVector3} (h : Same (p - c) (q - c)) : Same p q := by
  obtain ⟨n, hn, h⟩ := h
  rw [shift, sub_add_eq_add_sub, sub_left_inj] at h
  exact ⟨n, hn, h⟩

def recenter (L : Leaf) (c : AsymptoticVector3) : Leaf where
  disp t p := L.disp t (p + c)
  axial _ h _ := L.axial _ h _
  small _ h _ := L.small _ h _
  lip _ h p q := by simpa only [add_sub_add_right_eq_sub] using L.lip _ h (p + c) (q + c)
  reg := L.reg.comp (RegularOn.id.fst.prod (RegularOn.id.snd.add (RegularOn.const _))) (fun _ h => h)
  jet _ h _ := L.jet _ h _

theorem Stamp.minus (s : Stamp Ω d r u f k a θ) (c : AsymptoticVector3) (f' : 𝓡)
    (e : k * f' = k * f - c 2) (h : MapsTo (fun p => u p - c) Ω rim) :
    Stamp Ω d r (fun p => u p - c) f' k a θ := { s with
  image := h
  reg := s.reg.sub (RegularOn.const _)
  axial hp := by rw [Pi.sub_apply, s.axial hp, mul_add, mul_add, e, add_sub_assoc]
  horizontal hp hq eq := by
    rw [map_sub, map_sub, sub_sub_sub_cancel_right, s.horizontal hp hq eq]
  scan_jet hp := (s.scan_jet hp).sub_const _
  inj hp hq he := s.inj hp hq (same_of_sub he)
  leaf := by
    obtain ⟨L, hL, t⟩ := s.leaf
    refine ⟨recenter L c, fun τ hτ n hn x => ?_, fun p q τ hp hq he hτ => ?_⟩
    · change L.disp τ (x + _ + c) = L.disp τ (x + c)
      rw [add_right_comm]
      exact hL τ hτ n hn _
    · change ‖u p - c - (u q - c + L.disp τ (u q - c + c))‖ ≤ _
      rw [sub_add_cancel, sub_add_eq_add_sub, sub_sub_sub_cancel_right]
      exact t hp hq he hτ
}

/-! ## Contact

At small enough widths in the labels, a simultaneous shift does
not increase the output separation. The near case uses an explicit
local inverse; the far case uses the ambient leaf.
-/

variable {b : ℝ}

/-- Leaf displacement is Lipschitz even across the seam. -/
theorem leaf_lip {L : Leaf} (hL : L.Periodic) {τ} (h : ‖τ‖ < 1)
    (hp : p ∈ rim) (hq : q ∈ rim) :
    ‖L.disp τ p - L.disp τ q‖ ≤ ‖ring p - ring q‖ := by
  rcases le_or_gt 1 ‖ring p - ring q‖ with big | small
  · exact (um_sub (L.small τ h p) (L.small τ h q)).trans (h.le.trans big)
  obtain ⟨n, hn, e⟩ := ring_close hq hp small
  rw [← hL τ h n hn p, ← e]
  exact (L.lip τ h ..).trans (mul_le_of_le_one_left (norm_nonneg _) h.le)

theorem Stamp.lip (s : Stamp Ω d r u f k a θ)
    (hp : p ∈ Ω) (hq : q ∈ Ω) (h : d ^ 2 * ‖p 2 - q 2‖ < 1)
    (h₁ : d⁻¹ * ‖p - q‖ ≤ b) (h₂ : d ^ 2 * ‖p 2 - q 2‖ ≤ b) :
    ‖u p - u q‖ ≤ b := by
  rw [← s.gear, ← norm_mul] at h h₂
  obtain ⟨L, _, t⟩ := s.leaf
  refine um_trans ((t hp hq rfl h).trans h₁) ?_
  rw [Leaf.fly, add_sub_cancel_left]
  exact (L.small _ h _).trans h₂

variable [w : Params]

abbrev buffer := Real.exp (-w.B 270)

omit [Scale] in
theorem buffer_lt : buffer < 1 :=
  (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (w.B_pos _)))

def Margin (Ω : Set AsymptoticVector3) (d : ℝ) : Prop :=
  ∀ ⦃p δ⦄, p ∈ Ω → ‖δ‖ ≤ buffer → d ^ 2 * ‖δ 2‖ < 1 → p + δ ∈ Ω

theorem disk_margin [Address] [Hall] [AddressOK] : Margin disk d := by
  intro p δ hp h _
  exact AddressOK.margin hp (by rwa [add_sub_cancel_left])

namespace Stamp

variable (s : Stamp Ω d r u f k a θ)
include s

private theorem fill (m : Margin Ω d) (hq : q ∈ Ω) (y : AsymptoticVector3) (hy : ‖y - u q‖ ≤ b)
    (small : b < 1) (tiny : d * b ≤ buffer) :
    ∃ x ∈ Ω, u x = y ∧ ‖x - q‖ ≤ d * b := by
  -- lift longitude
  let z : AsymptoticVector3 := mk3 0 ((y 2 - u q 2) / k)
  have dz : k * z 2 = y 2 - u q 2 := mul_div_cancel₀ _ s.k_ne
  have hz₂ : d ^ 2 * ‖z 2‖ ≤ b := by
    rw [← s.gear, ← norm_mul, dz]
    exact (norm_le_pi_norm (y - u q) 2).trans hy
  have hz : ‖z‖ ≤ d * b := by
    have hz₂' := (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ s.depth)).trans hz₂
    rw [norm_asymptoticVector3]
    refine le_trans ?_ (hz₂'.trans <| le_mul_of_one_le_left ((norm_nonneg _).trans hy) s.depth)
    exact max_le (by rw [show hor z = 0 from hor_mk3 .., norm_zero]; exact norm_nonneg _) le_rfl
  have hx := m hq (hz.trans tiny) (hz₂.trans_lt small)
  have hd : ‖u (q + z) - u q‖ ≤ b := by
    apply s.lip hx hq
    · rw [Pi.add_apply, add_sub_cancel_left]
      exact hz₂.trans_lt small
    · rwa [add_sub_cancel_left, inv_mul_le_iff₀ s.pos]
    · rwa [Pi.add_apply, add_sub_cancel_left]
  have h2 : u (q + z) 2 = y 2 := by
    rw [← sub_left_inj (a := u q 2), s.diff₂ hx hq, Pi.add_apply, add_sub_cancel_left, dz]
  -- adjust horizontally
  let G := O2.proper (θ ((q + z) 2))
  let v := G⁻¹.act2 (a⁻¹ • hor (y - u (q + z)))
  have hv : ‖inj2 v‖ ≤ d * b := by
    rw [norm_inj2]
    unfold v
    rw [O2.norm_act2, norm_smul, norm_inv, s.width, inv_inv]
    exact mul_le_mul_of_nonneg_left ((norm_hor_le _).trans (um_trans' hy hd)) s.pos.le
  have ha := m hx (hv.trans tiny)
    (by rw [inj2_two, norm_zero, mul_zero]; exact zero_lt_one)
  refine ⟨_, ha, ?_, um_trans (by rwa [add_sub_cancel_left]) (by rwa [add_sub_cancel_left])⟩
  have e : (q + z + inj2 v) 2 = (q + z) 2 := by rw [Pi.add_apply, inj2_two, add_zero]
  rw [← sub_left_inj (a := u (q + z)), s.diff ha hx e, e, map_add,
    add_sub_cancel_left, hor_inj2]
  change inj2 (a • G.act2 (G⁻¹.act2 _)) = _
  rw [O2.act2_inv_cancel, smul_inv_smul₀ s.positive.ne']
  exact ext_hor (hor_inj2 _) (by rw [inj2_two, Pi.sub_apply, h2, sub_self])

variable {δ : AsymptoticVector3}

/-- Increment on the lifted address. -/
theorem contact (m : Margin Ω d) (hp : p ∈ Ω) (hq : q ∈ Ω)
    (hδ : ‖δ‖ ≤ buffer) (hz : d ^ 2 * ‖δ 2‖ < 1) :
    ‖(u (p + δ) - u p) - (u (q + δ) - u q)‖ ≤ ‖ring (u p) - ring (u q)‖ := by
  let R := ‖ring (u p) - ring (u q)‖
  change _ ≤ R
  rcases le_total (d * R) buffer with near | far
  · have small : R < 1 :=
      (le_mul_of_one_le_left (norm_nonneg _) s.depth).trans_lt (near.trans_lt buffer_lt)
    obtain ⟨n, hn, e⟩ := ring_close (s.image hq) (s.image hp) small
    obtain ⟨x, hx, ex, dx⟩ := s.fill m hq _ e.le small near
    have eq : p = x := s.inj hp hx ⟨n, hn, ex.symm⟩
    subst x
    have h : ‖u p - u q‖ ≤ R := by rw [ex]; exact e.le
    have z : d ^ 2 * ‖(p + δ) 2 - (q + δ) 2‖ ≤ R := by
      rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub, ← s.gear,
        ← norm_mul, ← s.diff₂ hp hq]
      exact (norm_le_pi_norm (u p - u q) 2).trans h
    rw [sub_sub_sub_comm]
    refine um_sub (s.lip (m hp hδ hz) (m hq hδ hz) (z.trans_lt small) ?_ z) h
    rwa [add_sub_add_right_eq_sub, inv_mul_le_iff₀ s.pos]
  · obtain ⟨L, hL, t⟩ := s.leaf
    have hτ : ‖k * δ 2‖ < 1 := by rwa [norm_mul, s.gear]
    have fly {x} (hx : x ∈ Ω) : ‖u (x + δ) - u x - L.disp (k * δ 2) (u x)‖ ≤ R := by
      rw [sub_sub]
      refine (t (m hx hδ hz) hx ?_ hτ).trans ?_
      · rw [Pi.add_apply, add_sub_cancel_left]
      rw [add_sub_cancel_left, inv_mul_le_iff₀ s.pos]
      exact hδ.trans far
    exact um_trans (fly hp) (um_trans' (leaf_lip hL hτ (s.image hp) (s.image hq)) (fly hq))

theorem pose_contact (m : Margin Ω d) (hp : p ∈ Ω) (hq : q ∈ Ω)
    (hδ : ‖δ‖ ≤ buffer) (hz : d ^ 2 * ‖δ 2‖ < 1) :
    ‖pose r u (p + δ) - pose r u (q + δ)‖ ≤ ‖pose r u p - pose r u q‖ := by
  rw [s.pose_dist, s.pose_dist]
  rcases le_or_gt 1 ‖ring (u p) - ring (u q)‖ with big | small
  · exact (um_sub (ring_jet _).norm (ring_jet _).norm).trans big
  obtain ⟨n, hn, e⟩ := ring_close (s.image hq) (s.image hp) small
  rw [← ring_repeats n hn (u (p + δ))]
  refine (ring_lip ..).trans (um_trans (y := u (q + δ) + (shift n (u p) - u q)) ?_ ?_)
  · rw [← sub_sub, sub_sub_sub_comm, shift,
      shift, add_sub_add_right_eq_sub]
    exact s.contact m hp hq hδ hz
  · rw [add_sub_cancel_left, e]

end Stamp

end

/-!
## Composing stamps

A single lemma handles all three types of winding: room fold, split,
and spine on the whole connected Ward. In particular the spine is
affine as required across the input slice: after splitting, the
horizontal span of a slice already has norm < 1.

The new vertical scan jet is a direct composition. We don't compose
to get the full jets: that could be far too expensive horizontally.
-/

open Filter

/-- A winding step at depth d, on inputs in D. No condition that
it respects the period in longitude. -/
structure Press (d : ℝ) (D : Set AsymptoticVector3)
    (N : AsymptoticVector3 → AsymptoticVector3) (m α σ : 𝓡) (φ : 𝓡 → 𝓡) : Prop where
  fast : 1 ≤ ‖m‖
  pos : 0 < α
  unit : ‖σ‖ = 1
  jac : σ ^ 3 * α ^ 2 * m = 1
  reg : Regular N
  axial (x) : N x 2 = m * x 2
  jet {x} : x ∈ D → CJetOffset {v | ‖v‖ ≤ ‖m‖⁻¹} N x 1
  angle (z) : JetBound {v | ‖v‖ ≤ 1} φ z 1
  horizontal {x y} : x ∈ D → x 2 = y 2 → ‖x - y‖ ≤ d⁻¹ →
    hor (N x) - hor (N y) = α • O2.rotate2 (φ (x 2)) (hor x - hor y)
  inj {x y} : x ∈ D → y ∈ D → Same (N x) (N y) → Same x y
  push (L : Leaf) : L.Periodic → ∃ S : Leaf, S.Periodic ∧
    ∀ x ∈ D, ∀ τ, ‖τ‖ < 1 → S.fly τ (N x) = N (L.fly (τ / m) x)

variable {Ω : Set AsymptoticVector3} {d : ℝ} {r : 𝓡} {u : AsymptoticVector3 → AsymptoticVector3}
variable {f k a : 𝓡} {θ : 𝓡 → 𝓡} {p q : AsymptoticVector3}
variable {x y : AsymptoticVector3}

theorem Stamp.diam (s : Stamp Ω d r u f k a θ)
    (hp : p ∈ Ω) (hq : q ∈ Ω) (h : ‖k * (p 2 - q 2)‖ ≤ 1) :
    ‖p - q‖ ≤ 1 := by
  rw [norm_asymptoticVector3, map_sub, Pi.sub_apply]
  rw [norm_mul, s.gear] at h
  exact max_le (um_sub (s.narrow hp) (s.narrow hq))
    ((le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ s.depth)).trans h)

namespace Press

variable {D : Set AsymptoticVector3}
  {N : AsymptoticVector3 → AsymptoticVector3} {m α σ : 𝓡} {φ : 𝓡 → 𝓡}
variable (h : Press d D N m α σ φ)

open Real (sqrt)

include h

theorem mp : 0 < ‖m‖ := zero_lt_one.trans_le h.fast

theorem width : ‖α‖ = (sqrt ‖m‖)⁻¹ := by
  have e := congrArg norm h.jac
  rw [norm_mul, norm_mul, norm_pow, norm_pow, h.unit, one_pow, one_mul, norm_one] at e
  have g := congrArg sqrt e
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at g
  exact eq_inv_of_mul_eq_one_left g

theorem horizontal_norm (hx : x ∈ D) (e : x 2 = y 2) (g : ‖x - y‖ ≤ d⁻¹) :
    ‖N x - N y‖ = ‖α‖ * ‖x - y‖ := by
  rw [norm_asymptoticVector3, norm_asymptoticVector3 (x - y), map_sub, map_sub, h.horizontal hx e g]
  simp only [Pi.sub_apply, h.axial, e, sub_self, norm_zero, max_eq_left (norm_nonneg _)]
  rw [norm_smul, O2.norm_act2]

theorem leaf (s : Stamp Ω d r u f k a θ) (hu : MapsTo u Ω D) :
    ∃ S : Leaf, S.Periodic ∧ Shadows Ω (d * sqrt ‖m‖) (N ∘ u) (m * k) S := by
  obtain ⟨L, hL, t⟩ := s.leaf
  obtain ⟨S, hS, push⟩ := h.push L hL
  refine ⟨S, hS, ?_⟩
  intro p q τ hp hq e hτ
  have i : τ / m = k * (p 2 - q 2) := by
    rw [e, mul_assoc, mul_div_cancel_left₀ _ (norm_pos_iff.mp h.mp)]
  have j : ‖τ / m‖ < 1 := by rw [norm_div]; exact (div_lt_one h.mp).mpr (hτ.trans_le h.fast)
  have near := t hp hq i j
  rw [Function.comp_apply, Function.comp_apply, push _ (hu hq) _ hτ,
    h.horizontal_norm (hu hp) ?_ ?_, mul_inv_rev, h.width, mul_assoc]
  · exact mul_le_mul_of_nonneg_left near (inv_nonneg.mpr (Real.sqrt_nonneg _))
  · rw [Leaf.fly, Pi.add_apply, L.axial _ j, i, ← s.diff₂ hp hq, add_sub_cancel]
  · exact near.trans (mul_le_of_le_one_right (inv_nonneg.mpr s.pos.le)
      (s.diam hp hq (by rw [← i]; exact j.le)))

omit h in
theorem phase_jet (s : Stamp Ω d r u f k a θ) (z) :
    CJetOffset (scanDirs d) (fun z => k * (z + f)) z 1 := by
  have j : CJetOffset (scanDirs d) (fun x => x) z (vertical d) :=
    .id_box z s.vp.le
  exact ((j.add_const f).const_mul k).mono
    (by rw [s.gear, vertical, mul_inv_cancel₀ (pow_pos s.pos 2).ne'])

theorem narrower : ∀ v ∈ scanDirs (d * sqrt ‖m‖), m • v ∈ scanDirs d := by
  simp only [scanDirs, mem_ofPred_eq, vertical, mul_pow, Real.sq_sqrt (norm_nonneg _),
    mul_inv_rev, norm_smul]
  exact fun _ hv => (le_inv_mul_iff₀ h.mp).mp hv

theorem sub : scanDirs (d * sqrt ‖m‖) ⊆ scanDirs d := by
  intro v hv
  have g : ‖m • v‖ ≤ _ := h.narrower _ hv
  rw [norm_smul] at g
  exact (le_mul_of_one_le_left (norm_nonneg _) h.fast).trans g

theorem stamp (s : Stamp Ω d r u f k a θ) (hu : MapsTo u Ω D)
    (him : MapsTo (N ∘ u) Ω rim) :
    Stamp Ω (d * sqrt ‖m‖) (r * σ) (N ∘ u) f (m * k) (α * a)
      (fun z => φ (k * (z + f)) + θ z) where
  narrow := s.narrow
  op := s.op
  depth := one_le_mul_of_one_le_of_one_le s.depth (Real.one_le_sqrt.mpr h.fast)
  unit := by rw [norm_mul, s.unit, h.unit, one_mul]
  gear := by rw [norm_mul, s.gear, mul_pow, Real.sq_sqrt (norm_nonneg _), mul_comm]
  width := by rw [norm_mul, h.width, s.width, mul_inv_rev]
  positive := mul_pos h.pos s.positive
  jac := by
    rw [mul_pow, mul_pow]
    calc
      _ = (σ ^ 3 * α ^ 2 * m) * (r ^ 3 * (a ^ 2 * k)) := by ac_rfl
      _ = 1 := by rw [h.jac, s.jac, one_mul]
  image := him
  reg := h.reg.after s.reg
  axial hp := by rw [Function.comp_apply, h.axial, s.axial hp, mul_assoc]
  inj hp hq he := s.inj hp hq (h.inj (hu hp) (hu hq) he)
  leaf := h.leaf s hu
  angle z :=
    (((h.angle _).comp_offset (phase_jet s z)).add_same (s.angle z)).mono_set h.sub
  scan_jet hp := by
    have v := (s.scan_jet hp).shrink (norm_pos_iff.mp h.mp) h.sub h.narrower
    rw [one_div] at v
    have T := CJetOffset.comp_ball (h.jet (by rw [Function.comp_apply, scan_self]; exact hu hp)) v
    exact T
  horizontal {p q} hp hq e := by
    have z : u p 2 = u q 2 := by rw [s.axial hp, s.axial hq, e]
    have w : ‖u p - u q‖ ≤ d⁻¹ := by
      rw [s.diff hp hq e, norm_inj2, norm_smul, O2.norm_act2, s.width]
      exact mul_le_of_le_one_right (inv_nonneg.mpr s.pos.le) (um_sub (s.narrow hp) (s.narrow hq))
    rw [Function.comp_apply, Function.comp_apply, h.horizontal (hu hp) z w, s.axial hp,
      s.horizontal hp hq e, map_smul, mul_smul]
    simp only [O2.rotate2, O2.proper_add, O2.mul_act2]

end Press

end PressureFeedback.WindingPlacement

end

end OAI.MathematicalPhysics.NavierStokes
