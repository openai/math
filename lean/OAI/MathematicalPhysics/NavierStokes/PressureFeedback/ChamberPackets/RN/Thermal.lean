module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.Weather


open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.RN
open VX Set Hall Kit Zone Finish
open scoped FastNormed FastVector FastPacket ContDiff

variable {u v X X' : Wind} {G : Tensor} {ρ : Scalar}

/-! ## Laplacian identity and gauge -/

open Function in
lemma lap_physical (hx : Moves X) (hu : Good u) (t x) :
    coordLaplacian (u t ∘ invFun (X t)) (X t x) =
      lapFrame (invT (dx X)) u t x := by
  have e i : partialDeriv i (u t ∘ invFun (X t)) =
      del (invT (dx X)) i u t ∘ invFun (X t) := by
    funext y
    obtain ⟨z, rfl⟩ := (hx.bijective t).2 y
    rw [hx.physical_pd hu, comp_apply, hx.inv_apply]
    rfl
  unfold coordLaplacian lapFrame
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e, hx.physical_pd (good_del hx.good_matrix i hu)]
  rfl

/-- Leading label operator before viscosity. -/
def lead (X q : Wind) :=
  tr (dx X) ⊡ lapFrame (invT (dx X)) (tr (invT (dx X)) ⊡ q)

lemma lead_good (hx : Moves X) (hu : Good u) : Good (lead X u) :=
  hx.good.dx.tr.act (good_lapFrame hx.good_matrix (hx.good_matrix.tr.act hu))

lemma lead_sub (hx : Moves X) (hu : Good u) (hv : Good v) :
    lead X (u - v) = lead X u - lead X v := by
  have h := hx.good_matrix.tr
  unfold lead
  rw [act_sub, lapFrame_sub hx.good_matrix (h.act hu) (h.act hv), act_sub]

private lemma curl_cancel (hx : Moves X) (hu : Good u) :
    rot (lead X u + tension X (density X) (rot u)) = 0 := by
  let v := tr (invT (dx X)) ⊡ u
  have hv : Good v := hx.good_matrix.tr.act hu
  funext t
  let φ := v t ∘ Function.invFun (X t)
  have hp : ContDiff ℝ ∞ φ := (hv.smooth t).comp (hx.good_inv.smooth t)
  have hd : ContDiff ℝ 2 (coordDivergence φ) := contDiff_coordDivergence hp (by decide)
  have he : carry (X t) (rot u t) = curl φ := (hx.curl_placed t (hu.diff t)).symm
  have hm (x) : lead X u t x = pullOne (X t) (coordLaplacian φ) x := by
    unfold φ
    rw [pullOne, jacobian_eq_fderiv, ofRealMat_real, lap_physical hx hv]; rfl
  have eq : (lead X u + tension X (density X) (rot u)) t =
      grad (coordDivergence φ ∘ X t) := by
    funext x
    rw [Pi.add_apply, hx.tension_eq hu.rot, he, Pi.add_apply, hm]
    change _ = grad (fun y => coordDivergence φ (X t y)) x
    rw [← pullOne_grad (hx.good.diff ..) (hd.differentiable (by decide) _)]
    unfold pullOne
    rw [← map_add, curl_curl ((hp.of_le (by decide)).contDiffAt)]
    simp
  rw [rot, eq]
  exact funext fun _ => curl_grad (hd.comp ((hx.good.smooth t).of_le (by decide))).contDiffAt

lemma curlFrame_sub (G) (hu : Good u) (hv : Good v) :
    curlFrame G (u - v) = curlFrame G u - curlFrame G v := by
  unfold curlFrame
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hu.dx_sub hv, sub_act, wedge_sub]

lemma tension_sub (hx : Moves X) (hr : Good ρ) (hu : Good u) (hv : Good v) :
    tension X ρ (u - v) = tension X ρ u - tension X ρ v := by
  unfold tension body
  rw [act_sub, smul_sub, curlFrame_sub, act_sub]
  · exact hr.smul (hx.good.dx.act hu)
  exact hr.smul (hx.good.dx.act hv)

section
variable [Hall]

/-- Gauge **before** viscosity. -/
def gauge (q : Wind) : Wind :=
  lead Y q + tension Y (density Y) (rot q)

lemma gauge_good (hu : Good u) : Good (gauge u) :=
  (lead_good model.moves hu).add (model.moves.good_tension model.moves.good_density hu.rot)

lemma gauge_rot (hu : Good u) : rot (p.ν • gauge u) = 0 := by
  have e : rot (gauge u) = 0 := curl_cancel model.moves hu
  have es : rot (p.ν • gauge u) = p.ν • rot (gauge u) :=
    funext fun _ => curl_op.const_smul_pi ..
  rw [es, e, smul_zero]

lemma gauge_sub (hu : Good u) (hv : Good v) : gauge (u - v) = gauge u - gauge v := by
  unfold gauge
  rw [lead_sub model.moves hu hv, hu.rot_sub hv,
    tension_sub model.moves model.moves.good_density hu.rot hv.rot, sub_add_sub_comm]

end

/-! ## Leading term estimate

Compare two nominal operators:
* transformed one-form heat, using nominal Y;
* label componentwise heat, using muted coordinates.

The latter is `chill`, paid for by the thermal parametrix.
They are both second order; we telescope a first order
commutation cost (`drag_fee`).
-/

lemma dx_act (hG : Good G) (hu : Good u) (t x a) :
    dx (G ⊡ u) t x a = G t x (dx u t x a) + dx G t x a (u t x) := by
  unfold dx act
  rw [fderiv_clm_apply (hG.diff ..) (hu.diff ..)]
  rfl

private lemma del_act (hG : Good G) (hu : Good u) (J i) :
    del J i (G ⊡ u) = G ⊡ del J i u + (fun t x => dx G t x (col J i t x)) ⊡ u :=
  funext fun _ => funext fun _ => dx_act hG hu ..

lemma act_sum (G) (u : Fin 3 → Wind) :
    G ⊡ (∑ i, u i) = ∑ i, G ⊡ u i := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, act_add, act_add]

section

variable [Hall] {k : ℕ} {s : Pass} {A B : ℝ}

lemma Paid.col (hg : Paid plain k s free G A) (i) :
    Paid plain k s free (col G i) A :=
  hg.column i

lemma Paid.del (hg : Paid plain k s free G B) (hu : Paid plain (k+1) s rim u A) (i) :
    Paid plain k s rim (del G i u) (p.a 882 * B * p.V * A) :=
  (hu.dx.act (hg.col i)).weaken (by spend [hg.nonneg, hu.nonneg])

private def drag (u : Wind) (i : Fin 3) :=
  tr F ⊡ del (invT F) i u - del f.muteInv i (tr F ⊡ u)

private lemma drag_fee (hu : Paid plain (k+1) s rim u A) (i) :
    Paid plain k s rim (drag u i) ((p.a 899.45)⁻¹ * p.V * A) := by
  have hk : k ≤ 379 := Nat.le_of_succ_le_succ hu.rank
  have hf := ((matrix s).order hk).tr
  -- When the derivative hits the nominal matrix we
  -- pay using its unscaled derivative.
  have hv := (hf.unscaled.clm (((mute_cost s).order hu.down.rank).col i)).clm hu.down
  have hd := ((mute_delta s).order hu.down.rank).del hu i
  have e : del (f.muteInv - invT F) i u = del f.muteInv i u - del (invT F) i u := act_sub
  refine ((((hf.base.act hd).add hv).neg).congr ?_).weaken (by spend [hu.nonneg])
  rw [drag, del_act hf.good hu.good, e, act_sub]
  change _ = -(_ + (fun t x => dx (tr F) t x (col f.muteInv i t x)) ⊡ u)
  abel

private def drag₂ (u : Wind) (i : Fin 3) :=
  tr F ⊡ del (invT F) i (del (invT F) i u) - del f.muteInv i (del f.muteInv i (tr F ⊡ u))

private lemma drag₂_fee (hu : Paid plain (k+2) s rim u A) (i) :
    Paid plain k s rim (drag₂ u i) ((p.a 899.4)⁻¹ * p.V ^ 2 * A) := by
  have hi := ((inverse s).scaled.order hu.down.rank).del hu i
  have hf := ((matrix s).scaled.order hu.rank).tr
  have ha := drag_fee hi i
  have hb := ((mute_cost s).order hu.down.down.rank).del (drag_fee hu i) i
  refine ((ha.add hb).congr ?_).weaken (by spend [hu.nonneg])
  unfold drag₂ drag
  rw [del_sub (hf.good.act hi.good)
    (good_del stage.mute_good i (hf.good.act hu.good)), sub_add_sub_cancel]

private lemma matrix_cancel (q) : tr F ⊡ tr (invT F) ⊡ q = q := by
  funext t x
  change (transp (F t x) * transp (F t x).inverse) _ = _
  rw [← transp_mul, mat_inverse_mul (model.moves.det_pos t x).ne', transp_one]
  rfl

lemma lead_fee (hu : Paid plain (k+2) s rim u A) :
    Paid plain k s rim (p.ν • lead Y u - f.chill p u) ((p.a 899.3)⁻¹ * A) := by
  have hi := ((inverse s).scaled.order hu.rank).tr.act hu
  rw [← lapFrame_chill, ← smul_sub]
  refine (((Paid.sum_three (drag₂_fee hi)).congr ?_).const_smul _).weaken
    (by spend [hu.nonneg, abs_of_pos p.ν_pos])
  rw [lead, lapFrame, lapFrame, act_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [drag₂, matrix_cancel]; rfl

end

/-! ## Plain diffusion costs

Factor tension through the derivative of DX-times-input,
to expose the commutation with a horizontal directional
derivative. -/

private def twist (G M : Tensor) :=
  ∑ i, basisV i ⋏₃ M ⊡ G ⊡ basisV i

private def pipe (X u : Wind) :=
  tr (dx X) ⊡ twist (invT (dx X)) (dx (dx X ⊡ u))

private lemma factor (X ρ u) : tension X ρ u = pipe X (ρ • u) := by
  have e : body X ρ u = dx X ⊡ (ρ • u) :=
    funext fun t => funext fun x => (map_smul (dx X t x) (ρ t x) (u t x)).symm
  rw [tension, e]; rfl

private lemma pipe_sub (hx : Moves X) (hu : Good u) (hv : Good v) :
    pipe X (u - v) = pipe X u - pipe X v := by
  have h := tension_sub hx (show Good (1 : Scalar) from .const _) hu hv
  simpa only [factor, one_smul] using h

private lemma twist_diff (G G' M M') :
    twist G M - twist G' M' =
      twist (G - G') M + twist G' (M - M') := by
  unfold twist
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [sub_act, act_sub, sub_act, wedge_sub, wedge_sub, sub_add_sub_cancel]

private lemma inside_diff (hx : Moves X) (hx' : Moves X') (hu : Good u) :
    dx (dx X ⊡ u) - dx (dx X' ⊡ u) =
      dx ((dx X - dx X') ⊡ u) := by
  rw [sub_act, (hx.good.dx.act hu).dx_sub (hx'.good.dx.act hu)]

variable [Hall] {k : ℕ} {s s' : Pass} {A B D : ℝ}

private lemma Paid.twist {G M : Tensor} (hG : Paid plain k s free G B)
    (hM : Paid plain k s rim M A) :
    Paid plain k s rim (twist G M) (p.a 882 * (B * A)) := by
  have each (i : Fin 3) :
      Paid plain k s rim (basisV i ⋏₃ M ⊡ G ⊡ basisV i) (p.a 881 * (A * B)) := by
    apply (hM.act (hG.col i)).map_unit (crossCLM ℝ (unitVec i))
    exact ((crossCLM ℝ).le_opNorm _).trans (by rw [norm_unitVec, mul_one]; exact norm_crossCLM_le)
  exact (sum_three each).weaken (by spend [hG.nonneg, hM.nonneg])

private lemma pipe_bound (h : Spot k s X D)
    (hp : Paid plain k s rim (dx (dx X ⊡ u)) A) :
    Paid plain k s rim (pipe X u) (p.a 892 * A) :=
  (h.matrix_cost.tr.act (h.inverse_cost.twist hp)).weaken (by spend [hp.nonneg])

/-- Lipschitz everywhere that DX-times-input has an affordable
derivative and Lipschitz cost on that derivative. -/
private lemma pipe_bound_lip (h : Spot k s X D) (h' : Spot k s X' D)
    (hl : Paid rich k s here (X - X') B) (gap : Gap s s')
    (hp : Paid plain k s' rim (dx (dx X ⊡ u)) A)
    (hd : Paid plain k s' rim (dx (dx X ⊡ u) - dx (dx X' ⊡ u)) (A * B)) :
    Paid plain k s' rim (pipe X u - pipe X' u) (p.a 892 * A * B) := by
  have hv := (h.inverse_cost.slot gap.le).twist hp
  have hw := (((h.inverse_lip h' hl gap).slot gap.le).twist hp).add
    ((h'.inverse_cost.slot gap.le).twist hd)
  have he := ((h.matrix_lip h' hl).localize.slot gap.le).tr.act hv
  have ht := (h'.matrix_cost.tr.slot gap.le).act hw
  refine ((he.add ht).congr ?_).weaken (by spend [hp.nonneg, hl.nonneg])
  have es : tr (dx X - dx X') = tr (dx X) - tr (dx X') :=
    funext fun t => funext fun x => map_sub (transpCLM ℝ) (dx X t x) (dx X' t x)
  rw [← twist_diff, es, act_sub, sub_act, sub_add_sub_cancel]
  rfl

private lemma pipe_cost (h : Spot (k+1) s X D) (hu : Paid plain (k+1) s rim u A) :
    Paid plain k s rim (pipe X u) (p.a 893 * p.V * A) :=
  (pipe_bound h.down (h.matrix_cost.act hu).dx).weaken (by spend [hu.nonneg])

private lemma pipe_lip (h : Spot (k+1) s X D) (h' : Spot (k+1) s X' D)
    (hl : Paid rich (k+1) s here (X - X') B) (hu : Paid plain (k+1) s rim u A) (gap : Gap s s') :
    Paid plain k s' rim (pipe X u - pipe X' u) (p.a 893 * p.V * A * B) := by
  refine (pipe_bound_lip h.down h'.down hl.down gap
    ((h.matrix_cost.act hu).dx.slot gap.le) ?_).weaken (by spend [hu.nonneg, hl.nonneg])
  rw [inside_diff h.moves h'.moves hu.good]
  exact ((((h.matrix_lip h' hl).localize.act hu).dx).slot gap.le).weaken
    (by spend [hu.nonneg, hl.nonneg])

/-! ## An essential improvement

For the nominal label vorticity, *even the displaced*
`pipe` operator costs on an earlier scale than V. -/

open ContinuousLinearMap in
/-- Symmetry trades the costly derivative of displaced matrix
for a cheap horizontal derivative. -/
private lemma unscaled (hu : Paid rich (k+1) s here u B) (gap : Gap s s') :
    Paid plain k s' rim (dx (dx u ⊡ η₀)) (p.a 892 * B) := by
  have he := (launch s).order hu.down.cap
  have ha := (hu.unscaled.down.bilin he.unscaled (compL ℝ R3 R3 R3)
    ((norm_compL_le ..).trans (by norm_num))).slot gap.le
  have hb := hu.unscaled.horizontal gap
  refine ((ha.add hb).congr ?_).weaken (by spend [hu.nonneg])
  funext t x
  apply ContinuousLinearMap.ext
  intro a
  rw [dx_act hu.good.dx model.launch]
  congr 1
  exact (hu.good.smooth t).contDiffAt.isSymmSndFDerivAt (by simp) _ _

private lemma unscaled_diff (h : Spot (k+1) s X D) (h' : Spot (k+1) s X' D)
    (hl : Paid rich (k+1) s here (X - X') B) (gap : Gap s s') :
    Paid plain k s' rim (dx (dx X ⊡ η₀) - dx (dx X' ⊡ η₀)) (p.a 892 * B) := by
  rw [inside_diff h.moves h'.moves model.launch,
    ← h.moves.good.dx_sub h'.moves.good]
  exact unscaled hl gap

private lemma unscaled_pos (h : Spot (k+1) s X D) (gap : Gap s s') :
    Paid plain k s' rim (dx (dx X ⊡ η₀)) (p.a 893) := by
  have hk := h.down.cap
  have hy := (((matrix s').order hk).act ((launch s').order hk)).unscaled
  have hd := unscaled_diff h h.reference h.offset gap
  exact ((hd.add hy).congr (sub_add_cancel ..).symm).weaken (by spend [h.small])

private lemma pipe_launch (h : Spot (k+1) s X D) (gap : Gap s s') :
    Paid plain k s' rim (pipe X η₀) (p.a 894) :=
  (pipe_bound (h.down.slot gap.le) (unscaled_pos h gap)).weaken (by spend [])

private lemma pipe_launch_lip (h : Spot (k+1) s X D) (h' : Spot (k+1) s X' D)
    (hl : Paid rich (k+1) s here (X - X') B) (gap : Gap s s') :
    Paid plain k s' rim (pipe X η₀ - pipe X' η₀) (p.a 894 * B) :=
  (pipe_bound_lip h.down h'.down hl.down gap (unscaled_pos h gap)
    ((unscaled_diff h h' hl gap).weaken (by spend [hl.nonneg]))).weaken (by spend [hl.nonneg])

/-! ## Working basins and thermal surcharge -/

variable [Kit]

/-- Working range for position and density.
Here `ρ` is not required to be the actual density. -/
structure Basin (k : ℕ) (s : Pass) (X : Wind) (ρ : Scalar) : Prop where
  spot : Spot k s X (W ^ 600)⁻¹
  close : Paid plain k s free (ρ - density Y) (W ^ 500)⁻¹

/-- Diffusion current (enters with a minus sign) with the given multiplier. -/
def burn (X : Wind) (ρ : Scalar) (u : Wind) :=
  μ • tension X ρ u

lemma burn_sub (hx : Moves X) (hr : Good ρ) (hu : Good u) (hv : Good v) :
    burn X ρ (u - v) = burn X ρ u - burn X ρ v := by
  unfold burn
  rw [tension_sub hx hr hu hv, smul_sub]

lemma burn_add (hx : Moves X) (hr : Good ρ) (hu : Good u) (hv : Good v) :
    burn X ρ (u + v) = burn X ρ u + burn X ρ v := by
  rw [← sub_eq_iff_eq_add, ← burn_sub hx hr (hu.add hv) hv, add_sub_cancel_right]

/-- Surcharge. `chill + tax` is the gauged operator. -/
def tax (X : Wind) (ρ : Scalar) (q : Wind) :=
  p.ν • gauge q - burn X ρ (rot q) - f.chill p q

lemma tax_sub (hx : Moves X) (hr : Good ρ) (hu : Good u) (hv : Good v) :
    tax X ρ (u - v) = tax X ρ u - tax X ρ v := by
  unfold tax
  rw [gauge_sub hu hv, hu.rot_sub hv, burn_sub hx hr hu.rot hv.rot,
    stage.chill_sub hu hv, smul_sub]
  abel

lemma tax_zero (hx : Moves X) (hr : Good ρ) : tax X ρ 0 = 0 := by
  simpa using tax_sub hx hr .zero .zero

namespace Basin

lemma order (h : Basin k s X ρ) {i} (hi : i ≤ k) : Basin i s X ρ :=
  ⟨h.spot.order hi, h.close.order hi⟩

lemma slot (h : Basin k s X ρ) (hs : s ≤ s') : Basin k s' X ρ :=
  ⟨h.spot.slot hs, h.close.slot hs⟩

lemma actual (h : Spot k s X (W ^ 600)⁻¹) (hs : mark 2 ≤ s) :
    Basin k s X (density X) := by
  refine ⟨h, ?_⟩
  exact (((h.density_close hs).sub (h.reference.density_close hs)).congr
    (sub_sub_sub_cancel_right ..).symm).weaken (by spend [])

lemma multiplier (h : Basin k s X ρ) :
    Paid plain k s free ρ (p.a 893) :=
  ((h.close.add h.spot.reference.density_cost).congr
    (sub_add_cancel ..).symm).weaken (by spend [])

variable (h : Basin (k+1) s X ρ)
include h

lemma tension_cost (hu : Paid plain (k+1) s rim u A) :
    Paid plain k s rim (tension X ρ u) (p.a 894 * p.V * A) := by
  rw [factor]
  exact (pipe_cost h.spot (h.multiplier.smul hu)).weaken (by spend [hu.nonneg])

lemma burn_cost (hu : Paid plain (k+1) s rim u A) :
    Paid plain k s rim (burn X ρ u) (p.a 895 * p.V⁻¹ * A) :=
  (((visc_price s).base.order h.spot.down.cap).smul
    (h.tension_cost hu)).weaken (by spend [hu.nonneg])

private lemma tension_close (hu : Paid plain (k+1) s rim u A) (gap : Gap s s') :
    Paid plain k s' rim
      (tension X ρ u - tension Y (density Y) u)
      ((W ^ 490)⁻¹ * p.V * A) := by
  rw [factor, factor]
  have hb := pipe_lip h.spot h.spot.reference h.spot.offset (h.multiplier.smul hu) gap
  have hc := (pipe_cost h.spot.reference (h.close.smul hu)).slot gap.le
  refine ((hb.add hc).congr ?_).weaken (by spend [hu.nonneg])
  rw [sub_smul, pipe_sub model.moves, sub_add_sub_cancel]
  · exact (h.multiplier.smul hu).good
  · exact (h.spot.reference.density_cost.smul hu).good

/-- Surcharge is much cheaper than uncorrected heat. -/
lemma tax_cost {q : Wind} (hq : Paid plain (k+2) s rim q A) (gap : Gap s s') :
    Paid plain k s' rim (tax X ρ q) ((p.a 899)⁻¹ * A) := by
  have ha := (lead_fee hq).slot gap.le
  have hb := ((warmer s').base.order h.spot.down.cap).smul
    ((h.tension_cost hq.rot).slot gap.le)
  have hc := (h.tension_close hq.rot gap).const_smul p.ν
  refine (((ha.sub hb).sub hc).congr ?_).weaken (by spend [hq.nonneg, abs_of_pos p.ν_pos])
  rw [tax, burn, gauge, smul_add, sub_smul, smul_sub]
  have : ν • tension X ρ (rot q) = p.ν • tension X ρ (rot q) := rfl
  rw [this]
  abel

/-- Cost from changing the spot in the gauged operator. -/
lemma tax_change (h' : Basin (k+1) s X' ρ) {q : Wind}
    (hl : Paid rich (k+1) s here (X - X') B)
    (hq : Paid plain (k+2) s rim q A) (gap : Gap s s') :
    Paid plain k s' rim (tax X ρ q - tax X' ρ q) (p.a 894 * A * B) := by
  have hd := pipe_lip h.spot h'.spot hl (h.multiplier.smul hq.rot) gap
  have hb := ((visc_price s').base.order h.spot.down.cap).smul hd
  refine (hb.neg.congr ?_).weaken (by spend [hq.nonneg, hl.nonneg])
  unfold tax burn
  rw [factor, factor, smul_sub]
  abel

/-! ## Mild source

The thermal source coming from the launched vorticity is
unusually cheap. We tap into this for the nonlinear iteration.
-/

lemma mild (hun : Paid plain (k+1) s rim (ρ • u - η₀) (W ^ 900)⁻¹)
    (gap : Gap s s') :
    Paid plain k s' rim (burn X ρ u) ((W ^ 880)⁻¹ * p.V⁻¹) := by
  have hg : Good (ρ • u) := sub_add_cancel (ρ • u) η₀ ▸ hun.good.add model.launch
  have hp := (pipe_cost h.spot hun).slot gap.le
  rw [pipe_sub h.spot.moves hg model.launch] at hp
  have hv := (hp.add (pipe_launch h.spot gap)).congr (sub_add_cancel ..).symm
  rw [burn, factor]
  exact (((visc_price s').base.order h.spot.down.cap).smul hv).weaken (by spend [])

lemma mild_lip (h' : Basin (k+1) s X' ρ)
    (hl : Paid rich (k+1) s here (X - X') B)
    (hun : Paid plain (k+1) s rim (ρ • u - η₀) (W ^ 900)⁻¹)
    (gap : Gap s s') :
    Paid plain k s' rim (burn X ρ u - burn X' ρ u) ((W ^ 880)⁻¹ * p.V⁻¹ * B) := by
  have hg : Good (ρ • u) := sub_add_cancel (ρ • u) η₀ ▸ hun.good.add model.launch
  have hp := pipe_lip h.spot h'.spot hl hun gap
  rw [pipe_sub h.spot.moves hg model.launch,
    pipe_sub h'.spot.moves hg model.launch, sub_sub_sub_comm] at hp
  have hv := (hp.add (pipe_launch_lip h.spot h'.spot hl gap)).congr (sub_add_cancel ..).symm
  rw [burn, burn, ← smul_sub, factor, factor]
  exact (((visc_price s').base.order h.spot.down.cap).smul hv).weaken (by spend [hl.nonneg])

end Basin

end PressureFeedback.ChamberPackets.RN

end

end OAI.MathematicalPhysics.NavierStokes
