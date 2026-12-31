module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Scroll
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ferries
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Analysis.NormEstimates.Absorption
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Components
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.MatrixJet

/-!
# Nearly pure shears

A stability estimate for horizontal transport with small horizontal
Jacobian scaling inversely with the time to focus. Works
even with large derivative in the passive vertical direction; the
amplification estimate costs this latter derivative only linearly.

* Generic criterion `Ferry.shear`: output the `Test` from `Cloth`
  (linearized flow bound) along trajectories.
* Apply it in scroll coordinates. For horizontal oscillation
  $O(1/t)$ at a fixed height and time $t$, interpolate on horizontal
  lines to obtain the derivative bound at the same rate over the
  line width. Use the centered integral estimate in the valuation
  to handle the inverse-time behavior through zero.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Ferry
open Set Function Analysis.AsymptoticField
open scoped FastCol Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- Shear estimate on a slice (`w` = velocity at time `r`). -/
structure Shear (w : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) (r : 𝓡) (ε L : ℝ) : Prop where
  vanishes (j) : jacobianWithin univ w x 2 j = 0
  horiz (i j) : j ≠ 2 → ‖r‖ * ‖jacobianWithin univ w x i j‖ ≤ ε
  vert (i) : ‖jacobianWithin univ w x i 2‖ ≤ L

private lemma shear_mulVec {w x r ε L} (h : Shear w x r ε L) (he : 0 ≤ ε) (z : AsymptoticVector3) :
    ‖r‖ * ‖jacobianWithin univ w x *ᵥ z‖ ≤ max (ε * ‖z‖) (‖r‖ * (L * ‖z 2‖)) := by
  rw [← norm_smul]
  apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (by positivity))).mpr
  intro i
  rw [Pi.smul_apply, Matrix.mulVec, dotProduct, Finset.smul_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (le_max_of_le_left (by positivity)) (fun j _ => ?_)
  rw [norm_smul, norm_mul]
  by_cases hj : j = 2
  · subst j
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h.vert _) (norm_nonneg _)) (norm_nonneg _))
  · rw [← mul_assoc]
    exact le_max_of_le_left (mul_le_mul (h.horiz _ _ hj) (norm_le_pi_norm z j)
      (norm_nonneg _) he)

/-- Stability from a shear estimate along one path. -/
theorem shear {S : Set (𝓡 × AsymptoticVector3)}
    {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {s t p ε L C}
    (hS : IsOpen S) (hv : RegularOn (uncurry v) S)
    (hp : CTraj v p (uIcc s t)) (hm : MapsTo (fun r => (r, p r)) (uIcc s t) S)
    (hs : ∀ r ∈ uIcc s t, Shear (v r) (p r) r ε L)
    (he : 0 ≤ ε) (lt : ε < 1) (hC : 1 ≤ C) (hL : ∀ r ∈ uIcc s t, ‖r‖ * L ≤ C) :
    Test v p s t C := by
  intro z hz
  let f (r) := jacobianWithin univ (v r) (p r) *ᵥ z r
  have ni : NearlyInternalOn f (uIcc s t) :=
    ((hv.jacobianWithin_slice hS).ni.comp (.prod .id hp.ni) hm).mulVec hz.ni
  have der (r) (hr : r ∈ uIcc s t) : HasDerivWithinAt z (f r) (uIcc s t) r := by
    rw [show f r = clin v p r (z r) from by simp [f, jacobianWithin_mulVec, dirDerivWithin, clin]]
    exact hz.deriv _ hr
  -- Vertical coordinate of the variation stays constant.
  have flat r (hr : r ∈ uIcc s t) : z r 2 = z s 2 := by
    refine (hz.ni.apply 2).eq_of_deriv_zero_of_mem (fun u hu => ?_) hr
    convert hasDerivWithinAt_pi.mp (der _ hu) 2 using 1
    simp [f, Matrix.mulVec, dotProduct, (hs u hu).vanishes]
  -- Absorb a small multiple of the size of z.
  refine (AbsorptionTest.boundsOn ..).absorb_max (by positivity) lt hz.ni.interval_bounded
    (fun D _ h q hq => ?_) t right_mem_uIcc
  refine um_stay (le_max_of_le_left (le_mul_of_one_le_left (norm_nonneg _) hC)) ?_
  have sub := uIcc_subset_uIcc left_mem_uIcc hq
  rw [← intervalIntegral_eq_sub (hz.ni.mono sub) (fun _ hr => (der _ (sub hr)).mono sub), max_comm]
  -- Handles 1/r behavior, even crossing time zero.
  refine norm_intervalIntegral_le_of_center (ni.mono sub) 0 (fun r hr => ?_)
  rw [sub_zero]
  refine (shear_mulVec (hs r (sub hr)) he (z r)).trans
    (max_le_max (mul_le_mul_of_nonneg_left (h _ (sub hr)) he) ?_)
  rw [flat _ (sub hr), ← mul_assoc]
  exact mul_le_mul (hL _ (sub hr)) (norm_le_pi_norm (z s) _) (norm_nonneg _) (by positivity)

/-- Local regularity box for the shear criterion. -/
def box (H V : ℝ) : Set AsymptoticVector3 := {d | ‖d‖ ≤ H ∧ ‖d 2‖ ≤ V}

lemma ball_sub {V H} (h : V ≤ H) : Metric.closedBall 0 V ⊆ box H V := fun _ hd =>
  have k := mem_closedBall_zero_iff.mp hd
  ⟨k.trans h, (norm_le_pi_norm _ _).trans k⟩

/-- Interpolate the horizontal derivative estimate using small
oscillation at a fixed height. -/
theorem Shear.of_local {w : AsymptoticVector3 → AsymptoticVector3}
    {x : AsymptoticVector3} {r : 𝓡} {S : Set AsymptoticVector3}
    {H V M B ε L : ℝ}
    (hS : IsOpen S) (hw : RegularOn w S) (hz : ∀ᶠ y in 𝓝 x, w y 2 = 0)
    (hv : 0 < V) (hh : V ≤ H) (hd : ∀ d : AsymptoticVector3, ‖d‖ ≤ H → d 2 = 0 → x + d ∈ S)
    (hj : ∀ d : AsymptoticVector3, ‖d‖ ≤ H → d 2 = 0 → JetBound (box H V) w (x + d) M)
    (osc : ∀ d : AsymptoticVector3, ‖d‖ ≤ H → d 2 = 0 → ‖w (x + d) - w x‖ ≤ B)
    (hB : ‖r‖ * B ≤ H * ε) (hM : M ≤ V * L) :
    Shear w x r ε L := by
  have hp := hv.trans_le hh
  have z : ‖(0 : AsymptoticVector3)‖ ≤ H := by simpa using hp.le
  have hx : x ∈ S := by simpa using hd 0 z rfl
  have reg := hw.regAt (hS.mem_nhds hx)
  have coord j i : ‖jacobianWithin univ w x i j‖ ≤ ‖dirDerivWithin univ (asymptoticUnitVec j) w x‖ :=
    norm_le_pi_norm (dirDerivWithin univ (asymptoticUnitVec j) w x) i
  constructor
  · intro j
    change (dirDerivWithin univ (asymptoticUnitVec j) w x) 2 = 0
    rw [← reg.cdr.dirDerivWithin_apply, dirDerivWithin_congr_near
      (g := fun _ => 0) hz, dirDerivWithin_const]
  · intro i j ne
    -- Gain horizontal derivative control by interpolation on this line.
    obtain ⟨c, ec⟩ := exists_norm_col_eq hp
    let u := c • asymptoticUnitVec j
    have eu : ‖u‖ = H := by rw [show ‖u‖ = _ from norm_smul .., ec, norm_asymptoticUnitVec, mul_one]
    have ez : u 2 = 0 := by simp [u, asymptoticUnitVec, ne.symm]
    have sub : ({u} : Set _) ⊆ box H V :=
      singleton_subset_iff.mpr ⟨eu.le, by simpa [ez] using hv.le⟩
    have seg (t : 𝓡) (ht : ‖t‖ < 1) : ‖t • u‖ ≤ H := um_smul_left ht.le eu.le
    have segz (t : 𝓡) : (t • u) 2 = 0 := by simp [ez]
    have g : RegularOn (fun y => w y - w x) S := hw.sub (.const _)
    have jet := g.interp_segment hS
      (fun t _ ht => hd _ (seg t ht) (segz t))
      (fun t _ ht => ((hj _ (seg t ht) (segz t)).mono_set sub).sub (.const _))
      (fun t _ ht => osc _ (seg t ht) (segz t))
      0 le_rfl (by simp)
    rw [zero_smul, add_zero] at jet
    have hc : c ≠ 0 := norm_pos_iff.mp (ec.symm ▸ hp)
    have val := (jet.dirDerivWithin_of_smul_mem hc (mem_singleton (c • asymptoticUnitVec j))).norm
    rw [ec, dirDerivWithin_sub_const] at val
    refine (mul_le_mul_of_nonneg_left ((coord _ i).trans val) (norm_nonneg r)).trans ?_
    rw [← mul_div_assoc]
    exact (div_le_iff₀' hp).mpr hB
  · intro i
    -- Pay coarse vertical cost directly.
    have jet := hj 0 z rfl
    rw [add_zero] at jet
    have bnd := (jet.dirDerivWithin_of_ball_subset hv (ball_sub hh) (asymptoticUnitVec 2)).norm
    rw [norm_asymptoticUnitVec, one_mul] at bnd
    exact (coord _ i).trans (bnd.trans ((div_le_iff₀' hv).mpr hM))

end HarmonicTransfer.Ferry

/-! ## Steering a scroll

Now specialize to scrolls. The vertical derivative cost in the
criterion can be paid from scroll size. Thus we reduce to checking
closeness in value to horizontal shear (axial cruise speed a
function of vertical label).

This is useful across scales during focusing, or outside
the mid-cylinder region even during emission (see Through).
For the very short correction interval (see Impulse) we also
include a simpler criterion based only on size.
-/

namespace HarmonicTransfer.ChamberSolution.Steer
open Set Function Analysis.AsymptoticField Ferry ThroughLayer Filter Topology FiberEquations
open scoped FastPack FastScroll Matrix.Norms.Elementwise

variable [Scale]

@[expose] public section

/-- Required precision (scales like a small constant over time to focus). -/
abbrev tail (t : 𝓡) := Real.exp (-11) / max ‖emissionTimescale‖ ‖t‖

/-- Close to axial cruise velocity. -/
structure Glides (v : AsymptoticVector3) (c t : 𝓡) : Prop where
  axial : ‖v 0 - c‖ ≤ tail t
  turns : ‖v 1‖ ≤ tail t
  dry : v 2 = 0

/-- Horizontal step width for interpolation. -/
abbrev width : ℝ := Real.exp (-10)

/-- Amplification bound for a gliding interval. -/
abbrev price [z : Params] : ℝ := Real.exp (z.B 220)

/-- Sufficient time span and width for the criterion. -/
structure Window [z : Params] (b : Tile Face) [CellCap b] (I : Set 𝓡) : Prop where
  op : IsOpen I
  ord : I.OrdConnected
  span : ∀ t ∈ I, ‖t‖ ≤ Real.exp (z.B 190)
  dom : ∀ x : Face, x.1.1 ∈ I → x ∈ b.dom
  wide {x a} : ‖x‖ ≤ width → ‖a‖ ≤ width → ((0, x), a) ∈ b.cap
  radius : scalePowerNorm (-2) ≤ CellCap.radius b

end

theorem Glides.osc {v w : AsymptoticVector3} {c t} (h : Glides v c t) (k : Glides w c t) :
    ‖v - w‖ ≤ tail t := by
  have n := (norm_nonneg _).trans h.turns
  refine (pi_norm_le_iff_of_nonneg n).mpr (fun i => ?_)
  rw [Pi.sub_apply]
  fin_cases i
  · exact um_trans' h.axial k.axial
  · exact um_sub h.turns k.turns
  · change ‖v 2 - w 2‖ ≤ _
    rwa [h.dry, k.dry, sub_self, norm_zero]

private abbrev Pin (b : Tile Face) [CellCap b] := box width (CellCap.radius b)
private abbrev epsilon := Real.exp (-1)

variable [z : Params] {b : Tile Face} [CellCap b] {I : Set 𝓡} {y : 𝓡}

namespace Window

omit [Params] in
lemma small : CellCap.radius b ≤ width := b.qBand.radius_le.trans (by tfast)

variable (win : Window b I)
include win

public theorem mem (hy : y ∈ yBand.dom) {t} (ht : t ∈ I) {x} (hx : x ∈ qBand.space) :
    Site.ofVec t y x ∈ b.qSlab.dom :=
  ⟨⟨win.dom _ ht, hy⟩, hx⟩

theorem slice (y t x) : PositiveOrderJetBound (Pin b) (Site.ofVec t y) x b.qSlab.cap := by
  have i := PositiveOrderJetBound.id (x := x) (P' := Pin b)
    ⟨norm_zero.trans_le (Real.exp_nonneg _), norm_zero.trans_le b.qBand.radius_pos.le⟩
    (Subset.refl _)
  have g (j) : PositiveOrderJetBound _ _ _ {w : 𝓡 | ‖w‖ ≤ width} :=
    i.clm (.proj j) (fun _ h => (norm_le_pi_norm _ j).trans h.1)
  have face := (((PositiveOrderJetBound.const t (mem_singleton (0 : 𝓡))).prod (g 0)).prod (g 1)).mono
    (Q' := b.cap) (by
      rintro ⟨⟨t', x'⟩, a⟩ ⟨⟨(ht : t' = 0), hx⟩, ha⟩
      exact ht.symm ▸ win.wide hx ha)
  exact (face.prod (.const y yBand.tile.zero_mem_cap)).prod
    (i.clm (.proj 2) fun _ h => h.2)

variable [EmissionCurve] {p : Scroll b} {u : Block} {i : Strip} (hy : y ∈ yBand.dom)
include hy

public theorem reg : RegularOn (uncurry (p.drift u i y)) (I ×ˢ qBand.space) := by
  have h (f : b.FVol) := ((f u i).reg.comp (reg_ofVec y (I ×ˢ qBand.space))
    (fun _ hr => win.mem hy hr.1 hr.2)).cre
  exact RegularOn.vec3 (h p.story.film.u) (h p.story.film.v) (h p.story.film.w)

theorem jet {M : ℝ} (hu : ‖p.story.film.u‖ ≤ M) (hv : ‖p.story.film.v‖ ≤ M)
    (hw : ‖p.story.film.w‖ ≤ M) {t x} (ht : t ∈ I) (hx : x ∈ qBand.space) :
    JetBound (Pin b) (p.drift u i y t) x M := by
  have h {f : b.FVol} (hf : ‖f‖ ≤ M) := (((f u i).jet (win.mem hy ht hx)).comp
    (win.slice y t x)).cre.mono
      ((FiberEquations.strip_norm_le ..).trans hf)
  exact JetBound.vec3 (h hu) (h hv) (h hw)

/-- Stability on sufficiently short intervals, even without gliding. -/
public theorem swift {M : ℝ}
    (hu : ‖p.story.film.u‖ ≤ M) (hv : ‖p.story.film.v‖ ≤ M) (hw : ‖p.story.film.w‖ ≤ M)
    (cost : ∀ s ∈ I, ∀ t ∈ I, (M / CellCap.radius b) * ‖t - s‖ < 1) :
    qBand.Ferries I (p.drift u i y) 1 := by
  refine .mk win.ord win.op (win.reg hy) fun s hs t ht _ _ hm =>
    Ferry.small (fun _ hr => ?_) (cost s hs t ht)
  exact ((win.jet hy hu hv hw (win.ord.uIcc_subset hs ht hr) (hm hr)).cjac
    CellCap.radius_pos (ball_sub small)).norm

variable (hp : p.Slim)
include hp

variable [FarApart] (c : 𝓡 → 𝓡)

theorem shear {t x} (ht : t ∈ I) (hx : x ∈ qBand.space)
    (h : ∀ x' ∈ qBand.space, ‖x' - x‖ ≤ width →
      Glides (p.drift u i y t x') (c (x' 2)) t) :
    Shear (p.drift u i y t) x t epsilon (Real.exp (z.B 210)) := by
  have hw := (win.reg hy (p := p) (u := u) (i := i)).holdLeft ht
  have m {d : AsymptoticVector3} (hd : d 2 = 0) : x + d ∈ qBand.space := by
    change (x + d) 2 ∈ qBand.dom
    rwa [Pi.add_apply, hd, add_zero]
  have k j := (p.story.norm_cell j).trans hp
  refine .of_local (B := tail t) qBand.open_space hw ?_ b.qBand.radius_pos small
    (fun _ _ => m) (fun _ _ hd => win.jet hy (k .u) (k .v) (k .w) ht (m hd)) ?_ ?_
      ((le_trans (by tfast)) (mul_le_mul_of_nonneg_right win.radius (by tfast)))
  · filter_upwards [qBand.open_space.mem_nhds hx, Metric.closedBall_mem_nhds x
      (Real.exp_pos (-10))] with x' hx' he
    exact (h x' hx' (by rwa [← dist_eq_norm])).dry
  · intro d hd hz
    have g := h _ (m hz) (by rwa [add_sub_cancel_left])
    rw [Pi.add_apply, hz, add_zero] at g
    exact g.osc (h x hx (by rw [sub_self, norm_zero]; tfast))
  · rw [tail, ← mul_div_assoc]
    apply (div_le_iff₀ (lt_of_lt_of_le (by tfast) (le_max_left ..))).mpr
    rw [mul_comm]
    exact mul_le_mul (by tfast) (le_max_right ..) (norm_nonneg _) (by tfast)

/-- Stability along any trajectory in a region of gliding. -/
public theorem test {s t a}
    (ha : CTraj (p.drift u i y) a (uIcc s t)) (hi : uIcc s t ⊆ I)
    (hm : MapsTo a (uIcc s t) qBand.space)
    (h : ∀ r ∈ uIcc s t, ∀ x ∈ qBand.space, ‖x - a r‖ ≤ width →
      Glides (p.drift u i y r x) (c (x 2)) r) :
    Test (p.drift u i y) a s t price :=
  Ferry.shear (win.op.prod qBand.open_space) (win.reg hy) ha
    (fun _ hr => ⟨hi hr, hm hr⟩) (fun _ hr => win.shear hy hp c (hi hr) (hm hr) (h _ hr))
    (by tfast) (by tfast) (by tfast) (fun r hr =>
      (mul_le_mul_of_nonneg_right (win.span r (hi hr)) (Real.exp_nonneg _)).trans (by tfast))

/-- Stability from gliding through a whole interval. -/
public theorem ferries
    (h : ∀ t ∈ I, ∀ x ∈ qBand.space, Glides (p.drift u i y t x) (c (x 2)) t) :
    qBand.Ferries I (p.drift u i y) price :=
  .mk win.ord win.op (win.reg hy) fun _ hs _ ht _ ha hm =>
    have hi := win.ord.uIcc_subset hs ht
    win.test hy hp c ha hi hm fun _ hr _ hx _ => h _ (hi hr) _ hx

end Window
end HarmonicTransfer.ChamberSolution.Steer

end

end OAI.MathematicalPhysics.NavierStokes
