module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieBeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieResponse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.TieGlazierDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.PastSoftCapsGeoStageDuo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSizeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Caps.Stir
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIWideRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Beam kernels from cap bounds

Two successive uses of the stirring estimate. Both use the
same deformation of frequencies. The low kernel takes an axis
which can track this deformation up to aperture and scale.
That amount of slack makes the second application possible.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Caps

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix Ultra.Auction Ultra.Grow Ultra.JGrow

open Ultra Micro MeasureTheory Filter Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

open RM Action Matrix
open scoped ComplexConjugate

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Budget} {k a p : Hy ℝ}
  {M D L e : Hy (E → Mat 4 4)}
  {ξ π d d' : Hy (E → V 4)}
  {q : Hy (E → S3)}

def deform (L D : E → Mat 4 4) (v : E) :=
  D v * L v * (D 0)⁻¹

def drift (M : E → Mat 4 4) (ξ : E → V 4) (v : E) :=
  ξ v - M v *ᵥ ξ 0

/-! ## Metric alignment -/

lemma aligned (h : CapScales k a) (hx : ‖ξ 0‖ ≐ k)
    (hm : CapJet b 1 (deform L D))
    (hu : CapJet b (k*a) (drift (deform L D) ξ))
    (hp : TracksAxis b a L D π) :
    ∃ c : Hy (E → ℝ),
      CapJet b (k * (a + axisGap (k⁻¹ • ξ 0) (π 0))) (fun v => ξ v - c v • π v) := by
  obtain ⟨hπ,r,r0,rj,dj⟩ := hp
  let w : Hy (V 4) := k⁻¹ • ξ 0
  let s : Hy ℝ := (w ⬝ᵥ π 0)/(π 0 ⬝ᵥ π 0)
  let t : Hy (V 4) := w - s • π 0
  have hw : ‖w‖ ≲ 1 := by
    simp only [w,norm_smul]; ugrow [hx]
  have hs : s ≲ ‖π 0‖⁻¹ := by
    have l : Ev (‖π 0‖ ^ 2 ≤ π 0 ⬝ᵥ π 0) := .of_forall (dp_lower _)
    unfold s
    aprice [dp_cost w (π 0),l,hw]
  refine ⟨fun v => k * s * (r v)⁻¹, ?_⟩
  change CapJet _ (k * (a + ‖t‖)) _
  have cj : CapJet b (k * ‖π 0‖⁻¹) (fun v => k * s * (r v)⁻¹) := by
    jgrow [rj,r0,hs]
  have mj := (JAt.const' k).smul (hm.bilinear mv (JAt.const' t))
  refine ((((hu.add' mj).sub' (cj.smul dj))).mono ?_).congr ?_
  · ugrow [h.a_pos]
  filter_upwards [rj.sm, r0, h.k_pos] with i cr hr hk
  filter_upwards [cr.continuousAt.eventually_ne (hr ▸ one_ne_zero)] with v hv
  change _ = ξ v - deform L D v *ᵥ ξ 0 + k • (deform L D v *ᵥ (k⁻¹ • ξ 0 - s • π 0))
    - (k * s * (r v)⁻¹) • (π v - r v • (deform L D v *ᵥ π 0))
  rw [mulVec_sub,mulVec_smul,mulVec_smul,smul_sub,smul_inv_smul₀ hk.ne',smul_sub,
    smul_smul,smul_smul,inv_mul_cancel_right₀ hv]
  abel

lemma tracks_jet (ha : a ≲ 1) (hp : TracksAxis b a L D π)
    (hm : CapJet b 1 (deform L D)) :
    CapJet b ‖π 0‖ π := by
  obtain ⟨_,r,_,rj,dj⟩ := hp
  refine (((dj.add' (rj.smul (hm.bilinear mv (JAt.const' (π 0)))))).mono
    (by ugrow [ha])).congr ?_
  exact .of_forall (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)

/-! ## Matrix bounds at the base point -/

lemma has_limit {F : Type} [NormedAddCommGroup F] [ProperSpace F] {z : Hy F}
    (hz : ‖z‖ ≲ 1) : ∃ x, Near (𝓝 x) z := by
  obtain ⟨_,hc⟩ := bound_one_iff.mp hz
  exact exists_near_of_norm_le (hc.mono fun h => (le_abs_self _).trans h)

lemma inv_bound (hf : BeamFrame b q e D) :
    ∃ C : ℝ, Ev (‖(D 0)⁻¹‖ < C ∧ (D 0).det ≠ 0) := by
  obtain ⟨d,hd⟩ := has_limit hf.frame
  have dn := hd.map (continuous_id.matrix_det.continuousAt)
  have n : d.det ≠ 0 := by
    intro e
    simp only [id_eq,e] at dn
    ugrow [near_zero_iff.mp dn, hf.det]
  obtain ⟨C,_,hc⟩ := (hd.map
    ((contDiffAt_matrix_inv (k := 0) n).continuousAt)).bounded
  exact ⟨C,hc.and (dn.ev (eventually_ne_nhds n))⟩

lemma deform_jet (hf : BeamFrame b q e D) (hl : CapJet b 1 L) :
    CapJet b 1 (deform L D) := by
  obtain ⟨C,hc⟩ := inv_bound hf
  have w : ‖(D 0)⁻¹‖ ≲ 1 :=
    bound_one_iff.mpr ⟨C,hc.mono fun h => by rw [abs_norm]; exact h.1.le⟩
  exact ((hf.D_jet.bilinear matrixMulB hl).bilinear matrixMulB
    (JAt.const' ((D 0)⁻¹))).mono (by
      change 1 * 1 * ‖(D 0)⁻¹‖ ≲[b] 1
      ugrow [w])

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : Hy (E → V 4 → F)}

lemma packed (hf : BeamFrame b q e D) (hk : Ev (0 < k)) :
    PackedFreq k (fun v η => wideRing (k⁻¹ • (D v *ᵥ η)) • A v (D v *ᵥ η)) := by
  obtain ⟨C,hc⟩ := inv_bound hf
  refine ⟨‖mv‖ * C * 6,?_⟩
  filter_upwards [hk,hc,hf.D_jet.sm] with i hk hc hj
  have ci := (contDiffAt_matrix_inv (k := 0) hc.2).continuousAt.comp hj.continuousAt
  filter_upwards [ci.norm.eventually (gt_mem_nhds hc.1),
    (continuous_id.matrix_det.continuousAt.comp hj.continuousAt).eventually_ne hc.2]
    with v c n η hη
  change (D v).det ≠ 0 at n
  have c' : ‖(D v)⁻¹‖ ≤ C := c.le
  have c0 := (norm_nonneg _).trans c'
  have : wideRing (k⁻¹ • (D v *ᵥ η)) = 0 := by
    by_contra h
    have b := (norm_le_rad _).trans (wideRing_support_scale hk h).2.le
    apply hη.not_ge
    calc
      _ = ‖(D v)⁻¹ *ᵥ (D v *ᵥ η)‖ := by
        rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr n),one_mulVec]
      _ ≤ ‖mv‖ * ‖(D v)⁻¹‖ * ‖D v *ᵥ η‖ := mv.le_opNorm₂ (D v)⁻¹ (D v *ᵥ η)
      _ ≤ ‖mv‖ * C * (6*k) := by gcongr
      _ = _ := by rw [← mul_assoc]
  rw [this,zero_smul]

variable {B : Hy ℝ}

/-- Only need to consider the germ when the test frequency is in the annulus. -/
lemma annulus (hk : Ev (0 < k)) (hx : CapJet b k ξ) {z : Hy (E → F)}
    (hz : ‖ξ 0‖ ≐ k → CapJet b B z) :
    CapJet b B (fun v => wideRing (k⁻¹ • ξ v) • z v) := by
  have j : CapJet b 1 (fun v => k⁻¹ • ξ v) := by jgrow [hx]
  by_cases h : Ev (rad (k⁻¹ • ξ 0) ∈ Icc (1/8) 6)
  · have cost : ‖ξ 0‖ ≐ k := by
      have c : Ev (1/8 ≤ √(4 : ℕ) * ‖k⁻¹ • ξ 0‖ ∧ ‖k⁻¹ • ξ 0‖ ≤ 6) :=
        h.mono fun h => ⟨h.1.trans (rad_le _),(norm_le_rad _).trans h.2⟩
      simp only [norm_smul] at c
      aprice [c,hk]
    exact ((j.comp_left (.of_compact (isCompact_rad_le 6)
      (fun _ _ => wideRing_contDiff.contDiffAt)
      (h.mono fun h => h.2))).smul (hz cost)).mono (by ugrow [])
  · apply JAt.zero.congr
    filter_upwards [ev_not.mpr h,j.sm] with i h hj
    filter_upwards [(continuous_rad.continuousAt.comp hj.continuousAt).eventually
      (isClosed_Icc.isOpen_compl.mem_nhds h)] with v hv
    rw [show wideRing (k⁻¹ • ξ v) = 0 from by
      by_contra n
      exact hv (Ioo_subset_Icc_self (wideRing_support n)), zero_smul]

/-! ## Ring stirring -/

def pro {X : Type} (f : E → X) : E × V 4 → X := fun w => f w.1

lemma pro_jet {f : Hy (E → F)} (h : CapJet b B f) : CapJet b B (pro f) :=
  JAt.comp_left (f := Prod.fst) (by jgrow []) h

lemma pro_tight (h : Tight b k L d) : Tight b k (pro L) (pro d) :=
  ⟨h.small,h.starts,pro_jet h.linear,pro_jet h.residual⟩

lemma pro_frame (h : BeamFrame b q e D) : BeamFrame b (pro q) (pro e) (pro D) :=
  ⟨h.near_id,h.frame,h.det,pro_jet h.q_jet,pro_jet h.e_jet,pro_jet h.D_jet⟩

lemma pro_tracks (h : TracksAxis b a L D π) : TracksAxis b a (pro L) (pro D) (pro π) := by
  obtain ⟨n,r,h,j,d⟩ := h
  exact ⟨n,pro r,h,pro_jet j,pro_jet d⟩

variable [FiniteDimensional ℝ E] [StirAPI]

/-- It suffices to estimate deformed symbols on annular frequencies
which follow the frame to aperture accuracy. -/
lemma ring_stir [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    (h : CapScales k a) (hd : Tight b k L d) (hf : BeamFrame b q e D)
    (ha : ∀ ξ : Hy (E × V 4 → V 4), ‖ξ 0‖ ≐ k → CapJet b k ξ →
      CapJet b (k*a) (drift (deform (pro L) (pro D)) ξ) →
      CapJet b B (fun w => A w.1 (ξ w)))
    (N : ℕ) :
    CapJet b (B * k^4 / (1 + k*a*‖d 0‖)^N)
      (fun v => vibrate (d v) fun η =>
        wideRing (k⁻¹ • (D v *ᵥ η)) • A v (D v *ᵥ η)) := by
  refine StirAPI.stir h hd (packed hf h.k_pos) ?_ N
  intro η hη
  let ξ : Hy (E × V 4 → V 4) :=
    fun w => D w.1 *ᵥ (L w.1 *ᵥ (η + (k*a) • w.2))
  have jD := pro_jet hf.D_jet
  have jL := pro_jet hd.linear
  have j : CapJet b (k*a) (fun w : E × V 4 => (k*a) • w.2) := by jgrow []
  have jξ : CapJet b k ξ := (jD.bilinear mv (jL.bilinear mv
    ((JAt.const' η).add' j))).mono (by ugrow [hη,h.a_pos,h.a_le])
  refine annulus h.k_pos jξ (fun hx => ha ξ hx jξ ?_)
  refine ((jD.bilinear mv (jL.bilinear mv j)).mono (by ugrow [])).congr ?_
  obtain ⟨_,hc⟩ := inv_bound hf
  filter_upwards [hd.starts,hc] with i hL hc
  exact Eventually.of_forall fun w => by
    change drift _ _ w = D w.1 *ᵥ (L w.1 *ᵥ _)
    simp [drift,ξ,deform,pro,hL,← mulVec_mulVec,mulVec_add]
    rw [mulVec_mulVec (M := (D 0)⁻¹),nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc.2),
      one_mulVec,add_sub_cancel_left]

/-! ## The two kernels -/

variable [KitSym] [TieSym] [TieSymOK]

lemma low (h : CapScales k a) (hd : Tight b k L d) (hf : BeamFrame b q e D)
    (hp : TracksAxis b a L D π) (N : ℕ) :
    CapJet b (k^3 / (1 + k*a*‖d 0‖)^N)
      (fun v => tieBeamLow (q v) (e v) a (D v) k (π v) (d v)) := by
  unfold tieBeamLow
  refine (ring_stir (A := fun v ξ => response (q v) (e v) a ξ (π v))
    (B := k⁻¹) h hd hf ?_ N).mono (by aprice [h.k_pos])
  intro ξ hx hj hdj
  have f := pro_frame hf
  have p := pro_tracks hp
  have sj := deform_jet f (pro_tight hd).linear
  have jp := tracks_jet (by ugrow [h.a_pos,h.a_le]) p sj
  exact TieSymOK.caps (q := pro q) (e := pro e) (π := pro π) (ξ := ξ) (p := ‖pro π 0‖)
    ⟨h.k_pos,p.1.mono fun h => norm_pos_iff.mpr h,
    h.a_pos.and h.a_le,f.near_id,hx,by ugrow [],f.q_jet,f.e_jet,hj,jp,
    aligned h hx sj hdj p⟩

lemma beam [CompactSymAPI] (h : CapScales k a) (g : CapScales p a)
    (hd : Tight b k L d) (hd' : Tight b p L d') (hf : BeamFrame b q e D) (N : ℕ) :
    CapJet b (k^3 * p^4 / (1 + k*a*‖d 0‖ + p*a*‖d' 0‖)^N)
      (fun v => tieBeam (q v) (e v) a (D v) k p (d v) (d' v)) := by
  refine JAt.pi fun i => ?_
  unfold tieBeam
  refine (ring_stir (A := fun v π =>
    tieBeamLow (q v) (e v) a (D v) k π (d v) i • rayGram (q v) (e v) π)
    (B := k^3 / (1 + k*a*‖d 0‖)^N) g hd' hf ?_ N).mono ?_
  swap; · aprice [h.k_pos,h.a_pos,g.k_pos]
  intro π hp pj dj
  have f := pro_frame hf
  have pt : TracksAxis b a (pro L) (pro D) π := by
    have n : Ev (0 < ‖π 0‖) := by aprice [hp,g.k_pos]
    refine ⟨n.mono fun h => norm_pos_iff.mp h,fun _ => 1,.of_forall rfl,by jgrow [],?_⟩
    simp only [one_smul]
    exact dj.mono (by ugrow [hp])
  have r := (low h (pro_tight hd) f pt N).apply i
  have z := CompactSymAPI.jet TieSymOK.gram f.q_jet f.e_jet pj f.near_id
    (by ugrow [hp]) g.k_pos
  simp only [Real.rpow_zero] at z
  exact (r.algSMul z).mono (by simp only [pro,mul_one]; rfl)

end

/-! ## Reality -/

section
lemma wide_neg (x : V 4) : wideRing (-x) = wideRing x := by simp [wideRing]
lemma wide_zero : wideRing 0 = 0 := by
  by_contra h
  have := (wideRing_support h).1
  norm_num at this

lemma real_kernel {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [StarAddMonoid F] [ContinuousStar F] [StarModule ℂ F]
    [StarModule ℝ F]
    {D : Mat 4 4} {k : ℝ} {d : V 4} {A : V 4 → F}
    (h : ∀ ξ : V 4, ξ ≠ 0 → A (-ξ) = star (A ξ)) :
    let u := vibrate d fun η =>
      wideRing (k⁻¹ • (D *ᵥ η)) • A (D *ᵥ η)
    star u = u := by
  simp only [vibrate,tsum_star]
  refine Eq.trans ?_ ((Equiv.neg _).tsum_eq _)
  apply tsum_congr
  intro l
  rw [star_smul,star_smul,show star (osc l d) = osc (-l) d from conj_osc ..,
    star_trivial, Equiv.neg_apply,freq_neg,mulVec_neg,smul_neg,wide_neg]
  by_cases n : D *ᵥ freq l = 0
  · simp [n,wide_zero]
  rw [h _ n]

variable [KitSym] [TieSym] {q : S3} {e D : Mat 4 4} {a k p : ℝ}
  {d d' π : V 4} (h : TieFiber e) (ha : a ∈ Ioc (0 : ℝ) 1)
include h ha

lemma real_low (hp : π ≠ 0) :
    star (tieBeamLow q e a D k π d) = tieBeamLow q e a D k π d :=
  real_kernel (A := fun ξ => response q e a ξ π) (fun _ hx => h.reversal q ha hx hp)

lemma scale_low (hp : π ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    tieBeamLow q e a D k (t • π) d = tieBeamLow q e a D k π d := by
  apply congrArg (vibrate d)
  funext η
  dsimp only
  by_cases n : D *ᵥ η = 0
  · simp [n,wide_zero]
  have z := h.scale q ha n hp zero_lt_one ht
  simp only [one_smul,inv_one] at z
  rw [z]

lemma real_beam (i j l) :
    conj (tieBeam q e a D k p d d' i j l) = tieBeam q e a D k p d d' i j l := by
  let A π : Ix.State → Ix.State → ℂ :=
    tieBeamLow q e a D k π d i • rayGram q e π
  refine congrFun (congrFun (real_kernel (A := A) (d := d') (D := D) (k := p) ?_) j) l
  intro π hp
  funext j l
  change (_ • rayGram q e (-π)) j l = conj ((_ • rayGram q e π) j l)
  rw [h.gram_rev q hp]
  have c : conj (tieBeamLow q e a D k π d i) = _ := congrFun (real_low h ha hp) i
  have s : tieBeamLow q e a D k (-π) d = tieBeamLow q e a D k π d := by
    simpa using (scale_low (q := q) (D := D) (k := k) (d := d) h ha hp
      (show (-1:ℝ) ≠ 0 by simp))
  simp only [Matrix.smul_apply,map_apply,smul_eq_mul,map_mul,s,c]

end

theorem beamAPI [StirAPI] [CompactSymAPI] [KitSym] [TieSym] [TieSymOK] :
    BeamAPI where
  low_jet h _ _ hd _ _ _ hf _ hp := low h hd hf hp
  beam_jet h g _ _ _ hd hd' _ _ _ hf := beam h g hd hd' hf
  symmetry he := (TieSymOK.fiber he).mono fun h _ _ _ _ _ ha _ _ =>
    ⟨fun _ hp => ⟨real_low h ha hp, fun _ ht => scale_low h ha hp ht⟩, real_beam h ha⟩
  bridge_eq := by intros; rw [bridge]; rfl
  kernel_eq := by
    intro _ _ _ _ _ s k p x y z
    funext i
    rw [tieKernel,Pi.smul_apply,tieBeam,vibrate,← tsum_const_smul'',← tsum_const_smul'']
    apply tsum_congr
    intro l
    simp only [tieAmp,bridge,tieBeamLow,vibrate,Tile.covector]
    rw [Pi.smul_apply,smul_assoc,smul_smul,smul_comm (osc l _),smul_smul]
    conv_rhs => rw [smul_comm (osc l _),smul_smul]
    congr 1
    ring

/-! ## With chart bumps -/

open Years

variable [LocalGeoAPI]

section

variable [HPeriod]

lemma frame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {y : Hy (E → ESU)} {e : Hy (E → Mat 4 4)}
    {c : Hy Patch} (hy : BeamPath b y) (dy : Ev (OnDeck c (y 0)))
    (he : ‖e 0 - 1‖ ≺ 1) (je : CapJet b 1 e) :
    BeamFrame b (fun v => (y v).2) e (fun v => c.freq (c.focus (y v))) :=
  ⟨he,Deck.freq c (deck_bound dy),Deck.det_freq c (deck_bound dy),JAt.snd hy,je,
    (hy.focus dy).comp_left (Deck.freq_jet b c (deck_bound dy))⟩

variable [TieSym] [BeamAPI]

lemma bridge_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {b : Budget} (s : Hy Tile)
    {k : Hy ℝ} (h : CapScales k (s.aperture k))
    {x y : Hy (E → ESU)} (hx : BeamPath b x) (hy : BeamPath b y)
    {e : Hy (E → Mat 4 4)} (he : ‖e 0 - 1‖ ≺ 1) (hej : CapJet b 1 e)
    {π : Hy (E → V 4)}
    (hd : Ev (OnDeck s.chart (x 0) ∧ OnDeck s.chart (y 0)) →
      ∃ L : Hy (E → Mat 4 4),
        Tight b k L (fun v => s.chart.focus (x v) - s.chart.focus (y v)) ∧
        TracksAxis b (s.aperture k) L (fun v => s.chart.freq (s.chart.focus (y v))) π)
    (N : ℕ) :
  CapJet b (k ^ 3 / (1 + k * s.aperture k * cdist (x 0) (y 0)) ^ N)
    (fun v => bridge s k (e v) (x v) (y v) (π v)) := by
  simp only [BeamAPI.bridge_eq]
  by_cases d : Ev (OnDeck s.chart (x 0) ∧ OnDeck s.chart (y 0))
  · obtain ⟨L,dt,t⟩ := hd d
    have dx := d.mono (fun d => d.1)
    have dy := d.mono (fun d => d.2)
    have g := BeamAPI.low_jet h dt (frame hy dy he hej) t N
    refine (((hx.curtain s).mul (hy.curtain s)).smul g).mono ?_
    have nd : Ev (0 ≤ cdist (x 0) (y 0)) := .of_forall (cdist_nonneg ..)
    aprice [deck_dist dx dy,h.k_pos,h.a_pos,nd]
  · apply JAt.zero.congr
    filter_upwards [ev_not.mpr d,hx.cont,hy.cont] with i d cx cy
    rcases not_and_or.mp d with d | d
    · filter_upwards [cx.eventually (OnDeck.off d)] with v hv
      rw [Tile.curtain_zero hv,zero_mul,zero_smul]
    · filter_upwards [cy.eventually (OnDeck.off d)] with v hv
      rw [Tile.curtain_zero hv,mul_zero,zero_smul]

/-! Smoothness by allowing a large budget: all the jet estimates also
require internal smoothness. -/

omit [TieSym] [BeamAPI] in
private lemma free {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {k a : Hy ℝ} {c : Hy Patch} {x y : Hy (E → ESU)}
    (hx : BeamPath b x) (hy : BeamPath b y)
    (dx : Ev (OnDeck c (x 0))) (dy : Ev (OnDeck c (y 0)))
    {π : Hy (E → V 4)} (jp : CapJet b 1 π) (lo : 1 ≲[b] a * ‖π 0‖)
    (hk : Ev (0 < k)) (sk : k ≲[b] 1) :
    Tight b k (fun _ => 1) (fun v => c.focus (x v) - c.focus (y v)) ∧
    TracksAxis b a (fun _ => 1) (fun v => c.freq (c.focus (y v))) π := by
  have jj : CapJet b 1 (fun (_ : E) => (1 : Mat 4 4)) := by jgrow []
  constructor
  · refine ⟨?_, .of_forall rfl,jj,?_⟩
    · filter_upwards [dx,dy] with i dx dy
      exact (norm_sub_le ..).trans ((add_le_add dx.norm_le dy.norm_le).trans (by norm_num))
    · simp only [transpose_one,one_mulVec]
      have jd := (hx.focus dx).sub (hy.focus dy)
      exact (jd.sub (JAt.const jd.val)).mono (by ugrow [hk,sk])
  · have n : Ev (0 < ‖π 0‖) := by aprice [lo]
    refine ⟨n.mono fun h => norm_pos_iff.mp h,fun _ => 1,.of_forall rfl,by jgrow [],?_⟩
    simp only [one_smul]
    have hf := frame (e := fun _ => 1) hy dy
      (by simp only [sub_self, norm_zero]; ugrow []) jj
    exact (jp.sub (((deform_jet hf jj).bilinear mv (JAt.const jp.val)).mono (by ugrow []))).mono lo

omit [TieSym] [BeamAPI] [LocalGeoAPI] [HPeriod] in
private lemma back_path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} (x : Hy ESU) (f : E → ℝ × V 4)
    (jf : CapJet b 1 f) (z : f 0 = 0) :
    BeamPath b (fun v => Deck.back ((x.1,x.2.1) + f v)) := by
  refine JAt.prodMk ?_ ?_
  · simp only [Deck.back,Prod.fst_add,z,add_zero,add_sub_cancel_left]
    exact jf.fst
  change CapJet _ _ (fun v => sph.incl (sph.toSph (x.2.1 + (f v).2)))
  refine jf.snd.comp_left (.comp_add_left (f := fun v => sph.incl (sph.toSph v)) x.2.1 (.of_compact (isCompact_rad_eq 1) ?_ ?_))
  · intro v hv
    have n : v ≠ 0 := fun e => one_ne_zero (hv.symm.trans (rad_eq_zero.mpr e))
    exact cdAt_flat_iff.mp (CdAt.comp _ (sph.cd_incl _).cdAt (sph.cdAt_toSph n))
  · simp only [z,Prod.snd_zero,add_zero]
    exact .of_forall (sph.rad_incl _)

omit [TieSym] [BeamAPI] [LocalGeoAPI] [HPeriod] in
private lemma big_budget {k a t : Hy ℝ} (hk : Ev (0 < k)) (ha : Ev (0 < a)) (ht : Ev (0 < t)) :
    ∃ b : Budget, k ≲[b] 1 ∧ t ≲[b] 1 ∧ 1 ≲[b] a*t := by
  let H : Hy ℝ := k + t + (a*t)⁻¹
  have h : H ≲[Budget.poly 0 H] 1 := (Budget.bound_one _).mpr
    ⟨1,.const _,by simp only [Real.rpow_one]; unfold H; aprice [hk,ht,ha]⟩
  refine ⟨Budget.poly 0 H, ?_⟩
  unfold H at *
  aprice [hk,ht,ha,h]

private abbrev Bundle := (ℝ × V 4) × (ℝ × V 4) × Mat 4 4 × V 4

lemma bridge_smooth (s : Hy Tile)
    {k : Hy ℝ} (h : CapScales k (s.aperture k))
    {e : Hy (Mat 4 4)} (he : ‖e - 1‖ ≺ 1) :
  Ev (∀ (x y : ESU) (π : V 4), π ≠ 0 →
    ContDiffAt ℝ ∞ (liftBridge s k) ((x.1, x.2.1), (y.1, y.2.1), e, π)) := by
  refine ev_forall.mpr fun x => ev_forall.mpr fun y => ev_forall.mpr fun π =>
    ev_imp.mpr fun hn => ?_
  obtain ⟨b,bk,bp,lo⟩ := big_budget h.k_pos h.a_pos (hn.mono fun h => norm_pos_iff.mpr h)
  let ep : Hy (Bundle → Mat 4 4) := fun v => e + v.2.2.1
  have id : CapJet b 1 (fun v : Bundle => v) := by jgrow []
  have xj := back_path x _ id.fst rfl
  have yj := back_path y _ id.snd.fst rfl
  have ej : CapJet b 1 ep := by
    have e' : Ev (‖e‖ ≤ ‖e - 1‖ + ‖(1 : Mat 4 4)‖) :=
      .of_forall (by intro; simpa using norm_add_le (e - 1) 1)
    exact (JAt.const (by aprice [he,e'])).add id.snd.snd.fst
  have pj := (JAt.const bp).add id.snd.snd.snd
  let z : Hy Bundle := ((x.1,x.2.1),(y.1,y.2.1),e,π)
  have sm : Ev (ContDiffAt ℝ ∞ (fun v => liftBridge s k (z+v)) 0) :=
    (bridge_jet s h xj yj (by simpa [ep] using he) ej
      (fun d => ⟨_,free xj yj (d.mono fun h => h.1) (d.mono fun h => h.2)
        pj (by simpa using lo) h.k_pos bk⟩) 0).sm
  filter_upwards [sm] with i hi
  have g : ContDiffAt ℝ ∞ (fun v => liftBridge s k (z+(v-z))) z :=
    ContDiffAt.comp z (g := fun v => liftBridge s k (z+v)) (by simpa using hi)
      (contDiffAt_id.sub contDiffAt_const)
  simpa using g

end

/-! ## Doubling across the wall -/

lemma split_price [RM.BaseAPI] [HPeriod] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {y : Hy (E → ESU)} (hy : BeamPath b y)
    {c : Hy Patch} (dy : Ev (OnDeck c (y 0)))
    {B : Hy ℝ} {f : Hy (ESU → Mat 4 4)}
    (hf : Coeff .base B (fun p => f p - 1)) (cf : Ev (Cm ESU ∞ f)) (small : B ≺ 1) :
    ‖f (y 0) - 1‖ ≺ 1 ∧ CapJet b 1 (fun v => f (y v)) := by
  constructor
  · have w : ‖f (y 0) - 1‖ ≲ B := Budget.bound_base.mp (hf.bound [] (y 0))
    ugrow [small, w]
  have j := (Patch.jet_of_coeff c hf (dy.mono fun d => d.cube)).mono_budget
    (Budget.base_le b)
  have k : SmoothJetAt b B (fun v => f (c.pt v) - 1) (c.focus (y 0)) :=
    ⟨j,fun _ => cf.mono fun h =>
      ((c.cmAt_pt le_rfl).mp h.cmAt).sub contDiffAt_const⟩
  have d := (hy.focus dy).comp_left (k.mono (B := 1) (by ugrow [small]))
  refine (d.add (.const (c := 1) (by ugrow []))).congr ?_
  filter_upwards [hy.cont,dy,hf.per] with i cy dy hp
  filter_upwards [cy.eventually (c.isOpen_valid.mem_nhds dy.valid)] with v hv
  rw [sub_add_cancel]
  apply sub_left_inj (a := (1 : Mat 4 4)) |>.mp
  exact (hp.wrap _).symm.trans ((congrArg (fun x => f x - 1) (cdist_zero_iff.mp (c.pt_focus hv)).symm).trans (hp.wrap _))

variable [Request] [Design] [Scene] [Stage]

omit [LocalGeoAPI] in
/-- On some germ the smooth sign allows either a single completion
or a zero contribution, so replacing the solder is harmless there. -/
lemma completion [Years.Span] {k : Hy ℝ} (y : Hy ESU) :
    ∃ w : Bool, Ev (∀ᶠ p in 𝓝 y, smoothSign k p = 0 ∨ splitSolder w p = bothSolder pump p) := by
  have hc : Continuous (fun p => ESU.z p) :=
    (continuous_apply (3 : Fin 4)).comp (continuous_subtype_val.comp continuous_snd)
  by_cases h : Ev (ESU.z y < 0)
  · exact ⟨false,h.mono fun h => (hc.continuousAt.eventually (gt_mem_nhds h)).mono
      fun _ h => .inr (splitSolder_eq h)⟩
  refine ⟨true,(ev_not.mpr h).mono ?_⟩
  intro i hy
  rcases (le_of_not_gt hy).eq_or_lt with hz|hz
  · have c : Continuous (fun p => 2 * |ESU.z p| / hWall k - 1) :=
      ((continuous_const.mul hc.abs).div_const _).sub continuous_const
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds
      (show 2 * |ESU.z y| / hWall k - 1 < 0 by simp [← hz]))] with p hp
    left
    rw [smoothSign,Real.smoothTransition.zero_of_nonpos hp.le,mul_zero]
  · exact (hc.continuousAt.eventually (lt_mem_nhds hz)).mono
      fun _ h => .inr (splitSolder_eq h.le)

theorem physical [TieSym] [BeamAPI] [RM.BaseAPI] [StageDuo] [StageCost] :
    PhysicalBeamAPI := by
  constructor
  · exact fun s _ h _ he => bridge_smooth s h he
  · intro _ _ _ _ _ s _ h _ _ hx hy _ he hej _ hd N
    exact bridge_jet s h hx hy he hej hd N
  intro _ E _ _ _ b s k p h hp x y z hx hy hz hw hd N
  simp only [BeamAPI.kernel_eq]
  by_cases d : Ev (OnDeck s.chart (x 0) ∧ OnDeck s.chart (y 0) ∧ OnDeck s.chart (z 0))
  · obtain ⟨L,l,r⟩ := hd d
    have dx := d.mono fun d => d.1
    have dy := d.mono fun d => d.2.1
    have dz := d.mono fun d => d.2.2
    obtain ⟨w,wg⟩ := completion (k := k) (y 0)
    have t := split_price hy dy (StageCost.solder w) (StageDuo.split_cm w) kitSize_small
    have g := BeamAPI.beam_jet h hp l r (frame (e := fun v => splitSolder w (y v)) hy dy t.1 t.2) N
    have u := (((hy.curtain s).mul (hz.curtain s)).mul hw).mul
      ((hx.curtain s).mul (hy.curtain s))
    refine ((u.smul g).mono ?_).congr ?_
    · have nx : Ev (0 ≤ cdist (x 0) (y 0)) := .of_forall (cdist_nonneg ..)
      have ny : Ev (0 ≤ cdist (y 0) (z 0)) := .of_forall (cdist_nonneg ..)
      aprice [deck_dist dx dy,deck_dist dy dz,nx,ny,h.k_pos,h.a_pos,hp.k_pos]
    · filter_upwards [wg,hy.cont] with i wg cy
      filter_upwards [cy.eventually wg] with v hv
      rcases hv with n|e
      · simp only [n,mul_zero,zero_mul,zero_smul]
      rw [e]
  · apply JAt.zero.congr
    filter_upwards [ev_not.mpr d,hx.cont,hy.cont,hz.cont] with i d cx cy cz
    rcases not_and_or.mp d with d|d
    · filter_upwards [cx.eventually (OnDeck.off d)] with v hv
      rw [Tile.curtain_zero hv,zero_mul,mul_zero,zero_smul]
    rcases not_and_or.mp d with d|d
    · filter_upwards [cy.eventually (OnDeck.off d)] with v hv
      rw [Tile.curtain_zero hv,mul_zero,mul_zero,zero_smul]
    filter_upwards [cz.eventually (OnDeck.off d)] with v hv
    rw [Tile.curtain_zero hv,mul_zero,zero_mul,zero_mul,zero_smul]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Caps.beamAPI SmoothBranching.ADS.Null.Caps.physical

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Caps
