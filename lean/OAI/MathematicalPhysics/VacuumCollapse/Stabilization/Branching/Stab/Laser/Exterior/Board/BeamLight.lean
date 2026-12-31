module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CircleOp
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.BeamLeading
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

open scoped Names

open_stabilization_methods

/-!
# Moving a flash through the decoding chart

Elementary parts of beam decoding: angular mean zero, shine width,
Echo; including tangent versions.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open scoped Topology Real ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {θ : Turf} {B : Board θ} {l dl : Lilt θ}
variable {φ : Scalar} {f df : FlashRaw B.count}

lemma Flash.chime_df {w : Wave} (h : B.Flash l w)
    (o : IsOpen (B.now l)) (x) (hx : x ∈ B.now l) (v : Sp) :
    Chime (fun t => fderiv ℝ w.amp (x,t) (v,0)) := by
  have hm : (fun x => circleMean (fun t => w.amp (x,t))) =ᶠ[𝓝 x] fun _ => 0 :=
    (o.eventually_mem hx).mono fun _ hy => (h.circular _ hy).2
  refine ⟨?_, ?_, ?_⟩
  · let P : Set Pad := {y | y.1 ∈ B.now l}
    have oP : IsOpen P := o.preimage continuous_fst
    have hper : ∀ y ∈ P, w.amp (y + (0,2 * π)) = w.amp y := by
      rintro ⟨y,t⟩ hy
      rw [Prod.mk_add_mk, add_zero]
      exact (h.circular _ hy).1 t
    intro t
    have e := fderiv_periodicOn oP hper (x,t) hx
    rw [Prod.mk_add_mk, add_zero] at e
    simp only [e]
  · apply continuous_iff_continuousAt.mpr
    intro t
    have c := (h.amp x hx t).continuousAt_fderiv (by simp)
    exact (c.comp' (continuousAt_const.prodMk continuousAt_id)).clm_apply continuousAt_const
  · have e := fderiv_circleMean_apply (f := fun y t => w.amp (y,t))
      (fun t => (h.amp x hx t).of_le (by simp)) v
    rw [hm.fderiv_eq, fderiv_const_apply, zero_apply] at e
    refine Eq.trans (congrArg circleMean ?_) e.symm
    funext t
    have d := (h.amp x hx t).differentiableAt (by simp)
    have h' := (d.hasFDerivAt.comp (f := fun y => (y,t)) x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).fderiv
    exact (DFunLike.congr_fun h' v).symm

lemma Fitted.flash (hl : B.Fitted l)
    (ha : B.AmpRule false 1 f.2)
    (hφ : ∀ x ∈ B.E, ContDiffAt ℝ ∞ (φ + f.1.1) x)
    (hc : ∀ x ∈ B.E, ∀ t, ContDiffAt ℝ ∞ (B.carrierFilm l f.2) (x,t)) :
    B.Flash l (B.reveal φ l f) where
  φ x hx := (hφ _ (hl.mem_now.mp hx)).comp x hl.Z_cd.contDiffAt
  amp x hx t := (hc _ (hl.mem_now.mp hx) t).comp (f := Prod.map l.Z id) (x,t)
    ((hl.Z_cd.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  circular x _ :=
    let h := ha.chime_carrierFilm l (l.Z x)
    ⟨h.per, h.mean⟩

lemma Axle.dFlash (G : B.Axle) (hl : B.Fitted l) (hd : B.FitVar l dl) {z : ℂ} {silent}
    (h : B.Flash l (B.reveal φ l f)) (ha : B.AmpRule false 1 f.2)
    (hb : B.AmpRule silent z df.2)
    (hφ : ∀ x ∈ B.E, ContDiffAt ℝ ∞ df.1.1 x)
    (hc : ∀ x ∈ B.E, ∀ t, ContDiffAt ℝ ∞ (B.dCarrierFilm l dl f.2 df.2) (x,t)) :
    B.Flash l (B.dReveal φ l dl f df) where
  φ x hx := ((hφ _ (hl.mem_now.mp hx)).comp x hl.Z_cd.contDiffAt).sub
    (((h.φ _ hx).fderiv_right (by simp)).clm_apply
      ((G.dξ_cd hd).comp hl.Z_cd).contDiffAt)
  amp x hx t := ((hc _ (hl.mem_now.mp hx) t).comp (f := Prod.map l.Z id) (x,t)
    ((hl.Z_cd.comp contDiff_fst).prodMk contDiff_snd).contDiffAt).sub
      (((h.amp _ hx t).fderiv_right (by simp)).clm_apply
        ((((G.dξ_cd hd).comp hl.Z_cd).comp contDiff_fst).prodMk contDiff_const).contDiffAt)
  circular x hx := by
    have dh := h.chime_df (G.isOpen_now hl) x hx (dl.ξ (l.Z x))
    have nh := Chime.stable.smul (-1) dh
    rw [neg_one_smul] at nh
    have c := Chime.stable.add (Chime.stable.add (hb.chime_carrierFilm l (l.Z x))
      (ha.chime_leading ((B.stem l).dJ (B.dStem dl)) (l.Z x))) nh
    exact ⟨c.per, c.mean⟩

namespace Globe

variable (G : B.Globe)
include G

lemma shine {w v : ℝ} (hl : B.Fitted l) (hv : v ≤ w) (ha : B.Duty v f.2) :
    B.Shine w l (B.reveal φ l f) := by
  intro x hx hn t
  have hn' : x ∉ B.rays v := fun m => hn ⟨hx, m.2.1, lt_of_lt_of_le m.2.2 hv⟩
  exact (congrFun (hl.reveal_amp φ f) (x,t)).trans (G.carrierFilm_zero _ ha hx hn' t)

lemma dShine {w v : ℝ} (hl : B.Fitted l) (hv : v < w) (hv' : v < 16)
    (ha : B.Duty v f.2) (hb : B.Duty v df.2) :
    B.Shine w l (B.dReveal φ l dl f df) := by
  intro x hx hn t
  have e : Tendsto (fun p : Pad => l.Z p.1) (𝓝 (l.Y x,t)) (𝓝 x) := by
    simpa only [Function.comp_apply, hl.left x] using!
      (hl.Z_cd.continuous.comp continuous_fst).tendsto (l.Y x,t)
  have away := G.away_lanes hx hn hv hv'
  have eq : (B.reveal φ l f).amp =ᶠ[𝓝 (l.Y x,t)] 0 :=
    (e.eventually away).mono fun _ h => G.carrierFilm_zero _ ha h.1 h.2 _
  have hn' := away.self_of_nhds.2
  change B.dCarrierFilm l dl f.2 df.2 (l.Z (l.Y x), t) - _ = _
  rw [hl.left, eq.fderiv_eq, fderiv_zero, Pi.zero_apply, zero_apply, sub_zero,
      dCarrierFilm, Pi.add_apply, G.carrierFilm_zero _ hb hx hn', G.leading_zero _ ha hx hn',
      add_zero]

omit G in
private lemma compose_Z (hl : B.LiltProper l) {z : ℂ} {F : Type} [AddCommGroup F] [Module ℝ F]
    {v : Duo (Sp → F)} (h : Repeats z (tx B.P 0) B.E v) :
    Repeats z (tx B.P 0) (B.now l) (fun i => v i ∘ l.Z) :=
  h.comp (fun _ hx => hl.fit.mem_now.mp hx) (fun x _ => hl.Z_add x)

omit G in
private lemma compose_ZA (hl : B.LiltProper l) {z : ℂ} {F : Type} [AddCommGroup F] [Module ℝ F]
    {v : Duo (Pad → F)} (h : Repeats z (tx B.P 0, 0) (padded B.E) v) :
    Repeats z (tx B.P 0, 0) (padded (B.now l)) (fun i => v i ∘ Prod.map l.Z id) :=
  h.comp (fun _ hx => hl.fit.mem_now.mp hx) (fun x _ => Prod.ext (hl.Z_add x.1) rfl)

lemma revealEcho (hl : B.LiltProper l)
    (hp : Function.Periodic (B.stem l).J B.P)
    (hφ : ∀ x ∈ B.E, φ (x + tx B.P 0) = φ x)
    (he : Repeats 1 (tx B.P 0) B.E (fun _ => f.1.1))
    (ha : B.AmpRule false 1 f.2)
    (hc : Repeats 1 (tx B.P 0, 0) (padded B.E) (fun _ => f.2.1)) :
    B.WaveEcho l 1 (fun _ => B.reveal φ l f) where
  φ := compose_Z hl ((repeats_one_diag.mpr hφ).add he)
  amp := compose_ZA hl (G.carrierFilm_repeats hp (fun _ => ha) hc)

lemma dRevealEcho (hl : B.LiltProper l) {silent} {dl : Duo (Lilt θ)} {z : ℂ}
    {df : Duo (FlashRaw B.count)} (hd : B.LiltPair l z dl)
    (hp : Function.Periodic (B.stem l).J B.P)
    (hj : Repeats z B.P univ (fun i => (B.stem l).dJ (B.dStem (dl i))))
    (h : B.WaveEcho l 1 (fun _ => B.reveal φ l f))
    (he : Repeats z (tx B.P 0) B.E (fun i => (df i).1.1))
    (ha : ∀ i, B.AmpRule silent z (df i).2)
    (hc : Repeats z (tx B.P 0, 0) (padded B.E) (fun i => (df i).2.1)) :
    B.WaveEcho l z (fun i => B.dReveal φ l (dl i) f (df i)) := by
  have o := G.isOpen_now hl.fit
  have ξ := compose_Z hl (hd.echo.ξ.mono (subset_univ _))
  constructor
  · have η : Repeats z (tx B.P 0, 0) (padded (B.now l))
        (fun i p => (dl i).ξ (l.Z p.1)) := fun _ hp => ξ _ hp
    exact (compose_ZA hl ((G.carrierFilm_repeats hp ha hc).add
      (G.leading_repeats f.2.2 hj))).sub
      ((η.prodMk (Repeats.zero (E := ℝ))).apply_clm
        (fderiv_periodicOn (show IsOpen (padded (B.now l)) from o.preimage continuous_fst)
          (repeats_one_diag.mp h.amp)))
  · exact (compose_Z hl he).sub
      (ξ.apply_clm (fderiv_periodicOn o (repeats_one_diag.mp h.φ)))

end Globe

/-! ## The modulated lifting matrix

Entries of the J matrix in the carrier are read from the tip view.
-/

private def tipLin : (ℝ × Cusp.Slots θ) →ₗ[ℝ] Sp where
  toFun a := a.2.frame.pt a.1
  map_add' a b := by
    change tx _ ((a.2.frame + b.2.frame).X 0) = _
    rw [(Frame.Slot.lin_X _).map_add, Prod.fst_add, tx_add]
    rfl
  map_smul' c a := by
    change tx _ ((c • a.2.frame).X 0) = _
    rw [(Frame.Slot.lin_X _).map_smul, Prod.smul_fst, smul_eq_mul (a := c), tx_smul]
    rfl

lemma LiltProper.tip_add (hl : B.LiltProper l) (t : ℝ) :
    (B.stem l).tip (t + B.P) = (B.stem l).tip t + tx B.P 0 := by
  change tx _ ((l.slots _).frame.X _) = tx _ _ + _
  rw [repeats_one_univ_diag.mp hl.echo.slots, ← tx_add, add_zero]
  rfl

lemma stem_under (B : Board θ) (l) : (B.stem l).u.uncurry = l.under :=
  Ground.uncurry_curry _

lemma dStem_under (B : Board θ) (dl) : (B.dStem dl).u.uncurry = dl.under :=
  Ground.uncurry_curry _

lemma LiltProper.view_periodic (hl : B.LiltProper l) :
    Function.Periodic (B.stem l).view B.P := by
  intro t
  rw [Cusp.Input.view, Cusp.Input.view, hl.tip_add, stem_under,
      repeats_one_univ_diag.mp hl.echo.under]
  exact Prod.ext rfl (Prod.ext (repeats_one_univ_diag.mp hl.echo.slots _) rfl)

lemma LiltProper.J_periodic (hl : B.LiltProper l) :
    Function.Periodic (B.stem l).J B.P :=
  fun _ => congrArg Cusp.View.J (hl.view_periodic _)

private lemma dview_eq (B : Board θ) (l dl) (t) :
    (B.stem l).dview (B.dStem dl) t =
      (0, dl.slots t, dl.under ((B.stem l).tip t) +
        fderiv ℝ l.under ((B.stem l).tip t) ((tipLin) (0,dl.slots t))) := by
  rw [Cusp.Input.dview, dStem_under, stem_under]
  rfl

lemma LiltPair.dJ_repeats {dl : Duo (Lilt θ)} {z : ℂ}
    (hl : B.LiltProper l) (hd : B.LiltPair l z dl) :
    Repeats z B.P univ (fun i => (B.stem l).dJ (B.dStem (dl i))) := by
  have hf : ∀ t ∈ (univ : Set ℝ),
      fderiv ℝ l.under ((B.stem l).tip (t + B.P)) = fderiv ℝ l.under ((B.stem l).tip t) := by
    intro t _
    rw [hl.tip_add]
    exact fderiv_periodicOn isOpen_univ (repeats_one_diag.mp hl.echo.under) _ trivial
  have h : Repeats z B.P univ (fun i => (B.stem l).dview (B.dStem (dl i))) := by
    simp only [show ∀ i, _ from fun i => funext (dview_eq B l (dl i))]
    have a := hd.echo.under.comp (e := (B.stem l).tip) (V := univ)
      (fun _ _ => trivial) (fun t _ => hl.tip_add t)
    exact Repeats.zero.prodMk (hd.echo.slots.prodMk
      (a.add (((Repeats.zero.prodMk hd.echo.slots).map tipLin).apply_clm hf)))
  exact h.apply_clm (fun t _ => congrArg (fderiv ℝ Cusp.View.J) (hl.view_periodic t))

lemma LiltProper.tip_cd (hl : B.LiltProper l) : ContDiff ℝ ∞ (B.stem l).tip :=
  tipLin.toContinuousLinearMap.contDiff.comp (contDiff_id.prodMk hl.fit.slots_cd)

lemma LiltProper.view_cd (hl : B.LiltProper l) : ContDiff ℝ ∞ (B.stem l).view := by
  unfold Cusp.Input.view
  rw [stem_under]
  exact contDiff_const.prodMk (hl.fit.slots_cd.prodMk (hl.lit.under.comp hl.tip_cd))

section

variable [Cusp.TransportAPI]

lemma LiltProper.J_cd (hl : B.LiltProper l) (hθ : θ.Valid) (h : (B.stem l).Fine univ) :
    ContDiff ℝ ∞ (B.stem l).J :=
  contDiff_iff_contDiffAt.mpr fun t =>
    have hf : ((B.stem l).view t).Fine :=
      ⟨h.bright, h.ok t trivial, h.good t trivial⟩
    (Cusp.TransportAPI.smooth hθ hf).cd_J.comp t hl.view_cd.contDiffAt

lemma LiltPair.dJ_cd {dl : Duo (Lilt θ)} {z : ℂ}
    (hl : B.LiltProper l) (hd : B.LiltPair l z dl) (hθ : θ.Valid) (h : (B.stem l).Fine univ)
    (i) :
    ContDiff ℝ ∞ ((B.stem l).dJ (B.dStem (dl i))) := by
  have hv : ContDiff ℝ ∞ ((B.stem l).dview (B.dStem (dl i))) := by
    rw [funext (dview_eq B l (dl i))]
    exact contDiff_const.prodMk ((hd.fit i).slots_cd.prodMk
      (((hd.lit i).under.comp hl.tip_cd).add (((hl.lit.under.fderiv_right (by simp)).comp
        hl.tip_cd).clm_apply (tipLin.toContinuousLinearMap.contDiff.comp
          (contDiff_const.prodMk (hd.fit i).slots_cd)))))
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have hf : ((B.stem l).view t).Fine :=
    ⟨h.bright, h.ok t trivial, h.good t trivial⟩
  exact (((Cusp.TransportAPI.smooth hθ hf).cd_J.fderiv_right (by simp)).comp t
    hl.view_cd.contDiffAt).clm_apply hv.contDiffAt

end

section

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma jet_d_right {b : Budget} {a : Hy ℝ} {f : Hy (X → Y → Z)}
    {x : Hy X} {y : Hy Y} (h : AllJetAt b a (Function.uncurry f) (x,y)) :
    AllJetAt b a (fun p => fderiv ℝ (f p.1) p.2) (x,y) := by
  let L := ContinuousLinearMap.inr ℝ X Y
  let D : (X × Y →L[ℝ] Z) →L[ℝ] (Y →L[ℝ] Z) :=
    (ContinuousLinearMap.compL ..).flip L
  refine (h.fderiv.map D).congr ?_
  filter_upwards [(h 1).cd] with _ cd
  filter_upwards [cd.eventually (by decide)] with p cp
  have d : HasFDerivAt (fun v => (p.1,v)) L p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact ((cp.differentiableAt (by norm_num)).hasFDerivAt.comp (f := fun v => (p.1,v)) _ d).fderiv

variable [Cusp.Engine] {U : Set X} {l : Hy (X → Lilt θ)} {p : Hy X}

lemma Medium.tip_jet (h : B.Medium U l) (hp : Ev (p ∈ U)) (t : Hy ℝ) :
    JetRoute (fun q => (B.stem (l q.1)).tip q.2) (p,t) ((B.stem (l p)).tip t) :=
  (JetRoute.snd.prodMk (.of_jet (h.ready.slots p hp t))).trans
    (.clm tipLin.toContinuousLinearMap)

lemma Medium.view_jet (h : B.Medium U l) (hp : Ev (p ∈ U)) (t : Hy ℝ) :
    AllJetAt .base 1 (fun q => (B.stem (l q.1)).view q.2) (p,t) := by
  exact (AllJetAt.const (.const ‖B.τ.tip.r‖)).prodMk ((h.ready.slots p hp t).prodMk
    ((JetRoute.fst.prodMk (h.tip_jet hp t)).pull
      (h.ready.stem p hp _ (.of_forall trivial))))

private lemma Medium.view_compact (h : B.Medium U l) (hp : Ev (p ∈ U)) (t : Hy ℝ) :
    ∃ K : Set (Cusp.View θ), IsCompact K ∧ (∀ w ∈ K, w.Fine) ∧
      Ev ((B.stem (l p)).view t ∈ K) := by
  obtain ⟨R, hR⟩ := bound_one_iff.mp (Budget.bound_base.mp (h.view_jet hp t).val)
  obtain ⟨F,hF,hF',eF⟩ := h.ready.frames
  obtain ⟨M,hM,hM',eM⟩ := h.ready.safe
  have bright : Cusp.Bright θ B.τ.tip.r := by
    obtain ⟨_, m, w⟩ := (hp.and h.ready.well).exists
    exact (w _ m).bright
  refine ⟨(Metric.closedBall 0 R ∩ Cusp.View.frame ⁻¹' F ∩ Cusp.View.u ⁻¹' M) ∩
    Cusp.View.r ⁻¹' {B.τ.tip.r}, ?_, ?_, ?_⟩
  · exact (((isCompact_closedBall ..).inter_right
      (hF.isClosed.preimage continuous_snd.fst.fst)).inter_right
      (hM.isClosed.preimage continuous_snd.snd)).inter_right
      (isClosed_singleton.preimage continuous_fst)
  · rintro w ⟨⟨⟨-,hf⟩,hm⟩, hr⟩
    change w.r = _ at hr
    exact ⟨hr.symm ▸ bright, (hF' _ hf).1, hM' _ hm⟩
  · filter_upwards [hp,hR,eF,eM] with _ m r f v
    refine ⟨⟨⟨?_, f _ m _⟩, ?_⟩, rfl⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, abs_norm] using! r
    · exact v _ m (tx t 0) (.inr (sp_tx ..))

variable [Cusp.TransportAPI]

lemma Medium.ViewJ_jet (h : B.Medium U l) (hp : Ev (p ∈ U)) (t : Hy ℝ) :
    AllJetAt .base 1 Cusp.View.J ((B.stem (l p)).view t) := by
  obtain ⟨K, hc, hf, w⟩ := h.view_compact hp t
  exact AllJetAt.of_compact hc
    (fun _ hK => (Cusp.TransportAPI.smooth h.ready.valid (hf _ hK)).cd_J) w

lemma Medium.J_jet (h : B.Medium U l) :
    B.Times .base 1 1 U (fun p => (B.stem (l p)).J) := by
  intro p hp t
  simp only [fare_one, one_mul]
  exact (JetRoute.of_jet (h.view_jet hp t)).pull (h.ViewJ_jet hp t)

variable {dl : Hy (X → Duo (Lilt θ))} {z : Hy ℂ}

lemma MediumPair.dJ_jet (h : B.Medium U l) (hd : B.MediumPair z U l dl) (i) :
    B.Times .base 1 z U (fun p => (B.stem (l p)).dJ (B.dStem (dl p i))) := by
  intro p hp t
  have hq := (hd.variation i).slots p hp t
  have r := JetRoute.fst.prodMk (h.tip_jet hp t)
  have du := r.pull ((hd.variation i).stem p hp _ (.of_forall trivial))
  have de := (r.pull (jet_d_right (f := fun p => (B.muted (l p)).stem)
    (h.ready.stem p hp _ (.of_forall trivial)))).clm_apply
    ((AllJetAt.zero.prodMk hq).map tipLin.toContinuousLinearMap)
  simp only [Pi.one_apply, one_mul] at de
  exact ((JetRoute.of_jet (h.view_jet hp t)).pull (h.ViewJ_jet hp t).fderiv).clm_apply
    (AllJetAt.zero.prodMk (hq.prodMk (du.add de)))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
