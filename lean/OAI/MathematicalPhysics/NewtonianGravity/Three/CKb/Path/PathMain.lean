module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CKb.Path.PathLane
import OAI.MathematicalPhysics.NewtonianGravity.Three.Rates
import OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith
import OAI.MathematicalPhysics.NewtonianGravity.Perturb
import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.Dim.PassComposition
import OAI.MathematicalPhysics.NewtonianGravity.NC.Scalar

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CKb.Path

open Two Final Filter Metric Asymptotics NC CK
open scoped Topology FastNormed FastBox FastBoxCLM FastCoord FastCenter

variable {D : Dim}

attribute [local instance] Lane.strong

namespace Lane
variable (m : Lane D)

/-! ## From seam through delivery -/

theorem tau_weight : Rates.Weight atTop scaleL m.site.τ (-m.k.b) := by
  obtain ⟨C, h⟩ := m.placed.site.depth
  have h₁ := h.mono fun _ e => e.1
  have h₂ := h.mono fun _ e => e.2
  constructor
  · growth [scaleL.tendsto, h₁]
  · growth [scaleL.tendsto, h₁, h₂]

theorem mag_weight : Rates.Weight atTop scaleL m.arms.mag (1.005 * m.k.A) := by
  obtain ⟨B, hB, h⟩ := m.passes.mag
  have h₁ := h.mono fun _ e => e.1
  have h₂ := h.mono fun _ e => e.2
  constructor
  · growth [scaleL.tendsto, hB, h₁]
  · growth [scaleL.tendsto, hB, h₁, h₂]

namespace Probe
variable {m} {ι : Type} (P : m.Probe ι)

def tau (i) := m.site.τ (P.n i)

theorem wt : Rates.Weight P.l (fun i => scaleL (P.n i)) P.tau (-m.k.b) :=
  m.tau_weight.comp P.top

theorem wm : Rates.Weight P.l (fun i => scaleL (P.n i)) P.mag (1.005 * m.k.A) :=
  m.mag_weight.comp P.top

variable {E : Type} [FastBox E]

theorem vary_scale {F : Type} [FastBox F] {f : ι → E → F} {w} (h : P.Mov f w)
    (v : ι → ℝ) : P.Mov (fun i x => v i • f i x) (fun i => v i * w i) := by
  have := (P.scalar v).smul h.est
  simpa only [smul_sub] using! this

def thin (i) := m.kit.thin (P.n i)
def width (i) := m.kit.width (P.n i)

section
variable (p : ι → E → Port D)

/-- Q and X in the seam aperture. -/
structure Visit : Prop where
  ok : ∀ᶠ i in P.l, m.Request P.K (P.n i) (P.s i) (p i 0)
  move : P.Mov (fun i x => Dim.baseData (p i x)) (P.rate (-6.4))
  wide : P.Mov (fun i x => (p i x).2.2.1) 1
  narrow : P.Mov (fun i x => (p i x).2.2.2) (P.rate (-0.5))

-- Map to normalized seam prescription.
def aperture (i) (x) := m.kit.seam (P.n i) (p i x)
def start (i) (x) := m.start (P.n i) (P.s i) (p i x)
def static := P.seam (P.start p)
-- Target (installed params, u, X).
def nominal (i) (x) := m.kit.target m.a (P.n i) (P.s i) (p i x).2.2
-- Target W offset, accounting also for the translation in the level chart.
def entry (i) (x) := (m.site.start m.a (P.n i) (P.nominal p i x)).2
-- Nominal Φ and Λ.
def label (i) (x) := m.kit.nominal m.a (P.n i) (P.s i) (p i x).2.2
def read (i) (x) := m.path.read (P.n i) (P.s i) (p i x)
def landed (i) (x) := m.destination (P.n i) (P.s i) (P.start p i x)

end

namespace Visit

variable {P} {p : ι → E → Port D} (h : P.Visit p)
include h

theorem wide_est : P.Est (fun i x => (p i x).2.2.1) 1 :=
  P.est_of_bound h.wide (h.ok.mono fun _ hi => hi.2.1)

theorem narrow_est : P.Est (fun i x => (p i x).2.2.2) 1 :=
  P.est_of_bound (h.narrow.mono (by rates P.L))
    (h.ok.mono fun _ hi => (dist_zero_right _).symm.trans_le <|
      (dist_triangle _ m.a.X 0).trans (add_le_add hi.2.2 le_rfl))

theorem thin_est : P.Est (fun i x => (P.aperture p i x).2.2.2) P.thin :=
  by simpa only [Pi.one_apply, mul_one] using! (P.scalar P.thin).smul h.narrow_est

theorem prescribe : P.Prescribes (P.aperture p) where
  ok := by
    have ht := est_le h.thin_est (w := fun _ => 2)
      (by rates P.L) (by rates P.L [P.wm, P.wt])
    filter_upwards [h.ok, ht] with i hi ht
    exact ⟨hi.1, max_le hi.2.1 ht⟩
  move := h.move
  offset := h.wide.prodMk (h.thin_est.mov.mono (by rates P.L [P.wm, P.wt]))

/-- Exact seam offset in PC coordinates. -/
theorem static_pc :
    ∀ᶠ y in P.tube, pairsPC _ (P.static p y.1 y.2).2.2 =
      P.chi y.1 • (P.aperture p y.1 y.2).2.2 :=
  h.prescribe.eq.mono fun _ hy => (congrArg (pairsPC _) hy).trans <|
    (map_smul ..).trans (congrArg (_ • ·) ((pairsPC _).apply_symm_apply _))

theorem static_size : P.Est (fun i x => (P.static p i x).2.2) P.chi :=
  have h₀ : P.Est (fun i x => prescribed (P.aperture p i x)) 1 :=
    h.prescribe.offset_est.clm (pairsPC _).symm.toContinuousLinearEquiv.toContinuousLinearMap
  (((P.scalar P.chi).smul h₀).mono (by rates P.L)).congr h.prescribe.eq

theorem static_carried : P.Carried (fun i x => Dim.baseData (p i x))
    (fun i x => (P.static p i x).2.1) (P.slant p) :=
  h.prescribe.carried

/-- Ready for the delivery estimate on probes of Q, X.
Use the exact sewing to control the narrow side (both the magnified offset
at probe center and the variation of the offset). -/
theorem delivery : P.ArmTest .deliver (P.static p) := by
  apply h.static_carried.arm h.static_size
  · have hz := ((P.scalar P.chi).smul h.thin_est).congr
      (f' := fun i x => (pairsPC _ (P.static p i x).2.2).2)
      (h.static_pc.mono fun _ hy => congrArg Prod.snd hy)
    have hm := est_le ((P.scalar P.mag).smul hz) (w := P.pow (-m.k.b / 2))
      (by rates P.L) (by rates P.L [P.wm, P.wt])
    filter_upwards [hm, P.wm.pos] with i hi hp
    rw [norm_smul, Real.norm_of_nonneg hp.le] at hi
    exact fun _ => hi
  · intro _
    have hz : P.Mov (fun i x => P.chi i • (P.aperture p i x).2.2.2) (P.rate (-1.05)) :=
      (P.vary_scale (P.vary_scale h.narrow P.thin) P.chi).mono (by rates P.L [P.wm, P.wt])
    exact hz.congr (h.static_pc.mono fun _ hy => congrArg Prod.snd hy)

/-- Thus the arm's affine target agrees with the target for the column. -/
theorem target :
    ∀ᶠ y in P.tube, (m.arms.target m.lab (P.n y.1) (P.s y.1) m.a.out
      (P.static p y.1 y.2)).2 = (pairsPC _).symm (P.entry p y.1 y.2) := by
  filter_upwards [h.static_pc, tendsto_fst_near.eventually P.wm.pos] with y hy hp
  rcases y with ⟨i, x⟩
  have ww : (P.mag i)⁻¹ * P.chi i = P.width i := (inv_mul_eq_div ..)
  have tn : P.mag i * P.chi i * P.thin i = P.tau i :=
    mul_div_cancel₀ _ (mul_pos hp (P.chi_pos i)).ne'
  dsimp only at hy hp ⊢
  simp only [Arms.target, hy, entry, TerminalSite.start, m.placed.leg]
  apply congrArg
  change (_, P.mag i • P.chi i • P.thin i • _) = _
  rw [smul_smul, smul_smul, tn]
  change (_ + ((P.mag i)⁻¹ • P.chi i • _) + _, _) = _
  rw [smul_smul, ww]
  rfl

theorem arrival : P.Err (fun i x => (P.landed p i x).2)
    (fun i x => ((P.static p i x).2.1, (pairsPC _).symm (P.entry p i x)))
    (P.pow (-2)) :=
  ((m.passes.estimates P.pad_bounded m.a.out).deliver h.delivery).congr <|
    h.target.mono fun _ hy => congrArg (Sub.sub _) (Prod.ext rfl hy.symm)

theorem carried : P.Carried (fun i x => Dim.baseData (p i x))
    (fun i x => (P.landed p i x).2.1) (P.slant p) :=
  h.static_carried.perturb (h.arrival.fst.mono (by rates P.L))

/-- For the location comparison with the column, parameter errors (including
on base-dependent normalized spin) have a larger budget than the L^{-2} delivery error. -/
theorem loc : P.Err (fun i x => (Arms.args (P.n i) (P.landed p i x)).loc m.S.idx)
    (fun i x => m.site.start m.a (P.n i) (P.nominal p i x)) (P.rate (-6.4)) := by
  exact h.carried.prm.pair <|
    ((h.arrival.snd.clm (pairsPC _).toContinuousLinearEquiv.toContinuousLinearMap).mono
      (by rates P.L)).congr (.of_forall fun y => by
        change _ - P.entry p y.1 y.2 =
          pairsPC _ (_ - (pairsPC _).symm (P.entry p y.1 y.2))
        rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
        rfl)

theorem approach : P.Mov (P.nominal p) (P.rate (-0.5)) :=
  (P.stationary _).prodMk (((P.stationary _).add
    ((P.vary_scale h.wide P.width).mono (by rates P.L [P.wm]))).prodMk h.narrow)

theorem delivered : P.Mov (P.landed p) (P.rate (-0.5)) := by
  have he : P.Mov (P.entry p) (P.rate (-0.5)) := by
    unfold entry
    simp only [TerminalSite.start, m.placed.leg]
    exact (h.approach.snd.fst.add (P.stationary _)).prodMk
      ((P.vary_scale h.approach.snd.snd P.tau).mono (by rates P.L [P.wt]))
  exact (h.move.fst.mono (by rates P.L)).prodMk <|
    ((h.static_carried.motion.mono (by rates P.L)).prodMk
      (he.clm (pairsPC _).symm.toContinuousLinearEquiv.toContinuousLinearMap)).sub_in
        (h.arrival.weaken (by rates P.L))

theorem patch : ∀ᶠ i in P.l, P.nominal p i 0 ∈ m.site.patch m.a := by
  have hr := m.patch.pos
  have h₁ := m.passes.placement.close_full _ (half_pos hr)
  have h₂ := est_le ((P.scalar P.width).smul h.wide_est)
    (w := fun _ => m.site.rad m.a / 2) (by rates P.L [hr]) (by rates P.L [hr, P.wm])
  filter_upwards [h.ok, P.top.eventually h₁, h₂] with i hi h₁ h₂
  rw [TerminalSite.patch, mem_closedBall, Prod.dist_eq]
  refine max_le ((dist_self _).trans_le hr.le) (max_le ?_ hi.2.2)
  refine (dist_triangle _ (m.arms.rule.full (P.n i) (P.s i) m.a.out) _).trans ?_
  refine (add_le_add ?_ ?_).trans (add_halves _).le
  · change dist (_ + P.width i • (p i 0).2.2.1) _ ≤ _
    simpa using h₂
  · rw [dist_eq_norm, TerminalSite.center, m.placed.band]
    exact h₁ _ hi.1.setting.fits _

theorem valid : ∀ᶠ i in P.l, Flight.ValidAt m.site m.S.idx m.k m.a (m.pad P.K)
    (P.n i) (P.landed p i 0) (P.nominal p i 0) := by
  have hl := est_le h.loc (w := P.rate (-6)) (by rates P.L) (by rates P.L)
  filter_upwards [h.patch, h.carried.env_mem, hl] with i hp hm hi
  exact ⟨hm, hp, (dist_eq_norm ..).trans_le hi⟩

/-! ## Through the column -/

/-- The nominal turn may be large; bound its variation to compose yaw. -/
theorem label : P.Mov (P.label p) 1 ∧ P.Est (P.label p) (P.pow 1) := by
  have he : AEst P.l (fun i => P.nominal p i 0) (P.rate (-0.001))
      (fun i => m.site.read m.a (P.n i)) (P.rate 0.001) := by
    refine AEst.of_bound (by rates P.L) one_pos (isBigO_refl ..) ?_
    filter_upwards [h.patch, P.top.eventually m.column.read] with i hp hr
    rw [one_mul]
    exact hr _ hp
  have hv := he.mov.variation (s := P.rate (-0.5)) (by rates P.L) (by rates P.L)
  exact ⟨(hv.comp (x := 0) h.approach).mono (by rates P.L),
    (he.comp_mov (x := 0) (h.approach.mono (by rates P.L))).mono (by rates P.L)⟩

/-- One last leg. The landed base differs from processor by yaw (to soft
precision) and maintains fine precision on invariant data; below we'll
finish each comparison all the way to processor. -/
theorem flight :
    P.Err (P.read p) (fun i x =>
      (D.yaw (P.label p i x).2 (P.landed p i x).2.1, (P.label p i x).1)) (P.rate (-5)) ∧
    P.Err (fun i x => D.slowData (P.read p i x).1) (fun i x => D.slowData (P.landed p i x).2.1)
      (P.pow (-1 + m.k.A)) :=
  m.column.estimates P.pad_bounded (z := 0) P.top h.valid h.delivered h.approach
    (h.loc.mono (by rates P.L))

theorem phase_orbit : P.Err (fun i x => (P.read p i x).2)
    (fun i x => (P.label p i x).1) (P.rate (-5)) :=
  h.flight.1.snd

theorem obs_err : P.Err (fun i x => D.slowData (P.read p i x).1)
    (fun i x => D.slowData (p i x).2.1) P.fine :=
  (h.flight.2.weaken (by rates P.L)).trans h.carried.slow

theorem base : P.Err (fun i x => (P.read p i x).1)
    (fun i x => D.yaw (m.kit.yaw m.a (P.n i) (P.s i) (p i x).2.2) (p i x).2.1)
    P.soft := by
  have col : P.Err (fun i x => (P.read p i x).1)
      (fun i x => D.yaw (P.label p i x).2 (P.landed p i x).2.1) P.soft :=
    h.flight.1.fst.mono (by rates P.L)
  refine (col.trans (h.carried.base.apply_left (h.label.1.snd.yawBase D))).congr ?_
  exact .of_forall fun y => congrArg (Sub.sub _)
    (show D.yaw (_ + (P.label p y.1 y.2).2) _ = _ by rw [add_comm, Dim.yaw_add]; rfl)

/-- Loose size and analytic estimate; later used for stability to errors
in *all* continuous inputs. -/
theorem full : P.Est (fun i x => m.output (P.n i) (P.s i) (p i x)) (P.pow 1) :=
  have st := h.prescribe.shot_trial
  have z := P.est_of_bound st.offset (st.ok.mono fun _ hi => hi.2)
  have carrier := est_of_mem h.carried.env_mov P.pad_bounded.compact h.carried.env_mem
  have yaw := (h.label.1.snd.yawBase D).clm_apply carrier.snd
  (z.mono (by rates P.L)).prodMk <|
    ((yaw.mono (by rates P.L)).prodMk h.label.2.fst).sub_in
      (h.flight.1.weaken (by rates P.L))

end Visit
end Probe

/-! ## Specialize to the estimates in the spec (recentering the probes) -/

theorem center {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {x : ι → E} {v w} {f : ι → E → F}
    (h : AMov l x v f w) :
    AMov l 0 1 (fun i y => f i (x i + v i • y)) w := by
  simpa only [AMov, Pi.zero_apply, smul_zero, add_zero] using! h.est.rescale

theorem estimates {K} (hK : m.Bounded K) : Estimates m.path m.kit m.a K where
  inv {ι E _ _ _ l n s x v p} ht hp hb hu := by
    let P : m.Probe ι := ⟨l, n, s, K, ht, hK⟩
    let : FastBox E := {}
    have h : P.Prescribes (fun i y => p i (x i + v i • y)) := by
      refine ⟨?_, (center hb).mono (by rates P.L), center hu⟩
      exact hp.mono fun i hi => by
        rw [smul_zero, add_zero]
        exact ⟨m.homeOK hi.1, hi.2⟩
    refine AEst.of_rescale hb.pos ((h.fixed.1.mono (by rates P.L)).congr ?_)
    exact .of_forall fun _ => add_sub_cancel_left _ _
  read {ι E _ _ _ l n s x v p} ht hp hb hu hx := by
    let P : m.Probe ι := ⟨l, n, s, K, ht, hK⟩
    let : FastBox E := {}
    have h : P.Visit (fun i y => p i (x i + v i • y)) := by
      refine ⟨?_, (center hb).mono (by rates P.L), center hu, center hx⟩
      exact hp.mono fun i hi => by rw [smul_zero, add_zero]; exact m.request hi
    exact ⟨AEst.of_rescale hb.pos h.phase_orbit,
      AEst.of_rescale hb.pos (h.base.mono (by rates P.L)),
      AEst.of_rescale hb.pos (h.obs_err.mono (by rates P.L))⟩

/-! ## Correctness -/

section
variable (K : D.Env) (n : ℕ) (s : Setting D)

/-- Intermediate points needed for a full request are valid. -/
structure Route (p : Port D) : Prop where
  seam : m.SeamOK K n s (m.kit.seam n p)
  static : m.arms.Point m.S m.lab m.k (m.pad K) .deliver n s (m.seam n s (m.start n s p))
  landed : Flight.Valid m.site m.S.idx m.k m.a (m.pad K)
    n (m.destination n s (m.start n s p))

structure Complete (J : Set (D.Inputs × RayCut.Pt D)) (C : ℝ) : Prop
    extends m.Ready K n s C where
  route {p} (hp : m.Request K n s p) : m.Route K n s p
  deliver : m.arms.Correct m.S m.k (m.pad K) .deliver n s m.a.out m.phys m.dock
  column {q} (hq : Flight.Valid m.site m.S.idx m.k m.a (m.pad K) n q) :
    Flight.Correct m.site m.S.idx m.k m.phys.W m.a m.wing (m.pad K) J n q
end

theorem route {K} (hK : m.Bounded K) :
    ∀ᶠ n in atTop, ∀ s p, m.Request K n s p → m.Route K n s p := by
  apply m.uniform hK
  rintro ι P p rfl hp
  have h : P.Visit (fun i (_ : ℝ) => p i) :=
    ⟨hp, P.stationary _, P.stationary _, P.stationary _⟩
  filter_upwards [h.prescribe.ok, h.delivery.point, h.valid] with i h₁ h₂ h₃
  exact ⟨h₁, h₂, _, h₃⟩

namespace Complete

variable {m}

theorem correct {K n s J C} (h : m.Complete K n s J C) {p} (hp : m.Request K n s p)
    (hc : scaleL n ^ m.k.A + scaleL n ^ m.k.A + scaleL n ^ m.k.A ≤
      scaleL n ^ (100 * m.k.A)) : Correct m.path m.kit m.a K J C n s p := by
  have r := h.route hp
  have start : m.TrialOK K n s (m.start n s p) := (h.fixed r.seam).trial
  have last := h.column r.landed
  refine {
    unit := (h.plug start).unit
    image := last.image
    deck_image := last.deck_image
    deck_state := last.deck_state
    pass := (((h.pass start).trans (h.deliver.pass r.static)).trans last.pass).mono hc
    symm := ?_
    forward := ?_
  }
  · intro g hg hp'
    have r' := h.route (m.request hp')
    have hs : m.start n s (g.coords p) = g.coords (m.start n s p) :=
      h.shoot_diag r.seam hg r'.seam
    refine ⟨congrArg (fun q => q.2.2) hs, ?_⟩
    have ht : m.seam n s (m.start n s (g.coords p)) =
        g.coords (m.seam n s (m.start n s p)) := by
      rw [hs]
      apply h.seam_diag start hg
      rw [← hs]
      exact (h.fixed r'.seam).trial
    have hd : m.destination n s (m.start n s (g.coords p)) =
        g.coords (m.destination n s (m.start n s p)) := by
      refine Prod.ext rfl ?_
      have point := r'.static
      rw [ht] at point
      simp only [destination, ht]
      exact h.deliver.symm g hg r.static point
    have valid := r'.landed
    rw [hd] at valid
    exact (congrArg (m.wing n) hd).trans (last.symm g hg valid)
  · intro p' _ he hz
    have hs : m.start n s p = m.start n s p' :=
      Prod.ext (Prod.mk.inj he).1 (Prod.ext (Prod.mk.inj he).2 hz)
    exact congrArg (m.final n s) hs

end Complete

theorem correct {K} (hK : m.Bounded K) :
    ∃ J, IsCompact J ∧ J ⊆ RayCut.dom m.S.idx m.a.chart ∧
    ∃ C > 0, ∀ᶠ n in atTop, ∀ s p, Valid m.kit m.a K n s p →
      Correct m.path m.kit m.a K J C n s p := by
  have pad := (m.padding hK).1
  obtain ⟨J, hJ, hd, hlast⟩ := m.column.correct pad
  obtain ⟨C, hC, hr⟩ := m.ready hK
  have cost : ∀ᶠ n in atTop, scaleL n ^ m.k.A + scaleL n ^ m.k.A + scaleL n ^ m.k.A ≤
      scaleL n ^ (100 * m.k.A) := by rates scaleL.tendsto
  refine ⟨J, hJ, hd, C, hC, ?_⟩
  filter_upwards [hr, m.route hK, m.passes.correct pad .deliver m.a.out, hlast, cost]
    with n h₁ h₂ h₃ h₄ hc s p hp
  exact Complete.correct ⟨h₁ s, h₂ s _, h₃ s, h₄ _⟩ (m.request hp) hc

/-! ## Buffer for prediction

Deducing a predictor from a `PredictExact` result (NC inputs, output
to power precision). We buffered the continuous ranges so that for valid
queries even an imprecise input point is a legitimate wide query, and the
output there suffices by Lipschitz stability.
-/

def Task (K : D.Env) (n : ℕ) (s : Setting D) (p : Port D) (y) :=
  Valid m.kit m.a K n s p ∧ y = m.output n s p

def Wide (K : D.Env) (n : ℕ) (s : Setting D) (p : Port D) (y) :=
  m.Request K n s p ∧ y = m.output n s p

theorem input_small {K} (hK : m.Bounded K) :
    ∀ᶠ n in atTop, ∀ s p, m.Request K n s p → ‖p‖ ≤ scaleL n ^ (1 : ℝ) := by
  apply m.uniform hK
  rintro ι P p rfl hp
  have h : P.Visit (fun i (_ : ℝ) => p i) :=
    ⟨hp, P.stationary _, P.stationary _, P.stationary _⟩
  have data := h.static_carried.toHome.est
  have input := data.fst.prodMk (data.snd.prodMk (h.wide_est.prodMk h.narrow_est))
  exact Probe.est_le input (by rates P.L) (by rates P.L)

def noise (n : ℕ) := scaleL n ^ (-100 : ℝ)

/-- Perturbing *all* inputs at high power still leaves an admissible request. -/
theorem buffer {K} (hK : m.Bounded K) :
    ∀ᶠ n in atTop, ∀ s p, Valid m.kit m.a K n s p →
      ∀ q, dist p q ≤ noise n → m.Request (m.pad K) n s q := by
  obtain ⟨pad, δ, hδ, hpad⟩ := m.padding hK
  have loc : LocallyLipschitzOn (m.pad K) m.prm := by
    intro x hx
    obtain ⟨c, U, hU, hl⟩ := (m.prm_analytic pad x hx).hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨c, U, mem_nhdsWithin_of_mem_nhds hU, hl⟩
  obtain ⟨c₀, l₀⟩ := loc.exists_lipschitzOnWith_of_compact pad.compact
  obtain ⟨c, hc⟩ := exists_gt c₀
  have cp : 0 < (c : ℝ) := NNReal.coe_pos.mpr (zero_le.trans_lt hc)
  have hl := l₀.weaken hc.le
  have r := m.patch.pos
  have h₁ : ∀ᶠ n in atTop, noise n ≤ δ := by rates scaleL.tendsto [hδ]
  have h₂ : ∀ᶠ n in atTop, noise n ≤ 0.2 * m.site.rad m.a := by rates scaleL.tendsto [r]
  have h₃ : ∀ᶠ n in atTop, noise n ≤ 1 := by rates scaleL.tendsto
  have h₄ : ∀ᶠ n in atTop,
      (c : ℝ) * noise n + scaleL n ^ (-6.5 * m.k.A) ≤ scaleL n ^ (-6.4 * m.k.A) :=
    by rates scaleL.tendsto [cp]
  filter_upwards [h₁, h₂, h₃, h₄] with n h₁ h₂ h₃ h₄ s p hp q hq
  have hy : env n (Dim.baseData p) ∈ D.yawImage K := D.subset_yawImage K hp.base.near.mem
  have mp := hpad (self_subset_cthickening _ hy)
  rw [dist_comm, Prod.dist_eq, max_le_iff] at hq
  obtain ⟨hq, hrest⟩ := hq
  rw [Prod.dist_eq, max_le_iff] at hrest
  have he : dist (env n (Dim.baseData q)) (env n (Dim.baseData p)) ≤ noise n :=
    max_le (max_le ((dist_self _).trans_le (dist_nonneg.trans hq)) hq) hrest.1
  have mq := hpad (mem_cthickening_of_dist_le _ _ _ _ hy (he.trans h₁))
  have pc := hrest.2
  rw [Prod.dist_eq, max_le_iff] at pc
  refine ⟨⟨hp.base.setting.toGood, mq, ?_⟩, ?_, ?_⟩
  · have he' := (hl.dist_le_mul _ mq _ mp).trans
      (mul_le_mul_of_nonneg_left he c.coe_nonneg)
    exact (dist_triangle ..).trans ((add_le_add he' (m.prm_near hp.base)).trans h₄)
  · have := (dist_triangle ..).trans
      (add_le_add (pc.1.trans h₃) ((dist_zero_right _).trans_le hp.bound))
    exact (dist_zero_right _).symm.trans_le (this.trans (by norm_num))
  · exact (dist_triangle ..).trans ((add_le_add (pc.2.trans h₂) hp.narrow).trans (by est))

theorem stable {K} (hK : m.Bounded K) :
    ∀ᶠ n in atTop, ∀ s p, Valid m.kit m.a K n s p →
      ‖m.output n s p‖ ≤ scaleL n ^ (100 : ℝ) ∧
      ∀ q, dist p q ≤ noise n →
        dist (m.output n s p) (m.output n s q) ≤ scaleL n ^ (100 - 1 : ℝ) * dist p q := by
  apply m.uniform hK
  rintro ι P p rfl hp
  have hr : ∀ᶠ i in P.l, 0 < P.pow (-1) i := by rates P.L
  have out : AEst P.l p (P.pow (-1)) (fun i => m.output (P.n i) (P.s i)) (P.pow 1) := by
    apply AEst.of_rescale hr
    have mv : P.Mov (fun i x => p i + P.pow (-1) i • x) (P.rate (-6.4)) :=
      (P.stationary p).add ((P.vary_scale (AMov.id P.pos) _).mono (by rates P.L))
    apply Probe.Visit.full
    exact ⟨hp.mono fun i h => by rw [smul_zero, add_zero]; exact m.request h,
      mv.fst.prodMk mv.snd.fst, mv.snd.snd.fst.mono (by rates P.L),
      mv.snd.snd.snd.mono (by rates P.L)⟩
  obtain ⟨d, hd, C, hC, hl⟩ := out.mov.lip
  have sz : ∀ᶠ i in P.l, ‖m.output (P.n i) (P.s i) (p i)‖ ≤ scaleL (P.n i) ^ (100 : ℝ) := by
    have b := out.isBigO
    unfold Probe.pow at b
    growth [P.L, b]
  have inc : ∀ᶠ i in P.l, noise (P.n i) < d * P.pow (-1) i := by rates P.L [hd]
  have slack : ∀ᶠ i in P.l, C * |P.pow 1 i| / P.pow (-1) i ≤ P.pow (100 - 1) i :=
    by rates P.L [hC]
  filter_upwards [hr, hl, sz, inc, slack] with i hr hl sz inc slack
  exact ⟨sz, fun q hq => (hl _ (mem_ball_self (mul_pos hd hr)) q
    (mem_ball'.mpr (hq.trans_lt inc))).trans (mul_le_mul_of_nonneg_right slack dist_nonneg)⟩

theorem upgrade {K} (hK : m.Bounded K) {r p}
    (h : PredictExact r (p + 1) (m.Wide (m.pad K))) :
    Predict r p 100 (m.Task K) := by
  apply predict_of_lipschitz h
  · filter_upwards [m.stable hK] with n hs
    rintro s x _ ⟨hx, rfl⟩
    exact (hs s x hx).1
  · filter_upwards [m.stable hK, m.buffer hK] with n hs hb
    rintro s x _ y ⟨hx, rfl⟩ hy
    exact ⟨_, ⟨hb s x hx y hy, rfl⟩, (hs s x hx).2 y hy⟩

end Lane

open Lane

/-- Outer parameters. -/
structure World (D : Dim) (u : Knobs) where
  late : Knobs
  m : Lane D
  knobs : m.k = hybrid 21501 u late
  K : D.Env
  ok : m.Bounded K

def outer (D : Dim) (u : Knobs) : Filter (World D u) :=
  comap World.late hierarchy

variable {u : Knobs} {α : Type}

theorem World.pad (w : World D u) : w.m.Bounded (w.m.pad w.K) :=
  (w.m.padding w.ok).1

/-- A prediction session: valid, cheap input. Setting available freely. -/
structure Session (D : Dim) (u : Knobs) (α : Type) where
  S : Late (World D u) α
  params : S.outer = outer D u
  rate : S.rate = 1
  s : α → Setting D
  p : α → Port D
  free : Free S s
  input : Cheap S p
  valid : ∀ᶠ i in S.l, (S.proj i).m.Request (S.proj i).K (S.n i) (s i) (p i)

namespace Session
variable (t : Session D u α)

abbrev n := t.S.n
abbrev m (i) := (t.S.proj i).m
abbrev K (i) := (t.S.proj i).K

theorem early (i) : (t.m i).k.A = u.A := by
  rw [show (t.m i).k = _ from (t.S.proj i).knobs]; rfl

/-- Bring in an eventual statement (on size), world by world. -/
theorem later {P : World D u → ℕ → Prop} (h : ∀ w, ∀ᶠ n in atTop, P w n) :
    ∀ᶠ i in t.S.l, P (t.S.proj i) (t.n i) := by
  refine t.S.eventually_l.mpr (.of_forall fun w => ?_)
  filter_upwards [t.S.proj_ok w, (t.S.big w).eventually (h w)] with i hi h
  rwa [hi]

/-- Call an upstream predictor at later rank. -/
theorem call {A E F : Type} [Encode A] [FastBox E] [Coord E] [FastBox F] [Coord F]
    {j : ℕ} {d} {R : World D u → ℕ → A → E → F → Prop}
    (h : ∀ w, Predict (w.m.k.lo j) (w.m.k.hi j) d (R w))
    (hj : 21501 ≤ j) {a : α → A} {x : α → E} {y : α → F}
    (ha : Free t.S a) (hx : Cheap t.S x)
    (hv : ∀ᶠ i in t.S.l, R (t.S.proj i) (t.n i) (a i) (x i) (y i)) :
    Cheap t.S y := by
  have hi : Tendsto (fun w => w.m.k.hi j) t.S.outer atTop := by
    rw [t.params]
    refine ((tendsto_knob_hi j).comp tendsto_comap).congr fun w => ?_
    rw [w.knobs]
    simp only [Knobs.hi, Knobs.hiq, hybrid_ge hj, Function.comp_apply]
  refine cheap_of_predict (.of_forall h) ?_ hi ha hx hv
  intro ε hε
  filter_upwards [(tendsto_inv_atTop_zero.comp hi).eventually (gt_mem_nhds hε)] with w hw
  rw [Knobs.lo_eq_inv, t.rate, Pi.one_apply, mul_one]; exact hw.le

/-! ### Scales -/

theorem pay (c : World D u → ℕ → ℝ)
    (ncEval : ∀ w (C : Ctx α), RunsR .nc C (fun i => c w (C.n i)))
    (small : ∀ w, ∀ᶠ n in atTop, ‖c w n‖ ≤ scaleL n ^ (1 : ℝ)) :
    Cheap t.S (fun i => c (t.S.proj i) (t.n i)) :=
  have h := t.later small
  Cheap.of_nc ⟨1, h⟩ (.of_forall fun w =>
    (ncEval w _).congr ((t.S.proj_ok w).mono fun i h =>
      congrArg (fun w => c w (t.n i)) h.symm))

theorem chi : Cheap t.S (fun i => (t.m i).k.chi (t.n i)) := by
  apply t.pay (fun w => w.m.k.chi) _ (fun w => by rates scaleL.tendsto)
  intro w C
  apply RunsQ.runsR
  unfold Knobs.chi Knobs.h Knobs.rv grain
  nc

theorem mag : Cheap t.S (fun i => (t.m i).arms.mag (t.n i)) :=
  t.pay (fun w => w.m.arms.mag) (fun w => w.m.passes.scale)
    (fun w => by rates scaleL.tendsto [w.m.mag_weight])

theorem tau : Cheap t.S (fun i => (t.m i).site.τ (t.n i)) :=
  t.pay (fun w => w.m.site.τ)
    (fun w C => by rw [w.m.placed.scale]; exact w.m.lab_ok.predict.depth C)
    (fun w => by rates scaleL.tendsto [w.m.tau_weight])

theorem safe (c : World D u → ℕ → ℝ) (big : ∀ w, ∀ᶠ n in atTop, scaleL n ^ (-1 : ℝ) ≤ ‖c w n‖) :
    t.S.Safe (fun i => ‖c (t.S.proj i) (t.n i)‖) :=
  have h := t.later big
  ⟨-1, h⟩

theorem inv : Cheap t.S (fun i => ((t.m i).k.chi (t.n i))⁻¹) :=
  t.chi.inv (t.safe (fun w => w.m.k.chi) (fun w => by rates scaleL.tendsto))

theorem thin : Cheap t.S (fun i => (t.m i).kit.thin (t.n i)) :=
  t.tau.div (t.mag.mul t.chi)
    (t.safe (fun w n => w.m.arms.mag n * w.m.k.chi n)
      (fun w => by rates scaleL.tendsto [w.m.mag_weight]))

/-! ### Route and admissibility -/

theorem route :
    ∀ᶠ i in t.S.l, (t.m i).Route (t.K i) (t.n i) (t.s i) (t.p i) := by
  filter_upwards [t.later (fun w => w.m.route w.ok), t.valid] with i h v using h _ _ v

def aim (i) := (t.m i).kit.seam (t.n i) (t.p i)
def start (i) := (t.m i).start (t.n i) (t.s i) (t.p i)

theorem fixed : ∀ᶠ i in t.S.l, (t.m i).Fixed (t.K i) (t.n i) (t.s i) (t.aim i) := by
  filter_upwards [t.later (fun w => w.m.fixed w.ok), t.route] with i h r using h _ _ r.seam

/-! ### To the seam -/

theorem arm {q : α → D.WArgs} (hq : Cheap t.S q) (c : Arm)
    (ok : ∀ᶠ i in t.S.l, let m := t.m i
      m.arms.Point m.S m.lab m.k (m.pad (t.K i)) c (t.n i) (t.s i) (q i)) :
    Cheap t.S (fun i => (t.m i).arms.go c (t.n i) (t.s i) (t.m i).a.out (q i)) :=
  t.call (fun w => w.m.passes.predict w.pad c w.m.a.out) (by decide) t.free hq
    (ok.mono fun _ h => ⟨h, rfl⟩)

theorem seam {q : α → D.WArgs} (hq : Cheap t.S q)
    (ok : ∀ᶠ i in t.S.l, (t.m i).TrialOK (t.K i) (t.n i) (t.s i) (q i)) :
    Cheap t.S (fun i => (t.m i).seam (t.n i) (t.s i) (q i)) := by
  have hh : ∀ᶠ i in t.S.l, (t.m i).HatchOK (t.K i) (t.n i) (t.s i) (q i) := by
    filter_upwards [t.later (fun w => w.m.hatch_ok w.ok), ok] with i h v using h _ _ v
  have plug : Cheap t.S (fun i => (t.m i).plug (t.n i) (t.s i) (t.m i).a.out (q i)) :=
    t.call (fun w => (w.m.attached _ w.ok 4 w.m.a.out).predict)
      (by decide) t.free hq (hh.mono fun _ h => ⟨h.1, rfl⟩)
  exact hq.fst.pair (t.arm (hq.fst.pair (plug.fst.pair (t.chi.smul plug.snd)))
    .steer (hh.mono fun _ h => h.2))

theorem try_at {e : α → D.Z} (he : Cheap t.S e) :
    Cheap t.S (fun i => trial (t.aim i) (e i)) :=
  have v := t.input.snd.snd
  have z := (v.fst.pair (t.thin.smul v.snd)).pairsPC_symm
  t.input.fst.pair (t.input.snd.fst.pair (z.add he))

def update (i) := (t.m i).step (t.n i) (t.s i) (t.aim i)
def root (i) := (t.m i).correction (t.n i) (t.s i) (t.aim i)

theorem step {e : α → D.Z} (he : Cheap t.S e) (small : ∀ᶠ i in t.S.l, ‖e i‖ ≤ 1) :
    Cheap t.S (fun i => t.update i (e i)) :=
  have q := t.try_at he
  have y := t.seam q ((t.route.and small).mono fun _ h => Probe.trialOK h.1.seam h.2)
  q.snd.snd.sub (t.inv.smul y.snd.snd)

/-- Positive power gain for the update implies cheapness of the correction.
We start Picard from zero, in a disc shrunk slightly from the analytic probe
radius; the one-step estimate then needs no constants depending on the world. -/
theorem solve : Cheap t.S t.root := by
  let r i := t.S.L i ^ (-0.00001 * u.A)
  let v i := t.S.L i ^ (-0.00017 * u.A)
  have a : 0 < u.A := by positivity
  have d : -0.00001 * u.A < 0 := by est [a]
  have bound : AEst t.S.l 0 r t.update v := by
    refine AEst.of_bound (.of_forall fun _ => t.S.pow_pos ..) one_pos (isBigO_refl ..) ?_
    filter_upwards [t.fixed] with i h
    dsimp only [r, v]
    rw [one_mul, ← t.early i]
    exact h.bound
  have small : ∀ᶠ i in t.S.l, ‖t.root i‖ ≤ v i := by
    filter_upwards [t.fixed] with i h
    dsimp only [v]
    rw [← t.early i]; exact h.small
  refine Cheap.fixed bound.mov (.rpow _) d ?_ ?_
    (t.fixed.mono fun _ h => h.equation.symm) .zero ?_
  · unfold r v
    growth [a, t.S.tendsto_L]
  · unfold v at small
    unfold r
    growth [a, t.S.tendsto_L, small]
  · intro e he hs
    unfold r at hs
    exact t.step he (by growth [a, t.S.tendsto_L, hs])

theorem cheap_start : Cheap t.S t.start :=
  t.try_at t.solve

def land (i) := (t.m i).destination (t.n i) (t.s i) (t.start i)

/-- Continue through delivery. Here the seam is computed from the solved shot. -/
theorem delivered : Cheap t.S t.land :=
  have hy := t.seam t.cheap_start (t.fixed.mono fun _ h => h.trial)
  t.cheap_start.fst.pair (t.arm hy .deliver (t.route.mono fun _ h => h.static))

/-! ### Prediction through the column -/

def stop (i) := (t.m i).wing (t.n i) (t.land i)
def args (i) := Arms.args (t.n i) (t.land i)

theorem cheap_args : Cheap t.S t.args := by
  have big : t.S.Safe (fun i => ‖t.S.L i‖) := ⟨0, by growth [t.S.tendsto_L]⟩
  have h := Cheap.L.inv big
  have tide := h.pair ((h.smul (Cheap.clm_one (E := V D.d))).pair h)
  exact (tide.pair t.delivered.fst).pair t.delivered.snd

/-- Get the raw prediction and do the fixed NC postprocessing.
The compact of admissible inputs to the last computation need only be uniform
within each world. -/
theorem cheap_stop : Cheap t.S t.stop := by
  choose R post J hJ nc pred last using
    (fun w : World D u => w.m.column.computable w.pad)
  have ex : ∀ᶠ i in t.S.l, ∃ y,
      R (t.S.proj i) (t.n i) () (t.args i) y ∧
      ((t.args i).1, y.1) ∈ J (t.S.proj i) ∧
      post (t.S.proj i) ((t.args i).1, y.1) = t.stop i := by
    filter_upwards [t.later last, t.route] with i h v using h _ v.landed
  obtain ⟨y, hy⟩ := Filter.skolem.mp ex
  have cy : Cheap t.S y := t.call pred (by decide) (.const ()) t.cheap_args
    (hy.mono fun _ h => h.1)
  refine ((t.cheap_args.fst.pair cy.fst).post_fiber_compact (f := post) ?_).congr
    (hy.mono fun _ h => h.2.2)
  filter_upwards [t.S.eventually_l.mp hy] with w hw
  refine (Lands.of_mem (hJ w) ?_).mono (fun z => nc w z)
  filter_upwards [hw, t.S.proj_ok w] with i h e
  rw [e] at h
  exact h.2.1

theorem answer : Cheap t.S (fun i => (t.m i).output (t.n i) (t.s i) (t.p i)) :=
  t.cheap_start.snd.snd.pair t.cheap_stop

end Session

/-! ## Assemble the path specification -/

theorem wide (D : Dim) (u : Knobs) :
    ∀ᶠ w in outer D u, PredictExact (u.lo 21500) (u.hi 21500 + 1) (w.m.Wide w.K) := by
  refine eventually_predictExact (u.lo_pos _)
    ⟨_, (tendsto_knob_ord 0).comp tendsto_comap⟩ 1
    (.of_forall fun w => (w.m.input_small w.ok).mono fun _ h _ _ _ r => h _ _ r.1) ?_
  intro α S ho hr s p y free input request
  let t : Session D u α := ⟨S, ho, hr, s, p, free, input, request.mono fun _ h => h.1⟩
  exact t.answer.congr (request.mono fun _ h => h.2.symm)

/-- Path with both analytic and prediction guarantees, as specified in PathSpec. -/
public theorem lanes (D : Dim) :
    ∀ᶠ k in hierarchy, ∀ m : Lane D, m.k = k → m.path.Spec m.kit m.a := by
  refine (hierarchy_split 21501).mpr (.of_forall fun u => ?_)
  filter_upwards [eventually_comap.mp (wide D u)] with v h m hk
  refine ⟨m.correct, m.estimates, fun {K} hK => m.upgrade hK ?_⟩
  change PredictExact (m.k.lo _) (m.k.hi _ + 1) _
  rw [hk]
  exact h ⟨v, m, hk, _, (m.padding hK).1⟩ rfl

end OAI.MathematicalPhysics.NewtonianGravity.Three.CKb.Path
