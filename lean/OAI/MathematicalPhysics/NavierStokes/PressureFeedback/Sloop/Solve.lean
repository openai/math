module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.Ballast.Calls
public import OAI.Analysis.AsymptoticField.CauchyInvariants
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Tropical.Matrix

/-!
# The leg: momentum and slip Picard solves, receipts

* Solve momentum first, then slip; regularity in time, inputs and test queries.
* Uniqueness under restarts; trajectory law.
* Vertical derivative of slipped labels.
* Euler receipts.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open SeparatedParameters Signature
open Tropical OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Sloop
open Analysis.AsymptoticField MovingDomain Asymptotic.Wind Cadence WindingPlacement BufferedCylinder
open VorticityClearance NonlinearStack Set
open scoped FastCol Matrix Matrix.Norms.Elementwise MatRules

open Geo LaunchLabels Sig Filter Metric Ballast
variable [Scale]
variable [p : Params] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {b : Banner I J}
-- Uniform play context as in Calls.

wvariable HarmonicTransfer.FarApart AddressOK ReferenceMotion.Plate.OnScreen GridOK YardLaws Optics
variable [NearlyInternal.ColKernelTheory]

variable {v : Voyage}

/-! ## Momentum solve -/

lemma Trial.push_splash {o} (h : Trial b v o) :
    Splash spanT v.leg (stage I) (Charged b v.Z v.R) (fun z => push v (o z)) := by
  intro t ht d hd m hm x hx
  have l : Line b v o t d m := ⟨h, ht, hd, hm⟩
  exact h.a.smul (l.torque _ hx.2)

namespace Ready

variable {o} (h : Ready b v o)
include h

lemma push_engine : Engine spanT v.leg (stage I) (Charged b v.Z v.R) rebate (push v o) where
  time := h.afloat.time
  box := charged_box (h.named.lens h.afloat.wax) h.afloat.pos
  gain := gain
  small := by
    intro t m ht hm
    let d : Call I := ⟨v, o, t, m⟩
    have l : Loaded b d := ⟨h, ht, hm⟩
    refine ⟨(l.torque_good.const_smul o.a).const_smul _,
      fun _ hy => l.torque_small _ hy.2, fun σ => ?_⟩
    refine MovingDomain.inside_iff.mpr fun x hx n => ?_
    change rebate⁻¹ • o.a • d.torque σ x = 0
    rw [(l.torque_inside σ).eq_zero hx n, smul_zero, smul_zero]
  ni := by
    intro m hm
    have l : Staged b v o m := ⟨h, hm⟩
    have r := (NearlyInternalOn.const o.a).smul (l.survey.torque.ni.comp
      (S := v.leg.J ×ˢ stage I)
      ((NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst).prod NearlyInternalOn.id.snd.snd)
      (fun _ m => ⟨⟨m.1, m.2.1⟩, m.2.2⟩))
    exact r
  splash := h.trial.push_splash

lemma push_manifest :
    Manifest spanT v.leg (stage I) (Charged b v.Z v.R) (push v o) o.m (history v o) :=
  h.push_engine.solve h.charged

lemma staged : Staged b v o (history v o) :=
  ⟨h, h.push_manifest.toFunded⟩

lemma load {t} (ht : t ∈ v.leg.J) :
    Loaded b (today v o (history v o) t) := h.staged.load ht

lemma wind_reg (σ) : RegularOn (fun p => wind v o p.1 σ p.2) (v.leg.J ×ˢ univ) :=
  have m : MapsTo (fun z => ((z.1, σ), z.2)) (v.leg.J ×ˢ (univ : Set AsymptoticVector3))
      ((v.leg.J ×ˢ univ) ×ˢ univ) := fun _ hx => ⟨⟨hx.1, trivial⟩, hx.2⟩
  have r := h.staged.survey.u.comp ((RegularOn.id.fst.prod (.const σ)).prod RegularOn.id.snd) m
  r

end Ready

namespace Trial

variable {o} (h : Trial b v o)
include h

lemma records : Plot (v.leg.J ×ˢ stage I) (fun z => history v (o z)) :=
  Engine.solve_plot (fun _ hz => (h.ready hz).push_engine) h.push_splash
    ⟨fun hz => (h.ready hz).charged, h.m⟩

lemma reading {t d} (ht : t ∈ v.leg.J) (hd : ‖d‖ ≤ spanT) :
    Line b v o t d (fun z => slice (history v (o z)) (t + z * d)) := by
  have f := (h.ready (z := 0) (by simp)).afloat
  have s {z y} (hz : ‖z‖ < 1) (hy : ‖y‖ < 1) :=
    (h.ready hz).push_manifest.spent (f.time.move ht hd hy)
  refine ⟨h, ht, hd, (fun hz => s hz hz), fun x hx => ?_⟩
  refine (BDisc.diag (g := fun z y => history v (o z) (t + y * d, x)) (A := 1)
    (fun y hy => ?_) (fun z hz => ?_)).disc
  · exact (h.records (t + y * d, x) ⟨f.time.move ht hd hy, hx⟩).bdisc
      fun _ hz => purse_norm f ((s hz hy).bound x hx)
  · exact ((h.ready hz).push_manifest.cost ht d hd x hx).bdisc
      fun _ hy => purse_norm f ((s hz hy).bound x hx)

end Trial

/-! ## Passing to slipped labels -/

namespace Ballast

variable {d : Call I}

lemma Loaded.helm_reach (h : Loaded b d) (σ) {x} (hx : x ∈ workspace) :
    ‖d.helm σ x‖ ≤ 1 := by
  have m := h.prices.reach_norm (h.helm_small σ hx)
  rw [norm_smul] at m
  trop [m, h.prices.deep, rebate_norm]

lemma Loaded.helm_tame (h : Loaded b d) (σ) :
    Tame workspace (lineDirs d.v.Z) (d.helm σ) 1 :=
  have r := h.eye.book.rules h.helm_good
  ⟨r.reg σ, fun hx => (r.improve zero_le_one (fun _ _ => h.helm_reach _)).jet σ _ hx⟩

omit [Encore] [GridOK] [NearlyInternal.ColKernelTheory] in
lemma Loaded.src_tame (h : Loaded b d) (σ) :
    Tame workspace (lineDirs d.v.Z) (d.src σ) (rate 491 / d.v.R) :=
  have r := h.eye.book.rules h.src_good
  ⟨r.reg σ, fun hx => (r.improve (by trop [h.prices.pos])
    (fun _ _ => h.src_cost _)).jet σ _ hx⟩

end Ballast

lemma Trial.pull_splash {o} (h : Trial b v o) :
    Splash spanT v.leg (stage I) (Stowed b v.Z v.R)
      (fun z => pull v (o z) (history v (o z))) := by
  rintro t ht d hd w hw ⟨σ, x⟩ hx
  have l := h.reading ht hd
  have r := disc_shift l.afloat.zpos
    (fun _ hz => (l.load hz).helm_tame σ) (fun _ => l.helm σ)
    (hw.plot _ hx)
    (fun _ hz => l.afloat.reach_line ((hw.mem hz).bound _ hx))
    hx.2
  exact r

namespace Ready

variable {o} (h : Ready b v o)
include h

lemma pull_engine : Engine spanT v.leg (stage I) (Stowed b v.Z v.R) rebate
    (pull v o (history v o)) where
  time := h.afloat.time
  box := stowed_box (h.named.lens h.afloat.wax) h.afloat.pos
  gain := gain
  small := by
    intro t w ht hw
    have l := h.load ht
    have g := (l.eye.book.rules l.helm_good).shift l.eye.width le_rfl hw.good
      (fun σ x hx => (h.afloat.reach_norm (hw.bound (σ, x) ⟨trivial, hx⟩)).trans_lt h.afloat.reach_x)
      (fun σ x hx => (hw.bound (σ, x) ⟨trivial, hx⟩).2.trans_lt h.afloat.reach_z)
    exact ⟨g.const_smul rebate⁻¹, fun _ hx =>
      l.helm_small _ (hw.work h.afloat.toPrices _ hx.2)⟩
  ni := by
    intro w hw
    have r := h.staged.survey.helm.ni.comp
      ((NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst).prod
        (NearlyInternalOn.id.snd.snd.add hw.ni))
      (fun _ hx => ⟨⟨hx.1, hx.2.1⟩, (hw.spent hx.1).work h.afloat.toPrices _ hx.2.2⟩)
    exact r
  splash := h.trial.pull_splash

lemma slip_manifest {w} (hw : Stowed b v.Z v.R w) :
    Manifest spanT v.leg (stage I) (Stowed b v.Z v.R)
      (pull v o (history v o)) w (slip v o w) :=
  h.pull_engine.solve hw

end Ready

namespace Trial

variable {o} (h : Trial b v o)
include h

lemma slipping {w} (hw : Lubric (stage I) (Stowed b v.Z v.R) w) :
    Plot (v.leg.J ×ˢ stage I) (fun z => slip v (o z) (w z)) :=
  Engine.solve_plot (fun _ hz => (h.ready hz).pull_engine) h.pull_splash hw

lemma spark {w : 𝓡 → State I} (hw : ∀ z, ‖z‖ < 1 → Stowed b v.Z v.R (w z))
    {t d} (ht : t ∈ v.leg.J) (hd : ‖d‖ ≤ spanT) (x) (hx : x ∈ stage I)
    (dp : Disc (fun z => slip v (o z) (w z) (t + z * d, x))) :
    Disc (fun z => sparks v (o z) (w z) (t + z * d, x)) := by
  have l := h.reading ht hd
  have r := disc_shift l.afloat.zpos
    (A := rate 491 / v.R)
    (fun _ hz => (l.load hz).src_tame x.1) (fun _ => l.src x.1) dp
    (fun z hz => l.afloat.reach_line ((((h.ready hz).slip_manifest (hw z hz)).spent
      (l.afloat.time.move ht hd hz)).bound x hx))
    hx.2
  exact r

lemma sparks_plot {w} (hw : Lubric (stage I) (Stowed b v.Z v.R) w) :
    Plot (v.leg.J ×ˢ stage I) (fun z => sparks v (o z) (w z)) := by
  rintro ⟨t, x⟩ hx
  have s := h.spark (fun _ hz => hw.mem hz) hx.1 (d := 0) (by trop) x hx.2
  simpa using s (by simpa using h.slipping hw _ hx)

end Trial

lemma Ready.spark_jet {o} (h : Ready b v o) {w} (hw : Stowed b v.Z v.R w)
    (x) (hx : x ∈ stage I) :
    Tame v.leg.J (closedBall 0 spanT) (fun t => sparks v o w (t, x)) (rate 493 / v.R) := by
  have m := h.slip_manifest hw
  have s {t} (ht : t ∈ v.leg.J) : x.2 + slip v o w (t, x) ∈ workspace :=
    (m.spent ht).work h.afloat.toPrices x.1 hx.2
  refine Reads.tame ?_ h.afloat.time.region ?_ (fun t ht => ?_)
  · intro t ht d hd
    rw [mem_closedBall_zero_iff] at hd
    exact h.trial.spark (fun _ _ => hw) ht hd x hx (m.cost ht d hd x hx)
  · have a := h.staged.survey.src.ni.comp
      ((NearlyInternalOn.id.prod (.const x.1)).prod
        ((NearlyInternalOn.const x.2).add (m.ni.holdRight hx)))
      (fun _ ht => ⟨⟨ht, trivial⟩, s ht⟩)
    exact a
  · have a : ‖sparks v o w (t, x)‖ ≤ rate 491 / v.R :=
      (h.load ht).src_cost _ (s ht)
    exact a.trans (by trop [h.afloat.pos])

/-! ## Restarts -/

namespace Ready

variable {o} (h : Ready b v o)
include h

lemma still (ha : o.a = 0) (t) (ht : t ∈ v.leg.J) :
    EqOn (slice (history v o) t) o.m (stage I) := by
  intro x hx
  have p := h.push_manifest
  have s := h.afloat.time.ord.uIcc_subset h.afloat.time.start ht
  refine (((p.ni.holdRight hx).mono s).eq_of_deriv_zero (fun _ m => ?_)).trans (p.launch hx)
  simpa only [push, ha, zero_smul] using (p.ode (s m) hx).hasDerivWithinAt

end Ready

/-- Currents match at a restart, if commands do too. -/
lemma Restart.currents [HarmCol] {v' o o' L c d} (r : Restart v v' o o' L c d)
    (h : Ready b v o) (h' : Ready b v' o') {t} (ht : t ∈ L)
    (cmd : d • v.c (c + d * t) = v'.c t) (σ : Yaw I) (x) :
    d • current v o σ (c + d * t) x = current v' o' σ t x := by
  have box t (ht : t ∈ L) := (h.load (r.maps ht)).state.mono h'.afloat.pos r.depth
  have bx t (ht : t ∈ L) :
      Charged b v'.Z v'.R (slice (history v o) (c + d * t)) := r.width.symm ▸ box t ht
  obtain ⟨a, ha, matchAt⟩ := r.matchAt
  have eq := h'.push_engine.unique (h'.push_manifest.toTrace.mono r.sub)
    (h.push_manifest.toTrace.retime r.maps bx (fun t ht => by
      intro u x hx
      let A : Call I := ⟨v', o', t, u⟩
      let B := today v o (history v o) (c + d * t)
      have s : SameCore A B := ⟨r.pure t ht, r.p, fun _ _ => rfl⟩
      have j : Loaded b A := ⟨h', r.sub ht, bx t ht⟩
      change o'.a • A.torque x.1 x.2 = d • o.a • B.torque x.1 x.2
      rw [s.torque j (h.load (r.maps ht)) _ hx.2, r.a, mul_smul])) r.sub r.ord ha matchAt
  have s : SameCore (today v' o' (history v' o') t) (today v o (history v o) (c + d * t)) :=
    ⟨r.pure t ht, r.p, fun _ hx => eq ⟨ht, hx⟩⟩
  have e : wind v' o' t = wind v o (c + d * t) :=
    s.velocity (h'.load (r.sub ht)) (h.load (r.maps ht))
  rw [current, current, deviation, deviation, ← cmd, VJet.ceval_smul, smul_add, smul_smul, r.a, e]

/-! ## Trajectory law -/

namespace Ballast

/-- Wind in reference chart. -/
def aboardWind (v : Voyage) (o : Order I) (σ : Yaw I) : Path :=
  fun x => wind v o x.1 σ (v.S x)

/-- On labels, the slipped chart change. -/
def slide (v : Voyage) (o : Order I) (w : State I) (σ : Yaw I) : Path :=
  fun x => x.2 + sectionAt (slip v o w) σ x

end Ballast

namespace Ready

variable {o : Order I} (h : Ready b v o)
include h

omit [Encore] [GridOK] [YardLaws] [Optics] [NearlyInternal.ColKernelTheory] in
lemma dot_ref {x} (hx : x ∈ aboard v) :
    MovingDomain.dot v.S x = VJet.ceval (v.c x.1) (v.S x) :=
  h.afloat.pane.incident _ hx.1 _ (work_disk hx.2)

variable {w} (hw : Stowed b v.Z v.R w) (σ : Yaw I)
include hw

lemma slip_reg : RegularOn (sectionAt (slip v o w) σ) (aboard v) :=
  (Carried.tame h.named h.afloat (h.slip_manifest hw).toFunded).reg.comp
    (RegularOn.id.fst.prod ((RegularOn.const σ).prod RegularOn.id.snd))
    (fun _ hx => ⟨hx.1, trivial, hx.2⟩)

lemma slide_at {x} (hx : x ∈ aboard v) : RegularAt (slide v o w σ) x :=
  RegularAt.id.snd.add ((h.slip_reg hw σ).regAt (h.afloat.seaMove.nhds hx))

lemma slide_map : MapsTo (MovingDomain.along (slide v o w σ)) (aboard v) (aboard v) :=
  fun _ hx => ⟨hx.1, ((h.slip_manifest hw).spent hx.1).work h.afloat.toPrices σ hx.2⟩

lemma dot_slide {x} (hx : x ∈ aboard v) :
    let y := MovingDomain.along (slide v o w σ) x
    MovingDomain.dot (slide v o w σ) x = (MovingDomain.frame v.S y)⁻¹ *ᵥ aboardWind v o σ y := by
  have a := (h.slide_at hw σ hx).hasDerivAt_dot.unique
    (((h.slip_manifest hw).ode hx.1 (show (σ, x.2) ∈ stage I from ⟨trivial, hx.2⟩)).const_add x.2)
  exact a

lemma rides (ha : o.a = 1) (x) (hx : x ∈ workspace) (t) (ht : t ∈ v.leg.J) :
    HasDerivAt (fun s => reroute v (slip v o w) (s, σ, x))
      (current v o σ t (reroute v (slip v o w) (t, σ, x))) t := by
  rw [current, deviation, ha, one_smul]
  have m : (t, x) ∈ aboard v := ⟨ht, hx⟩
  have n := h.slide_map hw σ m
  have r := h.slide_at hw σ m
  have s := h.afloat.seaMove.regAt n
  have d := (s.comp r.along).hasDerivAt_dot
  rw [MovingDomain.dot_comp s r, h.dot_ref n, h.dot_slide hw σ m,
    mulVec_inv _ (h.afloat.seaMove.det _ n).isUnit] at d
  exact d

end Ready

/-!
## Vertical derivative through the neck

Direct aperture differentiation costs Z/R (up to stage constants).
Differentiating the slip ODE instead costs R²: we use a physical
gradient bound for the induced velocity, and wide-panel differentiation
for reference chart factors.
-/

namespace Ballast

namespace Loaded
variable {d : Call I} (h : Loaded b d) (σ : Yaw I) {x : AsymptoticVector3}
include h

omit [Encore] [GridOK] [Optics] [NearlyInternal.ColKernelTheory] in
lemma pane_inv (hx : x ∈ workspace) :
    JetBound (widePanel d.v.R) (fun y => (MovingDomain.frame d.v.S y)⁻¹) (d.t, x)
      (d.v.R * Real.exp (p.S 225) ^ 2) := by
  apply (((JetBound.const _).mono (norm_scale_le h.clarity.depth)).matMul
    (h.clarity.bar (work_disk hx)).adjugate).congr
  have a := h.afloat.seaMove
  filter_upwards [a.nhds (show (d.t, x) ∈ aboard d.v from ⟨h.date, hx⟩)] with y hy
  rw [Function.uncurry_curry]
  rw [← inv_of_det_one ((det_bar ..).trans (a.vol y hy)), scale_inv_bar]

variable {e : AsymptoticVector3}

lemma deck_dirDerivWithin (hx : x ∈ workspace) (he : (0, e) ∈ widePanel d.v.R) :
    ‖dirDerivWithin univ e (d.onDeck σ) x‖ ≤ rate 491 / d.v.R := by
  have u := (h.field σ).reg.atPoint (x := d.S x)
  have S := h.sea.regAt hx
  have k := h.clarity.jet (work_disk hx)
  change ‖dirDerivWithin univ e (fun y => d.u σ (d.S y)) x‖ ≤ _
  rw [u.cdr.dirDerivWithin_after S.cdr, ← jacobianWithin_mulVec]
  have e' : ‖dirDerivWithin univ e d.S x‖ ≤ 1 :=
    (congrArg _ (MovingDomain.dirDerivWithin_freeze k.reg e)).trans_le (k.cd he).norm
  trop [e', h.grad σ (d.S x), h.prices.pos]

lemma helm_dirDerivWithin (hx : x ∈ workspace) (he : (0, e) ∈ widePanel d.v.R) :
    ‖dirDerivWithin univ e (d.helm σ) x‖ ≤ rate 492 := by
  have i := h.pane_inv hx
  have g : RegularAt (d.onDeck σ) x :=
    ((h.eye.book.rules h.onDeck_good).reg σ).regAt (h.sea.nhds hx)
  have u : ‖d.onDeck σ x‖ ≤ rate 492 / d.v.R ^ 2 := (h.field σ).speed (d.S x)
  change ‖dirDerivWithin _ _ (fun y => MovingDomain.freeze
    (fun z => (MovingDomain.frame d.v.S z)⁻¹) d.t y *ᵥ d.onDeck σ y) x‖ ≤ _
  rw [i.reg.freeze.cdr.dirDerivWithin_mulVec g.cdr, MovingDomain.dirDerivWithin_freeze i.reg]
  trop [(i.cd he).norm, u, h.prices.deep, i.norm, h.deck_dirDerivWithin σ hx he]

lemma helm_z (hx : x ∈ workspace) (he : e ∈ window (d.v.R ^ 3) 1) :
    ‖dirDerivWithin univ e (d.helm σ) x‖ ≤ rate 493 * d.v.R ^ 2 := by
  have r := h.prices.pos
  let c := d.v.R ^ 2 / spaceW
  have m : ‖rod c⁻¹‖ = c⁻¹ := norm_rod (by trop [r])
  have pe : (0, rod c⁻¹ • e) ∈ widePanel d.v.R :=
    ⟨by simpa using (Real.exp_pos _).le, window_smul he (by trop [m, r]) (by trop [m, r])⟩
  have a := h.helm_dirDerivWithin σ hx pe
  rw [dirDerivWithin_smul_dir, norm_smul, m] at a
  trop [a, r]

end Loaded
end Ballast

namespace Ready
variable {o} (h : Ready b v o) {w} (hw : Stowed b v.Z v.R w) (σ : Yaw I)
include h hw

lemma slip_z {t x} (ht : t ∈ v.leg.J) (hx : x ∈ workspace) :
    dirDerivWithin univ (asymptoticUnitVec 2) (MovingDomain.freeze (sectionAt (slip v o w) σ) t) x ∈
      window (v.Z * (slipCost / v.R)) (v.Z * (slipCost / v.R ^ 4)) :=
  have s := (h.slip_manifest hw).spent ht
  have i := h.named.lens h.afloat.wax
  dirDerivWithin_window i s.good (fun _ _ hy => s.bound _ ⟨trivial, hy⟩)
    h.afloat.zpos (ce2_line i.width) σ hx

variable {z : 𝓡 × AsymptoticVector3}

lemma slide_z (hz : z ∈ aboard v) :
    dirDerivWithin univ (asymptoticUnitVec 2)
      (MovingDomain.freeze (slide v o w σ) z.1) z.2 ∈ window (v.R ^ 3) 1 := by
  have r := (h.slip_reg hw σ).regAt (h.afloat.seaMove.nhds hz)
  change dirDerivWithin _ _ (fun x => x + MovingDomain.freeze (sectionAt (slip v o w) σ) z.1 x) _ ∈ _
  rw [RegularAt.id.cdr.dirDerivWithin_add r.freeze.cdr, dirDerivWithin_id_univ]
  have m := h.slip_z hw σ hz.1 hz.2
  apply window_add
  · have p : 0 ≤ v.R ^ 3 := by trop [h.afloat.pos]
    simpa [window_iff, asymptoticUnitVec] using p
  · refine window_mono ?_ ?_ m <;> trop [h.afloat.slim, h.afloat.zpos, h.afloat.deep]

lemma z_dot (hz : z ∈ aboard v) :
    ‖MovingDomain.dot (dirDerivWithin univ (0, asymptoticUnitVec 2) (sectionAt (slip v o w) σ)) z‖ ≤
      rate 493 * v.R ^ 2 := by
  let f := sectionAt (slip v o w) σ
  let d := today v o (history v o) z.1
  let g := MovingDomain.freeze (slide v o w σ) z.1
  have s {x} (hx : x ∈ aboard v) := (h.slip_reg hw σ).regAt (h.afloat.seaMove.nhds hx)
  have l : Loaded b d := h.load hz.1
  have m : g z.2 ∈ workspace := (h.slide_map hw σ hz).2
  have rg : RegularAt g z.2 := (h.slide_at hw σ hz).freeze
  have u := (l.helm_tame σ).reg.regAt (l.sea.nhds m)
  have e : MovingDomain.freeze (MovingDomain.dot f) z.1 =ᶠ[nhds z.2] fun x => d.helm σ (g x) := by
    filter_upwards [l.sea.nhds hz.2] with x hx
    have p := (s (show (z.1, x) ∈ aboard v from ⟨hz.1, hx⟩)).hasDerivAt_dot
    have q := (h.slip_manifest hw).ode hz.1 (show (σ, x) ∈ stage I from ⟨trivial, hx⟩)
    have a := p.unique q
    exact a
  unfold MovingDomain.dot
  rw [(s hz).dirDerivWithin_comm, ← MovingDomain.dirDerivWithin_freeze ((s hz).cd _)]
  change ‖dirDerivWithin _ _ (MovingDomain.freeze (MovingDomain.dot f) z.1) _‖ ≤ _
  rw [MovingDomain.dirDerivWithin_congr e, u.cdr.dirDerivWithin_after rg.cdr]
  exact l.helm_z σ m (h.slide_z hw σ hz)

lemma slope (he : v.Z = exitRate) (hs : Slope w) (t) (ht : t ∈ v.leg.J) :
    Slope (slice (slip v o w) t) := by
  intro σ x hx
  let f := sectionAt (slip v o w) σ
  let g := dirDerivWithin univ (0, asymptoticUnitVec 2) f
  change ‖dirDerivWithin univ (asymptoticUnitVec 2) (MovingDomain.freeze f t) x‖ ≤ _
  rcases le_total (Real.exp (0.3675 * Cadence.delta)) v.R with deep | shallow
  · have m := h.slip_z hw σ ht hx
    rw [norm_asymptoticVector3]
    trop [m.1, m.2, he, deep]
  have op := h.afloat.seaMove.op.isOpen
  have r : RegularOn f (aboard v) := h.slip_reg hw σ
  have rg : RegularOn g (aboard v) := r.cds_univ op [_]
  have a := h.afloat.time
  have e {s} (m : s ∈ v.leg.J) : dirDerivWithin univ (asymptoticUnitVec 2)
    (MovingDomain.freeze f s) x = g (s, x) :=
    MovingDomain.dirDerivWithin_freeze (p := (s, x)) (r.regAt (op.mem_nhds ⟨m, hx⟩)) _
  have sub := TimeStar.prod a.ord a.start workspace
    (show (t, x) ∈ aboard v from ⟨ht, hx⟩)
  rw [e ht]
  apply um_pass (y := g (v.leg.a, x))
  · rw [← MovingDomain.timeFTC op rg sub]
    apply (norm_intervalIntegral_le
      ((rg.timeDot op).ni.comp (NearlyInternalOn.id.prod (.const x)) (fun _ m => sub _ m))
      (fun _ m => h.z_dot hw σ (sub _ m))).trans
    trop [a.dist a.start ht, shallow, h.afloat.pos]
  · have e₀ : MovingDomain.freeze f v.leg.a =ᶠ[nhds x] Function.curry w σ :=
      mem_of_superset (work_open.isOpen.mem_nhds hx)
        fun _ m => (h.slip_manifest hw).launch ⟨trivial, m⟩
    rw [← e a.start, MovingDomain.dirDerivWithin_congr e₀]
    exact hs σ x hx

end Ready

/-!
## The Euler receipts

* A motion tracking the incident and induced velocities, and hitting
  the sources, gives the right vorticity and satisfies the
  self-generation law.
* The momentum equation gives the acceleration law, first in the
  reference chart. On the source zone this transfers through the
  slipping change of label. Off it we have local irrotationality anyway.
-/

open MovingDomain.Move
variable [HarmCol]

/-! ## Frozen -/

namespace Ballast

/-- Matching a slice. -/
structure Match (b : Banner I J) (d : Call I) (σ : Yaw I)
    (Y U : AsymptoticVector3 → AsymptoticVector3) :
    Prop extends Loaded b d where
  place : MovingDomain.Place workspace Y
  image : Y '' sparkCore = d.S '' sparkCore
  run : EqOn U (fun x => VJet.ceval (d.v.c d.t) (Y x) + d.u σ (Y x)) workspace
  reg : RegularOn U workspace

omit [Encore] [GridOK] [Optics] [NearlyInternal.ColKernelTheory] [HarmCol] in
lemma Loaded.inverse_src {d} (h : Loaded b d) (σ) {x} (hx : x ∈ workspace) :
    (d.F x)⁻¹ *ᵥ d.src σ x = ccurl univ (d.N σ) x :=
  inv_mulVec _ (h.sea.det _ hx).isUnit _

namespace Match

variable {d : Call I} {σ Y U} (h : Match b d σ Y U) {x : AsymptoticVector3}
include h

lemma rates (hx : x ∈ workspace) :
    MovingDomain.divAt Y U x = 0 ∧ MovingDomain.curlAt Y U x =
      MovingDomain.put workspace d.S (d.src σ) (Y x) := by
  have r := h.place.regAt hx
  have c := (VJet.cjet_ceval (d.v.c d.t) (Y x)).reg
  have f := h.field σ
  have u := f.reg.atPoint (x := Y x)
  have e := h.run.eventuallyEq_of_mem (h.place.nhds hx)
  rw [MovingDomain.divAt_congr .rfl e, MovingDomain.curlAt_congr .rfl e,
    MovingDomain.divAt_add (c.comp r) (u.comp r), MovingDomain.curlAt_add (c.comp r) (u.comp r)]
  erw [h.place.divAt_comp hx c, h.place.divAt_comp hx u,
    h.place.curlAt_comp hx c, h.place.curlAt_comp hx u,
    VJet.cdiv_ceval, VJet.ccurl_ceval, f.div, f.curl]
  simp

omit [Optics] [NearlyInternal.ColKernelTheory] [HarmCol] in
lemma support : MovingDomain.Inside univ (Y '' sparkCore)
    (MovingDomain.put workspace d.S (d.src σ)) := by
  rw [h.image]
  exact h.sea.inside_put (h.src_inside σ)

lemma velocity :
    MovingDomain.Velocity workspace sparkCore Y U (VJet.ceval (d.v.c d.t) ∘ Y) where
  place := h.place
  reg := h.reg
  inset := spark_inset
  div _ hx := (h.rates hx).1
  inside := by
    intro x hx n
    rw [(h.rates hx).2] at n
    obtain ⟨y, hy, e⟩ := h.support trivial n
    exact (h.place.inj (spark_work hy) hx e) ▸ hy
  velo x hx := by
    have a : MovingDomain.put workspace Y (MovingDomain.curlAt Y U) =
      MovingDomain.put workspace d.S (d.src σ) :=
      h.place.put_unique (fun _ m => (h.rates m).2.symm)
        (fun _ n => h.support.eq_zero trivial (fun m => n (image_mono spark_work m)))
    rw [MovingDomain.glowAt, a]
    exact h.run hx

lemma launch (e : EqOn Y d.S workspace) (n : EqOn d.m 0 (stage I)) :
    MovingDomain.Launch workspace Y U (SupplementaryPaths.dz (d.o.p σ)) := by
  have a : EqOn (SupplementaryPaths.dz (d.o.p σ)) (d.N σ) workspace := by
    intro x hx
    rw [d.N_apply σ hx]
    change _ = _ + d.m (σ, x)
    rw [n (show (σ, x) ∈ stage I from ⟨trivial, hx⟩), Pi.zero_apply, add_zero]
    rfl
  refine ⟨h.place, h.reg, (h.n_regular σ).onSet.congr a, fun x hx => ?_⟩
  have m := h.place.nhds hx
  rw [ccurl_congr (a.eventuallyEq_of_mem m), h.place.curl_pull (h.reg.regAt m) hx,
    (h.rates hx).2, e hx, h.sea.put_apply hx, jacobianWithin_congr (e.eventuallyEq_of_mem m)]
  exact h.inverse_src σ hx

end Match

omit [HarmCol] in
lemma Loaded.deck_curl {d} (h : Loaded b d) (σ) {x} (hx : x ∈ workspace) :
    MovingDomain.curlAt d.S (d.onDeck σ) x = d.src σ x := by
  rw [Call.onDeck, h.sea.curlAt_comp hx (h.field σ).reg.atPoint, (h.field σ).curl,
    h.sea.put_apply hx]

abbrev page (v : Voyage) (o : Order I) (t) := today v o (history v o) t

def impulse (v : Voyage) (o : Order I) (σ : Yaw I) : Path :=
  fun z => (page v o z.1).N σ z.2

end Ballast

/-! ## Reference acceleration -/

variable {o : Order I}

namespace Ready

variable (h : Ready b v o) (σ : Yaw I)
include h

omit [HarmCol] in
lemma wind_aboard : RegularOn (aboardWind v o σ) (aboard v) :=
  (h.wind_reg σ).comp h.afloat.seaMove.reg_along (fun _ hx => ⟨hx.1, trivial⟩)

omit [HarmCol] in
lemma wind_curl {z} (hz : z ∈ aboard v) :
    MovingDomain.curlY v.S (aboardWind v o σ) z = (page v o z.1).src σ z.2 :=
  have a := (h.load hz.1).deck_curl σ hz.2
  a

lemma accel (ha : o.a = 1) :
    EqOn (MovingDomain.curlY v.S (drivenAccel v.S (aboardWind v o σ))) 0 (aboard v) := by
  have m := h.afloat.seaMove
  have n : RegularOn (impulse v o σ) (aboard v) :=
    h.staged.survey.n.comp
      ((RegularOn.id.fst.prod (.const σ)).prod RegularOn.id.snd)
      (fun _ hx => ⟨⟨hx.1, trivial⟩, hx.2⟩)
  have e : EqOn (MovingDomain.curlY v.S (MovingDomain.dot v.S)) 0 (aboard v) :=
    fun _ hx => h.afloat.pane.nocurl AddressOK.region _ ⟨hx.1, work_disk hx.2⟩
  refine m.accel_of_impulse (h.wind_aboard σ) e n ?_ ?_
  · intro z hz
    rw [m.swirl_eq ((h.wind_aboard σ).regAt (m.nhds hz)) hz, h.wind_curl σ hz]
    exact ((h.load hz.1).inverse_src σ hz.2).symm
  intro z hz
  rw [MovingDomain.oneForm, h.wind_curl σ hz]
  have q := (h.push_manifest.ode hz.1 (show (σ, z.2) ∈ stage I from ⟨trivial, hz.2⟩)).const_add
    (StressInverse.vertical (o.p σ) z.2)
  rw [push, ha, one_smul] at q
  have e := (n.regAt (m.nhds hz)).hasDerivAt_dot.unique (q.congr_of_eventuallyEq
    (Eventually.of_forall fun t => (page v o t).N_apply σ hz.2))
  exact e

end Ready

/-! ## Actual trajectory -/

structure Arrival (b : Banner I J) (v : Voyage) (o : Order I)
    (w : State I) (σ : Yaw I) (Y : Path) : Prop extends Ready b v o where
  feedback_one : o.a = 1
  stow : Stowed b v.Z v.R w
  move : MovingDomain.Move (aboard v) Y
  run : ∀ x ∈ workspace, ∀ t ∈ v.leg.J,
    HasDerivAt (fun s => Y (s, x)) (current v o σ t (Y (t, x))) t
  agree : EqOn Y (v.S ∘ MovingDomain.along (slide v o w σ)) (v.leg.J ×ˢ sparkCore)

namespace Arrival

variable {w σ Y} (h : Arrival b v o w σ Y) {t : 𝓡}
include h

omit [HarmCol] in
lemma shift (ht : t ∈ v.leg.J) :
    BijOn (MovingDomain.freeze (slide v o w σ) t) workspace workspace ∧
    BijOn (MovingDomain.freeze (slide v o w σ) t) sparkCore sparkCore :=
  Helm.slip h.named h.afloat.toPrices ((h.slip_manifest h.stow).spent ht) σ

omit [HarmCol] in
lemma slice_match (ht : t ∈ v.leg.J) :
    Match b (page v o t) σ (MovingDomain.freeze Y t)
      (MovingDomain.freeze (MovingDomain.dot Y) t) where
  toLoaded := h.load ht
  place := by simpa [aboard, MovingDomain.fibre_prod_of_mem ht] using h.move.place t
  image := by
    have e : EqOn (MovingDomain.freeze Y t)
        ((page v o t).S ∘ MovingDomain.freeze (slide v o w σ) t) sparkCore :=
      fun x hx => h.agree (x := (t, x)) ⟨ht, hx⟩
    rw [e.image_eq, image_comp, (h.shift ht).2.image_eq]
  run := by
    intro x hx
    have r := h.move.regAt (show (t, x) ∈ aboard v from ⟨ht, hx⟩)
    have e := r.hasDerivAt_dot.unique (h.run x hx t ht)
    rw [current, deviation, h.feedback_one, one_smul] at e
    exact e
  reg := by simpa [aboard, MovingDomain.fibre_prod_of_mem ht] using h.move.reg_dot.freeze t

lemma current :
    MovingDomain.Current (aboard v) (v.leg.J ×ˢ sparkCore) Y (MovingDomain.dot Y)
      (SupplementaryPaths.recv (fun t => VJet.ceval (v.c t)) Y) := by
  apply Current.of_velocity_on h.move.op h.move.reg h.move.reg_dot
    (prod_mono .rfl spark_work)
  rintro t ⟨x, m⟩
  have ht : t ∈ v.leg.J := m.1
  rw [aboard, MovingDomain.fibre_prod_of_mem ht, MovingDomain.fibre_prod_of_mem ht]
  exact (h.slice_match ht).velocity

lemma spark :
    EqOn (MovingDomain.curlY Y (MovingDomain.dot Y)) (sectionAt (sparks v o w) σ) (aboard v) := by
  rintro ⟨t, x⟩ hx
  let d := page v o t
  let y := slide v o w σ (t, x)
  have s := h.shift hx.1
  have m : y ∈ workspace := s.1.mapsTo hx.2
  have l : Match b d σ (MovingDomain.freeze Y t)
    (MovingDomain.freeze (MovingDomain.dot Y) t) := h.slice_match hx.1
  change _ = d.src σ y
  by_cases a : x ∈ sparkCore
  · have e : MovingDomain.freeze Y t x = d.S y := h.agree (x := (t, x)) ⟨hx.1, a⟩
    have r := (l.rates hx.2).2
    rw [e, l.sea.put_apply m] at r
    exact r
  · have n : y ∉ sparkCore := by
      intro hy
      obtain ⟨z, hz, ez⟩ := s.2.surjOn hy
      have e : z = x := s.1.injOn (spark_work hz) hx.2 ez
      exact a (e ▸ hz)
    rw [h.current.inside.eq_zero hx (fun g => a g.2), (l.src_inside σ).eq_zero m n]

lemma acceleration {z} (hz : z ∈ aboard v) :
    MovingDomain.curlY Y (MovingDomain.dot (MovingDomain.dot Y)) z = 0 := by
  by_cases k : z.2 ∈ sparkCore
  · have m := h.slide_map h.stow σ hz
    have e := h.agree.eventuallyEq_of_mem ((h.afloat.time.op.isOpen.prod spark_open).mem_nhds
      (show z ∈ v.leg.J ×ˢ sparkCore from ⟨hz.1, k⟩))
    rw [h.afloat.seaMove.via_slip (h.wind_aboard σ) (h.slide_at h.stow σ hz)
      m e (h.move.det z hz) _]
    exact h.accel σ h.feedback_one m
    exact mem_of_superset (h.move.nhds hz) fun _ g => h.dot_slide h.stow σ g
  · apply h.move.curl_accel_zero_local hz
    filter_upwards [h.move.nhds hz,
      (closed_spark.isOpen_compl.preimage continuous_snd).mem_nhds k] with x hx n
    exact h.current.inside.eq_zero hx (fun g => n g.2)

lemma euler : MovingDomain.Euler (aboard v) (v.leg.J ×ˢ sparkCore) Y
    (SupplementaryPaths.recv (fun t => VJet.ceval (v.c t)) Y) 0 :=
  { h.current with
    reg_force := RegularOn.const _
    eqn := fun _ hz => (h.acceleration hz).trans (MovingDomain.curlY_const 0).symm }

lemma launch (n : o.m = 0) (e : EqOn (slice Y v.leg.a) (slice v.S v.leg.a) workspace) :
    MovingDomain.Launch workspace (slice Y v.leg.a)
      (slice (MovingDomain.dot Y) v.leg.a) (SupplementaryPaths.dz (o.p σ)) :=
  (h.slice_match h.afloat.time.start).launch e (n ▸ h.push_manifest.launch)

end Arrival
end PressureFeedback.Sloop

end

end OAI.MathematicalPhysics.NavierStokes
