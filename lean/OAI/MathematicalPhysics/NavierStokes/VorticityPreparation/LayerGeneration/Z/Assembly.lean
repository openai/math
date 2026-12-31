module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Z.Roadmap
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Summit
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Statement
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.LayoutProof
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.ScreenProof
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Area.Read
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Area.Trace
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.RibbonConstruction
import OAI.Analysis.Fourier.RectangularTorus.Lattice
import OAI.Analysis.IncompressibleFlow.Vorticity.Statements
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Edges.Ghost
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PlateProof

/-!
# Assembling the Zenith theorem

Order of choices:

* Order k, geometry, port
* Draw prescribed path with flexible bend; complete layout
* Carrier palette; static encoder; purification instructions
* Derive design
* Scan and deep alternative
* Physical trial through purification
* Wind to deep comparison.

Each component holds at sufficiently rich bank funding.

The proof at the end is the main story; helpers prepare
the choices and finish the late propagation.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LayerGeneration.Z

open Set Filter VortexLayer Phys
open scoped ContDiff Topology FastVector

/-! ## Preparations up to the release, and reading the hits -/

section Ready

open Purify Purify.Executive

lemma pitch {p : TierBudgets} {port : Port} (hp : port.OK p) : PitchOK p port.h := by
  constructor
  · payfund [hp.cell.2]
  · payfund [hp.cell.1, hp.cell.2]

/-- Draw Purify motions at the layout's port scale, then complete layout. -/
theorem drawing [KernelTheory] :
    ∀ᶠ p in funded, ∀ n : Needle, n.p = p → n.Valid →
      ∃ (d : Rigging) (r : Ripple) (z : Setting d.p), d.n = n ∧ d.OK ∧ r.OK d ∧
        z.h = d.h ∧ LegalPath z ∧ Drawing z (hatch d.port) d.n.booth d.pur := by
  filter_upwards [layout, screenRipple, GlassAPI.plates] with p lay wave plates
  rintro n rfl hn
  obtain ⟨it, hi, finish⟩ := lay n rfl hn.toOK hn.aperture hn.upper
  obtain ⟨z, hz, legal, bend⟩ := hn.optical plates (pitch hi)
  have hs : it.δ ∈ Icc (n.p.tierBudget 30500)⁻¹ (n.p.tierBudget 30500) := by
    constructor <;> payfund [hi.size.1, hi.size.2]
  obtain ⟨F, drawn⟩ := bend _ _ hs hi.move hi.bound hi.supp
  obtain ⟨d, rfl, rfl, rfl, hd, w, hw⟩ := finish F drawn.event
  obtain ⟨r, hr⟩ := wave d rfl hd w hw
  exact ⟨d, r, z, rfl, hd, hr, hz, legal, drawn⟩

/-- Signals at the sites, as a function of targets. -/
def design (d : Rigging) (r : Ripple) (K : Set R3) (g : Area.Scheme)
    (pre : Code) : Design where
  enabled
    | .data => enabledData d.p d.port K
    | .spectator => r.enabled
  sample
    | .data, f => dataSample d.p d.port (pre (g.req f))
    | .spectator, _ => r.sample

lemma programs {d : Rigging} {r : Ripple} {Λ : Carriers} {g : Area.Scheme}
    {k : ℕ} {K : Set R3} {pre : Code}
    (hr : r.OK d) (hg : g.Good d k Λ r K) (hw : CanWrite d.p d.port K Λ.base pre) :
    (design d r K g pre).Programs d.p d.plan Λ k where
  sub := by
    rintro (_|_)
    · exact inter_subset_left
    · exact hr.samples.sub
  affine := by
    rintro (_|_)
    · exact ⟨(dataSample d.p d.port).toAffineMap.comp (pre.comp g.req.toAffineMap),
        fun _ _ => rfl⟩
    · exact ⟨AffineMap.const _ _ r.sample, fun _ _ => rfl⟩
  fixed _ _ := rfl
  bound := by
    rintro (_|_) f hf x hx
    · exact hw _ (hg.request f hf) x
    · exact hr.samples.bound x hx

end Ready

/-! ## Reading the deep Euler output -/

section Deep

variable {d : Rigging} {k : ℕ} {q : Plane} {e : Rival} {s : Scan} {t : ℝ}

lemma off {x} (hx : x ∉ d.plan.body t) :
    d.tfire t x ≤ 0.995 := by
  unfold Rigging.tfire Rigging.fire Chart.push
  split
  · next h =>
      by_contra! big
      exact hx ⟨_, le_trans (by norm_num) big.le, h.choose_spec⟩
  · norm_num

lemma longitude (hd : d.OK) (he : e.Good q d s k) (ht : t ∈ d.plan.deep)
    {x} (hx : x ∈ d.plan.body t) :
    JetBoundAt 1 1 1 (e.deep.ℓ t) x 1 ∧ ‖e.deep.ℓ t x‖ ≤ (d.R t ^ 3)⁻¹ := by
  have h0 := (access_euler d.p k).turns.1
  have lon := he.works.lon.reg _ h0
  have per : IsPer d.plan.L (e.deep.ℓ t) := lon.per _ ht
  obtain ⟨y, hot, _, i, rfl⟩ := hx
  have lit : y ∈ d.litT := le_trans (show (0.1:ℝ) ≤ 0.99 by norm_num) hot
  let z := d.plan.T.F t y
  have rd := he.works.reads t ht _ h0
  have small : ‖e.deep.ℓ t z‖ ≤ d.R t ^ (-3.2:ℝ) := rd.small y lit
  have grad : ‖fderiv ℝ (e.deep.ℓ t) z‖ ≤ d.R t ^ (-2.2:ℝ) := rd.grad y lit
  have move : Function.Periodic (e.deep.ℓ t) (perShift d.plan.L i) := fun _ => per.perShift _ i
  refine ⟨⟨?_, ?_⟩, by rw [move]; exact small.trans (by payfund [hd.r_deep ht])⟩
  · exact (lon.smooth ⟨ht, trivial⟩).of_le
      (by exact_mod_cast show 1 ≤ crudeOrder k by unfold crudeOrder; omega)
  · rw [jetNorm_one, move, ← fderiv_comp_add_right, funext move, max_eq_right zero_le_one, one_mul]
    exact (add_le_add small grad).trans (by payfund [hd.r_deep ht])

lemma selfEq {α β : Type} {f : α → β} {s : Set α} : EqOn f f s := eqOn_refl _ _

/-- Repackage rival properties in terms of actual curls and launches.
Only the required crude impulse bound still needs the sharp jets. -/
lemma deep_good (hd : d.OK) {Λ} (he : e.Good q d s k)
    (sharp : Sharp d k 0 e.plot d.plan.deep (fun _ => allowance d.p))
    (delivered : Delivered d Λ s q) (reg : Reg.Rules d k) :
    e.deep.Good d.p d.plan Λ k s := by
  have velocity : EqOn (e.deep.v d.plan s) (e.v 0) d.plan.deep := by
    intro t ht
    rw [he.velocity, pt_zero]
    funext x
    unfold Deep.v induced
    rw [(deep_eq he ht).1]; rfl
  have h0 := (access_euler d.p k).turns.1
  have init : e.deep.m d.plan.s = q.m :=
    (he.initial 0).trans (by simp [Plane.atParam])
  exact {
    m_reg := (he.flows.impulse.reg 0 h0).of_le
      (by exact_mod_cast show k+3 ≤ crudeOrder k by unfold crudeOrder; omega)
    m_imp := (he.flows.eqn_m _ h0).congr (by rw [he.viscosity]; exact selfEq) velocity selfEq selfEq
    launch := by rw [init]; exact delivered.base
    π_reg := he.reg
    π_imp := he.eqn.congr selfEq velocity (by
      intro t ht
      funext x
      dsimp only [Deep.dv, induced]
      rw [(deep_eq he ht).1, (deep_eq he ht).2]
      rfl) selfEq
    start := by
      rw [show e.deep.π d.plan.s = q.δ from he.start]
      exact delivered.tangent
    support t ht x hx := by
      have a := he.support 0 (by simp) t ht x (off hx)
      exact ⟨a.1, a.2.1⟩
    size t ht x := by
      rw [(deep_eq he ht).1]
      exact (he.prices t ht x).vortex.trans (show _ ≤ d.R t ^ _ by payfund [hd.r_deep ht])
    m_crude _ ht := (reg.crude he ht (sharp.reg _ ht)).1
    π_crude _ ht := (reg.crude he ht (sharp.reg _ ht)).2
    passenger := {
      impulse _ _ ha imp :=
        he.passenger.impulse _ _ ha (imp.congr selfEq velocity.symm selfEq selfEq)
      vort _ _ ha vo := he.passenger.vort _ _ ha (vo.congr selfEq velocity.symm selfEq selfEq) }
    ℓ_reg := (he.works.lon.reg _ h0).of_le
      (by exact_mod_cast show 2 ≤ crudeOrder k by unfold crudeOrder; omega)
    ℓ_small _ ht _ hx := (longitude hd he ht hx).1
    ℓ_box _ ht _ hx := (longitude hd he ht hx).2
    ℓ_start := he.lon_start 0
    ℓ_transport := by
      obtain ⟨b, pass, eq⟩ := he.lon_eq
      refine ⟨b, pass.congr selfEq velocity selfEq selfEq, fun t ht x hx => ?_⟩
      rw [velocity ht]
      exact eq t ht x (le_trans (show (0.1:ℝ) ≤ 0.99 by norm_num) hx)
  }

end Deep

/-!
## Late spectra

The fast and cooling legs have paid for spectral starts.
Here we march through the rest of the unwinding (late viscous),
and likewise on the Euler leg.

At the final handoff we use less cap than at the starts. This
cap also permits reading the true tangent instead of the secant,
by the physical crude bound on two variations.
-/

section Spectra

open Z.Part

/-- Spectrum and jet in physical depth, in graph labels. -/
structure LastSpectrum (d : Rigging) (k : ℕ) (t : ℝ)
    {silent Λ} (fees : Fees d.p Λ silent) (a : R3 → GS) (x : R3) : Prop where
  band : Ribbon fees.endpt (Reg.order k) (depth d t) a x (d.p.tierBudget 178000)
  jet : DJetAt (Reg.order k) (depth d t) a x (d.p.tierBudget 178000)

/-- Both endpoint handoff and deep bounds. -/
structure LateControl (d : Rigging) (k : ℕ) (Λ : Carriers) (u : ℝ) (g : Plot)
    (I : Set ℝ) (z : ℝ → ℝ) : Prop where
  sharp : Sharp d k u g I z
  bands {silent} (fees : Fees d.p Λ silent) : Reg.Bands d k g u fees

lemma late_control {d : Rigging} {k : ℕ} {Λ : Carriers} {l : Leg} {c u s f g}
    (hd : d.OK) (h : Play d k .T l c u s f g)
    (starts : Starts d k Λ s u g l.a (l.vertical d c.vis l.a))
    (price : l.M = d.p.tierBudget 177000) (march : March d k (level 3 k))
    (budget : ((Reg.order k).factorial : ℝ) ≤ d.p.tierBudget 0)
    (free : Fees d.p Λ false) (last : d.f ∈ l.I) :
    LateControl d k Λ u g l.I (l.vertical d c.vis) := by
  have slice {t} (ht : t ∈ l.I) {silent} (fees : Fees d.p Λ silent) {x}
      (hx : x ∈ T.trail d silent 0.73 1000) :
      (∀ i : Eye, DJetAt (level 3 k) (l.vertical d c.vis t)
        (i.state d.p g u t) x (d.p.tierBudget 178000)) ∧
      LastSpectrum d k t fees (g.gs u t) x ∧
      LastSpectrum d k t fees (dParam g.gs u t) x := by
    -- Propagate from entrance.
    have ini : box x (T.width d) 12 ⊆ T.trail d silent 0.69 3600 :=
      T.trail_box hd hx (by norm_num)
    have march := march h x (T.sub (by norm_num) hx.1)
      _ _ fees.late_reg (by rw [fees.late_cap]; constructor <;> payfund []) fees.to_endpt
      (by rw [fees.late_cap, fees.endpt_cap]; payfund []) (by
        rw [show 2*level 3 k = level 6 k by unfold level; ring]
        intro j y hy
        exact (starts.paid _ fees j _ (ini hy).1 (ini hy).2).mono (by payfund [price]))
    refine ⟨fun i => (march i t ht).2.weaken (by payfund [price]), ?_⟩
    -- At physical depth, reading Euler more cheaply.
    have dep : |depth d t| ≤ l.vertical d c.vis t := by
      unfold Leg.vertical
      split <;> payfund [h.ok.receipt hd ht]
    constructor
    · obtain ⟨band, jet⟩ := march (.side false) t ht
      exact ⟨(band.resize dep).mono (by payfund [price]),
        (jet.resize dep).weaken (by payfund [price])⟩

    -- Actual tangent at this depth; endpoint spectral cap allows error.
    obtain ⟨band, jet⟩ := march .sec t ht
    let err := Eye.sec.state d.p g u t - dParam g.gs u t
    have J : DJetOn (Reg.order k) (depth d t) err (T.lit d) (d.p.bond 144500)⁻¹ :=
      .of_jet ((h.access.error (h.works.gs _ ht)).order (by unfold Reg.order crudeOrder; omega))
        (by payfund [h.ok.receipt hd ht])
    have B : Ribbon fees.endpt (Reg.order k) (depth d t) err x 1 := by
      refine Ribbon.tiny (by payfund [h.ok.receipt hd ht]) (fun X hX => J _ ?_) ?_
      · exact T.shift hd hx.1 (by norm_num) (disc_box _ hX)
      · rw [fees.endpt_cap, Real.exp_neg, ← TierBudgets.bond_eq]; payfund [budget]
    rw [show dParam g.gs u t = Eye.sec.state d.p g u t - err by simp [err]]
    exact ⟨((band.resize dep).sub B).mono (by payfund [price]),
      ((jet.resize dep).sub (J _ (T.sub (by norm_num) hx.1))).weaken (by payfund [price])⟩

  have warm {x} (hx : x ∈ Reg.warm d) : x ∈ T.hearth d 0.73 :=
    T.sub (show 0.73 ≤ 0.80 by norm_num) hx
  have bounds t (ht : t ∈ l.I) : Reg.Bounds d k g u t :=
    ⟨fun _ hx => (slice ht free ⟨warm hx, nofun⟩).2.1.jet,
     fun _ hx => (slice ht free ⟨warm hx, nofun⟩).2.2.jet⟩
  exact ⟨⟨bounds, fun t ht i x hx => (slice ht free ⟨hx, nofun⟩).1 i⟩,
    fun fees => ⟨bounds _ last,
      fun _ hx near => (slice last fees ⟨warm hx, near⟩).2.1.band,
      fun _ hx near => (slice last fees ⟨warm hx, near⟩).2.2.band⟩⟩

end Spectra

/-! ## Assembly -/

open Purify

public theorem zenithTheory [KernelTheory]
    [ExecAPI] [Phys.Theory] [GatherTheory] [CheckpointTheory]
    [EulerPlateTheory] [MarchTheory] [Reg.Theory] [ComparisonTheory] :
    ZenithTheory where
  reaches k := by
    filter_upwards [drawing, Area.program k, ExecAPI.runs, Theory.law k,
      GatherTheory.gather k, Area.imprint k, CheckpointTheory.recover k,
      EulerPlateTheory.prepare k, Reg.Theory.rules k, ComparisonTheory.compare k,
      MarchTheory.march k (level 3 k) (by unfold level; omega) (by unfold level crudeOrder; omega),
      pennies (Reg.order k).factorial] with
      p draw static run law gather imprint recover plane reg compare march budget

    -- Draw; choose area program, purifier code and thus design. Take the actual scan.
    constructor
    rintro n rfl hn
    obtain ⟨d, r, z, rfl, hd, hr, hz, hz', drawn⟩ := draw n rfl hn
    refine ⟨_, _, hd.relates, hd.plan, ?_⟩
    intro Λ hΛ
    obtain ⟨K, canvas, dock, build⟩ := static d rfl hd
    obtain ⟨g, hg⟩ := build r hr Λ hΛ
    obtain ⟨pre, hw, works⟩ := run _ _ _ z hz hz' hd.port canvas (listOK hΛ)
    refine ⟨_, programs hr hg hw, ?_⟩
    intro s s' ε hs echo

    -- Physical tape and purification. Holomorphic transfer to increments.
    have lic : License d r K z Λ k (design d r K g pre) s :=
      ⟨dock, hz, hz', hr, rfl, rfl, fun _ => rfl, hs⟩
    obtain ⟨x, hx⟩ := law.viscous rfl hd lic
    obtain ⟨released, sharp⟩ := works x.party _ _ (fun u => g.req (s.pt u).f)
      hd.aperture drawn hx.ready
      (fun u => hg.request _ (hs u u.property).target) (fun u => hx.loaded u _ rfl)
    let v := x.tape
    have verdict : Verdict d.p d.port Λ.base (g.req s.base.f) (g.req s.tan.f) (v.dock d) := by
      refine Edges.ghost (K := K) hd.port (hx.ghost released) ?_
      intro u hu
      have hu' : |u| ≤ 1 := hu.trans (by norm_num)
      rw [Function.comp_apply, Phys.param, dite_eq_left hu', ← map_smul, ← map_add]
      exact ⟨hg.request _ (hs _ hu').target, sharp ⟨u, hu'⟩⟩

    -- Early propagation, imprint and recovery at checkpoint.
    have early : v.Early d s k (r.u d) := hx.early released
    have check (u : ℝ) (hu : |u| ≤ 0.80) :
        Checkpoint d k Λ v u ∧ Area.Trace d Λ g s u v := by
      obtain ⟨span, scales⟩ := gather d rfl hd hΛ hs early hu verdict
      exact ⟨scales, imprint rfl hd hΛ hr hg hs early hu span verdict⟩
    obtain ⟨paid, starts⟩ := recover d rfl hd hΛ hs hg early check

    -- Thus reset and continue on the original physical tape.
    have reg := reg d rfl hd
    have hv : v.Late d s k := hx.late released (reg.reset early paid)

    -- The deep Euler comparison and its alternative inputs.
    obtain ⟨q, hq, delivered, starts'⟩ := plane d rfl hd hΛ echo.input
    obtain ⟨e, he⟩ := law.euler rfl hd hq echo.input
    have e0 := starts' e he

    -- Late propagation on both.
    have march := @march d rfl hd
    obtain ⟨free⟩ := Ribbon.fees hΛ false
    have visc u (hu : |u| ≤ 0.7) : LateControl d k Λ u v.slowT (lateLeg d).I (depth d) :=
      late_control hd (playLate hd hs hv hu) (starts u (hu.trans (by norm_num)))
        rfl march budget free ⟨hd.bf, le_rfl⟩
    have deep : LateControl d k Λ 0 e.plot d.plan.deep (fun _ => allowance d.p) :=
      late_control hd (playEuler hd echo.input he) e0 rfl march budget free ⟨hd.sf, le_rfl⟩

    -- Through comparison; register endpoint and return exhibit.
    have h0 : |(0:ℝ)| ≤ 0.7 := by norm_num
    let meet : Meet d k v e s s' ε :=
      ⟨_, _, _, hd, hΛ, hs, echo, hv, he,
        (starts 0 (by norm_num)).cold, e0.cold, (visc _ h0).sharp, deep.sharp⟩
    obtain ⟨close, c₁, c₂⟩ := compare d rfl hd meet
    obtain ⟨ledger, good⟩ := reg.finish hv he (Λ := Λ) (by
      intro silent
      obtain ⟨f⟩ := Ribbon.fees hΛ silent
      exact ⟨f, fun u hu => (visc u hu).bands f, deep.bands f⟩) ⟨echo.min, echo.max⟩ close
    exact ⟨⟨_, _, ledger⟩, hv.visc, deep_good hd he deep.sharp delivered reg,
      good, hv.early, hv.early_tangent, c₁, c₂⟩

end VorticityPreparation.LayerGeneration.Z

end

end OAI.MathematicalPhysics.NavierStokes
