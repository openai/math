module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLowAuxDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeInstallation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Retard -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeTie -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Robust -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Stripe -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeCKExt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Barrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetsCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym

-- internal

/-!
# Auxiliary estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open Wedge ER Cyl

-- begin internal

namespace SkeinRoom
open scoped Epoch Price

open Aug Gauge Set Topology Filter
open scoped Accelerate

variable [Epoch] [Setup] {S : Spool} {x : ℋ Draft} {g : ℋ TenF}

/-- A domain in lab: the geometry and sensor localization for doing
local uniqueness (given the outflow barrier for the metric). -/
structure Bay (D : ℋ (Set (X 4))) : Prop where
  closed : Ev (IsClosed D)
  sub : Ev (D ⊆ tube 1)
  echo : Ev (Periodic (· ∈ D) Δ)
  cones : ∃ δ : ℝ, 0 < δ ∧ Ev (HCones D δ)
  patch : Ev (readPatch ⊆ interior D)

section
variable {D : ℋ (Set (X 4))} (hd : Bay D)
include hd

omit [Setup] in
theorem Bay.repair : Tail.GoodRepair K.g D :=
  .of_cones hd.closed hd.cones

theorem Bay.channels : ∃ δ : ℝ, 0 < δ ∧ Ev ((station.par .inner).Channels ⊤
    {x ∈ interior D | x 0 ∈ Ioo 0 Δ} δ) := by
  obtain ⟨δ, hδ, h⟩ := Setup.fir.seamed
  refine ⟨δ, hδ, ?_⟩
  evt [h, hd.patch] with h hp
  exact h.channels.enlarge fun _ hx ↦ ⟨hp (interior_subset hx.1), hx.2⟩

/-- Transfer the operator onto a CK-extended field.
Locally this is ordinary equality of jets; for the memory term
we need that sensor readings see only this domain. -/
theorem Bay.extend : Ev (∀ g : TenF, ∀ h : VecF, COn 2 h D →
    EqOn (deck.law.cF g (Tail.extend D h)) (deck.law.cF g h) D) := by
  evt [hd.repair.1, hd.patch, Setup.fir.ic.exact] with hr hp hf
  intro g h hh x hx
  have e := hr.eqOn h
  have hc : deck.law.ic (Tail.extend D h) = deck.law.ic h :=
    funext fun x ↦ (hf.germ_congr (x := x) (fun _ hy ↦ e (interior_subset (hp hy.1)))).self_of_nhds
  have reg := hr.con Tail.Past.univ (fun y hy ↦ hh y hy.1) x trivial
  have eq := JEq.of_closure reg (hh x hx) (by
    refine closure_mono (interior_mono (fun _ h ↦ e h)) ?_
    rw [hr.cones.lipDomain.closure_interior]
    exact subset_closure hx)
  rw [Law.cF, Law.cF, hc, Frozen.cF, Frozen.cF, e hx,
    grad4_eq_of_jets (eq.lower (by decide)).jets, hes4_eq_of_jets eq.jets]

open Wave

/-- Constraint uniqueness on the bay. CK-extend unknown and residual
to the tube, and run linear uniqueness modulo negligible. -/
theorem Bay.unique
    (barrier : Ev (∀ x ∈ frontier D, Barrier D (tensor g x) x))
    (periodic : Ev (Periodic g Δ))
    (close : JetsCv 500 (tube 1) g (flatStation.g .inner))
    {h : ℋ VecF} (hh : Ev (Periodic h Δ ∧ COn 300 h D))
    (hf : ∀ y : ℋ (X 4), Ev (y ∈ D) →
      ∀ b : ℝ, K.g.Sym 300 (deck.law.cF g h) y 1 (K.val ^ b)) :
    ∀ y : ℋ (X 4), Ev (y ∈ D) → K.Negl (h y) := by
  intro x hx
  have : cfg.Ready := Setup.ready
  have hp : flatStation.L = Δ := Ev.const_iff.mp (by
    evt [Setup.cvg.period, Setup.anchored] with hp ha
    exact hp.symm.trans ha.period)
  have hv : Ev (Retard.Constraint.Haven flatStation.L D g (flatStation.par .inner)) := by
    rw [hp]
    obtain ⟨δ, pos, co⟩ := hd.cones
    obtain ⟨d, _, ch⟩ := hd.channels
    evt [hd.closed, hd.sub, hd.echo, barrier, co, ch, Setup.cvg.par] with cl sub ed hb hc ch he
    exact ⟨cl, sub, ed, hb, ⟨_, pos, hc⟩, d, by rwa [← he]⟩
  refine Scale.Negl.congr
    (Retard.Constraint.unique K Setup.flat hv (hp.symm ▸ periodic) (close.lower (by decide))
      (h := Tail.extend D h) (f := Tail.extend D (deck.law.cF g h)) ?_ ?_ ?_ x hx)
    ?_
  · rw [hp]
    evt [hh, periodic, hd.echo, hd.repair.1, Setup.anchored] with hh pg ed hr ha
    have hz y : y + X.cons Δ 0 ∈ D ↔ y ∈ D := iff_of_eq (ed y)
    refine ⟨hr.periodic hz hh.1, hr.periodic hz (by
      have hΔ : deck.L = Δ := ha.period
      have link : LawLink univ Δ deck.law deck.law := by
        rw [← hΔ]
        exact ha.host.settings.periodic.rep_link 0 ha.host.stage.pos
      have p := (link.cF (.of_eq (funext pg)) (.of_eq (funext hh.1))).shift_eq
      exact congrFun p),
      fun y _ ↦ (hr.con Tail.Past.univ (fun y h ↦ hh.2 y h.1) y trivial).lower (by decide)⟩
  · evt [hd.extend, hh, hd.repair.1, Setup.cvg.par, Setup.cvg.period] with he hh hr heq heq'
    have e : flatStation.law .inner = station.law .inner := by
      rw [Background.law, Background.law, heq, heq']
    rw [e]
    exact (he g h (fun y hy ↦ (hh.2 y hy).of_le (by norm_num))).trans
      (hr.eqOn _).symm
  · intro y b
    refine Tail.sym_extend_past (w := fun _ ↦ _) (R := 1)
      hd.repair .refl (.all .univ) (fun _ _ _ _ ↦ .refl) ?_ ?_ y (.all trivial)
    · exact Ev.forall_imp.mpr fun z hz ↦
        ((hf z (hz.mono fun h ↦ h.1) b).uc 0 (by simp)).mono fun h ↦ h.continuousAt.continuousWithinAt
    · intro z hz
      exact (hf _ (hz.mono fun h ↦ interior_subset h.1) _).lower (by decide)
  · evt [hd.repair.1, hx] with hr hx
    exact hr.eqOn _ hx

end

/-- The lab image of a wedge is such a bay. -/
theorem harbor {a : ℝ} (ha : a ∈ levels)
    {z : ℋ (ℝ → Source.Pose cfg)} (hz : Ev (Nearby z))
    (hp : Ev (Function.Periodic z Δ)) :
    Bay (Source.chart z '' (drum a).wedge) := by
  obtain ⟨C, hC⟩ := Setup.rims.point
  let p : ℋ (Play cfg) :=
    { deck with D := (drum a).wedge, L := Δ, path := (0, fun t ↦ ((z t, 0), 0)) }
  have h : Ev (p.Valid ∧ p.Charts 1) := by
    evt [hC, hz, hp, Setup.anchored] with r hz hp anc
    have hΔ : 0 < Δ := by rw [← anc.period]; exact anc.host.stage.pos
    exact ⟨(r.drum ha).sturdy.valid rfl hΔ (r.echo _),
      (r.fits hz).valid, fun t ↦ hz.reg t trivial, hp⟩
  change Bay p.domain
  refine ⟨h.mono (fun e ↦ e.2.domain_closed e.1), h.mono (fun e ↦ e.2.domain_subset e.1),
    ?_, ⟨C⁻¹, ?_, ?_⟩, ?_⟩
  · evt [h]; intro x; apply propext
    simpa using h.2.domain_shift h.1 1 (x := x)
  · exact inv_pos.mpr (zero_lt_one.trans_le (Ev.const_iff.mp (hC.mono fun r ↦ r.one_le)))
  · evt [hC, hz] with r hz
    intro x
    obtain ⟨v, hv, h⟩ := (r.drum ha).inward z hz x
    exact ⟨v, hv, fun t ↦ h _ _ .wedge⟩
  · obtain ⟨d, hd, h⟩ := Setup.access
    evt [h, hz]
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [Metric.closedBall_mem_nhds x hd] with y hy
    exact image_mono (fun _ h ↦ h.1.1) (h a ha x hx z hz hy)

omit [Epoch] [Setup] in
theorem lev : 95 ∈ levels := by norm_num [levels]

theorem deck_bay : Bay deck.domain := by
  obtain ⟨C, hC⟩ := Setup.rims.point
  refine harbor (z := deck.pose) (by norm_num [levels]) (hC.mono fun h ↦ h.station_near) ?_
  evt [Setup.anchored] with h
  rw [← h.period]; exact h.host.solves.charts.pose_per

section
open scoped Dominance
variable (hx : S.AuxAt x)
include hx

theorem tied : Tie S x := tie hx.ok hx.aligned hx.periodic hx.small

theorem bay : Bay (x.bay 95) := harbor lev (tied hx).nearby
  (hx.periodic.mono fun h t ↦ congrArg Prod.fst (h.frame t))

/-- Outflow on the wedge via stability of guards. -/
theorem guard (pg : today% play_guard) :
    Ev ((drum 95).Guards (pullMetric x.chart (tensor x.lab)) (drum 95).wedge) := by
  suffices h : Ev (∀ y ∈ (drum 95).wedge, (drum 95).GuardsAt (rimDelta ^ 2) (hostGeo x y) y) by
    evt [h, Setup.rims.deltaPos] with h hd
    exact ⟨_, pow_pos hd _, h⟩
  obtain ⟨C, hC⟩ := Setup.rims.point
  have sub := hC.mono fun r ↦
    (r.drum_pair lev (show 100 ∈ levels by norm_num [levels]) (by norm_num)).wedge
  refine Ev.forall_imp.mpr fun y hy ↦ ?_
  apply pg _ (hC.mono fun r ↦ r.station_near) 95 (.all lev) y (hostGeo x y)
    (hy.mono fun h ↦ h.1)
    (.all (Mat.Symm.pull (unpack_swap _) _))
    ((tied hx).geo y (by evt [sub, hy]; exact sub hy)).2
  intro hs _
  refine Drum.wedge_stock (g := hostGeo x ∘ X.cons (y 0))
    (hC.mono fun h ↦ (h.drum lev).sturdy.toSound)
    hy hs ?_ ((tied hx).skew.mono fun e ↦ e _) ?_ ?_
  · change K.g.Dom (1 : ℋ ℝ) rimTail
    dominance only [Setup.rims.tailMag]
  · intro z hz _
    have zi := ((tied hx).geo (X.cons (y 0) z) (by evt [sub, hz]; exact sub hz)).1
    rw [Nat.cast_add, Nat.cast_one]
    exact zi.xslice.of_ordinary
  · simp only [Function.comp_apply, X.cons_tail, sub_self]
    exact Dom.zero

/-- Transfer this to lab. -/
theorem out (pg : today% play_guard) (he : Ev (Periodic g Δ ∧ EqOn g x.lab (x.bay 95))) :
    Ev (∀ y ∈ frontier (x.bay 95), Barrier (x.bay 95) (tensor g y) y) := by
  obtain ⟨_, hC⟩ := Setup.rims.point
  evt [he, hC, guard hx pg, (tied hx).nearby] with he r hg hz
  intro y hy
  have s := (r.drum lev).sturdy.toSound
  apply barrier_chart hy (hz.reg _ trivial) ((r.fits hz).valid _)
  intro z hf _
  have hw := s.isClosed_wedge.frontier_subset hf
  change Barrier _ (pullMetric x.chart (tensor g) z) _
  have e : pullMetric x.chart (tensor g) z = pullMetric x.chart (tensor x.lab) z := by
    unfold pullMetric tensor
    rw [he.2 ⟨z, hw, rfl⟩]
  rw [e]
  have := Drum.Guards.barrier_wedge s hg hf
  exact this

end

open Wave

theorem close
    (hc : ∀ y : ℋ (X 4), Ev (y ∈ tube 1) →
      K.g.Sym 500 (g - station.g .inner) y 1 (H.val ^ (-0.55 : ℝ))) :
    JetsCv 500 (tube 1) g (flatStation.g .inner) := by
  intro z hz y _ h
  have : Ladder := Setup.ladder
  have hr : 100000 ≤ root := by price only
  have hf := (Setup.cvg.inner z y h hz).lower (l := 500) (by
    have : 500 ≤ 65 * root / 100 := by omega
    exact_mod_cast this)
  have s := hc z hz
  have e : CvJet 500 (g - station.g .inner) z (fun _ ↦ 0) y := by
    refine ⟨s.uc, contDiffAt_const, fun w hw ↦ ?_⟩
    rw [pds_zero]
    exact Scale.Bd.cv_of_neg (.of_dom (H_dom.mpr (s.bound_one w hw))) (by norm_num)
  simpa using e.add hf

/-- Inversion on station: lift the split source and invert on the
whole interior, as in `deliver` for metric. -/
theorem solve {w : ℋ (ℝ → ℝ)} {f : ℋ VecF}
    (hs : S.Ok) (hw : K.g.StepEnv w) (hf : S.AuxForce w f) :
    ∃ h : ℋ VecF, S.Aux (charge w) h ∧
      Ev (EqOn (still.testC h) f deck.D) ∧ Ev (Periodic f Δ → Periodic h Δ) := by
  have : Ladder := Setup.ladder
  have : cfg.Ready := Setup.ready
  have hr : 100000 ≤ root := by price only
  have hi : 2 ≤ (40 * root / 100) := by omega
  have d := deck_bay
  obtain ⟨v, _, r⟩ := relay (j := 50 * root / 100) hs hw hf (by
    unfold nAux
    have : ((50 * root / 100 : ℕ) : ℝ) * 100 ≤ 50 * root := by exact_mod_cast Nat.div_mul_le_self _ _
    linarith only [this, show 100000 ≤ (root : ℝ) by exact_mod_cast hr]) (by omega)
  obtain ⟨h, eq, hp, hb⟩ := Retard.Constraint.retarded
    (Setup.anchored.mono (·.station_ok)) (Setup.anchored.mono (·.period)) r.weight r.reg
  have bh := fun (x : ℋ (X 4)) (hx : Ev (x ∈ deck.domain)) ↦
    hb x (by evt [hx, d.sub] with hx sub; exact sub hx)
  have e : Ev (EqOn (deck.law.cF deck.g h ∘ deck.phi) f deck.D) := by
    evt [eq, d.sub, r.agree] with eq sub he
    exact fun x hx ↦ (eq (sub ⟨x, hx, rfl⟩)).trans (he hx)
  have sp := Setup.nominal.aux_stripe (S := S.slow) Setup.flat (hs.good Setup.rims)
    Setup.clear (step_envelope r.weight) bh (hf.mono r.enlarge) e
  have hk : kAux ≤ 65 * cfg.r / 100 := by unfold kAux cfg; dsimp; omega
  refine ⟨_, (sp.mono r.shrink).lower (by exact_mod_cast hk), ?_, ?_⟩
  · have reg : Ev (COn 2 h deck.domain) := Ev.forall_imp.mpr fun x hx ↦ by
      simpa using (bh x hx).uc 2 (by exact_mod_cast hi)
    evt [Setup.anchored, d.extend, reg, e, extra.2.lab] with ha he hr hf hl
    have hc :
        (Tail.extend deck.domain h ∘ deck.phi) ∘ still.back = Tail.extend deck.domain h :=
      funext fun x ↦ congrArg _ (ha.host.solves.charts.phi_psi x)
    unfold Draft.testC
    rw [hc, hl]
    exact fun x hx ↦ (he deck.g h hr ⟨x, hx, rfl⟩).trans (hf hx)
  · evt [Setup.anchored, r.period, hp, d.repair.1, d.echo] with ha period hp hr ed
    intro hf x
    have hΔ : deck.L = Δ := ha.period
    have e := ha.host.solves.charts.phi_shift_one x
    rw [hΔ] at e
    rw [Function.comp_apply, e]
    exact hr.periodic (fun _ ↦ iff_of_eq (ed _)) (hp (period hf)) _

theorem lowAux (pg : today% play_guard) : LowAux where
  station_solve := solve
  initial hx := (tied hx).con
  transfer hx := (tied hx).test
  unique hx he hc hh hf := (bay hx).unique (out hx pg he) (he.mono (·.1)) (close hc) hh hf

end SkeinRoom

-- end internal

public theorem lowAux : Usually LowAux := /-impl-/
  (SkeinRoom.Setup.usually.and play_guard).mono fun ⟨_, pg⟩ ↦
    SkeinRoom.lowAux pg

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
