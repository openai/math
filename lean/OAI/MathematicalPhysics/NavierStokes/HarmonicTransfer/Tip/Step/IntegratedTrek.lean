module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.PrescribedStep.LowRateTransportThroughIdleStep
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Disk

/-!
# Integrating one trek

Picard on removed dynamics. The equation is itself one of the admissible
signature testers of A5. The strict drift gain serves for integration
(both forward and backward) and for that testing.

* Assemble admissibility for families varying over NI-parameters and
  Disc-parameters. Run in the disk. Control time regularity: use
  time plots for the imposed pose; pairwise separation holds on a
  slightly smaller radius by its bi-Lipschitz control.
* The symmetry test for the trek gives the same endpoint of this
  removed evolution along a conjugated pose. By naturality this makes
  the actual endpoint symmetric, even though the pose need not be
  symmetric along the way.
* Interface with external step solver: seam data, tuning invariance
  (evenness), and low-rate preservation during idle steps.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip.Step

open Analysis.AsymptoticField Engine Set Filter Function
open scoped Topology

variable [Scale]

section

variable [Params] [FarApart]

theorem date_region : DiscRegion 𝓡 dates (Metric.closedBall 0 width) :=
  dates_region (by trop []) (by trop [])

theorem dates_roll {t} (ht : t ∈ dates) {a : 𝓡} (ha : ‖a‖ ≤ width)
    {z : 𝓡} (hz : ‖z‖ < 1) : t + a * z ∈ dates := by
  rw [mul_comm]
  exact date_region.add_smul ht (mem_closedBall_zero_iff.mpr ha) hz

variable {f : PrescribedStep}

omit [FarApart] in
/-- The trek itself has coarse analytic time radius. -/
theorem disc_prescribedStep (h : f.Cab) (t : 𝓡) {a : 𝓡} (ha : ‖a‖ ≤ te (-1)) (x : AsymptoticVector3) :
    Disc (fun z => f.p (t + a * z) x) := by
  have hb := BDisc.of_cjet_line isOpen_univ (h.reg.sub RegularOn.id.snd)
    (fun y _ => h.joint y) (x := (t, x)) (v := (a, 0))
    (by simpa [Prod.norm_def, (norm_nonneg _).trans ha] using ha) (fun _ _ => trivial)
  exact (hb.disc.add (Disc.const x)).congr fun _ _ => by simp [mul_comm]

/-- On a smaller disc, pose pairs have constant norm, by the bi-Lipschitz
bounds and Schwarz lemma. -/
theorem posePlot_prescribedStep {r} (h : f.Suits r)
    (t : 𝓡) {a : 𝓡} (ha : ‖a‖ ≤ width) :
    PosePlot (fun z => f.p (t + a * z)) := by
  unfold width at ha
  let b := ts (-1)
  have hb : ‖b‖ = te (-1) := by unfold b; trop []
  have hn : b ≠ 0 := norm_pos_iff.mp (by trop [hb])
  have hd := disc_prescribedStep h.toCab t hb.le
  refine ⟨fun x _ => disc_prescribedStep h.toCab t (by trop [ha]) x, fun x y hx hy z hz => ?_⟩
  have hsmall : ‖(a * z) / b‖ < 1 := by trop [ha, hb, hz]
  have he := (((hd x).sub (hd y)).bdisc
    (fun _ _ => (h.pose _).lips hx hy)).norm_sub_le hsmall (by simp : ‖(0 : 𝓡)‖ < 1)
  simp only [mul_div_cancel₀ _ hn, mul_zero, add_zero, sub_zero] at he ⊢
  trop [he, ha, hb, hz, (h.pose t).back hx hy, (h.pose t).upper, (h.pose t).pos]

end

/-! ### Family right-hand sides -/

section

variable {I J : Type} {I₀ J₀ : ℕ → Type} [Model I I₀] [Model J J₀]
  {D : Set I} {S : Set J}

theorem Route.Bulk.reindex {c : I → Route} (hc : Route.Bulk D c)
    {i : J → I} (hi : NearlyInternalOn i S) (hm : MapsTo i S D) : Route.Bulk S (c ∘ i) where
  radius := hc.radius.comp hi hm
  m := hc.m.comp hi hm
  trek := hc.trek.comp hi hm
  d := hc.d.comp hi hm
  stress := hc.stress.comp hi hm
  data := hc.data.compLeft hi hm
  y := hc.y.compLeft hi hm

end

namespace Route

variable {r R : ℝ}

namespace Bulk

variable {J : Type} {J₀ : ℕ → Type} [Model J J₀] {S : Set J}
  {c : J → Route} {p : J → AsymptoticVector3 → AsymptoticVector3} {u : J → Delta}

theorem slice [Params] (hc : Bulk S c)
    (hs : ∀ z ∈ S, Sound (c z).shape r R ((c z).atPose (p z) (u z)))
    (hp : NearlyInternalOn (uncurry p) (S ×ˢ univ)) (hu : NearlyInternalOn (uncurry u) (S ×ˢ univ)) :
    Batch S (fun z => (c z).shape) r R (fun z => (c z).atPose (p z) (u z)) where
  sound := hs
  p := hp
  y := hc.y.add hu.fst.fst
  ω := (hc.data.fst.smul (NearlyInternalOn.id.snd.clm O2.spin)).add hu.fst.snd
  q := hc.data.snd.add hu.snd.fst
  B := hu.snd.snd

theorem imposes (hc : Bulk S c) :
    NearlyInternalOn (fun z => (c z.1.1).trek.p z.1.2 z.2) ((S ×ˢ dates) ×ˢ univ) :=
  NearlyInternalOn.assocLeft (hc.trek.ni_p.mono (prod_mono_right (subset_univ _)))

variable [Params] [FarApart]

private theorem fixedRoute {c : Route} (h : c.Valid r R) : Bulk S (fun _ => c) where
  radius := .const _
  m := .const _
  trek := ⟨h.suits.reg.ni.after NearlyInternalOn.id.snd,
    h.suits.regular_cmd.ni.after NearlyInternalOn.id.snd⟩
  d := .const _
  stress := .const _
  data := h.splits.total.reg.ni.after NearlyInternalOn.id.snd
  y := h.tame.reg.ni.after NearlyInternalOn.id.snd

variable [NearlyInternal.ColKernelTheory]

theorem rhs (hc : Bulk S c) (h : ∀ z ∈ S, (c z).Valid r R)
    (hp : ∀ z ∈ S, Pose r (p z)) (np : NearlyInternalOn (uncurry p) (S ×ˢ univ))
    (hu : ∀ z ∈ S, Disk (c z).shape R (u z)) (nu : NearlyInternalOn (uncurry u) (S ×ˢ univ)) :
    NearlyInternalOn (fun z => (c z.1).rhs (p z.1) (u z.1) z.2) (S ×ˢ univ) := by
  simp only [Route.rhs, Pi.smul_apply]
  have hd := (hc.slice (p := p) (u := u)
    (fun z hz => (h z hz).sound (hp z hz) (hu z hz)) np nu).drift hc.radius hc.m hc.stress
  exact hc.d.liftLeft.smul hd

end Bulk

namespace Plot

variable {c : 𝓡 → Route} {p : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {u : 𝓡 → Delta}

private theorem fixedRoute (c : Route) : Plot (fun _ => c) where
  shape _ _ := rfl
  trek := .const _
  d := .const _
  stress := .const _
  data _ := .const _
  y _ := .const _

theorem slice [Params] (hc : Plot c)
    (hs : ∀ z, ‖z‖ < 1 → Sound (c z).shape r R ((c z).atPose (p z) (u z)))
    (hp : PosePlot p) (hu : Sig.Plot univ u) :
    Pencil (c 0).shape r R (fun z => (c z).atPose (p z) (u z)) where
  sound z hz := by rw [← hc.shape z hz]; exact hs z hz
  p := hp
  y x := (hc.y x).add (hu x trivial).fst.fst
  ω x := ((hc.data x).fst.smul (.const _)).add (hu x trivial).fst.snd
  q x := (hc.data x).snd.add (hu x trivial).snd.fst
  B x := (hu x trivial).snd.snd

variable [Params] [FarApart] [NearlyInternal.ColKernelTheory]

theorem rhs (hc : Plot c) (h : ∀ z, ‖z‖ < 1 → (c z).Valid r R)
    (hp : ∀ z, ‖z‖ < 1 → Pose r (p z)) (dp : PosePlot p)
    (hu : ∀ z, ‖z‖ < 1 → Disk (c z).shape R (u z)) (du : Sig.Plot univ u) :
    Sig.Plot univ (fun z => (c z).rhs (p z) (u z)) := by
  have hd := (hc.slice (p := p) (u := u)
    (fun z hz => (h z hz).sound (hp z hz) (hu z hz)) dp du).drift hc.stress
  intro x _
  simp only [Route.rhs, Pi.smul_apply]
  exact hc.d.smul ((hd x).congr fun z hz => by rw [hc.shape z hz])

end Plot

/-! ### Running the ODE -/

variable [Params] [FarApart] [NearlyInternal.ColKernelTheory]

namespace Valid

variable {c : Route} (h : c.Valid r R)
include h

/-- The removed equation qualifies for signature testing, including on
virtual traversals. -/
theorem tester : PrescribedStep.Tester r univ (Disk c.shape R) slack c.rhs where
  box := Disk.localBox h.good h.rates.base
  gain := ⟨norm_pos_iff.mp (by trop [norm_slack]), by trop [norm_slack]⟩
  bound := by trop [norm_slack]
  small _ hp _ hu := by
    rw [Route.rhs, smul_comm]
    exact (Disk.localBox h.good h.rates.base).smul h.d.le
      (Sound.small (h.sound hp hu) h.stress)
  ni _ _ _ _ _ _ := (Bulk.fixedRoute h).rhs (fun _ _ => h)
  plot _ _ := (Plot.fixedRoute c).rhs (fun _ _ => h)

theorem evo {I} (hi : Sig.TimeSet I) :
    Sig.Evo univ (Disk c.shape R) I slack (fun t => c.rhs (c.trek.p t)) :=
  h.tester.evo h.suits.pose h.suits.reg.ni hi

variable [Sig.SolveTheory]

theorem sol {I} (hi : Sig.TimeSet I) :
    Sig.Solution univ (Disk c.shape R) I (fun t => c.rhs (c.trek.p t)) 0 c.advance :=
  Sig.solve_solution (h.evo hi) h.tester.box.zero

theorem now {t} (ht : t ∈ dates) : Sound c.shape r R (c.run t) :=
  h.sound (h.suits.pose t) ((h.sol dates_time).mem t ht)

/-- Symmetry after traversals with matching signature. -/
private theorem turn_run (g : O2) (t)
    (hs : PrescribedStep.SameAt r t c.trek.p (fun z => conjugate g (c.trek.p z)))
    (he : ∀ x, c.trek.p t (g.act x) = g.act (c.trek.p t x)) :
    (c.run t).Turn g (c.run t) := by
  let p z := conjugate g (c.trek.p z)
  have hp z : Pose r (p z) := (h.suits.pose z).rotate g
  have hm z (_ : z ∈ Icc (0 : 𝓡) 1) u (hu : Disk c.shape R u)
      (hv : Disk c.shape R (Delta.act g u)) :
      c.rhs (p z) (Delta.act g u) = Delta.act g (c.rhs (c.trek.p z) u) := by
    have hd := (h.turn (conjugate_act g _)).drift
      (h.sound (h.suits.pose z) hu) (h.sound (hp z) hv) c.stress
    rw [rhs, rhs, hd]
    exact funext fun _ => (map_smul (Fields.act g) ..).symm
  have heq : c.advance t = Delta.act g (c.advance t) :=
    funext fun _ => hs h.tester (h.sol Sig.timeSet_unit)
      (solve_maps (Fields.act g) (NearlyInternalOn.id.clm g⁻¹.act) (h.evo Sig.timeSet_unit)
        (fun z _ => h.tester.small (hp z)) hm) trivial
  have hr := h.turn (e := c.advance t) he
  rw [← heq] at hr
  exact hr

theorem timePencil {t} (ht : t ∈ dates) {a : 𝓡} (ha : ‖a‖ ≤ width) :
    Pencil c.shape r R (fun z => c.run (t + a * z)) := by
  refine (Plot.fixedRoute c).slice (u := fun z => c.advance (t + a * z))
    (p := fun z => c.trek.p (t + a * z)) (fun _ hz => h.now (dates_roll ht ha hz))
    (posePlot_prescribedStep h.suits _ ha) ?_
  refine Sig.plot_solve_time (h.evo dates_time) h.tester.box.zero (fun z => t + a * z)
    (by fun_prop) (fun _ hz => dates_roll ht ha hz) ?_
  intro b hb u
  apply h.tester.plot (p := fun z => c.trek.p (b * (t + a * z))) (fun _ _ => h.suits.pose _)
  simp only [mul_add, ← mul_assoc]
  exact posePlot_prescribedStep h.suits _ (by trop [ha, norm_mono hb.1 hb.2])

private theorem diff {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {t} (ht : t ∈ dates) (x : AsymptoticVector3) (π : Fields →L[𝓡] Y) :
    HasDerivAt (fun z => π (c.advance z x))
      (c.d • π ((c.run t).drift c.shape c.stress x)) t := by
  rw [← map_smul]
  exact π.hasFDerivAt.comp_hasDerivAt t
    (((h.sol dates_time).deriv t ht x trivial).hasDerivAt (dates_open.mem_nhds ht))

open ContinuousLinearMap

theorem deriv_y {t} (ht : t ∈ dates) (x) :
    HasDerivAt (fun z => (c.run z).y x) (c.d • (c.run t).yDot c.shape x) t :=
  (h.diff ht x ((fst ..).comp (fst ..))).const_add (c.y x)

theorem deriv_ω {t} (ht : t ∈ dates) (x) :
    HasDerivAt (fun z => (c.run z).ω x) (c.d • (c.run t).ωDot c.shape c.stress x) t :=
  (h.diff ht x ((snd ..).comp (fst ..))).const_add (c.data.ω x)

theorem deriv_q {t} (ht : t ∈ dates) (x) :
    HasDerivAt (fun z => (c.run z).q x) (c.d • (c.run t).qDot c.shape x) t :=
  (h.diff ht x ((fst ..).comp (snd ..))).const_add (c.data.tag x)

theorem deriv_b {t} (ht : t ∈ dates) (x) :
    HasDerivAt (fun z => (c.run z).B x) (c.d • (c.run t).bDot c.shape x) t :=
  h.diff ht x ((snd ..).comp (snd ..))

end Valid

variable [Sig.SolveTheory]

theorem Plot.pencil {c : 𝓡 → Route} (hc : Plot c) (h : ∀ z, ‖z‖ < 1 → (c z).Valid r R)
    {t} (ht : t ∈ dates) :
    Pencil (c 0).shape r R (fun z => (c z).run t) := by
  refine hc.slice (u := fun z => (c z).advance t) (p := fun z => (c z).trek.p t)
    (fun z hz => (h z hz).now ht) (hc.trek.plot t) ?_
  refine Sig.plot_solve (F := fun z b => (c z).rhs ((c z).trek.p b))
    (fun z hz => (h z hz).evo dates_time)
    (a := fun _ => 0) (fun z hz => (h z hz).tester.box.zero)
    (fun _ _ => .const _) ?_ t ht
  exact fun b _ _ => hc.rhs h (fun z hz => (h z hz).suits.pose b) (hc.trek.plot b)

theorem Bulk.batch {J : Type} {J₀ : ℕ → Type} [Model J J₀]
    {S : Set J} {c : J → Route} (hc : Bulk S c) (h : ∀ z ∈ S, (c z).Valid r R) :
    Batch (S ×ˢ dates) (fun z => (c z.1).shape) r R (fun z => (c z.1).run z.2) := by
  have ht : Bulk (S ×ˢ dates) (c ∘ Prod.fst) :=
    hc.reindex NearlyInternalOn.id.fst (fun _ hz => hz.1)
  refine ht.slice (u := fun z : J × 𝓡 => (c z.1).advance z.2)
    (p := fun z : J × 𝓡 => (c z.1).trek.p z.2)
    (fun _ hz => (h _ hz.1).now hz.2) hc.imposes ?_
  apply NearlyInternalOn.assocLeft
    (f := fun z : J × 𝓡 × AsymptoticVector3 => (c z.1).advance z.2.1 z.2.2)
  refine Sig.ni_solve (F := fun z b => (c z).rhs ((c z).trek.p b))
    (fun z hz => (h z hz).evo dates_time)
    ⟨_, fun z hz => Disk.bound (h z hz).good⟩
    (a := fun _ => 0) (fun z hz => (h z hz).tester.box.zero)
    (.const _) ?_
  intro u hu nu
  exact NearlyInternalOn.assocRight (ht.rhs (fun _ hz => h _ hz.1)
    (p := fun z : J × 𝓡 => (c z.1).trek.p z.2) (fun _ hz => (h _ hz.1).suits.pose _) hc.imposes
    (u := uncurry u) (fun _ hz => hu _ hz.1 _ hz.2) (NearlyInternalOn.assocLeft nu))

/-! ### Endpoint interface -/

namespace Valid

variable {c : Route} (h : c.Valid r R)
include h

theorem batch : Batch dates (fun _ => c.shape) r R c.run :=
  (Bulk.fixedRoute h).slice (p := c.trek.p) (u := c.advance)
    (fun _ ht => h.now ht)
    (h.suits.reg.ni.mono (subset_univ _)) (h.sol dates_time).ni

theorem start : c.advance 0 = 0 := funext fun _ => (h.sol dates_time).start trivial

theorem startY : (c.run 0).y = c.y := by
  rw [run, h.start]
  exact funext fun _ => add_zero _

theorem finalTurn (g : O2) : (c.run 1).Turn g (c.run 1) :=
  h.turn_run g _ (h.suits.symm g) (h.suits.equiv g)

theorem initialTurn (g : O2) : (c.run 0).Turn g (c.run 0) := by
  have hz : Delta.act g 0 = 0 := funext fun _ => (Fields.act g).map_zero
  rw [run, h.start, h.suits.start le_rfl]
  simpa only [hz] using h.turn (p := id) (p' := id) (e := 0) (g := g) (fun _ => rfl)

theorem idle
    (hm : c.shape.m = 1) (hi : PrescribedStep.Idle r c.trek) :
    PrescribedStep.LowExit c.y (c.run 1).y := by
  obtain ⟨line, hi⟩ := hi
  have hs t ht := h.now (t := t) (dates_Icc ht)
  have hn := (h.batch.vel (.const _) (.const _)).1
  rw [← h.startY]
  refine PrescribedStep.IdleData.lowExit
    ⟨c.shape, c.trek, fun t => (c.run t).y, fun t => (c.run t).ω, line, r, R, _, h.d.le, hm,
      fun _ ht => (hs _ ht).scene, fun _ ht => (hs _ ht).splits, h.suits.reg.ni,
      h.batch.y.mono (prod_mono_left dates_Icc),
      (NearlyInternalOn.const _).smul (hn.mono (prod_mono_left dates_Icc)),
      fun _ ht x => (h.deriv_y (dates_Icc ht) x).hasDerivWithinAt, hi, ?_⟩
  intro i hi' θ
  exact (h.turn_run (O2.proper θ) _ (hi.symm _ hi' θ)
    ((hi.twist _ hi').commutes θ)).y

private theorem exitData :
    let d := (c.run 1).data
    Data.Err c.shape ((ds (-0.01))⁻¹ • (d - c.data)) ∧
    c.shape.Tame R (de (-1.77)) ((c.run 1).y - c.y) :=
  h.inc (p := c.trek.p 1) ((h.sol dates_time).mem 1 dates_one) h.finalTurn

end Valid

end Route

attribute [local instance] stepSolver

theorem solverOK [Params] [FarApart] [NearlyInternal.ColKernelTheory]
    [Sig.SolveTheory] : SolverOK where
  inc h := h.exitData.1
  incY h := h.exitData.2
  tame h := (h.now dates_one).scene.tame
  equiv h g := (h.finalTurn g).y
  idle h := h.idle
  same {_ _ c b} h hb e hs := by
    change (c.run 1).data = (b.run 1).data ∧ (c.run 1).y = (b.run 1).y
    have he : c.advance 1 = b.advance 1 := by
      funext x
      refine hs h.tester (h.sol Sig.timeSet_unit) (v := b.advance) ?_ trivial
      rw [← e] at hb ⊢
      exact hb.sol Sig.timeSet_unit
    rw [Route.run, Route.run, ← he, ← e]
    exact ⟨rfl, rfl⟩
  ni {_ _ J _ _ S c} h hb := by
    have hn : NearlyInternalOn (fun j => (j, (1 : 𝓡))) S := NearlyInternalOn.id.prod (.const _)
    have hm : MapsTo (fun j => (j, 1)) S (S ×ˢ dates) := fun _ hj => ⟨hj, dates_one⟩
    have ha := (hb.batch h).data.compLeft hn hm
    have hy := (hb.batch h).y.compLeft hn hm
    exact ⟨ha, hy⟩
  plot h hp :=
    let hx := hp.pencil h dates_one
    ⟨hx.data, hx.y⟩

end HarmonicTransfer.Tip.Step

end

end OAI.MathematicalPhysics.NavierStokes
