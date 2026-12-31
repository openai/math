module
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Lens
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Entry.WarmProof
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Entry.Book.Aperture

/-!
# Coupling registration to the replay

The sample chart, followed by graph return on the Euler side, must
agree with the flat optics to rapid precision. For this we use the
warm ticket and in particular the longitude computation on aperture
paths. We can then spend the numerical registration result with any
polynomial precision request.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.ChamberPackets.Entry

open LayerGeneration VortexLayer Analysis.AsymptoticField Filter Set Function
open scoped FastNormed FastVector FastPacket

/-! ## Active patch geometry -/

namespace Book

variable {p : ChamberPackets.CostBounds} (b : Book p) [b.Ok]

abbrev patch (t) := b.c.e '' b.active t

lemma patch_box : b.patch 0.05 ⊆ b.box := by
  rintro _ ⟨x, hx, rfl⟩
  apply b.in_box
  exact (b.inside (b.core_sub (b.active_sub (by norm_num) hx))).trans
    (by linarith only [b.pos])

/-- Even a rapid change of representative must stay on a
slightly enlarged patch: these patches admit cutoffs at
polynomial price. -/
lemma margin [p.Ready] {x y} (h : x ∈ b.patch 0)
    (hy : dist y x ≤ (p.a 891.9)⁻¹) : y ∈ b.patch 0.05 := by
  have g (n) (hn : Nest.Ok b.c n) (hs : n 0.05 ⊆ b.active 0.05)
      (hx : x ∈ b.c.e '' n 0) : y ∈ b.patch 0.05 := by
    obtain ⟨z, hz, rfl⟩ := hx
    have hi : 0 ∈ levels := by constructor <;> norm_num
    have hj : n (0 + p.tick) ⊆ n 0.05 := hn.mono (p.tick_room (by norm_num))
    have hc := hs.trans (b.active_sub (by norm_num))
    have hm := hn.plus hi ((hj.trans hc).trans (b.cam.C.mono (by norm_num))) b.cam b.jac
      Slot.ok_zero (k := 0) (by decide)
    have hr := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hm.diff b.cam 0 x) (fun x _ =>
        (hm.grad.strong b.cam Slot.ok_zero (by decide)).norm_le 0 x)
      (mem_univ (b.c.e z)) (mem_univ y)
    rw [b.cam.push_e _ (b.cam.C.mono (by norm_num) (hc (hn.mono (by norm_num) hz))),
      (hn.one hi hz).eq_of_nhds, ← dist_eq_norm y] at hr
    have hs' : b.c.push (n.cut 0) y ≠ 0 := by
      intro h0
      rw [h0, zero_sub, norm_neg, norm_one] at hr
      exact hr.not_gt (by spend [hy])
    exact image_mono (((hn.supp hi).trans hj).trans hs) (b.cam.push_support _ hs')
  rw [patch, active, Cargo.cabins, image_union] at h
  exact h.elim (g _ b.cam.A subset_union_left) (g _ b.cam.B subset_union_right)

end Book

/-! ## Prices -/

variable [e : Params] [Scale]

lemma color {i : ℕ} {b} (h : Pinned (Scale.n i) b) [(bills i).Ready] :
    Color (bills i) b where
  V := h.at_250000
  κ := h.at_160000
  Λ := h.at_200000
  Rf := h.at_180000
  reg := h.at_190000
  geom := h.at_110000
  Rs := h.at_220000
  loose := h.at_270000
  err := by
    rw [TierBudgets.err, b.bond_eq, h.at_140000]
    change (Real.exp ((bills i).a 785))⁻¹ ≤ _
    rw [CostBounds.Ready.x_eq]
    gcongr
    norm_num
    spend []

abbrev base : ℝ := e.B 1000 * e.B 950

omit e in
lemma toll {f : RepresentativeSequence R3} (hf : Rapid f) (D : ℝ) :
    Ev i, ‖f i‖ ≤ (scalePower D i ^ 100)⁻¹ := by
  growth (mode := coarse) [hf]

abbrev CanPay (r : RepresentativeSequence ℝ) := Ev i, |r i| ≤ (bills i).a 856

lemma paid {r : RepresentativeSequence ℝ} (hr : CanPay r) : PolyGrowth r :=
  polyGrowth_iff_le_scalePower.mpr ⟨e.B 856, hr⟩

/-! ## One replay and visit -/

structure Sitting where
  ready : Ev i, (bills i).Ready
  b : RepresentativeSequence LayerGeneration.TierBudgets
  pin : PinnedBank b
  c : Work bills
  P : RepresentativeSequence Plan
  Λ : RepresentativeSequence VortexLayer.Carriers
  S : Stove
  F : Fire
  l : RepresentativeSequence Lens
  η : RepresentativeSequence (R3 → R3)
  scene : Scene c b P Λ S F l η
  k : ℕ
  hk : 500 ≤ k
  W : RepresentativeSequence ℝ
  ε : RepresentativeSequence ℝ
  s : RepresentativeSequence Scan
  s' : RepresentativeSequence Scan
  x : RepresentativeSequence Exhibit
  visit : Visit c b P Λ S F k W ε s s' x

namespace Sitting

variable (v : Sitting)

def day (i) : Book (bills i) :=
  ⟨v.c i, v.b i, v.P i, v.Λ i, v.k, v.W i, v.ε i, v.l i, v.η i, v.s i, v.s' i, v.x i⟩

def run : Run :=
  ⟨v.b, v.pin, v.P, v.S, v.F, v.scene.seats, v.scene.burns, v.Λ, v.s', v.visit.echo,
    v.k, v.hk, _, v.visit.guest.mono fun _ h => h.goods.euler⟩

lemma colors : Ev i, Color (bills i) (v.b i) := by
  filter_upwards [v.pin, v.ready] with i h _ using color h

/-! ### Calibration by longitude -/

abbrev Flat (u : RepresentativeSequence R3) := Ev i, u i ∈ (v.c i).C 200
abbrev wall (u : RepresentativeSequence R3) := fun i => (v.c i).e (u i)
abbrev label (u : RepresentativeSequence R3) := fun i => (v.l i).sample (u i)

lemma wall_rep {u} (hu : v.Flat u) : ∃ y, VRep (v.wall u) y := by
  refine VRep.of_poly (polyGrowth_iff_le_scalePower.mpr ⟨e.B 862, ?_⟩)
  filter_upwards [hu, v.scene.frame, v.ready] with i hu h _
  have c := h.stage.ok
  change ‖(v.c i).e (u i)‖ ≤ (bills i).a 862
  spend [c.inside (c.C.mono (by norm_num) hu), c.radius.2]

lemma label_rep {u} (hu : v.Flat u) : ∃ x, VRep (v.label u) x := by
  refine VRep.of_poly (polyGrowth_iff_le_scalePower.mpr ⟨e.B 862, ?_⟩)
  filter_upwards [hu, v.scene.frame, v.ready] with i hu h _
  change ‖(v.l i).sample (u i)‖ ≤ (bills i).a 862
  apply (VortexLayer.norm_put_le ..).trans
  spend [h.frame.size _ hu, h.coated.size (u i)]

lemma samples : Ev i, MapsTo (v.l i).sample ((v.c i).C 200) (v.P i).core := by
  change Ev i, ∀ u ∈ (v.c i).C 200, (v.l i).sample u ∈ (v.P i).core
  nonstandard
  intro u hu
  obtain ⟨y, hy⟩ := v.wall_rep hu
  obtain ⟨x, hx⟩ := v.label_rep hu
  exact v.scene.seats.core hx (v.scene.path hu hy hx).1

abbrev project (Z : RepresentativeSequence R3) := fun i => (v.day i).Γe (Z i)

lemma project_rapid {Y Z} (h : Rapid (Y - Z)) :
    Rapid (v.project Y - v.project Z) := by
  refine PolyGrowth.mul_bound_rapid (x := scalePower (e.B 880)) (by growth) h ?_
  filter_upwards [v.visit.guest, v.colors] with i g h
  rw [Real.norm_of_nonneg (scalePower_pos ..).le]
  have l := g.goods.ledger
  exact (convex_univ ..).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => l.γe.cont.differentiable (by simp) x)
    (fun x _ => (l.jacobian.euler.size x trivial).norm_le.trans h.reg.le)
    (mem_univ (Z i)) (mem_univ (Y i))

variable [ImpulseTheory] [NearlyInternal.ColKernelTheory] [Chamber.RealExistCore]
  [Separated e]

/-- The sample placement, followed by the Euler registration, agrees
with camera placement on the entire aperture. -/
lemma calibration {u} (hu : v.Flat u) :
    Rapid (v.project (fun i => (v.day i).sample (u i)) - v.wall u) := by
  obtain ⟨y, hy⟩ := v.wall_rep hu
  obtain ⟨x, hx⟩ := v.label_rep hu
  have path := v.scene.path hu hy hx
  have hxD := v.scene.seats.stove.sub path.1
  obtain ⟨Z, hZ, placed, long⟩ := v.run.path_label v.run.bridge path
  -- Return along the graph; both entrances x have identical longitude
  -- modulo rapid errors and the same holds after chart placement.
  have rq := (v.run.seats.chart v.run.at_finish hx hxD).rapid_sub
    (v.run.seats.chart v.run.at_finish long hxD)
  have proj := v.project_rapid rq
  refine ((placed.congr ?_).congr_rapid proj).rapid_sub hy
  filter_upwards [hZ, v.visit.guest] with i hz g using (g.goods.ledger.graph _ hz).2.symm

lemma high {D} (h : base ≤ D) : Ev i, (v.day i).High (scalePower D i) := by
  have t : Ev i, ∀ u ∈ (v.c i).C 200,
      dist ((v.day i).Γe ((v.day i).sample u)) ((v.c i).e u) ≤ (scalePower D i ^ 100)⁻¹ := by
    nonstandard
    intro u hu
    simp only [dist_eq_norm]
    exact toll (v.calibration hu) D
  have cap := polynomial_le_x (p := e) (q := 0.001) (by norm_num) D
  filter_upwards [cap, t] with i r ht using ⟨⟨scalePower_mono h i, r⟩, ht⟩

/-! ### Vorticity comparison -/

lemma rapid_cmp {Y} (hy : v.run.Box Y) :
    Rapid (fun i => v.η i (Y i) - (v.day i).ω (Y i)) := by
  obtain ⟨y, h⟩ := v.run.box_rep hy
  exact (v.scene.mimics h).rapid_sub (v.run.bridge.curl v.run.at_finish h hy)

lemma compared (D : ℝ) :
    Ev i, ∀ y ∈ (v.day i).box, dist (v.η i y) ((v.day i).ω y) ≤ (scalePower D i)⁻¹ := by
  nonstandard
  intro Y hy
  simpa only [dist_eq_norm, scalePower_neg,
    Pi.inv_apply] using rapid_iff_le_scalePower.mp (v.rapid_cmp hy) (-D)

lemma ok : Ev i, (v.day i).Ok := by
  have bog := (Note.tendsto_cost (m := .a 700) (by decide)).eventually
    (eventually_ge_atTop Bog.totalCost)
  filter_upwards [v.colors, v.scene.seats.clear, v.scene.frame, v.samples, v.visit.guest,
    v.high le_rfl, v.compared base, bog] with i hc p f s g h t b
  exact ⟨hc, p.ok, v.hk, s, f, g, h, t, b⟩

/-! ### Potential conditions -/

abbrev Mark (r) := Oriented v.c v.P v.Λ v.S v.F v.s' r
abbrev CarriedBy (r K) := Carried v.c v.P v.Λ v.S v.F v.s' K r
abbrev Dead := Dark v.P v.Λ v.s'
abbrev Patch (Y : RepresentativeSequence R3) := Ev i, Y i ∈ (v.day i).patch 0.05
abbrev potential (r : RepresentativeSequence ℝ)
    (Y : RepresentativeSequence R3) := fun i => r i • (v.day i).π (Y i)

variable {r : RepresentativeSequence ℝ} {K : Spark}
  {Y : RepresentativeSequence R3} {y : AsymptoticVector3}

lemma patch_box (h : v.Patch Y) : v.run.Box Y := by
  filter_upwards [h, v.ok] with i hi _ using (v.day i).patch_box hi

lemma off (hp : ¬ v.Patch Y) (hy : VRep Y y) (hk : v.CarriedBy r K) :
    K.π v.S.f y = 0 := by
  by_contra hn
  obtain ⟨Z, hz, h⟩ := hk.active y hn
  apply hp
  have q := rapid_iff_le_scalePower.mp (hy.rapid_sub hz) (-(e.B 891.9))
  rw [scalePower_neg] at q
  filter_upwards [h, q, v.ok, v.ready] with i h q _ _
  exact (v.day i).margin h (by rw [dist_eq_norm]; exact q)

lemma transfer (hr : CanPay r) (hk : v.CarriedBy r K) (hy : VRep Y y) (hb : v.run.Box Y) :
    VRep (v.potential r Y) (K.π v.S.f y) :=
  (v.run.bridge.tangent _ _ hk.lights (paid hr) hk.solo).impulse v.run.at_finish hy hb

/-- Outside the active patch (in the period box), even the actual Euler
vorticity is rapid, by nominal comparison. -/
lemma missing (hp : ¬ v.Patch Y) (hb : v.run.Box Y) :
    Rapid (Run.eval v.run.ω v.run.finish Y) := by
  refine (v.rapid_cmp hb).neg.congr ?_
  filter_upwards [holds_not.mpr hp, v.ok, v.ready] with i hn _ _
  have hz : v.η i (Y i) = 0 := by
    by_contra h
    exact hn ((v.day i).margin ((v.day i).frame.model.supp h)
      (by rw [dist_self]; spend []))
  rw [Pi.neg_apply, hz, zero_sub, neg_neg]
  rfl

/-- Thus cold variations, as well as carried ones, give the required
active-patch localization of Euler impulse. -/
lemma restricted (hr : CanPay r) (hp : ¬ v.Patch Y) (hb : v.run.Box Y) (hs : v.Mark r) :
    Rapid (v.potential r Y) := by
  rcases hs with cold | ⟨K, hk⟩
  · have t : v.run.AtOne :=
      v.visit.guest.mono fun _ g => g.echo.input _ (by norm_num)
    exact (paid hr).smul_rapid
      (v.run.shaded cold t v.run.finish_mem _ (v.missing hp hb))
  · obtain ⟨y, hy⟩ := v.run.box_rep hb
    exact (Run.vzero (v.transfer hr hk hy hb)).mp (v.off hp hy hk)

lemma request (hr : CanPay r) {D} (hd : base ≤ D) :
    Ev i, (v.day i).Request (r i) (v.Mark r) v.Dead (scalePower D i) := by
  have a : Ev i, v.Mark r → ∀ y ∈ (v.day i).box, y ∉ (v.day i).patch 0.05 →
      ‖r i • (v.day i).π y‖ ≤ (scalePower D i ^ 100)⁻¹ := by
    nonstandard
    intro hs Y hb hp
    exact toll (v.restricted hr hp hb hs) D
  have z : Ev i, v.Dead → ∀ y ∈ (v.day i).box,
      ‖r i • (v.day i).π y‖ ≤ (scalePower D i ^ 100)⁻¹ := by
    nonstandard
    intro hh Y _
    exact toll (v.run.dark hh.1 hh.2 (paid hr) v.run.finish_mem Y) D
  filter_upwards [hr, v.high hd, a, z] with i h hi ha hz using ⟨h, hi, ha, hz⟩

/-! ### Assembly -/

lemma accept {R : RepresentativeSequence Register} {H : RepresentativeSequence (R3 → R3)}
    (hr : CanPay r) (h : Ev i, (v.day i).Offer (R i) (r i) (v.Mark r) v.Dead (H i)) :
    Given v.c v.P v.Λ v.S v.F v.W v.s' v.x R r H := by
  have near (D : ℝ) :
      Ev i, JetBoundOn 200 1 1 (H i - r i • (v.day i).π) (v.day i).box (scalePower D i) := by
    let B := max base (-100000 * D)
    filter_upwards [h, v.request hr (show base ≤ B from le_max_left ..)] with i ho rq
    apply (ho.accuracy rq).weaken
    rw [scalePower, ← Real.rpow_mul (Scale.pos _).le]
    exact scalePower_mono (by linarith only [show -100000 * D ≤ B from le_max_right ..]) i
  refine ⟨h.mono fun _ ho => ho.hand, fun D => near _, fun hs => h.mono fun _ ho => ho.marked hs,
    fun hd => h.mono fun _ ho => ho.zero hd, ?_⟩
  intro K hk Y y hy
  by_cases hb : v.run.Box Y
  · refine (v.transfer hr hk hy hb).congr_rapid (rapid_iff_le_scalePower.mpr fun D => ?_)
    filter_upwards [near D, hb] with i hi hy using (hi _ hy).norm_le
  · rw [v.off (mt v.patch_box hb) hy hk]
    refine VRep.zero.congr ?_
    filter_upwards [h, v.ok, holds_not.mpr hb] with i ho _ hn
    refine (ho.hand.wall 0 (Y i) ?_).symm
    apply lt_of_not_ge
    intro hy
    exact hn ((v.day i).in_box (hy.trans (mul_le_mul_of_nonneg_right
      (by norm_num [Wall.rim]) (v.day i).pos.le)))

theorem launch :
    ∃ R, Issued v.c v.P v.Λ v.S v.F v.η v.W v.s' v.x R := by
  have h : Ev i, ∃ R, (v.day i).Registration R := by
    filter_upwards [v.ok, v.ready] with i _ _ using (v.day i).registration
  obtain ⟨R, hR⟩ := holds_exists.mp h
  refine ⟨R, v.compared, hR.mono fun _ h => h.good, fun r hr => ?_⟩
  have hb : Ev i, ∃ H, (v.day i).Offer (R i) (r i) (v.Mark r) v.Dead H := by
    filter_upwards [hR, v.request hr le_rfl] with i g rq using g.offer rq
  obtain ⟨H, hH⟩ := holds_exists.mp hb
  exact ⟨H, v.accept hr hH⟩

end Sitting

omit e [Scale] in
public theorem entryTheory [ImpulseTheory] [NearlyInternal.ColKernelTheory] [Chamber.RealExistCore] :
    EntryTheory where
  invoke := by
    filter_upwards [eventually_isSeparated, provided_ready] with p _ hr
    intro _ b pin c P Λ S F l η scene k hk W ε s s' x visit
    exact Sitting.launch (e := p)
      ⟨hr, b, pin, c, P, Λ, S, F, l, η, scene, k, hk, W, ε, s, s', x, visit⟩

end PressureFeedback.ChamberPackets.Entry

end

end OAI.MathematicalPhysics.NavierStokes
