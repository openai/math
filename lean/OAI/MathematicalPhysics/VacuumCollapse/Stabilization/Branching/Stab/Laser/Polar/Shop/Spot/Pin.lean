module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop.Spot.Drive
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop.Spot

/-!
# Pinned phase: pressure and seam adjustment

Pressure match on the two faces and retarded local play.
Here we finish all interior game results; it remains to use
them and extract consequences. `Start.dusk` supplies also
a single-diamond play for retarded local tests.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Reef Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Branching.Stab.Port SmoothBranching.Stab.Port
open Polar.Stream (Past darkWave darkPhase)
open Reef.Cove hiding diamond
open scoped Quick

attribute [local instance] staff

variable {c : Spot} {d e : ℝ} {δ r b τ : Hy ℝ} {A : Hy DomeAmp} {D : Hy Control.Device}

/-! ## Pressure

Here y is the shift at the origin of the ray; it is the input
to the quartic device on coverage of the incident seed. -/

def Demand (D : Control.Device) (b δ r : ℝ) (Z : Density) (y : SkyFace) :=
  D.Demands b δ r Z (y ∘ domePoint)

lemma profile_agree {t δ r : ℝ} {A : DomeAmp} {f : Quart.Frame}
    (p : Quart.Profile f (domeSlice A t))
    (s : ∀ x, rad x = 1 → A (t,x) ≠ 0 → skyLabel (t,x) ∈ Control.duty δ r)
    {y : SkyFace} {v : Label → ℝ}
    (k : ∀ l ∈ Control.duty δ r, v (l.1 / δ,l.2) = y (domePoint l)) :
    ∀ x, rad x = 1 → A (t,x) ≠ 0 →
      feather y (t,x) = v (t / δ, skyDrop x) := by
  intro x hx hn
  have hi : 9/10 ≤ x 2 := le_of_not_gt fun i ↦ hn (p.cap x hx i)
  have c : cap .out x = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    simp only [aim,Half.sign,dir,hx,inv_one,one_smul,one_mul]
    linarith
  have e : domePoint (skyLabel (t,x)) = (t,x) :=
    Prod.ext rfl (skyDir_skyDrop hx (by linarith))
  exact (show feather y (t,x) = y (t,x) from by simp [feather,c]).trans
    ((k _ (s x hx hn)).trans (congrArg y e)).symm

def rayCoef (B : Screen) (l : Label) := harmon 1 (fun θ ↦ B (domePoint l,θ))

lemma seed_coef (l : Label) (A : DomeAmp) (b : ℝ) :
    rayCoef (seedScreen .out (b • A)) l = -(b • A (domePoint l)) := by
  change harmon 1 (carrier 1 ((-Half.out.sign) • (b • A (domePoint l)))) = _
  simp [harmon_carrier,Half.sign]

lemma axial [Quart.Theory] {D : Control.Device} {b δ r : ℝ} {A : DomeAmp}
    {B : Screen} {y : SkyFace} {Z : Density}
    (g : c.Room d) {l : Label} (hl : l ∈ c.k.fleet.labels)
    (hδ : 0 < δ)
    (s : ∀ u, Dome d u → A u ≠ 0 → skyLabel u ∈ Control.duty δ r)
    (link : Quart.Links D δ (l.1 / δ) (c.cove.axisFrame l.1) (domeSlice A l.1))
    (dem : Demand D b δ r Z y)
    (test : c.cove.Tested d (b • A) y B) :
    let f := c.cove.axisFrame l.1
    let x := skyDir l.2
    let k := Quart.cov f x
    let a := rayCoef (seedScreen .out (b • A)) l
    lorOK f.1 k a ∧ lorOK f.1 k (rayCoef B l) ∧ intensity f.1 a (rayCoef B l) = x 2 * Z l := by
  rw [seed_coef]
  obtain ⟨ht,hx⟩ := Chart.domePoint_dome g.core g.range hl
  change rad (skyDir l.2) = 1 at hx
  have hp := skyDir_pos ((g.core.geometry.narrow hl).trans (by norm_num))
  obtain ⟨U,j⟩ := test _ ht
  obtain ⟨v,hv,e,k⟩ := dem
  have w := link.law b _ v _ _ j hv (profile_agree link.profile (fun _ h ↦ s _ ⟨ht,h⟩) e)
    _ hx hp
  have z : rayCoef B l = band B l.1 1 (skyDir l.2) := by
    rw [band,dir,hx,inv_one,one_smul]
    rfl
  rw [z]
  refine ⟨?_,Quart.Theory.lorenz j _ hx,?_⟩
  · have h := ((link.profile.circ _ hx).real_smul (-b)).1
    rw [neg_smul] at h
    exact h
  · apply mul_left_cancel₀ hδ.ne'
    rw [mul_comm (skyDir l.2 2),← mul_assoc,k]
    rw [skyDrop_skyDir] at w
    exact w.trans (by ring)

/-- Transported pressure. -/
def Flux (c : Spot) (d : ℝ) (A : DomeAmp) (Z : Density) (B : Screen) :=
  ∀ z, punct d z → ∀ l, c.k.fleet.On c.i .out l (c.chart z) →
    let x := c.chart z
    let a := firstHarmonic (c.cove.flash .out A) z
    let w := firstHarmonic (c.cove.beam B) z
    lorOK (c.k.base x) (c.k.fleet.k x) w ∧
      intensity (c.k.base x) a w = c.k.fleet.flux c.i x * Z l

lemma screen_cont {B : Hy Screen} {n} (h : c.pier.ScreenOK c.cost d n B) :
    Ev (∀ u, Dome d u → Continuous (fun θ ↦ B (u,θ))) := by
  obtain ⟨_,m⟩ := h.musical
  exact m.mono fun i u hu ↦ (i u hu).trig.continuous

variable {B : Hy Screen} {Z : Hy Density} {y : Hy SkyFace}

lemma flux [Quart.Theory] [Reduced.PolarAPI] [Transit]
    (s : c.Supply δ r D A) (g : c.Room d) (hb : b ≲ 1)
    (h : c.pier.ScreenOK c.cost d 3 B)
    (dem : Ev (Demand D b δ r Z y))
    (test : Ev (c.cove.Tested d (b • A) y B)) :
    Ev (c.Flux d (b • A) Z B) := by
  filter_upwards [s.time.pos,s.seed.support g.range,s.seed.links g.range,dem,test,
    screen_cont ((s.gained g.range hb).screen .out),screen_cont h]
    with j pos supp link dem test ca cb z hz l hl
  have t := Chart.domePoint_dome g.core g.range hl.small
  obtain ⟨i,k,m⟩ := axial g hl.small pos supp (link _ t.1) dem test
  exact (WaveAPI.transport_tt g.core g.range hz hl (Z l)
    (seedScreen .out (b • A)) B (ca _ t) (cb _ t) i k m).2

lemma beam_off [Transit] (g : c.Room d) {n} (h : c.pier.ScreenOK c.cost d n B) (i : Half) :
    Ev (∀ z, punct d z → ¬ c.Lane z i → ∀ θ, c.cove.stream i B (z,θ) = 0) := by
  have a := (Transit.homogeneous i g.hall.core g.range h).regular
  refine ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦ ev_imp.mpr fun o ↦ ?_
  exact a.support z hz fun v ↦ (ev_not.mp o) (g.lane_active hz v)

/-- Pressure relation for punctured-diamond feedback. -/
def Feedback (c : Spot) (d : ℝ) (A : DomeAmp) (Z : Density) (B : Screen) :=
  ∀ z, punct d z →
    lorOK (c.k.base (c.chart z)) (grad (c.cove.φ .out) (c.chart z))
      (firstHarmonic (c.cove.beam B) z) ∧
    c.cove.crossCost .out (c.cove.flash .out A) (c.cove.beam B) z =
      c.k.emission c.i Z (c.chart z)

lemma feedback [Transit] (g : c.Room d) (h : c.pier.ScreenOK c.cost d 3 B)
    (k : Ev (c.Flux d A Z B)) : Ev (c.Feedback d A Z B) := by
  filter_upwards [k,beam_off g h .out] with j t o z hz
  rw [crossCost]
  change lorOK _ _ _ ∧ intensity (c.k.base (c.chart z)) _ _ • Reduced.emit (c.k.base (c.chart z))
    (grad (c.cove.φ .out) (c.chart z)) = _
  by_cases a : ∃ l, c.k.fleet.On c.i .out l (c.chart z)
  · obtain ⟨l,a⟩ := a
    have e : grad (c.cove.φ .out) (c.chart z) = c.k.fleet.k (c.chart z) :=
      grad_congr (g.core.phase_germ a ⟨_,g.shell.dia hz.1,rfl⟩).symm
    obtain ⟨p,q⟩ := t z hz l a
    rw [e,q,g.core.emission_on _ a]
    exact ⟨p,rfl⟩
  · have off : ¬ c.Lane z .out := by rintro ⟨l,t,_⟩; exact a ⟨l,t⟩
    have h : firstHarmonic (c.cove.beam B) z = 0 := by
      rw [firstHarmonic,beam,funext (o z hz off)]
      exact harmon_zero _
    rw [h,Key.emission,ite_eq_right (fun p ↦ a ⟨_,p⟩)]
    exact ⟨.zero,by simp [intensity,pairTT]⟩

lemma edge_pressure [Transit] (g : c.Tighten d e)
    (a : c.pier.Rune c.cost d (b • A)) (k : Ev (c.Flux d (b • A) Z B)) :
    Ev (c.k.Pressure c.i e (b • c.incident A) Z (c.emit B)) := by
  filter_upwards [k,beam_off g.outer (a.screen .back) .back] with j t o x hx l hl h
  obtain ⟨z,hz,rfl⟩ := at_verge hx
  have v : c.Lane z .out := ⟨_,hl,h⟩
  have p := (g.inner.punct_lane hz.1 v).mono g.lt.le
  have o' (θ) : c.cove.flash .back (b • A) (z,θ) = 0 :=
    o z p (fun u ↦ Half.noConfusion (g.inner.core.unique_side v u)) θ
  have drop (θ) : (b • c.incident A) (c.chart z,θ) = c.cove.flash .out (b • A) (z,θ) := by
    rw [incident,← gained_edge (c:=c)]
    change c.cove.flash .back _ (c.loc (c.chart z),θ) +
      c.cove.flash .out _ (c.loc (c.chart z),θ) = _
    rw [g.inner.left hz.1, o', zero_add]
  have get (θ) : c.emit B (c.chart z,θ) = c.cove.beam B (z,θ) := by
    change c.cove.beam B (c.loc (c.chart z),θ) = _
    rw [g.inner.left hz.1]
  simp only [firstHarmonic,drop,get]
  exact t z p l hl

/-! ## Settling a pin ticket -/

variable {F w p v : Hy MeanFn} {R : Hy Res} {n : ℕ} {ψ : Hy Phases}

lemma chart_zero (c : Spot) : c.chart 0 = (c.k.fleet.node c.i).event := by
  simpa using (c.k.fleet.chart_center c.i 0).trans (c.k.fleet.center_zero c.i)

lemma Room.loc_near (g : c.Room d) {z} (hz : Polar.diamond d z)
    {x : Hy (V 4)} (h : Near (𝓝 (c.chart z)) x) : Near (𝓝 z) (c.loc x) := by
  have t : ContinuousAt c.loc (c.chart z) :=
    (g.shell.core.loc_cd (g.shell.dia hz)).continuousAt
  have u := h.map_nhds t
  rwa [g.left hz] at u

lemma Room.zero (g : c.Room d) : Polar.diamond d 0 := by
  simpa [Polar.diamond,dia,rz] using g.shell.pos

lemma Room.visit (g : c.Room d) (k : c.k.Visit c.i e δ r F w p Z) :
    c.Fields d w p := by
  refine ⟨g.clear k.regular,k.pole.axis.mono g.shell.top.le,?_⟩
  intro z hz a
  by_contra h
  have t := k.pole.tiny (c.chart z) (ev_not.mpr h)
  apply a
  rw [← c.chart_zero] at t
  exact (g.loc_near g.zero t).congr (hz.mono g.left)

lemma clears (q : c.Desk d n R F v) (g : c.Tighten d e)
    (k : c.k.Visit c.i e δ r F w p Z) (f : Ev (c.Feedback e A Z B)) :
    Ev (c.cove.ClearsPressure e A R (c.entry v w p ψ) B) := by
  filter_upwards [q.invoice (q.room.visit k) ψ,k.eqn,f] with j h k f z hz
  have ne : sp (c.loc (c.chart z)) ≠ 0 := by rw [g.inner.left hz.1]; exact rad_pos_iff.mp hz.2
  obtain ⟨l,m⟩ := f z hz
  refine ⟨l,?_⟩
  rw [h z (hz.mono g.lt.le), k (c.chart z) ⟨_,hz.1,rfl⟩ ne, m, ← add_assoc, sub_add_cancel]

/-- Pinned correction environment. -/
structure Pin (c : Spot) (d e : ℝ) (δ r : Hy ℝ) (D : Hy Control.Device)
    (A : Hy DomeAmp) (b : Hy ℝ) (n : ℕ) (bg : Hy Story)
    (R : Hy Res) (F v : Hy MeanFn) : Prop where
  supply : c.Supply δ r D A
  level : b ≲ 1
  shrinks : c.Tighten d e
  desk : c.Desk d n R F v
  built : c.pier.Built d (n+1) (b • A) bg
  high : 4 ≤ n
  even : Even n

lemma screen_lower (h : c.pier.ScreenOK c.cost d 3 B) :
    c.pier.ScreenOK c.cost d 1 B := by
  obtain ⟨m,k⟩ := h.musical
  exact ⟨⟨m,k.mono fun j u hu ↦
    ⟨(j u hu).trig,(j u hu).mean,by convert (j u hu).parity using 1; norm_num⟩⟩, h.tame,h.support⟩

lemma Feedback.mono {A : DomeAmp} {Z : Density} {B : Screen} (h : c.Feedback d A Z B)
    (le : e ≤ d) : c.Feedback e A Z B :=
  fun z hz ↦ h z (hz.mono le)

lemma pin_sum (c : Spot) (n : ℕ) (w : MeanFn) (a o : PhaseFn) (B : ℝ → Screen) :
    c.k.meanMove c.i n w a o + c.border (c.cove.replay (n-1) B) =
      c.k.pinMove c.i n w a o (fun ℓ ↦ c.emit (B ℓ)) := by
  funext t
  rw [Pi.add_apply,border_replay]
  exact Prod.ext (add_zero _) (Prod.ext (add_zero _) (zero_add _))

variable {bg : Hy Story}

/-- Response to a pin delivery once we have edited a valid entry
(and met the device demand) for its through mean and pole.
Need the prepared entry on f bigger than the actual play diamond e.
Taking the outgoing screen from the loom pin ticket, we have:
* interior win and outgoing emission;
* if dark, a win in dark mode. -/
lemma Pin.response [Reduced.PolarAPI] [Quart.Theory] [Transit] [Spindle] [Loom]
    (tag : c.Pin d e δ r D A b n bg R F v)
    {f : ℝ} (g : c.Tighten f e) (le : f ≤ d)
    (k : c.k.Visit c.i e δ r F w p Z)
    (m : c.Entry f R v w p y ψ)
    (dem : Ev (Demand D b δ r Z y)) :
    (∀ a : Hy PhaseFn, Ev (Set.EqOn (c.cove.phaseE (ψ .back)) a
        (c.k.overlap c.i e ∩ c.k.lane c.i .back 10)) →
      ∃ B : Hy (ℝ → WaveFn),
        c.k.Emits c.i e (b • c.incident A) Z B ∧
        c.Win e .pin n .a bg R (c.k.pinMove c.i n w a (c.cove.phaseE (ψ .out)) B)) ∧
    (∀ P : Hy (ℝ → Prop), Ev (Past P) → Ev (unlit f P (c.entry v w p ψ)) →
      c.DarkWin e .pin n .a bg R P) := by
  obtain ⟨j,h,t⟩ := g.split
  let x : Hy Message := Spindle.pin c.pier.bed f j n bg (c.entry v w p ψ)
  obtain ⟨test,dark⟩ := Loom.pin_ticket h.pier (tag.built.mono le) tag.high tag.even m.valid
  change c.pier.TestedPin _ _ _ _ _ _ x at test
  have flow (ℓ) := flux tag.supply t.outer tag.level (test.shower.screen ℓ) dem (test.tested ℓ)
  have key (ℓ) := feedback t.outer (test.shower.screen ℓ) (flow ℓ)
  have u := m.restriction g.lt.le
  have ticket := test.ticket g.inner.range t.lt.le
    (tag.desk.slip.mono fun i ↦ i.mono tag.shrinks.lt.le) u.phase
    (fun ℓ ↦ clears tag.desk tag.shrinks k ((key ℓ).mono fun i ↦ i.mono t.lt.le))
  refine ⟨?_,fun P hp hv ↦ ⟨_,ticket,(dark P hp hv).mono t.lt.le⟩⟩
  intro a ha
  obtain ⟨l,poly⟩ := test.shower.poly
  refine ⟨fun ℓ ↦ c.emit (x.B ℓ),
    ⟨⟨l,poly.mono fun i ↦ i.map _⟩,
      fun ℓ ↦ free_wave t (screen_lower (test.shower.screen ℓ)),
      fun ℓ ↦ edge_pressure t (tag.supply.gained t.outer.range tag.level) (flow ℓ)⟩,
    _,ticket,?_⟩
  refine (t.inner.seen (test.seen.mono t.lt.le)).trans ?_
  exact ((u.seen g.inner n ha).add (Key.Seen.refl _)).trans
    (.of_ev (.of_forall (congrFun (pin_sum ..))))

/-! ## Seam adjustment -/

variable {i : Half}

lemma Room.phase_add (g : c.Room d) {z} (hz : Polar.diamond d z) {a o : PhaseFn}
    (h : ContDiffAt ℝ ∞ a z) (k : ContDiffAt ℝ ∞ o z) :
    c.cove.phaseOp i (a+o) z = c.cove.phaseOp i a z + c.cove.phaseOp i o z := by
  let L := c.cove.phaseE
  have e : grad (L (a + o)) (c.cove.chart z) = grad (L a) (c.chart z) + grad (L o) (c.chart z) :=
    congrArg (fun p ↦ p.1.2) (jet_add (g.pull_cd hz h) (g.pull_cd hz k))
  simp only [Cove.phaseOp,Cove.D]
  rw [e,dotProduct_add,neg_add]
  rfl

lemma Room.phase_sub (g : c.Room d) {z} (hz : Polar.diamond d z) {a o : PhaseFn}
    (h : ContDiffAt ℝ ∞ a z) (k : ContDiffAt ℝ ∞ o z) :
    c.cove.phaseOp i (a-o) z = c.cove.phaseOp i a z - c.cove.phaseOp i o z := by
  rw [eq_sub_iff_add_eq,← g.phase_add (a:=a-o) hz (h.sub k) k,sub_add_cancel]

def adjust (c : Spot) (y : SkyFace) (ψ : Phases) : Phases :=
  fun i ↦ ψ i + fun z ↦ y (c.cove.origin i z)

section

variable [Passages]

namespace Entry

variable (g : c.Room d) (m : c.Entry d R v w p 0 ψ)
include g m

omit g [Passages] in
lemma quotient (i) : Axis c.cost d (fun z ↦ ψ i z / rz z) := by
  have h := m.valid.phase i
  simp only [Pi.zero_apply,sub_zero] at h
  exact h

lemma adjust (t : DomeTame c.cost d y) :
    c.Entry d R v w p y (c.adjust y ψ) := by
  refine ⟨⟨m.valid.clear,m.valid.halo,t,fun i ↦ (m.quotient i).congr ?_⟩,?_⟩
  · exact .of_forall fun z _ ↦ congrArg (· / rz z) (add_sub_cancel_right ..).symm
  refine eventually_all.mpr fun i ↦ ?_
  obtain ⟨a,b,_⟩ := Passages.shift i g.hall.core g.range t
  filter_upwards [a.smooth,b,(m.axis g i).smooth,m.phase] with j a b k f z hz
  have e := (g.phase_add (i:=i) hz.1 (k z hz) (a z hz)).trans
    ((congrArg (_ + ·) (b z hz)).trans (add_zero _))
  apply Eq.trans _ (f i z hz)
  exact congrArg₂ (·+·) e rfl

lemma delta [SeedAPI] {ψ₀ : Hy Phases} (m₀ : c.Entry d R v 0 0 0 ψ₀) :
    Ev (∀ l ∈ c.k.fleet.labels, c.k.Edible c.i (w+p) l →
      c.cove.phaseE (ψ .back) (c.k.seam c.i .back l)
        - c.cove.phaseE (ψ₀ .back) (c.k.seam c.i .back l)
        = -c.k.readShort c.i (w+p) l) := by
  have a : Axis c.cost d (fun z ↦ (ψ .back - ψ₀ .back) z / rz z) := by
    simp only [Pi.sub_apply, sub_div]
    exact (m.quotient _).sub (m₀.quotient _)
  filter_upwards [SeedAPI.read_short c.i g.core g.range a,m.phase,m₀.phase,
      (m.axis g .back).smooth,(m₀.axis g .back).smooth] with j b f f₀ h h₀
  apply b (w+p)
  intro z hz
  change c.cove.phaseOp .back _ z = -c.cove.h (c.cove.φ .back) _ (c.cove.chart z)
  rw [g.phase_sub hz.1 (h z hz) (h₀ z hz)]
  have t := f .back z hz
  have t₀ := f₀ .back z hz
  rw [eikOp,h_eq,Function.comp_apply,g.shell.left hz.1] at t t₀
  have e : (c.entry v w p ψ).u z =
      (c.entry v 0 0 ψ₀).u z + (w+p) (c.cove.chart z) := by
    change w (c.chart z) + (v z + p (c.chart z)) =
      0 + (v z + 0) + (w (c.chart z) + p (c.chart z))
    rw [add_zero,zero_add,add_left_comm]
  rw [e,map_add] at t
  rw [h_eq]
  apply (show ∀ x y r a b : ℝ, x+(a+b)=r → y+a=r → x-y = -b by
    intros; linarith) _ _ _ _ _ t t₀

end Entry

end

lemma Supply.small (s : c.Supply δ r D A) :
    Ev (∀ l ∈ Control.duty δ r, c.k.fleet.size l < 10) := by
  have h : ∀ᶠ l in 𝓝 (0 : Label), c.k.fleet.size l < 10 :=
    (c.k.fleet.cd_size (m:=∞)).continuous.continuousAt.eventually
      (gt_mem_nhds (by norm_num [Fleet.size]))
  obtain ⟨z,hz,k⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [(near_zero_iff.mpr s.time.tiny).ev (gt_mem_nhds hz),
    (near_zero_iff.mpr s.angle.tiny).ev (gt_mem_nhds hz)] with j a b l t
  apply k
  rw [dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs]
  exact ⟨t.1.trans_lt a,t.2.trans_lt b⟩

def debt (c : Spot) (a : PhaseFn) (ψ : Phases) :=
  (a - c.cove.phaseE (ψ .back)) ∘ c.k.seam c.i .back

def Assigned (c : Spot) (a : PhaseFn) (ψ : Phases) (y : SkyFace) :=
  ∀ l, c.k.fleet.size l < 10 → y (domePoint l) = c.debt a ψ l

lemma Pin.demand [Passages] [SeedAPI] (tag : c.Pin d e δ r D A b n bg R F v)
    {ψ₀ : Hy Phases} {a : Hy PhaseFn}
    (m : c.Entry d R v w p 0 ψ) (m₀ : c.Entry d R v 0 0 0 ψ₀)
    (k : c.k.Visit c.i e δ r F w p Z)
    (h : Ev (D.Demands b δ r Z (c.debt a ψ₀ + c.k.readShort c.i (w+p))))
    (u : Ev (c.Assigned a ψ y)) :
    Ev (Demand D b δ r Z y) := by
  filter_upwards [m.delta tag.desk.room m₀,k.edible,k.pole.edible,h,u,tag.supply.small]
    with j t ew ep h u s
  apply h.congr
  intro l hl
  have r := t l ((s l hl).trans (by norm_num)) ((ew l hl).add (ep l hl))
  rw [Function.comp_apply,u l (s l hl)]
  simp only [debt,Pi.add_apply,Function.comp_apply,Pi.sub_apply]
  linarith

variable {S : Hy View}

/-- The adjustment settles the phase debt along the incoming seam. -/
lemma Room.adjust_incoming (g : c.Room e) {a : Hy PhaseFn} (h : Ev (c.Assigned a ψ y))
    (ha : c.k.PhaseAt c.i e S .back w a)
    (k : c.k.PhaseAt c.i e S .back w (c.cove.phaseE (c.adjust y ψ .back))) :
    Ev (Set.EqOn (c.cove.phaseE (c.adjust y ψ .back)) a
      (c.k.overlap c.i e ∩ c.k.lane c.i .back 10)) := by
  refine g.core.phase_unique g.range k.regular ha.regular ?_ ?_
  · exact (k.eqn.and ha.eqn).mono fun j x hx ↦
      add_right_cancel ((j.1 x hx).trans (j.2 x hx).symm)
  · filter_upwards [h] with j u l hl
    let x := c.k.seam c.i .back l
    have lab : l ∈ c.k.fleet.labels := hl.trans (by norm_num)
    have t : c.cove.origin .back (c.loc x) = domePoint l :=
      Chart.origin_eq g.core g.range (g.core.seam_overlap c.i .back g.range lab).1
        (g.core.seam_on c.i .back lab)
    change c.cove.phaseE (ψ .back) x + y (c.cove.origin .back (c.loc x)) = a x
    rw [t,u l hl]
    exact add_sub_cancel _ _

/-- A through-source desk that is shut at every time. We can send both
first through-source and provisional phase identically zero. -/
lemma Desk.clear (q : c.Desk d n R F v) (dark : ∀ τ : Hy ℝ, c.Shut d R F v τ) :
    Ev (F = 0) ∧ c.Entry d R v 0 0 0 0 := by
  constructor
  · have h : Ev (∀ τ, ∀ x : V 4, x 0 ≤ τ → F x = 0) :=
      ev_forall.mpr fun τ ↦ (dark τ).dark
    exact h.mono fun j ↦ funext fun x ↦ j _ x le_rfl
  refine ⟨⟨fun _ _ ↦ .zero, halo_add q.halo halo_zero, fun _ _ ↦ .zero,
    fun _ ↦ ?_⟩, ?_⟩
  · change Axis _ _ (fun z ↦ (0 - 0) / rz z)
    simp only [sub_self,zero_div]
    exact .zero
  have h : Ev (∀ τ, billMuted d (c.cut τ) R ∧ darkMean d (c.cut τ) v) :=
    ev_forall.mpr fun τ ↦ (dark τ).muted.and (dark τ).halo
  filter_upwards [h] with j k i z hz
  have cut := (q.room.cut_iff hz.1).mpr le_rfl
  have e : grad 0 (c.cove.chart z) = 0 := congrArg Prod.fst (jCov_zero _)
  change c.cove.D _ 0 _ + c.cove.h _ _ _ = _
  rw [Cove.D,e,dotProduct_zero,neg_zero,zero_add,(k _).1.1 i z hz cut,neg_zero]
  apply c.cove.h_vanish
  change 0 + (v (c.loc (c.chart z)) + 0) = 0
  rw [q.room.left hz.1,(k _).2 z hz.1 cut,add_zero,add_zero]

lemma Pin.play [Passages] [SeedAPI] [Tram] [Transit]
    [Reduced.PolarAPI] [Quart.Theory] [Spindle] [Loom]
    (tag : c.Pin d e δ r D A b n bg R F v) (s : Ev (c.Read e R S)) {job : Role}
    (clear : c.k.Clear c.i n job → ∀ τ : Hy ℝ, c.Shut d R F v τ) :
    c.k.IPin c.i e n job (b • c.incident A) (c.k.receipt c.i δ r D b) S
      (c.Win e .pin n .a bg R) := by
  have g := tag.shrinks
  obtain ⟨ψ₀,m₀,cl⟩ : ∃ ψ₀ : Hy Phases, c.Entry d R v 0 0 0 ψ₀ ∧
      (c.k.Clear c.i n job → Ev (F = 0 ∧ c.cove.phaseE (ψ₀ .back) = 0)) := by
    by_cases h : c.k.Clear c.i n job
    · have t := tag.desk.clear (clear h)
      exact ⟨_,t.2,fun _ ↦ t.1.and (.of_forall rfl)⟩
    · exact ⟨_,tag.desk.write .zero,by simp [h]⟩
  refine ⟨_,_,tag.desk.send g s,m₀.edge g s .back,cl,?_⟩
  intro l recp ha
  obtain ⟨p,k,t⟩ := recp
  have m := tag.desk.write (g.outer.visit k)
  obtain ⟨y,h,u⟩ := PhaseAPI.offset g.outer.core g.outer.range g.inner.range
    (m.axis g.outer .back) ha.regular
  have j := m.adjust g.outer h
  have a := g.inner.adjust_incoming u ha (j.edge g s .back)
  obtain ⟨B,h,k⟩ := (tag.response g le_rfl k j (tag.demand (a:=l.ψ) m m₀ k t u)).1 _ a
  exact ⟨_,_,j.edge g s .out,h,k⟩

/-! ## A pin in the dark -/

abbrev Moment (c : Spot) (τ : Hy ℝ) := Near (𝓝 (c.k.fleet.node c.i).time) τ

lemma Core.early (g : c.Core) (near : c.Moment τ) :
    Ev (c.cut τ (-2*c.k.fleet.L)) := by
  have t : |-2*c.k.fleet.L| < c.k.fleet.maxT := by
    apply abs_lt.mpr
    unfold Fleet.maxT
    constructor <;> linarith [g.pos]
  have k : c.k.fleet.clock c.i (-2*c.k.fleet.L) < c.k.fleet.clock c.i 0 :=
    g.geometry.clock_mono _ (abs_lt.mp t)
      ⟨neg_neg_of_pos (lt_of_le_of_lt (abs_nonneg _) t),
        lt_of_le_of_lt (abs_nonneg _) t⟩ (by linarith [g.pos])
  exact (near.ev (le_mem_nhds (k.trans_eq (Node.stamp_zero ..)))).mono
    fun j ↦ (g.cut_iff t).mpr j

def ClosedPair (τ : ℝ) (w p : MeanFn) :=
  ∀ x : V 4, x 0 ≤ τ → w x = 0 ∧ p x = 0

lemma Shut.blacked (g : c.Room d) (s : c.Shut d R F v τ)
    (h : Ev (ClosedPair τ w p)) :
    Ev (darkMean d (c.cut τ) (c.charted w) ∧
      darkMean d (c.cut τ) (v + c.charted p) ∧
      ∀ i, darkPhase d (c.cut τ) (c.drive R (c.entry v w p 0).u i)) := by
  filter_upwards [s.muted,s.halo,h] with j t l h
  have b (z) (hz : Polar.diamond d z) (k : c.cut τ (z 0)) := h _ ((g.cut_iff hz).mp k)
  refine ⟨fun z hz k ↦ (b z hz k).1,?_,?_⟩
  · intro z hz k
    rw [Pi.add_apply,l z hz k,zero_add]
    exact (b z hz k).2
  · intro i z hz k
    rw [drive,h_eq,Function.comp_apply,g.left hz.1,t.1 i z hz k]
    have e : (c.entry v w p 0).u z = 0 := by
      change w (c.chart z) + (v z + p (c.chart z)) = _
      rw [(b z hz.1 k).1,(b z hz.1 k).2,l z hz.1 k,zero_add,zero_add]
    rw [e,map_zero,neg_zero,sub_zero]

lemma Desk.shade [Passages] [PhaseAPI] (q : c.Desk d n R F v) (g : c.Tighten d e)
    (near : c.Moment τ) (s : c.Shut d R F v τ)
    (f : c.Fields d w p) (k : Ev (ClosedPair τ w p)) :
    let ψ : Hy Phases := c.write d R v w p
    ∃ y : Hy SkyFace, DomeTame c.cost e y ∧ Ev (
      c.Assigned 0 ψ y ∧
      (∀ u, Dome e u → c.cut τ u.1 → y u = 0) ∧
      unlit e (c.cut τ) (c.entry v w p (c.adjust y ψ))) := by
  intro ψ
  have t := s.blacked g.outer k
  have follow (i) := Passages.solve i q.room.hall.core q.room.range (q.drive f i)
  obtain ⟨y,hy,h⟩ := PhaseAPI.pocket q.room.core q.room.range g.inner.range g.lt
    ((q.write f).quotient .back)
  have k₀ := (Passages.shift .out g.inner.hall.core g.inner.range hy).2.2.2.1 rfl
  refine ⟨_,hy,?_⟩
  filter_upwards [t,(follow .back).2.1,(follow .out).2.2 rfl,q.room.core.early near,h,k₀]
    with j t b o l h k₀
  have past := c.cut_past τ
  obtain ⟨hx,dark,seam⟩ := h _ past l (fun z hz k ↦ (b z hz).trans (t.2.2 _ z hz k))
  refine ⟨?_,hx,fun z hz ↦ t.1 z (hz.mono g.lt.le),
    fun z hz ↦ t.2.1 z (hz.mono g.lt.le),?_⟩
  · intro l hl
    rw [debt,zero_sub]
    exact seam l (hl.trans (by norm_num))
  · intro i z hz k
    cases i
    · exact (congrArg₂ (·+·) (o _ past (t.2.2 _) z (hz.mono g.lt.le) k)
        (k₀ _ past hx z hz k)).trans (zero_add _)
    · exact dark z hz k

lemma offset [Passages] [Tram] (g : c.Room d) (h : Axis c.cost d (ψ .back)) :
    Control.Offset c.cost (c.debt 0 ψ) := by
  intro l hl
  have k : Ev (c.k.fleet.size l < 12) :=
    (hl.map_nhds (c.k.fleet.cd_size (m:=∞)).continuous.continuousAt).ev
      (gt_mem_nhds (by norm_num [Fleet.size]))
  simp only [debt,zero_sub]
  exact (PhaseAPI.section_tame _ _ g.core g.range h l k).neg

lemma Pin.night [Passages] [SeedAPI] [Tram] [Transit] [PhaseAPI]
    [Reduced.PolarAPI] [Quart.Theory] [Spindle] [Loom]
    (tag : c.Pin d e δ r D A b n bg R F v)
    (near : c.Moment τ) (s : c.Shut d R F v τ) (hb : Ev (|b| ≤ 8)) :
    c.DarkWin e .pin n .a bg R (c.cut τ) := by
  have m₀ := tag.desk.write .zero
  let ψ₀ : Hy Phases := c.write d R v 0 0
  have g := tag.shrinks
  have dark : Ev (∀ l ∈ Control.duty δ r, c.k.fleet.clock c.i l.1 ≤ τ →
      c.debt 0 ψ₀ l = 0) := by
    obtain ⟨y,_,shade⟩ := tag.desk.shade g near s .zero (.of_forall fun _ _ ↦ ⟨rfl,rfl⟩)
    filter_upwards [shade,tag.supply.small] with j t a l hl k
    have b := Chart.domePoint_dome tag.supply.core g.inner.range
      (show l ∈ c.k.fleet.labels from (a l hl).trans (by norm_num))
    exact (t.1 l (a l hl)).symm.trans (t.2.1 _ b ⟨_,b.1.trans g.inner.shell.top,le_rfl,k⟩)
  obtain ⟨w,p,Z,k,u,_,dem⟩ := tag.supply.pocket _ g.inner.range _ _ hb near
    _ tag.desk.regular tag.desk.support s.dark _ (offset g.outer (m₀.axis g.outer .back)) dark
  have f := g.outer.visit k
  have m := tag.desk.write f
  obtain ⟨_,g',t⟩ := g.split
  obtain ⟨y,hy,h⟩ := tag.desk.shade g' near s f u
  have entry := (m.restriction g'.lt.le).adjust t.outer hy
  have demand := tag.demand (a:=0) m m₀ k dem (h.mono fun j ↦ j.1)
  exact (tag.response t g'.lt.le k entry demand).2 _
    (.of_forall (c.cut_past τ)) (h.mono fun j ↦ j.2.2)

/-! ## Complete cell sessions -/

variable {job : Role} {H : Hy Story} {s : Stage}

lemma Start.pin {j} (h : c.Start d job n .a A bg H) (he : Even n)
    (inp : c.Supply δ r D A) (l : job.gain ≲ 1)
    (g : c.Tighten j e) (le : j ≤ d) (q : c.Desk j n R F v) (hk : job.kind = .pin) :
    c.Pin j e δ r D A job.gain n bg R F v :=
  ⟨inp,l,g,q,(h.built (by rw [hk]; simp)).mono le,h.run.pin hk,he⟩

variable [Reduced.ReducedAPI] [Spindle] [Loom]
  [Transit] [Tram] [Passages] [SeedAPI] [Reduced.PolarAPI] [Quart.Theory]

lemma Start.full (h : c.Start d job n s A bg H) (g : c.Tighten d e)
    (inp : c.Supply δ r D A) (l : job.gain ≲ 1)
    {ρ : Receipt} (hr : job.kind = .pin → ρ = c.k.receipt c.i δ r D job.gain)
    (init : job.kind = .pin → n = job.kind.start → s = .a → Ev (H = 0)) :
    c.Round e job n s A bg H ρ := by
  cases s with
  | c => exact h.round_c g
  | b => exact h.round_b g
  | a =>
    have hs : Stage.a ≠ .c := by simp
    refine h.games g hs fun ℓ ↦ ?_
    have x := h.run.toTrial.canvas_fit
    rw [Key.IGame]
    split
    · next he =>
      obtain ⟨_,g',t⟩ := g.split
      obtain ⟨_,_,q,shut⟩ := h.desk g'
        (fun _ ↦ (inp.rune g.outer.range).smul (c.freq.slim.of_bound l)) ℓ
      split
      · next hk =>
        rw [hr hk,hk]
        refine (h.pin he inp l t g'.lt.le q hk).play (h.read g hs ℓ)
          (fun h τ ↦ shut τ ⟨by rw [hk]; simp, .of_forall (c.cut_past τ), ?_, ?_⟩)
        · exact h.2.mono fun hh z hz _ ↦ hh
            (c.k.fleet.diamond_mono _ g.outer.range.2.le ⟨_,hz,rfl⟩)
        · filter_upwards [init hk (by rw [hk]; exact h.1) rfl] with j z
          rw [z]
          exact fun _ _ _ _ _ ↦ ⟨rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩
      · exact free_game t q (h.read g hs ℓ) (x.mono g.lt.le) h.run.row he
    · next hn => exact (trivial_win g x (h.sample g.outer hs ℓ)
        (.inl ⟨rfl,Nat.not_even_iff_odd.mp hn⟩)).1

lemma Start.dusk [PhaseAPI] (h : c.Start d job n s A bg H) (g : c.Tighten d e)
    (inp : c.Supply δ r D A) (l : job.gain ≲ 1)
    (hb : Ev (|job.gain| ≤ 8)) (hk : job.kind = .pin) (near : c.Moment τ)
    (black : c.pier.Blackout d job.kind job.force (c.cut τ) H) :
    c.Night e job n s A bg H (c.cut τ) := by
  cases s with
  | c => exact h.night_c g black
  | b => exact h.night_b g black (inp.core.early near)
  | a =>
    have hs : Stage.a ≠ .c := by simp
    refine h.night g hs fun ℓ ↦ ?_
    rcases Nat.even_or_odd n with he|ho
    · obtain ⟨_,g',t⟩ := g.split
      obtain ⟨_,_,q,j⟩ := h.desk g'
        (fun _ ↦ (inp.rune g.outer.range).smul (c.freq.slim.of_bound l)) ℓ
      rw [hk]
      exact (h.pin he inp l t g'.lt.le q hk).night near (j τ black) hb
    · exact (trivial_win g h.run.toTrial.canvas_fit (h.sample g.outer hs ℓ) (.inl ⟨rfl,ho⟩)).2 _

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {α : P →L[ℝ] ℝ} {nl : Hy P → Role}
  (inp : c.Supply δ r D A) (u : Tune α nl)
include inp u

lemma builds : (c.cell A α).Builds c.k c.i (c.incident A) nl where
  laws := sheet_laws inp u
  kick hd l := kick inp hd (u.nonlinear _) (u.level l)
  plays := by
    intro _ _ _ _ _ pt _ hn l t h
    have k := u.nonlinear pt
    refine (Start.full ⟨h hn,fun i ↦ (i k).elim⟩ (inp.core.tighten t) inp (u.level l) ?_
      (by rw [k]; simp)).plays α
    rw [k]; simp

lemma responds {t} (v : c.Solo α t job) :
    (c.cell A α).Responds c.k c.i (c.incident A) nl t job
      (c.k.receipt c.i δ r D job.gain) where
  laws := thread_laws inp.core u v
  plays hn te hb h init := by
    have k := (start_two v.kind).trans hn
    exact (Start.full ⟨h k,fun _ ↦ v.built u (by omega) hb⟩
      (inp.core.tighten te) inp v.level (fun _ ↦ rfl) (fun _ ↦ init)).plays α

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop.Spot
