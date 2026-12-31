module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.DynamicsStatement
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Orbit
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Dyn.Solver.SimultaneousNodeSolution
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Dyn.Current.Shader

/-!
# Assembling the folding dynamics

## Folding seams

The same physical fields (including tags) are obtained at a seam from
either side of the transfer. Recall that the chart on one side can
continue around holes that are not covered by the other chart.

On clear labels of the departing node:
* clearance is preserved through the fold;
* registration intertwines the fold exactly since it is vertically
  affine there (including on the small segment of registration if
  the displacement is nonzero);
* at the flat seam the tangent is the spin and the vorticity coefficient
  is exactly preserved by the normalized primitive rule.

For other clear labels of the destination we also need that they
represent **zero** fields. The vertical derivative rule on the
primitive still applies (vacancy); and the sites are not covered by
clear labels of the departing node, by injectivity modulo deck.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.FoldingLayer.Dyn.Current
open Analysis.AsymptoticField Set Filter
open scoped FastCol Matrix

variable [Scale] [Params] [Setup]

abbrev Record := (AsymptoticVector3 × AsymptoticVector3 × 𝓡) × 𝓡 × AsymptoticVector3

def site (i : 𝓡) (u : State) : Lab → AsymptoticVector3 :=
  route.place i ∘ slide (u.get .eta)

/-- Expected physical fields at y when given by label x. -/
def reading (i : 𝓡) (u : State) (x : Lab) (y : AsymptoticVector3) : Record :=
  (((u.sample i).vort route i x • O2.spin y, u x (.ink .g) • O2.spin y, u x (.ink .a)),
    u x (.ink .flag), u x (.ink .radius) • circle (x 1) + u x (.ink .height) • asymptoticUnitVec 2)

structure Portrait (s : Scene) (i : 𝓡) (u : State) : Prop where
  cover {y} (hy : observe s y ≠ 0) : ∃ x, 2 ≤ route.level i x ∧ site i u x = y
  eval {x} (hx : 2 ≤ route.level i x) :
    observe s (site i u x) = reading i u x (site i u x)

theorem Portrait.unique {s s' i u} (h : Portrait s i u) (h' : Portrait s' i u) :
    raw s = raw s' ∧ tag s = tag s' := by
  have e y : observe s y = observe s' y := by
    by_cases hx : ∃ x, 2 ≤ route.level i x ∧ site i u x = y
    · obtain ⟨x, hx, rfl⟩ := hx
      exact (h.eval hx).trans (h'.eval hx).symm
    · exact (not_ne_iff.mp (mt h.cover hx)).trans (not_ne_iff.mp (mt h'.cover hx)).symm
  exact ⟨funext fun y => congrArg Prod.fst (e y), funext fun y => congrArg Prod.snd (e y)⟩

theorem Portrait.rep {s i u} (h : Portrait s i u) :
    (u.sample i).Represents route i (raw s) where
  cover _ hy := h.cover fun e => hy (congrArg Prod.fst e)
  vort hx := congrArg (·.1.1) (h.eval hx)
  tangent hx := congrArg (·.1.2.1) (h.eval hx)
  weight hx := congrArg (·.1.2.2) (h.eval hx)

lemma vort_eq (i) (u : State) (x) :
    (u.sample i).vort route i x =
      ((route.q i)⁻¹ * vv (u.get .mer) x) /
        (route.J * route.lam i * (1 + vv (u.get .eta) x)) := by
  unfold Sample.vort
  exact congrArg (· / _) (congrFun (Solver.D_smul (f := u.get .mer) (route.q i)⁻¹ 2) x)

/-- The vertical derivative in vorticity, normalized by the unfolding speed. -/
lemma vort_speed (i) (u : State) (x) :
    (u.sample i).vort route i x =
      vv (u.get .mer) x / speed i * ps 1 / (route.J * (1 + vv (u.get .eta) x)) := by
  have h : ps 1 ≠ 0 := (cpowN_pos _).ne'
  rw [vort_eq, speed, Route.rate, ← div_div _ _ (ps 1), div_mul_cancel₀ _ h,
    inv_mul_eq_div, div_div, div_div, mul_comm route.J (route.lam i),
    mul_assoc, mul_assoc]

lemma reading_zero {i u} (hu : Narrow i u) {x} (hx : route.level i x < 60) (y) :
    reading i u x y = 0 := by
  have z : vv (u.get .mer) x = 0 := (Solver.vacant hu hx).2.1
  simp only [reading, vort_eq, z, mul_zero, zero_div, hu.supp_ink hx, zero_smul, add_zero]; rfl

/-! ### Reading a flat state -/

omit [Params] [Setup] in
lemma slide_angle {u : State} (h : u.Flat) (x : Lab) (θ : 𝓡) :
    slide (u.get .eta) (x + θ • asymptoticUnitVec 1) =
      slide (u.get .eta) x + θ • asymptoticUnitVec 1 := by
  rw [slide, slide, h.axis]
  exact add_right_comm ..

section

lemma flat_omega {s} (hs : Scene.Ready s) (hf : s.u.Flat) {x}
    (hw : side s x = (2 * cpi) • O2.spin (Z s x)) :
    (q s)⁻¹ • omega s x = (s.u.sample s.i).vort route s.i x • O2.spin (Z s x) := by
  have e : curl s x = vv (s.u.get .mer) x • asymptoticUnitVec 1 :=
    Solver.curl_flat hf (hs.box.con .mer).reg x
  rw [omega_eq hs, e, Matrix.mulVec_smul, DZ_side, hw, smul_smul, smul_smul, smul_smul, vort_eq]
  congr 1
  have aux (a b c d e : 𝓡) (hc : c ≠ 0) :
      a * (c * d * e)⁻¹ * b * c = a * b / (d * e) := by
    rw [mul_assoc c, mul_comm c, mul_inv, mul_right_comm _ b, mul_assoc _ _ c,
      mul_assoc _ _ c, inv_mul_cancel₀ hc, mul_one, mul_right_comm, div_eq_mul_inv]
  exact aux _ _ _ _ _ (by simp)

lemma flat_strand {s : Scene} (hf : s.u.Flat) {x}
    (hw : side s x = (2 * cpi) • O2.spin (Z s x)) :
    strand s x = O2.spin (Z s x) := by
  have t : tilt s = 0 := hf.zero .tilt rfl
  have o : offset s = 0 := hf.zero .offset rfl
  have a : azimuth s x = 1 := by simp [azimuth, t, around, o, cv]
  rw [strand, along, a, t, Pi.zero_apply, zero_smul, zero_add, one_smul, ← side, hw, smul_smul,
    radian, inv_mul_cancel₀ (by simp), one_smul]

variable [FarApart]

/-- Whenever placements follow an angle through a node. -/
lemma flat_reading {s} (hs : Scene.Ready s) (hf : s.u.Flat) {x}
    (hx : 1 ≤ level s x)
    {j} (hj : j ∈ route.nodes) (z : Lab)
    (h : ∀ θ : 𝓡, Z s (x + θ • asymptoticUnitVec 1) = route.place j (z + θ • asymptoticUnitVec 1)) :
    observe s (Z s x) = reading s.i s.u x (Z s x) := by
  have e : Z s x = route.place j z := by simpa using h 0
  have w : side s x = (2 * cpi) • O2.spin (Z s x) := by
    have d := hasDerivAt_dirDerivWithin_line (x := x)
      ((regular_Z hs).regAt univ_mem).diff (asymptoticUnitVec 1)
    rw [funext h, dirDerivWithin_univ] at d
    rw [e, ← (routeGood.node hj).dirDerivWithin_place_spin]
    exact d.unique (hasDerivAt_dirDerivWithin_line
      ((routeGood.node hj).regular_place.regAt univ_mem).diff _)
  have o : offset s = 0 := hf.zero .offset rfl
  rw [observe_eval hs hx, flat_omega hs hf w, masked, flat_strand hf w, tagged,
    geoAngle, o, Pi.zero_apply, add_zero]
  rfl

theorem portrait_enter {s} (hs : Scene.Ready s) (hf : s.u.Flat)
    (e : s.place = route.place s.i) :
    Portrait s s.i s.u := by
  have z (x) : Z s x = site s.i s.u x := congrFun e _
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := cover hs hy
    exact ⟨x, le_trans (by norm_num) hx, (z x).symm⟩
  · intro x hx
    rw [← z]
    refine flat_reading hs hf (one_le_two.trans hx) hs.node (slide (s.u.get .eta) x) ?_
    intro θ
    rw [z, site, Function.comp_apply, slide_angle hf]

end

/-! ### Between nodes -/

section
variable {i : 𝓡} (hi : i ∈ route.steps)
include hi

lemma reading_transfer {u} (hu : Narrow i u) (x y) :
    reading (i + 1) (Solver.pass i (i + 1) u) (route.fwd i x) y = reading i u x y := by
  have a := Route.src hi
  have b := Route.dst hi
  have ab : i ≤ i + 1 := le_add_of_nonneg_right zero_le_one
  have eq : ((Solver.pass i (i + 1) u).sample (i + 1)).vort route (i + 1) (route.fwd i x) =
      (u.sample i).vort route i x := by
    rw [vort_speed, vort_speed,
      Solver.vertical_eta a b ab hu, Solver.vertical_mer a b ab hu, Solver.pull_fwd hi,
      mul_comm _ (vv (u.get .mer) x), ← mul_div_assoc, div_right_comm _ (speed i),
      mul_div_cancel_right₀ _ (speed_ne b)]
  have t : route.fwd i x 1 = x 1 := by simp [Route.fwd, cyl]
  simp only [reading, eq, Solver.pass_fwd hi, Solver.factor, reduceCtorEq, ite_false, t, one_mul]

lemma clear_fwd {x} (hx : 2 ≤ route.level i x) : 2 ≤ route.level (i + 1) (route.fwd i x) :=
  Setup.good.clear (Route.src hi) (Route.dst hi) (le_add_of_nonneg_right zero_le_one)
    ⟨le_rfl, by norm_num⟩ ((Solver.pull_fwd hi x).symm ▸ hx)

lemma vertical_fwd {x} (hx : 2 ≤ route.level i x) :
    fderiv 𝓡 (route.fwd i) x (asymptoticUnitVec 2) =
      (speed i / speed (i + 1)) • asymptoticUnitVec 2 := by
  have e : speed (i + 1) = speed i * route.B i / route.c i := routeGood.rate_step (ps 1) hi
  change vv _ x = _
  have h := routeGood.step hi
  rw [h.vertical, h.jac_clear (routeGood.node (Route.src hi)) (one_le_two.trans hx),
    e, div_div_eq_mul_div, mul_div_mul_left _ _ (speed_ne (Route.src hi))]

/-- Slide conjugacy. On low labels this is also true: registration there is trivial. -/
lemma slide_transfer {u v} (hu : Narrow i u) (h : v = Solver.pass i (i + 1) u) (x) :
    route.fwd i (slide (u.get .eta) x) = slide (v.get .eta) (route.fwd i x) := by
  have e : v.get .eta (route.fwd i x) = (speed i / speed (i + 1)) * u.get .eta x := by
    rw [h]; exact Solver.pass_fwd hi u x .eta
  change _ = _ + (v.get .eta _) • _
  rw [e]
  rcases lt_or_ge (route.level i x) 8 with hx | hx
  · simp [slide, State.get, hu.supp_eta hx]
  rw [← sub_eq_iff_eq_add', ← sub_eq_zero, ← norm_le_zero_iff]
  refine (routeGood.step hi).regular_fwd.approx_sub isOpen_univ (fun _ _ => trivial) ?_
  intro t ht
  have hc := (registration (Route.src hi) hu).close x
  let z := x + t • (slide (u.get .eta) x - x)
  have hz : ‖z - x‖ < 1 := by
    rw [add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using norm_mono ht.1 ht.2)).trans_lt hc
  have high : 2 < route.level i z :=
    (routeGood.chart (Route.src hi)).move' hz (le_trans (by norm_num) hx)
  change ‖dirDerivWithin _ _ _ z - _‖ ≤ _
  rw [dirDerivWithin_univ, slide, add_sub_cancel_left, map_smul, vertical_fwd hi high.le, smul_smul,
    mul_comm (u.get .eta x), sub_self, norm_zero]

/-- Two clear labels at the destination giving the same site must
come from labels with identical clearance. -/
lemma site_inj {v} (hv : Narrow (i + 1) v) {x x'}
    (hx : 2 ≤ route.level (i + 1) (route.fwd i x))
    (hx' : 2 ≤ route.level (i + 1) (route.fwd i x'))
    (he : site (i + 1) v (route.fwd i x) = site (i + 1) v (route.fwd i x')) :
    route.level i x = route.level i x' := by
  have a := Route.src hi
  have b := Route.dst hi
  have hc := (registration b hv).register (routeGood.chart b).good
    (fun _ h => hv.supp_eta h)
  have hp : Per (route.level i ∘ tube.pull i (i + 1)) :=
    fun _ _ ht => (routeGood.node a).per_level.sub (Setup.good.periodic a b _ ht)
  rw [← Solver.pull_fwd hi x, ← Solver.pull_fwd hi x']
  rcases hc.inj (one_le_two.trans hx) (one_le_two.trans hx') he with h | h
  · exact hp.sub h
  · refine (hp.sub h).trans ?_
    rw [Function.comp_apply, Setup.good.neg a b, (routeGood.node a).even_level]

end

theorem portrait_finish [FarApart]
    {s} (hs : Scene.Ready s) (hf : s.u.Flat)
    (e : ∀ x, 1 ≤ level s x → s.place x = route.place (s.i + 1) (route.fwd s.i x))
    {v} (h : v = Solver.pass s.i (s.i + 1) s.u) (hv : Narrow (s.i + 1) v) :
    Portrait s (s.i + 1) v := by
  have a := hs.node
  have b := Route.dst hs.step

  have pre {x} (hx : 2 ≤ route.level s.i x) :
      Z s x = route.place (s.i + 1) (route.fwd s.i (slide (s.u.get .eta) x)) :=
    e _ ((regist hs).clear (routeGood.chart a).toShape
      (fun _ h => hs.box.supp_eta h) (one_le_two.trans hx))
  have eq {x} (hx : 2 ≤ route.level s.i x) : Z s x =
      site (s.i + 1) v (route.fwd s.i x) := by
    rw [pre hx, slide_transfer hs.step hs.box h]; rfl
  have cov {y} (hy : observe s y ≠ 0) : ∃ x, 2 ≤ route.level s.i x ∧
      site (s.i + 1) v (route.fwd s.i x) = y := by
    obtain ⟨x, hx, rfl⟩ := cover hs hy
    have hx' : 2 ≤ route.level s.i x := le_trans (by norm_num) hx
    exact ⟨x, hx', (eq hx').symm⟩

  refine ⟨fun hy => ?_, fun {z} hz => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := cov hy
    exact ⟨_, clear_fwd hs.step hx, rfl⟩
  obtain ⟨x, rfl⟩ : ∃ x, route.fwd s.i x = z := ⟨_, Solver.fwd_pull hs.step z⟩
  have transfer (y) : reading (s.i + 1) v (route.fwd s.i x) y = reading s.i s.u x y := by
    rw [h, reading_transfer hs.step hs.box]
  rw [transfer]
  rcases le_or_gt 2 (route.level s.i x) with hx | hx
  · rw [← eq hx]
    refine flat_reading hs hf (one_le_two.trans hx) b
      (route.fwd s.i (slide (s.u.get .eta) x)) ?_
    intro θ
    rw [pre (by rwa [route.axis_level]), slide_angle hf,
      ← Setup.good.pull_succ hs.step, Setup.good.theta b a]
  · rw [reading_zero hs.box (hx.trans (by norm_num))]
    by_contra ho
    obtain ⟨x', hx', he⟩ := cov ho
    exact hx.not_ge ((site_inj hs.step hv (clear_fwd hs.step hx') hz he) ▸ hx')

/-!
## Seed for the folding dynamics

Enrich the input sample with tag fields: flag high clearance
(including the physical support at entry), and store flagged
cylindrical radius and height, so that with the angle we recover
a tag field equal to flag times position at entry.
-/

/-- Placement at angle zero. -/
def post (x : Lab) := revolve (route.Y 0 (foot x)) 0

def flag := (route.chart 0).mask 64

def peg (s : Start) (x : Lab) :=
  flag x • post (slide s.sample.eta x)

def seed (s : Start) : State := fun x => fun
  | .eta => s.sample.eta x
  | .mer => s.sample.alpha x
  | .ink .a => s.sample.a x
  | .ink .g => s.sample.g x
  | .ink .flag => flag x
  | .ink .radius => peg s x 0
  | .ink .height => peg s x 2
  | .ang | .tilt | .offset => 0

lemma sample_seed (s) : (seed s).sample 0 = s.sample := by
  rw [State.sample, routeGood.q_zero, inv_one, one_smul]
  rfl

lemma first_node : route.At 0 := routeGood.node routeGood.zero_node
lemma shape : (route.chart 0).Shape := (routeGood.chart routeGood.zero_node).toShape

lemma regular_post : Regular post :=
  reg_revolve (first_node.Y_regular.after (RegularOn.id.clm foot)) (.const _)
    (fun _ _ => first_node.area_pos _)

lemma jet_post (x) : JetBound {v | ‖v‖ ≤ 1} post x 1 :=
  first_node.jet_place_angle (.const 0 (by simp))

lemma per_post : Per post := by
  intro x k hk
  rw [post, post, map_add, first_node.Y_deck _ hk.1]

lemma axis_flag : Axisym flag := by
  intro x θ
  change cstep (route.level 0 _ - _) = _
  rw [route.axis_level]; rfl

lemma con_flag : tube.Layer 0 flag 1 :=
  con_of_cjet (frame routeGood.zero_node) (shape.regular_mask _) (shape.per_mask _) (shape.jet_mask _)

lemma even_flag (x) : flag (blink x) = flag x := shape.even_mask _ _

section
variable {s} (h : Start.Valid s tube σ)
include h

lemma con_eta : tube.Layer 0 s.sample.eta 1 :=
  h.profile.eta.mono (by simpa using Setup.small.le)

lemma con_peg : Con (tube.b 0) (speed 0) (peg s) 1 :=
  (con_flag.smul (con_slide (frame routeGood.zero_node) (con_eta h)
    regular_post per_post jet_post)).mono (by simp)

lemma even_peg (x) : peg s (blink x) = peg s x := by
  have e : slide s.sample.eta (blink x) = blink (slide s.sample.eta x) := by
    simp [slide, h.profile.odd_eta]
  rw [peg, peg, e, even_flag, post, post, foot_blink, first_node.Y_even]

lemma axis_peg : Axisym (peg s) := by
  intro x θ
  simp only [peg, axis_flag x, post, slide, h.profile.ax_eta x, map_add, map_smul, foot_ce1,
    smul_zero, add_zero]

lemma flat_seed : (seed s).Flat where
  axis
    | .eta => h.profile.ax_eta
    | .mer => h.profile.ax_alpha
    | .ink .a => h.profile.ax_a
    | .ink .g => h.profile.ax_g
    | .ink .flag => axis_flag
    | .ink .radius => fun x θ => congrFun (axis_peg h x θ) 0
    | .ink .height => fun x θ => congrFun (axis_peg h x θ) 2
    | .ang | .tilt | .offset => fun _ _ => rfl
  zero k hk := by cases k <;> first | rfl | contradiction

lemma layer_seed (k) :
    tube.Layer 0 ((seed s).get k) (cost 0 k) := match k with
  | .eta => h.profile.eta.mono (by simp [cost, routeGood.q_zero])
  | .mer => h.profile.alpha
  | .ink .a => h.profile.a
  | .ink .g => h.profile.g
  | .ink .flag => con_flag
  | .ink .radius => (con_peg h).apply 0
  | .ink .height => (con_peg h).apply 2
  | .ang | .tilt | .offset => Con.zero.mono (cost_pos routeGood.zero_node _).le

lemma narrow_seed : Narrow 0 (seed s) where
  con := layer_seed h
  eta_v := h.profile.eta_v
  blink x k := by
    rcases k with _ | _ | _ | (_ | _ | _ | _ | _) | _ | _ <;>
      simp [seed, Var.merOdd, h.profile.odd_eta, h.profile.odd_alpha, h.profile.even_a,
        h.profile.even_g,
        even_flag, even_peg h]
  supp_eta hx := h.profile.supp_eta hx
  supp_ink {x} hx p := by
    have lo : route.level 0 x < 70 := hx.trans (by norm_num)
    have z : flag x = 0 := DeckChart.mask_zero (hx.le.trans (by norm_num))
    cases p
    · exact h.profile.supp_a lo
    · exact h.profile.supp_g lo
    · exact z
    · simp [seed, peg, z]
    · simp [seed, peg, z]
  vacancy {x} hx := by
    have z : vv ((seed s).get .mer) x = 0 := h.profile.supp_alpha (hx.trans (by norm_num))
    rw [Solver.curl_flat (flat_seed h) h.profile.alpha.reg, z]
    simp
  mass_mer := by rw [routeGood.q_zero, norm_one, one_mul]; exact h.mass_le
  mass_ang := Solver.mass_free 0

theorem admits_seed : Admits s.tension (seed s) where
  tension := h.tension_le
  box := narrow_seed h
  flat := flat_seed h
  full := by rw [full_iff _ 0, sample_seed]; exact h.full

end

theorem plot_seed {s} (h : ∀ z, ‖z‖ < 1 → Start.Valid (s z) tube σ)
    (hp : Start.Plot s) (x) : Disc (fun z => seed (s z) x) := by
  have d : Disc (fun z => peg (s z) x) :=
    (Disc.const (flag x)).smul
      (wdisc_unit regular_post jet_post (wdisc_slide (e := fun z => (s z).sample.eta)
        (WDisc.const x zero_le_one) (hp.sample.eta x)
        (fun _ hz => (con_eta (h _ hz)).le x))).disc
  apply Disc.pi
  rintro (_ | _ | _ | (_ | _ | _ | _ | _) | _ | _)
  · exact hp.sample.eta x
  · exact hp.sample.alpha x
  · exact Disc.const 0
  · exact hp.sample.a x
  · exact hp.sample.g x
  · exact Disc.const (flag x)
  · exact d.apply 0
  · exact d.apply 2
  · exact Disc.const 0
  · exact Disc.const 0

/-! ### Reading the seed -/

lemma post_rot (s x) :
    peg s x 0 • circle (x 1) + peg s x 2 • asymptoticUnitVec 2 = flag x • site 0 (seed s) x := by
  have e : (slide s.sample.eta x) 1 = x 1 := by simp [slide, asymptoticUnitVec]
  change _ = flag x • route.place 0 (slide s.sample.eta x)
  rw [peg, post, Route.place, e]
  ext j
  fin_cases j <;> simp [revolve, circle, asymptoticUnitVec, mul_assoc]

section
variable {s : Start} {f} (h : Portrait f 0 (seed s))
include h

theorem entry : s.sample.Represents route 0 (raw f) := by
  rw [← sample_seed]
  exact h.rep

theorem entry_tag (y) : (tag f y).2 = (tag f y).1 • y := by
  rcases eq_or_ne (tag f y) 0 with hy | hy
  · simp [hy]
  obtain ⟨x, hx, rfl⟩ := h.cover (y := y) (fun e => hy (congrArg Prod.snd e))
  change (observe f _).2.2 = (observe f _).2.1 • _
  rw [h.eval hx]
  exact post_rot s x

theorem entry_marker (hs : s.Valid tube σ) {y} (hy : raw f y ≠ 0) :
    (tag f y).1 = 1 := by
  obtain ⟨x, hx, rfl⟩ := h.cover (y := y) (fun e => hy (congrArg Prod.fst e))
  change (observe f _).2.1 = 1
  rw [h.eval hx]
  rcases lt_or_ge (route.level 0 x) 70 with low | high
  · have g : seed s x (.ink .g) = 0 := hs.profile.supp_g low
    have a : seed s x (.ink .a) = 0 := hs.profile.supp_a low
    exfalso
    apply hy
    change (observe f _).1 = 0
    rw [h.eval hx, reading, sample_seed, Sample.vort, hs.profile.supp_alpha low,
      zero_div, zero_smul, g, a, zero_smul]
    rfl
  change flag x = 1
  exact DeckChart.mask_one (le_trans (by norm_num) high)

end

/-!
## Folding dynamics

Assemble the abstract solver and the kinetics on individual pieces.
-/

def strip (f : Trace) (τ i : 𝓡) : StepPath :=
  ⟨i, τ, f.piece i⟩

def story (f : Trace) (s : Start) : Story :=
  ⟨fun i => (strip f s.tension i).piece, f.last⟩

section

variable {f : Trace} {τ u} (h : f.Good rhs τ u)
include h

lemma family :
    Scene.Family (Function.uncurry (f.scene τ)) (route.steps ×ˢ times) where
  ready _ hp := h.ready hp.1 hp.2
  step := NearlyInternalOn.id.fst
  time := NearlyInternalOn.id.snd
  action := NearlyInternalOn.const _
  tension := NearlyInternalOn.const _
  state := h.ni.comp (NearlyInternalOn.id.fst.fst.prod
    (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd))
    (fun _ hp => ⟨hp.1.1, hp.1.2, hp.2⟩)

lemma runs {i} (hi : i ∈ route.steps) : (strip f τ i).Runs where
  family := {
    ready _ hz := h.ready hi hz
    step := NearlyInternalOn.const _
    time := NearlyInternalOn.id
    action := NearlyInternalOn.const _
    tension := NearlyInternalOn.const _
    state := h.ni.comp ((NearlyInternalOn.const i).prod NearlyInternalOn.id) (fun _ hp => ⟨hi, hp⟩) }
  full := h.full hi
  deriv := h.deriv hi
  plot {t} ht {p} hp := {
    ready _ hz := h.ready hi (times_move ht (hp.width hz))
    step _ _ := rfl
    time := by
      change WDisc (p 0) waveWidth p
      rwa [hp.center]
    rotation := .const _
    tension := Disc.const τ
    state := h.time hi ht hp }

lemma fields_ni {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {F : Sheet Y} {A} (ht : Tested F A) :
    NearlyInternalOn (fun p => F (f.scene τ p.1 p.2.1) p.2.2) (route.steps ×ˢ times ×ˢ univ) :=
  (ht.ni (family h)).comp
    ((NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst).prod NearlyInternalOn.id.snd.snd)
    (fun _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)

variable [FarApart]

lemma into {i} (hi : i ∈ route.steps) : Portrait (f.scene τ i 0) i (f.node i) := by
  rw [← h.enter hi]
  exact portrait_enter (h.ready hi zero_times)
    (by change (f.piece i 0).Flat; rw [h.enter hi]; exact h.flat (Route.src hi))
    (funext fun x => ((strip f τ i).place 0 x).trans ((Setup.drive.wave hi).start x))

lemma outOf {i} (hi : i ∈ route.steps) :
    Portrait (f.scene τ i 1) (i + 1) (f.node (i + 1)) :=
  portrait_finish (h.ready hi one_times) (h.final_flat hi)
    (fun x hx => ((strip f τ i).place 1 x).trans ((Setup.drive.wave hi).finish hx))
    (h.seam hi) (h.box (Route.dst hi))

lemma initial : Portrait (f.scene τ 0 0) 0 u := by
  rw [← h.start]
  exact into h routeGood.zero_step

lemma leave : f.last.Represents route route.N (raw (f.scene τ (route.N - 1) 1)) := by
  have e := outOf h routeGood.last_step
  rw [sub_add_cancel] at e
  exact e.rep

end

variable [FarApart] [NearlyInternal.ColKernelTheory]

lemma story_good {s} (hs : Start.Valid s tube σ) {f : Trace}
    (h : f.Good rhs s.tension (seed s)) :
    (story f s).Good tube σ play μ s where
  piece hi := (runs h hi).good
  seam hi hj := ((outOf h hi).unique (into h hj)).1
  seam_tag hi hj := ((outOf h hi).unique (into h hj)).2
  ni := fields_ni h tested_raw
  ni_tag := fields_ni h tested_tag
  enter := entry (initial h)
  enter_tag := entry_tag (initial h)
  marker := entry_marker (initial h) hs
  last := h.last
  full := h.last_full
  leave := leave h

lemma story_plot {s} (hp : Start.Plot s) {f}
    (h : ∀ z, ‖z‖ < 1 → Trace.Good (f z) rhs (s z).tension (seed (s z)))
    (hp' : Trace.Plot f) :
    Story.Plot (fun z => story (f z) (s z)) route play := by
  refine ⟨fun {i} hi => ?_, hp'.last⟩
  have pl {t} (ht : t ∈ times) : Scene.Plot (fun z => (f z).scene (s z).tension i t) := {
    ready _ hz := (h _ hz).ready hi ht
    step _ _ := rfl
    time := WDisc.const t waveWidth_pos.le
    rotation := .const _
    tension := hp.tension
    state := hp'.piece hi ht }
  constructor
  · intro t ht x δ hδ
    exact tested_raw.disc (pl ht) (hδ.trans coarse_inv_le)
      (WDisc.const x rough_inv_pos.le)
  · intro t ht x hx
    have hs := pl ht
    exact far_disc hs (far_pose (hs.ready (by simp)) ((strip (f 0) (s 0).tension i).far hx))
      (.const _ zero_le_one)

theorem solves [Sig.SolveTheory] [Sig.FlowTheory] :
    ∃ run, Solves tube σ play μ run := by
  obtain ⟨F, hF⟩ := Solver.solution rhs_works
  exact ⟨fun s => story (F s.tension (seed s)) s,
    { good := fun hs => story_good hs (hF.good (admits_seed hs))
      plot := fun hs hp => story_plot hp
        (fun _ hz => hF.good (admits_seed (hs _ hz)))
        (hF.plot (fun _ hz => admits_seed (hs _ hz)) hp.tension (plot_seed hs hp)) }⟩

end HarmonicTransfer.FoldingLayer.Dyn.Current

namespace HarmonicTransfer.FoldingLayer
open Analysis.AsymptoticField Dyn Dyn.Current

/-- Solvability through folding. The σ parameter allows a small vertical registration
shift on the incoming sample. -/
public theorem dynamics [Sig.SolveTheory] [Sig.FlowTheory]
    [NearlyInternal.ColKernelTheory] [Scale] [Params] [FarApart]
    {r : Route} {t : Tube r (ps 1)} (ht : t.Good)
    {σ} (hm : minError ≤ σ) (hσ : σ < 1)
    {w μ} (hd : Drive r w μ) :
    ∃ run, Solves t σ w μ run := by
  let : Setup := ⟨r, t, σ, w, μ, ht, hm, hσ, hd⟩
  exact solves

end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
