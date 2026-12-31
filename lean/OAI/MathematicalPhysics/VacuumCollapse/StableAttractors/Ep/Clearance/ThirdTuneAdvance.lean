module

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneFilm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Contact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Simple
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

/-!
# Test-scale flows

First ordinary caps in the slightly broad neighborhood at size
`K^(-.8*l)`, using short smooth dependence. Then preservation of the
narrow test prism, using comoving coordinates with time-dependent dilation,
in which the phase is merely of (K-gauge) unit size.

See also `Film` (moving estimates) and `Strip` (long flights).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance

set_option autoImplicit false

noncomputable section
open scoped Dominance EO Price VDom
open Gauge Ray Set
open Lens (runs)
open scoped Accelerate

variable {G : ℋ (X 4 → Mat 4)} {s t : ℋ ℝ} {Z : ℋ (Phase 3)}

variable [Epoch] [Ladder]

/-- Short-ray lemma, also used in comoving coordinates at low order. -/
lemma quick {k : ℕ∞} {c : ℋ ℝ} (hk : 1 ≤ k) (hc : K.Lo 0 c) (hc' : K.Bd z c)
    (len : K.Bd (-0.8*l) (s-t))
    (field : ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) → ∀ y : ℋ (Phase 3), K.Bd (-l/2) (y-Z) →
      Ev (Ray.Good G 0 u y) ∧ K.g.Sym k (Function.uncurry (rhs G 0)) (u, y) (fun _ => c) 1) :
    Ev (Flows G 0 s t Z) ∧ K.g.Dom (flow G 0 s t Z - Z) ‖s-t‖ ∧
    K.g.Drift k (fun a => flow G 0 a.1 a.2.1 a.2.2) (s, t, Z) (fun _ => c) c⁻¹ := by
  have len' : K.Bd (-0.8*l) (t-s) := by vdom [len]
  have b := Ode.short_flow (v := rhs G 0) (G := K.g)
    (s := s) (t := t) (x := Z) (d := c) (τ := c) (R := K.val ^ (-l/2)) (V := 1) hk
    (by dominance only [hc]) (fun u hu y hy => by
      simpa only [Sum.elim_lam_const_lam_const] using (field u hu y (by vdom [hy])).2)
    (by dominance only) (by dominance only [len']) (by dominance only [len', hc, hc'])
  have step (u : ℋ ℝ) (hu : Ev (u ∈ uIcc s t)) : K.g.Dom (flow G 0 s u Z - Z) ‖s-t‖ :=
    (b.path u hu).trans (by vdom [])
  refine ⟨runs b.flows fun u hu => (field u hu _ (by vdom [step u hu, len])).1,
    step t (.all right_mem_uIcc), ?_⟩
  simpa only [Sum.elim_lam_const_lam_const] using! b.drift

variable {late : ℋ Bool}
local notation "cost" => (K.val ^ z)

omit [Epoch] [Ladder] in
lemma event_size (s : ℋ ℝ) (Z : ℋ (Phase 3)) :
    Ev (‖event s Z‖ = max ‖s‖ ‖Z.1‖) := by
  exact Ev.all (by intro; simp [event, X.norm_cons])

lemma Desk.short_field (d : Desk) (pos : K.Bd (-l/2) Z.1) (mom : K.Mag 0 Z.2) :
    Ev (Ray.Good (print0 late) 0 s Z) ∧
    K.g.Sym ⊤ (Function.uncurry (rhs (print0 late) 0)) (s, Z) (fun _ => cost) 1 := by
  have axis : H.Bd (-0.2) (X.tail (event s Z)) := by
    simp only [event, X.tail_cons]; dominance only [pos]
  have a := d.axisPlate axis late
  have b := (d.axisPixel late _ axis).1
  have de (k : ℕ∞) (h : k ≤ 16) : Ev (TemporalAt k (print0 late) (event s Z)) :=
    b.temporal.mono fun r => ⟨r.smooth.lower h, r.2⟩
  have e := flight_cap (by price only) a.band
  refine ⟨?_, ?_⟩
  · have ne : Ev (Z.2 ≠ 0) := by dominance only [mom]
    evt [de 2 (by decide), ne] with h n
    exact good_null.mpr ⟨h, n⟩
  have adm := d.print_adm (l := late) (event s Z)
  have bd := (a .low).drift.d1_one (room_for 1)
  have v := drift_rhs (P := K.g) (k := ⊤) (d := cost⁻¹) (z := Z) (t := s)
    (by dominance only) (by dominance only) (de _ (by decide)) ⟨adm.temporal, adm.size.of_ordinary⟩
  simp only [inv_inv] at v
  obtain ⟨val, drift⟩ := v e.metric bd.of_ordinary e.deriv
    (by dominance only [mom]) (by dominance only [mom])
  exact (drift.mono (by dominance only)).sym val

lemma Desk.hop (d : Desk) (hs : World (event s Z)) (hm : K.Mag 0 Z.2)
    (ht : K.Bd (-0.8*l) t) : PrintRoute (print0 late) s t Z := by
  have gap : K.Bd (-0.8*l) (s-t) := by vdom [hs, event_size s Z, ht]
  obtain ⟨hf, b, c⟩ := quick (G := print0 late) (Z := Z) (c := cost) le_top
    (by dominance only) (by dominance only) gap fun u _ y hy =>
    d.short_field (by vdom [hy, hs, event_size s Z]) (by vdom [hm, hy])
  exact ⟨hf, b,
    by vdom [b, hs, gap, ht, event_size s Z, event_size t (flow (print0 late) 0 s t Z)],
    c.mono (by dominance only)⟩

omit [Ladder] in
lemma physical_flow [Cur] (late : Bool) :
    flow (phys0 late) 0 = flow (print0 late) 0 :=
  flow_conf_null (a := damper) (fun _ => Real.exp_pos _) _

lemma Desk.route (d : Desk) (late : ℋ Bool) (hs : World (event s Z)) (hm : K.Mag 0 Z.2)
    (ht : K.Bd (-0.8*l) t) :
    PrintRoute (print0 late) s t Z ∧ PrintRoute (phys0 late) s t Z ∧
    Ev (flow (print0 late) 0 s t Z = flow (phys0 late) 0 s t Z) := by
  have h := d.hop (late := late) hs hm ht
  refine ⟨h, ⟨?_, ?_, ?_, ?_⟩, Ev.all (by intro; rw [physical_flow])⟩
  · exact h.flows.mono fun r => (r.conf_null (a := damper)
      (fun _ _ => ⟨smooth_damper _ _, Real.exp_pos _⟩)).1
  · simpa only [physical_flow] using h.disp
  · simpa only [physical_flow] using h.remains
  · simpa only [physical_flow] using h.drift

omit [Ladder] in
lemma box_step [PrismWindow] (h : PrintRoute G s t Z) (stays : TestBox (flow G 0 s t Z)) :
    ClearStep G s t Z := by
  have lo : (0 : ℝ) ≤ z := (Epoch.tiny_pos _).le
  have hi : (0 : ℝ) ≤ 10*l := mul_nonneg (by norm_num) (Epoch.tiny_pos _).le
  refine ⟨h.flows, stays, (h.drift.mono (by dominance only [lo])).sym ?_, h.drift⟩
  apply Dom.prodMk (y := (flow G 0 s t Z).1) (z := (flow G 0 s t Z).2)
  · dominance only [stays.pos.bd, hi]
  · dominance only [stays.dir.bd]

/-! ## Radial velocity on axis -/

open Wedge Cyl
variable {P : Gauge} {u : ℋ ℝ} {x : ℋ (X 4)}

namespace Desk
variable (d : Desk)
include d

omit d [Epoch] [Ladder] in
def target : Phase 3 := (Cyl.focus, X.cons (-1) 0)

lemma axial_rhs (t : ℋ ℝ) :
    K.Bd (-1) (rhs aligned0 0 t target - (0, X.cons κ 0)) := by
  have snd : ‖target.2‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (fun h => by simpa [target] using congrFun h 0)
  have unit : Lens.SoundPose target := ⟨.const _, by dominance only [snd]⟩
  have gap : K.g.Sym cut (aligned0 - ground) (event t target) 1 (K.val ^ (-1 : ℝ)) :=
    (d.ground_gap (pole_sharp d t)).mono (by dominance only)
  have axis := d.axial_glass (x := event t target) (by
    simp only [event, target, rel, X.tail_cons, sub_self]
    exact .zero)
  have diff := (Lens.pair (P := K.g) (e := K.val ^ (-1 : ℝ))
    unit unit axis.mild (fun x _ => (d.base_film.fields x).mild)
    (by simpa only [Pi.sub_apply, neg_sub] using!
      (gap.lower (room_for 1)).neg)
    (by simp only [sub_self]; dominance only)).slope
  have eq : Ev (rhs ground 0 t target = (0, X.cons κ 0)) := by
    evt [d.base_film.aligned, (d.base_film.fields (event t target)).mild.temporal] with a b
    rw [← d.κ_eq]
    exact rhs_axis (a t) ⟨b.1.lower (by decide), b.2⟩
  vdom [diff.diff, eq]

lemma axis_rhs (late : ℋ Bool) (t : ℋ ℝ) :
    K.Bd (-1) (rhs (print0 late) 0 t (0, X.cons (-1) 0) - (0, X.cons κ 0)) := by
  apply (d.axial_rhs (t + printTime late)).congr
  evt []
  have h := rhs_translate (G' := aligned0) (G := print0 late)
    (d := printTime late) (e := Cyl.focus) (μ' := 0) (μ := 0)
    (fun _ => rfl) (fun _ => rfl) t (0, X.cons (-1) 0)
  rw [← h]; simp [target]

end Desk

/-! ## Precision at the test scale -/

/- Taylor gain in ordinary coordinates. -/

omit [Epoch] [Ladder] in
lemma spread {R : ℋ ℝ} (r : P.Dom R 1) {k : ℕ∞} {n : ℕ}
    (base : P.Sym (k+n) G x (fun _ => 1) (R ^ n))
    (field : ∀ y : ℋ (X 4), P.Dom (y-x) R → P.Sym (k+n) G y (fun _ => 1) 1) :
    ∀ y : ℋ (X 4), P.Dom (y-x) R → P.Sym k G y (fun _ => 1) (R ^ n) := by
  induction n generalizing k with
  | zero => simpa using field
  | succ n ih =>
    have prev : ∀ y : ℋ (X 4), P.Dom (y-x) R → P.Sym (k+1) G y (fun _ => 1) (R ^ n) :=
      ih ((base.lower (by enat_omega)).mono (by dominance only [r]))
        (fun y e => (field y e).lower (by enat_omega))
    intro y d
    refine Sym.of_one_cost ((prev y d).lower (by enat_omega)).uc fun v hv _ => ?_
    have step : P.Dom (pds v G y - pds v G x) (R ^ n * R) := by
      refine dom_diff d fun w e => ?_
      have h : P.Sym 1 (pds v G) w 1 (R ^ n) := by
        simpa using! (prev w e).pds (l := 1) v (by enat_omega)
      exact ⟨h.uc.diff le_rfl, h.drift.d1_one le_rfl⟩
    simp only [← pow_succ] at step
    simpa using step.add (base.bound_one v (by enat_omega))

namespace Desk

variable (d : Desk)
include d
local notation "r₀" => (K.val ^ (-(j*α/2)))

lemma glass_radius (t : ℋ ℝ) (g : K.g.Dom (x - X.cons t focus) r₀) :
    Glass aligned0 x := by
  apply d.axial_glass
  unfold rel
  vdom [g, dist_cons x t focus]

lemma gap_radius (t : ℋ ℝ) (g : K.g.Dom (x - X.cons t focus) r₀) :
    K.g.Sym 3 (aligned0-ground) x 1 (K.val ^ (-2*j)) := by
  let m := 6 * Epoch.num alpha_stage
  have room : 3 + (m : ℕ∞) ≤ cut := by
    have : (3+m)*7 ≤ root := by unfold m; price only
    exact_mod_cast (show 3+m ≤ cut by unfold cut; omega)
  have on_axis := d.ground_gap (pole_sharp d t)
  refine (spread (n := m) ?_ ((on_axis.lower room).mono ?_) ?_ x g).mono ?_
  · dominance only
  · unfold m; dominance only
  · exact fun y e =>
      .of_ordinary (((d.glass_radius t e).low.sub (d.base_film.fields y).low).lower room)
  · unfold m; dominance only

lemma prism_field (deep : K.Mag (-j) (D u t)) (box : Patch K.g Z) :
    Ev (Ray.Good (roll aligned0 u) 0 t Z) ∧
    K.g.Sym 2 (Function.uncurry (rhs (roll aligned0 u) 0)) (t, Z) 1 1 := by
  have r : Windowed K.g u t Z := ⟨box, by dominance only [deep]⟩
  have dep : Ev (0 < D u t) := .all (depth_pos _ _ _)
  have g : K.g.Dom (imageOf u t Z - X.cons t focus) r₀ := by
    have m : K.g.Dom (dist (imageOf u t Z) (X.cons t focus)) (D u t ^ αs rates 0) :=
      (r.ok d).root_dist
    have αb : α/2 ≤ αs rates 0 := by price only [αs_close d 0]
    have i : K.g.Dom (D u t ^ αs rates 0) (D u t ^ (α/2)) := by dominance only [αb, r.depth, dep]
    simp only [dist_eq_norm] at m
    exact ((Dom.of_norm m).trans i).trans (by dominance only [dep, deep])
  have base := d.glass_radius t g
  have c := r.wind d d.base_film base
    ((d.gap_radius t g).mono (by dominance only [deep]))
  exact ⟨r.good base, c.mono (gain_bd d r.depth)⟩

end Desk

/-! ## The prism hop -/

namespace Desk
variable (d : Desk)
include d

lemma prism_roll (ds : K.Mag (-j) (D u s)) (len : K.Bd (-0.8*l) (s-t)) (b : Patch K.g Z) :
    Ev (Flows (roll aligned0 u) 0 s t Z) ∧ Patch K.g (flow (roll aligned0 u) 0 s t Z) := by
  have q := quick (G := roll aligned0 u) (Z := Z) (c := 1) (show 1 ≤ (2:ℕ∞) by decide)
    (by dominance only) (by dominance only) len
  have a (v : ℋ ℝ) (hv : Ev (v ∈ uIcc s t)) : K.Mag (-j) (D u v) := by
    have g : Ev (|v-s| ≤ |t-s|) := hv.mono fun h => abs_sub_left_of_mem_uIcc h
    exact D_mag ds (by vdom [g, len])
  obtain ⟨f, m, _⟩ := q fun v hv _ h => d.prism_field (a v hv) (b.near (by dominance only [h]))
  exact ⟨f, b.near (by dominance only [m, len])⟩

omit [Ladder] in
lemma choose_depth (s : ℋ ℝ) : ∃ u : ℋ ℝ, K.Mag (-j) (D u s) := by
  refine ⟨s - ((-j) * Real.log K.val / κ), ?_⟩
  simp only [D, depth, d.κ_eq, sub_sub_cancel, mul_div_cancel₀ _ κ_pos.ne',
    mul_comm (-j)]
  exact (K.pow_mag _).congr (.all (Real.rpow_def_of_pos K.pos _))

lemma test_hop (late : ℋ Bool) (len : K.Bd (-0.8*l) (s-t)) (b : TestBox Z) :
    TestBox (flow (print0 late) 0 s t Z) := by
  let a : ℋ ℝ := printTime late
  obtain ⟨u, ds⟩ := d.choose_depth (s+a)
  have l' : K.Bd (-0.8*l) (s+a-(t+a)) := by simpa using len
  have dt : K.Mag (-j) (D u (t+a)) := D_mag ds (by vdom [l'])
  let r : ℋ ℝ := D u (s+a)
  have rp : Ev (0 < r) := D_pos _ _
  let w : ℋ (Phase 3) := pack r⁻¹ r⁻¹ Z
  have pair : Ev (Z = pack r r w) := by evt [rp]; exact (pack_pair rp rp _).symm
  have box : Patch K.g w := (prism_occurs rp rp ds ds).mp (b.congr pair)
  obtain ⟨f, p⟩ := d.prism_roll ds l' box
  refine ((prism_occurs (D_pos _ _) rp dt ds).mpr p).congr ?_
  evt [rp, f, pair]
  rw [show flow (print0 late) 0 s t Z = flow (print0 late) 0 s t (pack r r w)
    from congrArg _ pair]
  exact (develop (b := a) (H := print0 late) (fun _ => rfl) rp f).2.symm

lemma short [PrismWindow] (late : ℋ Bool) (hs : K.Bd (-l) s) (ht : K.Bd (-l) t) (b : TestBox Z) :
    ClearStep (print0 late) s t Z ∧ ClearStep (phys0 late) s t Z ∧
    Ev (flow (print0 late) 0 s t Z = flow (phys0 late) 0 s t Z) := by
  obtain ⟨h, h', eq⟩ := d.route (Z := Z) (s := s) (t := t) late
    (by dominance only [(b.event hs).bd]) (by vdom [b.dir.bd, b.dir.mag]) (by dominance only [ht])
  have k := d.test_hop (s := s) (t := t) late (by vdom [hs, ht]) b
  exact ⟨box_step h k, box_step h' (k.congr eq), eq⟩

end Desk

omit [Ladder] in
lemma Machine.fast {f : ℋ (X 4 → X 4)} (h : Machine f x) :
    K.g.Drift ⊤ f x (fun _ => K.val ^ z) (K.val ^ (-z)) :=
  ((h .top).lower (le_self_add ..)).mono (by dominance only)

theorem Press.photo [PrismWindow] (p : Press) : Photo where
  data := p.toDesk.identities
  jac_reg := p.toDesk.jac_cap
  from_reg l i x := (p.toDesk.outward l i x).fast
  to_reg l i x := (p.toDesk.inward l i x).fast
  axis := p.toDesk.axisPixel
  world l _ := p.world l
  short l _ _ _ := p.toDesk.short l

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance
