module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build.View
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build.API
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build

/-!
# Through the cap: seam estimates and assembly

The same two-mask termination argument works for the strong and
weak cases. Also it works under the nil variation, needed in the
strong case: apply estimates to any pin of the path. The estimates
are pointwise on the lot. See `Match.closes`, `Match.roll` (termination
properties and costs).

We then use this construction on families and prove the
`Build.Supply` theorem.
-/

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Render SmoothBranching.Cyl Solve Branching.Ultra SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Filter Dome Optic
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
  SmoothBranching.FastInstances.Normed ContDiff Topology Solve.Quick Shortcut

sb_fix_matrix

section

variable [Zoom] [Depth]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : Hy (V 4)} {A : Hy ℝ}

/-! ## Mask and shell helpers -/

section

variable {u v : Hy (V 4 → E)} {χ : Hy Scalar}
variable [Early] [Slow]

lemma Cost.zoom (hu : Wide poly u A) (hx : Ev (x ≠ 0)) :
    RawJet poly A r u x :=
  ((hu.joint hx).narrow (rad_ne hx) (by ugrow [r_pos, r_lt])).solo

omit [Zoom] [Depth] [Early] [Slow] in
lemma slick_mask (hu : Slick u) (hc : Slick χ) : Slick (χ • u) :=
  hc.bilinear hu (ContinuousLinearMap.lsmul ℝ ℝ)

omit [Zoom] [Depth] [Early] [Slow] in
lemma Lit.of_rpd {i : Fin 4} (h : Lit (rpd i χ) x) : Lit χ x := by
  intro e
  apply h
  filter_upwards [e] with _ e
  filter_upwards [e.eventuallyEq_nhds] with y he
  rw [rpd_congr i he, rpd_zero]

omit [Early] [Slow] in
lemma raw_add (hu : RawJet poly A r u x) (hv : RawJet poly A r v x)
    {w : Hy (V 4 → E)} (e : Ev (w = u + v)) : RawJet poly A r w x := by
  apply (hu.add hv).congr
  filter_upwards [e] with _ e
  rw [e]
  exact .rfl

lemma mask_deriv (hu : Slick u) (hc : Wide poly χ 1)
    (hx : Ev (x ≠ 0)) (i : Fin 4)
    (h : Lit χ x → RawJet poly A r u x ∧ RawJet poly A r (rpd i u) x) :
    RawJet poly A r (rpd i (χ • u)) x :=
  raw_add (solo_mask ((hc.deriv i).zoom hx) (fun he => (h he.of_rpd).1))
    (solo_mask (hc.zoom hx) (fun he => (h he).2))
    (filter_all _ => rpd_smul i ¡(hc.slick.isCd 1) ¡(hu.isCd 1))

omit [Slow] in
lemma thin_of_raw {u : Hy Tensor}
    (h : ∀ x : Hy (V 4), Ev (x ≠ 0) → RawJet poly A r u x) :
    ThinJet u A := by
  intro n j x hx
  have p : RawJet poly A r (recenter j u) x := by
    simp only [RawJet, raw_recenter]
    exact h _ (hx.mono fun h => (dy_eq_zero _).not.mpr (Spaces.ring_ne h))
  have q : Solo poly A r (recenter j u) x :=
    ((Solo.joint (s := r*rad x) p).narrow (by ugrow [hx.mono fun h => h.1, r_pos])
      (by ugrow [hx.mono fun h => h.1])).solo
  exact (q n).bound

variable [Bench] [Deep] [Brief] [FiniteDimensional ℝ E] [ShellAPI] {d : Hy Kit}

lemma wool_h (hd : Spot d) (hu : Slick u)
    (h : ∀ x : Hy (V 4), Ev (x ≠ 0) → RawJet poly (A * wool d x) r u x) :
    HCost (-1/2) u A :=
  ⟨hu, (ShellAPI.costs hd).h hu.at_zero h⟩

lemma mask_half [Spaces.CylAPI] (hd : Spot d) (hu : Slick u) (hc : Wide poly χ 1)
    (h : ∀ x : Hy (V 4), Ev (x ≠ 0) → Lit χ x → WoolOne d A u x) :
    HCost (1/2) (χ • u) A :=
  have s := slick_mask hu hc.slick
  (wool_h hd s (fun x hx => solo_mask (hc.zoom hx) fun e => (h x hx e).jet)).wool
    fun i => wool_h hd (s.rpd i) fun x hx => mask_deriv hu hc hx i fun e =>
      ⟨(h x hx e).jet, (h x hx e).rpd i⟩

end

variable [Bench] {d : Hy Kit} {z : Hy Circle} {g : Hy Tensor}

/-- Payment through joint nil jets, using shell weight w. -/
structure Pay (z : Hy Circle) (w : Hy Scalar) (u : Hy (Nil E)) (A : Hy ℝ) : Prop where
  inc : Ev (Inclined period z u)
  joint {x : Hy (V 4)} (hx : Ev (x ≠ 0)) : AtScale poly x r (A * w x) u

namespace Pay

variable {w : Hy Scalar} {u : Hy (Nil E)}

lemma jet (h : Pay z w u A) (σ : Pin) (hx : Ev (x ≠ 0)) :
    RawJet poly (A * w x) r (pin σ u) x :=
  solo_pin σ (h.joint hx)

variable [Early]

lemma drift (h : Pay z w u A) : Drift z u :=
  Drift.of_joint h.inc fun hx => ⟨_, _, _, by ugrow [r_pos, rad_ne hx], h.joint hx⟩

variable [Slow] [Deep] [Brief] [ShellAPI] [FiniteDimensional ℝ E]

lemma y (h : Pay z (ledger d) u A) (hd : Spot d) (hg : Reference d g) (σ : Pin) :
    YCost g (pin σ u) A :=
  ⟨h.drift.slick σ, (ShellAPI.costs hd).y hg.like (h.drift.slick σ).at_zero (fun _ => h.jet σ)⟩

lemma half (h : Pay z (fee d) u A) (hd : Spot d) (σ : Pin) :
    HCost (-1/2) (pin σ u) A :=
  wool_h hd (h.drift.slick σ) fun x hx =>
    (h.jet σ hx).mono (by ugrow [subp_poly, hd.venue.fee_wool x])

end Pay

/-! ## The data that must be supplied -/

variable {m : Hy Force} {v : Hy (V 2 → Pack)} {f : Hy (Gusts (V 10))}

/-- Regular model (`F₀`, `z₀`) for the seam. -/
structure Key (d : Hy Kit) (m : Hy Force) : Prop where
  slick : Slick m
  loop : Ev (Loops period m)
  anchor : Ev (d.zero → m = 0)

def design : Hy (Kit → Force → Force) :=
  fun d m => forcing (panelField d) veil m.1 m.2

omit [Zoom] [Depth] in
lemma Key.start [Brief] (h : Key d m) : Start d (design d m) where
  cap := filter_all _ => seam_cap ¡banded _ _ _
  anchor := h.anchor.mono fun e z => by rw [e z]; exact forcing_zero ..

/-- Terminate over the macro increment p, with array field h. -/
def sew : Hy (Kit → Pack → Tensor → Pack) :=
  fun d p h => terminate (panelField d) veil.cmd (base d + p) h

/-- The path in nil parameters. -/
abbrev run : Hy (Kit → (V 2 → Pack) → Gusts (V 10) → V 2 → Pack) :=
  fun d v f t => sew d (v t) (gust f t)

omit [Zoom] [Depth] in
lemma sew_anchor {p : Hy Pack} {h : Hy Tensor} (z : Ev (d.zero → p = 0 ∧ h = 0)) :
    Ev (d.zero → sew d p h = base d) :=
  z.mono fun e g => by rw [sew, (e g).1, (e g).2, terminate_zero, add_zero]

/-- The array pre-termination residual agrees with the regular
model up to the errors indicated. The model is independent of the
nil parameters, essential for lifting low variations.

* `m` model pair
* `z` Floquet twist
* `v` path of macro increments to `base d`
* `f` array addition in response to this input
* `A` array amplitude scale

Strong: A=√b, error rate r²; weak: A=√r, rate r^2.5.
-/
structure Match (d : Hy Kit) (m : Hy Force) (z : Hy Circle) (v : Hy (V 2 → Pack))
    (f : Hy (Gusts (V 10))) (A : Hy ℝ) : Prop where
  spot : Spot d
  key : Key d m
  input : Input z v
  small : A ≲[subp] √b
  mold : NilMold d A f
  tilt : Ev (Tilt period z (gust f))
  gravity {x : Hy (V 4)} (hx : Ev (x ≠ 0)) (hc : Ev (lat x ≤ upper)) :
    AtScale poly x r (rate * ledger d x)
      (fun t => raw (panelField d) (d.g + (v t).1) (gust f t) - m.1)
  gauge {x : Hy (V 4)} (hx : Ev (x ≠ 0)) (hc : Ev (lat x ∈ Set.Icc cap upper)) :
    AtScale poly x r (rate * fee d x) (fun t => gaugeC (panelField d) (gust f t) - m.2)

/-! ## The seam inputs -/

omit [Zoom] [Depth] in
lemma top_crown [Brief] (h : Ev (cap ≤ lat x)) : Ev (Crown x) :=
  filter_all _ => (¡band_order).1.le.trans ¡h

omit [Zoom] [Depth] in
lemma cmd_crown [Brief] (hx : Ev (x ≠ 0)) (h : Lit veil.cmd x) : Ev (Crown x) :=
  top_crown ((lit_cmd hx h).mono le_of_lt)

omit [Zoom] [Depth] in
lemma tail_crown [Brief] (hx : Ev (x ≠ 0)) (h : Lit veil.tail x) : Ev (Crown x) :=
  (lit_tail hx h).mono le_of_lt

variable [Early] [Slow]

lemma Input.canvas (hv : Input z v) : Canvas (fun t => (v t).1) :=
  fun _ hx => hv.radial.met.joint hx

variable [Deep] [Brief]

namespace Match

variable (h : Match d m z v f A)
include h

omit [Slow] [Deep] [Brief] in
lemma unit : A ≲[poly] 1 := by tempoB [h.small]

omit [Deep] in
lemma fee_big (x : Hy (V 4)) : 1 ≲[poly] fee d x := by
  ugrow [h.spot.venue.fee_tick x]

lemma air : Drift z (gust f) :=
  .of_joint (filter_all _ => ⟨¡(h.tilt), ¡(h.mold.plays.gust_origin)⟩)
    (fun hx => ⟨_, _, _, by ugrow [rad_ne hx, r_pos], h.mold.size h.spot.venue hx⟩)

omit [Deep] [Brief] in
lemma plus : DriftPack z (fun t => base d + v t) :=
  (h.input.plus h.spot.toPost).drift

omit [Early] [Slow] [Deep] [Brief] in
lemma block : Standing (panelField d) :=
  panel_ok h.spot.toPost

omit [Deep] in
lemma size (hx : Ev (x ≠ 0)) (hc : Ev (Crown x)) :
    AtScale poly x r (A*r) (gust f) :=
  h.mold.crown h.spot.venue hx hc

omit [Deep] in
lemma first (hx : Ev (x ≠ 0)) (hc : Ev (Crown x)) :
    AtScale poly x r (A*r*fee d x) (fun t => rj1 (gust f t)) :=
  (h.mold.wool_first h.spot.venue hx).mono (by ugrow [subp_poly, h.spot.venue.high_wool hc])

/-!
Payment for the only seam errors other than the macro quadratic.

* `drop` connection leak: r×fee from array first jet in the crown,
  times macro increment width; vanishes below cap.
* `loss` reduced jump error (gravity plus gauge); by array response.
* `stain` gauge placeholder error; also by array response.
-/

abbrev drop : Hy (Kit → (V 2 → Pack) → Gusts (V 10) → Nil (V 4)) :=
  fun d v f t => leak veil.cmd (base d + v t) (gust f t)

abbrev loss : Hy (Kit → Force → (V 2 → Pack) → Gusts (V 10) → Nil (V 10)) :=
  fun d m v f t => veil.low • (raw (panelField d) (d.g + (v t).1) (gust f t) - m.1)

abbrev stain : Hy (Kit → Force → Gusts (V 10) → Nil (V 4)) :=
  fun d m f t => veil.lip • (gaugeC (panelField d) (gust f t) - m.2)

lemma pay_drop : Pay z (fee d) (drop d v f) rate where
  inc := filter_all _ => Inclined.leak ¡(h.plus.met.inc) ¡(h.plus.stress.inc)
    ¡(h.air.inc) ¡(cmd_ok.echo)
  joint {x} hx := h.input.leak_joint h.spot.toPost hx h.air fun hc =>
    ⟨(h.size hx (top_crown hc)).mono (by ugrow [h.unit]),
     (h.first hx (top_crown hc)).mono (by ugrow [h.unit]), h.fee_big x⟩

lemma pay_loss : Pay z (ledger d) (loss d m v f) rate where
  inc := filter_all _ =>
    let k : Inclined period z (fun _ => m.1) :=
      .const (¡(h.key.loop)).fst.echo ¡(h.key.slick.fst.at_zero)
    (((¡(h.plus.met.inc)).raw ¡(h.air.inc) ¡(h.block.echo)).sub k).mask ¡(low_ok.echo)
  joint hx := joint_mask (low_ok.wide.to_subp.to_poly.zoom hx) fun e =>
    h.gravity hx ((lit_low hx e).mono le_of_lt)

lemma pay_stain : Pay z (fee d) (stain d m f) rate where
  inc := filter_all _ =>
    let k : Inclined period z (fun _ => m.2) :=
      .const (¡(h.key.loop)).snd.echo ¡(h.key.slick.snd.at_zero)
    (((¡(h.air.inc)).gaugeC ¡(h.block.echo)).sub k).mask ¡(lip_ok.echo)
  joint hx := joint_mask (lip_ok.wide.to_subp.to_poly.zoom hx) fun e =>
    h.gauge hx ((lit_lip hx e).mono fun p => ⟨p.1.le, p.2.le⟩)

/-! ## Termination -/

abbrev extra : Hy (Kit → (V 2 → Pack) → Gusts (V 10) → V 2 → Pack) :=
  fun d v f t =>
    (gust f t, veil.cmd • jump (d.g + (v t).1) (gust f t),
      veil.cmd • gaugeC (panelField d) (gust f t))

omit [Early] [Slow] [Deep] in
lemma cap_all : Ev (∀ t, Cap cap (run d v f t).2.1) :=
  filter_all _ => fun t => terminate_cap ¡banded _ ((¡(h.input.plus_cap h.spot.toPost)) t) _

variable [DelayAPI]

lemma crown (hx : Ev (x ≠ 0)) (hc : Ev (Crown x)) :
    CrownJets d A (fun t => (v t).1) f x :=
  DelayAPI.crown h.spot h.small h.input.canvas h.mold hx hc

lemma pay_jump : Pay z (fee d) (fun t => (extra d v f t).2.1) (A*r) where
  inc := filter_all _ =>
    ((¡(h.plus.met.inc)).jump ¡(h.air.inc)).mask ¡(cmd_ok.echo)
  joint hx := joint_mask (cmd_ok.wide.to_subp.to_poly.zoom hx) fun e =>
    (h.crown hx (cmd_crown hx e)).gravity

lemma pay_gauge : Pay z (fee d) (fun t => (extra d v f t).2.2) (A*r) where
  inc := filter_all _ => ((¡(h.air.inc)).gaugeC ¡(h.block.echo)).mask ¡(cmd_ok.echo)
  joint {x} hx := joint_mask (cmd_ok.wide.to_subp.to_poly.zoom hx) fun e =>
    (h.crown hx (cmd_crown hx e)).gauge.mono (by ugrow [h.fee_big x])

lemma extra_drift : DriftPack z (extra d v f) :=
  ⟨h.air, h.pay_jump.drift, h.pay_gauge.drift⟩

lemma drift : DriftPack z (run d v f) :=
  h.plus.add h.extra_drift

lemma slick : Slick (run d v f 0) :=
  h.drift.met.fixed.prod (h.drift.stress.fixed.prod h.drift.command.fixed)

lemma loop : Ev (Loops period (run d v f 0)) :=
  filter_all _ => .prod (funext ¡(h.drift.met.echo))
    (.prod (funext ¡(h.drift.stress.echo)) (funext ¡(h.drift.command.echo)))

/-! ## The collar

Collar hypothesis with layer parameter σ = 1 (strong) or √r
(weak). For the extension use the array in the crown truncated with
the tail cutoff; sup gain r even without paying the fee. Stress and
extension derivatives: pay with fee to get layer concentration.
-/

section
omit [DelayAPI]

abbrev edge : Hy ((V 2 → Pack) → Gusts (V 10) → Tensor) :=
  fun v f => (v 0).1 + veil.tail • gust f 0

variable {σ : Hy ℝ} (ha : A ≲[poly] σ) (hw : width ≲[poly] σ*r)

lemma edge_slick : Slick (edge v f) :=
  h.input.span.met.fixed.slick.add (slick_mask h.air.fixed tail_ok.wide.slick)

include ha hw

omit [Deep] in
lemma thin : ThinJet (edge v f) (σ*r) :=
  thin_of_raw fun _ hx =>
    ((h.input.span.met.fixed.to_poly.trans hw).zoom hx).add
      (solo_mask (tail_ok.wide.to_subp.to_poly.zoom hx) fun e =>
        (h.size hx (tail_crown hx e)).solo.mono (by ugrow [ha]))

lemma derivative (hx : Ev (x ≠ 0)) (i : Fin 4) :
    RawJet poly (σ*r*fee d x) r (rpd i (edge v f)) x := by
  have s := h.input.span.met.fixed.to_poly
  have c := tail_ok.wide.to_subp.to_poly
  refine raw_add (((s.deriv i).zoom hx).mono (by ugrow [hw, h.fee_big x]))
    (mask_deriv h.air.fixed c hx i ?_) ?_
  · intro e
    have k := h.first hx (tail_crown hx e)
    exact ⟨k.fst.solo.mono (by ugrow [ha]), (k.snd.apply i).solo.mono (by ugrow [ha])⟩
  · exact filter_all _ => rpd_add i ¡(s.slick.isCd 1) ¡((slick_mask h.air.fixed c.slick).isCd 1)

end

variable [ShellAPI]

lemma closes {σ : Hy ℝ} (ha : A ≲[poly] σ) (hw : width ≲[poly] σ*r) :
    Closes d (run d v f 0) σ := by
  have c := ShellAPI.costs h.spot
  refine ⟨h.slick, h.loop, h.cap_all.mono (fun g => g 0), ?_, edge v f, h.edge_slick,
    ?_, h.thin ha hw, fun i => c.layer fun _ hx => h.derivative ha hw hx i⟩
  · refine c.layer fun x hx =>
      raw_add ((h.input.span.stress.fixed.to_poly.zoom hx).mono (by ugrow [hw, h.fee_big x]))
        ((h.pay_jump.jet none hx).mono (by ugrow [ha])) (.of_forall ?_)
    intro
    change grav d.g + (v 0).2.1 + (extra d v f 0).2.1 - _ = _
    rw [add_assoc, add_sub_cancel_left]
    rfl
  · filter_upwards [banded] with _ b y hy hp
    filter_upwards [b.tail_one hy hp] with w hw
    rw [edge, ← add_assoc, Pi.add_apply, Pi.smul_apply', hw, Pi.one_apply, one_smul]
    rfl

/-! ## Response bounds -/

omit [DelayAPI] in
lemma air_cost (hg : Reference d g) (i : Fin 2) :
    XCost g (vari i (gust f)) (A*r) :=
  ⟨h.air.slick (some i), fun n =>
    ((ShellAPI.costs h.spot).x hg.like (h.mold.vari h.spot.venue i) n).congr
      ((h.mold.vari_gust h.spot.venue).mono fun e => (e i).symm)⟩

lemma extra_cost (hg : Reference d g) (i : Fin 2) :
    Control g (pinPack (some i) (extra d v f)) (A*r) :=
  (h.air_cost hg i).prod
    ((h.pay_jump.half h.spot (some i)).prod (h.pay_gauge.half h.spot (some i)))

section
omit [Zoom] [Depth] [Bench] h [Early] [Slow] [Deep] [Brief] [DelayAPI] [ShellAPI]

private lemma varies_const (c : V 4 → E) (i : Fin 2) :
    pin (some i) (fun _ => c) = 0 :=
  funext fun _ => pd_const ..

private lemma varies_pack_const (p : Pack) (i : Fin 2) :
    pinPack (some i) (fun _ => p) = 0 :=
  Prod.ext (varies_const ..) (Prod.ext (varies_const ..) (varies_const ..))

end

lemma speed [Spaces.CylAPI] (hg : Reference d g) (i : Fin 2) :
    Control g (pinPack (some i) (run d v f)) r := by
  have c := (h.input.radial.wide (some i)).to_poly.wide_control hg.firm
  refine (c.add ((h.extra_cost hg i).trans (by ugrow [h.unit]))).congr ?_
  filter_upwards [(base_span h.spot.toPost).drift.pin_add h.input.span.drift (some i),
    h.plus.pin_add h.extra_drift (some i)] with _ e p
  rw [e, varies_pack_const, zero_add] at p
  exact p.symm

/-! ## Pinning the seam -/

abbrev bend : Hy (Kit → (V 2 → Pack) → V 2 → Force) :=
  fun d v t => quadratic d.g (v t)

variable [Gravity.API] (hd : Ev (Good (run d v f 0).1))
include hd

section
omit [ShellAPI]

lemma split :
    Ev (∀ᶠ t in 𝓝 0, res (panelField d) (run d v f t) -
      lin (panelField d) (base d) (v t) - design d m =
      bend d v t + seam (panelField d) veil.cmd (loss d m v f t) (stain d m f t) +
      (0, drop d v f t)) := by
  have g := firm h.spot.toPost
  have w := h.input.span.drift
  have j := h.plus.met.near_good (h.input.fixed h.spot.toPost).good
  filter_upwards [banded, h.block.wide.slick.isCd 2, g.wide.slick.isCd 3, g.good,
    w.met.near 3, w.stress.near 1, w.command.near 1, h.air.near 3,
    h.key.slick.snd.isCd 1, j, h.drift.met.near_good hd]
    with _ c b g gd m s a k y j l
  filter_upwards [m, s, a, k, j, l] with t m s a k j l
  exact res_split c _ b g m s a k y gd j l

lemma pinned (σ : Pin) :
    Ev (defect σ (panelField d) (base d) (design d m) v (run d v f) =
      pinForce σ (bend d v) + seam (panelField d) veil.cmd
        (pin σ (loss d m v f)) (pin σ (stain d m f)) +
      (0, pin σ (drop d v f))) :=
  filter_all _ => defect_eq σ ¡(h.split hd) ¡(h.block.wide.slick.isCd 3)
    ¡(h.drift.cd 3) ¡hd ¡(h.input.span.drift.cd 3)
    ¡((h.input.quad₁ h.spot.toPost).drift.cd 1) ¡((h.input.quad₂ h.spot.toPost).drift.cd 1)
    ¡(h.pay_loss.drift.cd 1) ¡(h.pay_stain.drift.cd 2) ¡(h.pay_drop.drift.cd 1)

end

/-- Through the seam, control and low lifting estimates under
variation, and the high-accuracy model on the regular pin. -/
lemma roll [Spaces.CylAPI] (hg : Reference d g) :
    Roll d g (design d m) z v (run d v f) where
  drift := h.drift
  cap_all := h.cap_all
  speed := h.speed hg
  error σ := by
    have s := (h.pay_loss.y h.spot hg σ).err_seam (h.pay_stain.half h.spot σ)
      hg.firm h.block.wide cmd_ok.wide
    have b := h.input.quad h.spot.toPost σ
    exact ((b.wide_target.add s).add
      (Cost.zero.prod ((h.pay_drop.half h.spot σ).lower (by norm_num)))).congr
        ((h.pinned hd σ).mono Eq.symm)

end Match

end

/-! ## Families -/

section

variable [Zoom] [Depth] [Bench] [Brief]
variable {x : Hy (V 4)} {a : Hy Lot} {d : Hy Kit}
variable {s : Hy Pulse.Suite} {song : Hy Pulse.Songs}

lemma design_tune {m : Hy (Param → Force)}
    (ha : Sweep a) (hm : Tune a.K m) :
    Tune a.K (fun t => design (a.d t) (m t)) :=
  Tune.forcing (tune_panel ha) (tune_base ha) (sound_base ha) hm.fst hm.snd

lemma sew_tune {p : Hy (Param → Pack)} {h : Hy (Param → Tensor)}
    (ha : Sweep a) (hp : Tune a.K p) (hh : Tune a.K h)
    (hg : Sound a.K (fun t => (a.d t).g + (p t).1))
    (hy : Sound a.K (fun t => (sew (a.d t) (p t) (h t)).1)) :
    Tune a.K (fun t => sew (a.d t) (p t) (h t)) :=
  Tune.terminate (tune_panel ha)
    (((tune_panel ha).whole (tune_base ha) (sound_base ha)).add hp) cmd_ok.tune hh hg hy

omit [Zoom] [Depth] in
lemma through (hx : Ev (x ≠ 0)) (e : Lit veil.low x) : Ev (lat x ≤ protect) :=
  filter_all _ => (¡(lit_low hx e)).le.trans (¡band_order).2.2.1.le

omit [Zoom] [Depth] in
lemma strip (hx : Ev (x ≠ 0)) (e : Lit veil.lip x) : Ev (lat x ∈ Set.Icc cap protect) :=
  filter_all _ =>
    let p := ¡(lit_lip hx e)
    ⟨p.1.le, p.2.le.trans (¡band_order).2.2.1.le⟩

lemma carols_tune [Early] [Slow]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (Param → Fans E)}
    (ha : Sweep a) (hf : Carols a f) : Tune a.K (fun t => chorus (f t)) :=
  .of_tracks (hf.chorus_tracks ha.stage)
    (ev_forall.mpr fun _ => ev_imp.mpr hf.echo)
    (ev_forall.mpr fun _ => ev_imp.mpr fun ht => (hf.plays ht).chorus_origin)

/-! ## Weak

Here `fits` uses zero macro increment and constant paths. Model:
regular weak reduced jump through quadratic, exact gauge. Through
ordinary first derivatives we pay wool, giving H⁺, for each part of
the model in its window. Thus the model seam meets the regular
forcing hypothesis.
-/

namespace Soft

def field : Hy (Kit → Pulse.Suite → Tensor) :=
  fun d s => chorus (weakField d s)

def model : Hy (Kit → Pulse.Suite → Force) :=
  fun d s => (chorus (weakF d s), gaugeC (panelField d) (field d s))

abbrev piece : Hy (Kit → Pulse.Suite → Pack) :=
  fun d s => sew d 0 (field d s)

abbrev rhs : Hy (Kit → Pulse.Suite → Force) :=
  fun d s => design d (model d s)

omit [Brief] in
lemma anchor (h : WeakVisit d s) :
    Ev (d.zero → field d s = 0 ∧ model d s = 0) :=
  h.zero.mono fun e z => by
    rw [model, field, (e z).1, (e z).2, chorus_zero, (gaugeC_linear _).zero]
    exact ⟨rfl, rfl⟩

structure Leaf (d : Hy Kit) (s : Hy Pulse.Suite) : Prop where
  hw : weak = true
  spot : Spot d
  root : Rooted d
  visit : WeakVisit d s
  beat : Ev (OnBeat period (weakField d s))
  key : Key d (model d s)

namespace Leaf

variable (h : Leaf d s)
include h

variable [Early] [Slow] [Deep]

omit [Brief] [Deep] in
lemma fits : Match d (model d s) 1 (fun _ => 0) (fun i _ => weakField d s i) (√r) where
  spot := h.spot
  key := h.key
  input := .zero
  small := by tempoR []
  mold := h.visit.mold.mold
  tilt := h.beat.mono fun e _ => e.chorus
  gravity hx _ := by
    simp only [Prod.fst_zero, add_zero]
    have j := h.visit.residual hx
    unfold Pulse.F at j
    exact (Solo.joint j).mono (by ugrow [rate_weak h.hw])
  gauge _ _ := by
    change AtScale _ _ _ _ (fun _ => (model d s).2 - (model d s).2)
    simp only [sub_self]
    exact Joint.zero

variable [Spaces.CylAPI] [ShellAPI]

lemma regular : RegTarget (rhs d s) (r^2) :=
  Cost.reg_seam
    (mask_half h.spot h.key.slick.fst low_ok.wide.to_subp.to_poly
      (fun _ hx e => h.visit.regular hx (through hx e)))
    (mask_half h.spot h.key.slick.snd lip_ok.wide.to_subp.to_poly
      (fun _ hx e => h.visit.gauge hx (strip hx e)))
    (panel_ok h.spot.toPost).wide cmd_ok.wide

variable [Exit.Supply]

lemma panel : WeakPanel d s (piece d s).1 := by
  change WeakPanel d s (d.g + 0 + field d s)
  simp only [add_zero]
  exact weak_panel h.hw h.spot h.visit.mold h.visit.inset h.beat

lemma patch [DelayAPI] [Gravity.API] [WeakAPI] :
    WeakPatch d s (piece d s) (rhs d s) := by
  have c : Closes d (piece d s) √r := h.fits.closes (.refl _) (by
    simp only [width, h.hw, ↓reduceIte]; ugrow [r_pos])
  refine h.panel.patch h.hw h.root h.key.start h.regular c ?_ (sew_anchor ?_)
  · exact (h.fits.roll h.panel.good h.panel.toReference).zero.congr (.of_forall (by
      intro; rw [lin_zero, sub_zero]; rfl))
  · exact (anchor h.visit).mono fun e z => ⟨rfl, (e z).1⟩

end Leaf

variable [Early] [Slow] [Deep]
variable [Spaces.CylAPI] [Optic.Theory] [EAlg.GeometryAPI] [Gravity.API]
  [CorrectionAPI] [Phase.Theory] [WeakAPI] [FocusAPI] [MacroAPI]
  [Exit.Supply] [ShellAPI] [DelayAPI]

lemma finish (hw : weak = true) (ha : Sweep a) (hs : Pulse.Singly a song) : Finish a := by
  have w := DelayAPI.weakRun hw ha hs
  have f : Tune a.K (fun t => field (a.d t) (song.row t)) :=
    carols_tune ha w.fields
  have m : Tune a.K (fun t => model (a.d t) (song.row t)) :=
    (carols_tune ha w.regular).prod ((tune_panel ha).gaugeC f)
  have h {t : Hy Param} (ht : Ev (t ∈ a.K)) : Leaf (a.d t) (song.row t) :=
    ⟨hw, ha.spot ht, ha.ground.point ht, w.visit ht, w.fields.beat ht,
      m.slick ht, m.loop ht, (anchor (w.visit ht)).mono fun e z => (e z).2⟩
  have x : Tune a.K (fun t => piece (a.d t) (song.row t)) :=
    sew_tune ha .zero f (fun ht => by simpa using sound_base ha ht) (fun ht => (h ht).panel.good)
  exact finish_weak hw ha ha.ground hs x (design_tune ha m) (fun _ ht => (h ht).patch)

end Soft

/-! ## Strong

* `Begin`: model from the singles; delayed array meets `Match` for
  any macro input path. Model wide-small on the windows, so model
  seam meets the wide forcing hypothesis of `solve_strong`.
* `Answer`: macro preparation in response to this fixed forcing.
* `Leaf`: the data at a parameter. Panel and roll hypotheses are
  verified here; this includes using paths through the macro
  preparation.
* `Road`, `journey`: delay operator and preparation on the lot.
* `finish`: choose slit, phases, run the patch, invoke the reduction
  (including correction).
-/

namespace Hard

variable {k : Hy Pulse.Keys} {ρ : Hy Relay} {p : Hy Pack}
variable {τ : Hy ℝ} {H : Hy Phases}

def model : Hy (Kit → Pulse.Suite → Force) :=
  fun d s => (chorus (strongF d s), chorus s.dye)

abbrev rhs : Hy (Kit → Pulse.Suite → Force) :=
  fun d s => design d (model d s)

abbrev piece : Hy (Kit → Relay → Pack → Pack) :=
  fun d R p => sew d p (chorus (R p.1))

abbrev seat : Hy (Kit → Relay → Pack → ℝ → Tensor) :=
  fun d R p τ => perch d τ p.1 (R p.1)

structure Begin (d : Hy Kit) (k : Hy Pulse.Keys) (s : Hy Pulse.Suite) (ρ : Hy Relay) : Prop where
  hw : weak = false
  spot : Spot d
  root : Rooted d
  visit : StrongVisit d k s ρ
  key : Key d (model d s)

structure Answer (d : Hy Kit) (s : Hy Pulse.Suite) (p : Hy Pack) : Prop where
  promise : Promise d (rhs d s) p
  wide : Wide subp p r
  loop : Ev (Loops period p)

structure Leaf (d : Hy Kit) (k : Hy Pulse.Keys) (s : Hy Pulse.Suite) (ρ : Hy Relay)
    (p : Hy Pack) (τ : Hy ℝ) (H : Hy Phases) : Prop
    extends Begin d k s ρ, Answer d s p where
  slit : SlitGood τ
  spans : Spans d k H
  echo : Ev (Echo period (seat d ρ p τ))
  core_echo : Ev (Echo period (core d τ (ρ p.1)))

omit [Brief] in
lemma Answer.input (h : Answer d s p) (hw : weak = false) :
    Input 1 (fun _ => p) := by
  apply Input.const _ h.loop h.promise.cap
  simpa (disch := exact hw) only [width_strong] using h.wide

variable [Early]

lemma Begin.start (h : Begin d k s ρ) : Start d (rhs d s) ∧ Wide subp (rhs d s) r := by
  refine ⟨h.key.start, Cost.wide_seam (wide_mask low_ok.wide.to_subp ?_)
    (wide_mask lip_ok.wide.to_subp ?_) mac_subp (panel_ok h.spot.toPost).wide cmd_ok.wide⟩
  · intro x hx e
    have j : Solo subp r (1*rad x) _ x := h.visit.regular hx (through hx e)
    simpa only [one_mul] using! j
  · intro x hx _
    have j : Solo subp r (1*rad x) _ x := h.visit.dye hx
    simpa only [one_mul] using! j

variable [Slow]

omit [Brief] in
lemma Begin.fits (h : Begin d k s ρ) {z : Hy Circle} {v : Hy (V 2 → Pack)}
    (hv : Input z v) :
    Match d (model d s) z v (answer ρ (fun t => (v t).1)) √b where
  spot := h.spot
  key := h.key
  input := hv
  small := .refl _
  mold := (h.visit.response hv.canvas).mold
  tilt := filter_all _ => (¡(h.visit.tilt)) _ _ ¡(hv.span.met.drift.tilt)
  gravity hx hc := by
    simp (disch := exact h.hw) only [rate_strong]
    exact (h.visit.response hv.canvas).residual hx hc
  gauge hx hc := by
    simp (disch := exact h.hw) only [rate_strong]
    exact (h.visit.response hv.canvas).gauge hx hc

namespace Leaf

variable (h : Leaf d k s ρ p τ H)
include h

omit [Brief] [Early] [Slow] in
lemma zero : Ev (d.zero → p = 0 ∧ ρ p.1 = 0) :=
  filter_all _ => fun e => ⟨(¡(h.promise.anchor)) e, ((¡(h.visit.zero)) e).1 _⟩

omit [Brief] [Early] [Slow] in
lemma anchor : Ev (d.zero → piece d ρ p = base d) :=
  sew_anchor (h.zero.mono fun z e => ⟨(z e).1, by rw [(z e).2, chorus_zero]⟩)

variable [Deep]

lemma good : Ev (Good (d.g + p.1)) :=
  ((h.toAnswer.input h.hw).fixed h.spot.toPost).good

variable [Exit.Supply]

lemma panel : StrongPanel d k (seat d ρ p τ) (piece d ρ p).1 := by
  have a := h.visit.response (h.toAnswer.input h.hw).canvas
  refine strong_panel h.hw h.spot h.slit a.mold.fixed h.wide.first a.inset h.spans
    h.echo h.core_echo (h.zero.mono fun z e => ⟨?_, (z e).2⟩)
  rw [(z e).1]; rfl

variable [DelayAPI] [ShellAPI]

omit [Exit.Supply] in
lemma closes : Closes d (piece d ρ p) 1 :=
  (h.toBegin.fits (h.toAnswer.input h.hw)).closes (by tempoB []) (by ugrow [width_r])

variable [Gravity.API] [Spaces.CylAPI]

lemma rolls : Rolls d (seat d ρ p τ) (rhs d s) p (piece d ρ p) := by
  intro z v hv e
  have eq : Ev (run d v (answer ρ (fun t => (v t).1)) 0 = piece d ρ p) :=
    .of_forall (by intro; change piece d ρ (v 0) = _; rw [e])
  refine ⟨_, (h.toBegin.fits hv).roll ?_ h.panel.toReference, eq⟩
  filter_upwards [eq, h.panel.good] with _ eq g
  rwa [eq]

lemma patch : StrongPatch d k (seat d ρ p τ) (piece d ρ p) :=
  h.panel.patch h.hw h.root h.wide h.loop h.promise h.closes h.rolls h.anchor

end Leaf

section

variable {R : Hy (Param → Relay)} {P : Hy (Param → Pack)}

/-! ### On the lot -/

structure Road (a : Hy Lot) (song : Hy Pulse.Songs) (R : Hy (Param → Relay))
    (P : Hy (Param → Pack)) : Prop where
  array : StrongRun a song R
  start {t : Hy Param} (ht : Ev (t ∈ a.K)) : Begin (a.d t) song.k (song.row t) (R t)
  answer {t : Hy Param} (ht : Ev (t ∈ a.K)) : Answer (a.d t) (song.row t) (P t)
  tune : Tune a.K P

omit [Early] [Slow] [Brief] in
lemma Road.fields (l : Road a song R P) : Carols a (fun t => R t (P t).1) :=
  l.array.fields {
    jet {_} ht {_} hx := (l.answer ht).wide.first.jets hx
    echo := fun ht => l.tune.fst.echo ht
    tracks := l.tune.fst.tracks }

variable [Deep] [DelayAPI] [MacroAPI]

lemma journey (hw : weak = false) (ha : Sweep a) (hs : Pulse.Singly a song) :
    ∃ R P, Road a song R P := by
  obtain ⟨R,w⟩ := DelayAPI.strongRun hw ha hs
  have m : Tune a.K (fun t => model (a.d t) (song.row t)) :=
    (carols_tune ha w.regular).prod (carols_tune ha w.dye)
  have h {t : Hy Param} (ht : Ev (t ∈ a.K)) :
      Begin (a.d t) song.k (song.row t) (R t) := by
    refine ⟨hw, ha.spot ht, ha.ground.point ht, w.visit ht, m.slick ht, m.loop ht, ?_⟩
    filter_upwards [(w.visit ht).zero] with _ z e
    rw [model, (z e).2.1, (z e).2.2, chorus_zero, chorus_zero]
    rfl
  obtain ⟨P,f,p⟩ := solve_strong ha.ground (design_tune ha m) (fun _ ht => (h ht).start)
  exact ⟨R, P, w, fun ht => h ht, fun ht => ⟨(p _ ht).1, (p _ ht).2, f.loop ht⟩, f⟩

variable [Spaces.CylAPI] [Optic.Theory] [EAlg.GeometryAPI] [Gravity.API]
  [CorrectionAPI] [Phase.Theory] [Exit.Supply] [ShellAPI]

lemma finish (hw : weak = false) (ha : Sweep a) (hs : Pulse.Singly a song) : Finish a := by
  obtain ⟨τ,c⟩ := ShellAPI.strong hw
  obtain ⟨H,sp⟩ := choose_strong hw ha hs
  obtain ⟨R,P,l⟩ := journey hw ha hs
  have h := carols_tune ha l.fields
  have g := carols_tune ha (l.fields.slit ha.stage τ)
  have u : Tune a.K (fun t => seat (a.d t) (R t) (P t) τ) :=
    ((tune_base ha).add l.tune.fst).add (h.sub g)
  have s {t : Hy Param} (ht : Ev (t ∈ a.K)) :
      Leaf (a.d t) song.k (song.row t) (R t) (P t) τ (H t) :=
    ⟨l.start ht, l.answer ht, c, sp.spans ht, u.echo ht, g.echo ht⟩
  have x := sew_tune ha l.tune h (fun ht => (s ht).good) (fun ht => (s ht).panel.good)
  exact finish_strong hw ha ha.ground sp u x (fun _ ht => (s ht).patch)

end
end Hard
end

/-- Finishing a placement from single pulses (through-cap and optical
outputs). See `Hard.finish`, `Soft.finish` for the two cases. -/
public theorem makeSupply
    [DelayAPI] [ShellAPI] [Exit.Supply] [Phase.Theory] [Optic.Theory]
    [MacroAPI] [CorrectionAPI] [WeakAPI] [FocusAPI]
    [Spaces.CylAPI] [Gravity.API] [EAlg.GeometryAPI] :
    Supply where
  finish ha hs := by
    cases h : weak
    · exact Hard.finish h ha hs
    · exact Soft.finish h ha hs

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Build.makeSupply

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build
