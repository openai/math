module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker.ExecVerifyOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.PhiResidue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.AlmanacCabinet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabAlmanacThermostat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabWorkshopResponseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegNonlinear

/-!
# Regularity upgrade for verification

Heart of Vq. A two-dimensional difference box: base solution and trial
approximation, also after a small step used to test an impulse response.
We test the equations to high precision but only in values, and avoid a
long orbit/PDE solve in verification. We have two regularity priors:

* At moderate orders, high accuracy is possible on *all* unknowns at once.
  We start with low-norm control of the normalized differences.
* At a little above cusp order, the remainders are bounded in spatial
  norms (we encode these separately). They aren't known to high accuracy.

Here we upgrade normalized bounds beyond the low norm, and for the remainders
through a spatial order above cusp order. This is what allows taking limits of
differences, with needed uniqueness.

1. Test errors are small through most moderate orders, by interpolation.
2. Apply the machine wave operator to the remainder. This is a high-order
   field under mixed differences, up to error small at low order.
   Crude bounds and one more interpolation give mixed high-order bounds.
3. Use restoration through renewal at the base corner to get high mixed
   bounds on the remainder itself.
4. This improves spatial order for the whole field. Boot in time via the
   clipped equation.

No periodicity or renewal check required at any of the three other corners!

* `Tuned` (input), `Backed` (base corner).
* `Tuned.exacting` (1), `Tuned.charge` (2), `Tuned.renew` (3),
  `Tuned.grade` (4).
* `Tuned.slice_h`, `Tuned.slice_m`: horizontal and mixed coefficients
  can each be viewed as an ordinary normalized first difference
  with silent test signal. For the mixed statement assume we already
  know the horizontal coefficient is infinitesimal (in low norms).
* `Slice.tune`: a local limit of such differences then satisfies the
  linearized equations and the limit remainder is the true directional
  remainder.

Here `bar` is permille of the cusp order S, `boost` is S plus multiples of
a smaller order. Horizontal step `h`, vertical (`probe`) step far smaller;
widening takes horizontal step one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Stab.Checker.Bank
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.UPar

open Ultra Ultra.Cross Set Filter Gauge Ground Micro EAlg Ha
open scoped FastInstances Weyl.Fast Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix
set_option synthInstance.maxSize 2048

variable {θ : Turf} {B : Bank θ}

/-- The envelope for inverse frequency and geometry. -/
def Allowed (a : Hy ℝ) := Ev (a = 0 ∨ 1 ≤ a)

/-- Chamber tests on the whole time line. -/
def Checks (d : Hy (Dial θ)) (w : Hy (Strand θ)) : Prop :=
  ∀ (t : Hy ℝ) (x : Hy (V 3)), Ev (x ∈ ki) →
    ‖tap t x w‖ ≲ d.fee 170

/-- Input hypotheses of the upgrade. -/
structure Tuned [Cusp.Engine] (B : Bank θ) (d : Hy (Dial θ)) (h a : Hy ℝ) (m : HC (Orbit θ))
    : Prop extends B.Firm, ScalePair d h where
  allowed : Allowed a
  halo : B.BoxHalo (d.rect h) m
  wide : m ≲g[(B.level (bar θ 790) univ).box d.wide] 1
  -- through low order:
  low : m ≲g[(B.level (bar θ 645) univ).box (d.rect h)] 1
  force : m.force ≲g[(Iso (θ.S + 2*θ.B) univ).box (d.rect h)] 1
  extra : m.y ≲g[(WS (boost θ 8) 2 univ).box d.wide] 1
  checks (v : Hy (Finset ℕ)) : Ev (v ⊆ (d.rect h).axes) → Checks d (B.signal a (vertex v m))

/-- Only needed at one corner. -/
structure Backed (B : Bank θ) (a : Hy ℝ) (x : Hy (Orbit θ)) : Prop where
  periodic : Ev (Function.Periodic x.u B.τ.P)
  check : Report .base B.props (B.build a x)

variable {d : Hy (Dial θ)} {h a : Hy ℝ} {m : HC (Orbit θ)} {v : Hy (Finset ℕ)}
local notation "D" => d.rect h

lemma Allowed.bound (ha : Allowed a) : a⁻¹ ≲ 1 := by
  apply Bound.of_at 1
  filter_upwards [ha] with _ w
  rcases w with w|w
  · simp [w]
  rw [abs_one, one_mul, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans w))]
  exact inv_le_one_of_one_le₀ w

lemma dim (d : Hy (Dial θ)) (h : Hy ℝ) : Ev ((d.rect h).dim = 2) :=
  .of_forall rfl

/-- Estimates on the canonical representative of a test error. -/
structure Sharp (d : Hy (Dial θ)) (h : Hy ℝ) (w : HC Field) : Prop where
  per : Ev ((d.rect h).At (w.Per univ))
  vertex (v : Hy (Finset ℕ)) : Ev (v ⊆ (d.rect h).axes) →
    vertex v w ≲g[Iso (bar θ 20) univ] d.fee 150
  rect : w ≲g[(Iso (bar θ 700) univ).box (d.rect h)] d.fee 1

structure Exacting (d : Hy (Dial θ)) (h : Hy ℝ) (w : HC (Strand θ)) : Prop where
  agree : Ev ((d.rect h).At (∀ t, EqOn (Phi.canon w.u t) (w.u t) ki))
  wave : Sharp d h (Phi.canon w.u)
  slack : Sharp d h w.y
  slot (v : Hy (Finset ℕ)) : Ev (v ⊆ (d.rect h).axes) →
    vertex v w.q ≲g[ofNorm.cube (bar θ 20) univ] d.fee 150
  err : w.q ≲g[(ofNorm.cube (bar θ 700) univ).box (d.rect h)] d.fee 1

lemma out_i : shopI.out ⊆ copies ki :=
  closure_ballI ▸ subset_closure

lemma origin : (0 : V 3) ∈ ki := by
  change rad 0 ≤ _
  norm_num

lemma eval_ball {w : Strand θ} {R : ℝ} (t : ℝ) (x : V 3) (g : ‖tap t x w‖ ≤ R) :
    ‖w.u t x‖ ≤ R ∧ ‖w.q t‖ ≤ R ∧ ‖w.y t x‖ ≤ R := by
  exact ⟨(max_le_iff.mp g).1, max_le_iff.mp (max_le_iff.mp g).2⟩

lemma Checks.uniform {w : Hy (Strand θ)} (h : Checks d w) :
    ∃ R : Hy ℝ, R ≲[Budget.base] d.fee 170 ∧ Ev (0 ≤ R ∧
      ∀ t x, x ∈ ki → ‖w.u t x‖ ≤ R ∧ ‖w.q t‖ ≤ R ∧ ‖w.y t x‖ ≤ R) := by
  obtain ⟨R,hR,h0,g⟩ := ofNorm_valid.evValid.uniform_const (R := Budget.base.Bound)
    (fun y : ℝ × V 3 => y.2 ∈ ki) (fun y => tap y.1 y.2 w)
    (d.fee 170) (fun y hy => gbound_ofNorm_iff.mpr (Budget.bound_base.mpr (h y.1 y.2 hy)))
  exact ⟨R,hR, filter_all _i => ⟨¡h0, fun t x hx => eval_ball t x ((¡g) (t,x) hx)⟩⟩

lemma chamber {w : Field} {R : ℝ} (h : w.Per univ) (h0 : 0 ≤ R)
    (hw : ∀ t x, x ∈ ki → ‖w t x‖ ≤ R) :
    RgOn 0 0 univ shopI.out w R := by
  refine cube_zero_iff.mpr ⟨h0,fun t ht => cube_zero_iff.mpr ⟨h0,fun x hx => ?_⟩⟩
  obtain ⟨k,hk⟩ := out_i hx
  change ‖w t x‖ ≤ R
  rw [← h t ht x k]
  exact hw _ _ hk

lemma getSharp [PanelAPI] [RegAPI] [ParaExtraAPI] (s : ScalePair d h) {w : HC Field}
    (hi : w ≲g[(Iso (bar θ 750) univ).box d.wide] 1)
    (can : Ev ((D).At (Thread shopI w)))
    (lo : ∀ v : Hy (Finset ℕ), Ev (v ⊆ (D).axes) →
      vertex v w ≲g[RgOn 0 0 univ shopI.out] d.fee 170) :
    Sharp d h w := by
  have per : Ev ((D).At (w.Per univ)) := can.mono fun c _ i => (c i).per
  have g (v : Hy (Finset ℕ)) (hv : Ev (v ⊆ (D).axes)) :
      vertex v w ≲g[Iso 0 univ] d.fee 160 := by
    refine fee_chamber PanelAPI.goodI.out
      ((ev_at.mp can v hv).mono fun h t _ => h.canon t) (lo _ hv) ?_
    exact (((hi.vertex hv).iso_of_le
      (show (100 : ℕ)+1 ≤ _ by upar at s.valid.tower)).iso_tri (ev_at.mp per v hv)).tri_ws_zero
  exact ⟨per,fun v hv => vertex_iso_gain s.valid (g v hv) (hi.vertex hv), s.rect_iso_gain g hi⟩

variable [Cusp.Engine]

namespace Tuned

variable (s : B.Tuned d h a m)
include s

section
variable [PanelAPI] [RegAPI] [ParaExtraAPI] [ParaPhysAPI] [MoserAPI] [Wiring.API] [ClipAPI]
  [He.DampAPI] [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI] [Cusp.EmitAPI]

theorem exacting : Exacting d h (B.signal a m) := by
  let w : HC (Strand θ) := B.signal a m
  have halo : B.BoxHalo d.wide m := ⟨s.halo.corner⟩
  obtain ⟨u,q,y⟩ := strings_box.mp (halo.signal s.toBook s.allowed.bound (dim _ _)
    (k := bar θ 750 + 6) (down_box s.wide (by upar at s.valid.tower [(buf_margin s.valid).1]))
    (by upar at s.valid.tower))
  have up : Ev ((D).At (w.u.Per univ)) := by
    have hp := (s.halo.box_beam s.toBook s.allowed.bound (dim _ _)
      (k := 0) (down_box s.low (by upar at s.valid.tower))).2
    exact filter_all _i => fun _ e t ht x k =>
      congrArg₂ (·-·) ((¡hp) e t ht x k) (((¡(s.halo.mode)) e).force t ht x k)
  have uc : Ev ((D).At (Thread shopI (Phi.canon w.u) ∧
      ∀ t, EqOn (Phi.canon w.u t) (w.u t) ki)) := by
    apply at_box
    intro v hv
    filter_upwards [(u.vertex hv).mem, ev_at.mp up v hv] with _ hx hp
    obtain ⟨_,p,e,c⟩ := PanelAPI.projectsI.iso hx hp
    exact ⟨⟨p, fun _ => c _ trivial⟩,fun _ => e _ trivial⟩
  have yc : Ev ((D).At (Thread shopI w.y)) :=
    at_box fun v hv => (s.halo.corner v hv).slack s.toFirm
  have qc (v : Hy (Finset ℕ)) (hv : Ev (v ⊆ (D).axes)) :
      vertex v w.q ≲g[ofNorm.cube 0 univ] d.fee 160 := by
    obtain ⟨R,hR,e⟩ := (s.checks v hv).uniform
    refine GBound.trans_base ⟨R, e.mono ?_, hR⟩ (fee_mono d (by norm_num))
    exact fun g => cube_zero_iff.mpr ⟨g.1,fun t _ => (g.2 t 0 origin).2.1⟩
  have q' := q.map (q := (ofNorm.cube (bar θ 750) univ).box d.wide)
    (.of_forall fun _ h _ f => cube_of_le (h _ f) (Nat.le_add_right ..))
  refine ⟨uc.mono (fun h _ i => (h i).2), ?_, ?_,
    fun v hv => vertex_cube_gain s.valid ofNorm_valid.evValid (qc v hv) (q'.vertex hv),
    s.rect_cube_gain ofNorm_valid.evValid qc q'⟩
  · refine getSharp s.toScalePair
      (u.box_iso_extendPhys up _ (.of_forall PanelAPI.goodI.out.torOpen.isOpen))
      (uc.mono fun h _ i => (h i).1) fun v hv => ?_
    obtain ⟨R,hR,e⟩ := (s.checks v hv).uniform
    exact ⟨R, filter_all _i =>
      chamber ((¡uc).vertex ¡hv).1.per (¡e).1 fun t x hx =>
        le_of_eq_of_le (congrArg (‖·‖) (((¡uc).vertex ¡hv).2 t hx)) ((¡e).2 t x hx).1, hR⟩
  · refine getSharp s.toScalePair (y.box_iso_of_le (Nat.le_add_right ..)) yc fun v hv => ?_
    obtain ⟨R,hR,e⟩ := (s.checks v hv).uniform
    exact ⟨R, filter_all _i =>
      chamber ((¡yc).vertex ¡hv).per (¡e).1 fun t x hx => ((¡e).2 t x hx).2.2, hR⟩

end

end Tuned

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Hy Box} {u : Hy (Ground E)} {k j : ℕ}
  {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} {p : Hy ℝ}

omit [Cusp.Engine] [NormedSpace ℝ E] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.dial_eval [GRel R b]
    (hu : GBound R (Iso k univ) u p) (t : Hy ℝ) (x : Hy (V 3)) :
    R ‖u t x‖ p :=
  gbound_ofNorm_iff.mp (hu.map (q := ofNorm) (.of_forall fun _ h => Iso_eval h trivial _))

omit [Cusp.Engine] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.dial_class [CompleteSpace E]
    (hu : GBound R (Iso k univ) u p) (h : j+1 ≤ k) :
    Ev (u.Class j univ) :=
  hu.mem.mono fun ⟨_,m⟩ => Iso_class (Iso_of_le m h) isOpen_univ

omit [Cusp.Engine] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.box_dial_class [CompleteSpace E] {w : HC (Ground E)}
    (hw : GBound R ((Iso k univ).box Q) w p) (h : j+1 ≤ k) :
    Ev (Q.At (w.Class j univ)) :=
  at_box fun _ hv => (hw.vertex hv).dial_class h

end

lemma Book.studio_x [ThermostatAPI] (w : B.Book) {x : Hy (Orbit θ)}
    (g : B.Halo x) (ha : Allowed a) (k : ℕ) :
    Ev (StudioI B.τ.scene B.τ.damp a x.u k B.τ.P) := by
  rw [w.shrink]

  exact w.studio.persistI
    (continuous_iff_continuousAt.mpr fun _ => (w.smooth.at trivial).continuousAt) w.period
    (fun _ _ _ => Budget.little_base.mp ((strings_g.mp (level_g.mp g.close).2).1.dial_eval _ _))
    (.of_forall (w.right _)) ha

namespace Tuned

variable (s : B.Tuned d h a m)
include s

lemma u_low : m.u ≲g[(Iso (bar θ 645) univ).box D] 1 :=
  (strings_box.mp (level_box.mp s.low).2).1

lemma y_low : m.y ≲g[(Iso (bar θ 645) univ).box D] 1 :=
  (strings_box.mp (level_box.mp s.low).2).2.2

lemma y_thread : Ev ((D).At (Thread shopI m.y)) :=
  s.halo.mode.mono fun w _ i => (w i).y

lemma u_thread : Ev ((D).At (Thread shopI m.u)) :=
  s.halo.mode.mono fun w _ i => (w i).u

lemma u_per : Ev ((D).At (m.u.Per univ)) :=
  s.u_thread.mono fun w _ i => (w i).per

variable [ClipAPI] [ThermostatAPI] [RegAPI]

lemma patched (q : HC (ℝ → Cusp.Slots θ)) :
    Cloth .base D B.props (2*θ.S) (B.build a (patch m q)) where
  valid := s.valid
  dim := Ev.mono (dim d h) (fun e => le_of_eq_of_le e (by upar at s.valid.tower))
  level := by unfold Turf.pct; upar at s.valid.tower
  slow := ⟨⟨_,.of_forall rfl⟩,⟨_,.of_forall rfl⟩,
    Budget.bound_base.mpr (.const _), Budget.bound_base.mpr (.const _)⟩

  period := ⟨_, s.one,.of_forall (fun _ => rfl)⟩
  damp := ⟨B.τ.damp,.of_forall (fun _ => rfl)⟩
  cut := ⟨_, s.reg.pos,.of_forall (fun _ => rfl)⟩
  two := .of_forall ⟨a,a,fun _ _ => .inl rfl⟩
  freq := by
    have j : a⁻¹ ≲g[ofNorm] 1 :=
      gbound_ofNorm_iff.mpr (Budget.bound_base.mpr (by simpa only [Real.norm_eq_abs] using
        s.allowed.bound.abs))
    exact j.const_box ofNorm_valid.evValid _
  shrink := .of_forall (fun _ => s.shrink)
  keys := ⟨_,.of_forall (fun _ => Setup.Keys.refl B.τ.setup)⟩
  studio := at_box fun v hv => s.studio_x (x := vertex v m) (s.halo.corner v hv) s.allowed _
  wires := (fixed_bound (s.right _).iso).const_box Setup.iso_valid.evValid _
  ready := at_box fun v hv => s.ready_x (x := vertex v m) (s.halo.corner v hv)
  smooth := s.u_low.box_dial_class (by upar at s.valid.tower)
  per := s.u_per
  low := ((s.u_low.box_iso_of_le (show bar θ 644 +1 ≤ _ by upar at s.valid.tower)).box_iso_tri
    s.u_per).box_tri_ws (by unfold Turf.xt Turf.xlo; upar at s.valid.tower)
      (by unfold Turf.xt; upar at s.valid.tower)
  values _ _ _ hv := Budget.bound_base.mp ((s.u_low.vertex hv).dial_eval _ _)
  touch := by
    refine ⟨univ,.of_forall (fun _ => subset_univ _),fun _ z hv _ => ?_⟩
    have e := s.u_low.vertex hv
    have j := (e.iso_of_le (show 0+1 ≤ _ by upar at s.valid.tower)).iso_j1
      (e.dial_class (by upar at s.valid.tower)) (.of_forall .univ)
    exact Budget.bound_base.mp (j.dial_eval _ _)

lemma cloth : Cloth .base D B.props (2*θ.S) (B.build a m) :=
  s.patched m.q

end Tuned

omit [Cusp.Engine] in
abbrev motor (B : Bank θ) (a : ℝ) (x : Orbit θ) := (B.build a x).mach B.props

def noise
    (B : Bank θ) (a : ℝ) (x : Orbit θ) : Field :=
  Phi.canon ((B.motor a x).op x.y)

open Phi

namespace Tuned

variable [ClipAPI] [ThermostatAPI] [RegAPI] [CabinetAPI] (s : B.Tuned d h a m)
include s

variable {T : Set ℝ}

lemma fleet : Machine.Fleet D (B.motor a m) shopI T := by
  refine ⟨s.cloth.cabinet.para.ready.mono (fun w _ i =>
    ((w i).mono (subset_univ T)).of_le le_rfl (by norm_num [Machine.threshold])),?_⟩
  exact .of_forall (fun _ => ((B.build a m).mach_para _).2.window)

lemma turns (q : ℝ) {j : ℕ} (hj : j ≤ 1) :
    Machine.Turns .base D (B.motor a m) shopI q j T := by
  have c := s.cloth.cabinet
  refine .inl ⟨c.sync.restrict (.of_forall (fun _ => trivial)),
    (c.low.lc.box_ws_mono (.of_forall (fun _ => trivial))).box_ws_of_le
      (by unfold Turf.xlo; upar at s.valid.tower)
      (hj.trans (by unfold Turf.xt; upar at s.valid.tower))⟩

variable [BoxAPI]

lemma op (ht : Span T) {j : ℕ} {q : ℝ} {p : Hy ℝ} {z : HC Field}
    (hj : j ≤ 1) (hq : 12 ≤ q)
    (hc : Ev ((D).At (z.Class 2 T)))
    (hz : z ≲g[(WS (q+2) (j+2) T).box D] p) :
    (B.motor a m).op z ≲g[(WS q j T).box D] p := by
  have hp := hz.box_ws_dt (j := j+1) (hc.mono fun w _ e => (w e).of_le (by decide))
    (.of_forall ht)
  have hd := (hp.box_ws_dt (hc.mono fun w _ e => (w e).dt) (.of_forall ht)).box_ws_of_le
    (show q ≤ _ by linarith only) le_rfl
  have g := BoxAPI.rest (s.turns _ hj) s.fleet hq (.of_forall ht)
    ((dim d h).mono (fun e => le_of_eq e)) hc
    (hz.box_ws_of_le le_rfl (Nat.le_add_right ..))
    (hp.box_ws_of_le (by linarith only) (Nat.le_add_right ..))
  have out := (WS_evValid.box D).add g hd
  exact out.box_congr (.of_forall fun _ => sub_add_cancel _ _)

omit [ClipAPI] [ThermostatAPI] [RegAPI] [CabinetAPI] [BoxAPI] in
lemma y_cd : Ev ((D).At (m.y.Class 2 univ)) :=
  s.y_low.box_dial_class (by upar at s.valid.tower)

lemma hum : (B.motor a m).op m.y ≲g[(WS 20 1 univ).box D] 1 :=
  s.op .univ le_rfl (by norm_num) s.y_cd
    (((s.y_low.box_iso_of_le (show 40+1 ≤ _ by upar at s.valid.tower)).box_iso_tri
      (s.y_thread.mono fun w _ i => (w i).per)).box_tri_ws (by norm_num) (by decide))

variable [ParaPhysAPI]

omit [Cusp.Engine] [ClipAPI] [ThermostatAPI] [RegAPI] [CabinetAPI] [BoxAPI] s in
lemma canon_ws {w : HC Field} {p : Hy ℝ} {q : ℝ} {j : ℕ}
    (hq : 5 ≤ q) (hw : w ≲g[(WS q j T).box D] p) :
    canon w ≲g[(WS q j T).box D] p :=
  hw.box_ws_extendPhys _ hq (.of_forall (tor_ball _).isOpen)

lemma noise_high :
    B.noise a m ≲g[(WS (boost θ 7) 0 T).box D] d.fee (-tail θ) :=
  (canon_ws (by upar at s.valid.tower)
    (s.op .univ (by decide) (by upar at s.valid.tower) s.y_cd
      ((s.narrow WS_evValid s.extra).box_ws_of_le (by upar at s.valid.tower)
        (by decide)))).box_ws_mono (.of_forall (fun _ => trivial))

lemma op_acc (ht : Span T) (hv : Ev (v ⊆ (D).axes)) {z : Hy Field}
    (hc : Ev (z.Class 2 T ∧ z.Per T))
    (hz : z ≲g[Rg (bar θ 10) 2 T] d.fee 150) :
    canon ((B.motor a (vertex v m)).op z) ≲g[WS 10 0 T] d.fee 150 := by
  have w : z ≲g[Rg (16+1) 2 T] d.fee 150 :=
    hz.map (.of_forall fun _ e => Rg_of_le e (by upar at s.valid.tower) le_rfl)

  have ws := (w.rg_ws (hc.mono (·.2))).ws_of_le
    (show 12+2 ≤ _ by norm_num) le_rfl
  have k := s.op ht (j := 0) (by decide) le_rfl (hc.mono fun h _ _ => h.1)
    (ws.const_box WS_evValid _)
  exact ((canon_ws (by norm_num) k).vertex hv).ws_of_le (by norm_num) le_rfl

/-- A cusp field correct to high accuracy on a slab allows charging
the noisy RHS there, even though the machine operation is second order.
Crucial: we can use a different such cusp on each slab. -/
lemma bridge (g : Exacting d h (B.signal a m)) (ht : Span T)
    {c : HC Field}
    (hc : Ev ((D).At (c.Class 2 T ∧ c.Per T)))
    (gap : ∀ v : Hy (Finset ℕ), Ev (v ⊆ (D).axes) →
      vertex v (c - B.cusp m) ≲g[Rg (bar θ 10) 2 T] d.fee 150)
    (source : (B.motor a m).op (m.u - c) - (B.signal a m).u
      ≲g[(WS (boost θ 7) 0 T).box D] 1) :
    B.noise a m ≲g[(WS (boost θ 5) 0 T).box D] 1 := by
  let body : HC Field := canon ((B.motor a m).op (m.u - c) - (B.signal a m).u)
  let debt : HC Field := B.noise a m - body
  let e : HC Field := m.u - c - m.y
  have ec : Ev ((D).At (e.Class 2 T ∧ e.Per T)) := by

    filter_upwards [hc, s.cloth.smooth, s.y_cd, s.halo.mode] with _ cOK u y mOK _ i
    exact ⟨(((u i).mono (subset_univ T)).sub (cOK i).1).sub ((y i).mono (subset_univ T)),
      fun t ht x k =>
        congrArg₂ (·-·) (congrArg₂ (·-·) ((mOK i).u.per t trivial x k)
          ((cOK i).2 t ht x k)) ((mOK i).y.per t trivial x k)⟩
  have vertexFee (v : Hy (Finset ℕ)) (hv : Ev (v ⊆ (D).axes)) :
      vertex v debt ≲g[WS 10 0 T] d.fee 120 := by
    have ev : vertex v e ≲g[Rg (bar θ 10) 2 T] d.fee 150 := by
      have i := ((g.slack.vertex v hv).iso_mono
        (T' := T) (.of_forall fun _ => trivial)).iso_rg
        (show bar θ 10 + 2 ≤ _ by upar at s.valid.tower)
      refine (Rg_valid.evValid.sub i (gap v hv)).congr (.of_forall ?_)
      intro _
      exact (show ∀ x y z t : Field, x-y-z-(t-y) = x-t-z from fun _ _ _ _ => by abel)
        (vertex v m).u (B.cusp (vertex v m)) (vertex v m).y (vertex v c)
    have z := s.op_acc ht hv (ev_at.mp ec v hv) ev
    have r := ((((g.wave.vertex v hv).iso_of_le
      (show 16+1 ≤ _ by upar at s.valid.tower)).iso_tri
      (ev_at.mp g.wave.per v hv)).tri_ws_zero.ws_of_le
      (show 10 ≤ _ by norm_num) le_rfl).ws_mono
      (T' := T) (.of_forall fun _ => trivial)
    refine ((WS_evValid.sub r z).trans_base (fee_mono d (by norm_num))).congr ?_
    apply Ev.of_forall
    intro _
    exact (show ∀ (l : Field →ₗ[ℝ] Field) (x y z : Field),
      canon z - canon (l (x-y)) = canon (l y) - canon (l x - z)
      from fun l x y z => by rw [map_sub canon, map_sub l, map_sub]; abel)
      (B.motor a (vertex v m)).op
      ((vertex v m).u - vertex v c) (vertex v m).y (B.signal a (vertex v m)).u
  have u : body ≲g[(WS (boost θ 7) 0 T).box D] 1 :=
    canon_ws (by upar at s.valid.tower) source
  have hi : debt ≲g[(WS (boost θ 7) 0 T).box D] d.fee (-tail θ) := by
    apply (WS_evValid.box D).sub s.noise_high
    apply u.trans_base
    simpa only [Dial.zero] using fee_mono d (show -tail θ ≤ 0 by upar at s.valid.tower)
  exact ((WS_evValid.box D).add (s.boost_gain vertexFee hi)
    (u.box_ws_of_le (by upar at s.valid.tower) le_rfl)).box_congr
    (.of_forall fun _ => sub_add_cancel _ _)

variable [ResidueAPI] [Cusp.SolveBoxAPI] [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI]

theorem slab (g : Exacting d h (B.signal a m)) {x z : ℝ} (hlt : x < z) :
    B.noise a m ≲g[(WS (boost θ 5) 0 (Icc x z)).box D] 1 := by
  have test (v : Hy (Finset ℕ)) (hv : Ev (v ⊆ (D).axes)) :
      (B.tip (vertex v m)).err ≲g[ofNorm.cube 1 (Icc x z)] d.fee 150 :=
    (g.slot v hv).map (.of_forall fun _ e =>
      cube_mono (cube_of_le e (by upar at s.valid.tower)) (subset_univ _))
  obtain ⟨q,seat,gap⟩ := s.halo.seat s.toFirm ((dim _ _).mono le_of_eq)
    (Span.Icc hlt) isCompact_Icc
    (down_box s.low (by upar at s.valid.tower))
    (.of_forall (d.pos _)) (s.tiny (by norm_num)).little test a
  let c : HC Field := B.cusp (patch m q)
  have tape : PassTape .base D (B.build a (patch m q)) 0 1 m.tape :=
    ⟨⟨le_rfl,by positivity⟩,_,_,.of_forall (fun _ => rfl),s.radius,
      (vol_box.mp (level_box.mp s.low).1).2.1⟩
  obtain ⟨shine,fc⟩ := ResidueAPI.cusp (s.patched q) (.slab hlt) seat tape
  refine s.bridge g (Span.Icc hlt) (c := c)
    (shine.regular.mono fun h _ i => ⟨(h i).1, (h i).2.1⟩) gap ?_

  have hr : (boost θ 7 : ℝ) ≤ roof θ + 1 - 1 := by unfold roof; upar at s.valid.tower
  have p : (B.motor a m).op m.u - (B.build a m).cF B.props
      ≲g[(WS (boost θ 7) 0 (Icc x z)).box D] 1 :=
    (ResidueAPI.norm s.cloth).map (.of_forall fun _ e _ i =>
      WS_mono (WS_of_le (e _ i).ws hr le_rfl) (subset_univ _))
  have k : (B.motor a m).op c ≲g[(WS (boost θ 7) 0 (Icc x z)).box D] 1 :=
    fc.map (.of_forall fun _ e _ i => WS_of_le (e _ i).ws hr le_rfl)
  have f : m.force ≲g[(WS (boost θ 7) 0 (Icc x z)).box D] 1 :=
    (((s.force.box_iso_of_le (show boost θ 7 + 1 ≤ _ by upar at s.valid.tower)).box_iso_tri
      (s.halo.mode.mono fun w _ i => (w i).force)).box_tri_ws_zero).box_ws_mono
        (.of_forall fun _ => trivial)
  refine ((WS_evValid.box D).add ((WS_evValid.box D).sub p k) f).box_congr ?_
  apply Ev.of_forall
  intro _ _ _
  change _ = (B.motor a m).op (m.u - c) - ((B.build a m).cF B.props - m.force)
  exact (show ∀ (l : Field →ₗ[ℝ] Field) (u c f g : Field),
    l u - f - l c + g = l (u-c) - (f-g) from fun _ _ _ _ _ => by rw [map_sub]; abel)
    (B.motor a m).op m.u c _ _

end Tuned

namespace Tuned
variable (s : B.Tuned d h a m)
include s

omit [Cusp.Engine] s in
def adv (r : ℝ) : Module.End ℝ Field where
  toFun := advance r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift [Cusp.LocatorAPI] [Cusp.EmitAPI] [Cusp.FieldBoxAPI] (n : Hy ℤ) :
    B.Tuned d h a (Orbit.roll B.τ.P n m) :=
  { s with
    halo := s.halo.roll s.toFirm n
    wide := reroll_box s.wide B.τ.P n
    low := reroll_box s.low B.τ.P n
    force := s.force.map (.of_forall fun _ w => box_map w (adv (n*B.τ.P))
      fun _ hx => iso_advance hx (mapsTo_univ ..))
    extra := s.extra.map (.of_forall fun _ w => box_map w (adv (n*B.τ.P))
      fun _ hx => WS_advance hx (mapsTo_univ ..))
    checks := by
      intro v hv t x hx
      have e := (s.halo.corner v hv).roll_signal s.toFirm
      refine (s.checks v hv (t+n*B.τ.P) x hx).congr ?_ (.of_forall rfl)
      filter_upwards [e] with _ h
      change _ = ‖tap t x (B.signal a (Orbit.roll B.τ.P n (vertex v m)))‖
      rw [h]
      rfl }

variable [ClipAPI] [ThermostatAPI] [RegAPI] [CabinetAPI] [RunAPI]

lemma noise_shift (n : Hy ℤ) :
    Ev ((D).At (B.noise a (Orbit.roll B.τ.P n m) =
      advance (n*B.τ.P) (B.noise a m))) := by
  filter_upwards [(s.fleet (T := univ)).ready, s.y_cd] with _ r y _ i
  have w := ((B.build a m).mach_para B.props).2
  have e := (r i).advance_op (p := n*B.τ.P) w.aligned (mapsTo_univ _ univ)
    w.window (y i)
  unfold noise motor
  dsimp only
  rw [s.roll_machine]
  exact (congrArg Phi.canon (funext fun _ => e trivial))

variable [BoxAPI] [PanelAPI] [ParaExtraAPI] [ParaPhysAPI] [MoserAPI] [Wiring.API] [He.DampAPI]
  [ResidueAPI] [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI] [Cusp.SolveBoxAPI]
  [Cusp.EmitAPI] [Cusp.LocatorAPI]

theorem charge :
    B.noise a m ≲g[(WS (boost θ 5) 0 univ).box D] 1 := by
  refine GBound.box_ws_zero fun t _ => ?_
  let n : Hy ℤ := ⌊t/B.τ.P⌋
  have r := s.shift n
  have slab := r.slab r.exacting s.pos
  have ht : Ev (t-n*B.τ.P ∈ Icc 0 B.τ.P) :=
    .of_forall ⟨Int.sub_floor_div_mul_nonneg t s.pos, (Int.sub_floor_div_mul_lt t s.pos).le⟩
  refine (slab.box_cube_apply ht).box_congr ?_
  filter_upwards [s.noise_shift n] with _ e _ i
  dsimp only
  rw [e i, advance, sub_add_cancel]

end Tuned

omit [Cusp.Engine] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker.Thread.fits [PanelAPI] [RegAPI]
    {f : Field} (h : Thread shopI f)
    {q : ℝ} (hq : 6 ≤ q) (hw : (Wave q univ).mem f) :
    shopI.FitsOn univ f := by
  obtain ⟨_,b⟩ := hw
  obtain ⟨hc,u,v⟩ := Wave_iff.mp b
  intro t ht
  refine ⟨⟨h.canon t,fun _ e => e.elim⟩, ?_, fun _ e => e.elim⟩
  exact dt_extendPhys PanelAPI.goodI.out .univ hc
    (fun _ ht => ⟨_,WS_apply (WS_of_le u (by linarith only [hq]) le_rfl) ht⟩)
    (fun _ _ => h.canon _) ht
    ⟨_,WS_apply (WS_of_le v (by linarith only [hq]) le_rfl) ht⟩ (fun _ _ => rfl)

omit [Cusp.Engine] in
lemma dial_cont {f : Field} {A : ℝ} (h : Iso 1 univ f A) : Continuous f := by
  have hw := Iso_class (k := 0) h isOpen_univ
  have u : Continuous f.uncurry :=
    continuous_iff_continuousAt.mpr fun _ => (hw.at trivial).continuousAt
  refine continuous_pi fun x => ?_
  have c : Continuous (fun t => tx t x) := by
    refine continuous_pi ?_
    intro i; cases i using Fin.cases
    · exact continuous_id
    · exact continuous_const
  simpa only [Function.comp_def, uncurry_tx] using u.comp c

omit [Cusp.Engine] in
lemma lift_wave [RegAPI] {u : HC Field} {Q : Hy Box} {q : ℝ}
    (hc : Ev (Q.At (u.Class 1 univ)))
    (hu : u ≲g[(WS q 1 univ).box Q] 1) :
    u ≲g[(Wave q univ).box Q] 1 :=
  (hu.box_ws_of_le le_rfl (by decide)).box_wave
    ((hu.box_ws_dt (j := 0) hc (.of_forall .univ)).box_ws_of_le
      (by linarith only) le_rfl) hc

namespace Tuned

variable [RegAPI] (s : B.Tuned d h a m)
include s

lemma baseline : m.y ≲g[(Wave 20 univ).box D] 1 :=
  lift_wave (s.y_low.box_dial_class (by upar at s.valid.tower))
    (((s.y_low.box_iso_of_le (show 30+1 ≤ _ by upar at s.valid.tower)).box_iso_tri
      (s.y_thread.mono fun w _ i => (w i).per)).box_tri_ws (by norm_num) (by decide))

lemma side : m.y ≲g[(Wave (boost θ 8) univ).box d.wide] 1 :=
  lift_wave (s.y_low.box_dial_class (by upar at s.valid.tower))
    (s.extra.box_ws_of_le le_rfl (by decide))

variable [ClipAPI] [ThermostatAPI] [CabinetAPI] [BoxAPI] [PanelAPI] [ParaPhysAPI]

lemma solution :
    Ev ((D).At ((B.motor a m).Sol shopI (boost θ 5) univ (B.noise a m) m.y)) := by
  refine at_box fun v hv => ?_
  have hw := (s.side.vertex hv).map (q := Wave (boost θ 5) univ)
    (.of_forall fun _ w => Wave_of_le w (by upar at s.valid.tower))
  filter_upwards [hw.mem, (s.hum.vertex hv).mem, ev_at.mp s.y_cd v hv,
    ev_at.mp s.y_thread v hv] with _ hw hf hc hp
  refine ⟨hw, hp.fits (by upar at s.valid.tower) hw, hc, fun _ ht => ?_⟩
  obtain ⟨_, hf⟩ := hf
  exact (PanelAPI.goodI.out.eqOn_extendPhys (by norm_num : ((3 : ℕ) : ℝ)+2 ≤ 20)
    ⟨_,WS_apply hf ht⟩).symm

variable [RunAPI] [ParaExtraAPI] [MoserAPI] [Wiring.API] [He.DampAPI]
  [ResidueAPI] [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI] [Cusp.SolveBoxAPI]
  [Cusp.EmitAPI] [Cusp.LocatorAPI]

lemma forcing :
    B.noise a m ≲g[(shopI.erase.force (boost θ 5) univ).box D] 1 := by
  have h := ((canon_ws (by norm_num) s.hum).box_ws_of_le
    (show ((1 : ℕ) : ℝ)+2 ≤ _ by norm_num) le_rfl).box_ws_rg.box_rg_iso
  exact s.charge.map_pair h (WS_evValid.box _) (Iso_evValid.box _)
    (.of_forall fun _ x y _ i =>
      ⟨fun _ _ _ e => e.elim, (dial_cont (y _ i)).continuousOn,
       WS_of_le (x _ i) (by linarith only) le_rfl⟩)

end Tuned
/-! ## Restoring on a rectangle at just one corner -/

abbrev foot : Face := Face.full {0}

section
omit [Cusp.Engine]

lemma goodFoot : Ev (foot.In (D).axes) :=
  .of_forall ⟨show foot.axes ⊆ {0,1} from by decide, Finset.empty_subset _, by decide⟩

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {x : HC E} {p : Hy (Gauge E)}

lemma footRim (hp : EvValid p) (wide : x ≲g[p.box d.wide] 1) :
    Rim Budget.base.Bound (foot.box D) p (foot.pull x) 1 := by
  apply Rim.of_faces
  intro f hf hg
  have bot := wide.box_restrict hp goodFoot
  refine bot.box_pull hp ?_
  filter_upwards [hf,hg] with _ hf hg
  refine ⟨hf, fun _ i => i, fun i hi => ?_⟩
  have q : i = 0 := Finset.mem_singleton.mp (hf.axes hi)
  exact (hg.2 (Finset.singleton_subset_iff.mpr (q ▸ hi))).elim

lemma badge (s : ScalePair d h) :
    h⁻¹ * d.probe ≲[Budget.base] 1 := by
  apply Budget.bound_base.mpr
  simpa only [Dial.zero] using (s.inv.mul (.refl _)).trans
    (fee_mul d (show 0 ≤ -tail θ + 100 by upar at s.valid.tower))

lemma jointRim (s : ScalePair d h) (hp : EvValid p)
    (wide : x ≲g[p.box d.wide] 1)
    (bot : foot.pull x ≲g[p.box (foot.box D)] 1) :
    Rim Budget.base.Bound D p x 1 := by
  have dup := bot.box_pull hp (c := D) (f := foot) (.of_forall
    ⟨⟨fun _ i => i, Finset.empty_subset _, by decide⟩,
      (show foot.axes ⊆ {0,1} from by decide),fun _ _ => le_rfl⟩)

  have k : x ≲g[p.box (two h 1)] 1 := by
    have hw := (hp.two_iff Step.one (probe_step d)).mp wide
    simp only [inv_one, one_smul] at hw
    apply (hp.two_iff s.step Step.one).mpr
    simp only [inv_one, one_smul]
    refine ⟨hw.1, ((hp.two_iff s.step (probe_step d)).mp dup).2.1,
      hp.sub (wide.vertex (.of_forall ?_)) hw.1, ?_⟩
    · exact fun e => (show ({1} : Finset ℕ) ⊆ {0,1} from by decide) e
    have g := hp.smul (badge s) hw.2.2.2
    simp only [mul_one] at g
    refine g.congr (.of_forall ?_)
    intro _
    simp only [twist, ← smul_sub, ← mul_smul, inv_one, mul_one,
      mul_inv_cancel_right₀ (d.pos 100).ne']

  apply Rim.of_faces
  intro f hf hg
  have e : Ev (f.Fits (f.box D) d.wide ∨ f.Fits (f.box D) (two h 1)) := by
    filter_upwards [hf,hg] with _ hf hg
    by_cases e : 0 ∈ f.axes
    · right; refine ⟨hf, fun _ i => i,fun i hi => ?_⟩
      rcases Finset.mem_insert.mp (hf.axes hi) with rfl|z
      · exact le_rfl
      exact (hg.2 (Finset.insert_subset e
        (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp z) ▸ hi)))).elim
    left; refine ⟨hf, fun _ i => i,fun i hi => ?_⟩
    rcases Finset.mem_insert.mp (hf.axes hi) with rfl|z
    · contradiction
    obtain rfl := Finset.mem_singleton.mp z
    exact le_rfl
  exact (ev_or.mp e).elim (wide.box_pull hp) (k.box_pull hp)

end

end
namespace Tuned

variable [RegAPI] [ClipAPI] [ThermostatAPI] [CabinetAPI] [BoxAPI] [PanelAPI] [ParaPhysAPI]
  [RunAPI] [ParaExtraAPI] [MoserAPI] [Wiring.API] [He.DampAPI] [ResponseAPI]
  [ResidueAPI] [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI] [Cusp.SolveBoxAPI]
  [Cusp.EmitAPI] [Cusp.LocatorAPI]

/-- Renewal estimate. -/
theorem renew (s : B.Tuned d h a m) (bk : B.Backed a (vertex ∅ m)) :
    m.y ≲g[(Wave (boost θ 3) univ).box D] 1 := by
  let r : ℝ := boost θ 5
  let t : ℝ := boost θ 4
  have hv := s.valid.tower
  have hr : 20 ≤ r := by unfold r; upar at hv
  have ht : t ≤ r := by unfold t r; upar at hv
  have c := bk.check.drum_chill s.valid (j := r)
    (.inr ⟨_,⟨by upar at hv, by upar at hv⟩,rfl⟩)
  have e : Ev (∅ ⊆ (D).axes) := .of_forall (by simp)
  have sync := s.cloth.cabinet.sync
  have fl := s.fleet (T := univ)
  have mild := bk.check.drum_mild (sync.vertex e)
    (filter_all _i => (((¡(s.cloth.cabinet.operational)).vertex ¡e)
      ¡bk.periodic).operates) (.of_forall rfl)
  have f := s.forcing
  have gf : Ev (foot.In (D).axes) := goodFoot

  have bottom : foot.pull m.y ≲g[(Wave (r - 0.01) univ).box (foot.box D)] 1 :=
    Drum.Mild.restore_rim (l := foot.pull (B.motor a m)) (f := foot.pull (B.noise a m))
      mild (.of_forall (show 1 ≤ 1 from le_rfl)) hr
      (by unfold r; upar at hv) (by linarith only) c.stops c
      (.inl (sync.pull (gf.mono fun h => h.fits)))
      ⟨filter_all _i => fun _ _ => (¡gf).pull ¡fl.ready,
       filter_all _i => fun _ _ => (¡gf).pull ¡fl.window⟩
      (filter_all _i => fun _ _ => (¡gf).pull ¡s.solution)
      (footRim Wave_valid.evValid
        (s.side.box_wave_of_le (.of_forall (by intro; unfold r; upar at hv))))
      ((s.baseline.box_restrict Wave_valid.evValid gf).coeff .subset_fin_rfl)
      ((f.box_restrict Shop.force_valid.evValid gf).coeff .subset_fin_rfl)

  have c' := bk.check.drum_chill s.valid (j := t)
    (.inr ⟨_,⟨by upar at hv, by upar at hv⟩,rfl⟩)
  have full : m.y ≲g[(Wave (t - 0.01) univ).box D] 1 :=
    Drum.Mild.restore_rim (l := B.motor a m)
      mild ((dim d h).mono le_of_eq) hr
      (by unfold t; upar at hv) (by linarith only) c.stops c' (.inl sync) fl s.solution
      (jointRim s.toScalePair Wave_valid.evValid
        (s.side.box_wave_of_le (.of_forall (by intro; unfold t; upar at hv)))
        (bottom.box_wave_of_le (.of_forall (by intro; unfold r t; upar at hv))))
      (s.baseline.coeff .subset_fin_rfl)
      ((f.coeff .subset_fin_rfl).map (.of_forall fun _ w => Shop.force_of_le w ht))
  exact full.box_wave_of_le (.of_forall (by intro; unfold t; upar at hv))

end Tuned

namespace Tuned

/-! ## Bootstrap through the clipped equation -/

variable [RegAPI] [ClipAPI] [ThermostatAPI] [CabinetAPI] [BoxAPI] [PanelAPI] [ParaPhysAPI]
  [RunAPI] [ParaExtraAPI] [MoserAPI] [Wiring.API] [He.DampAPI] [ResponseAPI]
  [ResidueAPI] [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI] [Cusp.SolveBoxAPI]
  [Cusp.EmitAPI] [Cusp.LocatorAPI]

variable (s : B.Tuned d h a m) (bk : B.Backed a (vertex ∅ m))
include s bk

lemma kit :
    Boot.Kit Budget.base.Bound D (bar θ 690) (bar θ 680) univ shopI.out 1 m.u := by
  have hv := s.valid.tower
  have j := (s.halo.box_cusp s.toBook ((dim d h).mono le_of_eq)
    (down_box s.low (by upar at hv)) (j := bar θ 690 + 1) (k := 1) (by upar at hv)).1
  have k := s.exacting.slack.rect.trans_base (s.tiny (by norm_num)).bound
  have sp : m.u - m.y ≲g[(WS (bar θ 690) 1 univ).box D] 1 := by
    refine GBound.box_rg_ws ?_ (s.halo.mode.mono fun w _ i => ((w i).u.sub (w i).y).per)
    refine ((Rg_valid.evValid.box D).add j (k.box_iso_rg (by upar at hv))).box_congr ?_
    apply Ev.of_forall
    intro _ _ _
    change _ + (m.u - B.cusp m - m.y) = _
    abel
  have w := lift_wave (filter_all _i => fun _ i =>
    (((¡s.cloth.smooth) i).sub ((¡s.y_cd) i)).of_le (by decide)) sp
  have wave := ((Wave_valid.evValid.box D).add w ((s.renew bk).box_wave_of_le
    (.of_forall (by intro; upar at hv)))).box_congr (.of_forall fun _ => sub_add_cancel _ _)
  exact Boot.Seed.canon ⟨by upar at hv, .of_forall .univ, s.cloth.smooth,
      wave.box_wave_ws,wave.box_wave_dt⟩ _ (.of_forall PanelAPI.goodI.out)
    (s.u_thread.mono fun h _ i t _ => (h i).canon t)

omit bk [ResponseAPI] [CabinetAPI] [ThermostatAPI] [RunAPI] [BoxAPI]
  [ResidueAPI] [Cusp.SolveBoxAPI] [Cusp.LocatorAPI] in
lemma rep :
    ∃ w : HC Field, Ev ((D).At (∀ t, EqOn (w t) ((B.build a m).cF B.props t) shopI.out)) ∧
      w ≲g[(Tri (bar θ 690) (bar θ 690) univ).box D] 1 := by
  have g := s.exacting
  let w : HC Field := canon (B.signal a m).u + m.force
  have per : Ev ((D).At (w.Per univ)) := by
    filter_upwards [g.wave.per, s.halo.mode] with _ p u _ i t ht x k
    exact congrArg₂ (·+·) (p i t ht x k) ((u i).force t ht x k)
  refine ⟨w, ?_, ((Iso_evValid.box D).add
      ((g.wave.rect.trans_base (s.tiny (by norm_num)).bound).box_iso_of_le
        (by upar at s.valid.tower)) (s.force.box_iso_of_le
        (by upar at s.valid.tower))).box_iso_tri per⟩
  have p := (s.halo.box_beam s.toBook s.allowed.bound (dim d h) (k := 0)
    (down_box s.low (by upar at s.valid.tower))).2
  filter_upwards [g.agree, per, p] with _ e u p _ i t x hx
  obtain ⟨k,hk⟩ := out_i hx
  rw [← u i t trivial x k, ← p i t trivial x k]
  dsimp only [w, Pi.add_apply]
  rw [e i t hk]
  exact sub_add_cancel _ _

lemma boot :
    m.u ≲g[(Iso (bar θ 680) univ).box D] 1 := by
  have hv := s.valid.tower
  have ht := s.kit bk
  have cab := s.cloth.cabinet
  have env := (cab.env.box_iso_of_le (show bar θ 690 + 1 ≤ _ by upar at hv)).box_iso_tri
    cab.env_per
  have dd := (dim d h).mono le_of_eq
  refine ((ht.boot_form (p := (clip B.props.γ).env (B.build a m).scene m.u)
      (ClipAPI.regular B.props.γ) dd ?_ ?_ ?_).box_tri_of_le (by upar at hv)
      (Nat.le_add_right ..)).box_tri_iso
  · exact BoxCompact.prod
      (.of_bound fun _ e _ _ _ => Budget.bound_base.mp ((cab.env.vertex e).dial_eval _ _))
      (.of_bound fun _ e _ _ _ => Budget.bound_base.mp ((s.u_low.vertex e).dial_eval _ _))
  · exact fun _ hi _ => env.box_tri_ws (by linarith only) (hi.trans (by upar at hv))

  intro i hi u
  have pd : B.τ.damp.op a m.u ≲g[(WS (bar θ 690 - (i:ℝ) - 2) i univ).box D] 1 := by
    have hdt := u.box_tri_dt (j := i) ht.toSeed.cd₁ ht.span
    simp only [B.τ.damp.op_eq]
    have k : (i : ℝ) ≤ bar θ 680 := by exact_mod_cast hi
    exact (s.studio.damp.est s.pos (E := Ten ℝ) (B.τ.damp.real (I := SymIx))).g_ws_two
      (by linarith only [k, ht.order]) dd s.cloth.two s.cloth.freq
      (u.box_tri_ws (by linarith only) (Nat.le_add_right ..))
      (hdt.box_tri_ws (by linarith only) le_rfl)

  obtain ⟨w,e,g⟩ := s.rep
  refine ⟨_,(WS_evValid.box D).sub
    (g.box_tri_ws (by linarith only) (hi.trans (by upar at hv))) pd, ?_⟩
  filter_upwards [e] with _ e _ j t _ x hx
  exact sub_eq_of_eq_add (e j t hx)

/-- Upgraded box estimates for compactness. -/
theorem grade : m ≲g[(B.level (bar θ 670) univ).box D] 1 := by
  have hv := s.valid.tower
  have e := s.exacting
  have dm := (dim d h).mono le_of_eq
  have u := s.boot bk
  have raw := s.halo.raw (T := univ) s.toBook
  have v := vol_box.mp (level_box.mp s.low).1
  have load : Cusp.Load .base D univ (bar θ 680) (B.tip m) 1 :=
    ⟨v.2.2, (fixed_bound (s.localS _ _)).const_box Iso_evValid D, u⟩
  have zero : Cusp.Sized .base D univ (bar θ 680) 0 (B.tip m) 1 :=
    ⟨load, ((s.sized s.low).of_le le_rfl (Nat.zero_le _)).q⟩
  have high : Cusp.Sized .base D univ (bar θ 680) (bar θ 670 + 1) (B.tip m) 1 :=
    ⟨load, Cusp.FieldBoxAPI.boot s.valid (s.small_dim dm) .univ
      (s.halo.sleeve s.toBook .univ).focused (raw.mono fun h _ i => (h i).reg)
      (zero.of_le (by upar at hv [(buf_margin s.valid).1]) le_rfl)
      (raw.mono fun h _ i t ht => ((h i).qclass t ht).differentiableAt (by decide))
      ((e.err.trans_base (s.tiny (by norm_num)).bound).map
        (.of_forall fun _ x _ i => cube_of_le (x _ i) (by upar at hv)))⟩
  have mid := high.of_le (show bar θ 670 + 2 ≤ _ by upar at hv) (Nat.le_succ _)

  have c : B.cusp m ≲g[(Iso (bar θ 670) univ).box D] 1 :=
    (s.play (j := 0) .univ dm (fun v hv => (s.halo.corner v hv).link s.toBook)
      mid.playsBound v.2.1 (by upar at hv)).2
  have u' := u.box_iso_of_le (show bar θ 670 ≤ _ by upar at hv)
  refine level_box.mpr ⟨vol_box.mpr ⟨s.force.box_iso_of_le (by upar at hv), v.2⟩,
    strings_box.mpr ⟨u',mid.q,?_⟩⟩
  exact ((Iso_evValid.box D).sub ((Iso_evValid.box D).sub u' c)
    ((e.slack.rect.trans_base (s.tiny (by norm_num)).bound).box_iso_of_le
     (by upar at hv))).box_congr (.of_forall fun _ => sub_sub_cancel _ _)

end Tuned

/-! ## Reading the linearized equations -/

open scoped Topology

section
omit [Cusp.Engine]

lemma near_little {E : Type*} [NormedAddCommGroup E] {x : Hy E} {y : E} :
    Near (𝓝 y) x ↔ ‖x - y‖ ≺₀ 1 := by
  rw [little_iff_isLittleO, Asymptotics.isLittleO_one_iff, Near,
    tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm_sub]

lemma near_zero_sample {E : Type*} [NormedAddCommGroup E] {x : Hy E}
    (g : x ≺₀g[ofNorm] 1) :
    Near (𝓝 0) x :=
  near_little.mpr (by simpa only [sub_zero] using Budget.little_base.mp (gbound_ofNorm_iff.mp g))

def pick (t : ℝ) (x y : V 3) : Strand θ →ₗ[ℝ] Ten ℝ × Cusp.Slots θ × Ten ℝ where
  toFun s := (s.u t x, s.q t, s.y t y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Silent (s : Hy (Strand θ)) : Prop :=
  ∀ t x y, x ∈ ki → Near (𝓝 0) (pick t x y s)

variable {x y : Hy (Strand θ)}

lemma Silent.sub (h : Silent x) (j : Silent y) : Silent (x-y) :=
  fun t u v e => sub_zero (0 : Ten ℝ × Cusp.Slots θ × Ten ℝ) ▸ ((h t u v e).sub (j t u v e))

lemma silent {k : ℕ} (h : x ≺₀g[strings k univ] 1) : Silent x := by
  intro t u v _
  refine near_zero_sample (h.map (.of_forall ?_))
  intro _ _ b
  exact max_le (Iso_eval b.1.1 trivial _) (max_le (cube_apply b.1.2 trivial) (Iso_eval b.2 trivial _))

lemma Exacting.silent {w : HC (Strand θ)} (g : Exacting d h w) (s : ScalePair d h) :
    Silent (h⁻¹ • (c10 w - c00 w)) ∧ Silent (h⁻¹ • twist d.probe w) := by
  have pk (t : ℝ) (x y : V 3) (hx : x ∈ ki) :
      pick t x y w ≺₀g[ofNorm.box D] 1 := by
    let z : HC (Strand θ) := Strand.mk (canon w.u) w.q w.y
    have zz : z ≺₀g[(strings (bar θ 700) univ).box D] 1 :=
      ((strings_box (x := z)).mpr ⟨g.wave.rect, g.err, g.slack.rect⟩).trans_rel
        (Budget.little_base.mpr (s.tiny (by norm_num)).little)
    refine (zz.map (q := ofNorm.box D) (z := pick t x y z) (.of_forall fun _ hz =>
      box_map hz (pick t x y) fun _ b =>
        max_le (Iso_eval b.1.1 trivial _) (max_le (cube_apply b.1.2 trivial) (Iso_eval b.2 trivial _))
      )).box_congr (g.agree.mono fun h _ i => Prod.ext (h i t hx) rfl)
  exact ⟨fun t x y e => near_zero_sample ((pk t x y e).horizontal s.step),
    fun t x y e => near_zero_sample ((pk t x y e).mixed s.step (probe_step d))⟩

end

/-- The normalized difference of inputs across one edge, with tests
silent to first order. -/
def Slice (B : Bank θ) (a : Hy ℝ) (v : Hy (Orbit θ)) : Prop :=
  ∃ x y : Hy (Orbit θ), ∃ c : Hy ℝ,
    Step c ∧ c ≺₀ 1 ∧ B.Halo x ∧ B.Halo y ∧
    (@Eq (Hy (Orbit θ)) (@v) (c⁻¹ • (y-x))) ∧
    Silent (c⁻¹ • (B.signal a y - B.signal a x))

lemma Slice.mode {v : Hy (Orbit θ)} (g : B.Slice a (@v)) :
    Ev (Mode v) := by
  obtain ⟨x,y,c,-,-,p,q,rfl,-⟩ := g
  exact filter_all _i => ((¡q.mode).sub ¡p.mode).smul _

namespace Tuned

variable [RegAPI] [MoserAPI] [Wiring.API] [ClipAPI] [He.DampAPI]
  [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI]

variable (s : B.Tuned d h a m) (g : Exacting d h (B.signal a m))
include s g

omit [RegAPI] [MoserAPI] [Wiring.API] [ClipAPI] [He.DampAPI]
  [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI] in
lemma slice_h (ht : h ≺₀ 1) : B.Slice a (h⁻¹ • (c10 m - c00 m)) :=
  ⟨c00 m,c10 m,h,s.step,ht,s.halo.corner _ (.of_forall (by simp)),
   s.halo.corner _ (.of_forall (by simp [Dial.rect,two])),
   rfl,(g.silent s.toScalePair).1⟩

/-- Once the horizontal coefficient is small, mixed linearization
becomes an ordinary secant. Replace the last corner by a parallelogram,
and use box estimates at a *smaller* horizontal step. -/
lemma slice_m (small : h⁻¹ • (c10 m - c00 m) ≺₀g[B.level (bar θ 10) univ] 1) :
    B.Slice a (h⁻¹ • twist d.probe m) := by
  have u : h ≲ 1 := Bound.of_at 1 (s.step.mono fun e => by
    rw [one_mul, abs_one, abs_of_pos e.1]; exact e.2)
  have step := probe_step d
  have side : c10 m - c00 m ≺₀g[B.level (bar θ 10) univ] h := by
    simpa only [mul_one] using (level_valid.evValid.unscale s.step.ne).mp small
  let x : Hy (Orbit θ) := c01 m + (c10 m - c00 m)
  let q : HC (Orbit θ) := quad (c00 m) (c10 m) (c01 m) x
  have a₀ : B.Halo (c00 m) := s.halo.corner _ (.of_forall (by simp))
  have a₁ : B.Halo (c10 m) := s.halo.corner _ (.of_forall (by simp [Dial.rect,two]))
  have a₂ : B.Halo (c01 m) := s.halo.corner _ (.of_forall (by simp [Dial.rect,two]))
  have a₃ : B.Halo x := a₂.add (side.trans_base u)
    (filter_all _i => (¡a₁.mode).sub ¡a₀.mode)
  have pure : h⁻¹ • twist d.probe (B.signal a q) ≺₀g[strings 0 univ] 1 := by
    apply (strings_valid.evValid.unscale s.step.ne).mpr
    simp only [mul_one]
    apply strings_valid.evValid.twist_shrink s.step step
    have zero : Ev (0 = twist d.probe q) := by
      apply Ev.of_forall
      intro _
      rw [twist, ← smul_sub]
      change _ = _ • (x - c10 m - (c01 m - c00 m))
      rw [show x - c10 m - (c01 m - c00 m) = 0 by unfold x; abel, smul_zero]
    have rise := down (s.low.vertical step) (show bar θ 10 ≤ _ by upar at s.valid.tower)
    filter_upwards [level_valid.evValid.two_shrink (x := q) s.step step
        (a₀.level s.toFirm) side rise (level_valid.evValid.zero.congr zero)] with _ sq
    exact (BoxHalo.two (m := q) a₀ a₁ a₂ a₃).signal (m := q) s.toBook s.allowed.bound
      (.of_forall rfl)
      (down_box sq (by upar at s.valid.tower [(buf_margin s.valid).1]))
      (by upar at s.valid.tower)

  refine ⟨x,c11 m,h*d.probe,s.step.mul step,
    by simpa only [one_mul] using u.mul_little s.probe_tiny.little,
    a₃,s.halo.corner _ (.of_forall (by simp [Dial.rect,two])),?_, ?_⟩
  · funext
    rw [twist, ← smul_sub, ← mul_smul, mul_inv]
    congr 1
    exact (show ∀ a b c d : Orbit θ, a-b-(c-d) = a-(c+(b-d)) from by intros; abel)
      (c11 m) (c10 m) (c01 m) (c00 m)
  intro t r v e
  refine (((g.silent s.toScalePair).2.sub (silent pure)) t r v e).congr (.of_forall ?_)
  intro _
  congr 1
  simp only [twist, ← smul_sub, ← mul_smul, mul_inv]
  congr 1
  exact (show ∀ a b c d : Strand θ, a-b-c-(d-b-c) = a-d from by intros; abel)
    (B.signal a (c11 m)) (B.signal a (c10 m))
    (B.signal a (c01 m) - B.signal a (c00 m)) (B.signal a x)

end Tuned

section
omit [Cusp.Engine]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma match_limits {a b : E} {c : Hy ℝ} {x₁ x₂ y₁ y₂ : Hy E}
    (x : Near (𝓝 a) (c⁻¹ • (x₂ - x₁))) (y : Near (𝓝 b) (c⁻¹ • (y₂ - y₁)))
    (h : Near (𝓝 0) (c⁻¹ • ((x₂-y₂) - (x₁-y₁)))) : a = b :=
  sub_eq_zero.mp ((x.sub y).eq_of_eq h
    (.of_forall (by intro; rw [← smul_sub, sub_sub_sub_comm])))

lemma near_deriv [CompleteSpace E] {f : Hy (ℝ → E)} {z : Hy E} {v : E}
    {T : Set ℝ} (hT : IsOpen T) {t : ℝ} (ht : t ∈ T)
    (g : f ≺₀g[ofNorm.cube 2 T] 1)
    (d : Ev (HasDerivAt f (z-v) t)) :
    Near (𝓝 v) z := by
  rw [near_little]
  apply Budget.little_base.mp
  apply gbound_ofNorm_iff.mp
  refine g.map (d.mono fun h _ k => ?_)
  change ‖z-v‖ ≤ _
  rw [← h.deriv, deriv]
  refine (ContinuousLinearMap.le_opNorm ..).trans ?_
  rw [norm_one, mul_one]
  exact (fderiv_le_jnorm le_rfl).trans (cube_jnorm k hT ht)

end

omit [Cusp.Engine] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.dial_near {f : Hy Field} {g : Field} {k : ℕ} {T : Set ℝ}
    (p : f-g ≺₀g[Iso k T] 1) {t : ℝ} (ht : t ∈ T) (x : V 3) :
    Near (𝓝 (g t x)) (f t x) :=
  near_little.mpr (Budget.little_base.mp (gbound_ofNorm_iff.mp
    (p.map (.of_forall fun _ h => Iso_eval h ht x))))

/-- Local limit, retaining the specified regularity. -/
structure Focus (B : Bank θ) (v : Hy (Orbit θ)) (z : Orbit θ) : Prop where
  level : (B.level (bar θ 650) univ).mem z
  thread : Thread shopI z.u
  slab (r s : ℝ) : r < s → v - z ≺₀g[B.level (bar θ 650) (Icc r s)] 1

omit [Cusp.Engine] in
lemma raw_dir (hv : θ.Valid) {z : Orbit θ} (g : (B.level (bar θ 650) univ).mem z) :
    Cusp.Raw univ z.song.tip :=
  let a := g.choose_spec.2.1
  ⟨⟨.zero,Iso_class (Iso_of_le a.1 (by upar at hv.tower [(buf_margin hv).1])) isOpen_univ⟩,
    fun _ _ => (cube_contDiffOn (cube_of_le a.2 (by upar at hv.tower)) isOpen_univ).contDiffAt
      Filter.univ_mem⟩

variable {z : Orbit θ} {w : Hy (Orbit θ)}

lemma Slice.cusp [Cusp.SecantAPI] (g : B.Slice a (@w)) (h : B.Book)
    (u : B.Focus w z) (t : ℝ) :
    HasDerivAt z.song.tip.q (B.τ.tip.dfield z.song.tip t) t ∧
    B.τ.drem z.song t = z.y t := by
  obtain ⟨x,y,c,hc,-,gx,gy,rfl,p⟩ := g
  let T := Ioo (t-1) (t+1)
  have ht : t ∈ T := ⟨by linarith only,by linarith only⟩
  have k := down (u.slab _ _ (lt_trans ht.1 ht.2)) le_rfl Ioo_subset_Icc_self
  have b := strings_g.mp (level_g.mp k).2
  have v := vol_g.mp (level_g.mp k).1
  have hv := h.valid.tower
  have lx := gx.link h (T := T)
  have ly := gy.link h (T := T)
  have q : Cusp.Chord T B.τ.tip z.song.tip (B.tip x) (B.tip y) c := by
    have raw := raw_dir h.valid u.level
    refine ⟨h.raw _, ⟨raw.reg.mono (subset_univ _),fun t _ => raw.qclass t trivial⟩,
      lx.raw, ly.raw, lx.hush, ly.hush, hc.mono (·.1),
      Budget.little_base.mp (gbound_ofNorm_iff.mp v.2.2), ?_,
      b.1.iso_of_le (by upar at hv [(buf_margin h.valid).1]),
      b.2.1.map (.of_forall fun _ h => cube_of_le h (by upar at hv))⟩
    refine Iso_evValid.zero.congr (.of_forall ?_)
    intro _
    change 0 = _ • (B.τ.setup.localS - B.τ.setup.localS) - 0
    rw [sub_self, smul_zero, sub_zero]
  have tape : Cusp.TapeChord θ B.τ.P 0 B.radius B.loop.tape z.song.tape x.tape y.tape c :=
    ⟨h.pages, ⟨_, u.level.choose_spec.1.2.1⟩, (vol_g.mp (level_g.mp gx.close).1).2.1,
      (vol_g.mp (level_g.mp gy.close).1).2.1,v.2.1⟩
  have span := Span.Ioo (lt_trans ht.1 ht.2)
  have ok := (h.reg.mono (subset_univ T)).toWell
  constructor
  · have dz := ((q.vraw.qclass t ht).differentiableAt (by decide)).hasDerivAt
    have e := near_little.mpr (Cusp.SecantAPI.field h.valid span ok.toFine q ht)
    have k : Near (𝓝 (deriv z.song.tip.q t))
        (c⁻¹ • (deriv (B.tip y).q t - deriv (B.tip x).q t)) := by
      refine near_deriv isOpen_Ioo ht q.hush.q ?_
      filter_upwards [lx.raw,ly.raw] with _ x y
      have dx := ((x.qclass t ht).differentiableAt (by decide)).hasDerivAt
      have dy := ((y.qclass t ht).differentiableAt (by decide)).hasDerivAt
      exact ((dy.sub dx).const_smul _).sub dz
    rwa [← match_limits k e (p t _ 0 origin).snd.fst]
  funext r
  have e := near_little.mpr (Cusp.SecantAPI.play h.valid span h.pos h.radius
    (by norm_num) ok q tape ht r).1
  have n : Near (𝓝 (z.u t r - B.τ.dcusp z.song t r))
      (c⁻¹ • ((y.u t r - B.cusp y t r) - (x.u t r - B.cusp x t r))) :=
    ((b.1.dial_near ht r).sub e).congr (.of_forall (by
      intro; rw [sub_sub_sub_comm, smul_sub _ (_ - _) (_ - _)]; rfl))

  have yy : Near (𝓝 (z.y t r)) (c⁻¹ • (y.y t r - x.y t r)) :=
    b.2.2.dial_near ht r
  exact match_limits n yy (p t _ r origin).snd.snd

omit [Cusp.Engine] in
lemma iso_wave [RegAPI] {u : Field} (p : (Iso 10 univ).mem u) (hp : u.Per univ) :
    (Wave 6 univ).mem u :=
  let i := (fixed_bound p).const_box Iso_evValid default
  have g := lift_wave (i.box_dial_class (by decide))
    ((i.box_iso_tri (k := 9) (.of_forall fun _ => hp)).box_tri_ws (s' := 6)
      (by norm_num) (by decide))
  ev_const.mp (GBound.of_const_box g).mem

variable [RegAPI] [ClipAPI] [He.DampAPI] [PanelAPI] [MoserAPI] [Wiring.API] [Cusp.SecantAPI]

/-- Identification as a tangent solution. -/
theorem Slice.tune (g : B.Slice a (@w)) (h : B.Firm) (fr : a⁻¹ - B.τ.k⁻¹ ≺₀ 1)
    (u : B.Focus w z) :
    B.τ.TuneOn true univ z.song ∧ B.τ.drem z.song = z.y := by
  have c := g.cusp h.toBook u
  have l := u.level.choose_spec.2.1.1
  have hv := h.valid.tower
  refine ⟨⟨Iso_class (Iso_of_le l (by unfold Turf.xt; upar at hv)) isOpen_univ,
    u.thread.per,u.thread.fits le_rfl (iso_wave ⟨_,Iso_of_le l (by upar at hv)⟩ u.thread.per),
    (raw_dir h.valid u.level).qclass,fun t _ => (c t).1,?_⟩,
    funext fun t => (c t).2⟩
  intro t _ r hr
  obtain ⟨x,y,b,hb,ht,gx,gy,rfl,p⟩ := g

  have ray := (h.equipped 6).secant B.props.γ h.studio.damp h.pos (u := B.τ.u)
    slotsGauge_valid.zero_mem slotsGauge_valid.zero_mem
    ⟨_,Iso_of_le h.level.choose_spec.2.1.1 (by upar at hv)⟩ ⟨_,Iso_of_le l (by upar at hv)⟩
    h.per u.thread.per hb ht (.of_forall (h.equipped 6)) .refl fr (x₁ := 0) (x₂ := 0)
    (by simp only [sub_zero]; exact Wiring.slots_ev.zero)
    (by simp only [sub_zero, smul_zero]; exact Wiring.slots_ev.zero)
    (u₁ := x.u) (u₂ := y.u) (filter_all _i => ⟨(¡gx.mode).u.per,(¡gy.mode).u.per⟩)
    ((strings_g.mp (level_g.mp gx.close).2).1.iso_of_le (by upar at hv))
    ((strings_g.mp (level_g.mp gy.close).2).1.iso_of_le (by upar at hv))
    (fun _ _ e => (strings_g.mp (level_g.mp (u.slab _ _ e)).2).1.iso_of_le (by upar at hv))
    t r
  have eq : Near (𝓝 (B.τ.linF true z.u t r))
      (b⁻¹ • ((B.build a y).cF B.props t r - (B.build a x).cF B.props t r)) := by
    rw [(Light.fed_i h.studio.setup).ray h.ready hr,
      ← show B.τ.scene = Light.stage (-1) B.τ.setup 0 from h.shrink] at ray
    simp only [h.beam_eq]
    exact near_little.mpr ray
  have f := (vol_g.mp (level_g.mp (u.slab t (t+1) (by linarith only))).1).1.dial_near
    (left_mem_Icc.mpr (by linarith only)) r
  exact match_limits eq f (p t _ 0 hr).fst

end Stab.Checker.Bank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
