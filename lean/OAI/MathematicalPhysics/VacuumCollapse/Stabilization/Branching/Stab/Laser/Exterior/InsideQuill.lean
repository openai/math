module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.InsideArrangement
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeStation
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.MoldStencil
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserVenue
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

open scoped Extensions.Matrix

/-!
# Solving for the slow correction

The provision and solution ingredients used,
including the column lifts.

## Provisioning the mean force

A source from an exterior sheet is split by solving away the corner
singularity. We pull into the wedge sector and apply the indicial correction
there to gain one order. Its supported response also provides the first
piece of the mean solution. Afterwards we knit the remaining, now
smoothly bounded exterior source together with the interior pieces (all
echo translates of the diamonds). A mold extension to the spatial torus
gives a smooth global echo source.

* `quill_writes`: writes the forcing assuming a general smooth extension
  principle `Composes`.
* `Pressroom.composes`: that principle.
* `Atelier.writes`: result given station supplies and decoder tuning.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology Branching.Ultra SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Engine Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Wedge SmoothBranching.Wedge
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix
set_option genInjectivity false
set_option genSizeOf false

namespace Board

variable {θ : Turf} {B : Board θ} {β : Budget}

/-- Source signed as RHS (negative of the mean defect). -/
structure Quill (B : Board θ) (β : Budget) (d : ℝ) (z : Hy ℂ)
    (m : Hy (Duo TenField)) : Prop where
  field (i) : WField β B.S (fare B.P z) (d-1) (m i ∘ B.X)
  flat (i) : WSmooth β B.flat (fare B.P z) (m i)
  echo : Ev (Repeats z (tx B.P 0) B.E m)

def minusMean (t : Duo Soft) : Duo TenField := fun i => -(t i).1

variable {d : ℝ} {z : Hy ℂ}

lemma quill_test (a : B.Axle) {t : Hy (Duo Soft)}
    (h : (B.softPair z (d-1) B.sector).test β 1 t) :
    B.Quill β d z (minusMean t) where
  field i := by
    apply WField.neg
    obtain ⟨_,s,b,m⟩ := (B.soft_test).mp (h.1 i)
    simp only [one_mul,fee] at s b
    refine ⟨(t i).2 ∘ B.X, fun y hy => ?_, b, m.mono fun k x hx => sub_eq_zero.mpr (k hx)⟩
    have h := s (B.X y) (hy.mono fun hy => ⟨_,hy,rfl⟩)
    simp only [X_time] at h
    exact h.comp_centered (a.X_jet _ (hy.mono fun hz => (a.sector_valid.norm_lt hz.2).le))
  flat i := by
    apply WSmooth.neg
    simpa only [one_mul,fee,WSmooth] using ((B.soft_test).mp (h.1 i)).1
  echo := h.2.mono fun k x hx => (k.1 x hx).neg

/-- Complexification, in sector coordinates. -/
def recto (B : Board θ) (m : Duo TenField) : Cx TenField :=
  Duo.cx fun i => m i ∘ B.X

lemma recto_key (m : Duo TenField) (i) : B.recto m (Duo.key i) = m i ∘ B.X :=
  Duo.cx_key ..

variable {m : Hy (Duo TenField)} {r : ℝ}

lemma active_key_lc (B : Board θ) : B.τ.active = B.key.lc := by
  funext x
  exact congrArg (fun j => Reduced.form.lin (B.key.param x,j)) (congrFun (Ground.uncurry_j2 B.τ.u) x)

lemma wfield_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Hy Sector}
    {A : Hy (ℝ → ℝ)} {b : Hy ℝ} {f : Hy (Sp → E)} (r : ℝ)
    (h : WField β S A b f) : WField β S A b (r • f) :=
  h.map (r • ContinuousLinearMap.id ℝ _)

lemma Quill.recto_field (h : B.Quill β d z m) (w : ℂ) :
    WField β B.S (fare B.P z) (d-1) (B.recto m w) := by
  simp only [recto,Duo.cx_apply]
  exact (wfield_scale w.re (h.field false)).sub (wfield_scale w.im (h.field true))

lemma recto_turn {m : Duo TenField} {z : ℂ} (h : Repeats z (tx B.P 0) B.E m)
    (a : B.Axle) (w : ℂ) {x} (hx : x ∈ B.S.domain) :
    B.recto m w (x + tx B.P 0) = B.recto m (w*z) x := by
  have e := (h _ (a.sector_sub ⟨_,hx,rfl⟩)).probe w
  simpa only [recto,Duo.cx_apply,Pi.sub_apply,Pi.smul_apply,Function.comp_apply,a.X_add] using e

/-- Radius localizing the sector inversion. -/
structure Nib (B : Board θ) (r : ℝ) : Prop where
  pos : 0 < r
  short {x} : x ∈ B.D → ‖sp (B.unX x)‖ ≤ r → x ∈ B.sector

lemma Axle.nib (a : B.Axle) : ∃ r, B.Nib r := by
  have hs := a.sector_valid
  have hr : B.S.ρ 0 < B.S.R := by
    rw [Sector.ρ, sp_zero, Frame.Rates.rho_zero]
    exact hs.R_pos
  obtain ⟨r,hp,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hs.continuous_ρ.continuousAt.eventually (gt_mem_nhds hr)).and
      ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds hs.bot_neg)))
  refine ⟨_, lt_min hp a.rad_pos, fun hx h => a.mem_sector.mpr ⟨trivial,?_⟩⟩
  rw [B.sp_unX] at h ⊢
  have e := hr (Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (le_min_iff.mp h).1))
  exact ⟨e.1,e.2,((B.M.mem_D ..).mp hx).2 (le_min_iff.mp h).2⟩

abbrev Pen (B : Board θ) (d : ℝ) (z : Hy ℂ) :=
  InverseGap .base B.S (0.44 * θ.α) B.τ.activeAl (fare B.P z) d

def verso (B : Board θ) (d r : ℝ) (z : ℂ) (m : Duo TenField) : Duo TenField :=
  Duo.ofCx (B.S.correct B.τ.activeAl (0.44 * θ.α) (fare B.P z) d r (B.recto m))

/-- Supported starter from the sector. -/
def stroke (B : Board θ) (d r : ℝ) (z : ℂ) (m : Duo TenField) : Duo TenField :=
  fun i => B.verso d r z m i ∘ B.unX

/-- Contribution of the starter, computed in aligned coordinates. -/
def strokeOp (B : Board θ) (d r : ℝ) (z : ℂ) (m : Duo TenField) : Duo TenField :=
  fun i => applyLC B.τ.activeAl (B.verso d r z m i) ∘ B.unX

/-- Outstanding duty after the starter. -/
def spill (B : Board θ) (d r : ℝ) (z : ℂ) (m : Duo TenField) :=
  m - B.strokeOp d r z m

variable [CorrectAPI]

lemma Quill.verso_solves (h : B.Quill β d z m) (p : B.Pen d z) (n : B.Nib r) (i) :
    WPure β B.S (fare B.P z) d (B.verso d r z m i) ∧
    WSmooth β B.S.domain (fare B.P z)
      (applyLC B.τ.activeAl (B.verso d r z m i) - m i ∘ B.X) := by
  have s := Sector.correct_works.solves (p.mono_budget (Budget.base_le β))
    n.pos h.recto_field (Duo.key i)
  simp only [recto_key] at s
  exact s

/-- The starter and its contribution are both silent on the flat region. -/
structure Blank (B : Board θ) (d r : ℝ) (z : ℂ) (m : Duo TenField) (i : Bool) (x : Sp) : Prop where
  verso : B.verso d r z m i =ᶠ[𝓝 (B.unX x)] 0
  stroke : B.stroke d r z m i =ᶠ[𝓝 x] 0
  duty : B.spill d r z m i =ᶠ[𝓝 x] m i

lemma blank_of_lower (a : B.Axle) (n : B.Nib r) {z : ℂ} {m : Duo TenField} {i}
    (h : Set.EqOn (B.verso d r z m i) 0 B.S.lower) {x} (hx : x ∈ B.flat) :
    B.Blank d r z m i x := by
  have v : B.verso d r z m i =ᶠ[𝓝 (B.unX x)] 0 := by
    rcases le_or_gt ‖sp (B.unX x)‖ r with h' | h'
    · have uy := a.mem_sector.mp (n.short hx.1.1 h')
      apply h.eventuallyEq_of_mem (a.sector_valid.isOpen_lower.mem_nhds _)
      by_contra hy
      exact hx.2 ⟨_, ⟨uy,hy⟩, a.X_unX x⟩
    · filter_upwards [continuous_sp.norm.continuousAt.eventually (lt_mem_nhds h')] with y hy
      exact Sector.correct_works.support _ _ _ _ _ _ _ _ hy.le
  have c := a.unX_cd.continuous.continuousAt (x := x)
  refine ⟨v, c.eventually v, ?_⟩
  filter_upwards [c.eventually v.eventually_nhds] with y hy
  apply sub_eq_self.mpr
  rw [strokeOp, Function.comp_apply, applyLC, j2_congr hy, reads_j2.zero]
  exact map_zero (LC.residL _ _ (B.τ.activeAl (B.unX y)))

namespace Quill

variable (h : B.Quill β d z m) (a : B.Axle) (p : B.Pen d z) (n : B.Nib r)
include h a p n

lemma blank_flat (i) : Ev (∀ x ∈ B.flat, B.Blank d r z m i x) :=
  (h.verso_solves p n i).1.lower.mono fun v _ hx => blank_of_lower a n v hx

lemma soft_stroke (i) :
    (B.soft z d Set.univ).test β 1 (B.stroke d r z m i, 0) := by
  rw [soft_test]
  simp only [one_mul,sub_zero,stroke,← Function.comp_assoc]
  have v := (h.verso_solves p n i).1
  have e (f : TenField) : (f ∘ B.unX) ∘ B.X = f :=
    funext fun x => congrArg f (a.unX_X x)
  simp only [e]
  refine ⟨fun x hx => AllJetAt.zero.congr ?_, fun _ _ => .zero, v.band, v.lower⟩
  exact ((h.blank_flat a p n i).and hx).mono fun hv => (hv.1 _ hv.2).stroke

lemma smooth_spill (i) : WSmooth β B.E (fare B.P z) (B.spill d r z m i) := by
  intro x hx
  by_cases hb : Ev (x ∈ B.band)
  · have s := (h.verso_solves p n i).2.neg (B.unX x)
      (hb.mono fun hy => a.mem_sector.mp (B.band_subset hy))
    simp only [neg_sub, unX_time] at s
    refine (s.comp_centered (a.unX_jet _ (hx.mono fun hx => a.E_sp hx))).congr ?_
    exact .of_forall (.of_forall fun y => by beta_reduce; rw [Pi.sub_apply, Function.comp_apply, a.X_unX]; rfl)
  · have hf : Ev (x ∈ B.flat) := hx.and (ev_not.mpr hb)
    exact (h.flat i x hf).congr (((h.blank_flat a p n i).and hf).mono fun hy => (hy.1 _ hy.2).duty)

end Quill

/-- The ordinary-data version; this also supplies ordinary echoes. -/
structure Letter (B : Board θ) (d r : ℝ) (z : ℂ) (m : Duo TenField) : Prop where
  axle : B.Axle
  quill : B.Quill .base d z m
  pen : B.Pen d z
  nib : B.Nib r
  period : Function.Periodic B.τ.activeAl (tx B.P 0)

namespace Letter

variable {z : ℂ} {m : Duo TenField} (h : B.Letter d r z m) {x : Sp}
include h

lemma blank (i) (hx : x ∈ B.flat) : B.Blank d r z m i x :=
  ev_const.mp (h.quill.blank_flat h.axle h.pen h.nib i) x hx

lemma verso_reg (hx : x ∈ B.E) (i) :
    ContDiffAt ℝ ∞ (B.verso d r z m i) (B.unX x) := by
  by_cases hb : x ∈ B.band
  · exact WPure.Std.contDiffAt (h.quill.verso_solves h.pen h.nib i).1 h.axle.sector_valid
      (h.axle.mem_sector.mp (B.band_subset hb))
  · exact contDiffAt_const.congr_of_eventuallyEq (h.blank i ⟨hx,hb⟩).verso

lemma verso_cx (w : ℂ) :
    (B.verso d r z m).cx w (x + tx B.P 0) = (B.verso d r z m).cx (w*z) x := by
  rw [← tx_sp x, ← tx_add, verso, Duo.cx_ofCx, add_zero]
  apply Sector.correct_works.echo h.pen h.nib.pos h.quill.recto_field rfl
  · intro t y _
    simpa only [← tx_add, add_zero] using h.period (tx t y)
  · intro w t y hy
    simpa only [← tx_add,add_zero] using
      recto_turn (ev_const.mp h.quill.echo) h.axle w (x := tx t y)
        ⟨trivial,by rwa [sp_tx]⟩

lemma verso_turn (x : Sp) : Turns z (fun i => B.verso d r z m i x)
    (fun i => B.verso d r z m i (x + tx B.P 0)) :=
  .of_probe fun w => by
    simpa only [Duo.cx_apply,Pi.sub_apply,Pi.smul_apply] using h.verso_cx (x := x) w

lemma stroke_echo : Repeats z (tx B.P 0) B.E (B.stroke d r z m) := by
  intro x _
  simpa only [stroke,Function.comp_apply,h.axle.unX_add] using h.verso_turn (B.unX x)

lemma spill_echo : Repeats z (tx B.P 0) B.E (B.spill d r z m) := by
  intro x hx
  have g : Slides z (B.unX x) (tx B.P 0) 0 0 (B.verso d r z m) (B.verso d r z m) :=
    ⟨.of_forall fun _ => rfl, .of_forall h.verso_turn⟩
  have j := (g.jet reads_j2 contDiffAt_const (h.verso_reg hx)).turn.self_of_nhds
  have q : Turns z (fun i => B.strokeOp d r z m i x)
      (fun i => B.strokeOp d r z m i (x + tx B.P 0)) := by
    simp only [strokeOp,Function.comp_apply,h.axle.unX_add,applyLC,h.period _]
    exact j.clm (LC.residL _ _ (B.τ.activeAl (B.unX x)))
  exact (ev_const.mp h.quill.echo x hx).sub q

lemma hear_zero (i) : B.HeardEq (B.stroke d r z m i) 0 :=
  fun _ hx => (h.blank i (h.axle.sensor_flat hx)).stroke

lemma hum_eq [Sample.API] (a : B.Theatre) (i) (hx : x ∈ B.E) :
    B.hum (B.stroke d r z m i) x = B.strokeOp d r z m i x := by
  rw [hum, a.speaker (fun _ _ => rfl) .zero (h.hear_zero i), a.mute, strokeOp]
  have al : B.τ.activeAl (B.unX x) = (B.key.lc (B.X (B.unX x))).push
      (j2 B.unX (B.X (B.unX x))) := by
    rw [Take.activeAl,active_key_lc]
    rfl
  rw [Function.comp_apply, applyLC, al, h.axle.X_unX, LC.resid_push, stroke,
    ← j2_comp ((h.verso_reg hx i).of_le (by decide))
      (h.axle.unX_cd.contDiffAt.of_le (by decide)),
    Key.lc, Reduced.lin_resid (z := B.key.state x) (a.core.base_good hx.1)]
  rfl

lemma at_edge (i) {T} (ht : B.key.Range T) {j} (hx : x ∈ B.key.overlap j T) :
    B.Blank d r z m i x :=
  h.blank i ⟨h.axle.balcony ht hx, fun hb =>
    h.axle.balcony_off ht hx (h.axle.sector_chip (B.band_subset hb))⟩

end Letter

/-- Smoothness footprint of the eventual forcing, piecewise or global. -/
abbrev Costs (B : Board θ) (β : Budget) (U : Set Sp) (z : Hy ℂ) (u : Hy (Duo TenField)) :=
  ∀ i, WSmooth β U (fare B.P z) (u i)

abbrev CostsStd (B : Board θ) (U : Set Sp) (z : ℂ) (u : Duo TenField) := B.Costs .base U z u

structure Verses (B : Board θ) (β : Budget) (U : Set Sp) (z : Hy ℂ) (u : Hy (Duo TenField)) : Prop where
  rich : B.Costs β U z u
  cheap : Ev (B.CostsStd U z u)
  echo : Ev (Repeats z (tx B.P 0) U u)

/-- Globalization task. -/
structure Script (B : Board θ) (β : Budget) (T : ℝ) (z : Hy ℂ) (u : Hy (Duo TenField))
    (f : Slot B.key → Hy MeanFn) : Prop extends B.Verses β B.E z u where
  through (q) : BoundedOn β (B.fleet.diamond q.1 T) (f q)
  matchOn (q) : Ev (Set.EqOn (f q) (u q.2) (B.key.overlap q.1 T))

/-- Station supplies for the quill. -/
structure Supplies (B : Board θ) (d : ℝ) (z : Hy ℂ) : Prop where
  pen : B.Pen d z
  std : Ev (let z : ℂ := z; B.Pen d z)
  period : Function.Periodic B.τ.activeAl (tx B.P 0)

/-- Letter and rich-footprint counterpart. -/
structure Written (B : Board θ) (β : Budget) (d r : ℝ) (z : Hy ℂ)
    (m : Hy (Duo TenField)) : Prop where
  rich : B.Quill β d z m
  pen : B.Pen d z
  axle : B.Axle
  nib : B.Nib r
  letter : Ev (B.Letter d r z m)

omit [CorrectAPI] in
lemma supplies_write (s : B.Supplies d z) (a : B.Axle) (n : B.Nib r) {t : Hy (Duo Soft)}
    (g : (B.softPair z (d-1) B.sector).Ok β 1 t) :
    B.Written β d r z (minusMean t) :=
  ⟨quill_test a g.hi,s.pen,a,n,(s.std.and g.lo).mono fun h =>
    ⟨a,quill_test a h.2,h.1,n,s.period⟩⟩

namespace Written

variable (w : B.Written β d r z m)
include w

lemma verses : B.Verses β B.E z (B.spill d r z m) :=
  ⟨w.rich.smooth_spill w.axle w.pen w.nib,
    w.letter.mono fun h => h.quill.smooth_spill h.axle h.pen h.nib,
    w.letter.mono fun h => h.spill_echo⟩

lemma test : (B.softPair z d Set.univ).test β 1 (fun i => (B.stroke d r z m i,0)) :=
  ⟨w.rich.soft_stroke w.axle w.pen w.nib, w.letter.mono fun h =>
    ⟨h.stroke_echo, fun _ _ => .zero⟩⟩

lemma ok : (B.softPair z d Set.univ).Ok β 1 (fun i => (B.stroke d r z m i,0)) :=
  ⟨w.test, w.letter.mono fun h =>
    Written.test (β := .base) ⟨h.quill,h.pen,h.axle,h.nib,.of_forall h⟩⟩

end Written

/-- Interface from the globalizer. -/
def Composes (B : Board θ) (z : Hy ℂ) : Prop :=
  ∀ {β T} {u : Hy (Duo TenField)} {f}, B.key.Range T → B.Script β T z u f →
    ∃ F : Hy ChorusForce, B.Libretto β z F ∧ B.ExtendsF T f F ∧
      Ev (∀ i, Set.EqOn (forceOf F i) (u i) B.E)

variable {k : Mode} {t : Hy Timbre} {T : ℝ} {f : Slot B.key → Hy MeanFn}

omit [CorrectAPI] in
lemma depth_pitch (k : Mode) : pitch θ k.tangent = k.depth θ - 1 := by
  rw [pitch,Mode.depth]; split <;> ring

lemma Couplet.script (c : B.Couplet k β T t f)
    (w : B.Written β d r k.z (minusMean t.1)) :
    B.Script β T k.z (B.spill d r k.z (minusMean t.1)) f where
  toVerses := w.verses
  through := c.through
  matchOn q := (w.letter.and (c.matchOn q)).mono fun h _ hx =>
    (h.2 hx).trans (h.1.at_edge q.2 c.reach hx).duty.self_of_nhds.symm

variable [Tracks] [Cusp.Engine] [Sample.API]

lemma quill_writes {o : Organ θ} {pg} (h : B.Supplies (k.depth θ) k.z) (a : B.Theatre)
    (ha : B.Allowed k.pin k.z) (tune : B.Tuned o pg) (compose : B.Composes k.z) :
    B.Writes o k := by
  intro β T t f _ c
  obtain ⟨r,n⟩ := a.toAxle.nib
  have g := c.ok
  rw [depth_pitch] at g
  have w := supplies_write h a.toAxle n g
  obtain ⟨F,F1,F2,F3⟩ := compose c.reach (c.script w)
  let v : Hy (Duo TenField) := B.stroke (k.depth θ) r k.z (minusMean t.1)
  obtain ⟨s,sv,sr⟩ := tune.insert_field ha
    (by rw [Mode.depth]; split <;> simp) (f := v) w.ok
  refine ⟨F, (fun i => (v i,0)), s, F1, F2, ⟨sv,sr⟩, fun q => ?_, ?_⟩
  · exact w.letter.mono fun l _ hx => (l.at_edge q.2 c.reach hx).stroke.self_of_nhds
  · filter_upwards [w.letter,F3] with _ l eqn i x hx
    dsimp only [v]
    rw [l.hum_eq a i hx, eqn i hx]
    simp only [spill,Pi.sub_apply,minusMean,Pi.neg_apply]
    abel

end Board

namespace Board
open scoped SmoothBranching.Ultra.UPar

variable {θ : Turf} {B : Board θ} {z : Hy ℂ} {pin : Bool}

lemma pitch_depth_lower (h : θ.Valid) (k : Mode) :
    θ.S + (1:ℝ) ≤ k.depth θ := by
  rw [Mode.depth,Turf.prominence]
  split <;> upar at h.tower

lemma floor_rate (hz : B.Allowed pin z) (hp : 0 < B.P) :
    Ev (-2 * B.τ.γ ≤ rate B.P z) :=
  hz.lower.mono fun h => (le_div_iff₀ hp).mpr
    ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).mpr h)

lemma inhales (hz : B.Allowed pin z) (hp : 0 < B.P)
    (hr : B.τ.rates.Valid θ.a) : Breath B.τ.rates.κ (fare B.P z) := by
  have ha : 0 < θ.α := Frame.common_pos _
  have ha' : θ.α ≤ 0.01 := (Frame.common_small hr.large).le
  have he : -(0.1 * B.τ.rates.κ) ≤ -2 * B.τ.γ := by
    rw [Take.γ, ← mul_assoc, ← neg_mul]
    refine mul_le_mul_of_nonneg_right ?_ hr.κ_pos.le
    linarith only [pow_le_pow_left₀ ha.le ha' 9]
  exact Breath.exp (rate_bound _ (cost hz)) ((floor_rate hz hp).mono fun h => he.trans h)

/-- Geometry and station facts for provision. -/
structure Atelier (B : Board θ) : Prop extends B.Theatre where
  valid : θ.Valid
  rates : B.τ.rates.Valid θ.a
  active : WWindow B.τ B.S (θ.S + 1) B.τ.activeAl

lemma atelier_of_vocal [Cusp.Engine] [Tracks] [Gear.Climate] [StationAPI]
    {v : Show θ} (a : B.Theatre) (ht : θ.Valid) (hr : B.τ.rates.Valid θ.a)
    (h : Vocal v B.τ B.M) : B.Atelier :=
  ⟨a,ht,hr,(StationAPI.windows h (w := 1) (.of_forall (by norm_num))).active⟩

lemma Atelier.pen (a : B.Atelier) (hz : B.Allowed pin z) (k : Mode) :
    B.Pen (k.depth θ) z :=
  (a.active.gap (inhales hz a.toAxle.P_pos a.rates)).mono_b
    (.of_forall (pitch_depth_lower a.valid k)) (.const _)

lemma Atelier.supplies (a : B.Atelier) {k : Mode} (hz : B.Allowed k.pin k.z) :
    B.Supplies (k.depth θ) k.z where
  pen := a.pen hz k
  std := (allowed_std hz).mono fun h => a.pen h k
  period x := by
    rw [← tx_sp x, ← tx_add, add_zero]
    exact ev_const.mp a.active.periodic _ _

end Board

/-! ## Globalization by knitting and dressing -/

namespace Board

open Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray

variable {θ : Turf} {B : Board θ} {T : ℝ} {β : Budget}

/-- Individual interior pieces, here on a common ordinary-data index. -/
abbrev Patches (B : Board θ) := Fin B.count → Duo TenField

structure Thread (B : Board θ) (T : ℝ) (z : ℂ) (u : Duo TenField) (f : B.Patches) : Prop where
  axle : B.Axle
  range : B.key.Range T
  ne : z ≠ 0
  echo : Repeats z (tx B.P 0) B.E u
  agree (j i) : Set.EqOn (f j i) (u i) (B.key.overlap j T)

abbrev Mill (B : Board θ) := Fin B.count × ℤ

def SpliceAt (B : Board θ) (T : ℝ) (x : Sp) (q : B.Mill) :=
  x - B.fleet.step q.2 ∈ B.fleet.diamond q.1 T

open Classical in
def knit (B : Board θ) (T : ℝ) (z : ℂ) (u : Duo TenField) (f : B.Patches) : Duo TenField :=
  fun i x =>
    if h : ∃ q, B.SpliceAt T x q then
      let q := h.choose
      zMix (z ^ q.2) i (fun l => f q.1 l (x - B.fleet.step q.2))
    else u i x

variable {x : Sp} {j : Fin B.count} {k : ℤ}

namespace Thread

variable {z : ℂ} {u : Duo TenField} {f : B.Patches} (h : B.Thread T z u f)
include h

lemma unique {q p} (hx : B.SpliceAt T x q) (hy : B.SpliceAt T x p) : q = p := by
  obtain ⟨a,b⟩ := h.axle.fleet_core.toLocalOK.diamond_unique
    (B.fleet.diamond_mono _ h.range.to_max hx) (B.fleet.diamond_mono _ h.range.to_max hy)
  exact Prod.ext a b

lemma splice (hx : B.SpliceAt T x (j,k)) :
    Turns (z ^ k) (fun i => f j i (x - B.fleet.step k)) (fun i => B.knit T z u f i x) := by
  intro i
  have g := Exists.intro _ hx
  beta_reduce
  rw [knit,dite_eq_left g,h.unique g.choose_spec hx]

lemma interior (hx : x ∈ B.fleet.diamond j T) (i) :
    B.knit T z u f i x = f j i x := by
  have e := h.splice (k := 0) (j := j) (x := x) (by simpa [SpliceAt])
  rw [zpow_zero,B.fleet.step_zero,sub_zero] at e
  exact turns_one.mp e i

lemma translated (hx : x ∈ B.E) (k : ℤ) :
    Turns (z ^ k) (fun i => u i x) (fun i => u i (x + B.fleet.step k)) := by
  have step (m : ℤ) := h.echo (x + B.fleet.step m)
    ⟨h.axle.fleet_core.perD hx.1 m, B.fleet.add_mem_exterior hx.2 m⟩
  induction k using Int.induction_on with
  | zero =>
    rw [zpow_zero, B.fleet.step_zero, add_zero]
    exact turns_one.mpr (fun _ => rfl)
  | succ k ih =>
    rw [zpow_add₀ h.ne, zpow_one, B.fleet.step_add, ← add_assoc, h.axle.step_one]
    exact ih.trans (step _)
  | pred k ih =>
    have e := step (-k - 1)
    rw [← h.axle.step_one,add_assoc,← B.fleet.step_add, sub_add_cancel] at e
    rw [zpow_sub₀ h.ne, zpow_one, div_eq_mul_inv]
    exact ih.trans (e.symm h.ne)

lemma exterior (hx : x ∈ B.E) (i) : B.knit T z u f i x = u i x := by
  by_cases g : ∃ q, B.SpliceAt T x q
  · obtain ⟨⟨j,k⟩,g⟩ := g
    have hy : x - B.fleet.step k ∈ B.key.overlap j T :=
      ⟨g, by rw [sub_eq_add_neg, ← B.fleet.step_neg]; exact B.fleet.add_mem_exterior hx.2 _⟩
    have e := h.translated (h.axle.balcony h.range hy) k i
    have eq : (fun i => f j i (x - B.fleet.step k)) = fun i => u i (x - B.fleet.step k) :=
      funext fun i => h.agree j i hy
    rw [sub_add_cancel] at e
    exact (h.splice g i).trans (by rw [eq]; exact e.symm)
  · rw [knit,dite_eq_right g]

end Thread

lemma Axle.cover_at (a : B.Axle) (t : B.key.Range T) (hx : x ∈ B.D) :
    x ∈ B.E ∨ ∃ q, B.SpliceAt T x q := by
  by_cases he : x ∈ B.fleet.exterior
  · exact .inl ⟨hx,he⟩
  change ¬ ∀ _ _, _ at he
  push Not at he
  obtain ⟨j,k,hy⟩ := he
  exact .inr ⟨(j,k), B.fleet.diamond_mono _ t.1 (a.fleet_core.toLocalOK.hole_diamond j hy)⟩

lemma Thread.knit_echo {z : ℂ} {u : Duo TenField} {f : B.Patches} (h : B.Thread T z u f) :
    Repeats z (tx B.P 0) B.D (B.knit T z u f) := by
  intro x hx
  rcases h.axle.cover_at h.range hx with hx|⟨⟨j,k⟩,hx⟩
  · simp only [h.exterior hx,h.exterior ((h.axle.E_per x).mpr hx)]
    exact h.echo x hx
  · have e : x + tx B.P 0 - B.fleet.step (k+1) = x - B.fleet.step k := by
      rw [B.fleet.step_add,h.axle.step_one,add_sub_add_right_eq_sub]
    have hy : B.SpliceAt T (x + tx B.P 0) (j,k+1) := by
      change _ - B.fleet.step (k+1) ∈ _
      rw [e]
      exact hx
    have g := h.splice hy
    rw [e,zpow_add₀ h.ne,zpow_one] at g
    have c := zpow_ne_zero k h.ne
    simpa only [inv_mul_cancel_left₀ c] using ((h.splice hx).symm c).trans g

lemma pack_all {I : Type} [Finite I] {p : Hy (I → Prop)} (h : ∀ i, Ev (p i)) :
    Ev (∀ i, p i) :=
  eventually_all.mpr h

lemma reveal_one {I : Type} [Finite I] {p : Hy (I → Prop)} (h : Ev (∃ i, p i)) :
    ∃ i, Ev (p i) := by
  by_contra! h'
  exact ev_not.mp ((pack_all (fun i => ev_not.mpr (h' i))).mono fun hn ⟨i,g⟩ => hn i g) h

lemma Axle.time_box (a : B.Axle) {x : Hy Sp}
    (hx : Ev (x ∈ B.fleet.diamond j (15 * B.fleet.L))) :
    x 0 ≲ 1 := by
  let c := 15 * B.fleet.L
  have hr := a.fleet_core.L_pos
  have hc : 0 < c := mul_pos (by norm_num) hr
  have hi : c < B.fleet.maxT := by unfold c Fleet.maxT; linarith only [hr]
  have lo := (abs_lt.mp (by simpa [abs_of_pos hc] using hi : |-c| < B.fleet.maxT))
  have up := abs_lt.mp ((abs_of_pos hc).trans_lt hi)
  have g := (a.fleet_core.clock_mono j).monotoneOn
  refine Bound.trans (Bound.of_abs_le ?_)
    (.const (max (- B.fleet.clock j (-c)) (B.fleet.clock j c)))
  filter_upwards [hx] with _ hx
  obtain ⟨y,hy,e⟩ := hx
  have h := dia_time hy
  have s := abs_lt.mp (h.trans hi)
  rw [← e,B.fleet.chart_time]
  refine (abs_le.mpr ⟨?_,?_⟩).trans (le_abs_self _)
  · exact (neg_le.mp (le_max_left _ _)).trans (g lo s (abs_lt.mp h).1.le)
  · exact (g s up (abs_lt.mp h).2.le).trans (le_max_right _ _)

variable {z : Hy ℂ}

lemma fare_box (P : ℝ) (hz : ‖z‖ ≐ 1) {t : Hy ℝ} (ht : t ≲ 1) :
    fare P z t ≐ 1 := by
  simpa only [fare,mul_zero,Real.exp_zero] using
    (fare_comparable P hz (u := 0) (t := t) (by simpa))

lemma cost_cx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Hy E}
    {F : Hy (Duo (E → Ten ℝ))} {A C : Hy ℝ} (hz : ‖z‖ ≲[β] C)
    (hf : ∀ i, AllJetAt β A (F i) x) :
    AllJetAt β (C*A) (F.cx z) x := by
  simp only [Duo.cx_apply]
  exact ((hf false).const_smul (Budget.Bound.trans (.of_abs_le (.of_forall
    ((Complex.abs_re_le_norm _).trans (le_abs_self _)))) hz)).sub
    ((hf true).const_smul (Budget.Bound.trans (.of_abs_le (.of_forall
      ((Complex.abs_im_le_norm _).trans (le_abs_self _)))) hz))

/-- Budget assumptions sufficient for knitting. -/
structure Loom (B : Board θ) (β : Budget) (T : ℝ) (z : Hy ℂ) (u : Hy (Duo TenField))
    (f : Hy B.Patches) : Prop where
  thread : Ev (B.Thread T z u f)
  price : ‖z‖ ≐ 1
  outer : B.Costs β B.E z u
  inner (j i) (x : Hy Sp) : Ev (x ∈ B.fleet.diamond j T) → AllJetAt β 1 (f j i) x

namespace Loom

variable {u : Hy (Duo TenField)} {f : Hy B.Patches} (h : B.Loom β T z u f)
variable {x : Hy Sp} {k : Hy ℤ}
include h

lemma axle : B.Axle := ev_const.mp (h.thread.mono fun g => g.axle)
lemma range : B.key.Range T := ev_const.mp (h.thread.mono fun g => g.range)

lemma ticket (hx : Ev (B.SpliceAt T x (j,k))) (i) :
    ‖Duo.key i * z ^ k‖ ≲ fare B.P z (x 0) := by
  have d := h.axle.time_box (hx.mono fun hy => B.fleet.diamond_mono j h.range.2.le hy)
  have e := (fare_box B.P h.price d).2.mul (Bound.refl (x := ‖z^k‖))
  have g : ‖Duo.key i‖ = 1 := by cases i <;> simp [Duo.key]
  simp only [norm_mul,g]
  refine e.trans (.of_ev_eq (h.thread.mono fun s => ?_))
  rw [← fare_step h.axle.P_pos.ne' s.ne, Pi.sub_apply, B.fleet.step_time,
      h.axle.period,sub_add_cancel]

lemma piece (hx : Ev (B.SpliceAt T x (j,k))) (i) :
    AllJetAt β (fare B.P z (x 0)) (B.knit T z u f i) x := by
  have g := cost_cx (β.of_bound (h.ticket hx i)) (fun i => h.inner j i _ hx)
  simp only [mul_one] at g
  have tr : AllJetAt β 1 (fun y => y - B.fleet.step k - (x - B.fleet.step k)) x := by
    simp only [sub_sub_sub_cancel_right]
    exact jet_sub_id
  apply (g.comp_centered (f := fun y => y - B.fleet.step k) tr).congr
  have op := h.axle.fleet_core.diamond_open j h.range.to_max
  filter_upwards [hx,h.thread] with _ hx s
  have ev : ∀ᶠ y in 𝓝 x, B.SpliceAt T y (j,k) :=
    (continuousAt_id.sub continuousAt_const).eventually (op.mem_nhds hx)
  exact ev.mono fun _ hy => s.splice hy i

lemma knit_costs : B.Costs β B.D z (B.knit T z u f) := by
  intro i x hx
  rcases ev_or.mp (hx.mono fun hx => h.axle.cover_at h.range hx) with hu|hu
  · exact (h.outer i x hu).congr ((hu.and h.thread).mono fun g =>
      (eventually_mem_set.mpr (h.axle.isOpen_E.mem_nhds g.1)).mono fun _ hx => g.2.exterior hx i)
  · have e : Ev (∃ j k, B.SpliceAt T x (j,k)) := hu.mono fun ⟨_,g⟩ => ⟨_,_,g⟩
    obtain ⟨j,g⟩ := reveal_one e
    obtain ⟨k,g⟩ := ev_exists.mp g
    exact h.piece g i

end Loom

lemma twist_std {z : ℂ} (hz : z ≠ 0) : ‖z‖ ≐ 1 := by
  refine ⟨.const _, ‖z‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr hz), .of_forall ?_⟩
  intro
  change |(1:ℝ)| ≤ _ * |‖z‖|
  rw [abs_one,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

def patches (f : Slot B.key → Hy MeanFn) : Hy B.Patches := fun j i => f (j,i)

namespace Script

variable {u : Hy (Duo TenField)} {f : Slot B.key → Hy MeanFn}
variable (s : B.Script β T z u f) (a : B.Axle) (hz : ‖z‖ ≐ 1) (t : B.key.Range T)
include s a hz t

lemma thread : Ev (B.Thread T z u (patches f)) := by
  filter_upwards [s.echo,hz.2.nz (.of_forall one_ne_zero),pack_all s.matchOn] with _ e n m
  exact ⟨a,t,norm_ne_zero_iff.mp n,e,fun j i => m (j,i)⟩

lemma verses : B.Verses β B.D z (B.knit T z u (patches f)) := by
  have w := s.thread a hz t
  refine ⟨Loom.knit_costs ⟨w,hz,s.rich,fun j i => (s.through (j,i)).jet⟩,
          ?_, w.mono fun h => h.knit_echo⟩
  filter_upwards [w, s.cheap, pack_all (fun q => (twin_bounded.mpr (s.through q)).lo)] with _ h c j
  exact Loom.knit_costs ⟨.of_forall h, twist_std h.ne,c,fun l i => tests_unit.mp (j (l,i))⟩

end Script

/-- Dressing on the whole board supplies the forcing. -/
def notate (B : Board θ) (ε : ℝ) (u : Duo TenField) : ChorusForce :=
  let c : TenField →ₗ[ℝ] Ground (Ten ℝ) := ⟨⟨Ground.curry,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  Cx.map (c.comp (dress ε B.P B.D)) u.cx

lemma notate_eq (ε : ℝ) (u : Duo TenField) (w) :
    (B.notate ε u w).uncurry = dress ε B.P B.D (u.cx w) :=
  Ground.uncurry_curry _

structure Pressroom (B : Board θ) (ε : ℝ) : Prop where
  axle : B.Axle
  pos : 0 < ε
  roomy : Roomy ε B.D

lemma Axle.pressroom [MoldAPI] (a : B.Axle) : ∃ ε, B.Pressroom ε := by
  obtain ⟨_,_,_,h⟩ := a.ref
  obtain ⟨_,r,h⟩ := MoldAPI.fit h
  exact ⟨_,a,r,h.roomy_D (by norm_num) (by norm_num)⟩

variable [MoldStencilAPI] {ε : ℝ}

namespace Pressroom

variable (p : B.Pressroom ε)
include p

lemma stats : dresser.Stats ε B.P B.D (Ten ℝ) :=
  p.roomy.dress_stats p.pos p.axle.P_pos

lemma prints (u : Duo TenField) {x} (hx : x ∈ B.D) (i) :
    (B.notate ε u (probe i)).uncurry x = u i x := by
  rw [notate_eq,p.stats.eqOn _ hx]
  rw [show probe i = Duo.key i by cases i <;> rfl]
  exact congrFun (Duo.cx_key u i) x

lemma print_echo {z : ℂ} {u : Duo TenField} (h : Repeats z (tx B.P 0) B.D u)
    (w : ℂ) (t) : B.notate ε u w (t+B.P) = B.notate ε u (w*z) t := by
  funext x
  change dress _ _ _ _ (tx (t+B.P) x) = dress _ _ _ _ (tx t x)
  rw [show tx (t+B.P) x = tx t x + tx B.P 0 by rw [← tx_add, add_zero]]
  have D : Function.Periodic (· ∈ B.D) (tx B.P 0) := fun y => propext (p.axle.D_per y)
  refine (p.stats.echo D _ _).trans (p.stats.localize (fun y hy _ => ?_))
  simpa only [Duo.cx_apply,Pi.sub_apply,Pi.smul_apply] using! (h y hy).probe w

lemma print_cost {u : Hy (Duo TenField)} (hz : ‖z‖ ≐ 1)
    (h : B.Costs β B.D z u) {w : Hy ℂ} (hw : ‖w‖ ≲ 1) :
    WSmooth β Set.univ (fare B.P z) (B.notate ε u w).uncurry := by
  simp only [notate_eq]
  intro x _ k
  apply jet_dress p.pos p.axle.P_pos (.of_forall le_rfl) (.of_forall p.roomy)
  intro y hy
  have g := cost_cx (β.of_bound hw) (fun i => h i y (hy.mono fun g => g.1))
  simp only [one_mul] at g
  apply (g _).mono
  exact β.of_bound (fare_comparable _ hz (.of_abs_le (hy.mono fun g =>
    le_trans g.2.le (le_abs_self _)))).1

lemma print_profile {z : ℂ} {u : Duo TenField} (hz : z ≠ 0)
    (h : B.CostsStd B.D z u) (w : ℂ) :
    Ha.Profile ⊤ (B.notate ε u w) where
  cd := contDiff_iff_contDiffAt.mpr fun x =>
    WSmooth.Std.contDiffAt (p.print_cost (twist_std hz) h (w := w) (.const _)) (Set.mem_univ x)
  per t := p.stats.per (u.cx w) t

lemma libretto {u : Hy (Duo TenField)} (hz : ‖z‖ ≐ 1) (g : B.Verses β B.D z u) :
    B.Libretto β z (B.notate ε u) where
  profile := (g.cheap.and (hz.2.nz (.of_forall one_ne_zero))).mono fun h =>
    p.print_profile (norm_ne_zero_iff.mp h.2) h.1
  shift := g.echo.mono fun h => p.print_echo h
  jets _ x hc hx := (p.print_cost hz g.rich hc x (.of_forall trivial)).mono
    (β.of_bound (fare_box _ hz hx).1)

lemma composes (hz : ‖z‖ ≐ 1) : B.Composes z := by
  intro β T u f t s
  refine ⟨_, p.libretto hz (s.verses p.axle hz t), fun q => ?_, ?_⟩
  · refine (s.thread p.axle hz t).mono fun h x hx => ?_
    have d := p.axle.fleet_core.diamond q.1 (B.fleet.diamond_mono _ t.to_max hx)
    exact (p.prints _ d _).trans (h.interior hx _)
  · exact (s.thread p.axle hz t).mono fun h i _ hx =>
      (p.prints _ hx.1 i).trans (h.exterior hx i)

end Pressroom

lemma Atelier.writes [MoldAPI] [CorrectAPI] [Tracks] [Cusp.Engine] [Sample.API]
    {o : Organ θ} {k : Mode} {pg} (a : B.Atelier) (ha : B.Allowed k.pin k.z)
    (h : B.Tuned o pg) : B.Writes o k := by
  obtain ⟨_,p⟩ := a.toAxle.pressroom
  exact quill_writes (a.supplies ha) a.toTheatre ha h (p.composes (cost ha))

end Board

end
end

/-!
## Anthems: lifting songs through the decoder

Package a forced echo with twists, seam estimates and page bounds.
It gives a decoder chime as well as smooth control away from the tip;
thus we can realize it by slow raw input.

This applies to three cases:
* the control solve against dressed forces (for unpinned jobs;
  uses the seam venue and laser control);
* macro solutions in the pinned exchange;
* column solutions. In the nonlinear family we want raw columns linear in
  parameters; use basis extension to get this, including family estimates.

See `Lector.sing`, `Lector.mass`, `Lector.stanza`, `compose_fugue`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology Branching.Ultra SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

open Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Engine Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Wedge SmoothBranching.Wedge
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix
set_option genInjectivity false
set_option genSizeOf false

namespace Board

variable {θ : Turf}

def beat (θ : Turf) (z : ℂ) (p : Cx Page) (F : ChorusForce) : Cx Drive :=
  Cx.map Drive.accel F + Drive.wind z (Cx.map (Page.long θ).toLinearMap p)

variable [Tracks]

structure Ode (B : Board θ) (pin : Bool) (z : ℂ) (p : Cx Page)
    (F : ChorusForce) (s : Cx (Song θ)) : Prop where
  echo : B.τ.Echo z (beat θ z p F) s
  box (c) : Function.support (p c) ⊆ Page.box B.venue
  pinned : pin = true → p = 0
  smooth (c) : Ha.Profile ⊤ (F c)
  twist : Cx.Twist B.P z F

structure Anthem (B : Board θ) (pin : Bool) (β : Budget) (z : Hy ℂ) (p : Hy (Cx Page))
    (F : Hy ChorusForce) (s : Hy (Cx (Song θ))) : Prop where
  ode : Ev (B.Ode pin z p F s)
  page (n : ℕ) : p ≲g[β, (Page.gauge n).cx] 1
  seam (c : ℂ) : B.τ.slice 0 (s c) ≲g[β, stGauge θ θ.mid] 1
  force (c : ℂ) (x : Hy Sp) : AllJetAt β (fare B.P z (x 0)) (F c).uncurry x

variable {B : Board θ} {β : Budget} {pin : Bool}

section
omit [Tracks]
variable {X : Type} [AddCommGroup X] [Module ℝ X] {g : Gauge X} {u : Hy (Cx X)}

lemma rhythm_cx (hg : g.Valid) (h : ∀ i, u (probe i) ≲g[β,g] 1) :
    u ≲g[β,g.cx] 1 := by
  obtain ⟨a,h₁,r⟩ := h false
  obtain ⟨b,h₂,s⟩ := h true
  refine ⟨_,?_,r.add s⟩
  filter_upwards [h₁,h₂] with _ h₁ h₂
  rw [← Cx.pair_self u]
  exact hg.cx_pair h₁ h₂

lemma rhythm_app (h : u ≲g[β,g.cx] 1) {c : Hy ℂ} {a : Hy ℝ}
    (hc : ‖c‖ ≲[β] a) : u c ≲g[β,g] a := by
  obtain ⟨r,h,k⟩ := h
  exact ⟨_,h.mono (fun l => Gauge.cx_apply l c), by simpa only [one_mul] using k.mul hc⟩
end

def bars (z : ℂ) (p : Cx Page) (c : ℂ) : RunList :=
  fun j => p (c * z ^ j)

namespace Ode

variable {z : ℂ} {p : Cx Page} {F : ChorusForce} {s : Cx (Song θ)}
  (h : B.Ode pin z p F s)
include h

lemma anthem (hp : 0 < B.P) (hz : z ≠ 0) : B.Anthem pin β z p F s where
  ode := .of_forall h
  force := Ha.Profile.twist_allJet h.smooth hp h.twist hz _
  seam c := by
    obtain ⟨r,k⟩ := (h.echo.2.2 c).2
    exact ⟨_,.of_forall k,.const r⟩
  page n := rhythm_cx (Page.gauge_valid n) fun c =>
    ⟨_,.of_forall le_rfl,.const (Weyl.size n (p (probe c)))⟩

lemma drive (c) : (s c).drive = Drive.accel (F c) +
    Drive.signal (fun j => Page.long θ (bars z p c j)) :=
  congrArg (fun y : Cx Drive => y c) h.echo.1

lemma force (c) : (s c).force = F c := by
  rw [Song.force,h.drive]; simp

lemma tape (c j) : (s c).tape j = Page.long θ (bars z p c j) := by
  rw [Song.tape,h.drive]; simp

lemma rates (c) : (s c).rates = 0 := by
  rw [Song.rates,h.drive]; simp

lemma boxed (c j) : tsupport ((s c).tape j) ⊆ Page.box B.venue := by
  rw [h.tape]
  exact (Page.tsupport_long ..).trans (closure_minimal (h.box _) (Page.isClosed_box _))

lemma tagged (c) : B.Tagged pin (bars z p c) :=
  ⟨fun _ => h.box _,fun e => by rw [h.pinned e]; rfl⟩

end Ode

variable {z : Hy ℂ} {p : Hy (Cx Page)} {F : Hy ChorusForce} {s : Hy (Cx (Song θ))}

/-- Stage supplies to run background music. -/
structure OrganLoft (B : Board θ) : Prop extends B.Axle where
  rates : B.τ.rates.Valid θ.a
  venue_pos : 0 < B.venue
  cone : Page.box B.venue ⊆ B.M.cone B.τ.rates
  gauge : (stGauge θ θ.mid).Valid

omit [Tracks] in
lemma Allowed.echo_ne (hz : B.Allowed pin z) : Ev (z ≠ 0) :=
  hz.lower.mono fun h => norm_pos_iff.mp ((Real.exp_pos _).trans_le h)

lemma Allowed.echo_pow (hz : B.Allowed pin z) (a : B.OrganLoft)
    (j : Hy ℤ) : ‖z ^ j‖ ≲[β] fare B.P z (j * B.P) :=
  .of_ev_eq (hz.echo_ne.mono fun ne => echo_exp ne a.P_pos.ne' _)

namespace Anthem

variable (h : B.Anthem pin β z p F s) (a : B.OrganLoft) (hz : B.Allowed pin z)
include h a hz

lemma size (c : ℂ) (k : ℕ) (j : Hy ℤ) :
    Weyl.size k (bars z p c j) ≲[β] fare B.P z (j * B.P) := by
  have hc : ‖c * z ^ j‖ ≲[β] fare B.P z (j * B.P) := by
    simpa only [norm_mul,one_mul] using
      (Budget.Bound.const (b := β) ‖c‖).mul (hz.echo_pow a j)
  obtain ⟨r,l,m⟩ := rhythm_app (h.page k) hc
  exact .trans (.of_le (.of_forall (Weyl.size_nonneg ..)) l) m

lemma taped (c : ℂ) :
    Taped β B.τ.rates B.M.lo (tab θ B.P B.τ.rates (fare B.P z)) (s c).tape where
  box := ⟨_,a.venue_pos,h.ode.mono fun k => k.boxed c⟩
  clears := h.ode.mono fun k j => B.M.clears ((k.boxed c j).trans a.cone)
  size k j t := by
    refine .trans (.of_le (.of_forall (Weyl.size_nonneg ..)) (h.ode.mono fun l =>
      (l.tape c j).symm ▸ Weyl.size_Dv k θ.μ (bars z p c j))) ?_
    cases pin
    · refine (h.size a hz c _ j).trans (.of_le (.of_forall (fare_pos ..).le) ?_)
      filter_upwards [hz.unit rfl] with _ hu
      rw [tab, fare_of_unit _ hu, fare_of_unit _ hu,one_mul]
      have := a.rates.κ_pos
      exact Real.one_le_exp (by positivity)
    · refine .trans (.of_ev_eq ?_) .zero
      filter_upwards [h.ode] with _ l
      rw [l.pinned rfl]
      exact map_zero _

lemma input (c : ℂ) :
    WInput β B.τ B.M.lo (s c) (fare B.P z) where
  breath := inhales hz a.P_pos a.rates
  flows := h.ode.mono fun k => (k.echo.2.2 c).1
  seam j := WInput.echo_seam a.gauge hz.echo_ne (h.ode.mono fun k => k.echo.2.1)
    h.seam (.const ‖c‖) j (hz.echo_pow a j)
  per := h.ode.mono fun k => (k.force c).symm ▸ fun t _ => (k.smooth c).per t
  force x := (h.force c x).congr (h.ode.mono fun k => by rw [k.force])
  rates _ := .trans (.of_ev_eq (h.ode.mono fun k => by rw [k.rates,norm_zero])) .zero
  tape := h.taped a hz c

lemma test (c : ℂ) : (B.notesScreen z).test β 1 (bars z p c) := by
  apply notesScreen_test.mpr
  intro j x k
  simp only [one_mul]
  refine ⟨.of_forall (SchwartzMap.smooth _ _ |>.contDiffAt),
    .trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_) (h.size a hz c k j)⟩
  apply Ev.of_forall
  intro _
  rw [jnorm_le_iff]
  intro i hi
  simpa only [pow_zero,one_mul] using Weyl.le_size (Nat.zero_le _) hi (bars z p c j) x

lemma solo (c : ℂ) : (B.pagesSolo pin z).Ok β 1 (bars z p c) := by
  refine Screen.ok_and.mpr ⟨⟨h.test a hz c, ?_⟩, Screen.ok_require.mpr
    (h.ode.mono fun k => k.tagged c)⟩
  filter_upwards [h.ode,allowed_std hz,hz.echo_ne] with _ k l n
  exact (k.anthem (β := .base) a.P_pos n).test a l c

omit h a hz [Tracks] in
lemma mix {X : Type} [AddCommGroup X] [Module ℝ X] (u : Cx X) (w : ℂ) (i) :
    zMix w i (fun j => u (probe j)) = u (probe i * w) := by
  have eq : probe = Duo.key := funext fun i => by cases i <;> rfl
  rw [eq,zMix]
  change (Duo.ofCx u).cx _ = _
  rw [Duo.cx_ofCx]

lemma chime : B.Chime pin z β (fun i => s (probe i)) (fun i => bars z p (probe i)) where
  shift := h.ode.mono fun k i => by
    rw [mix]
    exact congrArg (fun y : Cx (Song θ) => y (probe i)) k.echo.2.1
  rates := h.ode.mono fun k _ => k.rates _
  tape := h.ode.mono fun k _ => k.tape _
  ok := by
    refine Screen.ok_and.mpr ⟨Screen.ok_tup.mpr (fun _ => h.solo a hz _),
      Screen.ok_require.mpr ?_⟩
    filter_upwards [hz.echo_ne] with _ n j _ i
    change p (_ * _) = zMix z i (fun l => (z ^ j • p) (probe l))
    rw [mix,Cx.smul_apply,zpow_add₀ n,zpow_one,mul_assoc,mul_comm z]
  input i := h.input a hz _
  single := by
    filter_upwards [h.ode,allowed_std hz,hz.echo_ne] with _ k l n i
    exact (k.anthem a.P_pos n).input a l _

end Anthem

namespace OrganLoft

variable (a : B.OrganLoft)
include a

lemma wide : B.D ⊆ B.M.D B.tag 2 2 :=
  B.M.D_subset a.rates.weights (by norm_num) (by norm_num)

lemma through {f : Hy TenField}
    (h : Away β B.τ B.M (fare B.P z) f) (hz : ‖z‖ ≐ 1) (i : Fin B.count) :
    Tests (.unit (B.fleet.diamond i (15 * B.fleet.L))) β 1 f := by
  apply tests_unit.mpr
  intro x hx
  have wx : Ev (x ∈ B.fleet.diamond i B.fleet.maxT) :=
    hx.mono fun l => B.fleet.diamond_mono _
      (mul_le_mul_of_nonneg_right (by norm_num) a.fleet_core.L_pos.le) l
  have hd : Ev (x ∈ B.D) := wx.mono fun l => a.fleet_core.diamond i l
  have ha : 1 ≲ ‖B.tag.coord x‖ := by
    by_contra hn
    exact ev_not.mp ((a.tiny_sector hd hn).mono fun k l =>
      Set.disjoint_left.mp (a.chip_clear i) (a.sector_chip (a.mem_sector.mpr k))
        (subset_closure l)) wx
  exact (h.jet_coord (hd.mono fun k => a.wide k) (β.of_bound ha)).mono
    (β.of_bound (fare_box _ hz (a.time_box hx)).1)

end OrganLoft

omit [Tracks] in
lemma hum_undamped (hk : B.τ.k = 0) (g : Ground (Ten ℝ)) :
    B.hum g.uncurry = (B.τ.linF true g).uncurry := by
  have e : B.key.base = B.τ.u.uncurry := rfl
  change _ = (B.τ.dF g).uncurry
  funext x
  rw [Take.dF,hk,He.Damp.op_off,add_zero,hum,Sample.dactual,e,
    Ground.curry_uncurry,Ground.curry_uncurry,dRess,
    ← Ground.uncurry_j2,← Ground.uncurry_j2]
  rfl

variable [Cusp.Engine] [Gear.Climate]

/-- Wedge supplies and tuning, to lift forced echoes to slow inputs. -/
structure Lector (B : Board θ) (o : Organ θ) (v : Show θ) : Prop
    extends B.OrganLoft where
  take : v.toTake = B.τ
  vocal : Vocal v B.τ B.M
  west {x} : x ∈ B.D → sp x ∈ Ha.ki
  off : B.τ.k = 0
  basic : B.τ.Basic
  tuned : ∃ pg, B.Tuned o pg

namespace Lector

variable {v : Show θ} {o : Organ θ}
variable (r : B.Lector o v)
include r

lemma hears [LawAPI] {s : Song θ} (h : B.τ.Flows s) :
    Set.EqOn (B.hum s.u.uncurry) s.force.uncurry B.D := by
  rw [hum_undamped r.off]
  exact fun _ hx => (h.tune r.basic).eqn _ trivial (r.west hx)

variable [RegularityAPI] [LawAPI]

lemma sing {m : Mode} (hz : B.Allowed m.pin m.z)
    (h : B.Anthem m.pin β m.z p F s) :
    ∃ d : Hy (Duo (Slow θ)), B.Motet o m β (duet s) d (forceOf F) := by
  have k := h.chime r.toOrganLoft hz
  obtain ⟨_,t⟩ := r.tuned
  obtain ⟨d,g,l⟩ := t.insert_song (d := m.depth θ) hz
    (by rw [Mode.depth]; split <;> simp) k
  refine ⟨d,⟨g,l⟩, k.single.mono (fun w i x hx =>
    (r.vocal.sounds_song (w i)).away.std_contDiffAt (r.wide hx)), fun j i => ?_,
    h.ode.mono (fun u i => ?_)⟩
  · refine ⟨r.through (r.vocal.sounds_song (k.input i)).away (cost hz) j, ?_⟩
    filter_upwards [k.single, allowed_std hz] using fun _ w haz =>
      r.through (r.vocal.sounds_song (w i)).away (cost haz) j
  · rw [forceOf, ← u.force]
    exact r.hears (u.echo.2.2 _).1

end Lector

end Board

namespace Board

variable {θ : Turf} {B : Board θ} {β : Budget}
variable {pin : Bool} {z : Hy ℂ} {F : Hy ChorusForce}

lemma Libretto.jets_fare (l : B.Libretto β z F) (hp : 0 < B.P)
    (hz : B.Allowed pin z) (c : ℂ) (x : Hy Sp) :
    AllJetAt β (fare B.P z (x 0)) (F c).uncurry x := by
  refine Ha.Profile.twist_jet l.profile l.shift hp (cost hz)
    (fun u y hu hy => l.jets u y hu (.trans (.of_abs_le ?_) hy)) (.const ‖c‖) x
  exact .of_forall ((norm_le_pi_norm y 0).trans (le_abs_self _))

variable [Tracks]

lemma of_twined (l : B.key.Twined z F) (a : B.OrganLoft) :
    B.Libretto B.ω.sub z F := by
  have e : B.key.fleet.P = B.P := a.period
  exact ⟨l.profile,by rw [← e]; exact l.shift,l.jets⟩

lemma of_broadcast {v : Show θ} (a : B.OrganLoft) (ht : v.toTake = B.τ)
    (hz : B.Allowed pin z)
    {δ r : Hy ℝ} {dev} {h : Fin B.count → Hy ℝ} {y} {s : Hy (Cx (Song θ))} {p Z}
    (k : B.key.Broadcast v δ r dev z h F y s p Z) :
    B.Anthem pin B.ω.sub z 0 (Cx.map (Drive.force.comp Song.drive) s) s := by
  have l := of_twined k.force a
  refine ⟨?_,fun n => ?_,fun c => by rw [← ht]; exact k.slices c (.const _),
    l.jets_fare a.P_pos hz⟩
  · filter_upwards [k.shift,k.plays,k.drive,l.profile,l.shift] with _ shift plays drive prof twist
    refine ⟨?_,fun _ _ hx => (hx rfl).elim,fun _ => rfl,prof,twist⟩
    rw [← ht,beat,map_zero,map_zero,add_zero]
    exact ⟨Cx.ext drive,shift,plays⟩
  · exact ⟨_,.of_forall (Page.gauge_valid n).cx.zero,.zero⟩

omit [Tracks] in
lemma drum_forte [Ground.RegAPI] (j : ℝ) (T : Set ℝ) {u : Hy (Ground (Ten ℝ))}
    (hp : Ev (u.Per T)) (hu : ∀ x : Hy Sp, AllJetAt β 1 u.uncurry x) :
    u ≲g[β,DrumForce θ j T] 1 := by
  have hi (n : ℕ) : u ≲g[β,Ground.Iso n T] 1 :=
    (GBound.iso_univ_of_jet (fun x => hu x n)).map (.of_forall fun _ l =>
      Ground.Iso_mono l (Set.subset_univ _))
  refine (Ground.WS_valid.evValid.both_iff Ground.Iso_valid.evValid).mpr ⟨?_,hi _⟩
  obtain ⟨n,hn⟩ := exists_nat_ge (j-1)
  obtain ⟨C,-,g⟩ := Ground.Iso_tri (E := Ten ℝ) n
  obtain ⟨a,l,m⟩ := hi (n+1)
  refine ⟨C*a, ?_, by simpa only [one_mul] using (Budget.Bound.const C).mul m⟩
  filter_upwards [l,hp] with _ h hp
  exact Ground.WS_of_le (Ground.Tri_ws_zero (g h hp)) hn le_rfl

namespace Libretto

variable (l : B.Libretto β z F)
include l

omit [Tracks] in
lemma twists : Ev (B.τ.Twists z (Cx.map Drive.accel F)) := by
  refine l.shift.mono fun k => Cx.ext fun c => ?_
  change Drive.shift B.P 1 (Drive.accel (F c)) = Drive.accel (F (c*z))
  rw [Drive.shift_accel]
  exact congrArg _ (funext fun t => by rw [Int.cast_one,one_mul,k])

variable [Ground.RegAPI] (v : B.τ.Ready) (hz : B.Allowed false z)
include v hz

lemma forte (j : ℝ) (T : Set ℝ) (c : ℂ) :
    Drive.accel (F c) ≲g[β, B.τ.vol j T 1] 1 := by
  have hp : Ev ((F c).Per T) := l.profile.mono fun h t _ => (h c).per t
  have hc (x : Hy Sp) : AllJetAt β 1 (F c).uncurry x :=
    (l.jets_fare v.pos hz c x).mono (.of_ev_eq ((hz.unit rfl).mono fun k =>
      fare_of_unit _ k _))
  exact (drum_forte (θ := θ) j T hp hc).map (.of_forall fun _ => volume_accel)

lemma admission : Ev (∀ c, B.τ.Admit θ.mid (Drive.accel (F c))) := by
  have hv := rhythm_cx (u := Cx.map Drive.accel F) Take.vol_valid
    (fun i => l.forte v hz θ.mid (wide B.P) (probe i))
  filter_upwards [hv.mem,l.twists,hz.echo_ne] with _ ⟨a,h⟩ t n
  exact t.admit n zero_lt_one (fun c => ⟨_,Gauge.cx_apply h c⟩)

variable [StateAPI]

lemma step :
    Cx.map B.τ.kick (Cx.map Drive.accel F) ≲g[β, (stGauge θ θ.high).cx] 1 := by
  obtain ⟨C,h⟩ := v.kick_bound v.high zero_lt_one
  have a : ⇑B.τ.kick ≲g[β, (B.τ.vol θ.high B.τ.slab 1).op (stGauge θ θ.high)] 1 :=
    ⟨_,.of_forall h,.const C⟩
  refine rhythm_cx StateAPI.st_valid fun c => ?_
  simpa only [one_mul,Cx.map_apply] using a.apply (l.forte v hz θ.high B.τ.slab (probe c))

lemma concept (c : Ctrl B.τ B.venue) (pos : 0 < B.venue) :
    ∃ (p : Hy (Cx Page)) (s : Hy (Cx (Song θ))), B.Anthem false β z p F s := by
  obtain ⟨x,p,hx,hp,page,he⟩ := c β z (hz.unit rfl) _ (l.step v hz)
  have g : Ev (∃ s, B.Ode false z p F s ∧ B.τ.datum s = x) := by
    filter_upwards [hx.mem,hp,he,hz.unit rfl,l.twists,l.admission v hz,l.profile,l.shift]
      with _ hx hp he hu ht ha prof twist
    obtain ⟨s,hs,e⟩ := v.echo_add (v.pitch hu) ht ha hx
      (fun w => ⟨_,pos,Page.In.long ((hp w).trans Set.inter_subset_left) _⟩) he
    exact ⟨s,⟨hs,hp,by simp,prof,twist⟩,e⟩
  obtain ⟨s,k⟩ := ev_exists.mp g
  refine ⟨p,s,k.mono And.left,page,fun w => ?_,l.jets_fare v.pos hz⟩
  exact (rhythm_app (c := w) hx (.const _)).congr (k.mono fun h =>
    congrArg (fun y : Cx (State θ) => y w) h.2.symm)

end Libretto

variable [Cusp.Engine] [Gear.Climate] [RegularityAPI] [LawAPI] [Ground.RegAPI] [StateAPI]

lemma Lector.mass {v : Show θ} {o : Organ θ} {m : Mode}
    (r : B.Lector o v) (e : B.τ.Ready) (c : Ctrl B.τ B.venue)
    (hz : B.Allowed m.pin m.z) :
    B.Mass o m v where
  control := by
    intro h β F _ l
    obtain ⟨_,s,k⟩ := l.concept e (h ▸ hz) c r.venue_pos
    exact ⟨duet s,r.sing hz (h ▸ k)⟩
  pinned := by
    intro _ _ _ _ _ _ _ _ _ _ k
    have t := of_broadcast r.toOrganLoft r.take hz k
    exact r.sing hz t

end Board

namespace Board

/-! ### Album columns -/

variable {θ : Turf} [Tracks]

/-- The two melody probes suffice. -/
structure Stanza (B : Board θ) (z : Hy ℂ) (u : Hy (Cx (Laser.Band θ))) : Prop where
  turns : Ev (B.τ.Wind z (Cx.map Laser.Band.tape u) (Laser.Band.wind z u))
  melody (i) : Laser.Band.Melody B.τ B.venue (u (probe i)) (Laser.Band.wind z u (probe i))

variable {B : Board θ} {z : Hy ℂ} {u : Hy (Cx (Laser.Band θ))}
open Laser.Band

lemma stanza_of_choir (h : Choir B.τ B.venue z u) : B.Stanza z u :=
  ⟨h.turns,fun _ => h.melody _ (.const _)⟩

lemma stanza_of_voice [StateAPI] {c : Hy (Laser.Band θ)}
    (h : Voice B.τ B.venue c) : B.Stanza 1 (Cx.pair c c) where
  turns := by
    refine h.loop.mono fun l => ?_
    rw [wind_one,Take.wind_one]
    intro w
    rw [Cx.map_apply,Cx.map_apply,Cx.pair_apply,← sub_smul,map_smul,map_smul]
    exact l.smul _
  melody i := by
    have e : ∀ c : Laser.Band θ, Cx.pair c c (probe i) = c := by
      intro d
      cases i
      · exact Cx.pair_re ..
      · exact Cx.pair_im ..
    simp only [wind_one,Cx.map_apply,e]
    exact h.melody

lemma Stanza.anthem (h : B.Stanza z u) (a : B.OrganLoft) :
    B.Anthem false .base z (Cx.map page u) 0 (wind z u) where
  page k := rhythm_cx (Page.gauge_valid _) (fun i => (h.melody i).page k)
  seam c := rhythm_app (rhythm_cx (u := Cx.map (B.τ.slice 0) (wind z u))
    a.gauge (fun i => (h.melody i).slice)) (.const ‖c‖)
  force _ _ := AllJetAt.zero
  ode := by
    filter_upwards [h.turns,(h.melody false).box,(h.melody true).box] with _ ht h₁ h₂
    refine ⟨?_,fun c => ?_,by simp,fun _ => ⟨contDiff_const,fun _ _ _ => rfl⟩,fun _ _ => rfl⟩
    · rw [beat,map_zero,zero_add]
      exact ht.echo
    · let g := Page.supported (Page.box B.venue)
      rw [Cx.formula]
      exact g.sub_mem (g.smul_mem _ h₁) (g.smul_mem _ h₂)

/-- Payload of an album column. -/
def altoVox (c : Laser.Band θ) : Vox θ := (c.u.uncurry,c.slots)

def choirVox (c : Laser.Band θ) : Duo (Vox θ) := fun _ => altoVox c

variable [Cusp.Engine] [Gear.Climate] [LawAPI] [RegularityAPI] {o : Organ θ} {v : Show θ}

lemma Lector.stanza {m : Mode} (r : B.Lector o v) (hn : m.pin = false)
    (hz : B.Allowed m.pin m.z) (h : B.Stanza m.z u) :
    ∃ s : Hy (Duo (Slow θ)), B.Motet o m .base (fun i => altoVox (u (probe i))) s 0 := by
  have t := h.anthem r.toOrganLoft
  rw [← hn] at t
  exact r.sing hz t

lemma Lector.dup [StateAPI] {c : Hy (Laser.Band θ)} (r : B.Lector o v) (hz : B.Allowed false 1)
    (h : Voice B.τ B.venue c) :
    ∃ s : Hy (Duo (Slow θ)), B.Motet o .straight .base (fun _ => altoVox c) s 0 := by
  have e : ∀ (i) (c : Laser.Band θ), Cx.pair c c (probe i) = c := by
    intro i d
    cases i
    · exact Cx.pair_re ..
    · exact Cx.pair_im ..
  simpa only [e] using r.stanza (m := .straight) rfl hz (stanza_of_voice h)

end Board

namespace Screen.Valid
open SmoothBranching.Stab.Laser.Exterior.Screen SmoothBranching.Stab.Laser.Exterior.Screen.Valid
open scoped SmoothBranching.FastInstances.Normed

variable {P R I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [AddCommGroup R] [Module ℝ R] {G : Screen R} {β : Budget} {t : Hy ℝ}

lemma twin_coord_ball (f : P →ₗ[ℝ] ℝ) (r : ℝ) :
    Twin (.unit (Metric.ball 0 r)) β 1 (⇑f) := by
  let L := f.toContinuousLinearMap
  have h : Tests.Std (.unit (Metric.ball 0 r)) (⇑L) := by
    apply tests_unit.mpr
    intro p hp
    have h : ‖p‖ ≲[Budget.base] 1 := .trans (.of_le (.of_forall (norm_nonneg _))
      (hp.mono fun k => (mem_ball_zero_iff.mp k).le)) (.const r)
    simpa only [one_mul] using
      (AllJetAt.id h).clm_comp (L := L) (.const ‖L‖)
  exact ⟨h.mono_budget (Budget.base_le β),.of_forall h⟩

lemma play_basis (v : G.Valid) [Fintype I] (b : Module.Basis I ℝ P)
    {f : Hy (P →ₗ[ℝ] R)} (h : ∀ i, G.Ok β t (f (b i))) (r : ℝ) :
    G.FamilyOk β t (Metric.ball 0 r) (⇑f) := by
  have g (i) : G.FamilyOk β t (Metric.ball 0 r) (fun p => b.coord i p • f (b i)) := by
    simpa only [one_mul] using v.fsmul (v.family (h i)) (twin_coord_ball (b.coord i) r)
  refine v.fcongr (v.fsum (l := Finset.univ) (fun i _ => g i)) ?_
  apply Ev.of_forall
  intro _
  funext p
  have e := congrArg (⇑f) (b.sum_repr p)
  simp only [map_sum,map_smul] at e
  exact e.symm

end Screen.Valid

namespace Board

variable {P I : Type} {θ : Turf} {B : Board θ} {o : Organ θ}

lemma voiced_basis [AddCommGroup P] [Module ℝ P] (b : Module.Basis I ℝ P)
    {s : P →ₗ[ℝ] Duo (Slow θ)} {w : P →ₗ[ℝ] Laser.Band θ} {z : ℂ}
    (h : ∀ i, B.Voiced o z (s (b i)) (choirVox (w (b i)))) (p : P) :
    B.Voiced o z (s p) (choirVox (w p)) := by
  have hx : p ∈ Submodule.span ℝ (Set.range b) := b.span_eq.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ hx => obtain ⟨i,rfl⟩ := hx; exact h i
  | zero =>
    rw [map_zero,map_zero]
    intro i
    rw [map_zero]
    exact ⟨fun _ _ => rfl,rfl⟩
  | add _ _ _ _ x y => rw [map_add,map_add]; exact x.add y
  | smul _ _ _ x => rw [map_smul,map_smul]; exact x.smul _

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
lemma limited_ball {p : Hy P} (h : Limited p) : ∃ r : ℝ, Ev (p ∈ Metric.ball 0 r) := by
  obtain ⟨C,-,k⟩ := h
  refine ⟨C+1,k.mono fun g => mem_ball_zero_iff.mpr (lt_add_of_le_of_pos ?_ one_pos)⟩
  simpa only [abs_norm,abs_one,mul_one] using g

/-- Joint lift of a linear family of columns, with all base-price bounds. -/
structure Fugue (B : Board θ) (o : Organ θ)
    (w : P →ₗ[ℝ] Laser.Band θ) (s : Hy (P →ₗ[ℝ] Duo (Slow θ))) : Prop where
  ok (r : ℝ) : (B.slowSource .straight).FamilyOk .base 1 (Metric.ball 0 r) (⇑s)
  voiced : Ev (∀ p, B.Voiced o 1 (s p) (choirVox (w p)))
  motet {p : Hy P} (hp : Limited p) : B.Motet o .straight .base (choirVox (w p)) (s p) 0

variable [FiniteDimensional ℝ P]

lemma compose_fugue {w : P →ₗ[ℝ] Laser.Band θ}
    (h : ∀ p : Hy P, Limited p → ∃ s : Hy (Duo (Slow θ)), B.Motet o .straight .base (choirVox (w p)) s 0) :
    ∃ s, B.Fugue o w s := by
  let b := Module.finBasis ℝ P
  choose d hd using fun i => h (b i) (Bound.const _)
  let s : Hy (P →ₗ[ℝ] Duo (Slow θ)) := b.constr ℝ (fun i => d i)
  have g (i) : B.Backing o .straight .base (choirVox (w (b i))) (s (b i)) := by
    simpa only [s,b.constr_basis] using (hd i).backing
  have v := B.slow_valid .straight
  have ok := v.play_basis b (f := s) (fun i => (g i).ok)
  have r : Ev (∀ p, B.Voiced o 1 (s p) (choirVox (w p))) :=
    (pack_all (fun i => (g i).voiced)).mono fun k => voiced_basis b k
  refine ⟨s,ok,r,?_⟩
  intro p hp
  obtain ⟨_,k⟩ := h p hp
  obtain ⟨_,t⟩ := limited_ball hp
  exact ⟨⟨v.slice (ok _) t,r.mono fun e => e p⟩, k.speaks,k.through,k.sings⟩

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
