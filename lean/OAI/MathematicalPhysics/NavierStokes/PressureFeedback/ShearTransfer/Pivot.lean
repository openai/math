module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearTransfer.Channel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PlaneKinematics.Pane
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PlaneKinematics.Hearing
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Projecting the synthesis: pivots and triples

Lift the shape transition functions of a unit-determinant flag
change to phase space (`pivot`), including test variations.
This realizes a pivot from one scene to a (duly wider) rotated
scene. Also a hearing gives responses (one for each side) on
the room of its scene. Thus we can pivot before listening.

Then identify physical triples with the rational moves of the
machine (`Projects`, `Stroke.Quiet.triple`).

Throughout, D is the common axial length, modelled including both
of its test variations.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open GaugeSpace OAI.Analysis.VectorCalculus
open scoped RibbonResponse OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearTransfer

open Analysis.AsymptoticField FirstVariation Set PlaneKinematics
open scoped FastCol

variable [Scale]

/-! ## Pivots -/

section

/-- Shape and shape tangent. -/
abbrev Shot := Shape × Shape

def rotate (f : Flag) (z : Shot) : Shot :=
  (f.rotate z.1, f.drotate z.1 z.2)

lemma rotate_compose {f : Flag} {z : Shot} (hf : f.det = 1) (hz : z.1.Pos) (g) :
    rotate (f.compose g) z = rotate g (rotate f z) :=
  Prod.ext (Flag.compose_rotate hf hz g) (Flag.compose_drotate hf hz g _)

lemma unrotate {f : Flag} {z : Shot} (hf : f.det = 1) (hz : z.1.Pos) :
    rotate f.inv (rotate f z) = z :=
  Prod.ext (Flag.inv_rotate hf hz) (Flag.inv_drotate hf hz _)

lemma rerotate {f : Flag} {z : Shot} (hf : f.det = 1) (hz : z.1.Pos) :
    rotate f (rotate f.inv z) = z :=
  Prod.ext (Flag.rotate_inv hf hz) (Flag.drotate_inv hf hz _)

namespace Shot

/-- Dual coordinates of a shot. -/
def q (z : Shot) : RibbonResponse.Duet := bothS z.1.Q z.2.Q
def e (z : Shot) : RibbonResponse.Duet := bothS z.1.η z.2.η
def d (z : Shot) : RibbonResponse.Duet := bothS z.1.D z.2.D

lemma ext {z w : Shot} (Q : z.q = w.q) (E : z.e = w.e) (D : z.d = w.d) : z = w :=
  Prod.ext
    (Shape.ext (congrArg base Q) (congrArg base E) (congrArg base D))
    (Shape.ext (congrArg var Q) (congrArg var E) (congrArg var D))

end Shot

variable [RibbonResponse.Blade]

/-- Read off the shot at one side and time. -/
def shot (D : RibbonResponse.Ribbon) (x : Phase) (s : Bool) (t : 𝓡) : Shot :=
  (still D x s t, testVar D x s t)

lemma ni_shot (D x s) : NearlyInternalOn (shot D x s) RibbonResponse.tape :=
  (ni_still ..).prod (ni_var ..)

namespace Shot

variable {A : Type} {A₀ : ℕ → Type} [Model A A₀] {S : Set A}

section
omit [RibbonResponse.Blade]

variable {z : A → Shot}

lemma ni_q (h : NearlyInternalOn z S) : NearlyInternalOn (fun a => (z a).q) S :=
  h.fst.fst.fst.dboth h.snd.fst.fst
lemma ni_e (h : NearlyInternalOn z S) : NearlyInternalOn (fun a => (z a).e) S :=
  h.fst.fst.snd.dboth h.snd.fst.snd

lemma ni_rotate (h : NearlyInternalOn z S) (pos : ∀ a ∈ S, (z a).1.Pos) {f : Flag} (hf : f.det = 1) :
    NearlyInternalOn (fun a => rotate f (z a)) S :=
  (Flag.niOn_rotate (.const _) (fun _ _ => hf) h.fst pos).prod
    (Flag.niOn_drotate (.const _) (fun _ _ => hf) h.fst pos h.snd)

end

/-- Recognition via shots. -/
lemma ni_iff (D : RibbonResponse.Ribbon) (x : A → Phase) :
    NearlyInternalOn x S ↔ ∀ s, NearlyInternalOn
      (fun p => shot D (x p.1) s p.2) (S ×ˢ RibbonResponse.tape) := by
  refine ⟨fun h s => ?_, fun h =>
    (RibbonResponse.ribbon_ni (fun s => ni_q (h s))).prod
      (RibbonResponse.ribbon_ni (fun s => ni_e (h s)))⟩
  have a := h.fst.ribbon_ev s
  have b := h.snd.ribbon_ev s
  have c := (NearlyInternalOn.const (S := S) D).ribbon_ev s
  exact ((a.dbase.prod b.dbase).prod c.dbase).prod ((a.dvar.prod b.dvar).prod c.dvar)

lemma disc_iff (D : RibbonResponse.Ribbon) (x : 𝓡 → Phase) :
    Disc x ↔ ∀ s, ∀ t ∈ RibbonResponse.tape, Disc (fun z => shot D (x z) s t) := by
  constructor
  · intro h s t _
    have a := Disc.ribbon_ev h.fst s t
    have b := Disc.ribbon_ev h.snd s t
    exact (((Disc.dbase a).prodMk (Disc.dbase b)).prodMk (.const _)).prodMk
      (((Disc.dvar a).prodMk (Disc.dvar b)).prodMk (.const _))
  · intro h
    exact (RibbonResponse.ribbon_disc (fun s t ht =>
      Disc.dboth (h s t ht).fst.fst.fst (h s t ht).snd.fst.fst)).prodMk
      (RibbonResponse.ribbon_disc (fun s t ht =>
        Disc.dboth (h s t ht).fst.fst.snd (h s t ht).snd.fst.snd))

end Shot

section

/-- Cut shots of a pair of histories into a phase. -/
def edit (z : Bool → 𝓡 → Shot) : Phase :=
  (RibbonResponse.pack fun s t => (z s t).q, RibbonResponse.pack fun s t => (z s t).e)

variable {z : Bool → 𝓡 → Shot}

lemma edit_eq (h : ∀ s, NearlyInternalOn (z s) RibbonResponse.tape) {D : RibbonResponse.Ribbon}
    (d : ∀ s, ∀ t ∈ RibbonResponse.tape, RibbonResponse.ev s t D = (z s t).d)
      (s) {t} (ht : t ∈ RibbonResponse.tape) :
    shot D (edit z) s t = z s t :=
  Shot.ext (RibbonResponse.ev_pack (fun i => Shot.ni_q (h i)) s ht)
    (RibbonResponse.ev_pack (fun i => Shot.ni_e (h i)) s ht) (d s t ht)

/-- One can choose D and phase realizing any NI histories. -/
lemma shot_exists (h : ∀ s, NearlyInternalOn (z s) RibbonResponse.tape) :
    ∃ D x, ∀ s, ∀ t ∈ RibbonResponse.tape, shot D x s t = z s t := by
  have hd (s) : NearlyInternalOn (fun t => (z s t).d) RibbonResponse.tape :=
    (h s).fst.snd.dboth (h s).snd.snd
  obtain ⟨D, hD⟩ := RibbonResponse.ribbon_exists hd
  exact ⟨D, edit z, fun s _ => edit_eq h hD s⟩

end

open Hearing (panel)

namespace Scene

variable {c d : Scene} {D : RibbonResponse.Ribbon} {x : Phase}

lemma Close.track (h : c.Close x) (hd : c.Axis D) (s) :
    Hearing.Near RibbonResponse.tape c.g c.ε (still D x s) where
  ni := ni_still ..
  close t ht := max_le (max_le (h.q s t ht) (h.e s t ht))
    (show ‖D.n s t - (c.g t).D‖ ≤ _ by
      rw [hd s t ht, sub_self, norm_zero]; exact c.hε.le)

lemma Close.pos (h : c.Close x) (hd : c.Axis D) (s) {t} (ht : t ∈ RibbonResponse.tape) :
    (shot D x s t).1.Pos :=
  ⟨h.bright s t ht, hd.bright s t ht⟩

lemma Ref.eq (h : c.Ref x) (hd : c.Axis D) (s) {t} (ht : t ∈ RibbonResponse.tape) :
    (shot D x s t).1 = c.g t :=
  Shape.ext (h.q s t ht) (h.e s t ht) (hd s t ht)

lemma ref_axis
    (h : ∀ s, ∀ t ∈ RibbonResponse.tape, (shot D x s t).1 = c.g t) : c.Ref x ∧ c.Axis D :=
  ⟨⟨fun s t ht => congrArg Shape.Q (h s t ht), fun s t ht => congrArg Shape.η (h s t ht)⟩,
    fun s t ht => congrArg Shape.D (h s t ht)⟩

private lemma pane (D : RibbonResponse.Ribbon) {f : 𝓡 → Phase}
    (hf : Disc f) (mp : MapsTo f panel c.room) (s) {t} (ht : t ∈ RibbonResponse.tape) :
    Pane (fun z => (shot D (f z) s t).1) :=
  .auto ((Shot.disc_iff D _).mp hf s t ht).fst
    (fun _ hz => Close.q_norm (mp hz) _ ht)
    (fun _ _ => show ‖D.n s t‖ = ‖D.n s t‖ from rfl)

/-- Data for safely switching scenes by flag change `f`. -/
structure Transition (c d : Scene) (f : Flag) : Prop where
  det : f.det = 1
  ref : ∀ t ∈ RibbonResponse.tape, f.rotate (c.g t) = d.g t
  size : ‖f‖ ≤ c.H
  budget : d.H = c.H
  error : c.ε * (c.H^3)^20 ≤ d.ε

/-- Lift a flag change to phase space. -/
def pivot (D : RibbonResponse.Ribbon) (f : Flag) (x : Phase) : Phase :=
  edit (fun s t => rotate f (shot D x s t))

/-- Rotate a test at the reference. -/
def turn (c : Scene) (f : Flag) (v : Film) : Film :=
  fun t => f.drotate (c.g t) (v t)

namespace Transition

variable {f : Flag} (h : c.Transition d f)

lemma ni_turn {f : Flag} (hf : f.det = 1) {v} (hv : NearlyInternalOn v RibbonResponse.tape) :
    NearlyInternalOn (turn c f v) RibbonResponse.tape :=
  Flag.niOn_drotate (.const _) (fun _ _ => hf) c.ni c.pos hv

variable (hd : c.Axis D)
include h hd

lemma axis : d.Axis D := by
  intro s t ht
  rw [← h.ref t ht]
  exact hd s t ht

lemma pivot_eq (hx : c.Close x) (s) {t} (ht : t ∈ RibbonResponse.tape) :
    shot D (pivot D f x) s t = rotate f (shot D x s t) :=
  edit_eq (fun _ => Shot.ni_rotate (ni_shot ..) (fun _ => hx.pos hd _) h.det)
    (fun _ _ _ => rfl) s ht

lemma pivot_ref (hx : c.Ref x) (s) {t} (ht : t ∈ RibbonResponse.tape) :
    shot D (pivot D f x) s t = (d.g t, turn c f (testVar D x s) t) := by
  rw [h.pivot_eq hd hx.close s ht, rotate, hx.eq hd s ht, h.ref t ht]
  rfl

lemma maps : MapsTo (pivot D f) c.room d.room := by
  intro x hx
  suffices ∀ s, ∀ t ∈ RibbonResponse.tape, ‖(shot D (pivot D f x) s t).1 - d.g t‖ ≤ d.ε by
    simp only [Prod.norm_def, max_le_iff] at this
    exact ⟨fun s t ht => (this s t ht).1.1, fun s t ht => (this s t ht).1.2⟩
  intro s t ht
  rw [h.pivot_eq hd hx s ht, ← h.ref t ht]
  have big := c.hH
  have tiny := c.small
  have e : FrameTag c.ε (c.H^3) (c.g t) (shot D x s t).1 :=
    FrameTag.entry big (c.pos t ht) (by trop [big, tiny, c.hε])
      (max_le (max_le (c.q_hi t ht) (c.e_hi t ht)) (c.d_hi t ht))
      (by trop [big, c.q_lo t ht]) (by trop [big, c.d_lo t ht])
      ((Close.track hx hd s).close t ht)
  have le : c.H ≤ c.H^3 := by trop [big]
  refine (e.rotate (big.trans le) (by trop [big, tiny, c.hε])
    (h.size.trans le) ((c.pos t ht).rotate h.det) ?_).error.trans h.error
  rw [h.ref t ht]
  exact (d.q_hi t ht).trans (h.budget.trans_le le)

lemma pivot_ni : NearlyInternalOn (pivot D f) c.room :=
  (Shot.ni_iff D _).mpr fun s =>
    (Shot.ni_rotate ((Shot.ni_iff D _).mp NearlyInternalOn.id s)
      (fun _ hp => Close.pos hp.1 hd s hp.2) h.det).congr
      (fun _ hp => h.pivot_eq hd hp.1 s hp.2)

lemma pivot_rig : RigOn (pivot D f) c.room := by
  refine rig_phase (B := panel) (fun _ => unit_cost) (fun g dg _ mp =>
    (Shot.disc_iff D _).mpr fun s t ht => ?_)
  have p := pane D dg mp s ht
  have norm (z) (hz : z ∈ panel) :
      ‖(f.rotate (shot D (g z) s t).1).Q‖ = ‖(d.g t).Q‖ := by
    change ‖(rotate _ _).1.Q‖ = _
    rw [← h.pivot_eq hd (mp hz) s ht]
    exact Close.q_norm (h.maps hd (mp hz)) s ht
  have p' := p.roll (.const _) norm
  have v := ((Shot.disc_iff D _).mp dg s t ht).snd
  exact (p'.disc.prodMk (p.drotate (.const _) p'.Q v)).congr
    (fun _ hz => (h.pivot_eq hd (mp (unit_mem hz)) s ht).symm)

lemma pre {F} (hF : Responds d.room F) : Responds c.room (F ∘ pivot D f) :=
  ⟨hF.rig.comp (h.pivot_rig hd) (h.maps hd), hF.ni.comp (h.pivot_ni hd) (h.maps hd)⟩

open PressureLaw in
lemma pre_act {ι : Type} [Index ι] {A : ι → Phase → Phase} {V}
    (ha : Acts d.room V A) :
    Acts c.room V (fun i => A i ∘ pivot D f) where
  mem i := (ha.mem i).comp (h.maps hd)
  rig i := (ha.rig i).comp (h.pivot_rig hd) (h.maps hd)
  ni hi hx mx := ha.ni hi ((h.pivot_ni hd).comp hx mx) ((h.maps hd).comp mx)

lemma split {s u l r} (hl : Passive s u l) (hr : Passive (!s) u r)
    {F} (hF : Split d s l r D F) :
    Split c s (l ∘ turn c f) (r ∘ turn c f) D (F ∘ pivot D f) where
  good := h.pre hd hF.good
  eq hx := by
    have e s t ht := h.pivot_ref hd hx s (t := t) ht
    rw [Function.comp_apply, hF.eq (ref_axis fun s t ht => congrArg Prod.fst (e s t ht)).1]
    exact congrArg₂ _ (hl fun _ ht _ => congrArg Prod.snd (e _ _ ht))
      (hr fun _ ht _ => congrArg Prod.snd (e _ _ ht))

end Transition

/-! ### Hearings at the home scene -/

/-- Response read directly, at arbitrary quiet state (and both
retarded and advanced tangents already built into that state). -/
def answer (l : Hearing) (D : RibbonResponse.Ribbon) (s : Bool) (x : Phase) :=
  l (still D x s) (testVar D x s)

variable {l : Hearing}

lemma responds_answer (hl : l.OK RibbonResponse.tape c.g c.ε) (hd : c.Axis D) (s : Bool) :
    Responds c.room (answer l D s) where
  rig := by
    refine rig_phase (B := panel) (fun _ => unit_cost) (fun x dx nx mp => ?_)
    have n := (Shot.ni_iff D _).mp nx s
    have d := (Shot.disc_iff D _).mp dx s
    exact hl.plot ⟨n.fst, fun t ht => (d t ht).fst⟩
      (fun _ hz => Close.track (mp hz) hd s)
      ⟨n.snd, fun t ht => (d t ht).snd⟩
  ni :=
    let n := (Shot.ni_iff D _).mp (NearlyInternalOn.id (S := c.room)) s
    hl.ni n.fst (fun _ hz => Close.track hz hd s) n.snd

lemma near (c : Scene) : Hearing.Near RibbonResponse.tape c.g c.ε c.g :=
  ⟨c.ni, fun _ _ => by rw [sub_self, norm_zero]; exact c.hε.le⟩

end Scene

end

/-!
## Projecting a triple

Identify `Stroke.move` with three successive elementary shears,
including the two-sided tangents.

* Shearing in the current flag (the horizontal operation) just uses
  the ribbon clock.
* Let front be the result of horizontal L, and seat the rational
  expression for it in the kick flag. Seat is correctly projected:
  this pointwise identity lifts from scalars to dual numbers by
  differentiation.
* Let back be the stroke based at the would-be final state. Under our
  quiet conditions the horizontal δ takes seat **exactly to** back.seat,
  by a ribbon calculation.

This is the triple: shear L, shear δ in kick flag, undo shear L
(now starting from back.front; this last operation recovers the final
state). See `Stroke.Quiet.triple` for synchronization in terms of
the physical nominal and tangent films.
-/

open PlaneKinematics.Flag (kicker kicker_det)

open Filter
open scoped Topology

def Shot.shift (z : Shot) (x : RibbonResponse.Duet) : Shot :=
  (z.1.shift (base x), z.2.shift (var x))

/-! ### Strong shear -/

variable [RibbonResponse.Blade]

/-- Add L times clock to η. -/
def horizontal (L : 𝓡) (x : Phase) : Phase :=
  (x.1, x.2 + L • RibbonResponse.pump x.1)

lemma unhorizontal (L x) : horizontal (-L) (horizontal L x) = x := by
  simp [horizontal]

lemma horizontal_shot (L x D s t) :
    shot D (horizontal L x) s t = (shot D x s t).shift
      (RibbonResponse.ev s t (L • RibbonResponse.pump x.1)) :=
  Shot.ext rfl (RibbonResponse.ev_add ..) rfl

namespace Stroke

def pitch (p : Stroke) := p.L * p.z

/-- After the first shear. -/
def front (p : Stroke) := horizontal p.L p.x

lemma pitch_eq (p : Stroke) : p.W = p.front.2 - RibbonResponse.note p.pitch := by
  have hz : RibbonResponse.note p.pitch = RibbonResponse.note p.L *
    RibbonResponse.note p.z := map_mul (algebraMap 𝓡 RibbonResponse.Ribbon) _ _
  simp [W, twist, bend, front, horizontal, mul_sub, hz, RibbonResponse.note_mul, add_sub_assoc]

/-- Same parameters, with x replaced by the would-be final state. -/
def back (p : Stroke) : Stroke := { p with x := p.move }

/-- In the kick flag, after first shear. -/
def seat (p : Stroke) : Phase :=
  (p.x.1 * p.den⁻¹, -p.W * p.den⁻¹)

variable {c : Scene} {p : Stroke}

lemma Quiet.back (h : Quiet c p) : Quiet c p.back :=
  ⟨h.hd, h.close, h.hL, h.hz, h.soft⟩

lemma w_back (p : Stroke) :
    p.back.W = p.W + p.δ • ((p.W * p.d - p.den) * p.step) := by
  simp only [W, twist, bend, RibbonResponse.note_mul, back, move, inc, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, map_add, map_smul, smul_add, smul_sub, smul_comm p.L p.δ]
  abel

/-- The horizontal shift in the kick flag is exactly what connects
front to back (in that flag). -/
lemma Quiet.seated (h : Quiet c p) :
    p.back.seat = horizontal p.δ p.seat := by
  -- Reconstruct W and Q from their homogeneous form with denominator den'.
  have hstep : (p.δ • p.step) * p.den' = p.shift := by
    rw [step, smul_mul_assoc, mul_right_comm, mul_assoc, h.clear.mul_inv, mul_one]
    rfl
  have q : p.back.x.1 * p.den' = p.x.1 := by
    change (p.x.1 + p.δ • p.diffQ) * _ = _
    rw [Stroke.diffQ, ← mul_assoc, add_mul, ← mul_smul_comm, mul_assoc, hstep, den']
    ring
  have w : p.back.W * p.den' = p.W - p.shift * p.den := by
    rw [w_back, add_mul, ← mul_smul_comm, mul_assoc _ _ p.den', hstep, den']
    ring
  have r : p.back.r * p.den' = p.r := by
    unfold Stroke.r height
    rw [mul_right_comm, q]
    rfl

  -- The squared norm den transforms by the *same* factor.
  have unit : IsUnit p.den' := .of_mul_eq_one _ h.clear.mul_inv
  have d : p.back.den * p.den' = p.den := by
    apply unit.mul_left_cancel
    rw [mul_comm _ (p.back.den * _), mul_assoc, ← sq, Stroke.den, RibbonResponse.tone,
      add_mul, ← mul_pow, ← mul_pow, w, r]
    rw [den', d, Stroke.den, RibbonResponse.tone]
    ring
  have ratio : p.back.den⁻¹ = p.den' * p.den⁻¹ := by
    apply inv_unique h.back.den.clear.mul_inv
    rw [← mul_assoc, d, h.den.clear.mul_inv]
  apply Prod.ext
  · change p.back.x.1 * _ = _
    rw [ratio, ← mul_assoc, q]
    rfl
  · change -p.back.W * p.back.den⁻¹ = -p.W * p.den⁻¹ + p.shift
    rw [ratio, neg_mul, ← mul_assoc, w, sub_mul, mul_assoc, h.den.clear.mul_inv]
    ring

open Spin

/-- Rotate the shot of the front state into the kick flag.
Nominally, this sends η + i r to -1 / (W + i r).
Lift the identity to dual numbers by differentiation. -/
lemma Quiet.arrive (h : Quiet c p) (s) {t} (ht : t ∈ RibbonResponse.tape) :
    rotate (kicker p.pitch) (shot p.D p.front s t) = shot p.D p.seat s t := by
  let z := shot p.D p.front s t
  let g (u : 𝓡) := z.1 + u • z.2
  have pos : z.1.Pos := h.hx.pos h.hd s ht
  have test : HasDerivAt g z.2 0 := hasDerivAt_add_smul ..
  -- Rotating the probe produces a path representing the rotated shot a.
  let a := rotate (kicker p.pitch) z
  let rot u := (kicker p.pitch).rotate (g u)
  have g₀ : g 0 = z.1 := by simp [g]
  have v : HasRegularDerivAlongAt (g 0) z.2 (kicker p.pitch).rotate a.2 := by
    rw [g₀]
    exact cd_rotate pos (kicker_det _) _
  have step : HasDerivAt rot a.2 0 := v.comp_hasDerivAt test
  have a₀ : rot 0 = a.1 := congrArg (kicker p.pitch).rotate g₀
  have rq : Value (fun u => (rot u).Q) a.q :=
    ⟨congrArg Shape.Q a₀, step.fst.fst⟩
  have re : Value (fun u => (rot u).η) a.e :=
    ⟨congrArg Shape.η a₀, step.fst.snd⟩

  -- Also compute rotation by scalar formulas; values and
  -- derivatives then match the seat shot by construction.
  have q : Value (fun u => (g u).Q) (RibbonResponse.ev s t p.x.1) :=
    ⟨congrArg Shape.Q g₀, test.fst.fst⟩
  have e : Value (fun u => (g u).η) (RibbonResponse.ev s t p.front.2) :=
    ⟨congrArg Shape.η g₀, test.fst.snd⟩
  have d : Value (fun u => (g u).D) (RibbonResponse.ev s t p.D) :=
    ⟨congrArg Shape.D g₀, test.snd⟩
  have m : (g 0).Pos := g₀.symm ▸ pos
  have stays : ∀ᶠ u in 𝓝 0, (g u).Pos :=
    (q.deriv.continuousAt.eventually (eventually_gt_nhds m.1)).and
      (d.deriv.continuousAt.eventually (eventually_gt_nhds m.2))
  have w : Value (fun u => (g u).η - p.pitch) (RibbonResponse.ev s t p.W) := by
    rw [pitch_eq, RibbonResponse.ev_sub, RibbonResponse.ev_note]
    exact e.sub (.const _)
  have r : Value (fun u => (g u).r) (RibbonResponse.ev s t p.r) := by
    rw [Stroke.r, height, RibbonResponse.ev_mul, RibbonResponse.ev_inv h.hd.clear s ht]
    simp only [Shape.r, div_eq_mul_inv]
    exact q.mul (d.inv (h.hd.clear s t ht))
  have i : Value (fun u => (((g u).η - p.pitch)^2 + (g u).r^2)⁻¹)
    (RibbonResponse.ev s t p.den⁻¹) := by
    rw [RibbonResponse.ev_inv h.den.clear s ht]
    apply Value.inv _ (h.den.clear s t ht)
    rw [Stroke.den, RibbonResponse.tone, RibbonResponse.ev_add,
      RibbonResponse.ev_sq, RibbonResponse.ev_sq]
    exact w.sq.add r.sq
  refine Shot.ext ?_ ?_ rfl
  · change a.q = RibbonResponse.ev s t (p.x.1 * p.den⁻¹)
    rw [RibbonResponse.ev_mul]
    refine rq.unique (q.mul i) (stays.mono fun u hu => ?_)
    simp [rot, rotate_Q hu, bore, U, V, Flag.x, div_eq_mul_inv, sub_eq_neg_add]
  · change a.e = RibbonResponse.ev s t (-p.W * p.den⁻¹)
    rw [RibbonResponse.ev_mul, RibbonResponse.ev_neg]
    have n : Value (fun u => -((g u).η - p.pitch)) (-(RibbonResponse.ev s t p.W)) :=
      ⟨by rw [w.zero]; rfl, w.deriv.neg⟩
    refine re.unique (n.mul i) (stays.mono fun u hu => ?_)
    simp [rot, rotate_η hu, bore, U, V, Flag.x, Flag.y, div_eq_mul_inv, sub_eq_neg_add]

end Stroke

/-! ### Putting the clocks back -/

abbrev ReelShot := 𝓡 → Shot

def wind (s : Bool) (X : ReelShot) (t : 𝓡) : RibbonResponse.Duet :=
  both (Shape.clock (fun u => (X u).1) RibbonResponse.Blade.a t)
    (Shape.clock (fun u => (X u).2) (RibbonResponse.tip s) t)

variable {s : Bool} {X Y : ReelShot}

lemma wind_eq {Q : RibbonResponse.Ribbon}
    (e : ∀ t ∈ RibbonResponse.tape, (X t).q = RibbonResponse.ev s t Q)
    {t} (ht : t ∈ RibbonResponse.tape) :
    wind s X t = RibbonResponse.ev s t (RibbonResponse.pump Q) :=
  stereo_ext
    ((intervalIntegral_congr (fun _ hu => congrArg base
      (e _ (RibbonResponse.subtape RibbonResponse.tape_left ht hu)))).trans
      (RibbonResponse.pump_n s ht Q).symm)
    ((intervalIntegral_congr (fun _ hu => congrArg var
      (e _ (RibbonResponse.subtape (RibbonResponse.tip_mem s) ht hu)))).trans
      (RibbonResponse.pump_v s ht Q).symm)

/-- Update by a single shear (on nominal and one test). -/
def Update (s : Bool) (f : Flag) (L : 𝓡) (X Y : ReelShot) : Prop :=
  ∀ t, Y t = rotate f.inv ((rotate f (X t)).shift (L • wind s (rotate f ∘ X) t))

variable {f : Flag} {L : 𝓡}

/-- Physical film and projection agree. -/
structure Projects (s : Bool) (f : Flag) (D : RibbonResponse.Ribbon)
    (x : Phase) (X : ReelShot) : Prop where
  pos : ∀ t ∈ RibbonResponse.tape, (X t).1.Pos
  sync : ∀ t ∈ RibbonResponse.tape, rotate f (X t) = shot D x s t

variable (hf : f.det = 1)
include hf

lemma Projects.horizontal {D x} (p : Projects s f D x X) (step : Update s f L X Y) :
    Projects s f D (horizontal L x) Y where
  pos t ht := by
    rw [step t]
    exact (((p.pos t ht).rotate hf).shift _).rotate (f.inv_det.trans hf)
  sync t ht := by
    have e := wind_eq (Q := x.1) (X := rotate f ∘ X)
      (fun _ hu => congrArg Shot.q (p.sync _ hu)) ht
    rw [horizontal_shot, ← p.sync t ht, step t, e, RibbonResponse.ev_smul]
    exact rerotate hf (((p.pos t ht).rotate hf).shift _)

namespace Stroke.Quiet

variable {c p} (h : Stroke.Quiet c p)
include h

lemma projects :
    Projects s f p.D p.front X ↔
      Projects s (f.compose (kicker p.pitch)) p.D p.seat X := by
  constructor
  · intro a
    refine ⟨a.pos, fun t ht => ?_⟩
    rw [rotate_compose hf (a.pos t ht), a.sync t ht, h.arrive s ht]
  · intro a
    refine ⟨a.pos, fun t ht => ?_⟩
    have pos : (shot p.D p.front s t).1.Pos := h.hx.pos h.hd s ht
    rw [← unrotate (kicker_det p.pitch) pos, h.arrive s ht, ← a.sync t ht,
      rotate_compose hf (a.pos t ht), unrotate (kicker_det _) ((a.pos t ht).rotate hf)]

/-- Synchronization of a triple: if the entering shots and the phase
agree, the exiting shots agree with the moved phase. -/
lemma triple {A B : ReelShot}
    (a : Update s f p.L X A)
    (b : Update s (f.compose (kicker p.pitch)) p.δ A B)
    (d : Update s f (-p.L) B Y)
    (proj : Projects s f p.D p.x X) :
    Projects s f p.D p.move Y := by
  rw [← unhorizontal p.L p.move]
  apply Projects.horizontal hf _ d
  apply (h.back.projects hf).mpr
  rw [h.seated]
  exact ((h.projects hf).mp (proj.horizontal hf a)).horizontal
    (by rw [Flag.compose_det, hf, kicker_det, one_mul]) b

end Stroke.Quiet
end PressureFeedback.ShearTransfer

end

end OAI.MathematicalPhysics.NavierStokes
