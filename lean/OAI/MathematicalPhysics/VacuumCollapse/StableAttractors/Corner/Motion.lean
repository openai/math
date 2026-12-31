module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Reader

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

/-!
# Changing a row

Through a nonzero tick, two coils agreeing before that tick give
a dual-number law for changes of **all** pencil slots. By polynomial
naturality this computes the changes in the equations. At this point
we can see exactly the diagonal operators defined in `Plate`. They drive
the recursion here ([V] K3 / K4, in our tone grading).

* `Change`: across two sheets, remember smoothness, agreement before
  this tick, common constant coefficient and delta at a specific tone.
  This is the field-level analogue of `Step`. `Change.poly`: polynomial
  operations preserve this data; we also show how scaled derivatives
  act on it (`Change.D`).
* The response calculation: `Move` records agreement of coils on a face
  before this tick. `Swatch` specifies changes in the inputs (other than
  phase) at a tone on an open patch, with background fixed there. Then
  `Swatch.rep`: computing to first order gives exactly `Face.paint`.
  For each move through sharp data, we automatically have:
  - at harmonic zero, if keeping the smooth background, no change
    in amplitude so wave change given by `meanOp` on change in sing
    (`Move.mean`), independent of phase (`paint_wave`); if also no
    change in sing, eikonal change by `phaseOp` (on the far zone:
    `Move.phase`);
  - at nonzero harmonic, change only in amplitude at this tone; wave
    change on each beam by `ampOp` there (`Move.fast`).

Also: ray masking and the difference between wave versions. And an
interface `Draft` / `After` for the physical step.
-/

open ER Veil Focus Focus.Rows Filter Topology
open scoped Accelerate FieldCache

/-- `v` replaces `u`. They agree before the current tick. Record common
constant term and **change** of the current coefficient. -/
structure Change (S : Set Pt) (i : Tone) (u v : Sheet) (a b : W) : Prop where
  old : Soft S i.tick u
  new : Soft S i.tick v
  before (j : Tone) (_ : j.tick < i.tick) : Set.EqOn (coef j u) (coef j v) S
  base : Set.EqOn (coef 0 v) a S
  delta : Set.EqOn (coef i v - coef i u) b S

variable {S T : Set Pt} {h : Hub} {f : Face} {i j : Tone} {x : Pt}
variable {u v u' v' : Sheet} {a b a' b' : W}

theorem Soft.sub {z : Tick} (p : Soft S z u) (t : T ⊆ S) :
    Soft T z u := fun i q _ x => p i q _ (t x)

namespace Change

theorem atPt (p : Change S i u v a b) (hx : x ∈ S) :
    Step i (v.atPt x) (u.atPt x) (a x) (b x) :=
  ⟨fun j t => (p.before j t hx).symm, p.base hx, p.delta hx⟩

theorem of_step (p : Soft S i.tick u) (q : Soft S i.tick v)
    (e : ∀ x ∈ S, Step i (v.atPt x) (u.atPt x) (a x) (b x)) : Change S i u v a b :=
  ⟨p, q, fun j t x hx => ((e x hx).before j t).symm, fun x hx => (e x hx).base,
    fun x hx => (e x hx).delta⟩

theorem add (p : Change S i u v a b) (q : Change S i u' v' a' b') :
    Change S i (u+u') (v+v') (a+a') (b+b') :=
  of_step (p.old.add q.old) (p.new.add q.new)
    (fun _ hx => (p.atPt hx).add (q.atPt hx))

theorem mul (p : Change S i u v a b) (q : Change S i u' v' a' b') (hi : i ≠ 0) :
    Change S i (u*u') (v*v') (a*a') (a*b' + b*a') :=
  of_step (p.old.mul q.old) (p.new.mul q.new)
    (fun _ hx => by rw [atPt_mul, atPt_mul]; exact (p.atPt hx).mul hi (q.atPt hx))

theorem self (p : Soft S i.tick u) (e : coef 0 u = a) : Change S i u u a 0 :=
  ⟨p, p, fun _ _ _ _ => rfl, fun _ _ => congrFun e _, by rw [sub_self]; exact fun _ _ => rfl⟩

theorem zero : Change S i 0 0 0 0 :=
  self (fun _ _ _ _ => contDiffAt_const) rfl

/-- Polynomial operations preserve changes; the product has Leibniz delta. -/
def poly (S : Set Pt) (hi : i ≠ 0) : PolyRel Bool Sheet (DualNumber W) where
  rel _ p d := Change S i (p false) (p true) d.fst d.snd
  zero _ := zero
  add := add
  mul p q := mul p q hi
  rat q := by
    change Change S i _ _ (algebraMap ℚ W q) 0
    apply self
    · intro j _ _ _
      rw [alg_rat, Face.const, coef_C]
      split <;> exact contDiffAt_const
    · exact (coef_C ..).trans (ite_eq_left rfl)

theorem mulleft (p : Change S i u v a 0) (q : Change S i u' v' a' b') (hi : i ≠ 0) :
    Change S i (u*u') (v*v') (a*a') (a*b') := by
  simpa only [zero_mul, add_zero] using p.mul q hi

theorem mul0 (p : Change S i u v a 0) (q : Change S i u' v' a' 0) (hi : i ≠ 0) :
    Change S i (u*u') (v*v') (a*a') 0 := by
  simpa only [mul_zero] using p.mulleft q hi

theorem sum {ι : Type} [Fintype ι] {u v : ι → Sheet} {a b : ι → W}
    (p : ∀ j, Change S i (u j) (v j) (a j) (b j)) :
    Change S i (∑ j, u j) (∑ j, v j) (∑ j, a j) (∑ j, b j) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s h ih => simp only [Finset.sum_insert h]; exact (p j).add ih

theorem pd' (p : Change S i u v a b) (s : Fin 4) (o : IsOpen S) :
    Change S i (Focus.sdiff s u) (Focus.sdiff s v) (pd s a) (pd s b) := by
  refine ⟨fun j t x hx => (p.old j t x hx).pd s le_top,
    fun j t x hx => (p.new j t x hx).pd s le_top,
    fun j t x hx => pd_congr s (eq_germ (p.before j t) o hx),
    fun x hx => pd_congr s (eq_germ p.base o hx), ?_⟩
  intro x hx
  rw [← pd_congr s (eq_germ p.delta o hx)]
  exact (pd_sub s ((p.new i le_rfl x hx).diff le_top) ((p.old i le_rfl x hx).diff le_top)).symm

theorem ang (p : Change S i u v a b) :
    Change S i (angDer u) (angDer v) (spinK 0 a) (spinK i.k b) := by
  refine ⟨p.old.ang, p.new.ang, ?_, ?_, ?_⟩
  · intro j t x hx; simp [coef_angDer, p.before j t hx]
  · intro x hx; simp [coef_angDer, spinK]
  · intro x hx
    simp only [coef_angDer, spinK, Pi.sub_apply, Pi.smul_apply, ← p.delta hx, smul_sub]

theorem atom (hh : h.Good) (t : S ⊆ f.zone h) (r : Atom)
    (e : coef 0 (f.atom h r) = a) :
    Change S i (f.atom h r) (f.atom h r) a 0 :=
  self ((Soft.atom hh r).sub t) e
end Change

theorem anchor_mem (hx : x ∈ f.zone h) : f.anchor x ∈ h.dom := by
  cases f with
  | outer => exact hx.1
  | inner => simpa [Face.anchor, dilate] using Hub.center_dom hx

theorem coef_anchor (f : Face) (u : Sheet) : coef 0 (f.ofSmooth u) = coef 0 u ∘ f.anchor := by
  cases f with
  | outer => rfl
  | inner =>
    rw [Face.ofSmooth, inset_low u (by simp)]
    simp [Face.anchor, dilate]
    rfl

namespace Change

section glyph
variable (hh : h.Good) (t : S ⊆ f.zone h)
include hh t

theorem jac (j : Fin 3) (s : Fin 4) :
    Change S i (f.B h j s) (f.B h j s) ((f.static h).B j s) 0 :=
  atom hh t (.B j s)
    (by simp only [Face.atom, Face.B, coef_anchor, Face.const, coef_C, ite_true]; rfl)

theorem scale : Change S i f.scale f.scale (f.static h).scale 0 :=
  atom hh t .scale (by
    cases f <;> simp only [Face.atom, Face.scale, period_const, coef_oneAt]
    · rw [Face.const, coef_C, ite_eq_left rfl]; rfl
    · rw [ite_eq_right (by decide)]; rfl)

theorem invp : Change S i f.p f.p f.staticP 0 :=
  atom hh t .p (by
    cases f <;> simp only [Face.atom, Face.p, period_const, coef_oneAt]
    · rw [ite_eq_right (by decide)]; rfl
    · rw [Face.const, coef_C, ite_eq_left rfl]; rfl)

theorem ds (hi : i ≠ 0) (s : Fin 4) :
    Change S i (f.ds h s) (f.ds h s) ((f.static h).ds s) 0 := by
  have a := sum (fun j => (jac hh t j s).mul0
    (atom hh t (.grad j) (by rw [Face.atom, Face.const, coef_C, ite_eq_left rfl])) hi)
  rw [Finset.sum_const_zero] at a
  exact a

omit hh in
theorem radius :
    Change S i (Face.const f.radius) (Face.const f.radius) (complexify f.radius) 0 := by
  apply self
  · intro j hj x hx
    rw [Face.const, coef_C]
    split
    · exact CAt.clm (Face.cat_radius (t hx)) Complex.ofRealCLM
    · exact contDiffAt_const
  · rw [Face.const, coef_C, ite_eq_left rfl]
    rfl

/-- Both the constant and delta components differentiate by the static operator. -/
theorem D (hi : i ≠ 0) (o : IsOpen S) (p : Change S i u v a b) (s : Fin 4) :
    Change S i (f.D h s u) (f.D h s v) ((f.static h).d s a) ((f.static h).d s b) := by
  unfold Face.D Brush.d
  rw [Z_time, Z_time]
  apply add
  · split
    · exact (scale hh t).mulleft (p.pd' 0 o) hi
    · exact zero
  · apply sum
    intro j
    rw [Z_space, Z_space]
    exact (jac hh t j s).mulleft ((radius t).mulleft (p.pd' _ o) hi) hi
end glyph

theorem one : Change S i 1 1 1 0 :=
  self (fun j _ x _ => by rw [coef_one]; split <;> exact contDiffAt_const)
    (by rw [coef_one, ite_eq_left rfl])

theorem two : Change S i 2 2 2 0 := by
  simpa only [one_add_one_eq_two, add_zero] using
    (one (S := S) (i := i)).add one

theorem sub (p : Change S i u v a b) (q : Change S i u' v' a' b') (hi : i ≠ 0) :
    Change S i (u-u') (v-v') (a-a') (b-b') :=
  (poly S hi).sub (f := pair u v) (g := pair u' v') (a := ⟨a, b⟩) (b := ⟨a', b'⟩) (d := 0) p q

theorem pow0 (p : Change S i u v a 0) (hi : i ≠ 0) (n : ℕ) :
    Change S i (u^n) (v^n) (a^n) 0 := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih => simpa only [pow_succ] using ih.mul0 p hi

end Change

variable {c d : Coil} {χ r : W} {g A : Ten W}

/-! ### Quiet pencils -/

theorem quiet_pair {P Q : Pencil W} (hp : P.Quiet) (hq : Q.Quiet) :
    Pencil.Quiet (withVar P Q) := by
  have one {p q : Ten W} (e : p = 0) (d : q = 0) : withVar p q = 0 := by rw [e, d]; rfl
  refine ⟨one hp.A hq.A, funext fun s => one (congrFun hp.A1 s) (congrFun hq.A1 s),
    funext fun s => funext fun t =>
      one (congrFun (congrFun hp.A2 s) t) (congrFun (congrFun hq.A2 s) t),
    one hp.dot hq.dot, funext fun s => one (congrFun hp.dot1 s) (congrFun hq.dot1 s),
    one hp.ddot hq.ddot⟩

theorem paint_quiet (k : ℤ) : Pencil.Quiet (f.paint h χ k g r 0) :=
  quiet_pair ((f.plate h).quiet χ)
    (quiet_pencil _ _ _ _ _ _ _ (f.static h).d_zero (by simp [spinK]))

theorem quiet_wave {R : Type*} [CommRing R] [Algebra ℚ R] {P : Pencil R}
    (hp : P.Quiet) : P.wave = Raw.det P.G • driven P.slow P.drive := by
  rw [Pencil.wave, hp.regular, hp.ddot, smul_zero, sub_zero]; rfl

theorem quiet_reinstate {R : Type*} [CommRing R] [Algebra ℚ R] {P : Pencil R}
    (hp : P.Quiet) : reinstate P = P.p • P.wave := by
  simp [reinstate, hp.ddot]

theorem quiet_eq {R : Type*} [CommRing R] [Algebra ℚ R] {P Q : Pencil R}
    (hp : P.Quiet) (hq : Q.Quiet)
    (g : P.G = Q.G) (first : P.G1 = Q.G1) (second : P.G2 = Q.G2)
    (s : P.settings = Q.settings) (d : P.drive = Q.drive) : P.wave = Q.wave := by
  rw [quiet_wave hp, quiet_wave hq, Pencil.slow, Pencil.slow, g, first, second, s, d]

/-- With zero amplitude the pencil wave doesn't see the phase, amplitude
ratio, or circle derivative. -/
theorem clear_pencil {D : Four (Sheet → Sheet)} {ds q : Four Sheet} {p : Sheet}
    {port : Ports Sheet} {G : Ten Sheet} (d : ∀ s, D s 0 = 0) (q' : Four Sheet) :
    (pencil D ds angDer p port G q 0).wave = (pencil D ds 0 0 port G q' 0).wave := by
  have a : angDer (0 : Sheet) = 0 := by ext; simp [angDer]
  exact quiet_eq (quiet_pencil _ _ _ _ _ _ _ d a)
    (quiet_pencil _ _ _ _ _ _ _ d rfl) rfl rfl rfl rfl rfl

theorem quiet_pair_response {R : Type*} [CommRing R] [Algebra ℚ R] {P Q : Pencil R}
    (hp : P.Quiet) (hq : Q.Quiet) (e : P.wave = Q.wave) (p : P.p = Q.p) :
    P.wave = Q.wave ∧ reinstate P = reinstate Q :=
  ⟨e, by rw [quiet_reinstate hp, quiet_reinstate hq, p, e]⟩

/-- Wave insensitive to choice (and changes) of phase if quiet.
Fix the incoming reference for convenience. -/
theorem paint_wave {k : ℤ} :
    Pencil.wave (f.paint h χ k g r 0) =
      Pencil.wave (f.paint h (f.staticPhase h .incoming) 0 g 0 0) ∧
    reinstate (f.paint h χ k g r 0) =
      reinstate (f.paint h (f.staticPhase h .incoming) 0 g 0 0) := by
  refine quiet_pair_response (paint_quiet _) (paint_quiet _)
    (quiet_eq (paint_quiet _) (paint_quiet _) ?_ ?_ ?_ ?_ ?_) ?_ <;>
      dsimp +unfoldPartialApp only [Pencil.G, Pencil.G1, Pencil.G2, Pencil.settings,
        Pencil.drive, Pencil.p, Face.paint, withVar, Plate.ink, Brush.stroke, pencil]

/-! ### Moves -/

/-- Full outer patch; inner, only beyond radius one. -/
def Face.far (f : Face) (h : Hub) : Set Pt :=
  match f with
  | .outer => h.punct
  | .inner => {x ∈ h.cyl | 1 < rad x}

theorem Face.open_far : IsOpen (f.far h) := by
  cases f
  · exact h.open_punct
  · exact h.open_cyl.inter (isOpen_lt continuous_const continuous_rad)

theorem Face.far_sub : f.far h ⊆ f.zone h := by
  cases f
  · exact fun _ p => p
  · exact fun _ p => p.1

variable {z : Tick} {B : Branch}

/-- Slots properly used, constant coefficients calibrated. -/
structure Sharp (h : Hub) (f : Face) (z : Tick) (c : Coil) : Prop extends Bare h f z c where
  bhush (l : BG) : Slow h.dom z (c (.bg l))
  shush (l : IdS) : Slow (f.zone h) z (c.sing f l)
  chush (B : Branch) : Slow (f.zone h) z (c.chi f B)
  ahush (l : IdS) : Muted (f.zone h) z (fun k _ => k = 0) (c.amp f l)
  bg0 (l : BG) : Set.EqOn (coef 0 (c (.bg l))) (h.backField l) h.dom
  sing0 (l : IdS) : Set.EqOn (coef 0 (c.sing f l)) 0 (f.zone h)
  phase0 (B : Branch) : Set.EqOn (coef 0 (c.chi f B)) (f.staticPhase h B) (f.far h)

namespace Sharp
variable (p : Sharp h f z c) (hh : h.Good)
include p

theorem lifted (l : BG) :
    Set.EqOn (coef 0 (f.ofSmooth (c (.bg l)))) (f.staticBG h l) (f.zone h) := by
  rw [coef_anchor]
  exact fun _ hx => p.bg0 l (anchor_mem hx)

theorem slow0 (l : IdS) :
    Set.EqOn (coef 0 (c.slow f l)) (f.staticBG h (.bulk l)) (f.zone h) := by
  intro x hx
  rw [Coil.slow, Coil.bulk, coef_add, Pi.add_apply, p.sing0 l hx, p.lifted _ hx,
    Pi.zero_apply, add_zero]

include hh

theorem soft (r : Read) : Soft (f.zone h) z (c.read h f r) :=
  (p.read hh r).soft

theorem mhush : Slow (f.zone h) z (c.mix h f) :=
  (mute_pass hh Face.open_zone (f := f) Set.Subset.rfl).mix (fun _ => c) p.chush

theorem ghush (l : IdS) : Slow (f.zone h) z (c.slow f l) :=
  (mute_pass hh Face.open_zone (f := f) Set.Subset.rfl).add
    (u := fun _ => f.ofSmooth (c.bulk l)) (v := fun _ => c.sing f l)
    ((p.bhush (.bulk l)).lift f) (p.shush l)

theorem ehush (B : Branch) : Slow (f.zone h) z (c.eik h f B) :=
  (mute_pass hh Face.open_zone (f := f) Set.Subset.rfl).eik (fun _ => c)
    (u := fun _ => c.chi f B) (p.chush B) (p.ghush hh)

end Sharp

/-- Change at a tick. -/
structure Move (h : Hub) (f : Face) (z : Tick) (c d : Coil) : Prop where
  good : h.Good
  ne : z ≠ 0
  old : Sharp h f z c
  new : Sharp h f z d
  lower (t : Tick) (_ : t < z) : Alike h f t c d

/-- Difference at a tone. -/
def skips (S : Set Pt) (i : Tone) (u v : Sheet) (r : W) :=
  Set.EqOn (coef i v - coef i u) r S

namespace skips

theorem zero (e : Set.EqOn (coef i u) (coef i v) S) : skips S i u v 0 :=
  fun _ hx => sub_eq_zero.mpr (e hx).symm

theorem self : skips S i u u 0 := zero (fun _ _ => rfl)

theorem eq (p : skips S i u v 0) : Set.EqOn (coef i u) (coef i v) S :=
  fun _ hx => (sub_eq_zero.mp (p hx)).symm

theorem sub (p : skips S i u v r) (e : T ⊆ S) : skips T i u v r :=
  fun _ hx => p (e hx)

theorem fixed (p : skips S i u v r) (q : skips S i u u r) : skips S i u v 0 := by
  intro x hx
  rw [p hx, ← q hx, sub_self]

theorem exact : skips S i u v (coef i v - coef i u) := fun _ _ => rfl

theorem muted {m : ℤ → Bool → Prop} (p : Muted S z m u) (q : Muted S z m v)
    (t : i.tick = z) (k : m i.k i.δ) : skips S i u v 0 :=
  zero fun x hx => (p i t.le k x hx).trans (q i t.le k x hx).symm

end skips

def Keep (h : Hub) (z : Tick) (c d : Coil) :=
  ∀ l : BG, Same h.dom z (c (.bg l)) (d (.bg l))

/-- Inputs for reading off the diagonal response at a single tone.
Control on an arbitrarily small open patch suffices. Delta data for the
slow field (via changes in sing alone, fixed background) and amplitude
specified here; phase data supplied separately. -/
structure Swatch (S : Set Pt) (h : Hub) (f : Face) (i : Tone) (c d : Coil)
    (g A : Ten W) : Prop extends Move h f i.tick c d where
  patch : S ⊆ f.zone h
  op : IsOpen S
  bg (l : BG) : skips S i (c.read h f (.bg l)) (d.read h f (.bg l)) 0
  gs (l : IdS) : skips S i (c.sing f l) (d.sing f l) (g l)
  amp (l : IdS) : skips S i (c.amp f l) (d.amp f l) (A l)

/-- Paired response (wave and reinstated). -/
def WaveStep (S : Set Pt) (h : Hub) (f : Face) (i : Tone) (c d : Coil) (l : IdS) (u v : W) :=
  skips S i (c.read h f (.wave l)) (d.read h f (.wave l)) u ∧
  skips S i (c.read h f (.reinst l)) (d.read h f (.reinst l)) v

namespace Swatch

theorem self (p : Sharp h f i.tick c) (hh : h.Good) (hi : i ≠ 0)
    (t : S ⊆ f.zone h) (op : IsOpen S) : Swatch S h f i c c 0 0 :=
  ⟨⟨hh, mt Tone.tick_eq_zero.mp hi, p, p,
    fun _ _ => ⟨fun _ => .refl, fun _ => .refl⟩⟩,
    t, op, fun _ => .self, fun _ => .self, fun _ => .self⟩

variable (p : Swatch S h f i c d g A)
include p

theorem ine : i ≠ 0 := mt Tone.tick_eq_zero.mpr p.ne

theorem change_read (l : Read)
    (e : Set.EqOn (coef 0 (d.read h f l)) a S)
    (q : skips S i (c.read h f l) (d.read h f l) b) :
    Change S i (c.read h f l) (d.read h f l) a b := by
  refine ⟨(p.old.soft p.good l).sub p.patch, (p.new.soft p.good l).sub p.patch,
    fun j hj => ?_, e, q⟩
  exact ((p.lower _ hj).read l).sub p.patch j le_rfl

/-- All slots of a pencil respond by `Face.paint`.
Supply phase data as any change pair `u`, `v`. -/
theorem rep (hr : Change S i u v χ r) (s : Slot) :
    (Change.poly S p.ine).rel 0
      (fun j => pair (c.ink h f u) (d.ink h f v) j s) (f.paint h χ i.k g r A s) := by
  have hh := p.good
  have t := p.patch
  have o := p.op
  have hi := p.ine
  -- Changes of the input fields, constant and delta.
  have hp (l) := p.change_read (.bg l) (fun _ hx => p.new.lifted l (t hx)) (p.bg l)
  have hg (l) : Change S i (c.slow f l) (d.slow f l) (f.staticBG h (.bulk l)) (g l) := by
    have hs := p.change_read (.front (.sing l)) (fun _ hx => p.new.sing0 l (t hx)) (p.gs l)
    simpa only [add_zero, zero_add] using! (hp (.bulk l)).add hs
  have ha (l) : Change S i (c.amp f l) (d.amp f l) 0 (A l) :=
    p.change_read (.front (.amp l))
      (fun x hx => p.new.ahush l 0 (Tick.zero_le _) rfl x (t hx)) (p.amp l)
  -- Propagate to each slot by Change arithmetic.
  let P := f.plate h
  let b := f.static h
  change Change S i _ _ (P.ink χ s) (b.stroke i.k 0 g r A s)
  have ds := Change.ds hh t hi
  have q (s : Fin 4) : Change S i (axisQ (f.D h) (f.ds h) u s)
      (axisQ (f.D h) (f.ds h) v s) (axisQ b.d b.ds χ s) (b.qVar r s) := by
    have left : Change S i (if s = 0 then 1 else 0) (if s = 0 then 1 else 0)
        (if s = 0 then 1 else 0) 0 := by
      split
      · exact .one
      · exact .zero
    have p := (left.add ((ds s).mulleft hr hi)).add (hr.D hh t hi o s)
    rw [zero_add] at p
    exact p
  have a1 (s : Fin 4) (l) := ((ha l).D hh t hi o s).sub ((ds s).mulleft (ha l) hi) hi
  cases s with
  | p => exact Change.invp hh t
  | port l => exact ((Change.scale hh t).pow0 hi l.weight).mul0 (hp (.port l)) hi
  | G l => exact hg l
  | G1 s l => exact (hg l).D hh t hi o s
  | G2 s r l =>
    have p := (hg l).D hh t hi o r
    exact (p.D hh t hi o s).sub ((ds s).mulleft p hi) hi
  | q s => exact q s
  | q1 s r => exact (q r).D hh t hi o s
  | A l => exact ha l
  | A1 s l => exact a1 s l
  | A2 s r l =>
    exact ((a1 r l).D hh t hi o s).sub
      (((Change.two).mul0 (ds s) hi).mulleft (a1 r l) hi) hi
  | dot l => exact (ha l).ang
  | ddot l => exact (ha l).ang.ang
  | dot1 s l => exact (a1 s l).ang

omit p

theorem eik (q : Swatch (f.far h) h f i c d 0 0)
    (phase : skips (f.far h) i (c.chi f B) (d.chi f B) r) :
    let out := Pencil.eik (f.paint h (f.staticPhase h B) i.k 0 r 0)
    Change (f.far h) i (c.eik h f B) (d.eik h f B) out.fst out.snd := by
  have a := Pencil.eik.polyrel (Change.poly _ q.ine) _ _
    (q.rep (q.change_read (.front (.chi B)) (q.new.phase0 B) phase))
  exact a

include p in
theorem wave (base : Set.EqOn (coef 0 (d.mix h f)) χ S)
    (phase : skips S i (c.mix h f) (d.mix h f) r) (l : IdS) :
    WaveStep S h f i c d l (Pencil.wave (f.paint h χ i.k g r A) l).snd
      (reinstate (f.paint h χ i.k g r A) l).snd := by
  have slot := p.rep (p.change_read .mix base phase)
  let rule := Change.poly S p.ine
  exact ⟨Change.delta (Pencil.wave.polyrel rule _ _ slot l),
    Change.delta (reinstate.polyrel rule _ _ slot l)⟩

theorem mean (q : Swatch S h f i c d g 0) (l : IdS) :
    WaveStep S h f i c d l (f.meanOp h g l)
      (reinstate (f.paint h (f.staticPhase h .incoming) 0 g 0 0) l).snd := by
  have e := q.wave (fun _ _ => rfl) .exact l
  rw [paint_wave.1, paint_wave.2] at e
  exact e

theorem still (q : Swatch S h f i c d 0 0) (l : IdS) : WaveStep S h f i c d l 0 0 := by
  -- Compare with the response to the identity update.
  have p := (self q.old q.good q.ine q.patch q.op).mean l
  exact ⟨(q.mean l).1.fixed p.1, (q.mean l).2.fixed p.2⟩

end Swatch

namespace Move
variable (p : Move h f z c d)
include p

/-- Swatch at the mean harmonic, fixed background. -/
theorem low (hi : i.tick = z) (k : i.k = 0)
    (t : S ⊆ f.zone h) (op : IsOpen S) (bg : Keep h z c d)
    (gs : ∀ l, skips S i (c.sing f l) (d.sing f l) (g l)) :
    Swatch S h f i c d g 0 :=
  ⟨hi.symm ▸ p, t, op, fun l => .zero (((bg l).lift f).sub t i hi.le),
    gs, fun l => (skips.muted (p.old.ahush l) (p.new.ahush l) hi k).sub t⟩

/-- Swatch at a fast harmonic; only amplitude is relevant. -/
theorem high (hi : i.tick = z) (k : i.k ≠ 0)
    (t : S ⊆ f.zone h) (op : IsOpen S)
    (amp : ∀ l, skips S i (c.amp f l) (d.amp f l) (A l)) :
    Swatch S h f i c d 0 A :=
  ⟨hi.symm ▸ p, t, op,
    fun l => (skips.muted ((p.old.bhush l).lift f) ((p.new.bhush l).lift f) hi k).sub t,
    fun l => (skips.muted (p.old.shush l) (p.new.shush l) hi k).sub t, amp⟩

theorem phase (hi : i.tick = z) (k : i.k = 0) (bg : Keep h z c d)
    (gs : ∀ l, skips (f.far h) i (c.sing f l) (d.sing f l) 0)
    (phase : skips (f.far h) i (c.chi f B) (d.chi f B) r) :
    skips (f.far h) i (c.eik h f B) (d.eik h f B) (f.phaseOp h B r) := by
  have q := ((p.low hi k Face.far_sub Face.open_far bg gs).eik phase).delta
  rw [k] at q; exact q

theorem mean (hi : i.tick = z) (k : i.k = 0) (bg : Keep h z c d)
    (gs : ∀ l, skips (f.zone h) i (c.sing f l) (d.sing f l) (g l)) (l : IdS) :
    skips (f.zone h) i (c.read h f (.wave l)) (d.read h f (.wave l)) (f.meanOp h g l) :=
  ((p.low hi k Set.Subset.rfl Face.open_zone bg gs).mean l).1

theorem mean_still (hi : i.tick = z) (k : i.k = 0) (bg : Keep h z c d)
    (gs : ∀ l, skips (f.zone h) i (c.sing f l) (d.sing f l) 0) (l : IdS) :
    WaveStep (f.zone h) h f i c d l 0 0 :=
  (p.low hi k Set.Subset.rfl Face.open_zone bg gs).still l

theorem fast_still (hi : i.tick = z) (k : i.k ≠ 0)
    (amp : ∀ l, skips (f.zone h) i (c.amp f l) (d.amp f l) 0) (l : IdS) :
    WaveStep (f.zone h) h f i c d l 0 0 :=
  (p.high hi k Set.Subset.rfl Face.open_zone amp).still l

end Move

namespace Face

/-- Far patch where the selector locks onto one phase. -/
def beam (f : Face) (h : Hub) (B : Branch) :=
  {x ∈ f.far h | h.aperture B x < 1/2}

theorem rad_far (hx : x ∈ f.far h) : 0 < rad x := by
  cases f
  · exact hx.2
  · exact zero_lt_one.trans hx.2

theorem beam_sub : beam f h B ⊆ f.zone h := fun _ hx => far_sub hx.1

theorem open_beam : IsOpen (beam f h B) := isOpen_iff_mem_nhds.mpr fun _ hx =>
  inter_mem (open_far.mem_nhds hx.1)
    ((Hub.ap_cont B (rad_far hx.1)).preimage_mem_nhds (gt_mem_nhds hx.2))

theorem cut_far (hx : x ∈ f.far h) : f.cut h x = selector h x := by
  cases f
  · rfl
  · rw [cut, awaken_one (by have := hx.2; linarith), one_mul]

theorem beam_cut (hh : h.Good) (hx : x ∈ beam f h B) :
    f.cut h x = if B = .incoming then 1 else 0 := by
  rw [cut_far hx.1]
  exact (hh.selector_germ B (rad_far hx.1) hx.2).eq_of_nhds

end Face

theorem mix_beam (hh : h.Good) :
    Set.EqOn (coef i (c.mix h f)) (coef i (c.chi f B)) (f.beam h B) := by
  intro x hx
  rw [Coil.mix, sub_mul, one_mul, coef_add, coef_sub, Face.const, coef_C_mul, coef_C_mul]
  cases B <;> simp [Face.beam_cut hh hx]

theorem Move.fast (p : Move h f z c d) (hi : i.tick = z) (k : i.k ≠ 0)
    (amp : ∀ l, skips (f.beam h B) i (c.amp f l) (d.amp f l) (A l)) (l : IdS) :
    skips (f.beam h B) i (c.read h f (.wave l)) (d.read h f (.wave l))
      (f.ampOp h B i.k A l) := by
  have m : Set.EqOn (coef 0 (d.mix h f)) (f.staticPhase h B) (f.beam h B) :=
    fun _ hx => (mix_beam p.good hx).trans (p.new.phase0 B hx.1)
  have e := (skips.muted (p.old.mhush p.good) (p.new.mhush p.good) hi k).sub
    (Face.beam_sub (B := B))
  exact ((p.high hi k Face.beam_sub Face.open_beam amp).wave m e l).1

private theorem eik_duo {R : Type*} [CommRing R] [Algebra ℚ R] (P Q : Pencil R) :
    (Pencil.eik (withVar P Q)).fst = P.eik :=
  Pencil.map_eik (TrivSqZeroExt.fstHom R R R).toRingHom (withVar P Q)

theorem static_eik (p : Sharp h f i.tick c) (hh : h.Good) (hi : i ≠ 0) :
    Set.EqOn (coef 0 (c.eik h f B))
      (Pencil.eik ((f.plate h).ink (f.staticPhase h B))) (f.far h) := by
  have m := Swatch.self p hh hi Face.far_sub Face.open_far
  have q := (m.eik (B := B) .self).base
  rw [Face.paint, eik_duo] at q
  exact q

/-! ### Ray masking

Control off narrow ray caps is important both to keep fast terms localized
and to compensate for switching between the mixed phase in the wave equation
and individual phases in the eikonals. On a beam, the mixed phase agrees
with a single phase; off the caps, amplitude is zero (on the inner face,
both statements count in expansion only). That lets us delete eikonal × ddot.
-/

def Hub.fog (h : Hub) (e : ℝ) := {x ∈ h.punct | ¬ h.ray e x}
def Hub.dark (h : Hub) (e : ℝ) := {x ∈ h.cone | ¬ h.angles e x}

variable {e : ℝ} {n : ℕ} {w w' : W}

attribute [local instance] branchFinite

/-- For just one ray family, outside the ray support. -/
def Hub.shadow (h : Hub) (B : Branch) (e : ℝ) :=
  {x ∈ h.punct | h.label B x ∉ h.cap e}

theorem Hub.fog_sub_shadow : h.fog e ⊆ h.shadow B e :=
  fun _ hx => ⟨hx.1, fun q => hx.2 ⟨B, q⟩⟩

theorem Hub.Good.open_shadow (hh : h.Good) : IsOpen (h.shadow B e) :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    inter_mem (h.open_punct.mem_nhds hx.1)
      ((hh.label_reg B hx.1).continuousAt.preimage_mem_nhds
        ((h.cap_closed e).isOpen_compl.mem_nhds hx.2))

theorem Hub.Good.open_fog (hh : h.Good) : IsOpen (h.fog e) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have one (B) : ∀ᶠ y in 𝓝 x, y ∈ h.shadow B e :=
    hh.open_shadow.mem_nhds (Hub.fog_sub_shadow hx)
  filter_upwards [eventually_all.mpr one] with y t
  exact ⟨(t .incoming).1, fun ⟨B, c⟩ => (t B).2 c⟩

theorem Hub.open_dark : IsOpen (h.dark e) :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    inter_mem (h.open_cone.mem_nhds hx.1) (Hub.off_near hx.1.2 hx.2)

theorem Face.far_ev (hx : x ∈ h.cone) : ∀ᶠ s in f.tip, dilate s x ∈ f.far h := by
  cases f
  · exact Face.eventually_rim hx
  · filter_upwards [eventually_gt_atTop (1 / rad x)] with s hs
    have p := hx.2
    have ps : 0 < s := lt_trans (by positivity) hs
    refine ⟨(Hub.dilate_cyl.mpr hx.1), ?_⟩
    rw [rad_dilate ps.le]
    exact (div_lt_iff₀ p).mp hs

/-- No expansion terms at all. -/
def Blank (h : Hub) (f : Face) (n : ℕ) (w : W) :=
  term h f n w = 0

theorem blank_of_cone (p : Plain h f n w) (q : ∀ x ∈ h.cone, EndAt h f n x w) :
    Blank h f n w := by
  funext j x
  by_cases hx : x ∈ h.cone
  · exact q x hx j
  · exact p.term_out hx

theorem Blank.at (p : Blank h f n w) (x : Pt) : EndAt h f n x w :=
  fun j => congrFun (congrFun p j) x

/-- Outer amplitude vanishes off the cap rays. -/
def Mist (h : Hub) (e : ℝ) (z : Tick) (c : Coil) :=
  ∀ i : Tone, i.tick ≤ z → ∀ l, Vanishes (h.fog e) (c.amp .outer l) i

/-- Inner amplitude has zero expansion off the angular cap. -/
def Dim (h : Hub) (e : ℝ) (z : Tick) (c : Coil) :=
  ∀ i : Tone, i.tick ≤ z → ∀ l, ∀ x ∈ h.dark e,
    EndAt h .inner i.n x (coef i (c.amp .inner l))

theorem Mist.read (m : Mist h e z c) (hh : h.Good) (p : Sharp h .outer z c) (l : Read) :
    Slow (h.fog e) z (c.read h .outer l) := by
  have t : h.fog e ⊆ Face.outer.zone h := fun _ hx => hx.1
  refine (mute_pass hh hh.open_fog t).read (fun _ => c)
    (fun b => ((p.bhush b).lift .outer).sub t) ?_ l
  rintro (b|b|b)
  · exact (p.shush b).sub t
  · exact (p.chush b).sub t
  · exact fun i hi _ => m i hi b

theorem Dim.read (m : Dim h e z c) (hh : h.Good) (p : Sharp h .inner z c) (l : Read) :
    Echo h .inner (h.dark e) z (c.read h .inner l) := by
  refine (echo_pass hh Hub.open_dark (fun _ hx => hx.1)).read (fun _ => c)
    (fun b => echo ((p.bg b).lift hh .inner) ((p.bhush b).lift .inner)) ?_ l
  rintro (b|b|b)
  · exact echo (p.front (.sing b)) (p.shush b)
  · exact echo (p.front (.chi b)) (p.chush b)
  · exact ⟨p.front (.amp b), fun i hi _ => m i hi b⟩

theorem nil_beam (hh : h.Good) :
    Same (f.beam h B) z (c.read h f .nil) (c.read h f (.eik B)) :=
  (same_pass (z := z) (h := h) (f := f) (S := f.beam h B) Face.open_beam).eik (fun _ => c)
    (u := pair (c.mix h f) (c.chi f B)) (fun _ _ => mix_beam hh) (fun _ => Same.refl)

theorem Hub.Good.beam_of_label (hh : h.Good) (he : e ≤ 1/4) (hx : x ∈ h.punct)
    (hc : h.label B x ∈ h.cap e) : x ∈ Face.outer.beam h B :=
  ⟨hx, (hh.small_ap hx hc).trans_le (by price)⟩

theorem Face.eventually_beam (he : e ≤ 1/4) (hx : x ∈ h.cone) (ha : h.aperture B x ≤ e) :
    ∀ᶠ s in f.tip, dilate s x ∈ f.beam h B := by
  filter_upwards [far_ev hx, tip_pos] with s fs ps
  exact ⟨fs, by rw [Hub.ap_dilate B ps]; price⟩

theorem Mist.cover (hh : h.Good) (he : e ≤ 1/4) (hx : x ∈ h.punct) :
    x ∈ h.fog e ∨ ∃ B, x ∈ Face.outer.beam h B := by
  by_cases r : h.ray e x
  · obtain ⟨B, cap⟩ := r
    exact .inr ⟨B, hh.beam_of_label he hx cap⟩
  · exact .inl ⟨hx, r⟩

theorem ddot_coef (l : IdS) :
    coef i (Pencil.ddot (c.pen h f) l) x =
      (Complex.I * i.k) * ((Complex.I * i.k) * coef i (c.amp f l) x) := rfl

/-- Deleting the eikonal times ddot (outer). -/
theorem Mist.del (m : Mist h e z c) (hh : h.Good) (he : e ≤ 1/4)
    (q : ∀ i : Tone, i.tick ≤ z → ∀ B, Vanishes h.punct (c.eik h .outer B) i)
    (hi : i.tick ≤ z) (l : IdS) :
    Vanishes h.punct (c.read h .outer .nil * Pencil.ddot (c.pen h .outer) l) i := by
  intro x hx
  refine coef_product_vanish fun _ _ t => ?_
  rcases Mist.cover hh he hx with fog|⟨B, b⟩
  · right; rw [ddot_coef, m _ (t.le_right.trans hi) l _ fog]; simp
  · left; rw [nil_beam hh _ (t.le_left.trans hi) b]; exact q _ (t.le_left.trans hi) B x hx

theorem Dim.cover (he : e ≤ 1/4) (hx : x ∈ h.cone) :
    x ∈ h.dark e ∨ ∃ B, ∀ᶠ s in Face.inner.tip, dilate s x ∈ Face.inner.beam h B := by
  by_cases a : h.angles e x
  · obtain ⟨B, b⟩ := Hub.angles_ap.mp a
    exact .inr ⟨B, Face.eventually_beam he hx b⟩
  · exact .inl ⟨hx, a⟩

theorem Plain.end_reroute (p : Plain h f n w) (q : Plain h f n w')
    (hx : x ∈ h.cone) (e : ∀ᶠ s in f.tip, w (dilate s x) = w' (dilate s x))
    (z : EndAt h f n x w') : EndAt h f n x w := by
  intro j
  have t := EndAt.ray (p.sub q) hx (e.mono fun _ t => sub_eq_zero.mpr t) j
  simpa [p.term_sub q, z j] using t

/-- Inner phase equations hold in expansion to just below this tick. -/
def Almost (h : Hub) (z : Tick) (c : Coil) :=
  ∀ i : Tone, i.tick < z → ∀ B, Blank h .inner i.n (coef i (c.eik h .inner B))

namespace Almost
variable (qa : Almost h z c) (hh : h.Good) (p : Sharp h .inner z c)
    (m : Dim h e z c) (he : e ≤ 1/4)
include qa hh p m he

/-- Deleting the eikonal times ddot in expansion (inner). Using ddot,
we need the eikonal only strictly below the tick. -/
theorem del (hi : i.tick ≤ z) (l : IdS) :
    Blank h .inner i.n (coef i
      (c.read h .inner .nil * c.read h .inner (.pen (.ddot l)))) := by
  have r := p.read hh .nil
  have t := p.read hh (.pen (.ddot l))
  refine blank_of_cone ((r.mul t hh) i hi) (fun x hx => EndAt.product hh r t hi ?_)
  intro j k mix
  have hj := mix.le_left.trans hi
  have hk := mix.le_right.trans hi
  by_cases f : k.k = 0
  · right
    apply EndAt.rim (t k hk)
    intro x hx
    change coef _ (Pencil.ddot (c.pen h .inner) _) x = 0
    rw [ddot_coef, f]
    simp
  rcases Dim.cover he hx with d|⟨B, b⟩
  · right; exact (m.read hh p _).van k hk f x d
  · left
    exact (r j hj).end_reroute (p.read hh (.eik B) j hj) hx
      (b.mono fun _ hx => nil_beam hh j hj hx)
      ((qa j ((mix.lt_left (by rintro rfl; exact f rfl)).trans_le hi) B).at x)

end Almost

namespace Blank

theorem plus (s : Blank h f n w') (p : Plain h f n w) (q : Plain h f n w') :
    Blank h f n (w+w') ↔ Blank h f n w := by
  unfold Blank at *
  rw [p.term_add q, s, add_zero]

theorem mul {j : ℕ} (s : Blank h f n w') (p : Plain h f j w) (q : Plain h f n w') (hh : h.Good) :
    Blank h f (j+n) (w*w') :=
  blank_of_cone (p.mul q hh) fun x _ => (s.at x).mul_right p q hh

theorem mul0 (s : Blank h f n w') (p : Plain h f 0 w) (q : Plain h f n w') (hh : h.Good) :
    Blank h f n (w*w') := by simpa only [zero_add] using s.mul p q hh

end Blank

theorem rho_plain (hh : h.Good) : Plain h .inner 4 (complexify rho) := by
  have e := (Series.radial (G := ordinary) (f := .inner) (n := 4) (j := 0) hh 1
    (by norm_num [Face.power, Face.slope]) (by decide)).std.plain
  simpa only [Real.rpow_one] using! e

theorem ip_plain (hh : h.Good) : Plain h .inner 0 Face.inner.staticP := by
  have e := Row.atom (z := 0) (f := .inner) hh .p 0 le_rfl
  rw [Face.atom, Face.p, Face.const, coef_C, ite_eq_left rfl] at e
  exact e

theorem blank_delay (p : Plain h f n w) (hh : h.Good) (j : ℕ) :
    Blank h f (j+n) w ↔ Blank h f n w := by
  unfold Blank
  rw [Nat.add_comm, (p.series.delay hh j).std.term_eq]
  constructor
  · intro t; funext l; simpa [delay_add] using congrFun t (l+j)
  · intro t; funext l; simp [delay, t]

theorem Plain.mul0 (p : Plain h f 0 w) (q : Plain h f n w') (hh : h.Good) :
    Plain h f n (w*w') := by simpa using p.mul q hh

/-- Multiplying by inner p preserves and reflects expansion vanishing.
Multiply back by rho; this costs a shift in degree. -/
theorem blank_ip (p : Plain h .inner n w) (hh : h.Good) :
    Blank h .inner n (Face.inner.staticP * w) ↔ Blank h .inner n w := by
  refine ⟨fun t => ?_, fun t => t.mul0 (ip_plain hh) p hh⟩
  have q := t.mul (rho_plain hh) ((ip_plain hh).mul0 p hh) hh
  rwa [← mul_assoc, rho_mul_staticP, one_mul, blank_delay p hh] at q

/-- Under the deletion conditions, the two versions of the wave
equation at this coefficient are equivalent at the level of expansions. -/
theorem Almost.reinst (qa : Almost h z c) (hh : h.Good) (p : Sharp h .inner z c)
    (m : Dim h e z c) (he : e ≤ 1/4) (hi : i.tick ≤ z) (l : IdS) :
    Blank h .inner i.n (coef i (c.read h .inner (.reinst l))) ↔
    Blank h .inner i.n (coef i (c.read h .inner (.wave l))) := by
  let D := c.read h .inner .det
  let v := c.read h .inner .nil * c.read h .inner (.pen (.ddot l))
  have r : Row h .inner z v := (p.read hh _).mul (p.read hh _) hh
  have t : Row h .inner z (D^2) := by rw [sq]; exact (p.read hh _).mul (p.read hh _) hh
  have miss := (t.mul r hh) i hi
  have missing := blank_of_cone miss fun _ _ => EndAt.product hh t r hi
    (fun _ _ mix => .inr ((qa.del hh p m he (mix.le_right.trans hi) l).at _))
  have pw := p.read hh (.wave l) i hi
  change Blank _ _ _ (coef i (C Face.inner.staticP * c.read h .inner (.wave l) + D^2 * v)) ↔ _
  rw [coef_add, coef_C_mul]
  exact (missing.plus ((ip_plain hh).mul0 pw hh) miss).trans (blank_ip pw hh)

/-- If no amplitude through a tick, the missing term is zero there. -/
theorem dry_wave
    (dry : ∀ j : Tone, j.tick ≤ i.tick → ∀ l, coef j (c.amp .inner l) x = 0)
    (l : IdS) :
    coef i (c.innerWave h l) x = coef i (c.read h .inner (.wave l)) x := by
  have hp : Pencil.p (c.pen h .inner) * Face.const rho = 1 := inner_p_mul_rho
  change coef i (Pencil.full (c.pen h .inner) _ l) x = coef i (Pencil.wave (c.pen h .inner) l) x
  rw [Pencil.full_eq _ hp, Pi.add_apply, Pi.smul_apply, coef_add, Pi.add_apply]
  suffices a : ∀ u : Sheet, coef i (u * Pencil.ddot (c.pen h .inner) l) x = 0 from
    (congrArg _ (a _)).trans (add_zero _)
  intro u
  refine coef_product_vanish fun _ _ t => .inr ?_
  rw [ddot_coef, dry _ t.le_right]
  simp

/-! ### Inputs and outputs for physical correction -/

/-- Locality in time. -/
def Idle (h : Hub) (e : ℝ) :=
  {x ∈ h.cyl | e < |x 0 - h.t|}

def Active (h : Hub) (e : ℝ) (z : Tick) (c : Coil) :=
  ∀ i : Tone, i.tick ≤ z → ∀ l,
    Vanishes (Idle h e) (c.sing .inner l) i ∧ Vanishes (Idle h e) (c.amp .inner l) i

def Solved (h : Hub) (c : Coil) (i : Tone) :=
  ∀ l, Vanishes h.cyl (c.read h .inner (.reinst l)) i

def SolvedBefore (h : Hub) (z : Tick) (c : Coil) :=
  ∀ i : Tone, i.tick < z → Solved h c i

/-- Ready to complete an inner tick. Through it we have a regular ansatz;
at this tick the wave equation need only hold in expansion (both versions).
See `CanFinish` for extra conditions. -/
structure Draft (h : Hub) (K : Scale) (z : Tick) (c : ℋ Coil) : Prop where
  fabric : Fabric K.g h .inner z c
  sharp : Ev (Sharp h .inner z c)
  resonant (B : Branch) :
    Ev (RealTone h.cyl (c.chi .inner B) 0 ∧
      ∀ x ∈ h.cyl, 1 ≤ rad x → coef 0 (c.chi .inner B) x = -B.sgn)
  dim (e : ℝ) : h.b < e → Ev (Dim h e z c)
  active (e : ℝ) : h.b < e → Ev (Active h e z c)
  lower : Ev (SolvedBefore h z c)
  reinst (i : Tone) (hi : i.tick = z) (l : IdS) :
    Ev (Blank h .inner i.n (coef i (c.read h .inner (.reinst l))))
  wave (i : Tone) (hi : i.tick = z) (l : IdS) :
    Ev (Blank h .inner i.n (coef i (c.read h .inner (.wave l))))
  can : Coil.CanFinish h c z

/-- Correction data in demodulated representation. One field for each
harmonic (meaning the mean correction for k=0 and amplitude correction
for k≠0). -/
structure After where
  delta : Tone → Ten W
  tip : Tip

def addAfter (c : Coil) (z : Tick) (r : After) : Coil :=
  Coil.editFace c z .inner fun
    | .sing l => fun i => if i.k = 0 then r.delta i l else 0
    | .amp l => fun i => if i.k = 0 then 0 else r.delta i l
    | _ => 0

/-- After correction the tick solves the reinstated equation everywhere.
Requirements on the correction tie it to outgoing radiation, and preserve
localization. Note especially degree zero here (not the whole degree of
the tick): allows a new outgoing leading term. -/
structure After.Good (h : Hub) (K : Scale) (z : Tick) (c : ℋ Coil) (r : ℋ After) : Prop where
  ph (i : Tone) (hi : i.tick = z) (l : IdS) : PH K.g h .inner 0 (r.delta i l)
  time (e : ℝ) (he : h.b < e) (i : Tone) (hi : i.tick = z) (l : IdS) :
    Ev (Set.EqOn (r.delta i l) 0 (Idle h e))
  dark (e : ℝ) (he : h.b < e) (i : Tone) (hi : i.tick = z) (k : i.k ≠ 0) (l : IdS) :
    Ev (∀ x ∈ h.dark e, EndAt h .inner 0 x (r.delta i l))
  trace (i : Tone) (hi : i.tick = z) : Trace.OK h K (r.tip i.k)
  zero (i : Tone) (hi : i.tick = z) (k : i.k = 0) : Ev (Set.EqOn (r.tip 0) 0 h.unit)
  leading (i : Tone) (hi : i.tick = z) (l : IdS) :
    Ev (∀ x ∈ h.cone, term h .inner 0 (r.delta i l) 0 x =
      r.tip i.k (edge .outgoing x) l)
  solved (i : Tone) (hi : i.tick = z) : Ev (Solved h (addAfter c z r) i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
