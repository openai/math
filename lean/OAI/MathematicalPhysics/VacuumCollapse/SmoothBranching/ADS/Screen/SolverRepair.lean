module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Encore.SolverStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer.Truck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Song
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI

/-!
# Correction: the coupled two-face solve

ADS qscreen. Here we carry the inner part of the correction
solver (the stationary solve of `Tip.Song`) into our family class.
This includes regularity at the motion width and yaw width needed
for the profile calculus; for the latter we exploit rotational
symmetry of the stationary solver.

We also define here the correction algorithm itself, and check
its structural properties. For accuracy we will check compatibility
of both problems (outer, stationary), in particular using the
work identities of the full problem at the screen.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow

open ZoomCalc AxK Ext Wave Wave.Lab Echo Kin Hear Band
open scoped Matrix
variable [Request] [Design] [Block] [Loom]

/- Internal file of the solver; use uniform contract contexts. -/

set_option linter.unusedSectionVars false

namespace Encore

open Kiosk

variable {X Rx : Type} [Reps X Rx]

open Tip

section
variable [ArcTheory] [HearTheory] [HearMatchTheory]
  [AxK.Theory] [FixTheory] [EarTheory] [SongTheory]

namespace Room

variable {R : Room X} {v w : ℝ} {x : X}

variable (R)

/-- A family of stationary right-hand sides (bulk part). -/
structure Pipes (v : ℝ) (f : X → K → Inn) : Prop where
  pipe : ∀ x ∈ R.F.dom, ∀ t, Pipe R.w (R.F.plan x).p R.T (-2) (f x t)
  bound : ∀ x ∈ R.F.dom, ∀ t, BoundAF R.w 0 2 v (f x t)
  yaw : ∀ x ∈ R.F.dom, ∀ t y, y ∈ extAF R.w →
    Hol (fun φ => f x t (rot φ y)) (disc (R.F.plan x).p 0)
  bell : ∀ y ∈ extAF R.w, R.Bell v (fun x t => f x t y)
  lifts : LiftsOn (fun s => f s.1.1 s.1.2 s.2) ((R.F.dom ×ˢ Set.univ) ×ˢ extAF R.w)

structure Chords (v : ℝ) (c : X → K → Inn) : Prop extends R.Notch v c where
  chord : ∀ x ∈ R.F.dom, ∀ t, Chord (R.F.plan x).p 0 (c x t)

theorem tuned (hx : x ∈ R.F.dom) : Tuned R.w (R.F.plan x).p R.T := by
  obtain ⟨lo, hi⟩ := (R.valid.family.plan x hx).tier
  exact ⟨by price [lo], by price [hi, R.valid.width_lo], R.valid.buffer⟩

theorem wide : Tuned R.w R.w R.T :=
  ⟨by price [R.cash], le_rfl, R.valid.buffer⟩

theorem venue {r} (hr : Tuned R.w r R.T) : Venue R.q R.w r R.T R.D where
  toTuned := hr
  good := R.worthy.toGood
  width := le_of_eq R.width.symm
  spin := R.worthy.spin_ne
  fee := by price [R.cash]
  buffer := R.buffer.mono (by price [R.cash])
  inverse := R.worthy.spin_cost.mono (by price [R.budget.low, R.cash])

structure Quiver (v : ℝ) (f : X → K → Inn) (k : X → Dials)
    (c : X → K → Inn) : Prop where
  pipe : R.Pipes v f
  knows : R.Knows v k
  even : ∀ x ∈ R.F.dom, EvenK (k x)
  chord : R.Chords v c

/-! ### Bell testing

We test any construction with three conditions on top of price:
lifts, equalities within a family, and arcs in that family. The
equalities we care about include periods and coincidences for
synchronized orbits; we abstract them as any equality respected
by all Bells.
-/

local macro "∀sound " A:ident ", " e:term : term =>
  `(∀ {$A B : Type} [Prices $A] [Arcs $A] [Reps $A B], $e)

structure Twin (x : X) (t : K) (y : X) (s : K) : Prop where
  left : x ∈ R.F.dom
  eq : ∀sound A, ∀ {v} {f : X → K → A}, R.Bell v f → f x t = f y s

structure Pathway (x : K → X) (t : K → K) : Prop where
  dom : Set.MapsTo x delta R.F.dom
  arc : ∀sound A, ∀ {v} {f : X → K → A}, R.Bell v f → Arc (fun z => f (x z) (t z))

theorem test_bell {A B : Type} [Prices A] [Arcs A] [Reps A B] {f : X → K → A}
    (hp : ∀ x ∈ R.F.dom, ∀ t, Price v (f x t))
    (hl : LiftsOn (Function.uncurry f) (R.F.dom ×ˢ Set.univ))
    (he : ∀ {x t y s}, R.Twin x t y s → f x t = f y s)
    (ha : ∀ {x t}, R.Pathway x t → Arc (fun z => f (x z) (t z))) :
    R.Bell v f := by
  refine ⟨⟨?_, hl, ?_⟩, ?_⟩
  · intro x hx
    refine ⟨hp _ hx, hl.comp ((LiftsOn.const x).pair .id) (fun _ _ => ⟨hx, trivial⟩), ?_, ?_⟩
    · intro t φ a b
      exact ha (x := fun _ => x) (t := φ)
        ⟨fun _ _ => hx, fun h => (h.rings.bell _ hx).hol t a b⟩
    · intro t i hi
      exact he ⟨hx, fun h => (h.rings.bell _ hx).period t i hi⟩
  · intro x u h t
    exact ha ⟨R.valid.family.mapsTo h, fun h' => h'.rings.arc h t⟩
  · intro x y r h
    funext t
    exact he ⟨(R.valid.sync h).left, fun h' => congrFun (h'.agree h) t⟩

/-! ### Song -/

variable {R} {f c : X → K → Inn} {k : X → Dials}

namespace Pipes
variable (h : R.Pipes v f)
include h

theorem mono (le : w ≤ v) : R.Pipes w f where
  pipe := h.pipe
  bound x hx t := fun _ hx' _ hx'' _ hn _ ha =>
    (h.bound x hx t _ hx' _ hx'' _ hn _ ha).mono (add_le_add_left le _)
  yaw := h.yaw
  lifts := h.lifts
  bell y hy := ⟨(h.bell y hy).rings.mono le, (h.bell y hy).agree⟩

theorem wide (hx : x ∈ R.F.dom) (t) : Pipe R.w R.w R.T (-2) (f x t) :=
  { h.pipe x hx t with wide := fun y hy _ => (h.pipe x hx t).reg.hol y hy }

theorem song_lifts : LiftsOn (fun s => Tip.song R.T (f s.1.1 s.1.2) s.2)
    ((R.F.dom ×ˢ Set.univ) ×ˢ punctured) :=
  lifts_song R.wide (f := Function.uncurry f)
    (fun _ hs => h.wide hs.1 _) (fun _ hs => h.bound _ hs.1 _) h.lifts

theorem song_bell (y) (hy : y ∈ punctured) :
    R.Bell v (fun x t => Tip.song R.T (f x t) y) := by
  refine R.test_bell ?_ (h.song_lifts.comp (.pair .id (.const y)) (fun _ hs => ⟨hs, hy⟩)) ?_ ?_
  · intro x hx t
    simpa using (h.wide hx t).price_song R.wide (h.bound x hx t) y hy
  · intro x t z s g
    exact congrFun ((h.wide g.left t).song_congr R.wide
      (fun _ hu => g.eq (h.bell _ hu))) y
  · intro x t g
    exact arc_song R.wide (f := fun z => f (x z) (t z))
      (fun _ hz => h.wide (g.dom hz) _) (fun _ hz => h.bound _ (g.dom hz) _)
      (fun _ hu => g.arc (h.bell _ hu)) y hy

theorem song : R.Chords v (fun x t => Tip.song R.T (f x t)) where
  chord x hx t := (h.pipe x hx t).chord_song (R.tuned hx)
  note x hx t := ((h.pipe x hx t).chord_song (R.tuned hx)).toNote
  bell := h.song_bell
  joint := h.song_lifts.comp
    ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).pair LiftsOn.id.snd.snd)
    (fun _ hs => ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩)

end Pipes

/-! ### Yaw -/

theorem rot_arc (hw : 0 ≤ w) {φ : K → K} (a : Arc φ)
    (b : Set.MapsTo φ delta (disc w 0)) (y : KV 4) :
    Arc (fun z => rot (φ z) y) :=
  hol_rot 0 (a.pair (.const y))
    (fun _ hz => ⟨High.mono (b hz) hw, trivial⟩)

theorem rot_in {y} (hy : y ∈ punctured) (hw : 0 ≤ w) {z}
    (hz : z ∈ disc w (0 : K)) : rot z y ∈ discAF w y := by
  obtain ⟨r, hr⟩ := exists_exact (show 0 < srad y from hy).ne'
  have a : Hol (fun t => rot t y - y) (disc 0 0) :=
    fun _ h g => (rot_arc le_rfl h g y).sub (.const _)
  have p (t : K) : Price r (rot t y - y) := by
    rw [← ktx_ksp (rot t y - y)]
    have er : Price r (srad (rot t y)) := by rw [srad_rot]; exact hr.price
    apply Price.ktx
    · change Price r (y 0 - y 0)
      rw [sub_self]; exact .zero
    · exact (price_srad_iff.mp er).sub (price_srad_iff.mp hr.price)
  have g := a.high_sub_disc (fun t _ => p t) (High.mono hz hw) mem_disc_self hz
  rw [rot_zero, sub_self, sub_zero] at g
  show High w ((srad y)⁻¹ • (rot z y - y))
  zprice [hr, g]

theorem turn_arc (hw : 0 ≤ w) {φ : K → K} (a : Arc φ)
    (b : Set.MapsTo φ delta (disc w 0)) (f : SS.Ten) (y) :
    Arc (fun z => SS.turnTen (φ z) f y) ↔ Arc (fun z => f (rot (φ z) y)) := by
  have h := hol_rotM 0 a (fun _ hz => High.mono (b hz) hw)
  have g : Arc (fun z => (rotM (φ z))ᵀ) :=
    h.linear (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap
  refine ⟨fun e => ((h.mul e).mul g).congr ?_, fun e => (g.mul e).mul h⟩
  intro z _
  have l : rotM (φ z) * (rotM (φ z))ᵀ = 1 := by
    rw [transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero]
  simp only [SS.turnTen]
  rw [← mul_assoc, ← mul_assoc, l, one_mul, mul_assoc, l, mul_one]

theorem yaw_point (z : K) (n : KS2) (a : Knob) :
    Knob.point n (SS.turnKnob z a) =
      (a.1 (KSph.toSph (ksp (rot z (ktx 0 n.1)))), a.2) := by
  rw [show ksp (rot z (ktx 0 n.1)) = (AxK.turn z n).1 from rfl, KSph.toSph_val_self]
  rfl

/-! ### Play -/

def recital (R : Room X) (f : X → K → Inn) (k : X → Dials) (c : X → K → Inn)
    (x : X) (t : K) : Answer :=
  play R.q R.w R.T (f x t) (k x (t / ftn)) (c x t)

namespace Quiver

variable (h : R.Quiver v f k c)
include h

theorem playable (hx : x ∈ R.F.dom) (t) :
    Playable R.w (R.F.plan x).p R.T (f x t) (k x (t / ftn)) (c x t) := by
  have g := h.knows.knows x hx
  refine ⟨h.pipe.pipe x hx t, ⟨⟨?_, fun n _ => g.hol _ n⟩, h.even x hx _⟩, h.chord.chord x hx t⟩
  exact (g.lifts.comp (.pair (.const (t / ftn)) .id) (fun _ _ => trivial)).fst

theorem wide (hx : x ∈ R.F.dom) (t) :
    Playable R.w R.w R.T (f x t) (k x (t / ftn)) (c x t) :=
  ⟨h.pipe.wide hx t, (h.playable hx t).screen,
    { h.chord.chord x hx t with toNote := (h.chord.note x hx t).mono (R.tuned hx).le }⟩

theorem price (hx : x ∈ R.F.dom) (t) : PlayPrice R.w v (f x t) (k x (t / ftn)) (c x t) :=
  ⟨h.pipe.bound x hx t, fun n => (h.knows.bell n).rings.price x hx t,
    fun y hy => by simpa using h.chord.price R.valid x hx t y hy⟩

theorem result (hx : x ∈ R.F.dom) (t) :
    Result R.q R.w (R.F.plan x).p R.T R.D (f x t) (k x (t / ftn)) (c x t)
      (R.recital f k c x t) :=
  (R.venue (R.tuned hx)).plays.result (h.playable hx t)

theorem rate (hx : x ∈ R.F.dom) (t) :
    AnswerPrice R.w (v - loss R.D) (R.recital f k c x t) :=
  (h.result hx t).price (h.price hx t)

theorem lifts :
    AnswerLifts R.w (R.F.dom ×ˢ Set.univ) (Function.uncurry (R.recital f k c)) := by
  refine (R.venue R.wide).plays.lifts (f := Function.uncurry f) (c := Function.uncurry c)
    (j := fun s => k s.1 (s.2 / ftn))
    (fun s hs => h.wide hs.1 s.2) (fun s hs => h.price hs.1 s.2) h.pipe.lifts ?_ ?_
  · exact h.knows.joint.comp
      (LiftsOn.id.fst.fst.pair
        ((LiftsOn.id.fst.snd.div (.const ftn) (fun _ _ => pm.ne')).pair LiftsOn.id.snd))
      (fun _ hs => hs.1.1)
  · exact h.chord.joint.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd))
      (fun _ hs => ⟨hs.1.1, hs.1.2, hs.2⟩)

theorem twin {x t y s} (g : R.Twin x t y s) :
    R.recital f k c x t = R.recital f k c y s := by
  have e : k x (t / ftn) = k y (s / ftn) :=
    Prod.ext (funext fun n => congrArg Prod.fst (g.eq (h.knows.bell n)))
      (congrArg (Prod.snd (α := K)) (g.eq (h.knows.bell (KSph.toSph 0))))
  unfold recital
  rw [← e]
  exact (R.venue R.wide).plays.congr (h.wide g.left t)
    (fun _ hu => g.eq (h.pipe.bell _ hu)) (fun _ hu => g.eq (h.chord.bell _ hu))

theorem arc {x t} (g : R.Pathway x t) :
    AnswerArc R.w (fun z => R.recital f k c (x z) (t z)) :=
  (R.venue R.wide).plays.arc
    (fun _ hz => h.wide (g.dom hz) _) (fun _ hz => h.price (g.dom hz) _)
    (fun _ hu => g.arc (h.pipe.bell _ hu)) (fun n => g.arc (h.knows.bell n))
    (fun _ hu => g.arc (h.chord.bell _ hu))

theorem yaw (hx : x ∈ R.F.dom) (t) {φ : K → K} (a : Arc φ)
    (b : Set.MapsTo φ delta (disc (R.F.plan x).p 0)) :
    AnswerArc R.w (fun z => (R.recital f k c x t).turn (φ z)) := by
  simp only [recital, ← (R.venue R.wide).plays.turn (h.wide hx t)]
  have n := (R.tuned hx).nonneg
  refine (R.venue R.wide).plays.arc (fun z _ => (h.wide hx t).turn R.wide (φ z))
    (fun z _ => (h.price hx t).turn R.wide.nonneg (φ z))
    (fun y hy => (turn_arc n a b _ y).mpr (h.pipe.yaw x hx t y hy a b)) ?_ ?_
  · intro m
    simp only [yaw_point]
    exact ((h.knows.knows x hx).yaw _ m a b).pair (.const _)
  · intro y hy
    exact (turn_arc n a b _ y).mpr ((h.chord.note x hx t).hol y hy (rot_arc n a b y)
      (fun _ hz => rot_in hy n (b hz)))

theorem metric :
    R.Root (v - loss R.D) (fun x t => (R.recital f k c x t).1) where
  ear x hx t := (h.result hx t).metric.toEar
  yaw x hx t y hy _ a b :=
    (turn_arc (R.tuned hx).nonneg a b _ y).mp ((h.yaw hx t a b).metric y hy)
  bell y hy := by
    refine R.test_bell ?_
      (h.lifts.metric.comp (.pair .id (.const y)) (fun _ hs => ⟨hs, hy⟩))
      (fun g => congrFun (congrArg Prod.fst (h.twin g)) y)
      (fun g => (h.arc g).metric y hy)
    intro x hx t
    simpa using (boundAF_iff (k := 0) R.wide.nonneg).mp
      (by simpa using (h.rate hx t).metric) y hy
  joint := h.lifts.metric.comp
    ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).pair LiftsOn.id.snd.snd)
    (fun _ hs => ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩)

theorem tilt : R.Bell (v - loss R.D) (fun x t => (R.recital f k c x t).2.2) :=
  R.test_bell (fun _ hx t => (h.rate hx t).tilt) h.lifts.tilt
    (fun g => congrArg (fun u => u.2.2) (h.twin g))
    (fun g => (h.arc g).tilt)

theorem knob_bell (n) :
    R.Bell (v - loss R.D) (fun x t => Knob.point n (R.recital f k c x t).2.1) :=
  R.test_bell (fun _ hx t => (h.rate hx t).knob n)
    (h.lifts.knob.comp (.pair .id (.const n)) (fun _ hs => ⟨hs, trivial⟩))
    (fun g => congrArg (fun u => Knob.point n u.2.1) (h.twin g))
    (fun g => (h.arc g).knob n)

theorem knob :
    R.Knows (v - loss R.D) (fun x T => (R.recital f k c x (ftn * T)).2.1) where
  knows x hx := {
    bell := by
      simp only [mul_div_cancel₀ _ pm.ne']
      exact fun n => (h.knob_bell n).rings.bell _ hx
    hol T n := (h.result hx _).knob.reg.hol n trivial
    lifts := h.lifts.knob.comp
      (((LiftsOn.const x).pair ((LiftsOn.const ftn).mul LiftsOn.id.fst)).pair LiftsOn.id.snd)
      (fun _ _ => ⟨⟨hx, trivial⟩, trivial⟩)
    yaw T n _ a b := by
      have u := (h.yaw hx (ftn * T) a b).knob n
      simp only [Answer.turn, yaw_point] at u
      exact u.fst
  }
  joint := h.lifts.knob.comp
    ((LiftsOn.id.fst.pair ((LiftsOn.const ftn).mul LiftsOn.id.snd.fst)).pair LiftsOn.id.snd.snd)
    (fun _ hs => ⟨⟨hs, trivial⟩, trivial⟩)
  arc g t n := by
    simp only [mul_div_cancel₀ _ pm.ne']
    exact (h.knob_bell n).rings.arc g t
  agree g := by
    funext T
    exact congrArg (fun u => u.2.1) (h.twin
      ⟨(R.valid.sync g).left, fun e => congrFun (e.agree g) (ftn * T)⟩)

end Quiver

end Room
end

/-! ## Tensor symmetries under radial splitting

Assembling profiles for the stationary and outer problems will
require tensor symmetry and spatial inversion symmetry. Radial
splitting and taking corners preserve these: on a radial line they
are just linear symmetries, possibly exchanging lines.
-/

open HearWork

inductive Flip | transpose | mirror

namespace Flip

def act : Flip → KV 4 → KV 4
  | .transpose => id
  | .mirror => parity

def dir : Flip → KS2 → KS2
  | .transpose => id
  | .mirror => (- ·)

def tensor : Flip → (KMat 4 4 →ₗ[K] KMat 4 4)
  | .transpose => (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap
  | .mirror =>
    { toFun := fun g => parityM * g * parityM
      map_add' := fun _ _ => by rw [mul_add, add_mul]
      map_smul' := fun _ _ => by simp }

variable (u : Flip) {y : KV 4}

@[simp] theorem time (y) : u.act y 0 = y 0 := by cases u <;> rfl

@[simp] theorem rad (y) : srad (u.act y) = srad y := by
  cases u
  · rfl
  · exact Band.srad_parity y

@[simp] theorem rho (y) : rhoDisk (u.act y) = rhoDisk y := by
  simp only [rho_eq, rad]

theorem dir_act (hy : y ∈ punctured) : rayDir (u.act y) = u.dir (rayDir y) := by
  cases u
  · rfl
  · have p : 0 < krad (space y) := srad_eq y ▸ hy
    have n : space y ≠ 0 := by intro h; simp [h] at p
    rw [act, dir, rayDir, space_parity, rayDir]
    apply Subtype.ext
    change _ = - (KSph.toSph (space y)).1
    rw [KSph.val_toSph n, KSph.val_toSph (neg_ne_zero.mpr n), krad_neg, smul_neg]

theorem dir_point (t : K) (n) (r : K) :
    ktx t (r • (u.dir n).1) = u.act (ktx t (r • n.1)) := by
  cases u
  · rfl
  · exact congrArg (ktx t) (smul_neg _ _)

end Flip

/-- Tensor symmetries: transpose, parity. -/
def Signature (f : Inn) (y : KV 4) : Prop :=
  ∀ u : Flip, u.tensor (f y) = f (u.act y)

namespace Signature

variable {f g : Inn} {y : KV 4}

theorem iff : Signature f y ↔ (f y).IsSymm ∧ EvenAt f y :=
  ⟨fun h => ⟨h .transpose, (h .mirror).symm⟩,
   fun h u => by cases u; exact h.1; exact h.2.symm⟩

theorem symm (h : Signature f y) : (f y).IsSymm := (iff.mp h).1
theorem even (h : Signature f y) : EvenAt f y := (iff.mp h).2

theorem add (h : Signature f y) (k : Signature g y) : Signature (fun y => f y + g y) y := by
  intro u
  rw [map_add, h, k]

theorem sub (h : Signature f y) (k : Signature g y) : Signature (fun y => f y - g y) y := by
  intro u
  rw [map_sub, h, k]

theorem smul (h : Signature f y) {a : KV 4 → K} (e : ∀ u : Flip, a (u.act y) = a y) :
    Signature (fun y => a y • f y) y := by
  intro u
  rw [map_smul, h, ← e u]

theorem truck {L} (h : Signature f y) (g : Outer.Truck.Good L) :
    Signature (fun z => L (f z)) y :=
  iff.mpr ⟨g.symm h.symm, (congrArg L h.even).trans (g.parity _)⟩

variable {r : ℝ} {P : K} {w : ℝ}

theorem extend [EarTheory] {k} (e : Ear w r P k f) (t : Tuned w r P)
    (h : ∀ y, 3 ≤ srad y → Signature f y) (hy : y ∈ extAF w) :
    Signature f y := by
  intro u
  have e' : Ear w r P k (fun y => f (u.act y)) := by
    cases u
    · exact e
    · simpa only [Tip.action, Matrix.neg_mulVec, Matrix.one_mulVec] using!
        e.comp_action t (Q := -1) (by simp)
  exact Ear.eqOn_closed t.nonneg' (e.linear u.tensor).reg e'.reg (fun y hy => h y hy u) hy

end Signature

end Encore

namespace Band.Hall

open Encore AxK HearWork
variable [BridgeTheory] [Neck.NeckTheory] [Neck.ExpansionTheory]

variable {R : Range} {j v D : ℝ} (h : Hall R j D)
include h

variable {f : LabTen} {t : K}

local notation "S" => R.P.s
local notation "localGap " => gapScale R.P.s ftn R.T j

theorem gap_pos (t) : 0 < localGap t :=
  div_pos (mul_pos pm (t_pos h.valid)) (b_pos h.valid t)

theorem cabin_act (u : Flip) (x) : toCabin ftn R.Q (u.act x) = u.act (toCabin ftn R.Q x) := by
  cases u
  · rfl
  · exact h.cabin_parity x

theorem signature_fore (hf : R.Full j v f)
    (he : ∀ θ x, x ∈ fieldSet ftn → Signature (f θ) x)
    (θ) {x} (hx : x ∈ fieldSet 0) :
    Signature (Hear.fore S j R.T f θ) x := by
  have hy : x ∈ punctured :=
    (pos_of_mul_pos_right (show 0 < 2 * srad x from rho_eq x ▸ hx.1) (by norm_num))
  have hp : 0 < xRat S j x := div_pos hx.1 (b_pos h.valid (x 0))
  intro u
  let n := rayDir x
  have g (ξ) (e : rayPt S j (x 0) n ξ ∈ fieldSet ftn) :
      u.tensor (ray S j f θ (x 0) n ξ) = ray S j f θ (x 0) (u.dir n) ξ := by
    rw [ray, ray, u.dir_point]
    exact he _ _ e u
  have a : xRat S j (u.act x) = xRat S j x := by simp [xRat]
  rw [Hear.fore, Hear.fore, ← rayDir, ← rayDir, u.time, u.dir_act hy, a]
  refine (neck_all hf.mantle h.valid θ (x 0) n).mute_map u.tensor
    (fun _ hb => g _ (ray_mem h.valid n hb).2) (h.gap_pos _) hp (fun hi => g _ ?_)
  rw [← ray_y h.valid (x 0) n hp, ray_self h.valid] at hi
  rw [ray_self h.valid]
  exact ⟨hx.1, (HearWork.far h.valid hx.1 hi).le, hx.2.2⟩

/-! ### Ray comparison with station lines -/

def lamp (Q : KMat 3 3) (t : K) (n : KS2) (r : K) :=
  toLab ftn Q (ktx (t / ftn) (r • n.1))

theorem flip_lamp (t n r) (u : Flip) : lamp R.Q t (u.dir n) r = u.act (lamp R.Q t n r) := by
  rw [lamp, lamp, u.dir_point]
  cases u
  · rfl
  · exact h.lab_parity _

local notation "bump " => (fun t => ftn / b R.P.s j t)

theorem lamp_ray (t) (n : KS2) :
    ∃ l, ∀ r, lamp R.Q t n r = rayPt S j t l (bump t * r) := by
  refine ⟨⟨R.Q *ᵥ n.1, ?_⟩, ?_⟩
  · rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      h.valid.axes.1, Matrix.one_mulVec]
    exact n.2
  intro r
  dsimp [lamp, rayPt]
  rw [h.ship.toLab_eq, ksp_ktx, temporal, mul_div_cancel₀ _ pm.ne', Matrix.mulVec_smul,
    smul_smul, ← mul_assoc, mul_div_cancel₀ _ (b_pos h.valid t).ne', div_mul_eq_mul_div]

local notation "stationary " => (fun (u : LabTen) t n η => station R.Q u t n (R.T / η))

theorem lamp_reflected (t n) :
    ∃ l, ∀ η, lamp R.Q t n (R.T / η) = rayPt S j t l (localGap t / η) := by
  obtain ⟨l, e⟩ := h.lamp_ray t n
  exact ⟨l, fun η => (e _).trans (congrArg _ (by dsimp [gapScale]; ring))⟩

theorem aft_neck (hf : R.Full j v f) (t n) :
    Neck.Both (localGap t) (stationary f t n) := by
  obtain ⟨l, e⟩ := h.lamp_reflected t n
  exact ((hf.mantle.neck t l).reflect (h.gap_pos t)).congr
    (fun η _ => congrArg (f 0) (e η).symm)

theorem aft_point (n) {r} (hr : 3 ≤ r)
    (hi : High 0 (localGap t / (R.T / r))) :
    lamp R.Q t n (R.T / (R.T / r)) ∈ fieldSet ftn := by
  obtain ⟨l, e⟩ := h.lamp_reflected t n
  rw [e]
  have hp : 0 < localGap t / (R.T / r) :=
    div_pos (h.gap_pos _) (div_pos (t_pos h.valid) (by linarith))
  refine ⟨by rw [ray_radius h.valid _ _ hp]; exact mul_pos (b_pos h.valid _) hp, ?_,
    tube_high (spot_high h.valid (by rw [ray_rat h.valid _ _ hp]; exact hi.price))⟩
  rw [ray_radius h.valid _ _ hp, gapScale, ← mul_div_assoc,
    mul_div_cancel₀ _ (b_pos h.valid t).ne', mul_div_assoc,
    div_div_cancel₀ (t_pos h.valid).ne', mul_comm 3]
  exact mul_le_mul_of_nonneg_left hr pm.le

theorem signature_aft (hf : R.Full j v f)
    (he : ∀ θ x, x ∈ fieldSet ftn → Signature (f θ) x)
    (t) {y} (hy : 3 ≤ srad y) :
    Signature (aft S j R.T R.Q f t) y := by
  intro u
  have hp : 0 < srad y := by linarith only [hy]
  let n := rayDir y
  have e : KSph.toSph (ksp (u.act y)) = u.dir n := u.dir_act hp
  rw [aft, aft, e, u.rad]
  have c (η) (ha : lamp R.Q t n (R.T / η) ∈ fieldSet ftn) :
      u.tensor (stationary f t n η) = stationary f t (u.dir n) η := by
    change u.tensor (f 0 (lamp _ _ _ _)) = f 0 (lamp _ _ _ _)
    rw [h.flip_lamp]
    exact he _ _ ha u
  obtain ⟨l, g⟩ := h.lamp_reflected t n
  exact (h.aft_neck hf t n).mute_map u.tensor
    (fun η hb => c η (by rw [g]; exact
      (ray_mem h.valid l (Neck.belt_reflect (h.gap_pos t) hb)).2))
    (h.gap_pos t) (div_pos (t_pos h.valid) hp)
    (fun hi => c _ (h.aft_point n hy hi))

theorem lamp_mem (t n) {r} (hr : r ∈ Neck.belt 0) : lamp R.Q t n r ∈ fieldSet 0 := by
  have p : 0 < bump t := div_pos pm (b_pos h.valid t)
  have b : Price 0 (bump t) := by
    dsimp; zprice [inv_b h.valid t, j_lt h.valid, h.valid.ceiling]
  obtain ⟨l, e⟩ := h.lamp_ray t n
  rw [e]
  refine (ray_mem h.valid l ?_).2
  simp only [gapScale, zero_mul, zero_div, Neck.mem_belt_zero]
  exact ⟨mul_pos p hr.1, by zprice [b, hr.2.1]⟩

theorem station_end (hf : R.Front j v f) (t n) : Neck.End (station R.Q f t n) := by
  obtain ⟨l, e⟩ := h.lamp_ray t n
  have b := hf.mantle.neck t l
  rw [gapScale, zero_mul, zero_div] at b
  have p : Price 0 (bump t) := by
    dsimp; zprice [inv_b h.valid t, j_lt h.valid, h.valid.ceiling]
  exact (b.scale_end (div_pos pm (b_pos h.valid t)) p).congr
    (fun r _ => congrArg (f 0) (e r).symm)

theorem corner_congr (hf : R.Front j v f) {g : LabTen}
    (e : Set.EqOn (f 0) (g 0) (fieldSet 0)) :
    corner R.Q f = corner R.Q g := by
  funext t y
  rw [corner, corner, (h.station_end hf t _).coeff_congr
    (g := station R.Q g t _) (fun _ hr => e (h.lamp_mem _ _ hr))]

theorem signature_corner (hf : R.Front j v f)
    (he : ∀ θ x, x ∈ fieldSet 0 → Signature (f θ) x)
    (t) {y} (hy : y ∈ punctured) :
    Signature (corner R.Q f t) y := by
  intro u
  let n := KSph.toSph (ksp y)
  have e : KSph.toSph (ksp (u.act y)) = u.dir n := u.dir_act hy
  have b := h.station_end hf t n
  rw [corner, corner, e, u.rad, ← b.coeff_linear]
  rw [(b.linear u.tensor).coeff_congr (g := station R.Q f t (u.dir n))]
  intro r hr
  change u.tensor (f 0 (lamp R.Q t n r)) = f 0 (lamp R.Q t (u.dir n) r)
  rw [h.flip_lamp]
  exact he _ _ (h.lamp_mem t n hr) u

end Band.Hall

/-! ## The correction algorithm

Given current state and score:

1. Split the bulk score into the two faces.
2. Find a common corner via the song.
3. Solve at the outer face.
4. Use the resulting corner to finish the stationary solve.
5. Join metric changes.
6. Apply the step recipe, including tilt correction and exact
   kinematics and wall conditions.

We define the algorithm here, and begin the verification (through
split, song). `Job` carries the family data as one argument
so we can access all the steps of this calculation with little notation.
-/

namespace Encore

open Kiosk Outer Tip

structure Task extends Booth where
  j : ℝ
  j' : ℝ
  w : ℝ
  target : Burden × WallTen

namespace Task
variable (B : Task)

def cast : LabTen :=
  fun θ x => rhoDisk x ^ 2 • B.target.1.1 θ x

def foil : LabTen :=
  Hear.fore B.s B.j B.T B.cast

def front : LabTen :=
  fun θ x => (rhoDisk x ^ 2)⁻¹ • B.foil θ x

def tail : Ch :=
  aft B.s B.j B.T B.b.Q B.cast

def beak : Ch :=
  fun t y => Truck.carry B.b.Q (B.tail t y)

def bill : Ch :=
  fun t y => srad y ^ (-2 : ℤ) • B.beak t y

def theme : Ch :=
  fun t => Tip.song B.T (B.bill t)

def forecast : LabTen :=
  feed B.j B.j' B.s B.σ B.b.Q B.G B.front B.target.2 B.theme

def chord : Ch :=
  fun t y => Truck.up B.b.Q (corner B.b.Q B.forecast t y)

def reply (t : K) : Answer :=
  play B.N.q B.w B.T (B.bill t) (B.target.1.2 (t / ftn)) (B.chord t)

def wood : Ch := fun t => (B.reply t).1

def key : Ch :=
  fun t y => Truck.down B.b.Q (B.wood t y)

def stitch : Stitch where
  forecast := B.forecast
  metric := Hear.join B.s B.j' B.T B.b.Q B.forecast B.key
  knob T := (B.reply (ftn * T)).2.1
  vel t := (B.reply t).2.2

end Task

def repair : Stride :=
  fun B j j' a task =>
    B.finish (B.patch j' a ((⟨B, j, j', B.N.q.width, task⟩ : Task).stitch))

variable {X Rx : Type} [Reps X Rx]

structure Job (R : Room X) where
  j : ℝ
  j' : ℝ
  v : ℝ
  a : Songbook X
  τ : Tune X
  state : R.State j a
  tall : R.Tall v
  score : R.Score j v τ
  compatible : R.Compatible a τ
  le : j < j'
  lt : j' < 15

namespace Job

variable {R : Room X} (J : Job R) {x : X}

def task (x : X) : Task := ⟨R.booth x, J.j, J.j', R.w, J.τ x⟩

def foil := fun x => (J.task x).foil
def front := fun x => (J.task x).front
def tail := fun x => (J.task x).tail
def beak := fun x => (J.task x).beak
def bill := fun x => (J.task x).bill
def theme := fun x => (J.task x).theme
def forecast := fun x => (J.task x).forecast
def chord := fun x => (J.task x).chord
def reply := fun x => (J.task x).reply
def wood := fun x => (J.task x).wood
def key := fun x => (J.task x).key
def stitch := fun x => (J.task x).stitch

theorem heat : Heat J.j' := ⟨J.state.heat.1.trans J.le.le, J.lt.le⟩

variable [HearTheory] [HearMatchTheory] [BridgeTheory]
  [Neck.NeckTheory] [Neck.ExpansionTheory]
  [AxK.Theory] [EarTheory] [FixTheory] [SongTheory]
  [ArcTheory] [BellTheory]

theorem scope : R.Valid J.j := R.scope J.state.heat
theorem hot : R.Valid J.j' := R.scope J.heat

theorem seat (hx : x ∈ R.F.dom) : Hall (R.range x) J.j R.D := R.hall J.state.heat hx

theorem target : R.Full J.j J.v (pitch 2 (strings J.τ)) := J.score.field.field

theorem target_at (hx : x ∈ R.F.dom) : (R.range x).Full J.j J.v (pitch 2 (strings J.τ) x) :=
  J.target.eval J.scope full _ hx

theorem signed (hx : x ∈ R.F.dom) (θ y) (hy : y ∈ fieldSet ftn) :
    Signature (pitch 2 (strings J.τ) x θ) y :=
  (Signature.iff.mpr ⟨J.score.field.symm x hx _ _ hy,
    Truck.invtT_iff.mp (J.score.field.invt x hx) θ y hy⟩).smul (by simp)

theorem pitch_front (x θ) {y} (hy : 0 < rhoDisk y) :
    pitch 2 J.front x θ y = J.foil x θ y :=
  smul_inv_smul₀ (pow_ne_zero _ hy.ne') _

theorem foil_field : R.Front J.j J.v J.foil := J.target.fore J.scope

theorem front_signature (hx : x ∈ R.F.dom) (θ y) (hy : y ∈ fieldSet 0) :
    Signature (J.front x θ) y :=
  ((J.seat hx).signature_fore (J.target_at hx) (J.signed hx) θ hy).smul (by simp)

theorem front_lyric : R.Lyric 0 J.j 2 J.v J.front where
  field := J.foil_field.congr J.scope Band.front (fun _ _ _ _ hy => (J.pitch_front _ _ hy.1.1).symm)
  symm _ h θ y k := (J.front_signature h θ y k).symm
  invt _ h := Truck.invtT_iff.mpr (fun θ y k => (J.front_signature h θ y k).even)

theorem tail_root : R.Root J.v J.tail := J.target.aft J.scope

theorem beak_root : R.Root J.v J.beak := (Truck.frame_carry J.scope).root J.tail_root

theorem bill_signature (hx : x ∈ R.F.dom) (t y) (hy : y ∈ extAF R.w) :
    Signature (J.bill x t) y :=
  ((Signature.extend (J.tail_root.ear x hx t) (R.tuned hx)
    (fun _ k => (J.seat hx).signature_aft (J.target_at hx) (J.signed hx) t k) hy).truck
    ((Truck.frame_carry J.scope).good hx)).smul (by simp)

theorem radius_large {w} (hw : 0 ≤ w) {y} (hy : y ∈ extAF w) : 1 ≤ srad y := by
  rcases hy with h|h
  · linarith only [h]
  · have d : -2 ≤ srad y - 3 := by kgrow [hw, h]
    linarith only [d]

theorem bill_bell (y) (hy : y ∈ extAF R.w) : R.Bell J.v (fun x t => J.bill x t y) := by
  let d := srad y ^ (-2 : ℤ)
  have p : Price 0 d := by
    show Price 0 (srad y ^ (-2 : ℤ))
    norm_num
    kgrow [radius_large R.wide.nonneg hy]
  have h := J.beak_root.bell y hy
  refine ⟨?_, fun r => funext (fun t => congrArg (d • ·) (congrFun (h.agree r) t))⟩
  simpa only [zero_add] using! (Rings.const p).smul h.rings

theorem bill_weight (x t y) (hy : 0 < srad y) :
    srad y ^ (2 : ℤ) • J.bill x t y = J.beak x t y := by
  change _ • (_ • _) = _
  rw [smul_smul, ← zpow_add₀ hy.ne', add_neg_cancel, zpow_zero, one_smul]
  rfl

theorem bill_eq : J.bill = fun x t y => srad y ^ (-2 : ℤ) • J.beak x t y := rfl

theorem bill_lifts {g : X → Ch} {v} (hg : R.Root v g) :
    LiftsOn (fun s => srad s.2 ^ (-2 : ℤ) • g s.1.1 s.1.2 s.2)
      ((R.F.dom ×ˢ Set.univ) ×ˢ extAF R.w) := by
  have a := ((Note.rad R.wide.nonneg (-2)).ear R.wide).reg.lifts
  exact (a.comp LiftsOn.id.snd (fun _ h => h.2)).smul
    (hg.joint.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd))
      (fun _ h => ⟨h.1.1, h.1.2, h.2⟩))

theorem pipes : R.Pipes J.v J.bill where
  pipe x hx t :=
    ⟨by simpa only [add_zero] using!
      (((Note.rad (R.tuned hx).nonneg (-2)).ear (R.tuned hx)).smul (J.beak_root.ear x hx t)),
      fun y hy => (J.bill_signature hx t y hy).symm,
      fun y hy => (J.bill_signature hx t y hy).even⟩
  bound x hx t := by
    have b := boundAF_iff (k := -2) (q := J.v) (f := J.bill x t) R.wide.nonneg
    norm_num at b
    refine b.mpr (fun y hy => ?_)
    have w := J.bill_weight x t y (one_pos.trans_le (radius_large R.wide.nonneg hy))
    rw [zpow_ofNat] at w
    rw [w]
    exact J.beak_root.price J.scope x hx t y hy
  yaw x hx t y hy := by
    simp only [bill, Task.bill, srad_rot]
    exact fun _ a b => (Arc.const (srad y ^ (-2 : ℤ))).smul (J.beak_root.yaw x hx t y hy a b)
  bell := J.bill_bell
  lifts := by rw [J.bill_eq]; exact bill_lifts J.beak_root

theorem song : R.Chords J.v J.theme := J.pipes.song

theorem input : Input R.toScope J.j J.v J.front (brass J.τ) J.theme where
  lyric := J.front_lyric
  hymn := J.score.hymn
  notch := J.song.toNotch
  symm x hx t := (J.song.chord x hx t).symm
  even x hx t := (J.song.chord x hx t).even

theorem foil_corner (hx : x ∈ R.F.dom) (t) {y} (hy : y ∈ punctured) :
    corner (R.Q x) (pitch 2 J.front x) t y = Ear.top R.T 0 (J.tail x t) y := by
  have hr := J.foil_field.eval J.scope Band.front _ hx
  change corner (R.range x).Q _ t y = _
  rw [← (J.seat hx).corner_congr hr (fun _ hp => (J.pitch_front _ _ hp.1).symm)]
  exact (J.target_at hx).corner_fore (J.seat hx).valid _ _ hy

theorem beak_corner (hx : x ∈ R.F.dom) (t) {y} (hy : y ∈ punctured) :
    Truck.carry (R.Q x) (corner (R.Q x) (pitch 2 J.front x) t y) =
      Ear.top R.T 0 (J.beak x t) y := by
  rw [J.foil_corner hx t hy]
  exact ((J.tail_root.ear x hx t).top_linear (R.tuned hx) (Truck.carry _) hy).symm

theorem bill_corner (hx : x ∈ R.F.dom) (t) {y} (hy : y ∈ punctured) :
    Truck.carry (R.Q x) (corner (R.Q x) (pitch 2 J.front x) t y) =
      srad y ^ (2 : ℕ) • Ear.top R.T (-2) (J.bill x t) y := by
  rw [J.beak_corner hx t hy, J.bill_eq]
  have ht := R.tuned hx
  have r := Note.rad ht.nonneg (-2)
  have e := (r.ear ht).top_smul (J.beak_root.ear x hx t) ht hy
  simp only [add_zero] at e
  rw [e, ← r.eq_top ht.nonneg ht.one_le hy, smul_smul, ← zpow_natCast,
    ← zpow_add₀ (show 0 < srad y from hy).ne']
  norm_num

end Job

theorem Reference.base {S : Scope X} {j G ω} (h : Reference S G ω) (hs : S.Valid j) :
    Outer.Base S j G :=
  ⟨hs, h.master, h.fast, h.centered, h.lapse, h.center⟩

namespace Job

variable {R : Room X} (J : Job R) {x : X}
variable [HearTheory] [HearMatchTheory] [BridgeTheory]
  [Neck.NeckTheory] [Neck.ExpansionTheory]
  [AxK.Theory] [EarTheory] [FixTheory] [SongTheory]
  [ArcTheory] [BellTheory] [OuterTheory]

abbrev playCost := J.v - Outer.loss R.k

theorem fed : Fed R.toScope J.j' J.v R.G J.front (brass J.τ) J.theme J.forecast :=
  OuterTheory.feeds (R.ref.base J.scope) J.le J.lt.le J.input

theorem base_field : R.Front J.j' J.playCost J.forecast :=
  J.fed.hold.field_zero

theorem forecast_signature (hx : x ∈ R.F.dom) (θ y) (hy : y ∈ fieldSet 0) :
    Signature (J.forecast x θ) y :=
  Signature.iff.mpr ⟨J.fed.hold.symm x hx _ _ hy,
    Truck.invtT_iff.mp (J.fed.hold.invt x hx) θ y hy⟩

theorem corner_signature (hx : x ∈ R.F.dom) (t) {y} (hy : y ∈ punctured) :
    Signature (corner (R.Q x) (J.forecast x) t) y :=
  ((J.seat hx).heat J.heat).signature_corner (J.base_field.eval J.hot Band.front _ hx)
    (J.forecast_signature hx) t hy

theorem notch : R.Notch J.playCost J.chord :=
  (Truck.frame_up J.hot).notch (J.base_field.mantle.notch J.hot)

theorem chord_signature (hx : x ∈ R.F.dom) (t) {y} (hy : y ∈ punctured) :
    Signature (J.chord x t) y :=
  (J.corner_signature hx t hy).truck ((Truck.frame_up J.hot).good hx)

theorem quiver : R.Quiver J.playCost J.bill (winds J.τ) J.chord where
  pipe := J.pipes.mono (by price [R.cash])
  knows := J.score.knows.mono (by price [R.cash])
  even := J.score.even
  chord := ⟨J.notch, fun x hx t => ⟨J.notch.note x hx t,
    fun _ hy => (J.chord_signature hx t hy).symm,
    fun _ hy => (J.chord_signature hx t hy).even⟩⟩

theorem result (hx : x ∈ R.F.dom) (t) :
    Result R.q R.w (R.F.plan x).p R.T R.D (J.bill x t) (winds J.τ x (t / ftn))
      (J.chord x t) (J.reply x t) := J.quiver.result hx t

abbrev d := R.reduced J.v

theorem spent : J.d ≤ J.playCost - Tip.loss R.D := by unfold Tip.loss; price [R.cash]

theorem field : R.Front J.j' J.d J.forecast := J.base_field.mono (by price [R.cash])

theorem wood_root : R.Root J.d J.wood :=
  J.quiver.metric.reprice J.hot (fun x hx t y hy =>
    (J.quiver.metric.price J.hot x hx t y hy).mono J.spent)

theorem key_root : R.Root J.d J.key :=
  (Truck.frame_down J.hot).root J.wood_root

theorem key_signature (hx : x ∈ R.F.dom) (t y) (hy : y ∈ extAF R.w) :
    Signature (J.key x t) y := by
  have g := (J.result hx t).metric
  exact (Signature.iff.mpr ⟨g.symm y hy, g.even y hy⟩).truck ((Truck.frame_down J.hot).good hx)

theorem key_corner (hx : x ∈ R.F.dom) (t) {y} (hy : y ∈ punctured) :
    Ear.top R.T 0 (J.key x t) y = corner (R.Q x) (J.forecast x) t y := by
  have e : Ear.top R.T 0 (J.wood x t) y = J.chord x t y := (J.result hx t).corner hy
  refine ((J.wood_root.ear _ hx t).top_linear (R.tuned hx) (Truck.down (R.Q x)) hy).trans ?_
  dsimp only
  rw [e]
  exact Truck.down_up (Truck.axes J.hot hx) _

theorem key_corner_signature (hx : x ∈ R.F.dom) (t) {y} (hy : y ∈ punctured) :
    Signature (Ear.top R.T 0 (J.key x t)) y := by
  intro u
  have hr : 0 < srad (u.act y) := by rw [u.rad]; exact hy
  rw [J.key_corner hx t hy, J.key_corner hx t hr]
  exact J.corner_signature hx t hy u

theorem signature (hx : x ∈ R.F.dom) (θ y) (hy : y ∈ fieldSet ftn) :
    Signature (piece J.stitch x θ) y := by
  have hr : 3 ≤ srad (toCabin ftn (R.Q x) y) := (J.seat hx).back_screen hy.2.1
  have hp : 0 < srad (toCabin ftn (R.Q x) y) := by linarith only [hr]
  change Signature (Hear.join _ _ _ (R.Q x) (J.forecast x) (J.key x) θ) y
  refine (J.forecast_signature hx θ y (back hy)).add
    (Signature.smul ?_ (by simp [mask, xRat]))
  intro u
  have e : toCabin ftn (R.Q x) (u.act y) = u.act (toCabin ftn (R.Q x) y) :=
    (J.seat hx).cabin_act ..
  simp only [inlay, u.time, e]
  exact (J.key_signature hx (y 0) _ (.inl hr)).sub (J.key_corner_signature hx (y 0) hp) u

theorem bulk : R.Lyric ftn J.j' 0 J.d (piece J.stitch) where
  field := by rw [pitch_zero]; exact J.field.join J.key_root J.hot
  symm _ hx θ y hy := (J.signature hx θ y hy).symm
  invt _ hx := Truck.invtT_iff.mpr (fun θ y hy => (J.signature hx θ y hy).even)

theorem off : R.Off (piece J.stitch - J.forecast) := by
  intro x hx θ y _ hr
  change Hear.join (R.F.strip x) J.j' R.T (R.Q x) (J.forecast x) (J.key x) θ y -
    J.forecast x θ y = 0
  have e : mask (R.F.strip x) J.j' y = 1 :=
    HearWork.mask_one (wall (J.hot.range x hx) hr)
  rw [Hear.join, e, sub_self, zero_smul, add_zero, sub_self]

theorem close : R.Out (J.d + Encore.part) (piece J.stitch - J.forecast) :=
  fun x hx θ y hy =>
    let b := J.seat hx
    (J.field.join_outer J.key_root J.hot x hx θ y
      (HearWork.field_thru (R.range x) _ (b.out hy)) (b.outer_y b.cost hy)).mono (by price [R.cash])

theorem knows : R.Knows J.d (button J.stitch) := J.quiver.knob.mono J.spent

theorem even (hx : x ∈ R.F.dom) : EvenK (button J.stitch x) :=
  fun T => (J.result hx (ftn * T)).knob.even

theorem fast : R.Bell J.d (vel J.stitch) :=
  ⟨J.quiver.tilt.rings.mono J.spent, J.quiver.tilt.agree⟩

theorem hold : R.Hold ftn J.j' 0 J.d R.G (pred J.stitch) :=
  (J.fed.hold.mono (by price [R.cash])).full J.hot

end Job
end Encore

/-!
## Compatibility and estimates of the correction algorithm

ADS qscreen. We check compatibility on both faces up to improved
price, and consequently that the solutions are accurate. For the
outer face we need the corner accuracy as well: initially this is
the stationary song; then we can replace this by the actual corner
provided by the outer face, without losing accuracy.

This verifies the correction step.
-/

namespace Encore

open Kiosk

variable {X Rx : Type} [Reps X Rx]

-- For arithmetic on scores (nested products)

set_option synthInstance.maxSize 256

variable [PhasePaletteTheory] [ToneTheory] [HearTheory]
  [BandTheory] [HearReelTheory] [Kin.BridgeTheory]

variable [WinderTheory] [BraceTheory] [LinearTheory] [WidthTheory]
  [BellTheory] [ArcTheory] [KmanTheory] [Neck.ExpansionTheory]
variable [Feedback] [RelayTheory] [CollarTheory]

open Tip
variable [HearMatchTheory] [OuterTheory] [AxK.Theory] [FixTheory] [EarTheory] [SongTheory]

variable [Neck.NeckTheory]
open Outer

namespace Job

variable {R : Room X} {v w : ℝ} {x : X}
variable (J : Job R)

abbrev cleared := J.v + lumen / 5

/-! ### The outer face -/

theorem aligned (hx : x ∈ R.F.dom) (θ y) (hy : y ∈ fieldSet ftn) :
    R.divB (bookG J.a) (strings J.τ) x θ y = 0 :=
  (J.compatible x hx).div θ y (field_shell ▸ hy)

theorem close_front (hx : x ∈ R.F.dom) (θ) {y} (hy : y ∈ outerBand R.D) :
    Price (J.v + lumen) (J.front x θ y - strings J.τ x θ y) := by
  have h := J.seat hx
  have e : Price (J.v + (life - 2 * R.D))
      (pitch 2 (strings J.τ) x θ y - J.foil x θ y) :=
    (J.target_at hx).gain_fore h.valid θ y (HearWork.field_thru _ _ (h.out hy))
      (h.outer_y h.cost hy)
  rw [← J.pitch_front x θ hy.2.1, pitch, pitch, ← smul_sub] at e
  rw [← neg_sub]
  zprice [e, hy.2.1, hy.2.2, R.cash]

theorem outer_div (hx : x ∈ R.F.dom) (θ y) (hy : y ∈ fieldSet 0) :
    Price J.cleared (pitch 3 (R.divB R.G J.front) x θ y) := by
  -- The weighted divergence is a profile at heat j;
  -- test where we have the margin estimates at heat 15.
  have m := (R.strike J.state.heat).tones Band.front
  have g := m.master_song R.ref.master R.rich_pos
  have d := (m.divB J.front_lyric g le_rfl (fun h => (h rfl).elim)).eval
    J.scope Band.front _ hx
  refine ((J.seat hx).test_hot_front d R.valid.heat (J.le.trans J.lt) ?_).price θ _ hy
  have base : R.Out lumen (R.G - bookG J.a) := by
    intro x hx θ y hy
    simpa only [neg_sub] using!
      (((J.state.bands x hx).outer θ y hy).mono (show lumen ≤ _ by price [R.cash])).neg
  have tag : R.Out (J.v - 2 * R.D) (strings J.τ) :=
    fun _ hx θ _ hy => J.score.outer hx θ hy

  have both : R.Out (J.v - 2 * R.D + lumen) (J.front - strings J.τ) :=
    fun _ hx θ _ hy => (J.close_front hx θ hy).mono (by price [R.cash])
  have h := R.valid.heat
  have l := J.state.heat.2
  have cmp := (R.tones h).divB_compare
    ((R.Gsong h).mono R.toll_le) (J.state.reheat h l).tollSong
    ((J.front_lyric.full J.scope).reheat J.scope full h l) (by decide)
    (J.score.reheat h l).field (by decide) base.half tag.half both.half
  intro φ z hz hi
  have hz' := (J.seat hx).out hz
  have e := cmp x hx φ z hz' hi
  simp only [Pi.sub_apply, J.aligned hx φ z hz', sub_zero] at e
  rw [pitch]
  zprice [R.cash, rho_price hz.1, e]

/-! ### Freezing time on the inner face -/

variable {T : K} {y : KV 4}

theorem bell_shift {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Cart A] [Reps A B] {f : X → K → A} (g : R.Bell v f)
    (hx : x ∈ R.F.dom) {t} (hs : Price 0 (t - T)) :
    Price (v + lumen / 4) (f x (ftn * t) - f x (ftn * T)) := by
  have h := g.rings.bell x hx
  have r := h.regularZ (R.valid.family.plan x hx)
  have e : Price life (ftn * t - ftn * T) := by rw [← mul_sub]; zprice [hs]
  exact ((r.hol (ftn * T) trivial).price_sub_disc (fun _ _ => h.price _)
    (e.high (by price [R.cash])) mem_disc_self e).mono (by price [R.cash])

theorem knob_shift {f} (g : R.Knows v f)
    (hx : x ∈ R.F.dom) {t} (hs : Price 0 (t - T)) :
    Price (v + lumen / 4) (f x t - f x T) := by
  have e n := bell_shift (g.bell n) hx hs
  simp only [mul_div_right_comm, div_self pm.ne', one_mul] at e
  exact ⟨fun n => (e n).fst, (e (KSph.toSph 0)).snd⟩

local notation "lab " => toLab ftn (Range.Q (R.range x))

theorem load_scale (hx : x ∈ R.F.dom) (y) :
    srad y ^ 2 • fromLoad (R.range x) (strings J.τ x) y =
      kZ (lab y) ^ 2 • Truck.carry (R.Q x) (pitch 2 (strings J.τ) x 0 (lab y)) := by
  rw [fromLoad_apply, wrap_tr, pitch, map_smul, (J.seat hx).rho_lab]
  dsimp only [Truck.carry, LinearMap.coe_mk, AddHom.coe_mk]
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  ring

theorem zsq (hx : x ∈ R.F.dom) (hy : y ∈ innerBand R.D) :
    Price (2 * (life - R.D)) (kZ (lab y) ^ 2 - 1) := by
  rw [show ∀ z : K, z ^ 2 - 1 = (z - 1) * (z + 1) by intros; ring]
  zprice [(R.seat hx).in_z hy, R.cash]

theorem smul_sub_self (r : K) (a : KMat 4 4) :
    r • a - a = (r - 1) • a := by rw [sub_smul, one_smul]

theorem bill_diag (hx : x ∈ R.F.dom) (hy : y ∈ innerBand R.D) :
    Price (J.v + lumen / 4)
      (fromLoad (R.range x) (strings J.τ x) y - J.bill x (ftn * y 0) y) := by
  have h := J.seat hx
  have p := ((Truck.frame_carry J.scope).good hx).price
    ((J.target_at hx).price 0 _ (h.into hy))
  have e := (J.target_at hx).gain_aft h.valid 0 (lab y)
    (HearWork.field_thru (R.range x) _ (h.into hy)) (h.inner_x hy)
  rw [inlay, h.ship.cabin_lab, h.time_lab] at e
  have r : 0 < srad y := by linarith only [hy.1]
  suffices z : Price (J.v + lumen / 4) (srad y ^ 2 •
      (fromLoad (R.range x) (strings J.τ x) y - J.bill x (ftn * y 0) y)) by
    zprice [r, inv_srad hy.1, z]
  rw [smul_sub, J.load_scale hx]
  have b := J.bill_weight x (ftn * y 0) y r
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast] at b
  rw [b]
  have d := ((Truck.frame_carry J.scope).good hx).price e
  rw [map_sub] at d
  refine Price.sub_trans ?_ (d.mono (by price [R.cash]))
  rw [smul_sub_self]
  zprice [p, zsq hx hy, R.cash]

theorem bill_short (hx : x ∈ R.F.dom) (hy : y ∈ innerBand R.D)
    (hs : Price 0 (y 0 - T)) :
    Price (J.v + lumen / 4)
      (fromLoad (R.range x) (strings J.τ x) y - J.bill x (ftn * T) y) :=
  (J.bill_diag hx hy).sub_trans (bell_shift (J.bill_bell y (.inl hy.1)) hx hs)

theorem bill_cost (hx : x ∈ R.F.dom) (t) :
    IP R.D J.v (J.bill x t) :=
  fun y hy => (J.bill_bell y (.inl hy.1)).rings.price x hx t

theorem wood_cost (hx : x ∈ R.F.dom) (t) :
    IP R.D J.d (J.wood x t) :=
  fun _ hy => J.wood_root.price J.hot x hx t _ (.inl hy.1)

theorem stitched (hx : x ∈ R.F.dom) (hy : y ∈ innerBand R.D) :
    Price (J.d + lumen / 4) (Truck.up (R.Q x) (piece J.stitch x 0 (lab y)) -
      J.wood x (ftn * y 0) y) := by
  have h := (J.seat hx).heat J.heat
  have b : toCabin ftn (R.Q x) (lab y) = y := h.ship.cabin_lab _
  have r : 0 < srad y := by linarith only [hy.1]
  have e : Price (J.d + lumen / 4)
      (piece J.stitch x 0 (lab y) - inlay (R.Q x) (J.key x) 0 (lab y)) := by
    refine J.field.join_inner J.key_root J.hot x hx 0 (lab y)
      (HearWork.field_thru (R.range x) _ (h.into hy)) ((h.inner_x hy).mono (by price [R.cash])) ?_
    rw [b, J.key_corner hx _ r, sub_self]
    exact .zero
  rw [inlay, h.time_lab, b] at e
  have d := ((Truck.frame_up J.hot).good hx).price e
  rw [map_sub] at d
  nth_rw 1 [← Truck.up_down (Truck.axes J.hot hx) (J.wood x (ftn * y 0) y)]
  exact d

theorem wood_diag (hx : x ∈ R.F.dom) (hy : y ∈ innerBand R.D) :
    Price (J.d + lumen / 4)
      (fromLab (R.range x) (piece J.stitch x) y - J.wood x (ftn * y 0) y) := by
  have c : Price (J.d + lumen / 4) (kZ (lab y) ^ 2 • J.wood x (ftn * y 0) y -
      J.wood x (ftn * y 0) y) := by
    rw [smul_sub_self]
    zprice [zsq hx hy, J.wood_cost hx (ftn * y 0) y hy, R.cash]
  have e := (J.stitched hx hy).sub_trans c.sub_symm
  have z := (J.seat hx).z_exact hy
  have d : Price (J.d + lumen / 4) (kZ (lab y) ^ 2 •
      (fromLab (R.range x) (piece J.stitch x) y - J.wood x (ftn * y 0) y)) := by
    rw [smul_sub, fromLab_apply, smul_inv_smul₀ (pow_ne_zero _ z.ne_zero)]
    exact e
  zprice [d, z]

theorem wood_short (hx : x ∈ R.F.dom) (hy : y ∈ innerBand R.D)
    (hs : Price 0 (y 0 - T)) :
    Price (J.d + lumen / 4)
      (fromLab (R.range x) (piece J.stitch x) y - J.wood x (ftn * T) y) :=
  (J.wood_diag hx hy).sub_trans (bell_shift (J.wood_root.bell y (.inl hy.1)) hx hs)

/-! ### Inner compatibility -/

/- Sentinel continuation across the screen. -/

open HearWork in
theorem across {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Cart A] [Reps A B] {f : KV 4 → A} {D : ℝ}
    (wd : 0 ≤ w) (base : 0 ≤ D) (hf : RegAF w f)
    (g : ∀ y ∈ innerBand D, Price v (f y))
    (hy : y ∈ extAF w) (hs : Price (-D) (srad y)) :
    Price v (f y) := by
  rcases hy with hy|hy
  · exact g y ⟨hy, hs⟩
  let n := rayDir y
  let l := HearWork.line (y 0) n
  have e : srad (l 6) = 3 := by
    have a : rhoDisk (l 6) = 6 := line_radius _ _ (by norm_num)
    rw [rho_eq] at a
    linarith only [a]
  have h : Hol (fun r => f (l r)) (disc w 6) := by
    intro z a b
    refine hf.hol (l 6) (.inl e.ge) (arc_line a _ n) (fun _ hz => ?_)
    change High w ((srad (l 6))⁻¹ • (l _ - l 6))
    rw [e]
    have d : l _ ∈ disc w (l 6) := line_disc _ _ (b hz)
    zprice [d]
  have p : rhoDisk y ∈ disc w 6 := by
    change High w (rhoDisk y - 6)
    rw [rho_eq, show ∀ r : K, 2 * r - 6 = 2 * (r - 3) by intros; ring]
    zprice [hy]

  rw [← line_self y]
  have t := throughSet_Icc (by norm_num : (6 : K) ≤ 8) (r := w) (by norm_num; zprice [wd])
  refine (t.through _ ⟨le_rfl, by norm_num⟩).price_of h ?_ _ p
  intro r hr
  apply g
  obtain ⟨lo, hi⟩ := hr.2
  have k : rhoDisk (l r) = r := line_radius _ _ (by linarith only [lo])
  rw [rho_eq] at k
  have d : 3 ≤ srad (l r) := by linarith only [lo, k]
  have b : srad (l r) ≤ 4 := by linarith only [hi, k]
  exact ⟨d, by kgrow [d, b, base]⟩

def divergence (x) (t) := EE.Spot.divDen R.q.g (J.bill x t)

theorem div_diag (hx : x ∈ R.F.dom) (hy : y ∈ innerBand R.D) :
    Price (J.v + lumen / 4 - Band.fee R.D)
      (J.divergence x (ftn * y 0) y) := by
  have p := J.pipes.wide hx (ftn * y 0)
  exact (J.state.wave hx).div (J.score.fullAt hx) (J.score.field.symm _ hx)
    (J.aligned hx) ⟨p.reg, p.symm⟩ (fun y hy _ => J.bill_cost hx _ y hy)
    (fun _ hy hs => (J.bill_short hx hy hs).sub_symm) y hy rfl

theorem div_ear (hx : x ∈ R.F.dom) (t) :
    Ear R.w R.w R.T (-3) (J.divergence x t) :=
  (J.pipes.wide hx t).div_ear R.wide ⟨R.worthy.toGood, R.width.ge⟩

theorem div_band (hx : x ∈ R.F.dom) (t) (y) (hy : y ∈ innerBand R.D) :
    Price (J.v + lumen / 4 - Band.fee R.D) (J.divergence x t y) := by
  let z := shiftT (t / ftn - y 0) y
  have e : srad z = srad y := srad_shiftT ..
  have hz : z ∈ innerBand R.D := ⟨e.symm ▸ hy.1, e.symm ▸ hy.2⟩
  have d := J.div_diag hx hz
  have a : z 0 = t / ftn := add_sub_cancel _ _
  rw [a, mul_div_cancel₀ _ pm.ne', show J.divergence x t z = J.divergence x t y from
    (J.div_ear hx t).sta _ (.inl hy.1) _] at d
  exact d

theorem inner_div (hx : x ∈ R.F.dom) (t) :
    BoundAF R.w 0 3 J.cleared (J.divergence x t) := by
  have d := J.div_ear hx t
  have s := d.sentinel (q := J.cleared) R.wide
  norm_num at s
  refine s (fun q hq => ⟨R.D / 2, by price [R.cash], ?_⟩)
  intro y hy ht
  have p : Price (-R.D) (srad y) := by
    zprice [ht, R.buffer, (one_pos.trans_le R.wide.one_le).ne', R.cash]
  have b := across R.wide.nonneg (by price [R.cash]) d.reg (J.div_band hx t) hy p
  zprice [b, p, hq, R.cash]

/-! ### Flux from charges -/

def freeze (x : X) (T : K) : Pair := (J.bill x (ftn * T), fun _ => winds J.τ x T)

/-- Stationary proxy. Wide and accurate on a short interval. -/
theorem freeze_wide (hx : x ∈ R.F.dom) (T) :
    Wide cycle R.q.width (J.freeze x T) := by
  have p := J.pipes.wide hx (ftn * T)
  have b := (J.quiver.wide hx (ftn * T)).screen.reg
  rw [mul_div_cancel_left₀ _ pm.ne'] at b
  rw [← R.width]
  exact BraceTheory.wide_station _ R.wide.nonneg p.reg p.sta p.symm b

def innerTask (x) := innerB ftn (R.Q x) (J.τ x).1

theorem freeze_short (hx : x ∈ R.F.dom) (T) :
    Short T (J.v + lumen / 4) (J.innerTask x - J.freeze x T) where
  bulk _ hy hs := J.bill_short hx ((J.seat hx).cabin_test hy) hs
  screen _ hs n :=
    let p := knob_shift J.score.knows hx hs
    ⟨p.fst n, p.snd⟩

theorem freeze_charge (hx : x ∈ R.F.dom) (T) :
    Price J.cleared (timeCharge (restPair R.q) (J.freeze x T) T) ∧
    Price J.cleared (axisCharge (restPair R.q) (J.freeze x T) T) := by
  have hw : Wide cycle R.q.width (J.innerTask x) := J.score.wide hx
  obtain ⟨-, l, h⟩ := (R.braceOps.lin (J.state.reliable hx) hw).lip R.braceOps.rest
    (J.freeze_wide hx T) (by price []) (.of_cost (J.state.rest hx) T)
    (.of_cost (J.score.cost_inner hx) T) (J.freeze_short hx T)

  have c : Kin.Compat (R.localPair J.a x) (J.innerTask x) := (J.compatible x hx).compat
  rw [c.time, zero_sub] at l
  rw [c.axis, zero_sub] at h
  constructor
  · zprice [l, R.cash]
  · zprice [h, R.cash]

theorem pair_zero (a : Knob) : Kin.pair a 0 = 0 := by simp [Kin.pair]

theorem time_rest (T) : dTime (fun _ => stand) T = 0 := by
  simp only [dTime, difZ_const]; rfl

theorem angular_rest : angular stand = 0 := by
  simp only [angular, stand, Pi.zero_apply, difZ_const]; rfl

theorem rest_time (x T) :
    timeCharge (restPair R.q) (J.freeze x T) T =
      Kin.flux R.q.g (J.bill x (ftn * T)) (fun _ => dt) T := by
  simp only [timeCharge, restPair, freeze, time_rest, pair_zero, difZ_const, add_zero, sub_zero]

theorem rest_axis (x T) :
    axisCharge (restPair R.q) (J.freeze x T) T =
      Kin.flux R.q.g (J.bill x (ftn * T)) AxK.axis T := by
  simp only [axisCharge, restPair, freeze, angular_rest, pair_zero, difZ_const, add_zero, sub_zero]

theorem ring_r (n) : srad (SS.ring 3 n) = 3 := by
  rw [SS.ring, srad_eq, HearWork.spatial, krad_smul, KSph.krad_val, mul_one]
  norm_num

theorem face_shift (T n) : Kin.face T n = shiftT T (SS.ring 3 n) := by
  rw [shiftT, SS.ring, HearWork.temporal, ksp_ktx, zero_add]
  rfl

theorem flux (hx : x ∈ R.F.dom) (t) (V : SS.Vec)
    (hv : ∀ y, StationaryAt V y) (T) :
    Kin.flux R.q.g (J.bill x t) V T = -2 * Tip.flux R.q.g (J.bill x t) V 3 := by
  have g (n) : R.q.g (shiftT T (SS.ring 3 n)) = R.q.g (SS.ring 3 n) :=
    (R.worthy.toric _ (.inl (ring_r n).ge)).time T
  have f (n) : J.bill x t (shiftT T (SS.ring 3 n)) = J.bill x t (SS.ring 3 n) :=
    (J.pipes.wide hx t).sta _ (.inl (ring_r n).ge) T
  simp only [Kin.flux, Tip.flux, Kin.conormal, face_shift, g, f, dr, srad_shiftT,
    ksp_shiftT, fun y => hv y T, neg_dotProduct, integralZ_neg]
  ring

theorem inner_compat (hx : x ∈ R.F.dom) (t) :
    Tip.Compat R.q R.w J.cleared (J.bill x t) := by
  obtain ⟨T, rfl⟩ : ∃ T, t = ftn * T := ⟨_, (mul_div_cancel₀ t pm.ne').symm⟩
  obtain ⟨a, b⟩ := J.freeze_charge hx T
  rw [J.rest_time, J.flux hx _ _ (fun _ _ => rfl)] at a
  rw [J.rest_axis, J.flux hx _ _ (fun _ _ => rfl)] at b
  exact ⟨J.inner_div hx _, by zprice [a], by zprice [b]⟩

/-! ### Solving -/

theorem theme_clear (hx : x ∈ R.F.dom) (t) :
    Tuneful R.T J.cleared (J.bill x t) (J.theme x t) :=
  (R.venue R.wide).tuneful_song (J.pipes.wide hx t) (J.inner_compat hx t)

theorem keys (hx : x ∈ R.F.dom) :
    Keys R.toScope J.cleared R.G J.front J.theme x where
  div := J.outer_div hx
  lapse t y hy := ((R.ref.lapse.item.price x hx).smul
    (J.song.price J.scope x hx t y hy)).mono (by price [R.cash])
  corner t y hy := by
    rw [J.bill_corner hx t hy, ← smul_sub]
    have h := J.theme_clear hx t y hy
    rw [neg_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast] at h
    exact h

theorem outer (hx : x ∈ R.F.dom) (θ y) (hy : y ∈ R.hotSet x) :
    Price (J.d + Encore.part)
      (R.linRes R.G J.forecast x θ y - strings J.τ x θ y) := by
  have h := R.hot_outer hx hy
  refine Price.sub_trans ?_ ((J.close_front hx θ h).mono (by price [R.cash]))
  have e := J.fed.error x hx (J.keys hx) θ y (back hy.1)
  simp only [pitch, Pi.sub_apply] at e
  zprice [e, h.2.1, h.2.2, R.cash]

theorem play_clear (hx : x ∈ R.F.dom) (t) :
    BoundAF R.w 0 2 (J.cleared - Tip.loss R.D)
      (chop R.q.g (J.reply x t).1 + Tip.tilt R.q (J.reply x t).2.2 - J.bill x t) := by
  obtain ⟨C, g⟩ := J.fed.corner x hx t
  let F := fun y => J.theme x t y + C
  have e : Set.EqOn (J.chord x t) F punctured := fun y hy => g y hy
  have r := J.quiver.playable hx t
  have k := (R.venue (R.tuned hx)).plays
  have d : J.reply x t =
      play R.q R.w R.T (J.bill x t) (winds J.τ x (t / ftn)) F :=
    k.congr r (fun _ _ => rfl) e
  rw [d]
  exact (k.result ⟨r.bulk, r.screen, r.corner.congr (R.tuned hx).nonneg e⟩).error
    (J.inner_compat hx t) ((J.theme_clear hx t).add_const (J.song.chord x hx t) C)

theorem inner (hx : x ∈ R.F.dom) (hy : y ∈ innerBand R.D) :
    Price (J.d + Encore.part)
      (chop R.q.g (J.wood x (ftn * y 0)) y + Tip.tilt R.q ((J.stitch x).vel (ftn * y 0)) y -
        fromLoad (R.range x) (strings J.τ x) y) := by
  have a : BoundAF R.w 0 (- ((-2 : ℤ) : ℝ)) (J.cleared - Tip.loss R.D)
      (chop R.q.g (J.wood x (ftn * y 0)) + Tip.tilt R.q ((J.stitch x).vel (ftn * y 0)) -
        J.bill x (ftn * y 0)) := by
    norm_num
    exact J.play_clear hx _

  have b := (boundAF_iff R.wide.nonneg).mp a y (.inl hy.1)
  simp only [Pi.add_apply, Pi.sub_apply, neg_neg] at b
  refine Price.sub_trans ?_ ((J.bill_diag hx hy).sub_symm.mono (by price [R.cash]))
  have p : 0 < srad y := by linarith only [hy.1]
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast] at b
  unfold Tip.loss at b
  zprice [b, p, inv_srad hy.1, R.cash]

theorem local_part (hx : x ∈ R.F.dom) (T) :
    ∃ H, R.Part x T J.d (J.τ x).1 (J.stitch x) H := by
  let t := ftn * T
  have h := J.result hx t
  have k := h.metric
  refine ⟨(J.wood x t, fun _ => (J.reply x t).2.1), ?_, ⟨k.reg, k.symm⟩, J.wood_cost hx t,
    fun y hy g => (J.wood_short hx hy g).mono (by price []),
    fun _ g => (knob_shift J.knows hx g).mono (by price []), ?_, ?_, ?_⟩
  · rw [← R.width]
    exact BraceTheory.wide_station _ R.wide.nonneg k.reg k.sta k.symm h.knob.reg
  · intro y hy e
    subst T
    exact J.inner hx hy
  · funext z
    change -(_ • clin R.q (J.reply x t).1 (J.reply x t).2.1 (z 0) _) = 0
    rw [h.clin, Pi.zero_apply, smul_zero, neg_zero]
  · exact (h.reply T).trans (congrArg _ (mul_div_cancel_left₀ T pm.ne'))

theorem pass : R.Pass J.j' J.v J.a J.τ J.stitch where
  bulk := J.bulk
  knows := J.knows
  even _ hx := J.even hx
  fast := J.fast
  part _ hx := J.local_part hx
  forecast := J.hold
  off := J.off
  close := J.close
  outer _ hx := J.outer hx
  wall := J.fed.mom
  toTall := J.tall
  state := J.state.reheat J.heat J.le.le
  reserve := J.lt
  score := J.score.reheat J.heat J.le.le

theorem step : R.Step J.j' J.v J.a (R.stride repair J.j J.j' J.a J.τ) J.τ := by
  suffices R.stride repair J.j J.j' J.a J.τ = R.next J.j' J.a J.stitch from
    this.symm ▸ J.pass.step
  have e (x) :
      (⟨R.booth x, J.j, J.j', (R.booth x).N.q.width, J.τ x⟩ : Task) = J.task x :=
    congrArg (fun w => (⟨R.booth x, J.j, J.j', w, J.τ x⟩ : Task)) R.width.symm
  funext x
  rw [Room.stride, repair, e]
  rfl

end Job

theorem strides : Strides repair where
  step {_ _ _ R j j' v a τ} h b c d l m :=
    (⟨j, j', v, a, τ, h, b, c, d, l, m⟩ : Job R).step

end Encore

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
