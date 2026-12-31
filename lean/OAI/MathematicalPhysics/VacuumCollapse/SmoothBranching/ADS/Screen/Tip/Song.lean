module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Fix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSS

/-!
# Stationary inner step

Solve for a stationary inner profile with a given bulk load and
screen work load, while allowing a tip velocity. This is the
one-time problem in ADS.

Two stages:

* `song`: pure indicial solution (the common corner), by the flat
  solver of degree zero. The obstruction is cleared thanks to the
  time component of compatibility.
* `play`: with any prescribed common corner satisfying the flat
  equation (it may for instance adjust stage one by a constant),
  solve the full stationary problem.

In each case the equation is up to an error controlled by
incompatibility (and prescribed corner error). This allows for
approximate bulk compatibility and for failures of the two
compatibility flux tests to vanish exactly: important in
applying the stationary solver to a slice of an actual spacetime
residual. The reply on the screen is exact.

For fixed pilot, exterior width and buffer radius, the solver is
otherwise uniform and linear.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK
open scoped Matrix

open Ext

/-- Conservative solver price loss at scale s. -/
def loss (s : ℝ) : ℝ := 10000 * s

section

variable [Zoom]

/-- Parameters. Use s to pay for annular width, buffer radius and
inverse spin all at once. -/
structure Venue (P : Pilot) (w p : ℝ) (T : K) (s : ℝ) : Prop extends Tuned w p T where
  good : P.Good
  width : P.width ≤ w
  spin : P.spin ≠ 0
  fee : w ≤ s
  buffer : Price (-s) T
  inverse : Price (-s) P.spin⁻¹

def song (T : K) (f : SS.Ten) : SS.Ten :=
  fix 0 (Ear.top T (-2) f)

/-- Price of incompatibility. Does not depend on the screen work load. -/
structure Compat (P : Pilot) (w e : ℝ) (f : SS.Ten) : Prop where
  div : BoundAF w 0 3 e (EE.Spot.divDen P.g f)
  time : Price e (flux P.g f (fun _ => dt) 3)
  axis : Price e (flux P.g f AxK.axis 3)

/-- Price of indicial residual for a prescribed corner c. -/
def Tuneful (T : K) (e : ℝ) (f c : SS.Ten) : Prop :=
  InTune (-2) e (chop level c - Ear.top T (-2) f)

/-- The three inputs: bulk f, screen j, corner c. -/
structure Playable (w p : ℝ) (T : K) (f : SS.Ten) (j : Knob) (c : SS.Ten) : Prop where
  bulk : Pipe w p T (-2) f
  screen : SS.KnobOK w j
  corner : Chord p 0 c

structure PlayPrice (w q : ℝ) (f : SS.Ten) (j : Knob) (c : SS.Ten) : Prop where
  bulk : BoundAF w 0 2 q f
  screen : ∀ n, Price q (j.point n)
  corner : InTune 0 q c

/-- Metric adjustment, knob adjustment, tilt velocity. -/
abbrev Answer := SS.Ten × Knob × KV 2

def Answer.turn (z : K) (u : Answer) : Answer :=
  (SS.turnTen z u.1, SS.turnKnob z u.2.1, rot2 (-z) u.2.2)

structure AnswerPrice (w q : ℝ) (u : Answer) : Prop where
  metric : BoundAF w 0 0 q u.1
  knob : ∀ n, Price q (u.2.1.point n)
  tilt : Price q u.2.2

structure Result (P : Pilot) (w p : ℝ) (T : K) (s : ℝ) (f : SS.Ten) (j : Knob)
    (c : SS.Ten) (u : Answer) : Prop where
  metric : Pipe w p T 0 u.1
  corner : Set.EqOn (Ear.top T 0 u.1) c punctured
  knob : SS.KnobOK w u.2.1
  clin : ∀ t, Kin.clin P u.1 u.2.1 t = 0
  reply : ∀ t, Kin.reply P u.1 u.2.1 t = j
  price {q} : PlayPrice w q f j c → AnswerPrice w (q - loss s) u
  error {e} : Compat P w e f → Tuneful T e f c →
    BoundAF w 0 2 (e - loss s) (chop P.g u.1 + tilt P u.2.2 - f)

structure AnswerLifts {X R : Type} [Reps X R] (w : ℝ) (U : Set X) (u : X → Answer) : Prop where
  metric : LiftsOn (fun v => (u v.1).1 v.2) (U ×ˢ extAF w)
  knob : LiftsOn (fun v => (u v.1).2.1.point v.2) (U ×ˢ Set.univ)
  tilt : LiftsOn (fun v => (u v).2.2) U

structure AnswerArc (w : ℝ) (u : K → Answer) : Prop where
  metric : ∀ x ∈ extAF w, Arc (fun t => (u t).1 x)
  knob : ∀ n, Arc (fun t => (u t).2.1.point n)
  tilt : Arc (fun t => (u t).2.2)

/-- Laws for the stationary stage-two solver in a venue. -/
structure Plays (P : Pilot) (w p : ℝ) (T : K) (s : ℝ)
    (S : SS.Ten → Knob → SS.Ten → Answer) : Prop where
  result {f j c} : Playable w p T f j c → Result P w p T s f j c (S f j c)
  congr {f f' j c c'} : Playable w p T f j c →
    Set.EqOn f f' (extAF w) → Set.EqOn c c' punctured → S f j c = S f' j c'
  add {f f' j j' c c'} : Playable w p T f j c → Playable w p T f' j' c' →
    S (f+f') (j+j') (c+c') = S f j c + S f' j' c'
  smul {f j c} : Playable w p T f j c → ∀ a : K, S (a • f) (a • j) (a • c) = a • S f j c
  turn {f j c} : Playable w p T f j c → ∀ z,
    S (SS.turnTen z f) (SS.turnKnob z j) (SS.turnTen z c) = (S f j c).turn z
  lifts : ∀page X, ∀ {U : Set X} {f : X → SS.Ten} {j : X → Knob} {c : X → SS.Ten} {q},
    (∀ u ∈ U, Playable w p T (f u) (j u) (c u)) →
    (∀ u ∈ U, PlayPrice w q (f u) (j u) (c u)) →
    LiftsOn (Function.uncurry f) (U ×ˢ extAF w) →
    LiftsOn (fun v => (j v.1).point v.2) (U ×ˢ Set.univ) →
    LiftsOn (Function.uncurry c) (U ×ˢ punctured) →
    AnswerLifts w U (fun u => S (f u) (j u) (c u))
  arc {f : K → SS.Ten} {j : K → Knob} {c : K → SS.Ten} {q} :
    (∀ t ∈ delta, Playable w p T (f t) (j t) (c t)) →
    (∀ t ∈ delta, PlayPrice w q (f t) (j t) (c t)) →
    (∀ x ∈ extAF w, Arc (fun t => f t x)) →
    (∀ n, Arc (fun t => (j t).point n)) →
    (∀ x ∈ punctured, Arc (fun t => c t x)) →
    AnswerArc w (fun t => S (f t) (j t) (c t))

def play (P : Pilot) (w : ℝ) (T : K) : SS.Ten → Knob → SS.Ten → Answer :=
  Classical.epsilon (fun S => ∀ {p s}, Venue P w p T s → Plays P w p T s S)

end

class SongTheory : Prop where
  tuneful_song : ∀ [Zoom] {P : Pilot} {w p T s f e},
    Venue P w p T s → Pipe w p T (-2) f → Compat P w e f → Tuneful T e f (song T f)
  plays : ∀ [Zoom] {P : Pilot} {w p T s}, Venue P w p T s → Plays P w p T s (play P w T)

  -- Operator interface
  chord_top : ∀ [Zoom] {w p T k f},
    Pipe w p T k f → Tuned w p T → Chord p k (Ear.top T k f)
  turn : ∀ [Zoom] {w p T k f},
    Pipe w p T k f → Tuned w p T → ∀ z, Pipe w p T k (SS.turnTen z f)
  top_turn : ∀ [Zoom] {w p T k f},
    Pipe w p T k f → Tuned w p T → ∀ z,
    Set.EqOn (Ear.top T k (SS.turnTen z f)) (SS.turnTen z (Ear.top T k f)) punctured
  chopped : ∀ [Zoom] {P : Pilot} {w p T k h},
    Pipe w p T k h → Tuned w p T → SS.Okay P w →
    Pipe w p T (k-2) (chop P.g h)
  top_chop : ∀ [Zoom] {P : Pilot} {w p T k h},
    Pipe w p T k h → Tuned w p T → SS.Okay P w →
    Set.EqOn (Ear.top T (k-2) (chop P.g h)) (chop level (Ear.top T k h)) punctured
  div_ear : ∀ [Zoom] {P : Pilot} {w p T k f},
    Pipe w p T k f → Tuned w p T → SS.Okay P w →
    Ear w p T (k-1) (EE.Spot.divDen P.g f)
  top_div : ∀ [Zoom] {P : Pilot} {w p T k f},
    Pipe w p T k f → Tuned w p T → SS.Okay P w →
    Set.EqOn (Ear.top T (k-1) (EE.Spot.divDen P.g f))
      (EE.Spot.divDen level (Ear.top T k f)) punctured

  playable_turn : ∀ [Zoom] {w p T f j c},
    Playable w p T f j c → Tuned w p T → ∀ z,
    Playable w p T (SS.turnTen z f) (SS.turnKnob z j) (SS.turnTen z c)
  playPrice_turn : ∀ [Zoom] {w q f j c},
    PlayPrice w q f j c → 0 ≤ w → ∀ z,
    PlayPrice w q (SS.turnTen z f) (SS.turnKnob z j) (SS.turnTen z c)
  playable_sub : ∀ [Zoom] {w p T f f' j j' c c'},
    Playable w p T f j c → Playable w p T f' j' c' →
    Playable w p T (f-f') (j-j') (c-c')

namespace Venue
export SongTheory (tuneful_song plays)
end Venue

alias Playable.turn := SongTheory.playable_turn
alias PlayPrice.turn := SongTheory.playPrice_turn
alias Playable.sub := SongTheory.playable_sub

variable [Zoom] {P : Pilot} {w p s : ℝ} {T : K} {k : ℤ} {f g : SS.Ten}

namespace Pipe
export SongTheory (chord_top turn top_turn chopped top_chop div_ear top_div)

variable [EarTheory]

lemma zero : Pipe w p T k 0 :=
  ⟨Ear.zero, fun _ _ => Matrix.isSymm_zero, by simp [EvenAt]⟩

lemma smul (hf : Pipe w p T k f) (c : K) : Pipe w p T k (c • f) := by
  refine ⟨hf.const_smul c, fun x hx => (hf.symm x hx).smul c, ?_⟩
  intro x hx
  simp only [EvenAt, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg _ (hf.even x hx)

lemma neg (hf : Pipe w p T k f) : Pipe w p T k (-f) := by simpa using hf.smul (-1)

lemma add (hf : Pipe w p T k f) (hg : Pipe w p T k g) : Pipe w p T k (f+g) := by
  refine ⟨hf.toEar.add hg.toEar, fun x hx => (hf.symm x hx).add (hg.symm x hx), ?_⟩
  intro x hx
  simp only [EvenAt, Pi.add_apply, mul_add, add_mul]
  exact congrArg₂ _ (hf.even x hx) (hg.even x hx)

lemma sub (hf : Pipe w p T k f) (hg : Pipe w p T k g) : Pipe w p T k (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma congr (hf : Pipe w p T k f) (hp : Tuned w p T) (e : Set.EqOn f g (extAF w)) : Pipe w p T k g := by
  refine ⟨hf.toEar.congr hp e, ?_, ?_⟩
  · intro x hx
    rw [← e hx]
    exact hf.symm x hx
  intro x hx
  have hx' : parity x ∈ (extAF w) := by simpa [extAF, parity, srad] using hx
  unfold EvenAt
  rw [← e hx', ← e hx]
  exact hf.even x hx

end Pipe

/-! ### Derived stage-one API -/

variable [FixTheory] [SongTheory]

namespace Pipe

lemma chord_song (hf : Pipe w p T (-2) f) (ht : Tuned w p T) : Chord p 0 (song T f) :=
  (fixed ht.nonneg le_rfl).good (hf.chord_top ht)

lemma song_turn (hf : Pipe w p T (-2) f) (ht : Tuned w p T) (z : K) :
    song T (SS.turnTen z f) = SS.turnTen z (song T f) := by
  have hs := fixed ht.nonneg le_rfl
  unfold song
  rw [hs.congr ((hf.turn ht z).chord_top ht) (hf.top_turn ht z), hs.turn (hf.chord_top ht) rfl]

variable [EarTheory]

lemma price_song (hf : Pipe w p T (-2) f) (ht : Tuned w p T)
    {q} (hq : BoundAF w 0 2 q f) : InTune 0 q (song T f) :=
  (fixed ht.nonneg le_rfl).price (hf.chord_top ht) (hf.price_top ht (by simpa))

lemma song_congr (hf : Pipe w p T (-2) f) (ht : Tuned w p T)
    (e : Set.EqOn f g (extAF w)) : song T f = song T g :=
  (fixed ht.nonneg le_rfl).congr (hf.chord_top ht) (hf.top_congr ht e)

lemma song_add (hf : Pipe w p T (-2) f) (hg : Pipe w p T (-2) g) (ht : Tuned w p T) :
    song T (f+g) = song T f + song T g :=
  let hs := fixed ht.nonneg le_rfl
  (hs.congr ((hf.add hg).chord_top ht) (hf.top_add hg.toEar ht)).trans
    (hs.add (hf.chord_top ht) (hg.chord_top ht))

lemma song_smul (hf : Pipe w p T (-2) f) (ht : Tuned w p T) (a : K) :
    song T (a • f) = a • song T f :=
  let hs := fixed ht.nonneg le_rfl
  (hs.congr ((hf.smul a).chord_top ht) (hf.top_linear ht (a • LinearMap.id))).trans
    (hs.smul (hf.chord_top ht) a)

lemma song_sub (hf : Pipe w p T (-2) f) (hg : Pipe w p T (-2) g) (ht : Tuned w p T) :
    song T (f-g) = song T f - song T g := by
  rw [sub_eq_add_neg, hf.song_add hg.neg ht, ← neg_one_smul K g, hg.song_smul ht,
    neg_one_smul, sub_eq_add_neg]

end Pipe

section
variable [EarTheory]

lemma lifts_song {X R : Type} [Reps X R] {U : Set X} {f : X → SS.Ten} {q}
    (ht : Tuned w p T) (hf : ∀ u ∈ U, Pipe w p T (-2) (f u))
    (hq : ∀ u ∈ U, BoundAF w 0 2 q (f u))
    (hl : LiftsOn (Function.uncurry f) (U ×ˢ extAF w)) :
    LiftsOn (fun v => song T (f v.1) v.2) (U ×ˢ punctured) :=
  (fixed ht.nonneg le_rfl).lifts
    (fun u hu => (hf u hu).chord_top ht)
    (fun u hu => (hf u hu).price_top (q := q) ht (by simpa using hq u hu))
    (Ear.lifts_top ht (fun u hu => (hf u hu).toEar) hl)

lemma arc_song {f : K → SS.Ten} {q}
    (ht : Tuned w p T) (hf : ∀ t ∈ delta, Pipe w p T (-2) (f t))
    (hq : ∀ t ∈ delta, BoundAF w 0 2 q (f t))
    (ha : ∀ x ∈ extAF w, Arc (fun t => f t x)) :
    ∀ x ∈ punctured, Arc (fun t => song T (f t) x) :=
  (fixed ht.nonneg le_rfl).arc
    (fun u hu => (hf u hu).chord_top ht)
    (fun u hu => (hf u hu).price_top (q := q) ht (by simpa using hq u hu))
    (Ear.arc_top ht (fun u hu => (hf u hu).toEar) ha)

end

omit [SongTheory] in
/-- Variance in the prescribed corner by a constant is free. -/
lemma Tuneful.add_const [EarTheory] {e c} (h : Tuneful T e f c)
    (hc : Chord p 0 c) (C : KMat 4 4) :
    Tuneful T e f (fun y => c y + C) := by
  intro x hx
  rw [Pi.sub_apply, chop_add_const C (hc.holAt x hx)]
  exact h x hx

omit [FixTheory] in
lemma Plays.sub {S : SS.Ten → Knob → SS.Ten → Answer} (hs : Plays P w p T s S)
    {j j' : Knob} {c c' : SS.Ten} (hf : Playable w p T f j c)
    (hg : Playable w p T g j' c') :
    S (f-g) (j-j') (c-c') = S f j c - S g j' c' := by
  rw [eq_sub_iff_add_eq, ← hs.add (hf.sub hg) hg, sub_add_cancel, sub_add_cancel, sub_add_cancel]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip
