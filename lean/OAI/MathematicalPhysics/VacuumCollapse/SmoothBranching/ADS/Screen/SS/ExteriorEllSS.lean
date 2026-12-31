module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllSSOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.KinMsg

/-!
# Stationary screen square solve

On an AF pilot, solve the stationary linearized equations for an inversion-even
decayer. See ADS. This is the gauge-penalized version, made
invertible by adding four rows fixing the gauge and four columns modifying the
gauge trace. Both use the Schwarzschild Killing fields. Compatibility (divergence
and relative-motion tests) implies these four extra unknowns and the gauge
vanish. Also estimates when compatibility is only approximate.

In this formulation `App` is the second-order bulk operator, `clin` the
kinematic screen row, `reply` the work row (includes mean-curvature equation),
and `B` the gauge. Unknowns:

* a decaying symmetric two-tensor (stationary),
* a screen adjustment (time independent, even),
* four scalars.

Use `SS.step` with pure bulk and screen work loads.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK
open scoped Matrix

section

variable [Zoom]

structure KnobOK (w : ℝ) (b : Knob) : Prop where
  reg : RegularZ w b.1 Set.univ
  even : ∀ n, b.1 (-n) = b.1 n

def BoundK (k : ℕ) (q : ℝ) (b : Knob) : Prop :=
  BoundS k q b.1 ∧ Price q b.2

def turnKnob (z : K) (b : Knob) : Knob :=
  (fun n => b.1 (turn z n), b.2)

/-- Loads for the square system. -/
structure Load where
  bulk : Ten
  kin : KS2 → KMat 4 4
  work : Knob
  gauge : KS2 → KV 4
  test : KV 4

structure Load.Bound (w q : ℝ) (f : Load) : Prop where
  bulk : BoundAF w 0 2.8 q f.bulk
  kin : BoundS 2 q f.kin
  work : BoundK 1 q f.work
  gauge : BoundS 1 q f.gauge
  test : Price q f.test

structure Load.OK (w : ℝ) (f : Load) : Prop where
  bulk : TenOK w f.bulk
  decay : ∃ q, BoundAF w 0 2.8 q f.bulk
  work : KnobOK w f.work
  reg_kin : RegularZ w f.kin Set.univ
  symm_kin : ∀ n, (f.kin n).IsSymm
  cut_kin : ∀ n, Kin.cut n (f.kin n) = f.kin n
  even_kin : ∀ n, f.kin (-n) = parityM * f.kin n * parityM
  reg_gauge : RegularZ w f.gauge Set.univ
  even_gauge : ∀ n, f.gauge (-n) = parity (f.gauge n)

/-- Solution. -/
structure Shot where
  h : Ten
  b : Knob
  c : KV 4

instance : Inhabited Shot := ⟨⟨0,0,0⟩⟩

structure Shot.OK (w : ℝ) (u : Shot) : Prop where
  h : TenOK w u.h
  decay : ∃ q, BoundAF w 0 0.8 q u.h
  b : KnobOK w u.b

structure Shot.Bound (w q : ℝ) (u : Shot) : Prop where
  h : BoundAF w 2 0.8 q u.h
  b : BoundK 2 q u.b
  c : Price q u.c

structure Shot.Same (w : ℝ) (u v : Shot) : Prop where
  h : Set.EqOn u.h v.h (extAF w)
  b : u.b = v.b
  c : u.c = v.c

structure Solves (p : Pilot) (w : ℝ) (f : Load) (u : Shot) : Prop extends u.OK w where
  eq_bulk : Set.EqOn (App p u.h) f.bulk (extAF w)
  eq_kin : ∀ T, Kin.clin p u.h u.b T = f.kin
  eq_work : ∀ T, Kin.reply p u.h u.b T = f.work
  eq_gauge : ∀ n, B p u.h (ring 3 n) - post u.c n = f.gauge n
  eq_test : dial u.h = f.test

def seek (p : Pilot) (w : ℝ) (f : Load) : Shot :=
  Classical.epsilon (Solves p w f)

def source (f : Ten) (j : Knob) : Load := ⟨f, 0, j, 0, 0⟩

/-- Square solve with specified bulk and work data (the remaining rows set to zero). -/
def step (p : Pilot) (w : ℝ) (f : Ten) (j : Knob) : Shot :=
  seek p w (source f j)

/-! ### Families -/

variable {I R : Type} [Reps I R]

structure Load.Lifts (w : ℝ) (s : Set I) (f : I → Load) : Prop where
  bulk : LiftsOn (fun a => (f a.1).bulk a.2) (s ×ˢ extAF w)
  kin : LiftsOn (fun a => (f a.1).kin a.2) (s ×ˢ Set.univ)
  work : LiftsOn (fun a => (f a.1).work.point a.2) (s ×ˢ Set.univ)
  gauge : LiftsOn (fun a => (f a.1).gauge a.2) (s ×ˢ Set.univ)
  test : LiftsOn (fun i => (f i).test) s

structure Shot.Lifts (w : ℝ) (s : Set I) (u : I → Shot) : Prop where
  h : LiftsOn (fun a => (u a.1).h a.2) (s ×ˢ extAF w)
  b : LiftsOn (fun a => (u a.1).b.point a.2) (s ×ˢ Set.univ)
  c : LiftsOn (fun i => (u i).c) s

structure Load.Moves (w : ℝ) (f : K → Load) : Prop where
  bulk : ∀ x ∈ extAF w, Arc (fun t => (f t).bulk x)
  kin : ∀ n, Arc (fun t => (f t).kin n)
  work : ∀ n, Arc (fun t => (f t).work.point n)
  gauge : ∀ n, Arc (fun t => (f t).gauge n)
  test : Arc (fun t => (f t).test)

structure Shot.Moves (w : ℝ) (u : K → Shot) : Prop where
  h : ∀ x ∈ extAF w, Arc (fun t => (u t).h x)
  b : ∀ n, Arc (fun t => (u t).b.point n)
  c : Arc (fun t => (u t).c)

/-! ### Symmetries, linearity -/

def Load.turn (z : K) (f : Load) : Load where
  bulk := turnTen z f.bulk
  kin n := (rotM z)ᵀ * f.kin (AxK.turn z n) * rotM z
  work := turnKnob z f.work
  gauge n := (rotM z)ᵀ *ᵥ f.gauge (AxK.turn z n)
  test := (rotM z)ᵀ *ᵥ f.test

def Shot.turn (z : K) (u : Shot) : Shot where
  h := turnTen z u.h
  b := turnKnob z u.b
  c := (rotM z)ᵀ *ᵥ u.c

instance : Add Load :=
  ⟨fun f g => ⟨f.bulk + g.bulk, f.kin + g.kin, f.work + g.work, f.gauge + g.gauge, f.test + g.test⟩⟩
instance : SMul K Load :=
  ⟨fun c f => ⟨c • f.bulk, c • f.kin, c • f.work, c • f.gauge, c • f.test⟩⟩
instance : Add Shot :=
  ⟨fun u v => ⟨u.h + v.h, u.b + v.b, u.c + v.c⟩⟩
instance : SMul K Shot :=
  ⟨fun c u => ⟨c • u.h, c • u.b, c • u.c⟩⟩

/-! ### Main square theorem -/

structure Square (p : Pilot) (w : ℝ) : Prop where
  solves {f : Load} : f.OK w → Solves p w f (seek p w f)
  unique {f : Load} {u v : Shot} : Solves p w f u → Solves p w f v → u.Same w v
  estimate {f : Load} {u : Shot} : Solves p w f u → ∀ {q}, f.Bound w q → u.Bound w q
  turn {f : Load} (z : K) : f.OK w →
    (f.turn z).OK w ∧ (seek p w (f.turn z)).Same w ((seek p w f).turn z)
  add {f g : Load} : f.OK w → g.OK w →
    (f+g).OK w ∧ (seek p w (f+g)).Same w (seek p w f + seek p w g)
  smul {f : Load} (c : K) : f.OK w →
    (c • f).OK w ∧ (seek p w (c • f)).Same w (c • seek p w f)
  lifts {I R : Type} [Reps I R] {s : Set I} {f : I → Load} {q} :
    (∀ i ∈ s, (f i).OK w ∧ (f i).Bound w q) →
    Load.Lifts w s f → Shot.Lifts w s (fun i => seek p w (f i))
  moves {f : K → Load} {q} :
    (∀ t ∈ delta, (f t).OK w ∧ (f t).Bound w q) →
    Load.Moves w f → Shot.Moves w (fun t => seek p w (f t))
  gauge {f : Load} {u : Shot} {q} :
    f.OK w → Solves p w f u → f.gauge = 0 →
    BoundAF w 0 2.8 q (D p f.bulk) →
    (∀ v, Price 0 v → Price q (mark p f.bulk v)) →
    Price q u.c ∧ BoundAF w 2 0.8 q (B p u.h) ∧
      BoundAF w 0 1.8 q (A p u.h - f.bulk)
  local_wide {f : Load} {u : Shot} :
    Solves p w f u → ∀ {x : KV 4} {a : ℝ}, 7 ≤ srad x → 0 ≤ a →
    Hol f.bulk (discAF a x) → Hol u.h (discAF a x)

end

class SquareTheory : Prop where
  square : ∀ [Zoom] {p : Pilot} {w : ℝ}, Okay p w → Square p w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS
