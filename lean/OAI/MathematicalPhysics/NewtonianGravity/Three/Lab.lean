module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab.Raw
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Engine
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Arr

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Two Final Metric

namespace Lab

/-- Five raw calls: three to make parameter variation prominent,
one for longitude control, one for a strong exterior signal. -/
abbrev Call := Fin 5

def probe (i : Fin 3) : Call := i.castLE (by decide)

def slider : Call := 3

def long : Call := 4

/-- Loss exponent. -/
def loss (k : Knobs) (c : Call) : ℝ :=
  if c = long then para k else compact k

/-- Slot tags, through or raw. -/
abbrev Tag {d : ℕ} {A : CB.Alphabet d} (E : CB.Engine A) :=
  E.score.Tag ⊕ Call

end Lab

variable {d : ℕ} {A : CB.Alphabet d}

/-- W data of the installation. -/
structure Lab (E : CB.Engine A) where
  /-- Installed spin `j` and mass fractions. -/
  ref : Param
  /-- Depth scale. -/
  τ : ℕ → ℝ
  /-- W action. -/
  s : ℕ → Param → ℝ
  /-- Scalar corresponding to the common through bias. -/
  bias : ℕ → Param → ℝ
  /-- Radius in the parameter variables and at raw port positions. -/
  rad : ℝ
  through : E.score.Tag → Lab.Link d
  raw : Lab.Call → Lab.Raw d
  /-- Port assignments (true=send, false=receive) -/
  port : Lab.Call → Bool → A.Label
  /-- Sliding axis for longitude adjustment. -/
  axis : Fin d
  /-- Terminal ports (true=outgoing, false=incoming) -/
  term : Bool → A.Label
  /-- Wide positions in column coordinates of terminal port origins. -/
  band : Bool → Rn d

namespace Lab

variable {E : CB.Engine A} (l : Lab E)

abbrev j : ℝ := l.ref.1

abbrev g (n : ℕ) : Prim d := Prim.level (l.s n)

/-- Pure bias arrow. -/
def shift (n : ℕ) : Arr d :=
  ⟨1, fun x => l.bias n x.1⟩

abbrev params := closedBall l.ref l.rad

/-- Design wide positions (port origins), sending first. -/
def wides (c : Call) : PC d :=
  (E.score.origin (l.port c true), E.score.origin (l.port c false))

/-- Design crossed argument. -/
def center (c : Call) : Cross d := (l.ref, l.wides c)

/-- Domain of transmission estimates. -/
abbrev cross (c : Call) : Set (Cross d) := closedBall (l.center c) l.rad

/-- The special long-excursion tag. -/
def special (E : CB.Engine A) : Tag E := .inr long

def cost (k : Knobs) : Tag E → ℝ
  | .inl _ => compact k
  | .inr c => loss k c

def link : Tag E → Link d
  | .inl t => l.through t
  | .inr c => (l.raw c).link

/-- Domain restricted to orientations supported physically. -/
def domain (fwd : Bool) (n : ℕ) (t : Tag E) : Set (Loc d) :=
  bif fwd then (l.link t).dom true n
  else if t = special E then ∅ else (l.link t).dom false n

lemma domain_eq (fwd : Bool) (n : ℕ) {t : Tag E} (h : t ≠ special E) :
    l.domain fwd n t = (l.link t).dom fwd n := by
  cases fwd
  · exact ite_eq_right h
  · exact rfl

lemma domain_subset (fwd : Bool) (n : ℕ) (t : Tag E) :
    l.domain fwd n t ⊆ (l.link t).dom fwd n := by
  cases fwd
  · simp only [domain, Bool.cond_false]
    split
    · exact Set.empty_subset _
    · exact Set.Subset.refl _
  · exact Set.Subset.refl _

/-- Working slots with domains, for motion in given orientation. -/
def track (fwd : Bool) (n : ℕ) : CE.Track d (Tag E) where
  gauge := l.g n
  act t := (l.link t).act fwd n
  dom := l.domain fwd n

/-- Matched inputs of the special slot. -/
def longDom (n : ℕ) : Set (Loc d) :=
  (l.raw long).loc true n '' l.cross long

end Lab

/-! ## Special arrows at the working section -/

namespace CE

def totalYaw (N : ℤ) : ℝ := 4 * Real.pi * N

/-- Four-π turns (with zero clock change). -/
def whole {d : ℕ} (N : ℤ) : Arr d :=
  ⟨1, fun x => -(totalYaw N) * x.1.1⟩

def symmetric (d : ℕ) (s : Param → ℝ) : Prim d :=
  ⟨s, fun _ => 1 / 2⟩

def hScale (s : Param → ℝ) (h : ℝ) (p : Param) : ℝ :=
  h ^ 2 * s p

/-- Gauge and scaling change. Source `symmetric` with scale `hScale s h`,
target `Prim.level s`. Used for positive h. -/
def unit (d : ℕ) (s : Param → ℝ) (h : ℝ) : Arr d where
  red _ := if hz : h ≠ 0 then MulAction.toPerm (Units.mk0 h hz) else 1
  K x := hScale s h x.1 * (Prim.bil 0 x.2 x.2 / 2)

/-- Accumulated bias from a number of through slots, tracing in the
direction flag `fwd`. -/
def drift {d : ℕ} {B : CB.Alphabet d} {G : CB.Engine B}
    (l : Lab G) (fwd : Bool) (n i : ℕ) : Arr d :=
  (Lab.orient fwd (l.shift n)) ^ i

end CE

end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Comparison certification of a lab (§CA)

Only the properties here are needed for the entire programming step
through calibration in §CE; full physical slots enter later.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Lab

open Two Final Metric Filter NC

variable {d : ℕ} {A : CB.Alphabet d} {E : CB.Engine A}
variable (l : Lab E)

/-- Real input domain of a nominal through slot in the given orientation. -/
def region (fwd : Bool) (t : E.score.Tag) : Set (PC d) :=
  {z | (fun i => (((pairsPC d).symm z i : ℝ) : ℂ)) ∈
    (bif fwd then (E.score.slot t).dom else (E.score.slot t).image)}

/-- Nominal slot in Arrow form (including bias). -/
def nominal (fwd : Bool) (t : E.score.Tag) (n : ℕ) : Arr d :=
  orient fwd (l.shift n * (E.score.slot t).act.arr (l.s n))

/-- τ and the working-level action scale. The two-sided **analytic**
estimate allows use in denominators, with derivatives on fixed neighborhoods. -/
structure ScaleBounds (k : Knobs) (C : ℝ) (n : ℕ) : Prop where
  depth : l.τ n ∈ Set.Icc (size n (-k.b)) (C * size n (-k.b))
  pos : ∀ p ∈ l.params, 0 < l.s n p
  scale : ∀ p ∈ l.params, ABound l.rad (l.s n) p (C * l.τ n ^ 2)
  scale_inv : ∀ p ∈ l.params,
    ABound l.rad (fun z => (l.s n z)⁻¹) p (C / l.τ n ^ 2)

/-- Through accuracy. -/
structure ThroughBounds (k : Knobs) (n : ℕ) : Prop where
  bias : ∀ p ∈ l.params, ABound l.rad (l.bias n) p (size n (compact k))
  bounds : ∀ t, (l.through t).Bounds l.g (compact k) n
  reaches : ∀ f t, ∀ p ∈ l.params, ∀ z ∈ region f t,
    closedBall (p, z) l.rad ⊆ (l.through t).dom f n
  accurate : ∀ f t, ∀ p ∈ l.params, ∀ z ∈ region f t, ABound l.rad
    (fun x => CE.readout (l.g n) ((l.through t).act f n) x -
      CE.readout (l.g n) (l.nominal f t n) x)
    (p, z) (size n (-k.thru))

/-- Read sensitivity on a direct return, at a matched crossing but with
**sending input fixed** in this derivative. -/
def reading (n : ℕ) (c : Call) (z : Cross d) (p : Param) (axis : Axis d) : ℝ :=
  (pairsPC d).symm
    (fderiv ℝ ((l.raw c).link.iso n).f ((l.raw c).loc true n z) (p, 0)) axis

/-- Estimates for the five raw calls. -/
structure RawBounds (axes : Fin 3 → Axis d) (k : Knobs) (n : ℕ) : Prop where
  raw : ∀ c, (l.raw c).Bounds l.g k.b (loss k c) (l.cross c) n
  sense (z : Fin 3 → Cross d)
    (hz : ∀ i, z i ∈ closedBall (l.center (probe i)) (size n (-(compact k)))) (p : Param) :
    ‖p‖ ≤ size n (compact k) * ‖fun i => l.reading n (probe i) (z i) p (axes i)‖
  yaw : ∀ z ∈ closedBall (l.center slider) (size n (-(compact k))),
    size n (-(compact k)) ≤
      |fderiv ℝ ((l.raw slider).yaw l.g n) z (0, Pi.single l.axis 1, 0)|
  duration : ∀ z ∈ l.cross long, 2 * size n k.ρ ≤ (l.raw long).clock l.g n z

/-- Estimates at this index. -/
structure Bounds (k : Knobs) (C : ℝ) (axes : Fin 3 → Axis d) (n : ℕ) : Prop where
  scale : l.ScaleBounds k C n
  through : l.ThroughBounds k n
  raw : l.RawBounds axes k n

/-- Prediction of the slots. -/
structure Predict : Prop where
  depth {ι : Type} (C : Ctx ι) : RunsR .nc C (fun i => l.τ (C.n i))
  scale : Parallel (fun _ => l.params) l.s
  bias : Parallel (fun _ => l.params) l.bias
  through : ∀ t, (l.through t).Predict l.g
  raw : ∀ c, (l.raw c).Predict l.g (l.cross c)

/-- Certification of the lab (isolated motion on W). -/
structure Good (k : Knobs) : Prop where
  j_pos : 0 < l.j
  j_rat : ∃ q : ℚ, l.j = q
  rad : 0 < l.rad
  ports : ∀ c fwd, A.out (l.port c fwd) = fwd
  slides : ∀ c fwd, A.slide (l.port c fwd) =
    if c = slider ∧ fwd = true then some l.axis else none
  term : ∀ fwd, A.out (l.term fwd) = fwd
  term_slide : ∀ fwd, A.slide (l.term fwd) = none
  band : ∀ fwd i, Two.IsDyad (l.band fwd i)
  predict : l.Predict
  bounds : ∃ C axes, 0 < C ∧ ∀ᶠ n in atTop, l.Bounds k C axes n

end OAI.MathematicalPhysics.NewtonianGravity.Three.Lab
