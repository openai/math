module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal

/-!
# Through the gate

Ingredients for W1 away from the specifics of the deck of the
future propagation (see `Middle.DeckAPI` for the rest), and a form
of W1 + FAR that works for past propagation as well.

* `Base.End`: regularity in scale, for the reference.
* `ReferenceAPI`: e.g. end control in the static case.
* `WideAPI.solve`: middle and far propagation in wide weights.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise

abbrev Met := V 4 → Mat 4 4

/-- Zoom out to length scale R in middle coordinates. -/
def scale (R : ℝ) (g : Met) : Met :=
  (R ^ 2)⁻¹ • Coord.pullback (Static.dil R) g

def coneSlab (b ε : ℝ) : Set (V 4) :=
  {p | p 0 ∈ Ioo (-ε) (b + ε) ∧ sp p ≠ 0}

/-- Static middle to Far map. -/
def ramp (m G : ℝ) (p : V 4) : V 4 :=
  tx ((1 - p 0) * Static.F m (sp p) + p 0 * G) (sp p)

def unramp (m G : ℝ) (p : V 4) : ℝ :=
  (Static.F m (sp p) - p 0) / (Static.F m (sp p) - G)

def rampMet (m G : ℝ) : Met :=
  Coord.pullback (ramp m G) (Far.phys (Static.h m))

namespace Base
variable (B : Base)

/-- The tail of the reference is exactly static, in standard coordinates. -/
structure StaticTail (m : ℝ) : Prop where
  mass : 0 ≤ m
  gate : B.G ≤ 1
  mark : ∃ r, ∀ z, r < rad z → B.Z z = z
  metric : ∃ r, ∀ p, r < rad (sp p) → B.gm p = rampMet m B.G p

def high : ℝ := (B.mid + B.hi) / 2

/-- End control: trivial marking and regular limit at infinite scales.
And a uniform temporal collar on the relevant label region. -/
structure End (b : ℝ) (k : ℕ) (g₀ : Met) : Prop where
  mark : ∃ r, ∀ z, r < rad z → B.Z z = z
  vac : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ B.slab b B.high ε, VacAt k B.gm p
  limit : ∃ ε : ℝ, 0 < ε ∧
    TendsCOn k atTop (fun R => scale R B.gm) g₀ (coneSlab b ε) ∧
    ∀ p ∈ coneSlab b ε, Sliced (g₀ p)

/-- Far solvability through the reference region. -/
def Accepts (j k : ℕ) : Prop :=
  ∃ T ≥ B.hi, Far.FarSolvable j k B.h T B.G

lemma Accepts.self {j k : ℕ} (h : B.Accepts j k) :
    ∃ T ≥ B.hi, ∃ C, Far.FarOutput k true B.h B.h B.h B.G T 0 C := by
  obtain ⟨T, hT, h'⟩ := h
  exact ⟨T, hT, h'.self⟩

end Base

class ReferenceAPI : Prop where
  tilt {m G : ℝ} (hg : 0 < G) (hg' : G ≤ 1)
    {p : V 4} (hp : Static.Outer m (sp p)) (hy : G ≤ p 0)
    (hy' : p 0 ≤ Static.F m (sp p)) :
    (Far.cone (Static.h m p) p).temporal (grad (unramp m G) p)
  end_static {B : Base} {k : ℕ} {m : ℝ} (hk : 10 ≤ k) (h : B.Ok 1 k)
    (hs : B.StaticTail m) : B.End 1 k (rampMet 0 B.G)
  runs {B : Base} {b : ℝ} {k : ℕ} {g₀ : Met} (hk : 10 ≤ k) (h : B.Ok b k)
    (he : B.End b k g₀) : Runs B b k (fun _ => B.gm)

/-- Bottom data: vacuum constraints and comparison on compacta. -/
structure Starts (B : Base) (k : ℕ) (d : ℕ → Data) : Prop where
  vac : ∀ᶠ n in atTop, ∀ z ∈ B.region B.hi, (d n).VacAt z
  tends : TendsCOn k atTop d (Coord.sliceData B.gm 0) (B.region B.hi)

def WideTail (B : Base) (k : ℕ) (d : ℕ → Data) : Prop :=
  TendsCOn k (atTop ×ˢ atTop)
    (fun i : ℕ × ℝ => √i.2 • Data.zoom (d i.1 - Coord.sliceData B.gm 0) i.2)
    0 {z | z ≠ 0}

def Traces (B : Base) (gm : ℕ → Met) (d : ℕ → Data) : Prop :=
  ∀ᶠ n in atTop, EqOn (Coord.sliceData (gm n) 0) (d n) (B.region B.mid)

/-- Sequence of far solutions. -/
def Reaches (B : Base) (k : ℕ) (strong : Bool) (h : ℕ → Met) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, 0 < ε n ∧
      Far.FarOutput k strong B.h (h n) (h n) B.G B.low (ε n) C

class WideAPI : Prop where
  /-- Perturbative solution through middle and far, fixed markings.
  This works also if `b = 0`: then no lateral exit condition is needed,
  and the join takes place right on the initial surface. -/
  solve {B : Base} {b : ℝ} {j k : ℕ} {g₀ : Met} {d : ℕ → Data}
    (hk : 100 ≤ k) (hB : B.Ok b (j + k + 500)) (he : B.End b (j + k + 500) g₀)
    (hf : B.Accepts j k)
    (hd : Starts B (j + k + 500) d) (ht : WideTail B (j + k + 500) d) :
    ∃ gm h : ℕ → Met, ∃ bridge : ℕ → OpenPartialHomeomorph (V 4) (V 4),
      Runs B b k gm ∧ Traces B gm d ∧ Reaches B k false h ∧
      ∀ᶠ n in atTop, Joins B b k B.low (gm n) B.Z (bridge n) (Far.phys (h n))

/-! ## Using lower orders -/

variable {B : Base} {b G : ℝ} {k j : ℕ}

private lemma castLE (hj : j ≤ k) : (j : ℕ∞ω) ≤ k :=
  Nat.cast_le.mpr hj

lemma VacAt.of_le {g : Met} {p : V 4} (h : VacAt k g p) (hj : j ≤ k) :
    VacAt j g p :=
  ⟨h.cd.of_le (castLE hj), h.sliced, h.ricci⟩

lemma BridgeAt.of_le {g g' : Met} {Z : V 3 → V 3} {F : V 4 → V 4} {z : V 3}
    (h : BridgeAt k b G Z g g' F z) (hj : j ≤ k) :
    BridgeAt j b G Z g g' F z :=
  ⟨h.cd.of_le (castLE hj), h.jac, h.sign, h.gate, h.metric⟩

lemma Base.Ok.of_le (h : B.Ok b k) (hj : j ≤ k) (ho : 1 ≤ j) : B.Ok b j where
  time := h.time
  pos := h.pos
  lo_le := h.lo_le
  gap := h.gap
  radial := h.radial.of_le (by exact_mod_cast ho) (castLE hj)
  vac hp := (h.vac hp).mono fun _ hx => hx.of_le hj
  exit := h.exit
  mark := h.mark.of_le hj
  match_side := h.match_side
  dn := h.dn
  bridge hz := (h.bridge hz).imp fun _ hf => hf.of_le hj

lemma Base.End.of_le {g₀ : Met} (h : B.End b k g₀) (hj : j ≤ k) :
    B.End b j g₀ := by
  obtain ⟨_, hp, hv⟩ := h.vac
  obtain ⟨_, hq, ht, hs⟩ := h.limit
  exact ⟨h.mark, ⟨_, hp, fun x hx => (hv x hx).of_le hj⟩, _,
    hq, fun x hx => (ht x hx).of_le (castLE hj), hs⟩

lemma Runs.of_le {gm : ℕ → Met} (h : Runs B b k gm) (hj : j ≤ k) :
    Runs B b j gm := by
  obtain ⟨_, _, hp, hM, ht, he⟩ := h
  refine ⟨_, _, hp, hM, fun x hx => (ht x hx).of_le (castLE hj), ?_⟩
  exact he.mono fun _ hh x hx => ⟨(hh x hx).1.of_le hj, (hh x hx).2⟩

lemma LabelsFor.of_le {Z : ℕ → V 3 → V 3} (h : LabelsFor B k Z) (hj : j ≤ k) :
    LabelsFor B j Z :=
  ⟨h.mark.mono fun _ hm => hm.of_le hj,
    fun x hx => (h.tends x hx).of_le (castLE hj), h.tail⟩

lemma Base.Ok.mid_high (h : B.Ok b k) : B.mid < B.high := left_lt_add_div_two.mpr h.mid_hi
lemma Base.Ok.high_hi (h : B.Ok b k) : B.high < B.hi := add_div_two_lt_right.mpr h.mid_hi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle
