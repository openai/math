module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarTemplates

/-! # Template constructors via specification

Proven in `Factory`. The constructors themselves (`copies`, `Grid.labels`, `tweak`)
are ordinary functions, with specs including kinematic admissibility for subpower-size
families and tolerances bounded below by inverse subpower. In particular planners of a
layout can call these functions to work entirely with ordinary finite data.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far

set_option autoImplicit false

namespace StarGate

/-- Star of near copies of a fixed generic collision, with a shared leg.
If cubic with output shared, also get pair gap on every input-output pair. -/
structure CopiesSpec (copies :
    ∀ {n}, StarGate n → Collision n → Addr → ℝ → Addr → Label) : Prop where
  dist_copies {n : ℕ} (s : StarGate n) (P : Collision n) (anchor : Addr)
    {tol : ℝ} (ht : 0 ≤ tol) (i : Addr) (hi : i ∈ s.keys) :
    dist (s.collision (copies s P anchor tol) i) P ≤ tol
  copies_anchor {n : ℕ} (s : StarGate n) (P : Collision n) (tol : ℝ)
    (i : Addr) (hi : i ∈ s.keys) :
    s.collision (copies s P i tol) i = P
  clear_copies {n : ℕ} {K : Scale} {s : ℋ (StarGate n)} {P : Collision n}
    (hp : P.Generic) (anchor : ℋ Addr) {tol : ℋ ℝ}
    (ht : Ev (0 < tol)) (hlo : K.Lo 0 tol)
    (hcard : K.Bd 0 (Nat.cast (R := ℝ) s.keys.card))
    (share : Ev (s.share ≠ none)) :
    Clear K s.recipe s.ins s.outs (copies s P anchor tol)
  pairGap_copies {K : Scale} {s : ℋ (StarGate 3)} {P : Collision 3}
    (hp : P.Generic) (anchor : ℋ Addr) {tol : ℋ ℝ}
    (ht : Ev (0 < tol)) (hlo : K.Lo 0 tol)
    (hcard : K.Bd 0 (Nat.cast (R := ℝ) s.keys.card))
    (share : Ev (s.share = some none)) {a b : ℋ Addr}
    (ha : Ev (a ∈ s.ins)) (hb : Ev (b ∈ s.outs)) :
    PairGap K s.recipe (s.ins ∪ s.outs) (copies s P anchor tol) a b

/-- Near copies of a fixed generic row, keeping one designated copy exact. -/
def copies {n : ℕ} (s : StarGate n) (P : Collision n) (anchor : Addr) (tol : ℝ) :
    Addr → Label :=
  Classical.epsilon CopiesSpec s P anchor tol

theorem copies_of_exists (h : ∃ f, CopiesSpec f) : CopiesSpec (@copies) :=
  Classical.epsilon_spec h

end StarGate

namespace Grid

/-- Grid of near copies of a suitably designed fixed model collision. -/
structure Spec (model : Collision 3) (labels : Finset ℕ → ℝ → Addr → Label) : Prop where
  model_ok : model.Ok
  dist_labels {tol : ℝ} (ht : 0 ≤ tol) {s : Finset ℕ} {i j}
    (hi : i ∈ s) (hj : j ∈ s) :
    dist (collision (labels s tol) i j) model ≤ tol
  clear_labels {K : Scale} {s : ℋ (Finset ℕ)} {tol : ℋ ℝ}
    (ht : Ev (0 < tol)) (hlo : K.Lo 0 tol)
    (hcard : K.Bd 0 (Nat.cast (R := ℝ) s.card)) :
    Clear K (recipe s) (ins s) (outs s) (labels s tol)

/-- The limiting cubic collision in the coalescing grid. -/
def model : Collision 3 :=
  Classical.epsilon fun p => ∃ f, Spec p f

/-- Grid of copies near the model. -/
def labels (s : Finset ℕ) (tol : ℝ) : Addr → Label :=
  Classical.epsilon (Spec model) s tol

theorem of_exists (h : ∃ p f, Spec p f) : Spec model labels :=
  Classical.epsilon_spec (Classical.epsilon_spec h)

end Grid

/-- Print null gap, by frequency scaling in the range `[1, 1 + tol]`.
Requires cross pairing lower bounds. -/
structure TweakSpec (tweak : Finset Addr → Mat 4 → (Addr → X 4) → ℝ → Addr → ℝ) : Prop where
  tweak_range (S : Finset Addr) (g : Mat 4) (P : Addr → X 4)
    {tol : ℝ} (ht : 0 ≤ tol) (i : Addr) :
    1 ≤ tweak S g P tol i ∧ tweak S g P tol i ≤ 1 + tol
  printGap_tweak {K : Scale} {S : ℋ (Finset Addr)} {g : ℋ (Mat 4)}
    {P : ℋ (Addr → X 4)} {tol : ℋ ℝ}
    (ht : Ev (0 < tol)) (hlo : K.Lo 0 tol)
    (hcard : K.Bd 0 (Nat.cast (R := ℝ) S.card))
    (hs : Ev g.Symm)
    (hgap : ∀ i j : ℋ Addr, Ev (i ∈ S ∧ j ∈ S ∧ i ≠ j) → K.Lo 0 (g.bil (P i) (P j))) :
    PrintGap K S g (fun i => tweak S g P tol i • P i)

/-- Frequency tweaks to meet print gap tests. -/
def tweak (S : Finset Addr) (g : Mat 4) (P : Addr → X 4) (tol : ℝ) : Addr → ℝ :=
  Classical.epsilon TweakSpec S g P tol

theorem tweak_of_exists (h : ∃ f, TweakSpec f) : TweakSpec tweak :=
  Classical.epsilon_spec h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far
