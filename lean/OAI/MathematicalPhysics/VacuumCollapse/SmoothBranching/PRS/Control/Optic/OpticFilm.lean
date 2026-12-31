module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.Edge

/-!
# Exterior histories

Compare PRS III; a WKB history carries sufficiently many matching terms.
All fields use the metric variables and equation normalization of `Bank`.

We remember not just regularity and size but exact finiteness and
power/log orders. `Shift` is both an order and our instrument for control
of these classes of expansions. `Form` also controls the first terms and is
our regularity predicate on inputs; later we add predicates on outputs
(equation accuracy, etc.). Each history is a function of the auxiliary
signed parameter b; these predicates are applied at every stage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK

def evenUp (n : ℕ) : ℕ := n + n % 2

abbrev Cmd := V 4 → V 4

/-- Data in one channel. -/
def Film := (Fabric × PhaseFn × WaveFn) × (Cmd × Fabric × ℝ)

instance : AddCommGroup Film := by unfold Film; infer_instance
instance : Module ℝ Film :=
  inferInstanceAs (Module ℝ ((Fabric × PhaseFn × WaveFn) × (Cmd × Fabric × ℝ)))

namespace Film

/-- Slow metric increment (raw station corresponds to zero). -/
def g : Film →ₗ[ℝ] Fabric :=
  ⟨⟨fun x => x.1.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Phase increment. -/
def p : Film →ₗ[ℝ] PhaseFn :=
  ⟨⟨fun x => x.1.2.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Oscillatory amplitude. In metric, to be multiplied by inverse frequency. -/
def v : Film →ₗ[ℝ] WaveFn :=
  ⟨⟨fun x => x.1.2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Gauge command, with sign added to gauge constraint. -/
def β : Film →ₗ[ℝ] Cmd :=
  ⟨⟨fun x => x.2.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Tape, sign added to Cartesian residual in stress normalization. -/
def j : Film →ₗ[ℝ] Fabric :=
  ⟨⟨fun x => x.2.2.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Border knob; real and imaginary coefficients on the two channels. -/
def q : Film →ₗ[ℝ] ℝ :=
  ⟨⟨fun x => x.2.2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def mk (g : Fabric) (p : PhaseFn) (v : WaveFn) (β : Cmd) (j : Fabric) (q : ℝ) : Film :=
  ((g, p, v), (β, j, q))

variable (f : Fabric) (φ : PhaseFn) (u : WaveFn) (e : Cmd) (t : Fabric) (k : ℝ)

@[simp] lemma g_mk : (mk f φ u e t k).g = f := rfl
@[simp] lemma p_mk : (mk f φ u e t k).p = φ := rfl
@[simp] lemma v_mk : (mk f φ u e t k).v = u := rfl
@[simp] lemma β_mk : (mk f φ u e t k).β = e := rfl
@[simp] lemma j_mk : (mk f φ u e t k).j = t := rfl
@[simp] lemma q_mk : (mk f φ u e t k).q = k := rfl

@[simp] lemma eta (x : Film) : mk x.g x.p x.v x.β x.j x.q = x := rfl

@[ext] lemma ext {x y : Film} (hg : x.g = y.g) (hp : x.p = y.p) (hv : x.v = y.v)
    (hβ : x.β = y.β) (hj : x.j = y.j) (hq : x.q = y.q) : x = y := by
  rw [← eta x, hg, hp, hv, hβ, hj, hq, eta]

def wave (v : WaveFn) : Film := mk 0 0 v 0 0 0

end Film

def knob : Duo Film →ₗ[ℝ] ℂ where
  toFun h := ⟨(h false).q, (h true).q⟩
  map_add' _ _ := rfl
  map_smul' _ _ := by apply Complex.ext <;> simp

variable (w : Theater) (r : Ask)

structure SlowRow (h : Hy (Duo Film)) : Prop where
  g : Slow w r (fun i => (h i).g)
  p : Phase w r (fun i => (h i).p)
  β : Tape w r (fun i => (h i).β)
  j : Tape w r (fun i => (h i).j)
  q (i : Bool) : (h i).q ≲[w.scale.sub] 1
  fixed : r.pin → Ev (∀ i, (h i).β = 0)
  faint : r.pin → Faint w r (fun i => (h i).j)
  unpinned : ¬r.pin → Ev (∀ i, (h i).q = 0)

/-- A legal coefficient at the indicated power. -/
structure Row (n : ℕ) (h : Hy (Duo Film)) : Prop extends SlowRow w r h where
  v : Wave w r n (fun i => (h i).v)
  odd : Odd n → Ev (∀ i, h i = Film.wave (h i).v)
  two : n = 2 → Ev (∀ i, (h i).v = 0)

/-- History starting at order n (the finite sums allow standard polynomials
in log; the rows themselves can, and do, already have hyperreal coefficients). -/
inductive Shift (n : ℕ) : Hist (Duo Film) → Prop
  | zero : Shift n 0
  | mono {m d : ℕ} {p : ℝ → ℝ} {h : Hy (Duo Film)}
      (hm : n ≤ m) (hp : P1 d p) (hh : Row w r m h) :
      Shift n (fun b => b ^ m • p (Real.log b) • h)
  | add {x y : Hist (Duo Film)} (hx : Shift n x) (hy : Shift n y) : Shift n (x + y)
  | congr {x y : Hist (Duo Film)} (hx : Shift n x) (e : Ev (x = y)) : Shift n y

/-- Starting amplitude in a nonlinear history, duplicated. -/
def kick (Γ : WaveFn) (b : ℝ) : Duo Film := fun _ => b • Film.wave Γ

/-- Regularity and low-order form of both histories in use (`bg`: a single
background for the linearization; `x`: active pair of histories). The
nonlinear problem can use different solutions in its two channels; there we
simply set `bg = 0`. In a response we start at order 4 (order 3 for pinned,
where a forcing at order 4 can shift the amplitude at order 3). -/
structure Form (Γ : Hy WaveFn) (bg : Hist Film) (x : Hist (Duo Film)) : Prop where
  amplitude : Wave w .run 1 (fun _ => Γ)
  start : ¬r.linear → Shift w r 2 (x - kick Γ)
  absent : ¬r.linear → Ev (bg = 0)
  back : r.linear → Shift w .run 2 (fun b i => bg b - kick Γ b i)
  active : r.linear → Shift w r (if r.pin then 3 else 4) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
