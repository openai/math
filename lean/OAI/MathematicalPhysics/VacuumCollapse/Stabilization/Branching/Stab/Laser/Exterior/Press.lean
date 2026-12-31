module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Lilt
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Edge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeTaped
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

/-!
# Exterior WKB residuals

We always use Eulerian variations: these vary the field at a fixed point
in spacetime. For estimates and asymptotic inequalities we also follow
the motion of a local chart.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Laser.Next SmoothBranching.WJ

abbrev EnvFn := Sp → Reduced.Param

def delArgs (p : ℝ) (m : EnvFn) (r : Rep) (y : Pad) : QForm.Args Reduced.Param SymIx :=
  ((p, m y.1, j2 r.g y.1), jCov r.φ y.1, jFast r.amp y)

def eikArgs (r : Rep) (x : Sp) : Ten ℝ × V 4 := (r.g x, grad r.φ x)

def del (p : ℝ) (m : EnvFn) (r : Rep) : Carrier :=
  fun y => Reduced.qform.Del (delArgs p m r y)

def dDel (p : ℝ) (m dm : EnvFn) (r dr : Rep) : Carrier :=
  fun y => Reduced.qform.dDel (delArgs p m r y) (delArgs 0 dm dr y)

def eik (r : Rep) : Scalar :=
  fun x => GlobalK.eik (eikArgs r x)

def dEik (r dr : Rep) : Scalar :=
  fun x => GlobalK.dEik (eikArgs r x) (eikArgs dr x)

theorem defect_def (K : ℝ) (m : EnvFn) (r : Rep) :
    r.defect Reduced.qform K m = (del K⁻¹ m r, eik r) :=
  rfl

/-- Variation of `Rep.eval` for fixed frequency `K`. -/
def dEval (K : ℝ) (r dr : Rep) : TenField := fun x =>
  let y := WJ.angle r.φ K⁻¹ x
  dr.g x + (K⁻¹ • dr.amp y + dr.φ x • dTheta r.amp y)

def ress (m : EnvFn) (u : TenField) : TenField :=
  fun x => Reduced.form.resid (m x, j2 u x)

def dRess (m dm : EnvFn) (u du : TenField) : TenField :=
  fun x => fderiv ℝ Reduced.form.resid (m x, j2 u x) (dm x, j2 du x)

variable {θ : Turf}

/-! ## Defects in the moving chart -/

namespace Scroll

variable (r dr : Scroll θ)

def ink (p : ℝ) (m : EnvFn) : Defect :=
  (del p m r.rep ∘ r.l.YA, eik r.rep ∘ r.l.Y)

def dink (p : ℝ) (m dm : EnvFn) (q : TenField) : Defect :=
  (r.l.followA dr.l (del p m r.rep) (dDel p m dm r.rep dr.rep - q ∘ Prod.fst),
   r.l.follow dr.l (eik r.rep) (dEik r.rep dr.rep))

end Scroll

namespace Parade

variable (r dr : Parade θ)

def error (K : ℝ) (m : EnvFn) : TenField :=
  ress m (r.u K) ∘ r.l.Y

def derror (K : ℝ) (m dm : EnvFn) (q : TenField) : TenField :=
  r.l.follow dr.l (ress m (r.u K)) (dRess m dm (r.u K) (r.du dr K) - q)

end Parade

/-! ## Certificates for families of exterior profiles, and their variations

Base variation pairs are Echoes at a fixed twist `z`. In addition to smooth
families one may test the variation criteria at a single parameter (using
a dummy family). In `PressPair` and `AccuratePair`:

* `dm` includes any actuator perturbation;
* `q` is a requested right-hand side at physical scaling;
* all variations are Eulerian.
-/

namespace Board

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (B : Board θ)

local notation "H" => (θ.prominence : ℝ)

/-- Exterior WKB estimates for a family. `φ₀` is the base phase (in the
reference chart). -/
structure Roll (φ₀ : Scalar) (U : Set X) (r : Hy (X → Scroll θ)) : Prop where
  proper : Ev (∀ p ∈ U, B.ScrollProper (r p))
  valid : ∃ L : Set (Ten ℝ), IsCompact L ∧ (∀ x ∈ L, Reduced.Good x) ∧
    Ev (∀ p ∈ U, ∀ x ∈ B.now (r p).l, (r p).l.g x ∈ L)
  shine {s : ℝ} : 0 < s → Ev (∀ p ∈ U, B.Shine s (r p).l (r p).w)
  lilt : B.LiltGrade .base 1 1 U (H + 4) (fun p => (r p).l.film)
  amp : B.SoundA B.ω.slim B.ω.a 1 U B.baseDrop (fun p => (r p).w.amp ∘ (r p).l.YA)
  phase : B.Sound B.ω.slim B.ω.a 1 U 0 (fun p => (r p).w.φ ∘ (r p).l.Y - φ₀)

structure RollPair (z : Hy ℂ) (U : Set X) (r : Hy (X → Scroll θ))
    (dr : Hy (X → Duo (Scroll θ))) : Prop where
  proper : Ev (∀ p ∈ U, B.ScrollPair (r p).l z (dr p))
  shine {s : ℝ} : 0 < s → Ev (∀ p ∈ U, ∀ i, B.Shine s (r p).l (dr p i).w)
  lilt (i) : B.LiltGrade .base 1 z U H (fun p => (r p).l.dfilm (dr p i).l)
  amp (i) : B.SoundA B.ω.slim B.ω.a z U B.baseDrop
    (fun p => (r p).l.followA (dr p i).l (r p).w.amp (dr p i).w.amp)
  phase (i) : B.Sound B.ω.slim B.ω.a z U 0
    (fun p => (r p).l.follow (dr p i).l (r p).w.φ (dr p i).w.φ)

structure Pale (z : Hy ℂ) (U : Set X) (A : Hy ℝ) (d : Hy (X → Defect)) : Prop where
  del : B.SoundA B.ω.poly A z U 0 (fun p => (d p).1)
  eik : B.RaySound B.ω.poly A z U 9 (-1) (fun p => (d p).2)
  angle : B.SoundA B.ω.poly A z U B.baseDrop (fun p => dTheta (d p).1)

/-- WKB defect certificate, with a setting field `m`. -/
structure Press (U : Set X) (r : Hy (X → Scroll θ))
    (m : Hy (X → EnvFn)) : Prop where
  setting : B.All .base 1 1 U m
  pale : ∃ A : Hy ℝ, Ev (0 < A) ∧ A ≺[B.ω.poly] 1 ∧
    B.Pale 1 U A (fun p => (r p).ink B.ω.K⁻¹ (m p))

structure PressPair (z : Hy ℂ) (U : Set X) (r : Hy (X → Scroll θ))
    (dr : Hy (X → Duo (Scroll θ))) (m : Hy (X → EnvFn))
    (dm : Hy (X → Duo EnvFn)) (q : Hy (X → Duo TenField)) : Prop where
  setting (i) : B.All .base 1 z U (fun p => dm p i)
  pale (i) : ∃ A : Hy ℝ, Ev (0 < A) ∧ A ≺[B.ω.poly] 1 ∧
    B.Pale z U A (fun p => (r p).dink (dr p i) B.ω.K⁻¹ (m p) (dm p i) (q p i))

/-- Tape rate and tiny correction ("wing"). -/
structure Trim (U : Set X) (r : Hy (X → Parade θ)) : Prop where
  gleam : Ev (∀ p ∈ U, B.Gleam (r p).l (r p).plus)
  echo : Ev (∀ p ∈ U, B.PlusEcho (r p).l 1 (fun _ => (r p).plus))
  pages : B.Notes B.ω.poly 1 1 U (fun p => (r p).plus.pages)
  wing : ∃ A : Hy ℝ, Ev (0 < A) ∧ A ≺[B.ω.poly] 1 ∧
    B.Sound B.ω.poly A 1 U B.baseDrop (fun p => (r p).plus.wing ∘ (r p).l.Y)

structure TrimPair (z : Hy ℂ) (U : Set X) (r : Hy (X → Parade θ))
    (dr : Hy (X → Duo (Parade θ))) : Prop where
  gleam : Ev (∀ p ∈ U, ∀ i, B.Gleam (r p).l (dr p i).plus)
  echo : Ev (∀ p ∈ U, B.PlusEcho (r p).l z (fun i => (dr p i).plus))
  pages (i) : B.Notes B.ω.poly 1 z U (fun p => (dr p i).plus.pages)
  wing (i) : ∃ A : Hy ℝ, Ev (0 < A) ∧ A ≺[B.ω.poly] 1 ∧
    B.Sound B.ω.poly A z U B.baseDrop
      (fun p => (r p).l.follow (dr p i).l (r p).plus.wing (dr p i).plus.wing)

/-- Defect of the field after evaluating the oscillation. -/
structure Accurate (U : Set X) (r : Hy (X → Parade θ))
    (m : Hy (X → EnvFn)) : Prop where
  echo : Ev (∀ p ∈ U, Function.Periodic (m p) (tx B.P 0))
  err : ∃ A : Hy ℝ, Ev (0 < A) ∧ A ≺[B.ω.poly] 1 ∧
    B.Sound B.ω.poly A 1 U 0 (fun p => (r p).error B.ω.K (m p))

structure AccuratePair (z : Hy ℂ) (U : Set X) (r : Hy (X → Parade θ))
    (dr : Hy (X → Duo (Parade θ))) (m : Hy (X → EnvFn))
    (dm : Hy (X → Duo EnvFn)) (q : Hy (X → Duo TenField)) : Prop where
  echo : Ev (∀ p ∈ U, Repeats z (tx B.P 0) Set.univ (dm p))
  err (i) : ∃ A : Hy ℝ, Ev (0 < A) ∧ A ≺[B.ω.poly] 1 ∧
    B.Sound B.ω.poly A z U 0
      (fun p => (r p).derror (dr p i) B.ω.K (m p) (dm p i) (q p i))

def SmoothNotes (U : Set X) (p : X → RunList) : Prop :=
  ∀ (y : X), y ∈ U → ∀ (j : ℤ) (x : V 3),
    ContDiffAt ℝ ∞ (fun z : X × V 3 => p z.1 j z.2) (y, x)

/-! ## Leading terms -/

/-- Agreement of a lilt with field and slots. -/
structure Reads (v : TenField × SlotsFn θ) (l : Lilt θ) : Prop where
  field : Set.EqOn l.g v.1 B.E
  slots : l.slots = v.2

/-- Exact base version. -/
structure Root (p₀ : Page) (l : Lilt θ) : Prop where
  field : Set.EqOn l.g B.τ.u.uncurry B.E
  slots : l.slots = B.τ.slots
  pages : ∀ n, l.pages n = p₀
  ξ : l.ξ = 0
  ζ : l.ζ = 0

structure Start (φ₀ : Scalar) (l : Lilt θ) (r : Scroll θ) : Prop where
  slow : r.l = l
  amp : Set.EqOn r.w.amp 0 (padded B.E)
  phase : Set.EqOn r.w.φ φ₀ B.E

structure Quiet (v : Plus) : Prop where
  pages : v.pages = 0
  cusp : v.cusp = 0
  wing : Set.EqOn v.wing 0 B.E

structure Ahead (U : Set X) (l₀ : Lilt θ) (l c : Hy (X → Lilt θ)) : Prop where
  proper : Ev (∀ p ∈ U, B.LiltPair l₀ 1 (fun _ => c p))
  zero : Ev (c 0 = 0)
  rate : B.LiltGrade .base 1 1 U H (fun p => l₀.dfilm (c p))
  diff : ∃ A : Hy ℝ, Ev (0 < A) ∧ A ≺ B.ω.σ ∧
    B.LiltGrade .base A 1 U H (fun p => (l p).film - l₀.film - B.ω.σ • l₀.dfilm (c p))

structure AheadPair (z : Hy ℂ) (U : Set X) (l₀ : Lilt θ) (l : Hy (X → Lilt θ))
    (dl c : Hy (X → Duo (Lilt θ))) : Prop where
  proper : Ev (∀ p ∈ U, B.LiltPair l₀ z (c p))
  rate (i) : B.LiltGrade .base 1 z U H (fun p => l₀.dfilm (c p i))
  diff (i) : ∃ A : Hy ℝ, Ev (0 < A) ∧ A ≺ B.ω.σ ∧
    B.LiltGrade .base A z U H (fun p => (l p).dfilm (dl p i) - B.ω.σ • l₀.dfilm (c p i))

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
