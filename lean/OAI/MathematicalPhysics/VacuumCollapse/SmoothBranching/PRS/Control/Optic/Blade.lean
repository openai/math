module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.OpticFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.LayersCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlPayloadChannel

/-!
# Deleted residuals for exterior histories

Our accuracy invariant is on coefficients in the auxiliary parameter b
(frequency b⁻⁴). These are read from mean, eikonal and oscillatory
sources bundled as a `View`, much like `Games.radar`.

Use the operator in either chamber. Fields are in Cartesian variables,
as are the sources. As in `Optic.Lens` we stick to one particular
choice of chamber for the sources. Estimates on evaluations, `DelRate`,
are directly at chamber points.

The sources extend over the exterior, with a uniform width even in
the oldest tails. We track the mean there at full accuracy; we track
the oscillations at full accuracy only on the young lanes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK
open WJ EAlg
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## A linear circle average (extended to all functions for convenience) -/

section

theorem avg_exists (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ L : (ℝ → E) →ₗ[ℝ] E, ∀ f, Continuous f → L f = circleMean f := by
  let C : Submodule ℝ (ℝ → E) :=
    { carrier := {f | Continuous f}
      zero_mem' := continuous_const
      add_mem' := fun hf hg => Continuous.add hf hg
      smul_mem' := fun a _ hf => Continuous.const_smul hf a }
  let avg : C →ₗ[ℝ] E :=
    { toFun := fun f => circleMean f.val
      map_add' := fun f g => circleMean_add f.property g.property
      map_smul' := fun a f => circleMean_smul a f.val }
  obtain ⟨L, h⟩ := avg.exists_extend
  exact ⟨L, fun f hf => LinearMap.congr_fun h ⟨f,hf⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def average : (ℝ → E) →ₗ[ℝ] E := (avg_exists E).choose

theorem average_eq {f : ℝ → E} (hf : Continuous f) : average f = circleMean f :=
  (avg_exists E).choose_spec _ hf

theorem average_const [CompleteSpace E] (x : E) : average (fun _ => x) = x :=
  (average_eq continuous_const).trans (circleMean_const x)

end

/-! ## Equations -/

structure Head where
  site : Site
  linear : Bool
  force : Duo Fabric
  post : ℂ →ₗ[ℝ] Duo Fabric

def Head.run (s : Site) : Head := ⟨s, false, 0, 0⟩

def Ask.f : Ask → Hy (Duo Fabric)
  | .run => 0
  | .reply j => j.f

def plug (w : Theater) : Ask → Hy (ℂ →ₗ[ℝ] Duo Fabric)
  | .run => 0
  | .reply j => w.site.post j.side j.z j.band

def head (w : Theater) (r : Ask) : Hy Head :=
  ⟨w.site, r.linear, r.f, plug w r⟩

abbrev DelArgs := QForm.Args Bank.Param SymIx

def Film.args (u : Film) (s : Site) (c : Bool) (b : ℝ) (z : V 4 × ℝ) : DelArgs :=
  s.mint.args c (b^4) u.g (s.carrier + u.p) u.v u.β (-u.j) z

def Film.dargs (u : Film) (c : Bool) (z : V 4 × ℝ) : DelArgs :=
  Bank.dargs c u.g u.p u.v u.β (-u.j) z

namespace Head

variable (h : Head)

/-- Defect to kill in the wave equation. -/
def wave (c : Bool) (b : ℝ) (bg : Film) (u : Duo Film) (i : Bool) (z : V 4 × ℝ) : Ten ℝ :=
  if h.linear then
    Bank.qform.dDel (bg.args h.site c b z) ((u i).dargs c z) -
      (b^4 • h.force + h.post (knob u)) i (putAt c z.1)
  else
    Bank.qform.Del ((u i).args h.site c b z)

/-- Eikonal defect. -/
def phase (c : Bool) (b : ℝ) (bg : Film) (u : Duo Film) (i : Bool) (y : V 4) : ℝ :=
  if h.linear then
    Bank.dEik (bg.args h.site c b (y, 0)) ((u i).dargs c (y, 0))
  else
    Bank.Eik ((u i).args h.site c b (y, 0))

variable (k : ℕ) (bg : ℝ → Film) (u : ℝ → Duo Film)

def waveCf (ℓ : ℝ) (i : Bool) : WaveFn :=
  fun z => cf k (fun b =>
    project (fun c y => h.wave c b (bg b) (u b) i (y, z.2)) z.1) ℓ

def phaseCf (ℓ : ℝ) (i : Bool) : PhaseFn :=
  fun x => cf k (fun b => project (fun c => h.phase c b (bg b) (u b) i) x) ℓ

end Head

open Classical in
/-- Bundle into a mean-phase-wave triple, clipping off the exterior. -/
def separate (s : Site) (a : WaveFn) (p : PhaseFn) : View :=
  let g x := average (fun θ => a (x, θ))
  ((fun x => if x ∈ s.exterior then g x else 0),
    (fun x => if x ∈ s.exterior then p x else 0),
    (fun z => if z.1 ∈ s.exterior then a z - g z.1 else 0))

def Head.source (h : Head) (k : ℕ) (bg : ℝ → Film) (u : ℝ → Duo Film)
    (ℓ : ℝ) (i : Bool) : View :=
  separate h.site (h.waveCf k bg u ℓ i) (h.phaseCf k bg u ℓ i)

variable (w : Theater) (r : Ask)

def source (k : ℕ) (bg : Hist Film) (u : Hist (Duo Film)) : Hy (ℝ → Duo View) :=
  (head w r).source k bg u

/-- Accuracy through mean/phase order n and oscillatory order m, both exclusive. -/
structure Accuracy (n m : ℕ) (bg : Hist Film) (u : Hist (Duo Film)) : Prop where
  mean (k : ℕ) : k < n →
    Ev (∀ ℓ i, (source w r k bg u ℓ i).1 = 0)
  phase (k : ℕ) : k < n →
    Ev (∀ ℓ i x, x ∈ w.site.aperture → (source w r k bg u ℓ i).2.1 x = 0)
  wave (k : ℕ) : k < m →
    Ev (∀ ℓ i x, x ∈ w.site.young → ∀ θ, (source w r k bg u ℓ i).2.2 (x, θ) = 0)

/-- Estimates on both chambers at evaluation, for the entire defect. -/
structure DelRate (n : ℕ) (bg : Hy Film) (u : Hy (Duo Film)) : Prop where
  wave (c i : Bool) (y : Hy (V 4)) (θ : Hy ℝ) :
    Ev (y ∈ w.site.way.exterior c) →
      SmoothJetAt w.scale.sub (w.scale.a ^ n * w.site.weight r.z (putAt c y))
        ((head w r).wave c w.scale.a bg u i) (y, θ)
  phase (c i : Bool) (y : Hy (V 4)) :
    Ev (y ∈ Way.field ∧ putAt c y ∈ w.site.aperture) →
      SmoothJetAt w.scale.sub (w.scale.a ^ n * w.site.weight r.z (putAt c y))
        ((head w r).phase c w.scale.a bg u i) y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
