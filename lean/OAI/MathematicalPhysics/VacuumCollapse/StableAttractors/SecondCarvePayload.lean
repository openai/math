module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHTape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

-- internal

/-!
# Focal payloads

Data format for steering a finite metric jet by packets focused at the
site, in the construction of an installed flat site (Chapter Foundry).

A synthesis `Port` at the site offers two independent plane-wave
polarizations for each direction in a sky patch. The resulting metric
jet (leading after appropriate scaling) is a sum of plane jets
integrated with prescribed smooth profiles on the patch (`Payload`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open ER Topology

namespace Carve

/-- Two metric polarizations with orthogonal nonzero TT parts, at
the null covector `q` for the metric `g`. -/
structure Stereo (g : Ten ℝ) (q : X 4) (v : Fin 2 → Ten ℝ) : Prop where
  lorenz (i) : Raw.symC (invTen g) q (v i) = 0
  pair : ∃ c : ℝ, c > 0 ∧
    ∀ i j, Raw.deWitt (invTen g) (v i) (v j) = if i = j then c else 0

/-- The `j`th-order metric jet of a plane wave
`Re(c exp(i k q·x)) v` at the origin. -/
def planeJet (j : ℕ) (k : ℝ) (q : X 4) (v : Ten ℝ) (c : ℂ) :
    HTape (Fin 4) (Mat 4) j :=
  (c * (Complex.I * k) ^ j).re • HTape.pure j q (unpack v)

/-- Frame labeling covectors; conformally orthonormal. -/
structure FrameOK (g : Ten ℝ) (B : Mat 4) : Prop where
  det : B.det ≠ 0
  ortho : ∃ c : ℝ, c > 0 ∧ Mat.pull (unpack g) B = c • mink 3

/-- The plane wave covector in frame direction `ω`. -/
def freq (B : Mat 4) (ω : X 3) : X 4 := B.inv.tp.mv (X.cons 1 (-ω))

structure Port where
  B : Mat 4
  center : X 3
  v : X 3 → Fin 2 → Ten ℝ

namespace Port

variable (p : Port)

structure Good (g : Ten ℝ) : Prop where
  frame : FrameOK g p.B
  center : p.center ∈ shell 3
  smooth : COn ⊤ p.v (shell 3)
  stereo : ∀ᶠ ω in 𝓝 p.center, ω ∈ shell 3 → Stereo g (freq p.B ω) (p.v ω)

end Port

abbrev Cell (m : ℕ) := Fin m → Fin 2 → ℂ

/-- Profiles for positive harmonics `2`, `4`, …, `2m`,
where `m` is the highest order metric derivative of interest. -/
abbrev Payload (m : ℕ) := X 3 → Cell m

def harmonic {m : ℕ} (k : Fin m) : ℤ := 2 * (k.val + 1 : ℤ)

/-- Asymptotic payload conditions for nonlinear steering at carrier `L`.
Profiles concentrate about `p.center` and have subpower smooth seminorms. -/
structure Payload.OK {m : ℕ} (p : Port) (L : Scale) (u : ℋ (Payload m)) : Prop where
  smooth : Ev (COn ⊤ u (shell 3))
  shrinks (r : ℝ) (_ : 0 < r) :
    Ev (∀ ω ∈ shell 3, r ≤ dist ω p.center → u ω = 0)
  bd (w : List (Fin 3)) (ω : ℋ (X 3)) (_ : Ev (ω ∈ shell 3)) :
    L.Bd 0 (pds w u ω)

end Carve

namespace Gate.Core

/-- Towers are (scale-normalized) metric jets through degree `d`, one tape per floor. -/
abbrev Tower (d : ℕ) := (j : Fin (d+1)) → HTape (Fin 4) (Mat 4) j.val

def floorJet {d : ℕ} (x : Tower d) {j : ℕ} (h : j ≤ d) : HTape (Fin 4) (Mat 4) j :=
  x ⟨j, by omega⟩

/-- Tower of a plane wave. -/
def tone (d : ℕ) (w : ℝ) (q : X 4) (v : Ten ℝ) (c : ℂ) : Tower d :=
  fun j => Carve.planeJet j.val w q v c

end Gate.Core

namespace Carve

open Gate.Core MeasureTheory

variable {d : ℕ} {p : Port}

def pureTone (p : Port) (j : Fin d) (i : Fin 2) (ω : X 3) :
    ℂ →ₗ[ℝ] Tower d where
  toFun c := tone d (harmonic j) (freq p.B ω) (p.v ω i) c
  map_add' x y := by
    funext k
    simp only [tone, planeJet, Pi.add_apply, add_mul, Complex.add_re, add_smul]
  map_smul' r x := by
    funext k
    simp only [tone, planeJet, Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
    rw [mul_assoc, Complex.re_ofReal_mul, smul_smul]

/-- Sum polarizations and harmonics in one direction. -/
def voice (p : Port) (ω : X 3) : Cell d →ₗ[ℝ] Tower d where
  toFun a := ∑ j, ∑ i, pureTone p j i ω (a j i)
  map_add' x y := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- Leading change in the scaled metric jet. -/
def Port.target (p : Port) (u : Payload d) : Tower d :=
  ∫ ω, voice p ω (u ω) ∂(area 3)

theorem voice_def (ω : X 3) (a : Cell d) :
    voice p ω a = ∑ j, ∑ i, pureTone p j i ω (a j i) := rfl

/-! ## Continuity of the synthesis integrand -/

theorem planeJet_cont {α : Type*} [TopologicalSpace α] {x : α}
    {q : α → X 4} {v : α → Ten ℝ} {c : α → ℂ}
    (j : ℕ) (w : ℝ) (hq : ContinuousAt q x) (hv : ContinuousAt v x) (hc : ContinuousAt c x) :
    ContinuousAt (fun y => planeJet j w (q y) (v y) (c y)) x := /-impl-/ by
  refine (Complex.continuous_re.continuousAt.comp (hc.mul continuousAt_const)).smul ?_
  refine continuousAt_pi.mpr fun a => ?_
  have h : ContinuousAt (fun y => ∏ t, q y (a t)) x :=
    tendsto_finsetProd _ fun _ _ => continuousAt_pi.mp hq _
  exact h.smul (continuousAt_pi.mpr fun _ => continuousAt_pi.mpr fun _ =>
    continuousAt_pi.mp hv _)

theorem Port.Good.voice_cont {g} (hp : p.Good g) {x : X 3} (hx : x ∈ shell 3)
    {a : X 3 → Cell d} (ha : ContinuousAt a x) :
    ContinuousAt (fun ω => voice p ω (a ω)) x := /-impl-/ by
  have hf : Continuous (freq p.B) := p.B.inv.tp.clm.continuous.comp
    ((X.consEquiv 3).continuous.comp (continuous_const.prodMk continuous_id'.neg))
  simp only [voice_def]
  exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ =>
    continuousAt_pi.mpr fun l => planeJet_cont _ _ hf.continuousAt
      (continuousAt_pi.mp (hp.smooth x hx).continuousAt i)
      (continuousAt_pi.mp (continuousAt_pi.mp ha j) i)

end Carve

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
