module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff

/-!
# Frozen symbol identity (D13.2)

At unit spacetime frequency `ξ`, write the force symbol (purely real
conventions) as

  force = transport symbol × transport coefficient
        + Ricci symbol × Ricci coefficient
        + core residual.

With `z` angular width, both coefficients order z, residual order z³.
Everything is smooth even as z → 0 in coordinates keeping rescaled
transverse frequency `η`. Here no cutoffs or radial dyadic yet.

See `Pennon.scroll` for the main identity. The key Ricci algebra
involves no matrix inversion: restricting h to ker ξ is like gauge
fixing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Est TensRing

open Ray Set
open Mat
open scoped Accelerate
attribute [local est] CAt.mv CAt.bil CAt.matInv

/-! ## Drum and force symbol -/

/-- A metric and direction. -/
abbrev Drum := Mat 4 × X 3

section
variable (d : Drum)

def tick := clock d.1 0 d.2
def qNull := cov d.1 0 d.2

/-- Spacetime velocity. -/
def course : X 4 := tick d • d.1.inv.mv (qNull d)

def dollar : ℝ := (2 * tick d)⁻¹

/-- Projection transverse to spatial momentum, expressed on spacetime. -/
def flap (n : X 3) : X 4 →L[ℝ] X 3 where
  toFun ξ := X.tail ξ - (n ⬝ᵥ X.tail ξ) • n
  map_add' := by
    intros; rw [X.tail_add, dotProduct_add, add_smul, add_sub_add_comm]
  map_smul' := by
    intros; rw [X.tail_smul, dotProduct_smul, RingHom.id_apply, smul_sub, smul_assoc]
  cont := by
    have h : Continuous (fun ξ : X 4 => X.tail ξ) := (X.tailL 3).continuous
    exact h.sub ((continuous_const.dotProduct h).smul continuous_const)

theorem flap_apply (n : X 3) (ξ : X 4) : flap n ξ = X.tail ξ - (n ⬝ᵥ X.tail ξ) • n := rfl

/-- Force coefficient (the force is summed over k i j against ∂_k h_ij). -/
def coin (l : Fin 3) (k i j : Fin 4) : ℝ :=
  dollar d * flap d.2 (Pi.single k 1) l * course d i * course d j

def face : Set Drum := {d | Temporal d.1 ∧ d.2 ⬝ᵥ d.2 = 1}

variable {d} (hd : d ∈ face)
include hd

theorem active : d.2 ≠ 0 := by
  intro h; have := hd.2; simp [h] at this

theorem root_pos : 0 < radicand d.1 0 d.2 := (radicand_zero_pos hd.1).mpr (active hd)
theorem tick_pos : 0 < tick d := clock_pos hd.1 (root_pos hd)

theorem course_time : course d 0 = 1 := by
  change clock _ _ _ * vel d.1 0 d.2 0 = _
  rw [clock_eq hd.1, inv_mul_cancel₀ (vel_pos hd.1 (root_pos hd)).ne']

theorem qNull_light : d.1.inv.bil (qNull d) (qNull d) = 0 := by
  simpa [qNull] using inv_bil_cov hd.1 (root_pos hd).le

omit hd in
private theorem lift_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Mat 4 × ℝ × X 3 → E} (h : CAt ⊤ u (d.1, 0, d.2)) :
    CAt ⊤ (fun d => u (d.1, 0, d.2)) d :=
  CAt.chain h (by est)

theorem tick_reg : CAt ⊤ tick d :=
  lift_reg (u := fun v => clock v.1 v.2.1 v.2.2) (clock_reg hd.1 (root_pos hd))

theorem qNull_reg : CAt ⊤ qNull d :=
  lift_reg (u := fun v => cov v.1 v.2.1 v.2.2) (cov_reg hd.1 (root_pos hd))

theorem dollar_reg : CAt ⊤ dollar d := by
  unfold dollar; est [tick_reg hd]
  exact mul_ne_zero (by norm_num) (tick_pos hd).ne'

theorem course_reg : CAt ⊤ course d := by
  unfold course; est [tick_reg hd, qNull_reg hd]
  exact hd.1.isMetric.det

theorem coin_reg (l k i j) : CAt ⊤ (fun d => coin d l k i j) d := by
  simp only [coin, flap_apply]; est [dollar_reg hd, course_reg hd]

end

theorem flap_sum (n : X 3) (ξ : X 4) (l) :
    (∑ k, ξ k * flap n (Pi.single k 1) l) = flap n ξ l := by
  have e : (∑ k, ξ k • Pi.single k 1) = ξ := by ext; simp [Pi.single_apply]
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    congrFun (congrArg (flap n) e) l

theorem coin_sum (d : Drum) (l) (ξ : X 4) (h : Mat 4) :
    (∑ k, ∑ i, ∑ j, coin d l k i j * ξ k * h i j) =
      dollar d * flap d.2 ξ l * h.bil (course d) (course d) := by
  unfold coin bil
  rw [← flap_sum]
  tens_ring

/-! ## Ricci symbol

The following three are named for the fields they'll be quantizing; A
is the frozen inverse metric.
-/

def churnSymbol (ξ : X 4) (h : Mat 4) (i j l : Fin 4) : ℝ :=
  ξ i * h j l + ξ j * h i l - ξ l * h i j

def currentSymbol (A : Mat 4) (ξ : X 4) (h : Mat 4) (k i j : Fin 4) : ℝ :=
  ∑ l, A k l * churnSymbol ξ h i j l

def torrentSymbol (A : Mat 4) (ξ : X 4) (h : Mat 4) : Mat 4 :=
  fun i j => ∑ k, (ξ j * currentSymbol A ξ h k k i - ξ k * currentSymbol A ξ h k j i)

theorem torrentSymbol_bil {A h : Mat 4} (a : A.Symm) (b : h.Symm)
    (ξ u v : X 4) :
    (torrentSymbol A ξ h).bil u v =
      A.bil ξ ξ * h.bil u v - (ξ ⬝ᵥ u) * h.bil (A.mv ξ) v -
      (ξ ⬝ᵥ v) * h.bil (A.mv ξ) u +
      (ξ ⬝ᵥ u) * (ξ ⬝ᵥ v) * (∑ i, ∑ j, A i j * h i j) := by
  unfold bil mv dotProduct torrentSymbol currentSymbol churnSymbol
  tens_ring [a, b]

theorem torrentSymbol_smul (A : Mat 4) (r : ℝ) (ξ : X 4) (h : Mat 4) :
    torrentSymbol A (r • ξ) h = r^2 • torrentSymbol A ξ h := by
  funext i j; simp only [torrentSymbol, currentSymbol, churnSymbol, Pi.smul_apply, smul_eq_mul]
  tens_ring

/-! ## The identity

We seek vanishing at glancing `Ω = 0` (the ray velocity annihilated
by frequency), near null (`S = 0` on characteristic frequencies).
The frequency decomposition isolates the transverse part z·U; z
is our angular resolution parameter.

We'll also decompose V itself; there we'll work on ker ξ:
projecting V there (`cut`) changes it only by Ω times a smooth vector.
We state the decompositions at once in resolved coordinates, so
vanishing amounts to explicit smooth factorizations.
-/

/-- Resolved frequency data: drum, width z, unit-scale frequency ξ,
and rescaled transverse component η. -/
abbrev Pennon := Drum × (ℝ × X 4 × X 3)

namespace Pennon
variable (p : Pennon)

abbrev z := p.2.1
abbrev ξ := p.2.2.1
abbrev η := p.2.2.2

def V := course p.1
def q := qNull p.1
/-- Inverse metric. -/
def g := p.1.1.inv

def Ω := p.ξ ⬝ᵥ p.V
def U := X.cons (-(p.η ⬝ᵥ X.tail p.V)) p.η
def S := p.g.bil p.ξ p.ξ
def E := p.g.bil p.U p.U
def sharp := p.g.mv p.ξ
def test := (p.ξ ⬝ᵥ p.ξ)⁻¹ • p.ξ

def a := p.1.2 ⬝ᵥ X.tail p.ξ
def T := p.g.bil dtCov (p.ξ + (p.a • p.q + p.z • p.U))

def b := tick p.1 * (p.test ⬝ᵥ p.q)
def transverse (u : X 4) := (p.test ⬝ᵥ u) • p.V - p.b • p.g.mv u

/-- Project vectors into the kernel of ξ. -/
def cut (u : X 4) := u - (p.ξ ⬝ᵥ u) • p.test
def A := p.cut (p.transverse p.U)
def B := p.cut (p.transverse dtCov)
def plus := p.cut p.V + p.z • p.A

private theorem tail_q : X.tail p.q = p.1.2 := X.tail_cons _ _
private theorem tail_U : X.tail p.U = p.η := X.tail_cons _ _

private theorem dual (u : X 4) :
    u ⬝ᵥ p.V = tick p.1 * p.g.bil u p.q := by
  rw [bil_eq_dot, V, course, dotProduct_smul]; rfl

private theorem polar (r : Mat 4) (hr : r.Symm) (u v : X 4) :
    r.bil u u = r.bil v v + r.bil (u-v) (u+v) := by
  rw [bil_sub_left, bil_add_right, bil_add_right, hr.bil v u]
  ring

variable {p} (hp : p.1 ∈ face)
section algebra
include hp

private theorem lor : IsLorentz p.g := hp.1.lorentz.inv
private theorem time : p.V 0 = 1 := course_time hp
private theorem light : p.g.bil p.q p.q = 0 := qNull_light hp

private theorem orth : p.U ⬝ᵥ p.V = 0 := by
  rw [X.dot_tail, tail_U, time hp, U, X.cons_zero, mul_one, neg_add_cancel]

private theorem orth' : p.g.bil p.U p.q = 0 := by
  have h := orth hp
  rw [dual] at h
  exact (mul_eq_zero.mp h).resolve_left (tick_pos hp).ne'

theorem pos (hn : p.1.2 ⬝ᵥ p.η = 0) (hne : p.η ≠ 0) : 0 < p.E := by
  by_contra! h
  have ne : p.q ≠ 0 := fun e => active hp (by rw [← tail_q, e]; rfl)
  obtain ⟨a, e⟩ := (lor hp).ortho_causal (light hp).le h ne
    (((lor hp).symm.bil _ _).trans (orth' hp))
  have v : p.η = a • p.1.2 := by rw [← tail_U, e, X.tail_smul, tail_q]
  rw [v, dotProduct_smul, hp.2, smul_eq_mul, mul_one] at hn
  exact hne (by rw [v, hn, zero_smul])

variable (he : p.z • p.η = flap p.1.2 p.ξ)
include he

/-- Decompose the frequency into null + transverse + phase components. -/
theorem frequency : p.ξ = p.a • p.q + p.z • p.U + p.Ω • dtCov := by
  have det (u v) (e : X.tail u = X.tail v) (h : u ⬝ᵥ p.V = v ⬝ᵥ p.V) : u = v := by
    rw [X.dot_tail, X.dot_tail v, e, time hp] at h
    exact X.ext_tail (by simpa using h) e
  apply det
  · have : X.tail (dtCov : X 4) = 0 := by ext; simp [X.tail, dtCov]
    rw [X.tail_add, X.tail_add, X.tail_smul, X.tail_smul, X.tail_smul,
      this, smul_zero, add_zero, tail_q, tail_U, he, flap_apply, a]
    abel
  · rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dual p p.q, light hp, orth hp]
    simp [dtCov, time hp, Ω]

/-- Modulo Ω, the dispersion polynomial reduces to z² times a
nondegenerate factor (off core). -/
theorem cone : p.S = p.z ^ 2 * p.E + p.Ω * p.T := by
  rw [S, polar _ (lor hp).symm p.ξ (p.a • p.q + p.z • p.U),
    sub_eq_of_eq_add' (frequency hp he), bil_smul_left, smul_eq_mul, T, E]
  congr 1
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, smul_eq_mul]
  rw [light hp, (lor hp).symm.bil p.q p.U, orth' hp]
  ring

omit hp he
variable (hne : p.ξ ≠ 0)
include hne

theorem test_eq : p.ξ ⬝ᵥ p.test = 1 := by
  rw [test, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀]
  exact mt dotProduct_self_eq_zero.mp hne

include hp he in
/-- Decompose V (modulo test) as multiple of sharp + transverse and phase terms. -/
theorem decompose :
    p.cut p.V - p.z • p.A = p.b • p.cut p.sharp + p.Ω • p.B := by
  have zero : p.transverse p.q = 0 := by
    rw [transverse, b, show p.V = tick p.1 • p.g.mv p.q from rfl]
    module
  have eq : p.V = p.b • p.sharp + p.transverse p.ξ := by
    rw [transverse, dotProduct_comm, test_eq hne, one_smul, sharp, add_sub_cancel]
  have split : p.transverse p.ξ =
      p.a • p.transverse p.q + p.z • p.transverse p.U + p.Ω • p.transverse dtCov := by
    rw [frequency hp he]
    simp only [transverse, dotProduct_add, dotProduct_smul, mv_add, mv_smul, smul_eq_mul]
    module
  rw [eq, split, zero, smul_zero, zero_add]
  simp only [A, B, cut, dotProduct_add, dotProduct_smul, smul_eq_mul]
  module

private theorem cut_eq (u) : p.ξ ⬝ᵥ p.cut u = 0 := by
  rw [cut, dotProduct_sub, dotProduct_smul, test_eq hne, smul_eq_mul, mul_one, sub_self]

private theorem plus_kernel : p.ξ ⬝ᵥ p.plus = 0 := by
  rw [plus, dotProduct_add, dotProduct_smul, A, cut_eq hne, cut_eq hne, smul_zero, add_zero]

variable {h : Mat 4} (hs : h.Symm)
include hp hs

-- Restricted Ricci symbol gives back h times dispersion;
-- apply this on A, which is in ker ξ.

theorem restrict_A : (torrentSymbol p.g p.ξ h).bil p.A p.A = p.S * h.bil p.A p.A := by
  rw [torrentSymbol_bil (lor hp).symm hs, A, cut_eq hne, S]; ring

-- A mixed component instead gives a contraction of h with
-- projected sharp (metric dual to ξ). No gauge choice needed.

theorem contract :
    h.bil (p.cut p.sharp) p.plus = -(torrentSymbol p.g p.ξ h).bil p.test p.plus := by
  rw [torrentSymbol_bil (lor hp).symm hs, test_eq hne, plus_kernel hne, cut, sharp,
    ← bil_eq_dot, bil_sub_left, bil_smul_left, smul_eq_mul]
  ring

omit hp hne hs
variable (p)

/-! Coefficients -/

def helm₀ (h : Mat 4) :=
  h.bil p.test (p.V + p.cut p.V) + h.bil p.B p.plus

def after (rim : Bool) : ℝ := if rim then p.E⁻¹ else 0

def charge (l : Fin 3) := dollar p.1 * p.η l

/-- Correction coefficient; multiply by z. -/
def helm (rim : Bool) (l : Fin 3) (h : Mat 4) :=
  -(p.charge l * (p.helm₀ h - p.after rim * p.T * h.bil p.A p.A))

/-- Glancing coefficient, multiply by z³ on core only. -/
def lee (l : Fin 3) (h : Mat 4) := p.charge l * h.bil p.A p.A

/-- Ricci coefficient; multiply by z. -/
def hawser (rim : Bool) (l : Fin 3) (i j : Fin 4) :=
  p.charge l * (-p.b * p.test i * p.plus j +
    p.after rim * p.A i * p.A j)

private theorem hawser_sum (r l) (R : Mat 4) :
    (∑ i, ∑ j, p.hawser r l i j * R i j) =
      p.charge l * (-p.b * R.bil p.test p.plus +
        p.after r * R.bil p.A p.A) := by
  unfold hawser bil
  tens_ring

variable {p}
include hp he hne hs

-- The principal cancellation, modulo transport and Ricci:
-- restricting to ker ξ then absorbing the sharp component by
-- contract, we get factors of z on both slots.

private theorem before :
    h.bil p.V p.V =
      p.Ω * p.helm₀ h -
      p.b * (torrentSymbol p.g p.ξ h).bil p.test p.plus +
      p.z ^ 2 * h.bil p.A p.A := by
  have gap : p.V - p.cut p.V = p.Ω • p.test := sub_sub_cancel _ _
  rw [polar _ hs p.V (p.cut p.V), gap, bil_smul_left,
    polar _ hs (p.cut p.V) (p.z • p.A), decompose hp he hne, ← plus,
    bil_smul_left, bil_smul_right, bil_add_left,
    bil_smul_left, bil_smul_left, contract hp hne hs]
  simp only [smul_eq_mul, helm₀]
  ring

def small (z : ℝ) (rim : Bool) : ℝ := if rim then 0 else z ^ 3

/-- Main identity, gaining one more power of z in passing to
the force (transverse projection). -/
theorem scroll (rim : Bool) (hr : rim = true → p.E ≠ 0) (l : Fin 3) :
    dollar p.1 * flap p.1.2 p.ξ l * h.bil p.V p.V +
      p.Ω * (p.z * p.helm rim l h) =
        small p.z rim * p.lee l h +
        p.z * (∑ i, ∑ j, p.hawser rim l i j * torrentSymbol p.g p.ξ h i j) := by
  have e : dollar p.1 * flap p.1.2 p.ξ l = p.z * p.charge l := by
    rw [charge, ← he, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, before hp he hne hs, helm, lee, hawser_sum, restrict_A hp hne hs, cone hp he]
  -- Off core: use E ≠ 0 to shift even the cubic term into Ricci + Ω.
  have s : small p.z rim = p.z ^ 3 * (1 - p.after rim * p.E) := by
    cases rim
    · simp [small, after]
    · simp [small, after, hr rfl]
  rw [s]
  ring

end algebra

/-! ## Smoothness on the resolved space -/

def place (r : Bool) : Set Pennon :=
  {p | p.1 ∈ face ∧ p.ξ ≠ 0 ∧ (r = true → p.E ≠ 0)}

variable {rim : Bool} (here : p ∈ place rim)
include here

theorem coefficients_reg (l) :
    (∀ h, CAt ⊤ (fun p => p.helm rim l h) p) ∧
    (∀ h, CAt ⊤ (fun p => p.lee l h) p) ∧
    (∀ i j, CAt ⊤ (fun p => p.hawser rim l i j) p) := by
  have dV : CAt ⊤ V p :=
    CAt.chain (f := Prod.fst) (g := course) (course_reg here.1) (by est)
  have dq : CAt ⊤ q p :=
    CAt.chain (f := Prod.fst) (g := qNull) (qNull_reg here.1) (by est)
  have dg : CAt ⊤ g p := by unfold g; est; exact here.1.1.isMetric.det
  have dz : CAt ⊤ z p := by unfold z; est
  have dξ : CAt ⊤ ξ p := by unfold ξ; est
  have dη : CAt ⊤ η p := by unfold η; est
  have dU : CAt ⊤ U p := by unfold U; est
  have dT : CAt ⊤ T p := by unfold T a; est
  have dt : CAt ⊤ test p := by unfold test; est; exact mt dotProduct_self_eq_zero.mp here.2.1
  have db : CAt ⊤ b p := by unfold b; est [tick_reg here.1]
  have dA : CAt ⊤ A p := by unfold A transverse cut; est
  have dB : CAt ⊤ B p := by unfold B transverse cut; est
  have dP : CAt ⊤ plus p := by unfold plus cut; est
  have dx : CAt ⊤ (fun p => p.after rim) p := by
    cases rim
    · exact contDiffAt_const
    · change CAt _ (fun p => p.E⁻¹) p
      unfold E; est
      exact here.2.2 rfl
  have dc : CAt ⊤ (fun p => p.charge l) p := by unfold charge; est [dollar_reg here.1]
  refine ⟨fun h => ?_, fun h => ?_, fun i j => ?_⟩
  · unfold helm helm₀ cut; est
  · unfold lee; est
  · unfold hawser; est

end Pennon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail
