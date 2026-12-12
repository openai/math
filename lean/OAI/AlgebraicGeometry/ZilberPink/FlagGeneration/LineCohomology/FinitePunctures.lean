module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FiberData
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Evaluation

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Logarithmic at finite punctures

Read the residue directly.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)
variable {p : B.H.Pt} {Y : Type} [TopologicalSpace Y] (V : View G p Y)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h

open FiberVariation

omit h in
lemma root_of {c} (hc : c ∉ Set.range V.z) : (G.eval p).eval c = 0 :=
  not_not.mp fun n => hc (V.range_z.symm ▸ (show c ∈ plane G p from n))

lemma log_local {c} (b : ℂ[X]) (A : Matrix n n ℂ[X])
    (hb : b.eval c ≠ 0)
    (he : ∀ y, let z := V.z y;
        ((G.eval p).eval z)⁻¹ • (L.num p).map (·.eval z) =
        (z-c)⁻¹ • (b.eval z)⁻¹ • A.map (·.eval z)) :
    LogAt (fun y => V.z y - c) (L.fiberVariation V).P ((b.eval c)⁻¹ • A.map (·.eval c)) := by
  refine ⟨fun s => (b.eval (s+c))⁻¹ • A.map (·.eval (s+c)), fun i j => ?_, by simp only [zero_add], ?_⟩
  · exact (((analytic_poly b _).inv (by rwa [zero_add])).mul
      (analytic_poly (A i j) _)).comp (analyticAt_id.add analyticAt_const)
  · filter_upwards with t y e
    have eq : (fun s => s+c) =ᶠ[𝓝 t] (V.z ∘ y) :=
      e.2.mono fun _ hs => (sub_eq_iff_eq_add.mp hs).symm
    have g := V.glow e.1 ((analyticAt_id.add analyticAt_const).congr eq)
      (((hasDerivAt_id t).add_const c).congr_of_eventuallyEq eq.symm)
    apply (h.cloud_der V g).congr_deriv
    rw [one_smul, ← Matrix.mul_smul, he, Matrix.mul_smul,
      show V.z (y t) = t+c from eq.symm.eq_of_nhds, add_sub_cancel_right]

-- Same computation also in Lattice.Germ, reg_div
omit h in
lemma simple_factor {c} (hc : c ∉ Set.range V.z) :
    ∃ b : ℂ[X], G.eval p = (Polynomial.X - Polynomial.C c) * b ∧
      (derivative (G.eval p)).eval c = b.eval c := by
  obtain ⟨b,e⟩ := dvd_iff_isRoot.mpr (root_of V hc)
  refine ⟨_,e,?_⟩
  rw [e,derivative_mul]; simp

lemma simple_log {c} (hc : c ∉ Set.range V.z) (s : ¬ Geometry.Special p c) :
    ∃ R, LogAt (fun y => V.z y - c) (L.fiberVariation V).P R ∧ Band R := by
  obtain ⟨b,e,d⟩ := simple_factor V hc
  refine ⟨_,?_, h.simple _ _ (root_of V hc) s⟩
  have n := h.geom.simple _ _ (root_of V hc) s
  rw [d] at n ⊢
  apply h.log_local V _ _ n
  intro y
  dsimp only
  rw [e,eval_mul,eval_sub,eval_X,eval_C,mul_inv, mul_smul]

lemma clean (s : ¬ Geometry.Edge p) : (L.fiberVariation V).Clean :=
  fun _ hc => h.simple_log V hc (fun a => s a.1)

omit h in
lemma take_X {f : ℂ[X]} (h : f.coeff 0 = 0) : f = Polynomial.X * f.divX := by
  simpa only [h,map_zero,add_zero] using (X_mul_divX_add f).symm

lemma finite_log (c) (hc : c ∉ Set.range V.z) :
    ∃ R, LogAt (fun y => V.z y - c) (L.fiberVariation V).P R ∧
      (Band R ∨ IsNilpotent (R-1)) := by
  by_cases m : Geometry.Special p c
  swap
  · obtain ⟨r,a,b⟩ := h.simple_log V hc m
    exact ⟨_,a,.inl b⟩
  obtain ⟨e,rfl⟩ := m
  let b := (G.eval p).divX.divX
  let a := (L.num p).map divX
  obtain ⟨n,g⟩ := h.double p e
  obtain ⟨l,d⟩ := h.geom.double p e
  have b0 : b.eval 0 = (G.eval p).coeff 2 := by
    rw [← coeff_zero_eq_eval_zero, coeff_divX, coeff_divX]
  have a0 : a.map (·.eval 0) = (L.num p).map (·.coeff 1) := by
    ext i j
    change ((L.num p i j).divX).eval _ = _
    rw [← coeff_zero_eq_eval_zero, coeff_divX]; rfl
  refine ⟨_, h.log_local V b a (b0.symm ▸ d) ?_, .inr ?_⟩
  · intro y z
    have fb : (G.eval p).eval z = z * (z * b.eval z) := by
      rw [take_X (h.eval_zero p), take_X (f := (G.eval p).divX) (by rwa [coeff_divX]),
        eval_mul, eval_mul, eval_X]
    have fa : (L.num p).map (·.eval z) = z • a.map (·.eval z) := by
      ext i j
      rw [map_apply, take_X (f := L.num p i j) (congrArg (fun m => m i j) n),
        eval_mul, eval_X]; rfl
    rw [sub_zero, fb, fa, smul_smul, smul_smul, mul_comm z (z * _),
      mul_inv, inv_mul_cancel_right₀ (V.nz y), mul_inv]
  · rw [b0,a0]; exact g
