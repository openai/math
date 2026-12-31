module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Price

/-!
# Digit packets around the octave

General (unfolded and folded) transactions. `Clip` is a packet.
`Clip.cut` folds it to tests on one octave.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel

open ArithmeticGeometry.Langlands

open Digit Reading Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]
variable {D : Type} [AddCommGroup D] [Finite D]
local notation "R" => AinfC p
variable {N : Type} [Nontrivial N] [VerticalSystem]
variable {c : LocalScene p N} {a : Apt N} {t : ℝ}

open Copy

def turn (r : Row p D) (j : ℤ) : DA p D →ₗ[R] DA p (ZMod (p^r.k)) :=
  DA.extend p ((DA.frob p _ j).comp (r.f.toAddMonoidHom.comp (DA.ι p)))

def twist (r : Row p D) (j : ℤ) : Row p D := ⟨r.k,turn r j,0⟩

section
omit [VerticalSystem]

open scoped TensorProduct in
private lemma frob_coeff (k) (j : ℤ) (z : R) :
    DA.frob p _ j (DA.ofCoeff p k z) = DA.ofCoeff p k (boxPhi p j z) := by
  rw [DA.ofCoeff_apply,DA.ofCoeff_apply]
  unfold DA.frob DA.ι
  let f := (boxPhi p j).toAddEquiv.toAddMonoidHom.toIntLinearMap
  change TensorProduct.map f LinearMap.id (z • ((1 : R) ⊗ₜ[ℤ] (1 : ZMod (p^k)))) =
    f z • ((1 : R) ⊗ₜ[ℤ] (1 : ZMod (p^k)))
  simp [TensorProduct.smul_tmul']

lemma twist_digit {r : Row p D} {y : D → R}
    (hy : ∀ i, DA.ofCoeff p r.k (y i) = r.f (DA.ι p i)) (j) :
    (twist r j).reading = digit r.k (boxPhi p j ∘ y) := by
  apply Row.reading_digit
  intro i
  change DA.ofCoeff p r.k (boxPhi p j (y i)) = turn r j (DA.ι p i)
  unfold turn
  rw [← frob_coeff, hy, DA.extend_ι]
  rfl

omit [Finite D] in
lemma turn_apply (r : Row p D) (j d) :
    turn r j (DA.ι p d) = DA.frob p _ j (r.f (DA.ι p d)) := by
  exact DA.extend_ι p ((DA.frob p _ j).comp (r.f.toAddMonoidHom.comp (DA.ι p))) d

end

structure Clip (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] [Finite D] where
  t : ℝ
  b : ℝ
  hb : 0 ≤ b
  home : Cut p D
  nonneg : ∀ i q, 0 ≤ home.d i q

namespace Clip
variable (g : Clip p D)

def base (q : Plane) := g.t * q.im + g.b * q.re⁺

def demand (i) (j : ℤ) (q : Plane) :=
  g.t * q.im + (p:ℝ)^j * g.home.d i (((p:ℝ)^j)⁻¹ • q)

def state (c : LocalScene p N) (a) :=
  g.home.state c a g.t ⊔ c.D.record (a.atTime g.t g.b) id

section
omit [VerticalSystem]

lemma amp (p : ℕ) [Fact p.Prime] (j : ℤ) : 0 < (p:ℝ)^j :=
  zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

lemma demand_scale (i j q) :
    g.demand i j (((p:ℝ)^j) • q) = (p:ℝ)^j * (g.home.d i q + g.t * q.im) := by
  rw [demand, inv_smul_smul₀ (amp p j).ne', Complex.real_smul, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re]
  ring

lemma lsc (i) : LowerSemicontinuous (g.home.d i) := by
  simpa [posPart_eq_self.mpr (g.nonneg ..)] using (g.home.valid i).lsc

lemma depth_base : IsDepth g.base :=
  IsDepth.of_continuous (by unfold base; fun_prop)

lemma depth (i j) : IsDepth (g.demand i j) := by
  refine IsDepth.of_lsc ((show Continuous (fun q : Plane => g.t * q.im) by fun_prop
    ).lowerSemicontinuous.add ?_)
  have h := (g.lsc i).comp (show Continuous (fun q : Plane => ((p:ℝ)^j)⁻¹ • q) by fun_prop)
  intro q r hr
  exact (h q _ ((div_lt_iff₀' (amp p j)).mpr hr)).mono fun _ hx =>
    (div_lt_iff₀' (amp p j)).mp hx

end

variable (A : Axes p D) (o : Octave p)

/-- Folded tests. -/
def cut : Cut p D where
  I := A.I ⊕ (g.home.I × ℤ)
  r := Sum.elim A.row fun i => twist (g.home.r i.1) i.2
  d := fun k => o.band.indicator (Sum.elim (fun _ => g.base)
    (fun i => g.demand i.1 i.2) k)
  valid k := (show IsDepth _ by
    cases k
    · exact g.depth_base
    · exact g.depth _ _).indicator isOpen_slab

omit [VerticalSystem] in
lemma on : (g.cut A o).On o := fun _ _ h => (Set.indicator_of_notMem h _).le

def spot (b : ℝ) : Plane := ⟨b,g.t⟩

omit [VerticalSystem] in
lemma baseline (q) : g.base q = max ⟪g.spot 0,q⟫ ⟪g.spot g.b,q⟫ := by
  simp [base,posPart,spot,mul_max_of_nonneg _ _ g.hb,
    add_max,max_comm,add_comm]
  ring_nf

end Clip
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel
