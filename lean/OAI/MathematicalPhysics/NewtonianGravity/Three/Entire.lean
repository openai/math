module

public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Complex
public import OAI.MathematicalPhysics.NewtonianGravity.Cplx.CplxLinear
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Change
import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact
import OAI.MathematicalPhysics.NewtonianGravity.Extension
import OAI.MathematicalPhysics.NewtonianGravity.Gateaux

/-!
# Analytic estimates for lifted maps

Bridge from lift estimates on a complex ball (in the sup norm over complex coordinates)
to the canonical `ABound` analytic estimate, with no loss of radius.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Cplx Metric

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-- Isometric identification of the canonical complexification `Cplx E` with `X`. -/
abbrev CModel (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] :=
  Cplx E ≃ₗᵢ[ℂ] X

namespace CModel

variable {E F X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Real inclusion. -/
def inc (d : CModel E X) : E →+ X where
  toFun x := d (ofReal x)
  map_zero' := map_zero d
  map_add' x y := by rw [ofReal_add, map_add]

theorem inc_apply (d : CModel E X) (x : E) : d.inc x = d (ofReal x) := rfl

/-- Identify the complexification of `ℝ` with `ℂ`. -/
def scalar : CModel ℝ ℂ := realEquiv

@[simp] theorem inc_scalar (x : ℝ) : scalar.inc x = x := rfl

/-- Binary product. -/
def prod (d : CModel E X) (e : CModel F Y) : CModel (E × F) (X × Y) :=
  prodEquiv.trans
    { toLinearEquiv := d.toLinearEquiv.prodCongr e.toLinearEquiv
      norm_map' z := by
        change ‖(d z.1, e z.2)‖ = ‖z‖
        rw [Prod.norm_mk, Prod.norm_def, d.norm_map, e.norm_map] }

@[simp] theorem inc_prod (d : CModel E X) (e : CModel F Y) (x : E × F) :
    (d.prod e).inc x = (d.inc x.1, e.inc x.2) := rfl

@[simp] theorem norm_inc (d : CModel E X) (x : E) : ‖d.inc x‖ = ‖x‖ := by
  rw [inc_apply, d.norm_map, norm_ofReal]

@[simp] theorem dist_inc (d : CModel E X) (x y : E) :
    dist (d.inc x) (d.inc y) = dist x y := by
  rw [dist_eq_norm, ← map_sub, norm_inc, dist_eq_norm]

variable {ι : Type*} [Fintype ι] {P Q : ι → Type*}
  [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)]
  [∀ i, NormedAddCommGroup (Q i)] [∀ i, NormedSpace ℂ (Q i)]

/-- Finite product. -/
def pi (d : ∀ i, CModel (P i) (Q i)) : CModel (∀ i, P i) (∀ i, Q i) :=
  (piEquiv P).trans
    { toLinearEquiv := LinearEquiv.piCongrRight fun i => (d i).toLinearEquiv
      norm_map' z := by
        change ‖fun i => d i (z i)‖ = ‖z‖
        simp only [Pi.norm_def, LinearIsometryEquiv.nnnorm_map] }

@[simp] theorem inc_pi (d : ∀ i, CModel (P i) (Q i)) (x : ∀ i, P i) :
    (pi d).inc x = fun i => (d i).inc (x i) := rfl

end CModel

section

variable {E F G X Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- A real function and its entire extension, in specified models of
the complexifications of source and target. -/
structure Entire (a : CModel E X) (b : CModel F Y) (f : E → F) (φ : X → Y) : Prop where
  diff : Differentiable ℂ φ
  match_real (x) : φ (a.inc x) = b.inc (f x)

namespace Entire

variable {a : CModel E X} {b : CModel F Y} {c : CModel G Z}
  {f g : E → F} {φ ψ : X → Y}

private theorem analytic [CompleteSpace F] (h : Entire a b f φ) (z : Cplx E) :
    AnalyticAt ℂ (b.symm ∘ φ ∘ a) z :=
  DifferentiableOn.analyticAt_banach (b.symm.toContinuousLinearEquiv.differentiable.comp
    (h.diff.comp a.toContinuousLinearEquiv.differentiable)).differentiableOn
    Filter.univ_mem

theorem extend_eq [CompleteSpace F] (h : Entire a b f φ) :
    extend f = b.symm ∘ φ ∘ a := by
  refine Cplx.extend_eq (fun z _ => h.analytic z) fun y => ?_
  change b.symm (φ (a.inc y)) = _
  rw [h.match_real]
  exact b.symm_apply_apply _

/-- Bound on complex ball gives analytic bound. -/
theorem aBound [CompleteSpace F] (h : Entire a b f φ) {x : E} {r M : ℝ}
    (hm : ∀ z ∈ ball (a.inc x) r, ‖φ z‖ ≤ M) : ABound r f x M := by
  rw [ABound, h.extend_eq]
  refine ⟨fun z _ => h.analytic z, fun z hz => ?_⟩
  exact (b.symm.norm_map _).trans_le (hm (a z) ((a.dist_map z (ofReal x)).trans_lt hz))

theorem comp {g : F → G} {ψ : Y → Z} (hg : Entire b c g ψ) (hf : Entire a b f φ) :
    Entire a c (fun x => g (f x)) (fun z => ψ (φ z)) :=
  ⟨hg.diff.comp hf.diff, fun x => by rw [hf.match_real, hg.match_real]⟩

theorem id : Entire a a (fun x => x) (fun z => z) := ⟨differentiable_id, fun _ => rfl⟩

theorem const (y : F) : Entire a b (fun _ => y) (fun _ => b.inc y) :=
  ⟨differentiable_const _, fun _ => rfl⟩

theorem add (hf : Entire a b f φ) (hg : Entire a b g ψ) :
    Entire a b (fun x => f x + g x) (fun z => φ z + ψ z) :=
  ⟨hf.diff.add hg.diff, fun x => by rw [hf.match_real, hg.match_real, map_add]⟩

theorem sub (hf : Entire a b f φ) (hg : Entire a b g ψ) :
    Entire a b (fun x => f x - g x) (fun z => φ z - ψ z) :=
  ⟨hf.diff.sub hg.diff, fun x => by rw [hf.match_real, hg.match_real, map_sub]⟩

theorem variation (hf : Entire a b f φ) (x₀ : E) :
    Entire a b (fun x => f x - f x₀) (fun z => φ z - φ (a.inc x₀)) := by
  rw [hf.match_real]
  exact hf.sub (const _)

theorem fst : Entire (a.prod b) a Prod.fst Prod.fst :=
  ⟨differentiable_fst, fun _ => rfl⟩

theorem snd : Entire (a.prod b) b Prod.snd Prod.snd :=
  ⟨differentiable_snd, fun _ => rfl⟩

theorem pair {g : E → G} {ψ : X → Z} (hf : Entire a b f φ) (hg : Entire a c g ψ) :
    Entire a (b.prod c) (fun x => (f x, g x)) (fun z => (φ z, ψ z)) :=
  ⟨hf.diff.prodMk hg.diff, fun x => Prod.ext (hf.match_real x) (hg.match_real x)⟩

end Entire
end

variable {d : ℕ}

open CModel

namespace Pairs

/-- The complexification is canonically the space of complex pairs. -/
def model : CModel (Pairs d ℝ) (Pairs d ℂ) :=
  CModel.pi fun _ => scalar

@[simp] theorem inc_model (x : Pairs d ℝ) :
    model.inc x = castVec Complex.ofRealHom x := rfl

end Pairs

open Pairs
namespace Lift.Good

variable {A B : Lift d ℂ}

theorem entire_f (h : A.Good) : Entire model model A.realPart.f A.f :=
  ⟨h.f, h.real.rel.f⟩

theorem entire_k (h : A.Good) : Entire model scalar A.realPart.k A.k :=
  ⟨h.k, h.real.rel.k⟩

theorem entire_cot (h : A.Good) : Entire model scalar A.realPart.cot A.cot :=
  ⟨h.toExact.cot, h.real.rel.cot⟩

theorem entire_eval (h : A.Good) :
    Entire (model.prod scalar) (model.prod scalar) A.realPart.eval A.eval :=
  (h.entire_f.comp Entire.fst).pair (Entire.snd.add (h.entire_k.comp Entire.fst))

variable {x : Pairs d ℝ} {r M : ℝ}

theorem aBound (h : A.Good)
    (hb : ∀ z ∈ ball (castVec Complex.ofRealHom x) r, ‖A.f z‖ ≤ M ∧ ‖A.k z‖ ≤ M) :
    ABound r (fun y => (A.realPart.f y, A.realPart.k y)) x M :=
  (h.entire_f.pair h.entire_k).aBound fun z hz => max_le_iff.mpr (hb z hz)

theorem aBound_sub (h : A.Good) (h' : B.Good)
    (hb : ∀ z ∈ ball (castVec Complex.ofRealHom x) r,
      ‖A.f z - B.f z‖ ≤ M ∧ ‖A.k z - B.k z‖ ≤ M) :
    ABound r (fun y => (A.realPart.f y, A.realPart.k y) - (B.realPart.f y, B.realPart.k y)) x M :=
  ((h.entire_f.pair h.entire_k).sub (h'.entire_f.pair h'.entire_k)).aBound
    fun z hz => max_le_iff.mpr (hb z hz)

end Lift.Good
end OAI.MathematicalPhysics.NewtonianGravity.Three
