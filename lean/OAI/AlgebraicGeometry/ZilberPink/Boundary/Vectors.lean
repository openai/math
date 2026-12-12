module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalGroup
public import OAI.NumberTheory.Transcendence.Groups.Affine.Null

/-!
# GL action on vectors

Some notation and elementary API.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Action on vectors. -/
def run (g : GL n ℂ) : Module.End ℂ (n → ℂ) :=
  g.val.mulVecLin

lemma run_eq (g : GL n ℂ) (v) : run g v = g.val *ᵥ v := rfl

lemma run_one (v : n → ℂ) : run 1 v = v :=
  one_mulVec _

lemma run_mul (g h : GL n ℂ) (v) : run (g * h) v = run g (run h v) :=
  (mulVec_mulVec ..).symm

lemma run_mul_inv (g : GL n ℂ) (v) : run g (run g⁻¹ v) = v := by
  rw [← run_mul, mul_inv_cancel, run_one]

lemma run_inv_mul (g : GL n ℂ) (v) : run g⁻¹ (run g v) = v := by
  rw [← run_mul, inv_mul_cancel, run_one]

lemma run_bij (g : GL n ℂ) : Function.Bijective (run g) :=
  ⟨(Function.LeftInverse.injective (run_inv_mul g)), fun v => ⟨_, run_mul_inv g v⟩⟩

lemma run_inj (g : GL n ℂ) : Function.Injective (run g) :=
  (run_bij g).1

lemma run_ext {g h : GL n ℂ} (he : ∀ v, run g v = run h v) : g = h :=
  Units.ext (toLin'.injective (LinearMap.ext he))
lemma run_ext_sub {G : Subgroup (GL n ℂ)} {g h : G}
    (he : ∀ v, run g.val v = run h.val v) : g = h :=
  Subtype.ext (run_ext he)

lemma twist_run (σ : GalC) (g : GL n ℂ) (v) :
    twist σ (run g v) = run (twist σ g) (twist σ v) :=
  twist_gl_smul σ g v

@[fun_prop] lemma run_regular {X : Type} [Preaffine X]
    {g : X → GL n ℂ} {v : X → (n → ℂ)} (hg : Regular g) (hv : Regular v) :
    Regular (fun x => run (g x) (v x)) :=
  hg.units_val.matrix_mulVec hv

lemma regular_run {X : Type} [Preaffine X] [Affine X]
    {g : X → GL n ℂ} (h : ∀ v, Regular fun x => run (g x) v) :
    Regular g := by
  refine regular_GL_iff_val.mpr (regular_matrix fun i j => ?_)
  refine ((h (Pi.single j 1)).apply i).congr fun x => ?_
  simp [run_eq, mulVec_single]

lemma run_single (g : GL n ℂ) (i j) : run g (Pi.single j 1) i = g.val i j := by
  simp [run_eq, mulVec_single]

variable {a : Module.End ℂ (n → ℂ)}

/-- Construct an element of GL from an injective endomorphism. -/
def ofInj (a : Module.End ℂ (n → ℂ)) (h : Function.Injective a) : GL n ℂ :=
  GeneralLinearGroup.toLin.symm
    ((Module.End.isUnit_iff a).mpr ⟨h, LinearMap.injective_iff_surjective.mp h⟩).unit

lemma run_ofInj (h : Function.Injective a) : run (ofInj a h) = a := by
  change (GeneralLinearGroup.toLin _).val = _
  rw [ofInj, MulEquiv.apply_symm_apply]
  rfl

lemma run_scalar (t : ℂˣ) (v : n → ℂ) :
    run (GeneralLinearGroup.scalar n t) v = (t:ℂ) • v := by
  rw [run_eq, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  ext
  simp

end OAI.AlgebraicGeometry.ZilberPink.Boundary
