module

import OAI.NumberTheory.Transcendence.Geo.QC.Push
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import Mathlib.RingTheory.Flat.TorsionFree
import OAI.NumberTheory.Transcendence.Geo.QC.Affine
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SectionScalar
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutEuler
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Fit
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Basis

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD



open Module

variable {k : Type} [Field k]

theorem _root_.OAI.NumberTheory.Transcendence.ModSh.sections_discrete {X : Scheme.{0}}
    [DiscreteTopology X] (M : X.Mod) :
    Function.Bijective (fun (s : M.Sections) (x : X) => s x ()) := by
  refine ⟨fun s t h => Sheets.Hom.ext (funext fun x => funext fun _ => congrFun h x), ?_⟩
  intro v
  have hv : M.sheets.Global v := by
    apply Sheets.global_of_regAt
    intro x
    obtain ⟨t,ht,e⟩ := M.exists_regAt (v x)
    exact Sheets.RegAt.congr ht (by simpa [nhds_discrete] using e)
  exact ⟨⟨fun x _ => v x, fun _ _ _ => hv _⟩, rfl⟩

private theorem euler_fin {X : Scheme.{0}} (π : X ⟶ Sp k) [IsFinite π]
    {M : X.Mod} (h : M.QC) {ι : Type} [Fintype ι]
    (b : ∀ x, letI := Module.compHom (M x) (π.spStalk x); Nonempty (Basis ι k (M x))) :
    M.euler π = Nat.card X * (Fintype.card ι : ℤ) := by
  have := π.finite_of_isFinite_field
  let := Fintype.ofFinite X
  have := π.discrete_of_isFinite_field
  have := isAffine_of_isAffineHom π
  let (x : X) := Module.compHom (M x) (π.spStalk x)
  let := M.sectionScalar π
  have (x : X) : Module.Finite k (M x) := .of_basis (b x).some

  let g : M.Sections →ₗ[k] ∀ x, M x :=
    { toFun := fun s x => s x ()
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hr (x) := finrank_eq_card_basis (b x).some
  rw [ModSh.euler_of_acyclic π h.acyclic, ← ModSh.finrank_sections]
  change (finrank k M.Sections : ℤ) = _
  rw [(LinearEquiv.ofBijective g M.sections_discrete).finrank_eq, finrank_pi_fintype]
  simp [hr, Nat.card_eq_fintype_card]

namespace Panel

open BFlag

variable {d : ℕ} (P : Panel k d)

theorem euler_K {b : Side} {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    {M : (P.K b m n).Mod} (hq : M.QC)
    (hr : ∀ p, Nonempty (Basis (Fin r) ((P.K b m n).Os p) (M p))) :
    M.euler (P.πK b m n) = d * ((m : ℤ) * n * r) := by
  have hd : Nat.card (P.K b m n) = d :=
    (Nat.card_congr (Equiv.ofBijective _ (P.pointK_bijective hm hn b)).symm).trans
      (Nat.card_fin d)
  rw [euler_fin _ hq (ι := (Fin m × Fin n) × Fin r), hd]
  · simp
  intro p
  let := Module.compHom (M p) ((P.πK b m n).spStalk p)
  let := P.algebraK p
  have : IsScalarTower k ((P.K b m n).Os p) (M p) :=
    ⟨fun c y z => by
      let a : (P.K b m n).𝒪 p := y
      change ((P.πK b m n).spStalk p c * a) • z = (P.πK b m n).spStalk p c • (a • z)
      exact mul_smul _ _ _⟩
  exact ⟨(P.monomialBasis p).smulTower (hr p).some⟩


variable {m r : ℕ}

theorem axisD_reg_module (hm : 0 < m) {M : (P.D m).Mod}
    (h : ∀ b, let p := P.pointD hm b; Free ((P.D m).Os p) (M p))
    (b : Side) (p) : IsSMulRegular (M p) (P.F.axisD b m p) := by
  by_cases hp : IsUnit (P.F.axisD b m p)
  · exact hp.isSMulRegular _
  obtain ⟨i, rfl⟩ := P.exists_pointD hm hp
  have := h (b,i)
  exact (P.surface.axisD_regular b m _).isSMulRegular

private theorem euler_step (hm : 0 < m) {M : (P.D m).Mod} (hf : M.FP)
    (h : ∀ b, let p := P.pointD hm b; Nonempty (Basis (Fin r) ((P.D m).Os p) (M p))) :
    M.euler (P.πD m) = (M.twist (P.HD m)⁻¹).euler (P.πD m) + d * ((m : ℤ) * r) := by
  let b := Side.Y
  have hi := P.F.hypK b m 1
  rw [pow_one] at hi
  have hu := M.isBC_unit (P.κι b m 1)
  refine (hi.euler_cut (P.F.reg_axisD b m)
    (P.axisD_reg_module hm (fun b => Free.of_basis (h b).some) b) hu hf _).trans ?_
  congr 1
  rw [← πK, P.euler_K (r := r) hm zero_lt_one (hu.fp hf).qc]
  · simp
  intro p
  refine ⟨(hu p).basis (Nonempty.some ?_)⟩
  change Nonempty (Basis (Fin r) ((P.D m).Os (P.κι b m 1 p)) (M (P.κι b m 1 p)))
  obtain ⟨i,rfl⟩ := (P.pointK_bijective hm zero_lt_one b).surjective p
  rw [P.κι_pointK _ _ (b,i)]
  exact h (b,i)

theorem euler_twist (hm : 0 < m) {M : (P.D m).Mod} (hf : M.FP)
    (h : ∀ b, let p := P.pointD hm b; Nonempty (Basis (Fin r) ((P.D m).Os p) (M p))) (n : ℤ) :
    (M.twist (P.HD m ^ n)).euler (P.πD m) = M.euler (P.πD m) + n * m * r * d := by
  have step (j : ℤ) := P.euler_step hm (hf.twist (P.HD m ^ j)) h
  have eq (j : ℤ) : (P.HD m)⁻¹ * P.HD m ^ j = P.HD m ^ (j-1) := by
    rw [zpow_sub, zpow_one, mul_comm]
  simp only [ModSh.twist_twist, eq] at step
  induction n using Int.induction_on with
  | zero => simp [ModSh.twist_one]
  | succ i ih => rw [step, add_sub_cancel_right, ih]; ring
  | pred i ih => linear_combination ih - step (-i)

namespace Fit

variable {P} {c : ℤ} {M : (P.D 1).Mod} (h : P.Fit c r M)

include h

theorem euler_twist (n : ℤ) :
    (M.twist (P.HD 1 ^ n)).euler (P.ι 1 ≫ P.π) =
      M.euler (P.ι 1 ≫ P.π) + n * r * d := by
  simpa using P.euler_twist zero_lt_one h.fp h.basis n


theorem h_twist_le {n : ℤ} (hn : c ≤ n) :
    ((M.twist (P.HD 1 ^ n)).h (P.ι 1 ≫ P.π) 0 : ℤ) ≤ (c+n)*r*d := by
  rw [← ModSh.euler_of_acyclic _ (h.regular n hn), h.euler_twist, add_mul, add_mul]
  exact add_le_add_left h.euler_le _

end Fit
end Panel
end OAI.AlgebraicGeometry.FunctionFieldBSD
