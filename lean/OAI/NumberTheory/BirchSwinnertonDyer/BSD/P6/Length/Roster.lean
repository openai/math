module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.MagDefs

/-!
# Matrix coefficient systems and changes of lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length

open Common Patch Function CategoryTheory
open Nat (Primes)

section
variable {R : Type} [CommRing R] [TopologicalSpace R] [Tight R]
    {S : Finset Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : RepMat Γ ι R} (h : Ready S ρ)
    (A : Type) [AddCommGroup A] [Module R A]
    [TopologicalSpace A] [IsModuleTopology R A] [Module.Finite R A]

/-- The representation of GalS on tuples in A. For this family A will
always be of finite type with its module topology. -/
abbrev roster : CRep R (GalS ℚ S) :=
  have := Tight.t2_module R A
  have := _root_.IsModuleTopology.isTopologicalAddGroup R A
  let M : CRep R Γ := .of (W := ι → A)
    { toFun := fun g => actL A (ρ g)
      map_one' := by rw [map_one]; exact LinearMap.ext fun x => one_act x
      map_mul' := fun _ _ => by rw [map_mul]; exact LinearMap.ext fun x => mul_act _ _ x }
    (continuous_pi fun i => continuous_finsetSum _ fun j _ =>
      ((h.continuous.matrix_elem i j).comp continuous_fst).smul
        ((continuous_apply j).comp continuous_snd))
  M.descend (by
    rintro (q : Primes) hq g hg
    change actL A (ρ g) = (1 : Module.End R (ι → A))
    rw [h.quiet q hq g hg]
    exact LinearMap.ext (fun x => one_act x))

theorem roster_act (g : Γ) (x : ι → A) :
    (roster h A).ρ (GalS.proj ℚ S g) x = act (ρ g) x := rfl

variable {A}

def rosterMap {B : Type} [AddCommGroup B] [Module R B] [TopologicalSpace B]
    [IsModuleTopology R B] [Module.Finite R B] (f : A →ₗ[R] B) :
    roster h A ⟶ roster h B where
  hom := LinearMap.piMap fun _ => f
  comm σ x := by
    obtain ⟨g,rfl⟩ := GalRam.proj_surjective _ _ σ
    exact map_act f (ρ g) x
  cont :=
    have := _root_.IsModuleTopology.isTopologicalAddGroup R B
    IsModuleTopology.continuous_of_linearMap _

end

variable {R : Type} [CommRing R]
    {S : Finset Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : RepMat Γ ι R}

/-- A stable lattice given in coordinates, mapping into the standard one.
Over a domain the nonzero determinant ensures this is an inclusion. -/
structure Berth (ρ : RepMat Γ ι R) where
  mat : Matrix ι ι R
  action : RepMat Γ ι R
  det_ne : mat.det ≠ 0
  comm (g : Γ) : mat * action g = ρ g * mat

namespace Berth
variable (L : Berth ρ)

def standard (ρ : RepMat Γ ι R) [Nontrivial R] : Berth ρ :=
  ⟨1, ρ, by simp, by simp⟩

/-- Twist after base change. -/
def twist {R' : Type} [CommRing R'] (f : R →+* R') (hf : Injective f)
    (η : Γ →* R') : Berth (twistM η (pushM f ρ)) where
  mat := f.mapMatrix L.mat
  action := twistM η (pushM f L.action)
  det_ne := by rw [← f.map_det]; exact (map_ne_zero_iff _ hf).mpr L.det_ne
  comm g := by
    rw [twistM_apply,twistM_apply,mul_smul_comm, smul_mul_assoc]
    change _ • (f.mapMatrix _ * f.mapMatrix _) = _ • (f.mapMatrix _ * f.mapMatrix _)
    rw [← map_mul, ← map_mul, L.comm]

variable [IsDomain R]

theorem cancel : Function.Injective (fun x : Matrix ι ι R => L.mat * x) := by
  intro x y h
  have e := congrArg (L.mat.adjugate * ·) h
  dsimp only at e
  rw [← mul_assoc, ← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc,
    smul_mul_assoc, one_mul, one_mul] at e
  exact smul_right_injective _ L.det_ne e

theorem injects : Injective (act L.mat : (ι → R) → (ι → R)) := by
  intro x y h
  have e := congrArg (act L.mat.adjugate) h
  rw [← mul_act, ← mul_act, Matrix.adjugate_mul, smul_act, smul_act, one_act, one_act] at e
  exact smul_right_injective _ L.det_ne e

theorem adj_comm (g : Γ) : L.mat.adjugate * ρ g = L.action g * L.mat.adjugate := by
  apply L.cancel
  beta_reduce
  rw [← mul_assoc, Matrix.mul_adjugate, smul_mul_assoc, one_mul,
    ← mul_assoc, L.comm, mul_assoc, Matrix.mul_adjugate, mul_smul_comm, mul_one]

variable [TopologicalSpace R] [Tight R] (h : Ready S ρ)

include L h in
theorem ready : Ready S L.action where
  continuous := by
    have c : Continuous (L.mat * ·) := continuous_const.matrix_mul continuous_id
    have : CompactSpace (Matrix ι ι R) := (inferInstance : CompactSpace (ι → ι → R))
    apply (c.isClosedEmbedding L.cancel).continuous_iff.mpr
    rw [show (L.mat * ·) ∘ L.action = fun g => ρ g * L.mat from funext L.comm]
    exact h.continuous.matrix_mul continuous_const
  quiet q hq g hg := L.cancel (by beta_reduce; rw [L.comm, h.quiet q hq g hg, one_mul, mul_one])

/-- Comparison on coefficient representations. -/
def includeMap : roster (L.ready h) R ⟶ roster h R where
  hom := actL R L.mat
  comm σ x := by
    obtain ⟨g,rfl⟩ := GalRam.proj_surjective _ _ σ
    change act L.mat (act (L.action g) x) = act (ρ g) (act L.mat x)
    rw [← mul_act, ← mul_act, L.comm]
  cont := IsModuleTopology.continuous_of_linearMap _

def adjMap : roster h R ⟶ roster (L.ready h) R where
  hom := actL R L.mat.adjugate
  comm σ x := by
    obtain ⟨g,rfl⟩ := GalRam.proj_surjective _ _ σ
    change act L.mat.adjugate (act (ρ g) x) = act (L.action g) (act L.mat.adjugate x)
    rw [← mul_act, ← mul_act, L.adj_comm]
  cont := IsModuleTopology.continuous_of_linearMap _

theorem include_injective : Injective (L.includeMap h) := L.injects

theorem include_adj (x : ι → R) :
    L.includeMap h (L.adjMap h x) = L.mat.det • x := by
  change act L.mat (act L.mat.adjugate x) = _
  rw [← mul_act, Matrix.mul_adjugate, smul_act, one_act]

theorem adj_include (x : ι → R) :
    L.adjMap h (L.includeMap h x) = L.mat.det • x := by
  change act L.mat.adjugate (act L.mat x) = _
  rw [← mul_act, Matrix.adjugate_mul, smul_act, one_act]

end Berth
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length
