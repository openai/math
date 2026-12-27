module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Anchors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationTate

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Velocity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Velocity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Pantry

/-!
# Betti and Bloch anchoring, using actual models from Common
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
open BSDSpec BSDSpec.Abelian BSDSpec.Ports
open Common CategoryTheory

namespace AnchorImpl

variable (Y : GS ℚ)

def path : (Y.cofShape → ℤ) →+ (ℝ →+ Y.pts ℂ) where
  toFun v := {
    toFun t := Y.expOver ℂ (t • Y.perZ v)
    map_zero' := by rw [zero_smul, map_zero]
    map_add' _ _ := by rw [add_smul, map_add] }
  map_zero' := AddMonoidHom.ext fun _ => by simp
  map_add' _ _ := AddMonoidHom.ext fun _ => by simp [smul_add]

lemma path_apply (v : Y.cofShape → ℤ) (t : ℝ) :
    path Y v t = Y.expOver ℂ (t • Y.perZ v) := rfl

variable [Y.IsSemiAV]

open AlgebraicGeometry in
lemma model : GroupModel Y.spec :=
  ⟨Y.spec.modelEquiv.symm Y.model,
    inferInstanceAs (Smooth Y.scheme.hom),
    inferInstanceAs (QuasiCompact Y.scheme.hom),
    inferInstanceAs (GeometricallyConnected Y.scheme.hom)⟩

local notation "C" => Y.bc (algebraMap ℚ ℂ)

lemma speed (v : Y.cofShape → ℤ) : (C).HasVelocity (path Y v) (Y.perZ v) :=
  (C).isExp_exp _

lemma path_injective : Function.Injective (path Y) := by
  intro v w hv
  have h := speed Y v
  rw [hv] at h
  exact Y.perZ_injective (h.unique (speed Y w))

lemma path_range (c : ℝ →+ Y.pts ℂ) :
    Ports.Period Y.spec c ↔ ∃ v, path Y v = c := by
  constructor
  · rintro ⟨h0,u,hu,h⟩
    let x : Y.LieOver ℂ := ⟨u,hu⟩
    have hv := (velocity_iff C c x).mp h
    have hpath (t : ℝ) : c t = Y.expOver ℂ (t • x) :=
      (C).eq_exp_of_hasVelocity c x hv t
    have hx : x ∈ Y.betti := by
      rw [Y.mem_betti]
      simpa only [one_smul] using (hpath 1).symm.trans h0
    exact ⟨Y.ofBetti ⟨x,hx⟩, AddMonoidHom.ext fun t => by
      rw [path_apply, Y.perZ_ofBetti]
      exact (hpath t).symm⟩
  · rintro ⟨v,rfl⟩
    exact ⟨by erw [path_apply, one_smul]; exact (Y.toBetti v).prop,
      (Y.perZ v).val, (Y.perZ v).2, (velocity_iff C _ _).mpr (speed Y v)⟩

open scoped _root_.Matrix

omit [Y.IsSemiAV] in
lemma path_complex (v : Y.cofShape → ℤ) (t : ℝ) :
    path Y v t = Y.expOver ℂ ((t : ℂ) • Y.perZ v) := by
  rw [path_apply, Complex.coe_smul]

lemma path_conj (v : Y.cofShape → ℤ) (t : ℝ) :
    path Y (Y.cof.conj *ᵥ v) t = conjugate Y.spec (path Y v t) := by
  let σ := Complex.conjAe.restrictScalars ℚ
  have hc : Y.perZ (Y.cof.conj *ᵥ v) = σ • Y.perZ v :=
    Y.emptyMotive.perZ_conj v
  rw [path_complex, path_complex, hc]
  change _ = σ • (Y.expOver ℂ ((t : ℂ) • Y.perZ v))
  rw [Y.smul_expOver σ Complex.continuous_conj, GS.smul_smul_lie,
    show σ (t : ℂ) = _ from Complex.conj_ofReal _]

lemma path_map {Z : GS ℚ} [Z.IsSemiAV] (u : Y ⟶ Z) (v : Y.cofShape → ℤ) (t : ℝ) :
    path Z (u.cof.matrix *ᵥ v) t = u.app _ (path Y v t) := by
  rw [path_complex, path_complex, u.perZ_cof]
  exact (by simpa using (u.onPts_expOver ((t : ℂ) • Y.perZ v)).symm)

lemma path_fraction (p : Nat.Primes) (n : ℕ) (w : Y.cofShape → ℤ) :
    path Y w ((p.val : ℝ)^n)⁻¹ =
      toComplex qbarComplex Y.spec (Y.emptyMotive.endpoint (p.val^n) w) := by
  rw [path_complex]
  change _ = Y.mapPts qbarComplex (Y.emptyMotive.endpoint _ w)
  rw [Y.emptyMotive.map_endpoint]
  push_cast
  rfl

lemma path_torsion (p : Nat.Primes) (n : ℕ) (v : Y.cofShape → ℤ) :
    ∃ x : Y.spec.geom, path Y v ((p.val : ℝ)^n)⁻¹ = toComplex qbarComplex Y.spec x ∧
      ∀ (g : Galois ℚ) (w : Y.cofShape → ℤ),
        (∀ i, PadicInt.toZModPow n ((Y.cof.act p g *ᵥ fun k => (v k : ℤ_[p])) i) = w i) →
        path Y w ((p.val : ℝ)^n)⁻¹ = toComplex qbarComplex Y.spec (Y.spec.act g x) := by
  refine ⟨_, path_fraction Y p n v, fun g w hw => ?_⟩
  have h : Y.emptyMotive.Transform g (p.val ^ n) v w :=
    (OneMotive.transform_iff p).mpr ⟨funext fun i => Fin.elim0 i, hw⟩
  rw [path_fraction, h.2]
  rfl

variable (A : AV ℚ)

public abbrev incl [A.BlochSetup] : (torus ℚ (Fin A.rank)).Hom A.G.spec :=
  (Points.homEquiv _ _).symm A.inclG

public abbrev proj [A.BlochSetup] : A.G.spec.Hom A.spec := (Points.homEquiv _ _).symm A.projG

public def betti : Ports.Betti (menu.repr Y.cof) menu.j Y.spec where
  model := model Y
  path := path Y
  injective := path_injective Y
  range := path_range Y
  conj := path_conj Y
  torsion := path_torsion Y

public lemma betti_path (v : Y.cofShape → ℤ) (t : ℝ) :
    (betti Y).path v t = Y.expOver ℂ (t • Y.perZ v) := by rfl

public lemma betti_tate (p : Nat.Primes) (n : ℕ) (v : Y.cofShape → ℤ_[p])
    (w : Y.cofShape → ℤ) (h : ∀ i, PadicInt.toZModPow n (v i) = w i) :
    (betti Y).path w ((p.val : ℝ)^n)⁻¹ =
      toComplex qbarComplex Y.spec (Y.tateCofEquiv p v n) := by
  rw [Y.tateCofEquiv_eval p h]
  exact path_fraction Y p n w

public lemma natural {Z : GS ℚ} [Z.IsSemiAV] (u : Y ⟶ Z) (v : Y.cofShape → ℤ) (t : ℝ) :
    (betti Z).path (u.cof.matrix *ᵥ v) t = u.app _ ((betti Y).path v t) :=
  path_map Y u v t

open scoped TensorProduct

public lemma lifted :
    ∀ f : End A.spec, ∃ u : End A.G.spec,
      Supply.lift A (1 ⊗ₜ f) = 1 ⊗ₜ u ∧
      u ≫ (proj A : A.G.spec ⟶ A.spec) = (proj A : A.G.spec ⟶ A.spec) ≫ f := by
  have hd := A.Gcore.d_one A.torsCount_dvd_default
  intro f
  let g := endEquiv A.toGS f
  refine ⟨(endEquiv A.G).symm (A.Gcore.lift g), ?_, ?_⟩
  · change (coeffEquiv A.G).symm (A.Gcore.act (1 ⊗ₜ g)) = _
    rw [A.Gcore.act_tmul, hd, Nat.cast_one, div_one, coeffEquiv_symm_tmul]
  · apply (homLinearEquiv A.G A.toGS).injective
    have h := A.Gcore.proj g
    rw [hd, one_smul] at h
    exact h

end AnchorImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
