module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Fog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameFacts

/-!
# Inertia and the Frobenius map

Use arithmetic Frobenius F acting on cochains of inertia: conjugate
arguments by F⁻¹, multiply values by F. Degree zero gives action on
invariants; in degree one, for good coefficients, we will compare
to action on twisted coinvariants by evaluation at a tame generator.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Inertia

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common Modular Function _root_.CategoryTheory CategoryTheory

variable {R : Type} [CommRing R] {q : Nat.Primes} (M : CRep R (Gq q))

abbrev incl (q : Nat.Primes) : Iq q →ₜ* Gq q :=
  ⟨(Iq q).subtype, continuous_subtype_val⟩

abbrev res := M.res (incl q)

/-- Actual H¹ of inertia. -/
abbrev I := (res M).H 1

/-- Inertia invariants. -/
abbrev V := (res M).invariants

/-- F⁻¹-conjugation. -/
def rotate (q : Nat.Primes) : Iq q →ₜ* Iq q where
  toFun k := ⟨(Fq q)⁻¹ * k * Fq q, Subgroup.Normal.conj_mem' inferInstance _ k.2 _⟩
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])
  map_one' := Subtype.ext (by simp)
  continuous_toFun := by fun_prop

def arrow : (res M).res (rotate q) ⟶ res M where
  hom := M.ρ (Fq q)
  comm k x := by
    change M.ρ (Fq q) (M.ρ ((Fq q)⁻¹ * k * Fq q) x) = M.ρ k.1 (M.ρ (Fq q) x)
    simp only [← Module.End.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel_left]
  cont := M.cont.comp (continuous_const.prodMk continuous_id)

abbrev frob (i : ℤ) : (res M).H i ⟶ (res M).H i :=
  CRep.mapH (rotate q) (arrow M) i

/-- Arithmetic Frobenius minus one in degree one. -/
def diff : I M →ₗ[R] I M := (frob M 1).hom - LinearMap.id

/-- Arithmetic Frobenius minus one in degree zero. -/
def first : V M →ₗ[R] V M := CRep.mapInv (rotate q) (arrow M) - LinearMap.id

lemma val_first (x : V M) : (first M x).val = M.ρ (Fq q) x - x := rfl

def gen (q : Nat.Primes) : Iq q :=
  ⟨_, (exists_isTameGen q).choose_spec.mem⟩

lemma tame (q : Nat.Primes) : IsTameGen (gen q : Gq q) :=
  (exists_isTameGen q).choose_spec

/-- Evaluate a crossed cocycle at the chosen tame generator. -/
def eval : I M →ₗ[R] M ⧸ M.soot :=
  (CRep.H1.desc (M.soot.mkQ.comp (CRep.Z1.eval (M := res M) (gen q)))
    (fun x => (Submodule.Quotient.mk_eq_zero _).mpr (M.mem_soot (gen q).property x))).comp
      (res M).h1Equiv.toLinearMap

lemma eval_cls (x : (res M).cochains.X 1) (hx) :
    eval M ((res M).cochains.cls 1 x hx) = M.soot.mkQ (x (fun _ => gen q)) := by
  rw [eval, LinearMap.comp_apply, LinearEquiv.coe_coe, CRep.h1Equiv_cls]; rfl

variable {M} {N : CRep R (Gq q)}

lemma eval_naturality (f : M ⟶ N) (x : I M) (a : M) (h : eval M x = M.soot.mkQ a) :
    eval N ((f.res (incl q)).H 1 x) = N.soot.mkQ (f a) := by
  have le : M.soot ≤ N.soot.comap f.hom := M.soot_le (fun g hg x => by
    rw [Submodule.mem_comap, map_sub, f.comm]
    exact N.mem_soot hg _)
  obtain ⟨x, hx, rfl⟩ := (res M).cochains.exists_cls 1 x
  rw [eval_cls] at h
  rw [CRep.Hom.H, CochainComplex.homologyMap_cls, eval_cls]
  exact congrArg (M.soot.mapQ N.soot f.hom le) h

open HomologicalComplex

lemma diff_naturality (f : M ⟶ N) (x : I M) :
    diff N ((f.res (incl q)).H 1 x) = (f.res (incl q)).H 1 (diff M x) := by
  let l := f.res (incl q)
  have e : l.cochains ≫ CRep.map (rotate q) (arrow N) =
      CRep.map (rotate q) (arrow M) ≫ l.cochains := by
    apply Nonneg.hom_ext CRep.cochains_isZero_neg
    intro
    ext y t
    exact (f.comm (Fq q) _).symm
  change frob N 1 (l.H 1 x) - _ = l.H 1 (frob M 1 x - _)
  rw [map_sub, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply]
  unfold frob CRep.mapH CRep.Hom.H
  rw [← homologyMap_comp, ← homologyMap_comp, e]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Inertia
