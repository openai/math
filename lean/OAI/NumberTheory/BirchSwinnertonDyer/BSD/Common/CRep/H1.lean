module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rep
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Low-degree continuous group cohomology

For a continuous representation `M : CRep R G`:
* `M.invariants`
* `M.Z1` (continuous crossed homomorphisms to `M`)
* `M.H1` (`M.Z1` modulo coboundaries).

Functoriality in both the group and coefficients mirrors that of
[continuous cochains](Map.lean).
Comparison with cohomology of the standard complex in `LowDegree`.
After restriction of scalars use e.g. `M.abH1`, not defeq as that can
be very slow. As with `CRep`, beware of ℤ-action diamonds for abstract
`CRep ℤ G`; prefer working generically in `R` or only with additive maps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open CategoryTheory

variable {R G G' G'' : Type} [CommRing R]
  [Group G] [TopologicalSpace G]
  [Group G'] [TopologicalSpace G']
  [Group G''] [TopologicalSpace G'']
  (M : CRep R G) {M' M'' : CRep R G} {N : CRep R G'} {P : CRep R G''}

/-- Invariants of a representation. Also `Representation.invariants M.ρ`. -/
def invariants : Submodule R M where
  carrier := {x | ∀ g, M.ρ g x = x}
  zero_mem' g := map_zero _
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' r _ hx g := by rw [map_smul, hx g]

@[simp] lemma mem_invariants (x : M) :
    x ∈ M.invariants ↔ ∀ g, M.ρ g x = x := Iff.rfl

@[simp] lemma ρ_invariants (g : G) (x : M.invariants) : M.ρ g x = x := x.2 g

section

def cocycles : Submodule R (G → M) where
  carrier := {f | Continuous f ∧ ∀ g h, f (g*h) = f g + M.ρ g (f h)}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' {f f'} hf hf' := ⟨hf.1.add hf'.1, fun g h => by
    simp only [Pi.add_apply, hf.2, hf'.2, map_add]
    exact add_add_add_comm ..⟩
  smul_mem' r _ hf := ⟨hf.1.const_smul r, fun g h => by
    simp only [Pi.smul_apply, hf.2, map_smul, smul_add]⟩

/-- Continuous 1-cocycles. -/
def Z1 : Type := M.cocycles

namespace Z1
variable {M}

instance : AddCommGroup M.Z1 := inferInstanceAs (AddCommGroup M.cocycles)

instance (priority := 1100) : Module R M.Z1 := inferInstanceAs (Module R M.cocycles)

instance : FunLike M.Z1 G M where
  coe z := z.1
  coe_injective _ _ h := Subtype.ext h

/-- Bundle a crossed homomorphism. Prefer `mk f cont mul` to anonymous
constructor syntax (to preserve the type annotation). -/
def mk (f : G → M) (cont : Continuous f)
    (mul : ∀ g h, f (g*h) = f g + M.ρ g (f h)) : M.Z1 :=
  ⟨f, cont, mul⟩

@[simp] lemma mk_apply (f : G → M) (cont mul) (g : G) :
    mk f cont mul g = f g := rfl

@[ext] lemma ext {z z' : M.Z1} (h : ∀ g, z g = z' g) : z = z' :=
  DFunLike.ext _ _ h

@[fun_prop] lemma continuous (z : M.Z1) : Continuous z := z.2.1

lemma mul (z : M.Z1) (g h : G) : z (g*h) = z g + M.ρ g (z h) :=
  z.2.2 g h

@[simp] lemma one (z : M.Z1) : z 1 = 0 := by simpa using z.mul 1 1

lemma inv (z : M.Z1) (g : G) : z g⁻¹ = - M.ρ g⁻¹ (z g) :=
  eq_neg_of_add_eq_zero_left <| by rw [← mul, inv_mul_cancel, one]

@[simp] lemma zero_apply (g : G) : (0 : M.Z1) g = 0 := rfl
@[simp] lemma add_apply (z z' : M.Z1) (g : G) : (z + z') g = z g + z' g := rfl
@[simp] lemma neg_apply (z : M.Z1) (g : G) : (-z) g = -z g := rfl
@[simp] lemma sub_apply (z z' : M.Z1) (g : G) : (z - z') g = z g - z' g := rfl
@[simp] lemma smul_apply (r : R) (z : M.Z1) (g : G) : (r • z) g = r • z g := rfl
@[simp] lemma nsmul_apply (n : ℕ) (z : M.Z1) (g : G) : (n • z) g = n • z g := rfl
@[simp] lemma zsmul_apply (n : ℤ) (z : M.Z1) (g : G) : (n • z) g = n • z g := rfl

/-- Evaluation map on cocycles. -/
def eval (g : G) : M.Z1 →ₗ[R] M where
  toFun z := z g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma eval_apply (g : G) (z : M.Z1) : eval g z = z g := rfl

lemma sum_apply {ι : Type*} (s : Finset ι) (z : ι → M.Z1) (g : G) :
    (∑ i ∈ s, z i) g = ∑ i ∈ s, z i g :=
  map_sum (eval g) z s

end Z1
end

/-- A principal crossed homomorphism. -/
def coboundary : M →ₗ[R] M.Z1 where
  toFun x := .mk (fun g => M.ρ g x - x) (by fun_prop) (by
    intro g h
    rw [map_sub, map_mul, Module.End.mul_apply]
    abel)
  map_add' x y := by ext; simp only [Z1.mk_apply, Z1.add_apply, map_add]; abel
  map_smul' r x := by ext; simp [smul_sub]

@[simp] lemma coboundary_apply (x : M) (g : G) :
    M.coboundary x g = M.ρ g x - x := rfl

lemma coboundary_eq_zero_iff (x : M) :
    M.coboundary x = 0 ↔ x ∈ M.invariants := by
  simp [DFunLike.ext_iff, sub_eq_zero]

@[simp] lemma coboundary_invariants (x : M.invariants) : M.coboundary x = 0 :=
  (M.coboundary_eq_zero_iff x).mpr x.2

/-- First continuous cohomology. -/
def H1 : Type := M.Z1 ⧸ LinearMap.range M.coboundary

namespace H1
variable {M}

instance : AddCommGroup M.H1 := inferInstanceAs
  (AddCommGroup (M.Z1 ⧸ LinearMap.range M.coboundary))

instance (priority := 1100) : Module R M.H1 := inferInstanceAs
  (Module R (M.Z1 ⧸ LinearMap.range M.coboundary))

/-- Class of a cocycle. -/
def mk : M.Z1 →ₗ[R] M.H1 :=
  (LinearMap.range M.coboundary).mkQ

lemma mk_surjective : Function.Surjective (mk (M := M)) :=
  Submodule.mkQ_surjective _

@[elab_as_elim, cases_eliminator, induction_eliminator]
lemma induction_on {motive : M.H1 → Prop} (c : M.H1) (mk : ∀ z, motive (mk z)) :
    motive c := by
  obtain ⟨z, rfl⟩ := mk_surjective c
  exact mk z

lemma mk_eq_mk_iff (z z' : M.Z1) :
    mk z = mk z' ↔ ∃ x, M.coboundary x = z - z' :=
  Submodule.Quotient.eq _

lemma mk_eq_zero_iff (z : M.Z1) :
    mk z = 0 ↔ ∃ x, M.coboundary x = z := by
  simpa only [map_zero, sub_zero] using mk_eq_mk_iff z 0

@[simp] lemma mk_coboundary (x : M) : mk (M.coboundary x) = 0 :=
  (mk_eq_zero_iff _).mpr ⟨_, rfl⟩

section

variable {A : Type*} [AddCommGroup A] [Module R A] (f : M.Z1 →ₗ[R] A)
  (hf : ∀ x, f (M.coboundary x) = 0)

/-- A linear map out of cohomology from a linear map on cocycles. -/
def desc (hf : ∀ x, f (M.coboundary x) = 0) : M.H1 →ₗ[R] A :=
  (LinearMap.range M.coboundary).liftQ f (by rintro _ ⟨x, rfl⟩; exact hf x)

@[simp] lemma desc_mk (z : M.Z1) : desc f hf (mk z) = f z := rfl

end

end H1

/-! ## Functoriality -/

section Map

variable {M}
variable (φ : G' →ₜ* G) (u : M.res φ ⟶ N)

/-- Functoriality of invariants in group and coefficients. -/
def mapInv : M.invariants →ₗ[R] N.invariants where
  toFun x := ⟨u x.val, fun g => by
    rw [← u.comm]
    exact congrArg u.hom (x.2 (φ g))⟩
  map_add' x y := Subtype.ext (u.hom.map_add _ _)
  map_smul' r x := Subtype.ext (u.hom.map_smul _ _)

/-- Functoriality of cocycles in group and coefficients. -/
def mapZ1 : M.Z1 →ₗ[R] N.Z1 where
  toFun z := .mk (fun g => u (z (φ g)))
    (u.cont.comp (z.continuous.comp φ.continuous)) (by
      intro g h
      rw [map_mul, z.mul, map_add]
      exact congrArg (_ + ·) (u.comm g _))
  map_add' _ _ := Z1.ext fun _ => u.hom.map_add _ _
  map_smul' _ _ := Z1.ext fun _ => u.hom.map_smul _ _

@[simp] lemma coe_mapInv (x : M.invariants) : (mapInv φ u x : N) = u x.val := rfl

@[simp] lemma mapZ1_apply (z : M.Z1) (g : G') : mapZ1 φ u z g = u (z (φ g)) := rfl

@[simp] lemma mapZ1_coboundary (x : M) :
    mapZ1 φ u (M.coboundary x) = N.coboundary (u x) := by
  ext g
  rw [mapZ1_apply, coboundary_apply, coboundary_apply, map_sub, ← u.comm]
  rfl

/-- Functoriality of cohomology in group and coefficients. -/
def mapH1 : M.H1 →ₗ[R] N.H1 :=
  H1.desc (H1.mk.comp (mapZ1 φ u)) (by simp)

@[simp] lemma mapH1_mk (z : M.Z1) : mapH1 φ u (H1.mk z) = H1.mk (mapZ1 φ u z) := rfl

variable (ψ : G'' →ₜ* G') (v : N.res ψ ⟶ P)

lemma mapInv_comp :
    mapInv (M := M) (φ.comp ψ) (u.res ψ ≫ v) = (mapInv ψ v).comp (mapInv φ u) := rfl

lemma mapZ1_comp :
    mapZ1 (M := M) (φ.comp ψ) (u.res ψ ≫ v) = (mapZ1 ψ v).comp (mapZ1 φ u) := rfl

lemma mapH1_comp :
    mapH1 (M := M) (φ.comp ψ) (u.res ψ ≫ v) = (mapH1 ψ v).comp (mapH1 φ u) := by
  ext c
  cases c
  rfl

end Map

section Coefficient

variable {M} (u : M ⟶ M')

/-- Pushforward of invariants. -/
def Hom.invts : M.invariants →ₗ[R] M'.invariants :=
  mapInv (ContinuousMonoidHom.id G) u

/-- Pushforward of cocycles. -/
def Hom.Z1 : M.Z1 →ₗ[R] M'.Z1 :=
  mapZ1 (ContinuousMonoidHom.id G) u

/-- Pushforward in cohomology. -/
def Hom.H1 : M.H1 →ₗ[R] M'.H1 :=
  mapH1 (ContinuousMonoidHom.id G) u

@[simp] lemma Hom.coe_invts (x : M.invariants) : (u.invts x : M') = u x := rfl

@[simp] lemma Hom.Z1_apply (z : M.Z1) (g : G) : u.Z1 z g = u (z g) := rfl

@[simp] lemma Hom.Z1_coboundary (x : M) :
    u.Z1 (M.coboundary x) = M'.coboundary (u x) :=
  mapZ1_coboundary (ContinuousMonoidHom.id G) u x

@[simp] lemma Hom.H1_mk (z : M.Z1) :
    u.H1 (H1.mk z) = H1.mk (u.Z1 z) := rfl

variable (v : M' ⟶ M'')

@[simp] lemma Hom.invts_id : (𝟙 M : M ⟶ M).invts = LinearMap.id := rfl

@[simp] lemma Hom.Z1_id : (𝟙 M : M ⟶ M).Z1 = LinearMap.id := rfl

@[simp] lemma Hom.H1_id : (𝟙 M : M ⟶ M).H1 = LinearMap.id := by ext c; cases c; rfl

lemma Hom.invts_comp : (u ≫ v).invts = v.invts.comp u.invts := rfl

lemma Hom.Z1_comp : (u ≫ v).Z1 = v.Z1.comp u.Z1 := rfl

lemma Hom.H1_comp : (u ≫ v).H1 = v.H1.comp u.H1 := by ext c; cases c; rfl

variable (e : M ≅ M')

/-- Isomorphism on invariants. -/
def invCongr : M.invariants ≃ₗ[R] M'.invariants :=
  _root_.LinearEquiv.ofLinearMap e.hom.invts e.inv.invts
    (by rw [← Hom.invts_comp, e.inv_hom_id, Hom.invts_id])
    (by rw [← Hom.invts_comp, e.hom_inv_id, Hom.invts_id])

lemma invCongr_apply (x : M.invariants) : invCongr e x = e.hom.invts x := rfl

lemma invCongr_symm : (invCongr e).symm = invCongr e.symm := rfl

/-- Isomorphism on cocycles. -/
def z1Congr : M.Z1 ≃ₗ[R] M'.Z1 :=
  _root_.LinearEquiv.ofLinearMap e.hom.Z1 e.inv.Z1
    (by rw [← Hom.Z1_comp, e.inv_hom_id, Hom.Z1_id])
    (by rw [← Hom.Z1_comp, e.hom_inv_id, Hom.Z1_id])

lemma z1Congr_apply (x : M.Z1) : z1Congr e x = e.hom.Z1 x := rfl

lemma z1Congr_symm : (z1Congr e).symm = z1Congr e.symm := rfl

/-- Isomorphism on cohomology. -/
def h1Congr : M.H1 ≃ₗ[R] M'.H1 :=
  _root_.LinearEquiv.ofLinearMap e.hom.H1 e.inv.H1
    (by rw [← Hom.H1_comp, e.inv_hom_id, Hom.H1_id])
    (by rw [← Hom.H1_comp, e.hom_inv_id, Hom.H1_id])

lemma h1Congr_apply (x : M.H1) : h1Congr e x = e.hom.H1 x := rfl

lemma h1Congr_symm : (h1Congr e).symm = h1Congr e.symm := rfl

variable (u' : M ⟶ M')

lemma Hom.Z1_add : (u + u').Z1 = u.Z1 + u'.Z1 := rfl

lemma Hom.Z1_smul (r : R) : (r • u).Z1 = r • u.Z1 := rfl

lemma Hom.H1_add : (u + u').H1 = u.H1 + u'.H1 := by
  ext c
  cases c
  simp [Hom.Z1_add]

lemma Hom.H1_smul (r : R) : (r • u).H1 = r • u.H1 := by
  ext c
  cases c
  simp [Hom.Z1_smul]

/-- Linearity in coefficients of first cohomology. -/
def h1Hom : (M ⟶ M') →ₗ[R] (M.H1 →ₗ[R] M'.H1) where
  toFun := Hom.H1
  map_add' := Hom.H1_add
  map_smul' r u := u.H1_smul r

@[simp] lemma h1Hom_apply : h1Hom u = u.H1 := rfl

@[simp] lemma Hom.Z1_zero : (0 : M ⟶ M').Z1 = 0 := rfl

@[simp] lemma Hom.H1_zero : (0 : M ⟶ M').H1 = 0 :=
  h1Hom.map_zero

lemma Hom.H1_nsmul (n : ℕ) : (n • u).H1 = n • u.H1 := map_nsmul h1Hom _ _

lemma Hom.H1_zsmul (n : ℤ) : (n • u).H1 = n • u.H1 := map_zsmul h1Hom _ _

end Coefficient

section Rest

variable (φ : G' →ₜ* G)

/-- Restriction on invariants. -/
def restInv : M.invariants →ₗ[R] (M.res φ).invariants :=
  mapInv φ (𝟙 _)

/-- Restriction on cocycles. -/
def restZ1 : M.Z1 →ₗ[R] (M.res φ).Z1 :=
  mapZ1 φ (𝟙 _)

/-- Restriction on cohomology. -/
def restH1 : M.H1 →ₗ[R] (M.res φ).H1 :=
  mapH1 φ (𝟙 _)

@[simp] lemma coe_restInv (x : M.invariants) :
    (M.restInv φ x : M.res φ) = x.val := rfl

@[simp] lemma restZ1_apply (z : M.Z1) (g : G') :
    M.restZ1 φ z g = z (φ g) := rfl

@[simp] lemma restZ1_coboundary (x : M) :
    M.restZ1 φ (M.coboundary x) = (M.res φ).coboundary x := rfl

@[simp] lemma restH1_mk (z : M.Z1) :
    M.restH1 φ (H1.mk z) = H1.mk (M.restZ1 φ z) := rfl

lemma restH1_comp (ψ : G'' →ₜ* G') :
    M.restH1 (φ.comp ψ) = ((M.res φ).restH1 ψ).comp (M.restH1 φ) := by
  ext c
  cases c
  rfl

lemma restH1_id : M.restH1 (ContinuousMonoidHom.id G) = (LinearMap.id : M.H1 →ₗ[R] M.H1) :=
  Hom.H1_id

variable {M} (u : M.res φ ⟶ N)

lemma mapInv_eq :
    mapInv φ u = u.invts.comp (M.restInv φ) := rfl

lemma mapZ1_eq :
    mapZ1 φ u = u.Z1.comp (M.restZ1 φ) := rfl

lemma mapH1_eq :
    mapH1 φ u = u.H1.comp (M.restH1 φ) := by ext c; cases c; rfl

lemma restH1_naturality (v : M ⟶ M') :
    (M'.restH1 φ).comp v.H1 = (v.res φ).H1.comp (M.restH1 φ) := by ext c; cases c; rfl

end Rest

lemma mapH1_square {M} {N' : CRep R G'} (φ : G' →ₜ* G)
    (f : M ⟶ M') (g : N ⟶ N') (u : M.res φ ⟶ N) (u' : M'.res φ ⟶ N')
    (h : f.res φ ≫ u' = u ≫ g) :
    (mapH1 φ u').comp f.H1 = g.H1.comp (mapH1 φ u) := by
  rw [mapH1_eq, mapH1_eq, LinearMap.comp_assoc, restH1_naturality]
  rw [← LinearMap.comp_assoc, ← Hom.H1_comp, h, Hom.H1_comp, LinearMap.comp_assoc]

/-! ## Forgetting coefficients -/

/-- Forgetting scalars on invariants. -/
def abInv : M.ab.invariants ≃+ M.invariants :=
  AddEquiv.refl _

/-- Forgetting scalars on cocycles. -/
def abZ1 : M.ab.Z1 ≃+ M.Z1 :=
  AddEquiv.refl _

/-- Forgetting scalars on cohomology. -/
def abH1 : M.ab.H1 ≃+ M.H1 :=
  AddEquiv.refl _

@[simp] lemma abZ1_apply (z : M.ab.Z1) (g : G) :
    M.abZ1 z g = z g := rfl

@[simp] lemma abZ1_symm_apply (z : M.Z1) (g : G) :
    M.abZ1.symm z g = z g := rfl

@[simp] lemma abZ1_coboundary (x : M.ab) :
    M.abZ1 (M.ab.coboundary x) = M.coboundary x := rfl

@[simp] lemma abZ1_symm_coboundary (x : M) :
    M.abZ1.symm (M.coboundary x) = M.ab.coboundary x := rfl

@[simp] lemma abH1_mk (z : M.ab.Z1) :
    M.abH1 (H1.mk z) = H1.mk (M.abZ1 z) := rfl

@[simp] lemma abH1_symm_mk (z : M.Z1) :
    M.abH1.symm (H1.mk z) = H1.mk (M.abZ1.symm z) := rfl

lemma abH1_map (φ : G' →ₜ* G) (u : M.res φ ⟶ N) (c : M.ab.H1) :
    N.abH1 (mapH1 φ u.ab c) = mapH1 φ u (M.abH1 c) := by
  cases c
  rw [mapH1_mk, abH1_mk, abH1_mk, mapH1_mk]
  apply congrArg H1.mk
  rfl

lemma abH1_natural (f : M ⟶ M') (c : M.ab.H1) :
    M'.abH1 (f.ab.H1 c) = f.H1 (M.abH1 c) :=
  M.abH1_map (ContinuousMonoidHom.id G) f c

lemma abH1_rest (φ : G' →ₜ* G) (c : M.ab.H1) :
    (M.res φ).abH1 (M.ab.restH1 φ c) = M.restH1 φ (M.abH1 c) :=
  M.abH1_map φ (𝟙 _) c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
