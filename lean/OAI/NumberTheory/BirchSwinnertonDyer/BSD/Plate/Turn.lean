module
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Turn: complex structure on a real vector space

Used e.g. on tangent spaces of complex manifolds. Usually work solely
with real scalars on these spaces. In local proofs one can install
`letI := J.module`, `letI := J.isScalarTower`. Beware the low-priority
complex-to-real instances: the induced real scalar multiplication
coincides with the original one propositionally, **not definitionally**.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

variable (E : Type) [AddCommGroup E] [Module ℝ E]

/-- A complex structure. -/
structure Turn where
  i : E →ₗ[ℝ] E
  sq (x) : i (i x) = -x

attribute [simp] Turn.sq

namespace Turn

open Module Complex

section Standard
variable [Module ℂ E] [IsScalarTower ℝ ℂ E]

/-- The standard structure on a complex vector space. -/
def std : Turn E where
  i := {
    toFun x := I • x
    map_add' := smul_add I
    map_smul' := by
      intro r x
      rw [RingHom.id_apply,← algebraMap_smul ℂ r x, ← algebraMap_smul ℂ r (I • x),
        smul_comm]
  }
  sq x := by
    change I • I • x = _
    rw [smul_smul, I_mul_I, neg_one_smul]

variable {E}
@[simp] lemma i_std (x : E) : (std E).i x = I • x := rfl

end Standard

variable {E} (J : Turn E)

@[ext] lemma ext {J K : Turn E} (h : ∀ x, J.i x = K.i x) : J = K := by
  have : J.i = K.i := LinearMap.ext h
  cases J; cases K; simp_all

lemma i_injective : Function.Injective J.i := fun _ _ h => by simpa using congrArg J.i h
lemma i_surjective : Function.Surjective J.i := fun x => ⟨-J.i x,by simp⟩

instance : Neg (Turn E) where
  neg J := ⟨-J.i, by simp⟩

@[simp] lemma i_neg (x) : (-J).i x = -J.i x := rfl
@[simp] lemma neg_neg_turn : -(-J) = J := by ext; simp

/-- Complex scalar multiplication as algebra action. -/
def act : ℂ →ₐ[ℝ] End ℝ E :=
  liftAux J.i (LinearMap.ext J.sq)

lemma act_formula (z) (x) : J.act z x = z.re • x + z.im • J.i x := rfl

@[simp] lemma act_I : J.act I = J.i := liftAux_apply_I _ _
@[simp] lemma act_real (r : ℝ) (x) : J.act r x = r • x := by simp

/-- Local complex module structure (beware real scalar restriction). -/
@[instance_reducible] def «module» : Module ℂ E :=
  Module.compHom E J.act.toRingHom

lemma smul_eq :
    letI := J.module; ∀ (z : ℂ) (x : E), z • x = J.act z x := fun _ _ => rfl

lemma smul_I :
    letI := J.module; ∀ x : E, I • x = J.i x := by
  intro x; rw [J.smul_eq,act_I]

lemma isScalarTower :
    letI := J.module; IsScalarTower ℝ ℂ E := by
  let := J.module
  refine ⟨fun r z x => ?_⟩
  rw [J.smul_eq,J.smul_eq,map_smul]
  rfl

lemma std_module :
    letI := J.module; letI := J.isScalarTower; std E = J :=
  ext J.smul_I

lemma act_std [Module ℂ E] [IsScalarTower ℝ ℂ E] (z : ℂ) (x : E) :
    (std E).act z x = z • x := by
  rw [act_formula,i_std]
  rw [← algebraMap_smul ℂ z.re x,← algebraMap_smul ℂ z.im (I • x),smul_smul,← add_smul]
  simp

lemma finrank_module :
    letI := J.module; Module.finrank ℂ E = Module.finrank ℝ E / 2 := by
  let := J.module
  let := J.isScalarTower
  change Module.finrank ℂ E = Module.finrank ℝ E / 2
  rw [← Module.finrank_mul_finrank ℝ ℂ E, finrank_real_complex]
  omega

include J in
lemma twice : 2 * (Module.finrank ℝ E / 2) = Module.finrank ℝ E := by
  let := J.module
  let := J.isScalarTower
  rw [← J.finrank_module,← finrank_real_complex, Module.finrank_mul_finrank]

lemma finite [FiniteDimensional ℝ E] :
    letI := J.module; FiniteDimensional ℂ E := by
  let := J.module; let := J.isScalarTower
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ E

variable {F G : Type} [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
  (K : Turn F) (L : Turn G)

/-- Product complex structure. -/
def prod : Turn (E × F) where
  i := J.i.prodMap K.i
  sq x := Prod.ext (J.sq x.1) (K.sq x.2)

@[simp] lemma i_prod (p) : (J.prod K).i p = (J.i p.1,K.i p.2) := rfl

lemma act_prod (z) (p) : (J.prod K).act z p = (J.act z p.1,K.act z p.2) := rfl

lemma std_prod [Module ℂ E] [Module ℂ F] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] :
    (std E).prod (std F) = std (E × F) := rfl

/-- A real linear map respects complex structures. -/
def Respects (f : E →ₗ[ℝ] F) : Prop := ∀ x, f (J.i x) = K.i (f x)

lemma respects_id : J.Respects J .id := fun _ => rfl
lemma respects_self : J.Respects J J.i := fun _ => rfl
lemma respects_zero : J.Respects K 0 := by intro; simp
lemma respects_fst : (J.prod K).Respects J (LinearMap.fst ℝ E F) := fun _ => rfl
lemma respects_snd : (J.prod K).Respects K (LinearMap.snd ℝ E F) := fun _ => rfl

variable {J K L} {f : E →ₗ[ℝ] F}

namespace Respects

lemma comp {g : F →ₗ[ℝ] G} (hg : K.Respects L g) (hf : J.Respects K f) :
    J.Respects L (g.comp f) := by intro; rw [LinearMap.comp_apply,hf,hg]; rfl

lemma prod {g : E →ₗ[ℝ] G} (hf : J.Respects K f) (hg : J.Respects L g) :
    J.Respects (K.prod L) (f.prod g) := fun _ => Prod.ext (hf _) (hg _)

lemma symm {e : E ≃ₗ[ℝ] F} (h : J.Respects K e.toLinearMap) :
    K.Respects J e.symm.toLinearMap := by
  intro y
  apply e.injective
  simpa using (h (e.symm y)).symm

lemma add {g : E →ₗ[ℝ] F} (hf : J.Respects K f) (hg : J.Respects K g) :
    J.Respects K (f+g) := by intro; simp [hf _,hg _]

lemma neg (hf : J.Respects K f) : J.Respects K (-f) := by intro; simp [hf _]
lemma neg_both (hf : J.Respects K f) : (-J).Respects (-K) f := by intro; simp [hf _]

lemma map_act (hf : J.Respects K f) (z x) : f (J.act z x) = K.act z (f x) := by
  simp [act_formula,hf _]

lemma map_smul [Module ℂ E] [Module ℂ F] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]
    (hf : (std E).Respects (std F) f) (z : ℂ) (x) :
    f (z • x) = z • f x := by rw [← act_std,hf.map_act,act_std]

end Respects

lemma respects_std [Module ℂ E] [Module ℂ F] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]
    (g : E →ₗ[ℂ] F) : (std E).Respects (std F) (g.restrictScalars ℝ) :=
  fun x => map_smul g I x

lemma respects_std_iff
    [Module ℂ E] [Module ℂ F] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] :
    (std E).Respects (std F) f ↔ ∃ g : E →ₗ[ℂ] F, f = g.restrictScalars ℝ :=
  ⟨fun h => ⟨⟨⟨f,map_add f⟩,h.map_smul⟩,rfl⟩, by rintro ⟨g,rfl⟩; exact respects_std g⟩

variable (J K)

lemma exists_equiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (dim : finrank ℝ E = finrank ℝ F) :
    ∃ e : E ≃ₗ[ℝ] F, J.Respects K e.toLinearMap := by
  let := J.module; let := J.isScalarTower; let := J.finite
  let := K.module; let := K.isScalarTower; let := K.finite
  have h : finrank ℂ E = finrank ℂ F := by rw [J.finrank_module,K.finrank_module,dim]
  let e := LinearEquiv.ofFinrankEq E F h
  refine ⟨e.restrictScalars ℝ, fun x => ?_⟩
  change e (J.i x) = K.i (e x)
  rw [← J.smul_I,map_smul,K.smul_I]

lemma exists_coords [FiniteDimensional ℝ E] :
    ∃ e : E ≃ₗ[ℝ] (Fin (finrank ℝ E / 2) → ℂ),
      J.Respects (std _) e.toLinearMap :=
  J.exists_equiv _ (by rw [finrank_pi_fintype]; simpa [mul_comm] using J.twice.symm)

/-- Transport back along a real linear equivalence. -/
def transfer (e : F ≃ₗ[ℝ] E) : Turn F where
  i := e.symm.toLinearMap.comp (J.i.comp e.toLinearMap)
  sq x := by simp

lemma i_transfer (e : F ≃ₗ[ℝ] E) (x) :
    (J.transfer e).i x = e.symm (J.i (e x)) := rfl

lemma respects_transfer (e : F ≃ₗ[ℝ] E) :
    (J.transfer e).Respects J e.toLinearMap := by intro; simp [i_transfer]

lemma transfer_eq_iff (e : F ≃ₗ[ℝ] E) :
    J.transfer e = K ↔ K.Respects J e.toLinearMap := by
  constructor
  · rintro rfl; exact respects_transfer _ _
  · intro h
    apply ext
    intro x
    exact e.injective (((respects_transfer J e) x).trans (h x).symm)

end Turn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
