module

public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs
public import OAI.NumberTheory.Langlands.FRep.FRepClass
public import OAI.NumberTheory.Langlands.FRep.Subrep

/-!
# Tensor-generated representations: elementary API
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H]
variable {X Y Z : FRep k G}

namespace TensorGenerated

@[refl] theorem refl (X : FRep k G) : X.TensorGenerated X := .self

theorem trans (h : X.TensorGenerated Y) (i : Y.TensorGenerated Z) : X.TensorGenerated Z := by
  induction i with
  | self => exact h
  | one => exact .one
  | prod _ _ h₁ h₂ => exact h₁.prod h₂
  | tensor _ _ h₁ h₂ => exact h₁.tensor h₂
  | dual _ h₁ => exact h₁.dual
  | sub _ hy h₁ => exact h₁.sub hy

theorem iso (h : X.TensorGenerated Y) (i : Y.Iso Z) : X.TensorGenerated Z :=
  h.sub i.symm.embeds

theorem zero : X.TensorGenerated 0 :=
  .sub .self ⟨0, fun _ _ _ => rfl⟩

theorem subrep (h : X.TensorGenerated Y) (S : Y.Subrep) : X.TensorGenerated (Y.sub S) :=
  h.sub (Y.embeds_sub S)

theorem of_surjective (h : X.TensorGenerated Y) (f : Y.Hom Z) (hf : Function.Surjective f) :
    X.TensorGenerated Z :=
  ((h.dual.sub (Y := Z.dual) ⟨f.dualMap,
    f.toLinearMap.dualMap_injective_of_surjective hf⟩).dual).iso Z.dual_dual

theorem isSubquotient (h : X.TensorGenerated Y) (hz : Z.IsSubquotient Y) :
    X.TensorGenerated Z := by
  obtain ⟨S, f, hf⟩ := hz
  exact (h.subrep S).of_surjective f hf

theorem quot (h : X.TensorGenerated Y) (S : Y.Subrep) : X.TensorGenerated (Y.quot S) :=
  h.of_surjective _ (Y.mkQ_surjective S)

theorem twist (h : X.TensorGenerated Y) {χ : G →* k} (hχ : X.TensorGenerated (line χ)) :
    X.TensorGenerated (Y.twist χ) :=
  (h.tensor hχ).iso (tensor_line ..)

theorem linHom (h : X.TensorGenerated Y) (i : X.TensorGenerated Z) :
    X.TensorGenerated (Y.linHom Z) :=
  (h.dual.tensor i).iso (dual_tensor_hom ..)

theorem comp (h : X.TensorGenerated Y) (f : H →* G) :
    (X.comp f).TensorGenerated (Y.comp f) := by
  induction h with
  | self => exact .self
  | one => rw [comp_one]; exact .one
  | prod _ _ h₁ h₂ => rw [comp_prod]; exact h₁.prod h₂
  | tensor _ _ h₁ h₂ => rw [comp_tensor]; exact h₁.tensor h₂
  | dual _ h₁ => rw [comp_dual]; exact h₁.dual
  | sub _ e h₁ =>
    obtain ⟨g, hg⟩ := e
    exact h₁.sub ⟨g.restrict f, hg⟩

theorem ker_le (h : X.TensorGenerated Y) : X.ρ.ker ≤ Y.ρ.ker := by
  intro g hg
  change Y.ρ g = 1
  induction h with
  | self => exact hg
  | one => rfl
  | @prod V W _ _ i j =>
    change (V.ρ g).prodMap (W.ρ g) = 1
    rw [i, j]; rfl
  | @tensor V W _ _ i j =>
    change TensorProduct.map (V.ρ g) (W.ρ g) = 1
    rw [i, j]
    exact TensorProduct.map_id
  | @dual V _ i =>
    have hi : V.ρ g⁻¹ = 1 := V.ρ.ker.inv_mem i
    change V.ρ.dual g = 1
    rw [Representation.dual_apply, hi]
    rfl
  | sub _ e i =>
    obtain ⟨f, hf⟩ := e
    ext
    apply hf
    rw [f.isIntertwining, i]
    rfl

section Line

variable {χ ψ : G →* k}

theorem mul (h : X.TensorGenerated (line χ)) (i : X.TensorGenerated (line ψ)) :
    X.TensorGenerated (line (χ * ψ)) :=
  (h.tensor i).iso (line_tensor_line ..)

theorem pow (h : X.TensorGenerated (line χ)) (n : ℕ) :
    X.TensorGenerated (line (χ ^ n)) := by
  induction n with
  | zero => rw [pow_zero, line_one]; exact .one
  | succ _ ih => rw [pow_succ]; exact ih.mul h

theorem inv (h : X.TensorGenerated (line χ)) : X.TensorGenerated (line (invChar χ)) :=
  h.dual.iso (dual_line _)

theorem twist_iff (h : X.TensorGenerated (line χ)) :
    X.TensorGenerated (Y.twist χ) ↔ X.TensorGenerated Y :=
  ⟨fun i => by simpa [twist_twist, invChar_mul, twist_one] using i.twist h.inv, (·.twist h)⟩

end Line

end TensorGenerated

/-- The semiring of classes in the generated category. -/
def tensorClasses (X : FRep k G) : Subsemiring (Class k G) where
  carrier := {x | X.TensorGenerated x.out}
  zero_mem' := .iso .zero (out_cl (0 : FRep k G)).symm
  one_mem' := .iso .one (out_cl (1 : FRep k G)).symm
  add_mem' := fun {x y} hx hy => .iso (.prod hx hy) (x.out.prod y.out).out_cl.symm
  mul_mem' := fun {x y} hx hy => .iso (.tensor hx hy) (x.out.tensor y.out).out_cl.symm

@[simp] theorem cl_mem_tensorClasses : Y.cl ∈ X.tensorClasses ↔ X.TensorGenerated Y :=
  ⟨fun h => TensorGenerated.iso h Y.out_cl, fun h => h.iso Y.out_cl.symm⟩

theorem tensorClasses_le : X.tensorClasses ≤ Y.tensorClasses ↔ Y.TensorGenerated X :=
  ⟨fun h => cl_mem_tensorClasses.mp (h <| cl_mem_tensorClasses.mpr .self),
    fun h _ => h.trans⟩

theorem Iso.tensorGenerated (h : X.Iso Y) : X.TensorGenerated Y :=
  .iso .self h

theorem Iso.tensorClasses (h : X.Iso Y) : X.tensorClasses = Y.tensorClasses :=
  le_antisymm (tensorClasses_le.mpr h.symm.tensorGenerated)
    (tensorClasses_le.mpr h.tensorGenerated)

theorem Iso.tensorGenerated_iff {X' Y' : FRep k G} (hx : X.Iso X') (hy : Y.Iso Y') :
    X.TensorGenerated Y ↔ X'.TensorGenerated Y' := by
  rw [← cl_mem_tensorClasses, hx.tensorClasses, hy.cl, cl_mem_tensorClasses]

theorem dual_mem_tensorClasses {y : Class k G} (hy : y ∈ X.tensorClasses) :
    y.dual ∈ X.tensorClasses :=
  cl_mem_tensorClasses.mpr (.dual hy)

theorem comp_mem_tensorClasses {y : Class k G} (hy : y ∈ X.tensorClasses) (f : H →* G) :
    y.comp f ∈ (X.comp f).tensorClasses :=
  cl_mem_tensorClasses.mpr (.comp hy f)

namespace TensorGenerated

theorem pi {ι : Type} [Finite ι] {Y : ι → FRep k G} (h : ∀ i, X.TensorGenerated (Y i)) :
    X.TensorGenerated (pi Y) := by
  let := Fintype.ofFinite ι
  rw [← cl_mem_tensorClasses, cl_pi]
  exact sum_mem fun i _ => cl_mem_tensorClasses.mpr (h i)

theorem copies (h : X.TensorGenerated Y) (n : ℕ) : X.TensorGenerated (Y.copies n) :=
  .pi fun _ => h

theorem trivial (W : Type) [AddCommGroup W] [Module k W] [FiniteDimensional k W] :
    X.TensorGenerated (trivial k G W) := by
  refine iso (copies one (Module.finrank k W)) ?_
  refine Iso.symm ⟨Equiv.mkOf _ _ (Module.finBasis k W).equivFun ?_⟩
  intro g w
  rfl

end TensorGenerated

theorem tensorGenerated_prod_iff :
    X.TensorGenerated (Y.prod Z) ↔ X.TensorGenerated Y ∧ X.TensorGenerated Z :=
  ⟨fun h => ⟨h.sub ⟨_, (shortExact_prod ..).injective⟩,
      h.of_surjective _ (shortExact_prod ..).surjective⟩,
    fun h => h.1.prod h.2⟩

@[simp] theorem tensorGenerated_dual_iff :
    X.TensorGenerated Y.dual ↔ X.TensorGenerated Y :=
  ⟨fun h => h.dual.iso Y.dual_dual, TensorGenerated.dual⟩

end OAI.NumberTheory.Langlands.FRep
