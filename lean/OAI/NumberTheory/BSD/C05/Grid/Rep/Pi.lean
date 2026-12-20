module

public import OAI.NumberTheory.BSD.C05.Grid.Rep.Hom
public import OAI.NumberTheory.BSD.C05.Grid.Rep.Cut

/-!
# Finite sums of diagrams

Pointwise `Stage.pi`. Also finite sums of cuts and maps, and exactness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05.Rep
open ShaFiniteness Stage

variable {Q : Shape} {C : Stage} {ι : Type} [Finite ι]

@[implicit_reducible]
def pi (A : ι → Rep Q C) : Rep Q C where
  obj j := C.pi (fun i => (A i).obj j)
  map a h := .piMap (fun i => (A i).map a h)
  map_one _ := by ext; simp; rfl
  map_mul h g := by
    ext x; funext i
    exact DFunLike.congr_fun ((A i).map_mul h g) (x i)

lemma pi_obj (A : ι → Rep Q C) (j) : (pi A).obj j = C.pi (fun i => (A i).obj j) := rfl

lemma pi_map (A : ι → Rep Q C) {j k} (a) (h : Q.Has j a k) :
    (pi A).map a h = Obj.Hom.piMap (fun i => (A i).map a h) := rfl

def eval (A : ι → Rep Q C) (i : ι) : pi A ⟶ᵣ A i where
  app _ := Obj.eval _ i
  naturality _ _ := rfl

def single [DecidableEq ι] (A : ι → Rep Q C) (i : ι) : A i ⟶ᵣ pi A where
  app j := Obj.single (fun k => (A k).obj j) i
  naturality a h := by
    rw [pi_map]
    ext x; funext k
    erw [Obj.Hom.comp_apply, Obj.Hom.comp_apply, Obj.Hom.piMap_apply]
    rcases eq_or_ne k i with rfl | h
    · erw [Obj.single_apply_same, Obj.single_apply_same]
    · erw [Obj.single_apply_of_ne h, Obj.single_apply_of_ne h, map_zero]

variable {A B E : ι → Rep Q C} {D : Rep Q C}

lemma eval_app (i j) : (eval A i).app j = Obj.eval (fun k => (A k).obj j) i := rfl

section
variable [DecidableEq ι]

lemma single_app (i j) : (single A i).app j = Obj.single (fun k => (A k).obj j) i := rfl

@[simp] lemma eval_single (A : ι → Rep Q C) (i) :
    (eval A i).comp (single A i) = (A i).id :=
  Hom.ext_app fun _ => Obj.Hom.ext fun _ => Obj.single_apply_same i _

@[simp] lemma eval_single_ne {i k : ι} (h : i ≠ k) :
    (eval A i).comp (single A k) = 0 :=
  Hom.ext_app fun _ => Obj.Hom.ext fun _ => Obj.single_apply_of_ne h _

end

lemma sum_single_eval {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Rep Q C) :
    ∑ i, (single A i).comp (eval A i) = (pi A).id := by
  apply Hom.ext_app
  intro j
  rw [Hom.sum_app]
  apply Obj.Hom.ext
  intro x
  rw [Obj.Hom.sum_apply]
  exact Obj.sum_single x

namespace Hom

def pi (φ : ∀ i, D ⟶ᵣ A i) : D ⟶ᵣ Rep.pi A where
  app j := .pi (fun i => (φ i).app j)
  naturality a h := by
    apply Obj.Hom.ext
    intro x
    exact funext fun i => (φ i).naturality_apply a h x

lemma pi_app (φ : ∀ i, D ⟶ᵣ A i) (j) :
    (pi φ).app j = Obj.Hom.pi (fun i => (φ i).app j) := rfl

@[simp] lemma eval_pi (φ : ∀ i, D ⟶ᵣ A i) (i : ι) : (eval _ i).comp (pi φ) = φ i := rfl

lemma pi_ext {φ ψ : D ⟶ᵣ Rep.pi A}
    (h : ∀ i, (eval _ i).comp φ = (eval _ i).comp ψ) : φ = ψ := by
  exact congrArg pi (funext h)

def piMap (φ : ∀ i, A i ⟶ᵣ B i) : Rep.pi A ⟶ᵣ Rep.pi B :=
  pi (fun i => (φ i).comp (eval _ i))

lemma piMap_app (φ : ∀ i, A i ⟶ᵣ B i) (j) :
    (piMap φ).app j = Obj.Hom.piMap (fun i => (φ i).app j) := rfl

@[simp] lemma eval_piMap (φ : ∀ i, A i ⟶ᵣ B i) (i : ι) :
    (eval _ i).comp (piMap φ) = (φ i).comp (eval _ i) := rfl

variable {φ : ∀ i, A i ⟶ᵣ B i} {ψ : ∀ i, B i ⟶ᵣ E i}

lemma piMap_injective (h : ∀ i, (φ i).Injective) : (piMap φ).Injective := by
  intro j x y hxy
  exact funext fun i => h i j (congrFun hxy i)

lemma piMap_surjective (h : ∀ i, (φ i).Surjective) : (piMap φ).Surjective := by
  intro j y
  choose x hx using fun i => h i j (y i)
  exact ⟨x, funext hx⟩

lemma piMap_bijective (h : ∀ i, (φ i).Bijective) : (piMap φ).Bijective := fun j =>
  ⟨piMap_injective (fun i k => (h i k).1) j,
   piMap_surjective (fun i k => (h i k).2) j⟩

end Hom

def Iso.pi (e : ∀ i, A i ≅ᵣ B i) : Rep.pi A ≅ᵣ Rep.pi B :=
  (Hom.piMap (fun i => (e i).hom)).iso (Hom.piMap_bijective (fun i => (e i).bijective))

namespace Cut

@[implicit_reducible]
def pi (U : ∀ i, (A i).Cut) : (Rep.pi A).Cut where
  app j := .pi (fun i => (U i).app j)
  closed a h := Obj.Hom.map_le.mpr fun _ hx i => (U i).map_mem a h (hx i)

lemma pi_app (U : ∀ i, (A i).Cut) (j) :
    (pi U).app j = Obj.Cut.pi (fun i => (U i).app j) := rfl

@[simp] lemma pi_top : pi (fun i => (⊤ : (A i).Cut)) = ⊤ :=
  ext_app fun _ => Obj.Cut.pi_top

@[simp] lemma pi_bot : pi (fun i => (⊥ : (A i).Cut)) = ⊥ :=
  ext_app fun _ => Obj.Cut.pi_bot

@[simp] lemma eval_map_pi (U : ∀ i, (A i).Cut) (i : ι) :
    (eval _ i).map (pi U) = U i :=
  ext_app fun _ => Obj.Cut.eval_map_pi _ i

end Cut

namespace Hom

variable (φ : ∀ i, A i ⟶ᵣ B i)

lemma piMap_map_pi (U : ∀ i, (A i).Cut) :
    (piMap φ).map (Cut.pi U) = Cut.pi (fun i => (φ i).map (U i)) := by
  apply Cut.ext_app
  intro j
  apply le_antisymm
  · exact Obj.Hom.map_le.mpr fun _ hx i => ((φ i).app j).map_mem (hx i)
  · intro y hy
    choose x hx hxy using fun i =>
      Obj.Hom.mem_map.mp (show y i ∈ ((φ i).app j).map ((U i).app j) from hy i)
    exact Obj.Hom.mem_map.mpr ⟨x, hx, funext hxy⟩

lemma piMap_comap_pi (V : ∀ i, (B i).Cut) :
    (piMap φ).comap (Cut.pi V) = Cut.pi (fun i => (φ i).comap (V i)) := rfl

lemma piMap_range : (piMap φ).range = Cut.pi (fun i => (φ i).range) := by
  simpa using piMap_map_pi φ (fun _ => ⊤)

lemma piMap_ker : (piMap φ).ker = Cut.pi (fun i => (φ i).ker) := by
  simpa using piMap_comap_pi φ (fun _ => ⊥)

variable {φ} {ψ : ∀ i, B i ⟶ᵣ E i}

lemma piMap_exact (h : ∀ i, (φ i).Exact (ψ i)) : (piMap φ).Exact (piMap ψ) := by
  rw [exact_iff, piMap_range, piMap_ker]
  exact congrArg Cut.pi (funext fun i => exact_iff.mp (h i))

lemma piMap_lexact (h : ∀ i, (φ i).LExact (ψ i)) : (piMap φ).LExact (piMap ψ) :=
  fun j => ⟨piMap_injective (fun i => (h i).left) j,
            piMap_exact (fun i => (h i).right) j⟩

lemma piMap_rexact (h : ∀ i, (φ i).RExact (ψ i)) : (piMap φ).RExact (piMap ψ) :=
  fun j => ⟨piMap_exact (fun i => (h i).left) j,
            piMap_surjective (fun i => (h i).right) j⟩

end Hom
end OAI.NumberTheory.BSD.C05.Rep
