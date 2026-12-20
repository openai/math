module

public import OAI.NumberTheory.BSD.Cat.NAdd
public import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
public import OAI.NumberTheory.BSD.Cat.Mat.Matrix
public import OAI.NumberTheory.BSD.Cat.NaryBasic
public import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Distributing a tensor over finite biproducts in all tensor slots

`OAI.NumberTheory.ShaFiniteness.Stage.Obj.tensorPi` is the canonical isomorphism
`tensor (pi)` ≅ `pi (tensor)` (indexing each RHS component by the choices of one
summand per slot). We show compatibility with projections, injections, and matrices.
The number of slots may be zero; biproducts may be zero-ary.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Tensor] {ι : Type} [Finite ι] {α : ι → Type} [∀ i, Finite (α i)]

variable (X : ∀ i, α i → C.Obj)

private lemma pi_tensor_eval_tensor_single
    [∀ i, DecidableEq (α i)] [DecidableEq (∀ i, α i)] (a : ∀ i, α i) :
    Hom.pi (fun b : ∀ i, α i => Hom.tensor fun i => eval (X i) (b i)) ∘ₒ
      Hom.tensor (fun i => single (X i) (a i)) =
      single (fun b : ∀ i, α i => tensor fun i => X i (b i)) a := by
  apply Hom.pi_ext
  intro b
  rw [← Hom.assoc, Hom.eval_pi, Hom.tensor_comp_tensor]
  by_cases h : b = a
  · subst b
    simp only [eval_single, tensor_id]
  · rw [eval_single_of_ne _ h]
    obtain ⟨i, hi⟩ := not_forall.mp (_root_.mt funext h)
    exact Hom.tensor_zero i (eval_single_of_ne _ hi)

/-- Distributing tensor across biproducts. -/
def tensorPi :
    tensor (fun i => C.pi (X i)) ≅ₒ
      C.pi (fun a : ∀ i, α i => tensor fun i => X i (a i)) where
  hom := Hom.pi fun a => Hom.tensor fun i => eval (X i) (a i)
  bijective := by
    classical
    cases nonempty_fintype ι
    let : ∀ i, Fintype (α i) := fun _ => Fintype.ofFinite _
    let f := Hom.pi fun a : ∀ i, α i => Hom.tensor fun i => eval (X i) (a i)
    let g := Hom.descPi fun a : ∀ i, α i => Hom.tensor fun i => single (X i) (a i)
    have hfg : f ∘ₒ g = Obj.id _ := by
      apply Hom.pi_coext
      intro a
      rw [Hom.assoc, Hom.id_comp]
      dsimp only [g]
      rw [Hom.descPi_comp_single]
      exact pi_tensor_eval_tensor_single ..
    have hgf : g ∘ₒ f = Obj.id _ := by
      rw [Hom.descPi_pi]
      simp_rw [Hom.tensor_comp_tensor]
      rw [← Hom.tensor_sum (fun i b => single (X i) b ∘ₒ eval (X i) b)]
      simp only [sum_single_eval, tensor_id]
    exact ⟨Function.LeftInverse.injective (g := g) (DFunLike.congr_fun hgf),
      fun _ => ⟨_, DFunLike.congr_fun hfg _⟩⟩

lemma eval_tensorPi (a : ∀ i, α i) :
    eval _ a ∘ₒ (tensorPi X).hom = Hom.tensor fun i => eval (X i) (a i) := rfl

lemma eval_tensorPi_symm (a : ∀ i, α i) :
    Hom.tensor (fun i => eval (X i) (a i)) ∘ₒ (tensorPi X).symm.hom = eval _ a := by
  rw [← eval_tensorPi, Hom.assoc, Iso.hom_symm_comp, Hom.comp_id]

lemma tensorPi_single [∀ i, DecidableEq (α i)] [DecidableEq (∀ i, α i)] (a : ∀ i, α i) :
    (tensorPi X).hom ∘ₒ Hom.tensor (fun i => single (X i) (a i)) =
      single (fun a : ∀ i, α i => tensor fun i => X i (a i)) a :=
  pi_tensor_eval_tensor_single ..

lemma tensorPi_symm_single [∀ i, DecidableEq (α i)] [DecidableEq (∀ i, α i)] (a : ∀ i, α i) :
    (tensorPi X).symm.hom ∘ₒ single _ a = Hom.tensor fun i => single (X i) (a i) := by
  rw [← tensorPi_single, ← Hom.assoc, Iso.symm_hom_comp, Hom.id_comp]

variable {X} {W : C.Obj}

lemma tensorPi_ext {f g : W ⟶ₒ tensor (fun i => C.pi (X i))}
    (h : ∀ a : ∀ i, α i, Hom.tensor (fun i => eval (X i) (a i)) ∘ₒ f =
      Hom.tensor (fun i => eval (X i) (a i)) ∘ₒ g) :
    f = g :=
  Hom.ext fun x => (tensorPi X).injective (funext fun a => DFunLike.congr_fun (h a) x)

lemma tensorPi_coext [∀ i, DecidableEq (α i)] {f g : tensor (fun i => C.pi (X i)) ⟶ₒ W}
    (h : ∀ a : ∀ i, α i, f ∘ₒ Hom.tensor (fun i => single (X i) (a i)) =
      g ∘ₒ Hom.tensor (fun i => single (X i) (a i))) :
    f = g := by
  classical
  have he : f ∘ₒ (tensorPi X).symm.hom = g ∘ₒ (tensorPi X).symm.hom := by
    apply Hom.pi_coext
    intro a
    rw [Hom.assoc, Hom.assoc, tensorPi_symm_single]
    exact h a
  simpa only [Hom.assoc, Iso.symm_hom_comp, Hom.comp_id] using
    congrArg (· ∘ₒ (tensorPi X).hom) he

/-- Diagonal naturality. -/
lemma tensorPi_sq {Y : ∀ i, α i → C.Obj} (f : ∀ i a, X i a ⟶ₒ Y i a) :
    Sq (tensorPi X).hom (tensorPi Y).hom (Hom.tensor fun i => Hom.piMap (f i))
      (Hom.piMap fun a : ∀ i, α i => Hom.tensor fun i => f i (a i)) := by
  refine ⟨Hom.pi_ext fun a => ?_⟩
  rw [← Hom.assoc, ← Hom.assoc, eval_tensorPi, Hom.eval_piMap, Hom.assoc, eval_tensorPi]
  simp only [Hom.tensor_comp_tensor, Hom.eval_piMap]

section

variable {β : ι → Type} [∀ i, Finite (β i)] {Y : ∀ i, β i → C.Obj}

lemma entry_tensorPi (f : ∀ i, C.pi (X i) ⟶ₒ C.pi (Y i)) (b : ∀ i, β i) (a : ∀ i, α i) :
    ((tensorPi Y).hom ∘ₒ Hom.tensor f ∘ₒ (tensorPi X).symm.hom).entry b a =
      Hom.tensor fun i => (f i).entry (b i) (a i) := by
  classical
  rw [Hom.entry, ← Hom.assoc, ← Hom.assoc, eval_tensorPi,
    Hom.assoc, Hom.assoc, tensorPi_symm_single]
  rw [Hom.tensor_comp_tensor, Hom.tensor_comp_tensor]
  rfl

lemma tensorPi_sq_of_entry (f : ∀ i, C.pi (X i) ⟶ₒ C.pi (Y i))
    {g : C.pi (fun a : ∀ i, α i => tensor fun i => X i (a i)) ⟶ₒ
      C.pi (fun b : ∀ i, β i => tensor fun i => Y i (b i))}
    (h : ∀ b a, g.entry b a = Hom.tensor fun i => (f i).entry (b i) (a i)) :
    Sq (tensorPi X).hom (tensorPi Y).hom (Hom.tensor f) g := by
  have e : g = (tensorPi Y).hom ∘ₒ Hom.tensor f ∘ₒ (tensorPi X).symm.hom :=
    Hom.entry_ext fun b a => by rw [entry_tensorPi, h]
  exact ⟨by rw [e, Hom.assoc, Hom.assoc, Iso.symm_hom_comp, Hom.comp_id]⟩

lemma tensorPi_matrix_sq (f : ∀ i b a, X i a ⟶ₒ Y i b) :
    Sq (tensorPi X).hom (tensorPi Y).hom (Hom.tensor fun i => Hom.matrix (f i))
      (Hom.matrix fun b a => Hom.tensor fun i => f i (b i) (a i)) :=
  tensorPi_sq_of_entry _ (by simp)

end

variable {Y : ι → C.Obj}

lemma tensorPi_tensor_pi (f : ∀ i a, Y i ⟶ₒ X i a) :
    (tensorPi X).hom ∘ₒ Hom.tensor (fun i => Hom.pi (f i)) =
      Hom.pi fun a : ∀ i, α i => Hom.tensor fun i => f i (a i) := by
  apply Hom.pi_ext; intro a
  rw [← Hom.assoc, eval_tensorPi, Hom.tensor_comp_tensor]
  rfl

lemma tensor_descPi_tensorPi_symm (f : ∀ i a, X i a ⟶ₒ Y i) :
    Hom.tensor (fun i => Hom.descPi (f i)) ∘ₒ (tensorPi X).symm.hom =
      Hom.descPi fun a : ∀ i, α i => Hom.tensor fun i => f i (a i) := by
  classical
  apply Hom.pi_coext; intro a
  rw [Hom.assoc, tensorPi_symm_single, Hom.tensor_comp_tensor]
  simp only [Hom.descPi_comp_single]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
