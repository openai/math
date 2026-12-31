module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Eval
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.Untwist

/-!
# Frame-preserving morphisms

`e.To d f` means f takes e to d. A convenient way to express the
normalization of canonical isomorphisms and reason compositionally
about them.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Line.Frame

variable {k : Type} [CommRing k] {X Y : Space k} {L M N L' M' : Line X}
  {A B : CommAlgCat.{0} k} {x : X A} {y : X B}

/-- `f` takes the source frame to the target frame. -/
def To (e : L.Frame x) (d : M.Frame x) (f : L.sheaf ⟶ M.sheaf) : Prop :=
  f.app x e.vec = d.vec

namespace To

variable {e : L.Frame x} {d d' : M.Frame x} {f f' : L.sheaf ⟶ M.sheaf}

lemma vec (h : e.To d f) : f.app x e.vec = d.vec := h

lemma coeff (h : e.To d f) (m : L.sheaf.obj x) :
    d.coeff (f.app x m) = e.coeff m :=
  coeff_app_of_vec _ _ _ h m

lemma bijective (h : e.To d f) : Function.Bijective (f.app x) :=
  bijective_of_vec _ _ _ h

lemma target_eq (h : e.To d f) (h' : e.To d' f) : d = d' :=
  Frame.ext _ _ (h.vec.symm.trans h'.vec)

lemma app_eq (h : e.To d f) (h' : e.To d f') (m : L.sheaf.obj x) :
    f.app x m = f'.app x m :=
  d.coeff_injective ((h.coeff m).trans (h'.coeff m).symm)

lemma id (e : L.Frame x) : e.To e (𝟙 _) := rfl

lemma comp {c : N.Frame x} {g : M.sheaf ⟶ N.sheaf}
    (h : e.To d f) (h' : d.To c g) : e.To c (f ≫ g) := by
  rw [To, comp_app, h.vec, h'.vec]

lemma inv {i : L.sheaf ≅ M.sheaf} (h : e.To d i.hom) :
    d.To e i.inv := by
  rw [To, ← h.vec, inv_hom_app]

lemma transport (e : L.Frame x) (i : L.sheaf ≅ M.sheaf) :
    e.To (e.transport i) i.hom := rfl

lemma transport_eq {i : L.sheaf ≅ M.sheaf} (h : e.To d i.hom) :
    e.transport i = d :=
  (transport ..).target_eq h

lemma map (h : e.To d f) (φ : A ⟶ B) (hy : X.map φ x = y) :
    (e.map φ hy).To (d.map φ hy) f := by
  rw [To, vec_map, vec_map, f.naturality, h.vec]

lemma pull (g : Y ⟶ X) {z : Y A} {e : L.Frame (g.app z)} {d : M.Frame (g.app z)}
    (h : e.To d f) :
    (e.pull g).To (d.pull g) ((QC.pull g).map f) := h

lemma scale (h : e.To d f) (a : Aˣ) :
    (e.scale a).To (d.scale a) f := by
  rw [To, vec_scale, vec_scale, f.app_smul, h.vec]

lemma eval (e : L.Frame x) : (e.dual.mul e).To (one x) L.eval :=
  eval_vec e

lemma dual (h : e.To d f) : d.dual.To e.dual (dualMap L.bund M.bund f) := by
  rw [To]
  apply happ_ext (E := L.bund)
  intro m
  change happ (E := M.bund) d.dual.vec (f.app x m) = _
  rw [happ_vec_dual, happ_vec_dual, h.coeff]

lemma mul {e' : L'.Frame x} {d' : M'.Frame x} {g : L'.sheaf ⟶ M'.sheaf}
    (h : e.To d f) (h' : e'.To d' g) :
    (e.mul e').To (d.mul d') (tensorHom f g) := by
  rw [To, vec_mul, vec_mul, tensorHom_app_tmul, h.vec, h'.vec]

lemma lid (e : L.Frame x) :
    ((one x).mul e).To e (tensorLid L.sheaf).hom := by
  rw [To, vec_mul, vec_one, tensorLid_hom_tmul, one_smul]

lemma rid (e : L.Frame x) :
    (e.mul (one x)).To e (tensorRid L.sheaf).hom := by
  rw [To, vec_mul, vec_one, tensorRid_hom_tmul, one_smul]

lemma comm (e : L.Frame x) (d : M.Frame x) :
    (e.mul d).To (d.mul e) (tensorComm L.sheaf M.sheaf).hom := by
  rw [To, vec_mul, vec_mul, tensorComm_hom_tmul]

lemma assoc (e : L.Frame x) (d : M.Frame x) (c : N.Frame x) :
    ((e.mul d).mul c).To (e.mul (d.mul c)) (tensorAssoc L.sheaf M.sheaf N.sheaf).hom := by
  simp only [To, vec_mul]
  exact tensorAssoc_hom_tmul ..

lemma untwist (h : e.To d f) {P Q : QC X} (g : P ⟶ Q)
    (z : (P.tensor L.sheaf).obj x) :
    d.untwist ((tensorHom g f).app x z) = g.app x (e.untwist z) := by
  rw [e.untwist_tensorHom, h.vec, d.coeff_vec, one_smul]

end To

lemma bijective_of_vec_equiv (f : L.Frame x → M.Frame x)
    (g : L.sheaf.obj x ≃ₗ[A] M.sheaf.obj x)
    (h : ∀ e, (f e).vec = g e.vec) :
    Function.Bijective f := by
  constructor
  · intro e e' he
    apply Frame.ext
    apply g.injective
    rw [← h, ← h, he]
  · intro d
    let e : L.Frame x := ⟨g ≪≫ₗ d.coeffL⟩
    refine ⟨e, ?_⟩
    apply Frame.ext
    rw [h]
    exact g.apply_symm_apply _

lemma mul_right_bijective (L : Line X) (d : M.Frame x) :
    Function.Bijective (fun e : L.Frame x => e.mul d) :=
  bijective_of_vec_equiv _ (d.untwistL L.sheaf).symm (fun _ => rfl)

lemma mul_left_bijective (e : L.Frame x) (M : Line X) :
    Function.Bijective (fun d : M.Frame x => e.mul d) :=
  bijective_of_vec_equiv _ ((e.untwistL M.sheaf).symm ≪≫ₗ TensorProduct.comm ..)
    (fun _ => rfl)

end QC.Line.Frame
end OAI.NumberTheory.Langlands.AG
