module

public import OAI.NumberTheory.Langlands.AG.Dormant.Sequence

/-! # Transport in short exact sequences -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space CategoryTheory

variable {k : Type} [Field k]
variable {X : Space k} {G : GD X} {L M N P : EQC G} {f : L ⟶ M} {g : M ⟶ N}

abbrev atApp (f : L ⟶ M) {A} (x : X A) := f.hom.appL x

section
variable {A} (x : X A)

lemma eval_at {f g : L ⟶ M} (e : f = g) (v) : atApp f x v = atApp g x v := by rw [e]

lemma app_comp (f : L ⟶ M) (g : M ⟶ N) (v) :
    atApp (f ≫ g) x v = atApp g x (atApp f x v) := rfl

lemma app_inv_hom (e : L ≅ M) (v) :
    atApp e.hom x (atApp e.inv x v) = v := eval_at x e.inv_hom_id v

lemma app_bij (e : L ≅ M) : Function.Bijective (atApp e.hom x) :=
  Function.bijective_iff_has_inverse.mpr ⟨_,app_inv_hom x e.symm,app_inv_hom x e⟩

end

lemma ext_app {f g : L ⟶ M}
    (h : ∀ {A} (x : X A) v, atApp f x v = atApp g x v) : f = g := by
  ext; exact h _ _

lemma Onto.comp (hf : Onto f) (hg : Onto g) : Onto (f ≫ g) :=
  fun _ x => (hg x).comp (hf x)

lemma Onto.second (h : Onto (f ≫ g)) : Onto g :=
  fun _ _ _ => let ⟨_,e⟩ := h _ _; ⟨_,e⟩

lemma Onto.iso (e : L ≅ M) : Onto e.hom := fun _ x => (app_bij x e).2

lemma Onto.cancel (hf : Onto f) {p : M ⟶ N} (e : f ≫ g = f ≫ p) : g = p :=
  ext_app fun x v => by
    obtain ⟨u,rfl⟩ := hf x v
    exact eval_at x e u

lemma Last.w (h : Last f g) : f ≫ g = 0 :=
  ext_app fun x v => (h.exact x _).mpr ⟨v,rfl⟩

lemma Van.quotient (h : Van L) (p : Onto f) : Van M :=
  fun _ x => letI := h x; (p x).subsingleton

lemma Van.eq (h : Van M) (f g : L ⟶ M) : f = g := ext_app fun x _ => (h x).allEq ..

lemma Van.transport (h : Van L) (e : L ≅ M) : Van M := h.quotient (.iso e)

lemma Last.iso (h : Last f g) (e : N ≅ P) : Last f (g ≫ e.hom) := by
  refine ⟨?_,h.onto.comp (.iso _)⟩
  intro A x v
  rw [← h.exact x v]
  change atApp e.hom x _ = 0 ↔ _
  exact (map_eq_zero_iff (atApp e.hom x) (app_bij x e).1)

lemma Slice.transport {T s} (h : Slice M T s) (e : M ≅ N) : Slice N T s :=
  let ⟨_,g⟩ := h; ⟨_,g.iso e⟩


lemma Short.transport (h : Short f g) (e : M ≅ P) :
    Short (f ≫ e.hom) (e.inv ≫ g) := by
  refine ⟨⟨?_,(Onto.iso e.symm).comp h.onto⟩,
    fun _ x z => (app_bij x e).1.comp (h.inj x z)⟩
  intro A x v
  obtain ⟨u,rfl⟩ := (app_bij x e).2 v
  change atApp g x (atApp e.symm.hom x (atApp e.symm.inv x u)) = 0 ↔ _
  rw [app_inv_hom x e.symm]
  exact (h.exact x u).trans (exists_congr fun _ => (app_bij x e).1.eq_iff.symm)

end OAI.NumberTheory.Langlands.AG.Dormant
