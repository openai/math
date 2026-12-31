module

public import OAI.NumberTheory.Langlands.AG.Dormant.Exact
public import OAI.NumberTheory.Langlands.AG.Dormant.Clad
import OAI.NumberTheory.Langlands.AG.QC.Abelian

/-! # Quotients -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

variable {k : Type} [Field k]
variable {X : Space k} {G : GD X} {L M N P : EQC G} {f : L ⟶ M} {g : M ⟶ N}

private lemma desc {L M N : QC X} {f : L ⟶ M} {g : M ⟶ N}
    {A} (x : X A) (e : Function.Exact (f.app x) (g.app x))
    (s : Function.Surjective (g.app x)) {V : Type} [AddCommGroup V] [Module A V]
    (u : M.obj x →ₗ[A] V) (h : ∀ v, u (f.app x v) = 0) :
    ∃ p : N.obj x →ₗ[A] V, ∀ v, p (g.app x v) = u v := by
  choose r t using fun v => s v
  have w (v) : u (r (g.app x v)) = u v := by
    rw [← sub_eq_zero,← map_sub]
    obtain ⟨a,z⟩ := (e (r (g.app x v)-v)).mp (by simp [t])
    rw [← z,h]
  refine ⟨⟨⟨fun v => u (r v),?_⟩,?_⟩,w⟩
  · intro a b
    obtain ⟨_,rfl⟩ := s a
    obtain ⟨_,rfl⟩ := s b
    rw [← g.app_add,w,w,w,map_add]
  · intro a b
    obtain ⟨v,rfl⟩ := s b
    change u (r (a • g.app x v)) = a • u (r _)
    rw [← g.app_smul,w,w,map_smul]

lemma Last.descend (h : Last f g) {u : M ⟶ P} (e : f ≫ u = 0) :
    ∃ p : N ⟶ P, g ≫ p = u := by
  choose a t using fun {A} (x : X A) =>
    desc x (h.exact x) (h.onto x) (u.hom.appL x) (eval_at x e)
  change ∀ {A} (x : X A) v, a x (g.hom.app x v) = u.hom.app x v at t
  refine ⟨⟨⟨fun x => a x, fun _ => map_add _,fun _ => map_smul _,?_⟩,?_⟩, ext_app t⟩
  · intro A B x y φ d v
    obtain ⟨w,rfl⟩ := h.onto x v
    rw [← g.hom.naturality,t,t,u.hom.naturality]
  · intro A x y _ d v
    obtain ⟨w,rfl⟩ := h.onto x v
    change a y _ = P.act _ (a x _)
    rw [← g.app_act,t,t,u.app_act]


private lemma quotient_aux (f : L ⟶ M) {N : QC X} (g : M.val ⟶ N)
    (e : ∀ {A} (x : X A), Function.Exact (f.hom.app x) (g.app x))
    (s : ∀ {A} (x : X A), Function.Surjective (g.app x)) :
    ∃ (P : EQC G) (g : M ⟶ P), Last f g := by
  have step {A} {x y : X A} {a} (h : G.Edge a x y) :
      ∃ p : N.obj x →ₗ[A] N.obj y,
        ∀ v, g.app y (M.act h v) = p (g.app x v) := by
    obtain ⟨p,t⟩ := desc x (e x) (s x) ((g.appL y).comp (M.act h)) fun v =>
      (e y _).mpr ⟨_, f.app_act h v⟩
    exact ⟨p,fun v => (t v).symm⟩
  choose act t using @step
  refine ⟨⟨N,act,?_,?_,?_⟩,⟨g,t⟩,⟨@e,@s⟩⟩
  · intro A x y a h
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro v z
      obtain ⟨w,rfl⟩ := s x v
      rw [← t] at z
      obtain ⟨b,q⟩ := (e y _).mp z
      obtain ⟨b,rfl⟩ := (L.act_bij h).2 b
      exact (e x _).mpr ⟨b,(M.act_bij h).1 ((f.app_act h b).symm.trans q)⟩
    · intro v
      obtain ⟨w,rfl⟩ := s y v
      obtain ⟨w,rfl⟩ := (M.act_bij h).2 w
      exact ⟨_,(t h w).symm⟩
  · intro A x _ _ _ _ _ h i j k v
    obtain ⟨_,rfl⟩ := s x v
    rw [← t,← t,← t,M.act_act h i j k]
  · intro A B x y x' y' a a' φ h i p q r v
    obtain ⟨_,rfl⟩ := s x v
    rw [← t,← g.naturality,← g.naturality,← t,M.map_act φ h i p q r]

lemma quotient (f : L ⟶ M) : ∃ (N : EQC G) (g : M ⟶ N), Last f g :=
  quotient_aux f (Limits.cokernel.π f.hom) (QC.exact_cokernel_app _) (QC.surjective_cokernel_app _)

lemma Held.quotient {s} (h : Held M s) (hg : Onto g) : Held N s := by
  intro A fld x p u
  have := h fld x p u
  exact (hg x).subsingleton


lemma Coat.quotient {X : Room k} {L M N : EQC X.gd} {f : L ⟶ M} {g : M ⟶ N}
    (m : Coat X M) (l : L.val.IsFinite) (h : Last f g) : Coat X N := by
  refine ⟨fun _ x => ?_, m.held.quotient h.onto⟩
  have := l x
  have := m.fp x
  refine Module.finitePresentation_of_surjective (atApp g x) (h.onto x) ?_
  have e : Function.Exact (atApp f x) (atApp g x) := h.exact x
  rw [e.linearMap_ker_eq,LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _

end OAI.NumberTheory.Langlands.AG.Dormant
