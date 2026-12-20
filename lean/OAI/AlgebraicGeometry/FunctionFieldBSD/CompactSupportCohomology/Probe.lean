module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.FRep
public import Mathlib.Algebra.Exact.Basic

/-!
# Exact additive functors on finite modules

A representability argument for restriction to fixed exponent, using the regular
representation.
-/

@[expose] public section
noncomputable section
universe u

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open FRep

/-- An additive functor on finite representations with a natural endomorphism. -/
structure Probe (G : Type) [Group G] where
  obj : FRep G → Type u
  [grp : ∀ M, AddCommGroup (obj M)]
  map {A B : FRep G} : A.Hom B →+ (obj A →+ obj B)
  id {A} : map (.id A) = .id _
  comp {A B C : FRep G} (f : B.Hom C) (g : A.Hom B) : map (f.comp g) = (map f).comp (map g)
  phi (M) : obj M →+ obj M
  comm {A B : FRep G} (f : A.Hom B) (x) : phi B (map f x) = map f (phi A x)

namespace Probe

attribute [instance] grp

variable {G : Type} [Group G] (D : Probe G)

def Right (n : ℕ) : Prop :=
  ∀ {A B : FRep G}, Kill n A → Kill n B → ∀ (f : A.Hom B),
    Function.Surjective f.hom → Function.Surjective (D.map f)

structure Good (n : ℕ) : Prop where
  finite {A : FRep G} (ha : Kill n A) : Finite (D.obj A)
  surj {A B : FRep G} (ha : Kill n A) (hb : Kill n B) (f : A.Hom B) :
    Function.Surjective f.hom → Function.Surjective (D.map f)
  exact {A B C : FRep G} (ha : Kill n A) (hb : Kill n B) (hc : Kill n C)
      (f : A.Hom B) (g : B.Hom C) :
    Function.Exact f.hom g.hom → Function.Exact (D.map f) (D.map g)


variable {A B : FRep G}

/-- Element evaluation. -/
def eval (x : D.obj A) : A.Hom B →+ D.obj B where
  toFun f := D.map f x
  map_zero' := by simp
  map_add' _ _ := by simp

variable [Fintype G] {n : ℕ} [NeZero n]

/-- Generated from the regular representation. -/
lemma decompose (h : D.Right n) (ha : Kill n A) [Fintype A] (x : D.obj A) :
    ∃ y : A → D.obj (reg G n), x = ∑ a, D.map (send ha a) (y a) := by
  have hk : Kill n ((reg G n).pi A) :=
    fun z => funext fun a => reg_zfree.kill (z a)
  obtain ⟨z,rfl⟩ := h hk ha _ (cover_surj ha) x
  use fun a => D.map ((reg G n).proj a) z
  simp [cover, comp]

private def Spans (n : ℕ) [NeZero n] (x : D.obj A) :=
  Function.Surjective (D.eval (B := reg G n) x)

private lemma exists_spans (h : D.Good n) :
    ∃ (A : FRep G) (_ : Kill n A) (x : D.obj A), D.Spans n x := by
  let M := reg G n
  have hk : Kill n M := reg_zfree.kill
  have := h.finite hk
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (D.obj M)

  refine ⟨M.pi (Fin k), fun z => funext fun i => hk (z i),
    ∑ i : Fin k, D.map (M.single i) (e.symm i), ?_⟩
  intro v
  use M.proj (e v)
  change D.map _ (∑ i : Fin k, D.map (M.single i) (e.symm i)) = v
  rw [map_sum, Finset.sum_eq_single (e v)]
  · rw [← AddMonoidHom.comp_apply, ← comp, proj_single_eq, ite_eq_left rfl, id,
      e.symm_apply_apply, AddMonoidHom.id_apply]
  · intro i _ hi
    rw [← AddMonoidHom.comp_apply, ← comp, proj_single_eq, ite_eq_right (Ne.symm hi),
      map_zero, AddMonoidHom.zero_apply]
  · simp

private lemma spans_surj (h : D.Good n) {x : D.obj A} (hx : D.Spans n x)
    (hb : Kill n B) : Function.Surjective (D.eval (B := B) x) := by
  let := Fintype.ofFinite B
  intro y
  obtain ⟨z,rfl⟩ := D.decompose h.surj hb y
  choose f hf using fun b => hx (z b)
  use ∑ b : B, (send hb b).comp (f b)
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hf b]
  exact DFunLike.congr_fun (D.comp _ _) x


/-- On modules killed by n, D is representable. -/
theorem represent (h : D.Good n) :
    ∃ (A : FRep G) (_ : Kill n A) (x : D.obj A),
      ∀ (B : FRep G), Kill n B → Function.Bijective (D.eval (B := B) x) := by
  obtain ⟨A, ⟨ha,x,hx⟩, minimal⟩ :=
    (measure fun A : FRep G => Nat.card A).wf.has_min
      {A | ∃ (_ : Kill n A) (x : D.obj A), D.Spans n x} (D.exists_spans h)
  refine ⟨A,ha,x,fun B hb => ⟨?_, D.spans_surj h hx hb⟩⟩
  rw [injective_iff_map_eq_zero]
  intro f hf
  -- If f annihilates x, pass to its kernel (retaining the spanning property).
  have maps g : Set.MapsTo (A.act g) f.hom.ker f.hom.ker :=
    fun a h => show f.hom (A.act g a) = 0 by rw [f.comm, show f.hom a = 0 from h, map_zero]
  let S := A.sub _ maps
  let i : S.Hom A := subι _ maps
  have hs : Kill n S := fun a => Subtype.ext (ha _)
  obtain ⟨y, hy⟩ := (h.exact hs ha hb i f (fun a =>
    ⟨fun k => ⟨⟨a,k⟩,rfl⟩, by rintro ⟨s,rfl⟩; exact s.property⟩) x).mp hf

  have spans : D.Spans n y := by
    intro v
    obtain ⟨g,rfl⟩ := hx v
    use g.comp i
    change D.map _ y = D.map _ x
    rw [comp, AddMonoidHom.comp_apply, hy]
  have card : Nat.card A ≤ Nat.card S := le_of_not_gt (minimal S ⟨hs,y,spans⟩)
  ext a
  have inj : Function.Injective i.hom := Subtype.val_injective
  obtain ⟨s,rfl⟩ := (inj.bijective_of_nat_card_le card).surjective a
  exact s.property

end Probe

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
