module

public import OAI.NumberTheory.Langlands.FRep.Perm
public import OAI.NumberTheory.Langlands.FRep.Proj
public import OAI.NumberTheory.Langlands.Duality.EulerBasic
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-! Multiplicities against permutation modules. -/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

open FRep

variable {k G : Type} [Field k] [Group G]

theorem homDim_one (P : FRep k G) (S : Submodule k P)
    (h : ∀ x, x ∈ S ↔ ∀ g, P.ρ g x = x) :
    (1 : FRep k G).homDim P = Module.finrank k S := by
  let U : FRep k G := 1
  let e : U.Hom P ≃ₗ[k] S := {
    toFun f := ⟨f (1 : k), (h _).mpr fun g => (f.comm g _).symm⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    invFun x := Hom.mk' _ _ (LinearMap.toSpanSingleton k P x.val)
      (fun g y => by
        change y • x.val = P.ρ g (y • x.val)
        rw [map_smul, (h _).mp x.property g])
    left_inv f := by
      apply DFunLike.ext
      intro (y : k)
      change y • f (1 : k) = f y
      rw [← map_smul]
      exact congrArg f (mul_one y)
    right_inv x := Subtype.ext (one_smul _ _)
  }
  exact e.finrank_eq


variable {I J : Type} [MulAction G I]

private theorem extend (P : FRep k G) (t : J → I) (x : J → P)
    (cover : ∀ i, ∃ (g : G) (j : J), g • t j = i)
    (sep : ∀ (g : G) j j', g • t j = t j' → j = j')
    (hx : ∀ (g : G) j, g • t j = t j → P.ρ g (x j) = x j) :
    ∃ y : I → P, (∀ (g : G) i, y (g • i) = P.ρ g (y i)) ∧ ∀ j, y (t j) = x j := by
  choose r c hr using cover
  let y i := P.ρ (r i) (x (c i))
  have h (g : G) (j : J) (i : I) (e : g • t j = i) : y i = P.ρ g (x j) := by
    have hfix : ((r i)⁻¹ * g) • t j = t (c i) := by rw [mul_smul, e, inv_smul_eq_iff, hr]
    have := sep _ _ _ hfix
    subst j
    have hf := congrArg (P.ρ (r i)) (hx _ _ hfix)
    simpa [y] using hf.symm
  refine ⟨y, ?_, fun j => by simpa using h 1 j _ (one_smul ..)⟩
  intro g i
  rw [h (g * r i) (c i) _ (by rw [mul_smul, hr]), map_mul]
  rfl


variable [Finite I] [Fintype J]

theorem homDim_perm (P : FRep k G) (t : J → I) (S : J → Submodule k P)
    (cover : ∀ i, ∃ (g : G) (j : J), g • t j = i)
    (sep : ∀ (g : G) j j', g • t j = t j' → j = j')
    (h : ∀ j x, x ∈ S j ↔ ∀ g : G, g • t j = t j → P.ρ g x = x) :
    (perm k G I).homDim P = ∑ j, Module.finrank k (S j) := by
  classical
  cases nonempty_fintype I
  let X := perm k G I
  let b : Module.Basis I k X := Pi.basisFun k I
  have hb (g : G) (i : I) : X.ρ g (b i) = b (g • i) := by
    apply funext
    intro j
    change Pi.basisFun k I i (g⁻¹ • j) = Pi.basisFun k I (g • i) j
    simp [Pi.single_apply, inv_smul_eq_iff]
  let f : X.Hom P →ₗ[k] ((j : J) → S j) := {
    toFun u j := ⟨u (b (t j)), (h j _).mpr fun g hg => by rw [← Hom.comm, hb, hg]⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  have hi : Function.Injective f := by
    intro u v e
    have : u.toLinearMap = v.toLinearMap := by
      refine b.ext fun i => ?_
      obtain ⟨g, j, rfl⟩ := cover i
      change u _ = v _
      rw [← hb, Hom.comm, Hom.comm]
      exact congrArg _ (congrArg Subtype.val (congrFun e j))
    exact Representation.IntertwiningMap.ext_iff.mpr this
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨y, hy, he⟩ := extend P t (fun j => x j) cover sep
      (fun g j => (h _ _).mp (x j).property g)
    refine ⟨⟨b.constr k y, ?_⟩, ?_⟩
    · intro g
      refine b.ext fun i => ?_
      simp [hb, hy]
    · ext j
      change b.constr k y (b _) = _
      rw [Module.Basis.constr_basis, he]
  rw [← Module.finrank_pi_fintype]
  exact (LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq


theorem homDim_perm_free [Finite G] [MulAction G J]
    (h : ∀ (g : G) (j : J), g • j = j) (P : FRep k G) :
    (perm k G (G × J)).homDim P = Nat.card J * P.dim := by
  rw [homDim_perm P (fun j => (1,j)) (fun _ => ⊤)]
  · simp [dim, Nat.card_eq_fintype_card]
  · rintro ⟨g,j⟩
    exact ⟨g,j,Prod.ext (mul_one g) (h g j)⟩
  · intro g j j' e
    exact (h g j).symm.trans (congrArg Prod.snd e)
  · intro j x
    refine iff_of_true trivial (fun g e => ?_)
    have : g = 1 := (mul_one g).symm.trans (congrArg Prod.fst e)
    simp [this]

theorem isAdditive_homDim [Finite G] {P : FRep k G} (h : P.Proj) :
    IsAdditive (fun X => (P.homDim X : ℤ)) :=
  fun _ _ _ he => by simp only [h.homDim_add he, Nat.cast_add]

