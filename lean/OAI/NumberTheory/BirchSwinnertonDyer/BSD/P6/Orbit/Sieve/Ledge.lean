module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Mesh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Singular

/-!
# Induced data over fixed fields
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve

open NumberField Function Filter

variable {K L : Type} [Field K] [Field L]
variable {G : Type} [CommGroup G]
open scoped Classical

variable [Algebra K L] [Fintype G]

structure Ledge (σ : G ≃* Gal(L/K)) (J : Subgroup G) (F : IntermediateField K L)
    (τ : G ⧸ J ≃* Gal(F/K)) : Prop where
  aligns (g : G) (x : F) : (τ g x : L) = σ g x
  norm (x : L) : (Algebra.norm F x : L) = ∏ g : J, σ g x

lemma exists_ledge [FiniteDimensional K L] [IsGalois K L] (σ : G ≃* Gal(L/K)) (J : Subgroup G) :
    ∃ (F : IntermediateField K L) (τ : G ⧸ J ≃* Gal(F/K)), IsGalois K F ∧ Ledge σ J F τ := by
  let H := J.map σ.toMonoidHom
  have : H.Normal := (inferInstance : J.Normal).map _ σ.surjective
  let F := IntermediateField.fixedField H
  have : IsGalois K F := inferInstance
  have e : F.fixingSubgroup = H := IntermediateField.fixingSubgroup_fixedField _
  let r := (AlgEquiv.restrictNormalHom F).comp σ.toMonoidHom
  have hr : Surjective r := (AlgEquiv.restrictNormalHom_surjective L).comp σ.surjective
  have hk : J = r.ker := by
    change J = (AlgEquiv.restrictNormalHom F).ker.comap σ.toMonoidHom
    rw [F.restrictNormalHom_ker, e]
    exact (Subgroup.comap_map_eq_self_of_injective σ.injective J).symm
  refine ⟨F, QuotientGroup.liftEquiv J hr hk, inferInstance, ?_, ?_⟩
  · intro g x
    exact (σ g).restrictNormal_commutes F x
  · intro x
    refine (Algebra.norm_eq_prod_automorphisms F x).trans ?_
    let k : J ≃* Gal(L/F) :=
      ((J.equivMapOfInjective _ σ.injective).trans (MulEquiv.subgroupCongr e.symm)).trans
        F.fixingSubgroupEquiv
    exact (Fintype.prod_equiv k.toEquiv _ _ (fun _ => rfl)).symm

namespace Ledge

variable {σ : G ≃* Gal(L/K)} {J : Subgroup G} {F : IntermediateField K L}
  {τ : G ⧸ J ≃* Gal(F/K)} (h : Ledge σ J F τ)
include h

lemma fixed (g : J) (x : F) : σ g x = x := by
  rw [← h.aligns, (QuotientGroup.eq_one_iff _).mpr g.property, map_one]
  rfl

lemma norm_algebraMap (x : F) :
    Algebra.norm F (x : L) = x ^ Nat.card J := by
  apply (algebraMap F L).injective
  rw [map_pow]
  change ((Algebra.norm F (x : L) : F) : L) = (x : L) ^ _
  simp [h.norm, h.fixed, Nat.card_eq_fintype_card]

private def up (F : IntermediateField K L) (q : ℕ) : M F q →+ M L q :=
  via q (algebraMap F L)

private def down (F : IntermediateField K L) (q : ℕ) : M L q →+ M F q :=
  carries q (normU F)

variable {q : ℕ}

private lemma down_up (x : M F q) : down F q (up F q x) = Nat.card J • x := by
  obtain ⟨x, rfl⟩ := surj_cl q x
  rw [up, via_cl, down, carries_cl, ← cl_pow]
  exact congrArg (cl q) (Units.ext (h.norm_algebraMap x))

private lemma up_down (x : M L q) :
    up F q (down F q x) = ∑ g : J, ride q σ g x := by
  obtain ⟨x, rfl⟩ := surj_cl q x
  simp only [down, up, carries_cl, via_cl, ride_cl]
  rw [← cl_prod]
  apply congrArg (cl q)
  apply Units.ext
  rw [Units.coe_prod]
  exact h.norm x

private lemma fixes_up (g : J) (x : M F q) :
    ride q σ g (up F q x) = up F q x := by
  obtain ⟨x, rfl⟩ := surj_cl q x
  rw [up, via_cl, ride_cl]
  exact congrArg (cl q) (Units.ext (h.fixed g x))

end Ledge

section Bridge
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {q : ℕ}
variable [Module (ZMod q) X] [Module (ZMod q) Y] {J : Subgroup G}

private lemma bridge (r : G →* AddMonoid.End X) (hq : (Nat.card J).Coprime q)
    (u : Y →+ X) (d : X →+ Y)
    (du : ∀ x, d (u x) = Nat.card J • x)
    (ud : ∀ x, u (d x) = ∑ g : J, r g x)
    (fixed_u : ∀ (g : J) x, r g (u x) = u x)
    (H : AddSubgroup X) (H' : AddSubgroup Y)
    (hu : H' ≤ H.comap u) (hd : H ≤ H'.comap d) :
    qty (lock r H J) = qty H' := by
  have iu : Injective u := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    change x ∈ (⊥ : AddSubgroup Y)
    apply mem_of_multiple hq
    rw [← du, hx, map_zero]
    exact zero_mem _
  have hf (x : H') : u x ∈ lock r H J :=
    (mem_lock _).mpr ⟨hu x.property, fun g hg => fixed_u ⟨g, hg⟩ _⟩
  symm
  apply congrArg (Nat.cast (R := ℝ))
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨_, hf x⟩) ⟨?_, ?_⟩)
  · intro x y e
    exact Subtype.ext (iu (congrArg Subtype.val e))
  · rintro ⟨x, hx⟩
    suffices x ∈ H'.map (u) by
      obtain ⟨y, hy, rfl⟩ := this
      exact ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨hx, e⟩ := (mem_lock _).mp hx
    apply mem_of_multiple hq
    refine ⟨d x, hd hx, ?_⟩
    rw [ud]
    have e' (g : J) := e g g.property
    simp [e', Nat.card_eq_fintype_card]

end Bridge

namespace Ledge

variable {σ : G ≃* Gal(L/K)} {J : Subgroup G} {F : IntermediateField K L}
  {τ : G ⧸ J ≃* Gal(F/K)} (h : Ledge σ J F τ)
include h

variable [NumberField K] [NumberField L] {q : ℕ}

lemma qty_T (hq : (Nat.card J).Coprime q) :
    qty (lock (ride q σ) (T L q) J) = qty (T F q) :=
  bridge _ hq _ _ h.down_up h.up_down h.fixes_up _ _
    (fun _ => via_mem_T _) (fun _ => norm_mem_T)

lemma qty_class [NeZero q] (hq : (Nat.card J).Coprime q) :
    qty (lock (classRide q σ) ⊤ J) = qty (⊤ : AddSubgroup (Piece F q)) := by
  refine bridge _ hq
    (pourClass q (up F q) (fun {_} => via_mem_V _) (fun {_} => via_mem_U _))
    (pourClass q (down F q) (fun {_} => norm_mem_V) (fun {_} => norm_mem_U))
    ?_ ?_ ?_ _ _ (fun _ _ => trivial) (fun _ _ => trivial)
  · intro z
    obtain ⟨x, rfl⟩ := siphon_surjective q z
    rw [pourClass_apply, pourClass_apply, ← map_nsmul]
    exact congrArg (siphon q) (Subtype.ext (h.down_up x.val))
  · intro z
    obtain ⟨x, rfl⟩ := siphon_surjective q z
    simp only [pourClass_apply, classRide_apply]
    rw [← map_sum]
    apply congrArg (siphon q)
    apply Subtype.ext
    change _ = (V L q).subtype _
    rw [map_sum]
    exact h.up_down x.val
  · intro g z
    obtain ⟨x, rfl⟩ := siphon_surjective q z
    rw [pourClass_apply, classRide_apply]
    exact congrArg (siphon q) (Subtype.ext (h.fixes_up g x.val))

end Ledge

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve
