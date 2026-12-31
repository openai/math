module

import OAI.NumberTheory.Langlands.FRep.Brauer.Contradiction
public import OAI.NumberTheory.Langlands.FRep.KInd
import OAI.NumberTheory.Langlands.FRep.Semisimple
public import Mathlib.GroupTheory.Nilpotent

/-!
# Brauer induction

For a finite group over an algebraically closed field of characteristic zero,
additive generation of `K` by inductions of lines from nilpotent subgroups.
For classes of dimension zero, generation by inductions of differences of lines.

Relative form with finite quotient: induce representations restricting irreducibly to
a fixed normal subgroup with finite nilpotent quotient in the inducing subgroup.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep
open scoped _root_.OAI.GroupTheory.Langlands

open Subgroup

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : Type*} [Group G]

namespace K

variable (N : Subgroup G) [N.Normal] [N.FiniteIndex]

theorem brauer_relative (T : AddSubgroup (K k G))
    (hT : ∀ (J : Subgroup G) [J.FiniteIndex], ∀ (h : N ≤ J),
      Group.IsNilpotent (J.map (QuotientGroup.mk' N)) →
      ∀ S : FRep k J, (S.comp (Subgroup.inclusion h)).Simple →
        (S.ind J.subtype).Kcl ∈ T)
    (x : K k G) : x ∈ T := by
  let q := QuotientGroup.mk' N
  suffices x * ((1 : K k (G ⧸ N)).comp q) ∈ T by rwa [map_one, mul_one] at this
  refine Brauer.core (T.comap ((AddMonoidHom.mulLeft x).comp (comp q).toAddMonoidHom)) ?_ 1
  intro J hj y
  change x * ((y.ind J.subtype).comp q) ∈ T
  have h : N ≤ J.comap q := by
    intro g hg
    change (g : G ⧸ N) ∈ J
    rw [(QuotientGroup.eq_one_iff _).mpr hg]
    exact one_mem _
  have := finiteIndex_of_le h
  rw [comp_ind_subtype (QuotientGroup.mk'_surjective N), mul_ind (Subgroup.subtype_injective _)]
  apply Brauer.expandNil N T hT _ h (Brauer.nilpotent_mono (map_comap_le ..) hj)

variable [Finite G]

theorem brauer_dim_zero (T : AddSubgroup (K k G))
    (hT : ∀ J : Subgroup G, Group.IsNilpotent J → ∀ χ : J →* k,
      ((line χ).ind J.subtype).Kcl - ((1 : FRep k J).ind J.subtype).Kcl ∈ T)
    (x : K k G) (hx : x.dim = 0) : x ∈ T := by
  suffices x * 1 ∈ T by rwa [mul_one] at this
  refine Brauer.core (T.comap (AddMonoidHom.mulLeft x)) ?_ 1
  intro J hj y
  change x * y.ind J.subtype ∈ T
  rw [mul_ind J.subtype_injective]
  refine Brauer.expandNilDim T ?_ J hj _ (by rw [map_mul, dim_comp, hx, zero_mul])
  intro L hl χ
  rw [map_sub, ind_subtype_Kcl, ← Kcl_one, ind_subtype_Kcl]
  exact hT L hl χ

theorem brauer (T : AddSubgroup (K k G))
    (hT : ∀ J : Subgroup G, Group.IsNilpotent J → ∀ χ : J →* k,
      ((line χ).ind J.subtype).Kcl ∈ T)
    (x : K k G) : x ∈ T := by
  refine brauer_relative ⊥ T ?_ x
  intro J _ h hj S hs
  have heq : Group.IsNilpotent J := by
    have hi := (QuotientGroup.ker_mk' (⊥ : Subgroup G))
    exact (Group.isNilpotent_congr (J.equivMapOfInjective _ ((MonoidHom.ker_eq_bot_iff _).mp hi))).mpr hj
  have he := iso_line (show S.dim = 1 from hs.dim_of_comm)
  rw [← ind_subtype_Kcl, he.Kcl, ind_subtype_Kcl]
  exact hT J heq _

theorem closure_ind_line :
    AddSubgroup.closure { x : K k G | ∃ (J : Subgroup G) (χ : J →* k),
      x = ((line χ).ind J.subtype).Kcl } = ⊤ := by
  refine top_unique (fun x _ => brauer _ ?_ x)
  intro J _ χ
  apply AddSubgroup.subset_closure
  exact ⟨J, χ, rfl⟩

end K

/-- Multiplicities obtained by restriction to subgroups and testing against
simples over the normal subgroup have gcd one. -/
theorem Simple.brauer_gcd {X : FRep k G} (hx : X.Simple)
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] (I : AddSubgroup ℤ)
    (h : ∀ (J : Subgroup G) (hle : N ≤ J) (S : FRep k J),
      (S.comp (Subgroup.inclusion hle)).Simple → (S.homDim (X.comp J.subtype) : ℤ) ∈ I) :
    1 ∈ I := by
  classical
  let i := X.irr hx
  suffices (K.of i).repr i ∈ I by simpa using this
  apply K.brauer_relative N (I.comap ((Finsupp.applyAddHom i).comp K.repr.toAddMonoidHom))
    _ (K.of i)
  intro J _ hle _ S hs
  change (S.ind J.subtype).Kcl.repr i ∈ I
  have hm := (simple_of_comp hs).semisimple.ind J.subtype
  rw [K.repr_Kcl, hm.count_eq_homDim,
      (show i.out.Iso X from X.out_cl).homDim (.refl _), hx.semisimple.homDim_comm hm,
      homDim_ind_left _ _ J.subtype_injective]
  exact h J hle S hs

variable [Finite G]

namespace Class

omit [IsAlgClosed k] in
theorem Kcl_injective : Function.Injective (Kcl : Class k G →+* K k G) :=
  fun x y h => (x.semisimple_of_finite.factors_inj y.semisimple_of_finite).mp
    ((Kcl_eq_iff ..).mp h)

private def paired (P : Class k G → Class k G → Prop)
    (hr : P 0 0)
    (ha : ∀ x y x' y', P x y → P x' y' → P (x + x') (y + y'))
    (hs : ∀ x y, P x y → P y x)
    : AddSubgroup (K k G) :=
  { carrier := { z | ∃ a b : Class k G, P a b ∧ a.Kcl - b.Kcl = z }
    zero_mem' := ⟨0, 0, hr, sub_self _⟩
    add_mem' := by
      rintro _ _ ⟨a, b, hab, rfl⟩ ⟨c, d, hcd, rfl⟩
      exact ⟨a + c, b + d, ha _ _ _ _ hab hcd, by rw [map_add, map_add]; abel⟩
    neg_mem' := by
      rintro _ ⟨a, b, hab, rfl⟩
      exact ⟨b, a, hs _ _ hab, (neg_sub ..).symm⟩ }

/-- Relation criterion on pairs of equal dimension. -/
theorem brauer_pair (P : Class k G → Class k G → Prop)
    (hr : P 0 0)
    (ha : ∀ x y x' y', P x y → P x' y' → P (x + x') (y + y'))
    (hs : ∀ x y, P x y → P y x)
    (ht : ∀ x y z, P (x + z) (y + z) ↔ P x y)
    (hind : ∀ H : Subgroup G, Group.IsNilpotent H → ∀ χ : H →* k,
      P ((line χ).ind H.subtype).cl ((1 : FRep k H).ind H.subtype).cl)
    (x y : Class k G) (h : x.dim = y.dim) : P x y := by
  let T := paired P hr ha hs
  obtain ⟨a, b, hab, e⟩ := K.brauer_dim_zero T
    (fun J hj χ => ⟨_, _, hind J hj χ, by rw [Kcl_cl, Kcl_cl]⟩)
    (x.Kcl - y.Kcl) (by simp [h])
  have e' : a + y = x + b := Kcl_injective (by rw [map_add, map_add]; linear_combination e)
  rw [← ht x y b, ← e', add_comm y b]
  exact (ht ..).mpr hab

theorem brauer_ext {M : Type*} [AddCommGroup M] (f g : Class k G →+ M) (h1 : f 1 = g 1)
    (h : ∀ H : Subgroup G, Group.IsNilpotent H → ∀ χ : H →* k,
      f ((line χ).ind H.subtype).cl - f ((1 : FRep k H).ind H.subtype).cl =
        g ((line χ).ind H.subtype).cl - g ((1 : FRep k H).ind H.subtype).cl) :
    f = g := by
  have hi := brauer_pair (fun x y => f x - f y = g x - g y) (by simp)
    (fun _ _ _ _ hx hy => by simp only [map_add, add_sub_add_comm, hx, hy])
    (fun _ _ e => by simpa using congrArg Neg.neg e)
    (fun _ _ _ => by simp) h
  ext x
  have := hi x (x.dim • 1) (by rw [dim_nsmul]; simp)
  simpa only [map_nsmul, h1, sub_left_inj] using this

theorem brauer_induction (P : Class k G → Prop) (h0 : P 0)
    (ha : ∀ x y, P y → (P (x + y) ↔ P x))
    (hind : ∀ H : Subgroup G, Group.IsNilpotent H → ∀ χ : H →* k, P ((line χ).ind H.subtype).cl)
    (x : Class k G) : P x := by
  let T := paired (fun a b => P a ∧ P b) ⟨h0, h0⟩
    (fun _ _ _ _ h h' => ⟨(ha _ _ h'.1).mpr h.1, (ha _ _ h'.2).mpr h.2⟩)
    (fun _ _ => And.symm)
  obtain ⟨a, b, hab, e⟩ := K.brauer T
    (fun J hj χ => ⟨_, _, ⟨hind J hj χ, h0⟩, by rw [Kcl_cl, map_zero, sub_zero]⟩) x.Kcl
  have e' : a = x + b := Kcl_injective (by rw [map_add]; exact sub_eq_iff_eq_add.mp e)
  exact (ha _ _ hab.2).mp (e' ▸ hab.1)

end Class
end OAI.NumberTheory.Langlands.FRep
