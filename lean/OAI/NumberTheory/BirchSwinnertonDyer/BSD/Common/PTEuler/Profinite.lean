module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.GAb.Hom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CoindExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Present
import OAI.NumberTheory.BirchSwinnertonDyer.Level
import Mathlib.GroupTheory.Sylow

/-!
Modular Artin induction, profinite form. We test an additive invariant
on coinductions of modules split over a normal subgroup of index prime
to p, also requiring splitting of a marked order-p module (the roots of unity).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler
open Function CategoryTheory Topology

variable {p : ℕ}

namespace GAb

variable {G H : Type} [Group G] [Group H]

abbrev restrict (f : H →* G) (X : GAb G) : GAb H where
  V := X
  act h := X.act (f h)
  one_act x := by rw [map_one, X.one_act]
  mul_act a b x := by rw [map_mul,X.mul_act]

private lemma exists_fixed [Fact p.Prime] (hp : IsPGroup p G) (X : GAb G)
    [Nontrivial X] (hx : Good p X) : ∃ x ∈ X.fixed, x ≠ 0 := by
  have := hx.finite
  let : MulAction G X := { smul := fun g ↦ X.act g, one_smul := X.one_act, mul_smul := X.mul_act }
  obtain ⟨a,ha⟩ := exists_ne (0 : X)
  have hd : p ∣ Nat.card X :=
    (addOrderOf_eq_prime (hx.killed a) ha) ▸ addOrderOf_dvd_natCard a
  obtain ⟨x,h,e⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point X hd
    (a := 0) (fun g ↦ map_zero (X.act g))
  exact ⟨x,h,e.symm⟩


lemma trivial_of_p [hp : Fact p.Prime] (h : IsPGroup p G) (X : GAb G)
    (hx : Nat.card X = p) (g : G) (x : X) : X.act g x = x := by
  have : Finite X := Nat.finite_of_card_ne_zero (hx ▸ hp.out.ne_zero)
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (hx ▸ hp.out.one_lt)
  obtain ⟨a,ha,e⟩ := exists_fixed h X ⟨inferInstance,hx ▸ KilledBy.card X⟩
  obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (mem_zmultiples_of_prime_card (g' := x) hx e)
  rw [map_zsmul,ha g]

private lemma syl_zero [Fact p.Prime] (P : Subgroup G) [P.Normal] (hp : IsPGroup p P)
    {D : GAb G → ℝ} (h : IsAdditive p D)
    (hs : ∀ X : GAb G, Good p X → (∀ g ∈ P, ∀ x, X.act g x = x) → D X = 0)
    (X : GAb G) (hx : Good p X) : D X = 0 := by
  induction n : Nat.card X using Nat.strong_induction_on generalizing X with
  | h n ih =>
    subst n
    rcases subsingleton_or_nontrivial X with h0 | hne
    · exact h.zero X
    have := hx.finite
    let T := (X.restrict P.subtype).fixed
    let Y : GAb G := {
      V := T
      act g := ((X.act g).comp T.subtype).codRestrict _ (by
        intro x a
        let b : P := ⟨g⁻¹ * a.val * g, Subgroup.Normal.conj_mem' ‹_› _ a.prop _⟩

        change X.act a (X.act g x) = _
        have e : a.val * g = g * b.val := by simp [b,mul_assoc]
        rw [← X.mul_act,e,X.mul_act, show X.act b x = _ from x.prop b]
        rfl)
      one_act _ := Subtype.ext (X.one_act _)
      mul_act _ _ _ := Subtype.ext (X.mul_act ..)
    }
    let i : Y →ₐ₊ X := ⟨T.subtype,fun _ _ ↦ rfl⟩
    have hy := hx.of_inj i Subtype.val_injective
    have hz := hx.of_surj i.proj i.proj_surjective
    have lt : Nat.card i.coker < Nat.card X := by
      obtain ⟨x,hx,e⟩ := exists_fixed hp (X.restrict P.subtype) ⟨hx.finite,hx.killed⟩
      refine lt_of_le_of_ne (Nat.card_le_card_of_surjective _ i.proj_surjective) fun eq ↦ ?_
      obtain ⟨u⟩ := Finite.card_eq.mp eq.symm
      have inj := (Finite.injective_iff_surjective_of_equiv u).mpr i.proj_surjective
      exact e (inj (by rw [map_zero,i.exact_proj]; exact ⟨⟨x,hx⟩,rfl⟩))
    rw [h.ses i _ Subtype.val_injective i.exact_proj i.proj_surjective hy hx hz,
      ih _ lt _ hz rfl,add_zero]
    exact hs _ hy (fun g hg x ↦ Subtype.ext (x.prop ⟨g,hg⟩))

variable [TopologicalSpace G]

section
variable (q : G →* H) (hq : Surjective q)
    (M : CRep ℤ G) (hm : q.ker ≤ M.ρ.ker)

include hm in
private lemma facaux (g) : M.ρ ((hq (q g)).choose) = M.ρ g := by
  have : M.ρ ((hq (q g)).choose * g⁻¹) = 1 :=
    hm (by rw [MonoidHom.mem_ker,map_mul,map_inv,(hq _).choose_spec,mul_inv_cancel])
  rw [← one_mul (M.ρ g), ← this, ← map_mul, inv_mul_cancel_right]

abbrev factor : GAb H where
  V := M
  act h := (M.ρ ((hq h).choose)).toAddMonoidHom
  one_act x := by
    show M.ρ _ x = x
    rw [← map_one q, facaux q hq M hm, map_one, Module.End.one_apply]
  mul_act a b x := by
    obtain ⟨a,rfl⟩ := hq a
    obtain ⟨b,rfl⟩ := hq b
    show M.ρ _ x = M.ρ _ (M.ρ _ x)
    simp only [← map_mul q, facaux q hq M hm,map_mul M.ρ,Module.End.mul_apply]

lemma factor_act (g x) : (factor q hq M hm).act (q g) x = M.ρ g x :=
  DFunLike.congr_fun (facaux q hq M hm g) x

end

variable [IsTopologicalGroup G] [TopologicalSpace H] [DiscreteTopology H]
    (q : G →ₜ* H)

def infRep (X : GAb H) : CRep ℤ G :=
  CRep.discrete (R := ℤ) (W := X) {
    toFun g := (X.act (q g)).toIntLinearMap

    map_one' := LinearMap.ext fun x ↦ show X.act (q 1) x = x by rw [map_one,X.one_act]
    map_mul' a b := LinearMap.ext fun x ↦ show X.act (q (a*b)) x = _ by
      rw [map_mul,X.mul_act]
      rfl
  } (fun x ↦ by
    filter_upwards [(q.continuous.tendsto 1).eventually
      (eventually_nhds_iff.mpr ⟨{1},fun _ h ↦ h,isOpen_discrete _,map_one q⟩)] with g hg
    show X.act (q g) x = x
    rw [show q g = 1 from hg,X.one_act])

instance (X : GAb H) : DiscreteTopology (infRep q X) := ⟨rfl⟩
instance (X : GAb H) [h : Finite X] : Finite (infRep q X) := h

def Map.infRep {X Y : GAb H} (f : X →ₐ₊ Y) : infRep q X ⟶ infRep q Y :=
  CRep.Hom.ofAdd f.hom (fun g x ↦ f.comm (q g) x) continuous_of_discreteTopology

end GAb

open GAb CRep

variable {G H : Type} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

structure IsAdditive (p : ℕ) (D : CRep ℤ G → ℝ) : Prop where
  congr : ∀ {M N}, (M ≅ N) → D M = D N
  ses : ∀ {M N P} [Finite M.V] [DiscreteTopology M.V] [Finite N.V] [DiscreteTopology N.V]
    [Finite P.V] [DiscreteTopology P.V], KilledBy p M.V → KilledBy p N.V → KilledBy p P.V →
    ∀ {f : M ⟶ N} {g : N ⟶ P}, StrictSES f g → D N = D M + D P


namespace IsAdditive

variable [IsTopologicalGroup G]
    {D : CRep ℤ G → ℝ} (h : IsAdditive p D)
include h

lemma inflate [DiscreteTopology H] (q : G →ₜ* H) :
    GAb.IsAdditive p (fun X ↦ D (infRep q X)) := by
  constructor
  intro X Y Z f g hf he hg hx hy hz
  have := hx.finite
  have := hy.finite
  have := hz.finite
  exact h.ses (f := f.infRep q) (g := g.infRep q) hx.killed hy.killed hz.killed
    (.of_discrete hf he hg)

lemma inflate_factor [DiscreteTopology H]
    (q : G →ₜ* H) (hq : Surjective q)
    (M : CRep ℤ G) [DiscreteTopology M] (hm : q.ker ≤ M.ρ.ker) :
    D M = D (infRep q (factor q.toMonoidHom hq M hm)) := by
  let f : infRep q (factor q.toMonoidHom hq M hm) ⟶ M :=
    Hom.ofAdd (.id M) (factor_act q.toMonoidHom hq M hm) continuous_of_discreteTopology
  have := Hom.isIso_of_bijective_discrete f bijective_id
  exact (h.congr (asIso f)).symm

lemma coind [CompactSpace G] (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ) :
    IsAdditive p (fun N ↦ D (coind φ hφ N)) where
  congr e := h.congr ((coindFunctor φ hφ).mapIso e)
  ses := by
    intro M N P _ _ _ _ _ _ km kn kp f g e
    have := M.finite_coind φ hφ; have := M.discrete_coind φ hφ
    have := N.finite_coind φ hφ; have := N.discrete_coind φ hφ
    have := P.finite_coind φ hφ; have := P.discrete_coind φ hφ
    exact h.ses (km.coind φ hφ) (kn.coind φ hφ) (kp.coind φ hφ) (e.coind φ hφ)

variable [Fact p.Prime]

/-- Test modules split over an open normal subgroup of index prime to p. -/
def Passes (p : ℕ) (Y : CRep ℤ G) (D : CRep ℤ G → ℝ) : Prop :=
  ∀ (V : Subgroup G), V.Normal → IsOpen (V : Set G) → p.Coprime V.index →
    V ≤ Y.ρ.ker → ∀ (N : CRep ℤ G) [Finite N] [DiscreteTopology N],
    KilledBy p N → V ≤ N.ρ.ker → D N = 0

private lemma van_cyclic [Finite H] [DiscreteTopology H] [IsCyclic H]
    (q : G →ₜ* H) (hq : Surjective q)
    {Y : CRep ℤ G} (hy : Nat.card Y = p) (hy' : q.ker ≤ Y.ρ.ker)
    (hs : Passes p Y D)
    (M : CRep ℤ G) [Finite M] [DiscreteTopology M]
    (k : KilledBy p M) (hm : q.ker ≤ M.ρ.ker) :
    D M = 0 := by
  rw [h.inflate_factor q hq M hm]
  let P : Sylow p H := Classical.arbitrary _
  have : P.1.Normal := inferInstance
  refine syl_zero P.1 P.2 (h.inflate q) ?_ _ ⟨(inferInstance : Finite M),k⟩
  intro X hx ht
  have := hx.finite
  let V := P.1.comap q.toMonoidHom
  have o : IsOpen (V : Set G) := (isOpen_discrete (P.1 : Set H)).preimage q.continuous
  have c : p.Coprime V.index := by
    rw [Subgroup.index_comap_of_surjective P.1 (show Surjective q.toMonoidHom from hq)]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr P.not_dvd_index
  have t : V ≤ Y.ρ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    refine LinearMap.ext fun y ↦ ?_
    rw [← factor_act q.toMonoidHom hq Y hy']
    exact trivial_of_p P.2 ((factor q.toMonoidHom hq Y hy').restrict P.1.subtype) hy
      ⟨q g,hg⟩ y
  refine hs V inferInstance o c t (infRep q X) hx.killed ?_
  intro g hg
  rw [MonoidHom.mem_ker]
  exact LinearMap.ext (ht (q g) hg)


omit [Fact p.Prime] in
private lemma twist_eq {J : Type} [Group J] [TopologicalSpace J]
    [DiscreteTopology H] [Finite H]
    (q : G →ₜ* H) (hq : Surjective q) (M : CRep ℤ G) [DiscreteTopology M]
    (hm : q.ker ≤ M.ρ.ker)
    (C : Subgroup H)
    (φ : J →ₜ* G) (hφ : IsOpenEmbedding φ) (he : φ.range = C.comap q.toMonoidHom) :
    D (infRep q (twist (H ⧸ C) (factor q.toMonoidHom hq M hm))) =
      D ((M.res φ).coind φ hφ) := by
  let : MulAction G (H ⧸ C) := .compHom _ q.toMonoidHom
  have : MulAction.IsPretransitive G (H ⧸ C) := by
    constructor
    intro a b
    obtain ⟨x,e⟩ := MulAction.exists_smul_eq H a b
    obtain ⟨g,rfl⟩ := hq x
    exact ⟨g,e⟩
  have : IsDiscreteAction G (H ⧸ C) := by
    constructor
    intro a g
    filter_upwards [(q.continuous.tendsto g) ((isOpen_discrete {q g}).mem_nhds rfl)] with g' e
    exact congrArg (fun h : H ↦ h • a) (show q g' = q g from e)
  let i : H ⧸ C := ↑(1 : H)
  have hi : MulAction.stabilizer G i = φ.range := by
    rw [he]
    ext g
    change q g ∈ MulAction.stabilizer H i ↔ q g ∈ C
    rw [MulAction.stabilizer_quotient]
  rw [← h.congr (M.permCoind φ hφ i hi)]
  let f : infRep q (twist (H ⧸ C) (factor q.toMonoidHom hq M hm)) ⟶ M.perm (H ⧸ C) :=
    Hom.ofAdd (.id _) (fun g x ↦ funext fun a ↦ by
      change (factor q.toMonoidHom hq M hm).act (q.toMonoidHom g) (x ((q g)⁻¹ • a)) =
        M.ρ g (x (q (g⁻¹) • a))
      rw [factor_act,map_inv]) continuous_of_discreteTopology
  have := Hom.isIso_of_bijective_discrete f bijective_id
  exact h.congr (asIso f)

theorem zero [CompactSpace G] {Y : CRep ℤ G} [DiscreteTopology Y] (hy : Nat.card Y = p)
    (hs : ∀ (U : Subgroup G), IsOpen (U : Set G) →
      ∃ (J : Type) (_ : Group J) (_ : TopologicalSpace J) (_ : IsTopologicalGroup J)
        (φ : J →ₜ* G) (hφ : IsOpenEmbedding φ), φ.range = U ∧
          Passes p (Y.res φ) (fun N ↦ D (N.coind φ hφ)))
    (M : CRep ℤ G) [Finite M] [DiscreteTopology M] (k : KilledBy p M) :
    D M = 0 := by
  have : Finite Y := Nat.finite_of_card_ne_zero (hy ▸ (Fact.out : p.Prime).ne_zero)
  let A := M.ρ.ker ⊓ Y.ρ.ker
  have ho : IsOpen (A : Set G) := M.isOpen_ker.inter Y.isOpen_ker
  have := A.quotient_finite_of_isOpen ho
  have : DiscreteTopology (G ⧸ A) := QuotientGroup.discreteTopology ho
  let q : G →ₜ* G ⧸ A := ⟨QuotientGroup.mk' A,QuotientGroup.continuous_mk⟩
  have hq : Surjective q := QuotientGroup.mk'_surjective _
  have hm : q.ker ≤ M.ρ.ker := fun g hg ↦ ((QuotientGroup.eq_one_iff g).mp hg).1
  rw [h.inflate_factor q hq M hm]
  refine (h.inflate q).zero_of_cyclic ⟨(inferInstance : Finite M),k⟩ ?_
  intro C hc
  obtain ⟨J,_,_,_,φ,hφ,he,hs'⟩ := hs (C.comap q.toMonoidHom)
    ((isOpen_discrete (C : Set (G ⧸ A))).preimage q.continuous)
  rw [h.twist_eq q hq M hm C φ hφ he]
  let f : J →ₜ* C := ⟨(q.comp φ).toMonoidHom.codRestrict _ (fun a ↦
    show φ a ∈ C.comap q.toMonoidHom from he ▸ (show φ a ∈ φ.range from ⟨a,rfl⟩)),
    (q.comp φ).continuous.subtype_mk _⟩
  have hf : Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨g,rfl⟩ := hq x
    obtain ⟨a,rfl⟩ : g ∈ φ.range := by rw [he]; exact hx
    exact ⟨a,rfl⟩
  have hker (a) (ha : a ∈ f.ker) : φ a ∈ A :=
    (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val ha)
  exact (h.coind φ hφ).van_cyclic f hf (Y := Y.res φ) hy
    (fun _ ha ↦ (hker _ ha).2) hs' (M.res φ) k (fun _ ha ↦ (hker _ ha).1)

end IsAdditive

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler
