module

public import OAI.NumberTheory.Langlands.FRep.Projector
import OAI.NumberTheory.Langlands.FRep.ProjectiveMultiplicity
import OAI.NumberTheory.Langlands.FRep.Descends.Models
import OAI.NumberTheory.Langlands.FRep.Cyclic
import OAI.NumberTheory.Langlands.FRep.ScalarHom
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.RootsBasic

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep
open scoped _root_.OAI.GroupTheory.Langlands

open Subgroup Function
variable {k L : Type} [Field k] [Field L] {G : Type*} [Group G] {X : FRep L G}

private theorem descends_of_constituents (σ : k →+* L) (hx : X.Semisimple)
    (h : ∀ Y : FRep L G, Y.Simple → Y.IsSubquotient X → Y.Descends σ) :
    X.Descends σ := by
  revert h
  refine hx.induction (P := fun X => (∀ Y : FRep L G, Y.Simple → Y.IsSubquotient X →
    Y.Descends σ) → X.Descends σ) ?_ ?_ ?_
  · intro X Y e ih h
    exact (ih (fun Z s z => h Z s (z.trans e.isSubquotient))).iso e
  · exact fun _ => Descends.zero
  · intro X Y s _ ih h
    exact (h X s (ses_prod ..).isSubquotient_left).prod
      (ih (fun Z s z => h Z s (z.trans (ses_prod ..).isSubquotient_right)))

variable [Algebra k L] [IsGalois k L] [CharZero L] [Infinite k] [IsAlgClosed L]
  {N : Subgroup G} [N.Normal]

/-- Extend the rational model of the type i across one element g of
inertia, using rational traces on intermediate groups. -/
private theorem extend_model {i : Irr L N} (hy : 0 < (X.clifford i).dim)
    (tr : ∀ H : Subgroup G, N ≤ H → ∀ U : FRep L H, U.Simple →
      U.IsSubquotient (X.comp H.subtype) →
      ∀ h, U.char h ∈ Set.range (algebraMap k L))
    {b : N} {a : k}
    (root : (i.out.charpoly b).rootMultiplicity (algebraMap k L a) = 1)
    (A : FRep k N) (e : (A.map (algebraMap k L)).Iso i.out)
    {g : G} (hg : g ∈ i.inertia) :
    ∃ (H : Subgroup G) (b : N ≤ H) (r : Representation k H A),
      g ∈ H ∧ ∀ n, r (Subgroup.inclusion b n) = A.ρ n := by
  let H := N ⊔ zpowers g
  let m := Subgroup.inclusion (show N ≤ H from le_sup_left)
  let l := Subgroup.inclusion (show H ≤ i.inertia from sup_le i.le_inertia (zpowers_le.mpr hg))
  let V := (X.clifford i).comp l
  -- Take a simple subrepresentation of the Clifford summand.
  obtain ⟨s, hs⟩ := V.exists_simple_sub hy
  let U := V.sub s
  have ux : U.IsSubquotient (X.comp H.subtype) :=
    ((V.embeds_sub s).trans ((X.clifford_embeds i).comp l)).isSubquotient
  let t : H := ⟨g, (le_sup_right : zpowers g ≤ H) (mem_zpowers g)⟩
  -- It contains i; in fact, being over a cyclic quotient, restricts to i.
  have res : i.out.Iso (U.comp m) := by
    have stab := (i.smul_eq_iff _ g).mp ((i.mem_inertia _).mp hg)
    apply hs.iso_res_of_generator i.simple_out m t (MulAut.conjNormal g⁻¹).toMonoidHom
    · intro n
      ext
      change g * (g⁻¹ * n * g⁻¹⁻¹) = n * g
      simp [← mul_assoc]
    · let J := m.range ⊔ zpowers t
      have h : H ≤ J.map H.subtype :=
        sup_le (fun x hx => ⟨m ⟨x, hx⟩, (le_sup_left : m.range ≤ J) ⟨_, rfl⟩, rfl⟩)
          (zpowers_le.mpr ⟨t, (le_sup_right : zpowers t ≤ J) (mem_zpowers t), rfl⟩)
      apply top_unique
      intro x _
      obtain ⟨y, hy, he⟩ := h x.property
      exact (show y = x from Subtype.ext he) ▸ hy
    · exact ((V.embeds_sub s).comp m).isSubquotient.isotypic (X.clifford_isotypic i)
        |>.embeds hs.dim_pos
    · exact stab.symm
  -- Hence we can still apply the simple-root argument.
  rw [res.charpoly] at root
  obtain ⟨T, f⟩ := hs.descends_of_simple_root (g := m b) (tr H le_sup_left U hs ux) ⟨a, rfl⟩ root
  have iso : (T.comp m).Iso A :=
    (iso_map_iff _ _ (algebraMap k L)).mp
      (by rw [map_comp]; exact (f.comp _).trans (e.trans res).symm)
  obtain ⟨u⟩ := iso
  refine ⟨H, le_sup_left, u.toLinearEquiv.conjRingEquiv.toRingHom.toMonoidHom.comp T.ρ,
    t.property, fun n => LinearMap.ext fun x => ?_⟩
  change u ((T.comp m).ρ n (u.toLinearEquiv.symm x)) = _
  rw [u.comm]
  exact congrArg _ (u.toLinearEquiv.apply_symm_apply x)

/-- Descent criterion using simple eigenvalues on restriction to a finite
index normal subgroup. All traces on all simple constituents on
intermediate groups must be in k; k should also contain the [G:N]-th roots
of unity. -/
theorem descends_criterion (hx : X.Semisimple)
    (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (unity : ∀ z : L, z ^ N.index = 1 → z ∈ Set.range (algebraMap k L))
    (tr : ∀ H : Subgroup G, N ≤ H → ∀ A : FRep L H, A.Simple →
      A.IsSubquotient (X.comp H.subtype) →
      ∀ g, A.char g ∈ Set.range (algebraMap k L))
    (roots : ∀ A : FRep L N, A.Simple → A.IsSubquotient (X.comp N.subtype) →
      ∃ (g : N) (a : k), (A.charpoly g).rootMultiplicity (algebraMap k L a) = 1) :
    X.Descends (algebraMap k L) := by
  refine descends_of_constituents _ hx ?_
  intro V s v
  obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero
    (mt (V.comp N.subtype).factors_eq_zero.mp s.dim_pos.ne')
  have ix := (((V.comp N.subtype).mem_factors i).mp hi).trans (v.comp _)
  have := finiteIndex_inertia hi
  have d := s.dim_clifford_pos hi
  have c := s.ind_clifford hi
  refine (Descends.ind ?_ i.inertia.subtype_injective (.inl (c.simple.mpr s))).iso c
  -- Now descend the Clifford summand.
  obtain ⟨b, a, h⟩ := roots _ i.simple_out ix
  obtain ⟨A, e⟩ := i.simple_out.descends_of_simple_root
    (tr N le_rfl _ i.simple_out ix) ⟨a, rfl⟩ h
  let B := N.subgroupOf i.inertia
  let f : B →* N := (subgroupOfEquivOfLe i.le_inertia).toMonoidHom
  have hf : Surjective f := (subgroupOfEquivOfLe i.le_inertia).surjective
  refine split_of_extensions (s.clifford hi) (A.comp f) ?_ ?_ ?_ ?_
  · rw [map_comp]
    exact (simple_comp_iff _ hf).mpr (e.simple.mpr i.simple_out)
  · rw [map_comp]
    exact (e.embeds.trans ((V.clifford_isotypic i).embeds d)).comp _
  · intro g
    obtain ⟨H, b', r, hg, hr⟩ := extend_model d
      (fun H l U t u => tr H l U t (u.trans (v.comp _))) h A e g.property
    let J := H.subgroupOf i.inertia
    let p : J →* H := (i.inertia.subtype.comp J.subtype).codRestrict H fun x => x.property
    exact ⟨J, fun _ h => b' h, r.comp p, hg, fun x => hr (f x)⟩
  · intro z hz
    obtain ⟨m, hm⟩ : B.index ∣ N.index := relIndex_dvd_index_of_le i.le_inertia
    exact unity z (by rw [hm, pow_mul, hz, one_pow])

end OAI.NumberTheory.Langlands.FRep
