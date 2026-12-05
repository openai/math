module

public import OAI.GeometricTopology.InvarianceOfDomain.Hemispheres

namespace OAI

@[expose] public section

namespace GeometricTopology.InvarianceOfDomain
open Function Set Topology TopologicalSpace Filter Metric ContinuousMap
open AlgebraicTopology AugmentedSingular AugmentedComplex AugmentedComplex.Subcomplex

set_option autoImplicit false
noncomputable section
variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace Involution
variable (p : Involution X)
variable {A B : Set X} {a b : ChainGroup ModTwo X (n+1)}

-- Chain version; avoid transporting named Hom types across identifications of cover names.
theorem span_test (w : univ ⊆ interior A ∪ interior B) (x : SupportedIn A a) (y : SupportedIn B b)
    (d : boundary a = boundary b) (b0 : (chain ModTwo X).IsBoundary (a-b)) :
    ∃ e : ChainGroup ModTwo X (n+1), SupportedIn A e ∧ SupportedIn B e ∧ boundary e = boundary a := by
  let T := supportedComplex ModTwo A; let W := supportedComplex ModTwo B
  let f := T.diagonal W; let g := T.fromUnion W; let V := T.inter W
  let j : (T.complex.directSum W.complex).M (n+1) := (T.term _ x, W.term _ y)
  let K : V.complex.M n := ⟨boundary a, x.δ, d.symm ▸ y.δ⟩
  have c : K.1 = boundary a := rfl
  have d0 : (T.complex.directSum W.complex).d j = f.f K := Prod.ext (Eq.refl (⟨boundary a, x.δ⟩ : T.complex.M n)) (Subtype.ext d.symm)
  have m : (T.plus W).inclusion.f (g.f j) = a-b := T.fromUnionVal W _
  have p : V.complex.Cycle K := (V.cycle _).2 (Cycle.d a)
  have H : (T.plus W).complex.Cycle (g.f j) := by
    apply (Cycle.iff_d_eq_zero _).2
    rw [g.comm, d0]; exact ((T.unionSeq W).ker _).apply_apply_eq_zero _
  have U := AugmentedComplex.ShortExact.connecting_class (T.unionSeq W) H p (Eq.refl (g.f j)) d0
  have I : (T.plus W).complex.IsBoundary (g.f j) := (T.plus W).inclusion.injective_iff.mp ((quasiIso_of_interior_cover (k := ModTwo) w) (n+1)).1 _ H (m.symm ▸ b0)
  rw [(class_zero H).mpr I, map_zero] at U
  obtain ⟨e, k⟩ := (class_zero p).mp U.symm; exact ⟨e.val, e.prop.1, e.prop.2, congrArg (fun x : V.complex.M n => x.val) k⟩

abbrev NonboundingHemisphere (n : ℕ) :=
    ∃ x : ChainGroup ModTwo X n, p.Hemisphere n x ∧ ¬(chain ModTwo X).IsBoundary x

theorem none_neg {M : Type*} [AddCommGroup M] [Module ModTwo M] (u : M) : -u = u := by
  have h : u+u = 0 := by rw [← show (1 : ModTwo) • u = u from one_smul _ _, ← add_smul, show (1 : ModTwo)+1 = 0 from by decide, zero_smul]
  exact (eq_neg_of_add_eq_zero_right h).symm

variable (q : Involution Y)

/-- Raise hemisphere class from an equivariant model inside the overlap. -/
theorem injective_induced (l : univ ⊆ interior A ∪ interior B) (h : MapsTo p.map A B)
    (d : (chain ModTwo A).Vanishes n)
    (e : C(Y,↥(A ∩ B))) (w : Injective ((mapChains (k := ModTwo) e).homologyMap n))
    (k : ∀ y, p.map (e y).val = (e (q.map y)).val)
    (t : q.NonboundingHemisphere n) : p.NonboundingHemisphere (n+1) := by
  obtain ⟨y, H, m⟩ := t
  let z : ChainGroup ModTwo ↥(A ∩ B) n := (mapChains e).f y
  have C := (mapChains e).cycle (q.hemisphere_cycle y H)
  let α := subtypeMap (A ∩ B)
  let x : ChainGroup ModTwo X n := (mapChains α).f z
  have v : p.Hemisphere n x := by unfold x z; rw [pushforward_comp]; exact q.hemisphere_map p (α.comp e) (fun y => (k y).symm) _ H
  have r (i : ChainGroup ModTwo ↥(A ∩ B) n) : SupportedIn (A ∩ B) ((mapChains α).f i) := ((subspaceInclusion (A ∩ B)).f i).prop
  let T := supportedComplex ModTwo A
  obtain ⟨b, u⟩ := ((Hom.vanishes_iff _ (subspaceInclusion_iso (k := ModTwo) A n)).1 d) (T.term x ((r z).mono inter_subset_left))
    ((T.cycle _).2 (p.hemisphere_cycle x v))
  have u : (chain ModTwo X).d b.val = x := congrArg (fun t : T.complex.M n => t.val) u
  refine ⟨p.symmetrize.f b.val, ⟨b.val, rfl, u.symm ▸ v⟩, fun j => ?_⟩
  rw [p.both_chain] at j
  let g := p.inducedMap.f b.val
  have a : boundary g = boundary b.val := by
    unfold g AlgebraicTopology.AugmentedSingular.boundary; rw [p.inducedMap.comm, u]
    have k := p.symmetrize_eq_zero x v; rw [both_chain] at k; exact (eq_neg_of_add_eq_zero_right k).trans (none_neg _)
  obtain ⟨f, a, b, w'⟩ := span_test l b.prop (b := g) (push_carry p.map h _ b.prop) a.symm
    (by rw [sub_eq_add_neg, none_neg]; exact j)
  exact m ((mapChains e).injective_iff.mp w _ (q.hemisphere_cycle y H) ((subspaceInclusion (A ∩ B)).injective_iff.mp ((subspaceInclusion_iso (A ∩ B) n).1) z C
    ⟨(supportedComplex ModTwo (A ∩ B)).term f (supported_inter a b), Subtype.ext (w'.trans u)⟩))
end Involution
end
end GeometricTopology.InvarianceOfDomain

end

end OAI
