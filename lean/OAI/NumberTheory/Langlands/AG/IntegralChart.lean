module

public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.AG.Reduced

/-!
# Charts on an irreducible reduced space
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

set_option autoImplicit false
open _root_.CategoryTheory Space Topology

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k}

lemma reduced_spec (A : CommAlgCat.{0} k) [IsReduced A] : Reduced (Spec A) := by
  intro B x
  change ((Spec A).red Set.univ).mem ((Spec A).map x (𝟙 A))
  exact ((Spec A).red Set.univ).map x
    ((mem_red_iff (X := Spec A) (S := Set.univ) (𝟙 A)).mpr fun _ => trivial)

lemma reduced_spec_iff : Reduced (Spec A) ↔ IsReduced A :=
  ⟨(isChart_id A).isReduced,fun _ => reduced_spec A⟩

instance [IsDomain A] : IrreducibleSpace (Spec A).Pt :=
  (ptSpec A).symm.surjective.irreducibleSpace (ptSpec A).symm.continuous

lemma domain_iff_reduced_irreducible :
    IsDomain A ↔ Reduced (Spec A) ∧ IrreducibleSpace (Spec A).Pt := by
  constructor
  · intro
    exact ⟨reduced_spec _, inferInstance⟩
  · rintro ⟨h,i⟩
    have := reduced_spec_iff.mp h
    have hp := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp
      ((ptSpec A).surjective.irreducibleSpace (ptSpec A).continuous)
    rw [nilradical_eq_zero] at hp
    exact IsDomain.of_bot_isPrime _

lemma OpenImm.domain_of_irreducible {f : Spec A ⟶ X} (hf : OpenImm f)
    [PreirreducibleSpace X.Pt] (h : Reduced X) (ne : Nonempty (Spec A).Pt) :
    IsDomain A :=
  domain_iff_reduced_irreducible.mpr ⟨hf.reduced h,
    { toNonempty := ne, toPreirreducibleSpace := hf.pt.preirreducibleSpace }⟩

lemma Chart.isDomain_of_irreducible (c : Chart X) [PreirreducibleSpace X.Pt]
    (h : Reduced X) (hne : c.range.Nonempty) : IsDomain c.A := by
  rw [← c.range_ptMap] at hne
  exact c.openImm.domain_of_irreducible h (Set.range_nonempty_iff_nonempty.mp hne)

end OAI.NumberTheory.Langlands.AG
