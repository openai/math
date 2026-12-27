module

public import OAI.NumberTheory.BirchSwinnertonDyer.DetTorsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Homology
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Tactic.LinearCombination

/-!
# Additivity of torsion

For acyclic two-periodic complexes; all short exact sequences in the property
`P`. The defect in additivity comes entirely from the chosen origins: it is
the alternating sum of the defects on the terms. It cancels on taking
*differences* of torsions for the same sequence of terms, or when one
equips each complex with an isomorphism between its even and odd terms,
compatible with the sequence, and adds its log determinant to the torsion.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] {P : ObjectProperty C}
  {ι : Type*} {c : ComplexShape ι}

namespace CategoryTheory.ObjectProperty.StrictAcyclic
open _root_.CategoryTheory.ObjectProperty

variable {K L M : HomologicalComplex C c} (f : K ⟶ L) (g : L ⟶ M)
  (s : ∀ i, P.SES (f.f i) (g.f i))

include s in
private theorem se : (ShortComplex.mk f g (by ext i; exact (s i).zero)).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun i => (s i).shortExact

private theorem qi (hK : K.Acyclic) (hL : L.Acyclic) : QuasiIso f := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact ⟨0, (hK i).isZero_homology.eq_of_src _ _, (hL i).isZero_homology.eq_of_src _ _⟩

include s

section
variable [P.IsClosedUnderKernels]

lemma of_ses_left (hL : P.StrictAcyclic L) (hM : P.StrictAcyclic M) :
    P.StrictAcyclic K :=
  .of_acyclic ((se f g s).acyclic_X₁ (qi g hL.acyclic hM.acyclic)) fun i => (s i).left

lemma of_ses_mid (hK : P.StrictAcyclic K) (hM : P.StrictAcyclic M) :
    P.StrictAcyclic L :=
  .of_acyclic ((se f g s).acyclic_X₂ hK.acyclic hM.acyclic) fun i => (s i).mid

lemma of_ses_right (hK : P.StrictAcyclic K) (hL : P.StrictAcyclic L) :
    P.StrictAcyclic M :=
  .of_acyclic ((se f g s).acyclic_X₃ (qi f hK.acyclic hL.acyclic)) fun i => (s i).right

end

open BSD.SharedCat.FM

lemma ses_cycles (hK : P.StrictAcyclic K) (hL : P.StrictAcyclic L) (hM : P.StrictAcyclic M)
    (i : ι) : P.SES (cyclesMap f i) (cyclesMap g i) := by
  refine ⟨hK.cycles i, hL.cycles i, hM.cycles i, ?_, ?_⟩
  · have z : f ≫ g = 0 := by ext j; exact (s j).zero
    rw [← cyclesMap_comp, z, cyclesMap_zero]
  rw [shortExact_mk_iff]
  have _ (j : ι) := (s j).mono
  have _ (j : ι) := (s j).epi
  refine ⟨fun x y h => ?_, fun y h => ?_, fun z => ?_⟩
  · apply injective_ap (K.iCycles i)
    apply injective_ap (f.f i)
    rw [← ap_iCycles_cyclesMap, ← ap_iCycles_cyclesMap, h]
  · obtain ⟨x, hx⟩ := (exact_mk_iff ..).mp (s i).exact (ap (L.iCycles i) y)
      (by rw [← ap_iCycles_cyclesMap, h, map_zero])
    have cyc : IsCycle K i x := fun j => injective_ap (f.f j)
      (by rw [← ap_comm, hx]; simp)
    obtain ⟨x, rfl⟩ := (isCycle_iff_exists ..).mp cyc
    exact ⟨x, injective_ap (L.iCycles i) (by rwa [ap_iCycles_cyclesMap])⟩
  · obtain ⟨w, hw⟩ := (isBoundary_iff M _ i rfl _).mp <|
      (exactAt_iff_boundary ..).mp (hM.acyclic i) _ (isCycle_iCycles M i z)
    obtain ⟨y, rfl⟩ := surjective_ap (g.f _) w
    refine ⟨ap (L.toCycles _ i) y, injective_ap (M.iCycles i) ?_⟩
    rwa [ap_iCycles_cyclesMap, ap_iCycles_toCycles, ← ap_comm]

end CategoryTheory.ObjectProperty.StrictAcyclic

namespace BSD.SharedCat.Det

private lemma comm_toCycles {K L : HomologicalComplex C c} (f : K ⟶ L) (i j : ι) :
    f.f i ≫ L.toCycles i j = K.toCycles i j ≫ cyclesMap f j := by
  rw [← cancel_mono (L.iCycles j), Category.assoc, Category.assoc, cyclesMap_i,
    toCycles_i, ← Category.assoc, toCycles_i, f.comm]

variable (D : Det P) {K L M : CochainComplex C (ZMod 2)}

section
variable (f : K ⟶ L) (g : L ⟶ M) (s : ∀ i, P.SES (f.f i) (g.f i))
  (hK : P.StrictAcyclic K) (hL : P.StrictAcyclic L) (hM : P.StrictAcyclic M)
include s hK hL hM

lemma torsion_ses :
    D.torsion L - D.torsion K - D.torsion M =
      D.ses (f.f 0) (g.f 0) - D.ses (f.f 1) (g.f 1) := by
  have t := ObjectProperty.StrictAcyclic.ses_cycles f g s hK hL hM
  have eq (i j : ZMod 2) (r : (ComplexShape.up _).Rel i j) :=
    D.grid (hK.ses i j r) (hL.ses i j r) (hM.ses i j r) (t i) (s i) (t j)
      (cyclesMap_i ..) (comm_toCycles ..) (cyclesMap_i ..) (comm_toCycles ..)
  unfold torsion
  linear_combination eq 0 1 (by rfl) - eq 1 0 (by rfl)

lemma torsion_add_iso_ses
    (a : K.X 0 ⟶ K.X 1) (b : L.X 0 ⟶ L.X 1) (c : M.X 0 ⟶ M.X 1)
    [IsIso a] [IsIso b] [IsIso c]
    (h : a ≫ f.f 1 = f.f 0 ≫ b) (h' : b ≫ g.f 1 = g.f 0 ≫ c) :
    D.torsion L + D.iso b =
      (D.torsion K + D.iso a) + (D.torsion M + D.iso c) := by
  linear_combination D.torsion_ses f g s hK hL hM - D.naturality (s 0) (s 1) a b c h h'

end

lemma torsion_add_iso_iso [P.IsClosedUnderIsomorphisms] (e : K ≅ L) (hK : P.StrictAcyclic K)
    (a : K.X 0 ⟶ K.X 1) (b : L.X 0 ⟶ L.X 1)
    [IsIso a] [IsIso b] (h : a ≫ e.hom.f 1 = e.hom.f 0 ≫ b) :
    D.torsion K + D.iso a = D.torsion L + D.iso b := by
  have he (i) := P.goodIso_of_left (e.hom.f i) (hK.term i)
  have p := D.iso_comp (P.goodIso_of_left a (hK.term _)) (he 1)
  rw [h, D.iso_comp (he 0) (P.goodIso_of_left b (he 0).right)] at p
  linear_combination -p - D.torsion_iso e hK

end BSD.SharedCat.Det

end OAI.NumberTheory.BirchSwinnertonDyer
