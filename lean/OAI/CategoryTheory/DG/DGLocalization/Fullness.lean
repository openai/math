import OAI.CategoryTheory.BigradedDG.Morita.TensorFractions

/-!
A fraction presentation gives a fullness criterion for localization.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita
namespace OAI.CategoryTheory.DG.DGLocalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG BigradedDG.Morita.TensorFractions Function

variable {I : Type} {A B C : Morita.IndexedCategory I}
  {S : Set (Morita.EndFamily A)} {F : Morita.QuasiFunctor A B (fun i => i)}
    {G : Morita.QuasiFunctor A C (fun i => i)} {K : Morita.QuasiFunctor C B (fun i => i)}

private theorem via
    (e : ∀ {i j} (x : A.cohomHom i j), K.mapCohomology (G.mapCohomology x) = F.mapCohomology x)
    {i j} (x : A.cohomHom i j) (s : Morita.EndFamily A) (y : C.cohomHom i j) :
    K.mapCohomology (G.mapCohomology (s j).val ⋄ y) = K.mapCohomology (G.mapCohomology x) ↔
      F.mapCohomology (s j).val ⋄ K.mapCohomology y = F.mapCohomology x := by
  rw [K.mapCohomology_mul, e (s j).val, e x]

theorem surjective_of_fraction
    (l : Morita.IsLocalization S F) (h : Morita.InvertsAll S G)
    (e : ∀ {i j} (x : A.cohomHom i j), K.mapCohomology (G.mapCohomology x) = F.mapCohomology x)
    (i j : I) :
    Surjective (K.mapCohomology (i := i) (i' := j)) := by
  intro y
  obtain ⟨s, hs, x, hx⟩ := (l.post i j).clearsDenominators y
  obtain ⟨z, hz⟩ := (left_bijective _ (h s hs j)).2 (G.mapCohomology x)
  change G.mapCohomology (s j).val ⋄ z = G.mapCohomology x at hz
  refine ⟨z, ((l.post i j).action_bijective s hs).1 ?_⟩
  exact ((via e x s z).mp (congrArg _ hz)).trans hx.symm

theorem invertsAll_comp_ff (ff : K.FullyFaithful)
    (e : ∀ {i j} (x : A.cohomHom i j), K.mapCohomology (G.mapCohomology x) = F.mapCohomology x) :
    Morita.InvertsAll S G ↔ Morita.InvertsAll S F := by
  unfold Morita.InvertsAll
  refine forall_congr' fun s => forall_congr' fun _ => forall_congr' fun i => ?_
  rw [← show K.onEnd i (G.onEnd i (s i)) = F.onEnd i (s i) from e _]
  let w := AlgEquiv.ofBijective (K.onEnd i) (ff i i)
  exact (isUnit_map_iff w _).symm

theorem loc_comp_ff (ff : K.FullyFaithful)
    (e : ∀ {i j} (x : A.cohomHom i j), K.mapCohomology (G.mapCohomology x) = F.mapCohomology x) :
    Morita.IsLocalization S G ↔ Morita.IsLocalization S F := by
  constructor
  · intro h
    refine localization h.ore ((invertsAll_comp_ff ff e).mp h.inverts) ?_ ?_
    · intro i j x hx
      exact (h.post i j).kernel_torsion x ((ff i j).1 ((e x).trans (hx.trans (map_zero _).symm)))
    · intro i j y
      obtain ⟨z, rfl⟩ := (ff i j).2 y
      obtain ⟨s, hs, x, hx⟩ := (h.post i j).clearsDenominators z
      exact ⟨s, hs, x, (via e x s z).mp (congrArg _ hx)⟩
  · intro h
    refine localization h.ore ((invertsAll_comp_ff ff e).mpr h.inverts) ?_ ?_
    · intro i j x hx
      exact (h.post i j).kernel_torsion x ((e x).symm.trans ((congrArg _ hx).trans (map_zero _)))
    · intro i j y
      obtain ⟨s, hs, x, hx⟩ := (h.post i j).clearsDenominators (K.mapCohomology y)
      exact ⟨s, hs, x, (ff i j).1 ((via e x s y).mpr hx)⟩

end

end OAI.CategoryTheory.DG.DGLocalization
