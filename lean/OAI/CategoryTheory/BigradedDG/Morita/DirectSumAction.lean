import OAI.CategoryTheory.DG.BarExactness
import OAI.CategoryTheory.DG.GroupoidColimit

/-!
A basis of representables identifies the summands of a bar product on cohomology and tests
bijectivity of its action on each summand.
-/

/-! Cohomology sum families in bars. -/

namespace OAI.CategoryTheory.BigradedDG.Morita.CohomologySum

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG OAI.Algebra.BigradedComplex BigradedDG

open _root_.CategoryTheory Limits DG.GroupoidColimit DG.StableAbelian DG.CofiberCalculus Function
variable {K : Type}

section
variable {X : K → Cochain} {Y Z : Cochain} {a : ∀ i, X i ⟶ Y}

theorem of_directSum (ha : IsSum a) :
    LinearAlgebra.DirectSumPresentation (fun i => mapHLinear (a i)) := by
  have h := IsSum.sigma X
  refine (directSum_sigma X).post _ (mapHLinear_bijective (h.iso ha).hom) ?_
  exact fun i _ => by rw [← mapHLinear_comp, h.ι_iso ha i]

theorem iff_quasiIso (ha : IsSum a) {b : ∀ i, X i ⟶ Z} (f : Y ⟶ Z)
    (w : ∀ i, a i ≫ f = b i) :
    LinearAlgebra.DirectSumPresentation (fun i => mapHLinear (b i)) ↔ WeakEq f := by
  change _ ↔ CochainMap.QuasiIso f
  rw [quasi_iff_total]
  change _ ↔ Bijective (mapHLinear f)
  have p := of_directSum ha
  have t (i) (x) : mapHLinear f (mapHLinear (a i) x) = mapHLinear (b i) x := by rw [← mapHLinear_comp,w]
  refine ⟨fun q => ⟨?_, ?_⟩, fun h => p.post _ h t⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨s, x, rfl⟩ := p.spans z
    simp_rw [map_sum, t] at hz
    apply Finset.sum_eq_zero
    intro i hi
    rw [q.independent _ _ hz i hi, map_zero]
  · intro z
    obtain ⟨s, x, rfl⟩ := q.spans z
    exact ⟨∑ i ∈ s, mapHLinear (a i) (x i), by simp only [map_sum, t]⟩

end

variable {I J L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory L}
  {X : K → Morita.Bimodule A B} {Y : Morita.Bimodule A B}

def IsComponentwiseSum (a : ∀ k, X k ⟶ Y) : Prop :=
  ∀ i j, LinearAlgebra.DirectSumPresentation (fun k => mapHLinear ((Bimodule.component i j).map
        (a k)))

theorem map_iff_quasiIso {D : Type*} [Category* D] {Z : K → D} {U V : D}
    {f : ∀ k, Z k ⟶ U} (hf : IsSum f)
    {g : ∀ k, Z k ⟶ V} (r : U ⟶ V) (w : ∀ k, f k ≫ r = g k)
    (F : D ⥤ Cochain) (s : Sums F) :
    LinearAlgebra.DirectSumPresentation (fun k => mapHLinear (F.map (g k))) ↔ WeakEq (F.map r) :=
  iff_quasiIso (s hf) _ fun _ => by rw [← F.map_comp,w]

variable {a : ∀ k, X k ⟶ Y}

theorem IsComponentwiseSum.post (h : IsComponentwiseSum a) (F : Morita.Bimodule A B ⥤ Cochain)
    (d : ExactCocontinuous F) :
    LinearAlgebra.DirectSumPresentation (fun k => mapHLinear (F.map (a k))) := by
  have p := IsSum.sigma X
  obtain ⟨r, w⟩ := p.exists_desc a
  apply (map_iff_quasiIso p _ w _ d.sums).mpr
  apply d.homotopical
  intro i j
  exact (map_iff_quasiIso p _ w _ (Bimodule.exactCocontinuous_component _ _ i j).sums).mp (h i j)

theorem IsComponentwiseSum.map (h : IsComponentwiseSum a)
    (F : Morita.Bimodule A B ⥤ Morita.Bimodule C B) (d : ExactCocontinuous F) :
    IsComponentwiseSum (fun k => F.map (a k)) :=
  fun i j => h.post _ (d.comp (Bimodule.exactCocontinuous_component _ _ i j))

/-- In particular can whisker with arbitrary matrix. -/
theorem IsComponentwiseSum.whisker (h : IsComponentwiseSum a) (M : Morita.Bimodule C A) :
    IsComponentwiseSum (fun k => (Bimodule.preBar M).map (a k)) :=
  h.map _ (Bimodule.exactCocontinuous_preBar M)

structure RepresentableBasis (P : Morita.Bimodule A B) (u : K → I) (j : J) where
  generator : ∀ k, P.cohomology (u k) j
  homogeneous : ∀ k, Homogeneous 0 (generator k)
  directSum (i : I) : LinearAlgebra.DirectSumPresentation (fun k => (P.leftAction (i' := i)).flip (generator k))

section
variable {V : K → Type} {W : Type}
  [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  [AddCommGroup W] [Module ℂ W] {f : ∀ k, V k →ₗ[ℂ] W}

lemma subsingleton_of_directSum (p : LinearAlgebra.DirectSumPresentation f)
    (h : ∀ k, Subsingleton (V k)) :
    Subsingleton W := by
  have hz (w : W) : w = 0 := by
    obtain ⟨s, x, rfl⟩ := p.spans w
    exact Finset.sum_eq_zero fun k _ => by rw [(h k).allEq (x k) 0, map_zero]
  exact ⟨fun _ _ => (hz _).trans (hz _).symm⟩

lemma bijective_summand (p : LinearAlgebra.DirectSumPresentation f)
    (g : W →ₗ[ℂ] W) (t : ∀ k, V k →ₗ[ℂ] V k)
    (w : ∀ k x, g (f k x) = f k (t k x)) (h : Bijective g)
    (k : K) : Bijective (t k) := by
  classical
  refine ⟨fun x y e => p.injective k (h.injective (by rw [w, w, e])), fun y => ?_⟩
  obtain ⟨z, hz⟩ := h.surjective (f k y)
  obtain ⟨s, x, rfl⟩ := p.spans z
  simp_rw [map_sum, w] at hz
  by_cases hk : k ∈ s
  · let v : ∀ i, V i := update 0 k y
    have e : ∑ i ∈ s, f i (v i) = f k y := by
      rw [Finset.sum_eq_single_of_mem k hk]
      · rw [show v k = y from update_self ..]
      intro i _ hi
      rw [show v i = 0 from update_of_ne hi .., map_zero]
    have zero : ∑ i ∈ s, f i (t i (x i) - v i) = 0 := by
      simp only [map_sub, Finset.sum_sub_distrib, hz, e, sub_self]
    exact ⟨_, (sub_eq_zero.mp (p.independent _ _ zero k hk)).trans (update_self ..)⟩
  · let v : ∀ i, V i := update (fun i => t i (x i)) k (-y)
    have e : ∑ i ∈ s, f i (v i) = f k y := by
      rw [← hz]
      refine Finset.sum_congr rfl fun i hi => congrArg (f i) (update_of_ne ?_ ..)
      rintro rfl; exact hk hi
    have zero : ∑ i ∈ insert k s, f i (v i) = 0 := by
      rw [Finset.sum_insert hk, e, show v k = -y from update_self .., map_neg, neg_add_cancel]
    have z : y = 0 := neg_eq_zero.mp
      ((update_self ..).symm.trans (p.independent _ _ zero k (Finset.mem_insert_self ..)))
    exact ⟨0, (map_zero _).trans z.symm⟩

end

namespace RepresentableBasis
variable {P : Morita.Bimodule A B} {u : K → I} {j : J} (p : RepresentableBasis P u j)

private def column (P : Morita.Bimodule A B) (j : J) : Morita.LeftModule A :=
  Bimodule.fromLeft (P.underlying.left j) (P.unital.b j)

private def basisMap (k : K) :
    BimoduleMap (column A.diagonal (u k)) (column P j) where
  underlying := {
    f := fun _ => (Bimodule.colNT (p.homogeneous k)).hom
    left_natural := fun _ => (Bimodule.colNT (p.homogeneous k)).naturality
    right_natural := by
      intros
      exact CochainMap.map_smul _ _ _
  }

private lemma basisMap_apply (k : K) (i : I) (x : A.cohomHom (u k) i) :
    (p.basisMap k).mapCohomology (i := i) (j := ()) x = x ▷ p.generator k :=
  Bimodule.colNT_h (p.homogeneous k) i x

private lemma componentwiseSum : IsComponentwiseSum (fun k => (p.basisMap k).asHom) :=
  fun i _ => (p.directSum i).post LinearMap.id bijective_id fun k x => (p.basisMap_apply k i x).symm

/-- Entrance version of sum criterion. -/
theorem directSum_bar (M : Morita.Bimodule C A) (x : L) :
    LinearAlgebra.DirectSumPresentation (fun k => (barPairing (P := M) (i := x)).flip
        (p.generator k)) := by
  refine (p.componentwiseSum.whisker M x ()).exchange id bijective_id
    (fun k z => z ⋈ A.diagonalUnit (u k)) (fun k => IndexedCategory.diagonalUnit_bijective_right ..) ?_
  intro k z
  change ((BimoduleMap.id M).barMap (p.basisMap k)).mapCohomology
      (z ⋈ (show (column A.diagonal (u k)).cohomology (u k) () from A.diagonalUnit (u k))) = _
  rw [BimoduleMap.barMap_barPairing, BimoduleMap.id_h]
  have eq :
      (p.basisMap k).mapCohomology (i := u k) (j := ()) (A.diagonalUnit (u k)) = p.generator k :=
    (p.basisMap_apply k _ _).trans (one_leftAction _)
  exact congrArg (barPairing z) eq

theorem bijective_action (M : Morita.Bimodule C A) (x : L) (b : B.cohomHom j j)
    (a : ∀ k, A.cohomHom (u k) (u k))
    (w : ∀ k, p.generator k ◁ b = a k ▷ p.generator k)
    (h : Bijective ((M ⊚ P).rightAction (i := x) |>.flip b)) (k : K) :
    Bijective ((M.rightAction (i := x)).flip (a k)) :=
  bijective_summand (p.directSum_bar M x) ((M ⊚ P).rightAction.flip b)
    (fun k => M.rightAction.flip (a k))
    (fun k y => (barPairing_rightAction y (p.generator k) b).trans
    ((congrArg (barPairing y) (w k)).trans (barPairing_balance ..).symm)) h k

end RepresentableBasis

end

end OAI.CategoryTheory.BigradedDG.Morita.CohomologySum
