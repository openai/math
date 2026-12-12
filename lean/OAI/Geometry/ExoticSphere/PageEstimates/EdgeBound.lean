import OAI.CategoryTheory.BigradedDG.Morita.PairingComparison
import OAI.CategoryTheory.BigradedDG.Morita.ShiftedRepresentable
import OAI.CategoryTheory.BigradedDG.Morita.Transposition
import OAI.Geometry.ExoticSphere.PageEstimates.SemisimpleEdges
import OAI.Geometry.ExoticSphere.Pages.CornerData

/-!
Semisimple boundary edges and the completed Beck–Chevalley comparison give a bound on the diagonal
cofiber.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace PageEstimates
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open OAI.CategoryTheory.BigradedDG.Morita.ShiftedRepresentable
variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {i j : I}
  {k : J}
variable {d : Degree} {r s : ℤ} {M N : Morita.RightModule A} {P : Morita.Bimodule A B}

def FaithfulClass (x : M.cohomology () i) : Prop :=
  ∀ {j} (w : ZeroHom A j i), x ◁ w.1 = 0 → w = 0

namespace HasSemisimpleEdges
variable (c : HasSemisimpleEdges A)
include c

lemma annihilator (x : M.cohomology () i) :
    ∃ e : ZeroHom A i i, x ◁ e.1 = 0 ∧
      ∀ {j} (w : ZeroHom A j i), x ◁ w.1 = 0 → e ⬗ w = w := by
  let p : Submodule ℂ (ZeroHom A i i) :=
    LinearMap.ker ((M.rightAction x).comp ((A.homComplex i i).coh.G 0).subtype)
  have right (u : ZeroHom A i i) (hu : u ∈ p) (v : ZeroHom A i i) : u ⬗ v ∈ p := by
    change x ◁ u.1 = 0 at hu
    change x ◁ (u.1 ⋄ v.1) = 0
    rw [← Morita.rightAction_assoc, hu, map_zero, LinearMap.zero_apply]
  obtain ⟨e, z, fixes⟩ := (c i i).projection p right
  refine ⟨e, z, ?_⟩
  intro j w hw
  obtain ⟨v, h⟩ := (c j i).regularHom w
  have pw : w ⬗ v ∈ p := by
    change x ◁ (w.1 ⋄ v.1) = 0
    rw [← Morita.rightAction_assoc, hw, map_zero, LinearMap.zero_apply]
  have g := zeroHom_assoc_of (fixes _ pw) w
  rwa [zeroHom_assoc w v w, h] at g

lemma mono_free (t : ScalarEnd A i) {x : M.cohomology () i} (nx : x ≠ 0) : FaithfulClass x := by
  obtain ⟨e, z, fixes⟩ := c.annihilator x
  obtain ⟨a, rfl⟩ := t e
  change x ◁ (a • A.one i) = 0 at z
  rw [map_smul, Morita.rightAction_one] at z
  have : a = 0 := (smul_eq_zero.mp z).resolve_right nx
  intro j w hw
  rw [← fixes w hw, this, zero_smul, map_zero, LinearMap.zero_apply]

omit c in
private lemma generates_rightAction (u : A.cohomHom j i) :
    generator A i d ◁ u = lineGenerator d ⋈ (show (A.unit i).bimodule.cohomology () j from u) := by
  rw [generator, Morita.barPairing_rightAction]
  exact congrArg _ (Morita.id_cohomComp u)

omit c in
private lemma generates_free : FaithfulClass (generator A i d) := by
  intro j w z
  rw [generates_rightAction] at z
  exact Subtype.ext ((bijective_insert_lineGenerator d (A.unit i).bimodule j).1
      (z.trans (map_zero _).symm))

lemma edge_cell (b : r ≤ totalDegree d) : (representable A i d).VanishesBelow r :=
  shift_lower (by rintro ⟨⟩ j; exact (c j i).pre.depth)
    (by simpa only [add_zero] using b)

lemma residual (m : M.VanishesBelow r) (b : r ≤ totalDegree d)
    (f : Morita.BimoduleMap (representable A i d) M)
    (h : FaithfulClass (f.mapCohomology (generator A i d))) : f.cone.VanishesBelow r := by
  refine f.depth_cone ?_
  intro b₀
  rw [show b₀ = () by cases b₀; rfl]
  intro j
  constructor
  · intro g l x gx z
    obtain ⟨u, gu, rfl⟩ := exists_homogeneous_preimage d gx
    change A.cohomHom j i at u
    by_cases e : g - d = 0
    · rw [e] at gu
      rw [← generates_rightAction, Morita.BimoduleMap.rightAction] at z
      rw [show u = 0 from congrArg Subtype.val (h (j := j) ⟨u, gu⟩ z)]
      exact map_zero _
    · have low : totalDegree (g - d) ≤ 0 := by
        change g.1 - d.1 + (g.2 - d.2) ≤ 0
        unfold totalDegree at l b
        omega
      rw [(c j i).pre.pure low e gu]
      exact map_zero _
  · intro g l y gy
    rw [m () j l gy]
    exact ⟨0, Morita.Homogeneous.zero, map_zero _⟩

open OAI.CategoryTheory.BigradedDG.Morita.Saturation.Binary

omit c in
lemma edge_directSum (m : M.VanishesBelow r) (n : N.VanishesBelow r) :
    (Morita.Saturation.Binary.product M N).VanishesBelow r := by
  intro a i g l x gx
  apply separate
  · rw [map_zero]
    exact m a i l ((fst ..).mapCohomology.map_degree gx)
  · rw [map_zero]
    exact n a i l ((snd ..).mapCohomology.map_degree gx)

omit c in
lemma directSum_injective (M N : Morita.RightModule A) (P : Morita.Bimodule A B) (k) :
    Function.Injective (((left M N).append P).mapCohomology (i := ()) (j := k)) := by
  have q : ((fst M N).comp (left M N)).QuasiIso := by
    apply Morita.BimoduleMap.quasiIso_of_bij
    intro a i
    have e (x : M.cohomology a i) : ((fst M N).comp (left M N)).mapCohomology x = x := by
      rw [Morita.BimoduleMap.comp_h, left, fst_bind, Morita.BimoduleMap.id_h]
    rw [funext e]
    exact Function.bijective_id
  intro x y h
  apply (((fst M N).comp (left M N)).append P).bij
    (q.barMap (Morita.BimoduleMap.quasiIso_id P)) () k |>.injective
  rw [Morita.BimoduleMap.append_comp, Morita.BimoduleMap.comp_h, Morita.BimoduleMap.comp_h, h]

lemma combine {x : M.cohomology () i} {y : N.cohomology () i}
    (gx : Morita.Homogeneous d x) (gy : Morita.Homogeneous d y) (hy : FaithfulClass y) :
    ∃ z : (Morita.Saturation.Binary.product M N).cohomology () i, Morita.Homogeneous d z ∧
      FaithfulClass z ∧
      ∃ u : A.cohomHom i i, z ◁ u = (left M N).mapCohomology x := by
  obtain ⟨e, a, fixes⟩ := c.annihilator x
  have g : Morita.Homogeneous d (y ◁ e.1) := by simpa only [add_zero] using gy.rightAction e.gr
  let z := (left M N).mapCohomology x + (right M N).mapCohomology (y ◁ e.1)
  have l : (fst M N).mapCohomology z = x := by
    unfold z; rw [map_add, left, right, fst_bind, fst_bind, Morita.BimoduleMap.id_h, null_h, add_zero]
  have r : (snd M N).mapCohomology z = y ◁ e.1 := by
    unfold z; rw [map_add, left, right, snd_bind, snd_bind, null_h, Morita.BimoduleMap.id_h, zero_add]
  refine ⟨z, ((left ..).mapCohomology.map_degree gx).add ((right ..).mapCohomology.map_degree g),
      ?_, A.one i - e.1, ?_⟩
  · intro j w zw
    have hw : x ◁ w.1 = 0 := by rw [← l,← Morita.BimoduleMap.rightAction,zw,map_zero]
    rw [← fixes w hw]
    apply hy
    rw [val_zeroComp, ← Morita.rightAction_assoc, ← r, ← Morita.BimoduleMap.rightAction, zw,
        map_zero]
  apply separate
  · rw [Morita.BimoduleMap.rightAction, l, map_sub, Morita.rightAction_one, a, sub_zero, left,
        fst_bind, Morita.BimoduleMap.id_h]
  · rw [Morita.BimoduleMap.rightAction, r, map_sub, Morita.rightAction_one,
        Morita.rightAction_assoc, ← val_zeroComp, fixes e a, sub_self, left, snd_bind, null_h]

theorem rel (p : P.VanishesBelow s) : P.ShiftsBound s := by
  intro T r t u₀
  rw [show u₀ = () by cases u₀; rfl]
  intro k g l x gx
  by_contra hx
  refine Morita.bar_vanishes_of_finite_annihilation (fun Q y => Q.VanishesBelow r ∧
      Morita.Homogeneous g y ∧ y ≠ 0) (by simp) ?_ x ⟨t, gx, hx⟩
  rintro Q y ⟨q, gy, hy⟩ a ha
  have bound : r ≤ totalDegree a.degree := le_of_not_gt fun l => ha (q () a.column l a.homogeneous)
  have low :
      (Morita.Saturation.Binary.product Q (representable A a.column a.degree)).VanishesBelow r :=
    edge_directSum q (c.edge_cell bound)
  obtain ⟨z, gz, hz, u, hu⟩ :=
    c.combine a.homogeneous (homogeneous_generator A a.column a.degree) generates_free
  obtain ⟨f, ef⟩ := exists_map_generator gz
  refine ⟨f.cone, f.coneInclusion.comp (left Q (representable A a.column a.degree)), ?_,
      c.residual low bound f (by rwa [ef]),
    ((f.coneInclusion.comp (left Q (representable A a.column a.degree))).append P).mapCohomology.map_degree gy, ?_⟩
  · rw [Morita.BimoduleMap.comp_h]
    rw [← hu, ← ef, ← Morita.BimoduleMap.rightAction, Morita.BimoduleMap.coneInclusion_zero]
  · intro h
    rw [Morita.BimoduleMap.append_comp, Morita.BimoduleMap.comp_h] at h
    apply hy
    apply directSum_injective Q (representable A a.column a.degree) P k
    rw [map_zero]
    refine f.append_inj P (representable_lower p (add_le_add_left bound _)) (i := ()) (k := k)
      l (((left Q (representable A a.column a.degree)).append P).mapCohomology.map_degree gy) ?_
    exact h

end HasSemisimpleEdges
end PageEstimates

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace PageEstimates
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

section
variable {I : Type} {A : Morita.IndexedCategory I} {i j k : I}

abbrev reversed (A : Morita.IndexedCategory I) (f : ZeroHom A i j) : ZeroHom A.op j i := f

lemma reversed_mul (f : ZeroHom A j k) (g : ZeroHom A i j) :
    reversed A g ⬗ reversed A f = reversed A (f ⬗ g) := by
  apply Subtype.ext
  change (A.compPair ..).braided.H.e g.1 f.1 = (A.compPair ..).H.e f.1 g.1
  rw [Pairing.braided_H _ f.gr g.gr, zero_koszulSign, one_smul]

lemma SemisimpleEdge.op (h : SemisimpleEdge A i j) : SemisimpleEdge A.op j i := by
  refine ⟨h.pre, ?_⟩
  intro f
  obtain ⟨g, hg⟩ := h.regularHom f
  let x : ZeroHom A i j := f
  refine ⟨reversed A g, ?_⟩
  change reversed A x ⬗ reversed A g ⬗ reversed A x = reversed A x
  rw [reversed_mul, reversed_mul, zeroHom_assoc]
  exact hg

set_option backward.isDefEq.respectTransparency false in
open OAI.CategoryTheory.BigradedDG.Morita.ShiftedRepresentable in

private theorem barPairing_bound_of_mark
    (c : HasSemisimpleEdges A) (mono : ScalarEnd A i)
    {U V : Morita.DGAlgebra} {d : ℤ} (P : Morita.PointedBimodule U A () i)
    (p : P.bimodule.VanishesBelow 0) (t : P.point ≠ 0) (T : Morita.Bimodule A V)
      (k : T.VanishesBelow d) :
    Morita.ConeBound (0+d) (.atLeft (P.bimodule.insertPair T () i ()) P.point_degree) := by
  let M := P.bimodule.resL (U.scalar ())
  let x : M.cohomology () i := P.point
  have gr : Morita.Homogeneous 0 x := P.point_degree
  obtain ⟨f, ef⟩ := exists_map_generator gr
  have low : M.VanishesBelow 0 := p
  have res := c.residual low (d := 0) le_rfl f
    (by rw [ef]; exact c.mono_free (M := M) (x := x) mono t)
  have hit := f.append_gap T ((c.rel k) res) () ()
  have g :
      Morita.ConeBound (0 + d) (.atLeft ((representable A i 0).insertPair T () i ())
          (homogeneous_generator A i 0)) :=
    Morita.ConeBound.of_bij (bijective_insert_generator T i 0 ())
  have v : Morita.ConeBound (0+d) (.atLeft (M.insertPair T () i ()) gr) :=
    g.post hit fun y => (f.append_barPairing T _ y).trans (congrArg (fun u : M.cohomology () i => u ⋈ y) ef)
  exact v

set_option backward.isDefEq.respectTransparency false in
theorem HasSemisimpleEdges.pointedBound (c : HasSemisimpleEdges A)
    {S : Morita.PointedLeftModule A i}
    (mono : ScalarEnd A i) (p : S.bimodule.VanishesBelow 0) (t : S.point ≠ 0) :
    S.CofiberBound 0 := by

  have op : HasSemisimpleEdges A.op := fun j k => (c k j).op

  intro T r b
  rw [add_comm]
  have g :=
    barPairing_bound_of_mark op mono S.op (fun _ k => p k ()) t T.transpose (fun k _ => b () k)
  let v := T.transposeComp S.bimodule
  have flip {d} {x : T.cohomology () i} (gx : Morita.Homogeneous d x) :
      S.op.point ⋈ T.transposeH x = v.mapCohomology ((T ⊚ S.bimodule).transposeH (S.pairRight T x)) := by
    have e := T.transposeComp_barPairing S.bimodule gx S.point_degree
    rw [koszulSign_zero, one_smul] at e
    exact e.symm
  constructor
  · intro d l x gx z
    apply T.transposeH_bijective.injective
    rw [map_zero]
    exact g.inj l (T.transposeH.map_degree gx) ((flip gx).trans (by rw [z, map_zero, map_zero]))
  · intro d l y gy
    have low := g.vanishesBelow (fun _ lt _ gx => b () i ((zero_add r) ▸ lt) gx)
    have z : y = 0 := by
      apply (T ⊚ S.bimodule).transposeH_bijective.injective
      rw [map_zero]
      apply (v.bij (T.transposeComp_quasi _) () ()).injective
      rw [map_zero]
      exact low l (v.mapCohomology.map_degree ((T ⊚ S.bimodule).transposeH.map_degree gy))
    rw [z]
    exact ⟨0, Morita.Homogeneous.zero, map_zero _⟩

end

section
variable {S : Morita.BundledCategory} {I : Type} {f : I → S}

lemma semisimpleEdge_lines (lines : S.PositiveGenerators f) (i j : I) :
    SemisimpleEdge S.underlying (f i) (f j) := by
  have van {g : Degree} (l : totalDegree g ≤ 0) (n : ¬ (g = 0 ∧ i = j))
      {x : S.cohomology (f i) (f j)}
      (gx : Morita.Homogeneous g x) : x = 0 := by
    by_contra hx
    exact n ((lines.diagonal _ _ _ _ gx hx).2.resolve_left (not_lt.mpr l))
  by_cases hij : i = j
  · subst j
    have t : ScalarEnd S.underlying (f i) := ScalarEnd.mk (lines.scalar i)
    exact ⟨⟨fun l n => van l (fun eq => n eq.1), t.fin⟩, t.regularHom⟩
  · exact SemisimpleEdge.separated (fun l => van l (fun eq => hij eq.2))

lemma AdditiveClosure.of_bip {P : S → Prop} [Fintype I] {x : S}
    (h : ∀ i, P (f i)) (b : S.Biproduct f x) : AdditiveClosure S.underlying P x := by
  refine ⟨I, inferInstance, fun i => ⟨f i, h i,
    ⟨_, (b.pieces i).deg_out⟩, ⟨_, (b.pieces i).deg_inl⟩⟩, Subtype.ext ?_⟩
  rw [Submodule.coe_sum]
  exact b.total

end

open Pages
variable {H : Morita.PerfectHulls} {R : Skein.EnhancedSewing.PhasedCategories} {a : Page H R}

lemma addGeneratedBy_generates (s : a.GeneratorLaws) (i : a.Label) :
    AdditiveClosure a.category.underlying (fun x => ∃ k, a.simple k = x) (a.generator i) := by
  obtain ⟨_, j, ⟨b⟩⟩ := s.decompose i
  exact AdditiveClosure.of_bip (fun k => ⟨j k, rfl⟩) b

lemma generatorCategory_semisimple (s : a.GeneratorLaws)
    (lines : a.category.PositiveGenerators a.simple) :
    HasSemisimpleEdges a.generatorCategory := by
  intro i j
  have t : SemisimpleEdge a.category.underlying (a.generator i) (a.generator j) :=
    SemisimpleEdge.additiveClosure (addGeneratedBy_generates s i) (addGeneratedBy_generates s j) (by
      rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩; exact semisimpleEdge_lines lines k l)
  exact ⟨t.pre, t.regularHom⟩

lemma empty_scalarEnd (s : a.GeneratorLaws) (lines : a.category.PositiveGenerators a.simple) :
    ScalarEnd a.generatorCategory.op a.empty := by
  obtain ⟨v⟩ := s.vacuum
  exact ScalarEnd.retract (ScalarEnd.mk (lines.scalar a.empty)) (i := a.generator a.empty)
    ⟨v.inv, v.inv_degree⟩ ⟨v.val, v.degree⟩ (Subtype.ext v.inverse_laws.1)

lemma empty_id_ne_zero (s : a.GeneratorLaws) (lines : a.category.PositiveGenerators a.simple) :
    a.generatorCategory.op.one a.empty ≠ 0 := by
  obtain ⟨r⟩ := s.simple_retract a.empty
  intro z
  change a.category.underlying.one (a.generator a.empty) = 0 at z
  apply lines.nonzero a.empty
  rw [← r.id, ← Morita.id_cohomComp r.inl, z, map_zero, LinearMap.zero_apply, map_zero]

variable (b : a.CornerData)

def diagonalComparisonDE :
    Morita.DerivedEquivalence (b.pair.pullbackBimodule b.diagonal.bimodule)
      a.generatorCategory.op.diagonal :=
  b.restrictDiagonal_equiv.some.map

variable {i j k : a.Label}

def diagonalComparison :
    Morita.CohomologyMap (b.diagonal.bimodule.c (i, j) ())
      (a.generatorCategory.op.homComplex j i) :=
  (diagonalComparisonDE b).cohomMap.comp (b.pair.intoPullback b.diagonal.bimodule)

lemma diagonalComparison_bij : Function.Bijective (diagonalComparison b (i := i) (j := j)) :=
  ((diagonalComparisonDE b).bijective i j).comp (b.pair.intoPullback_bij b.diagonal.bimodule)

lemma diagonalComparison_act (f : a.generatorCategory.op.cohomHom i k)
    (x : b.diagonal.bimodule.cohomology (i, j) ()) :
    diagonalComparison b (b.pair.mapCohomology₂ f (a.generatorCategory.one j) ▷ x) =
      f ⋄ diagonalComparison b x := by
  let d := diagonalComparisonDE b
  change d.cohomMap (b.pair.intoPullback b.diagonal.bimodule (i := k) (j := j) _) = _
  rw [b.pair.intoPullback_leftAction b.diagonal.bimodule (j := j), Morita.Zigzag.leftAction]
  rfl

lemma diagonalComparison_vac :
    diagonalComparison b (i := a.empty) (j := a.empty) b.diagonal.point =
      a.generatorCategory.op.one a.empty :=
  b.restrictDiagonal_equiv.some.map_point

lemma diagonal_class (i : a.Label) :
    ∃ x : b.diagonal.bimodule.cohomology (i, i) (), Morita.Homogeneous 0 x ∧ ∀ k,
      Function.Bijective (fun f : a.generatorCategory.op.cohomHom i k =>
        b.pair.mapCohomology₂ f (a.generatorCategory.one i) ▷ x) := by
  obtain ⟨x, e⟩ := (diagonalComparison_bij b (i := i) (j := i)).2 (a.generatorCategory.op.one i)
  refine ⟨x, (diagonalComparison b).reflects_degree (diagonalComparison_bij b).1 (by rw [e]; exact a.generatorCategory.op.one_degree i), ?_⟩

  intro k
  apply (Function.Bijective.of_comp_iff' (diagonalComparison_bij b (i := k) (j := i)) _).mp
  refine (congrArg Function.Bijective ?_).mpr (Function.bijective_id
      (α := a.generatorCategory.op.cohomHom i k))
  funext f; rw [Function.comp_apply, diagonalComparison_act, e, Morita.cohomComp_id, id]

lemma cofiberBound_of_hasSemisimpleEdges (s : a.GeneratorLaws)
    (lines : a.category.PositiveGenerators a.simple)
    (h : HasSemisimpleEdges b.corner) (m : ScalarEnd b.corner a.vacuumPair) :
    b.diagonal.CofiberBound 0 := by
  refine h.pointedBound m ?_ ?_
  · rintro ⟨i, j⟩ t
    rw [show t = () by cases t; rfl]
    exact (FinitePositiveEdge.of_injective (f := diagonalComparison b)
        ((generatorCategory_semisimple s lines i j).op.pre) (diagonalComparison_bij b).1).depth
  · exact fun e => empty_id_ne_zero s lines (by rw [← diagonalComparison_vac b, e, map_zero])

end PageEstimates

end

end OAI.Geometry.ExoticSphere
