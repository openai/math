import OAI.CategoryTheory.BigradedDG.Morita.CentralFactorization
import OAI.Geometry.Skein.SolidTorus.ParallelPowers

/-!
Bounds on the bidegrees of maps to and from the vacuum control the factorization
ideal in two successive triangles. For the oppositely oriented pair at the
longitudinal core, the symmetric-square decomposition gives the scalar term.
-/

namespace OAI

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Geometry.ExoticSphere.Charge.VerticalFiber
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open Skein.SolidTorus

structure VacuumBounds (S : Morita.BundledCategory) (e t : S) : Prop where
  end_q_nonnegative : ∀ d, S.SupportsHom e e d → 0 ≤ d.2
  incoming_q_nonnegative : ∀ d, S.SupportsHom e t d → 0 ≤ d.2
  outgoing_h_nonpositive : ∀ d, S.SupportsHom t e d → d.1 ≤ 0
  commutators_factor : ∀ u : Morita.DegreeZeroEnd S.underlying t, S.ScalarModuloIdeal e u

variable {S T : Morita.BundledCategory} {e zz yy x m : S}

lemma support (F : S ⥤ₕ T) (g : F.underlying.FullyFaithful) {y : S} {d}
    (h : T.SupportsHom (F.obj x) (F.obj y) d) : S.SupportsHom x y d := by
  obtain ⟨a, l, n⟩ := h
  obtain ⟨b, rfl⟩ := (g ..).surjective a
  exact ⟨_, F.mapCohomology.reflects_degree (g ..).injective l, show b ≠ 0 from fun v => n
      (v ▸ map_zero _)⟩

lemma VacuumBounds.transport (l : VacuumBounds S e zz)
    (r : S ⥤ₕ S) (g : r.underlying.FullyFaithful) (o : S.Isomorphic (r.obj e) e) :
    VacuumBounds S e (r.obj zz) where
  end_q_nonnegative := l.end_q_nonnegative
  incoming_q_nonnegative d s := by
    simpa using l.incoming_q_nonnegative _ (support r g (o.symm.retractOfCopies.supportsHom
          (.refl _) s))
  outgoing_h_nonpositive d s := by
    simpa using l.outgoing_h_nonpositive _ (support r g
        (Morita.BundledCategory.RetractOfCopies.supportsHom (.refl _) o.symm.retractOfCopies s))
  commutators_factor u := by
    obtain ⟨v, h⟩ := (g zz zz).surjective u.cls
    let a : Morita.DegreeZeroEnd S.underlying zz :=
      ⟨v, r.mapCohomology.reflects_degree (g ..).injective (h ▸ u.gr)⟩
    rw [← show r.mapEnd zz a = u from Morita.DegreeZeroEnd.unique h]
    exact ((l.commutators_factor a).map r).trans o.retractOfCopies

private lemma cone_generated {q : ℤ} (t : ShiftedSum S q e m) :
    S.RetractOfShifts m (fun z d => z = e ∧ (d = 0 ∨ d = (0, q))) := by
  obtain ⟨_, ⟨c⟩, ⟨b⟩⟩ := t
  apply b.retractOfShifts_children
  intro i
  fin_cases i
  · exact .of ⟨rfl, .inl rfl⟩
  · exact c.mutuallyGenerate.2.use ⟨rfl, .inr (neg_neg _)⟩

private lemma support_triangle {p q : S} (t : S.FormsTriangle p x q) {d} (s : S.SupportsHom e x d) :
    S.SupportsHom e p d ∨ S.SupportsHom e q d := by
  obtain ⟨f, g, h, r⟩ := t.perfectTriangle
  obtain ⟨a, l, n⟩ := s
  by_cases k : g ⋄ a = 0
  · obtain ⟨b, m, rfl⟩ := (r.post e).fg.graded_zero l k
    exact .inl ⟨b, m, by rintro rfl; exact n (map_zero _)⟩
  exact .inr ⟨_, zero_add d ▸ r.gr₂.mul l, k⟩

private lemma q_bound (w : TwoResolutionTriangles S e zz yy x) (z : VacuumBounds S e zz) :
    ∀ d, S.SupportsHom e x d → 0 ≤ d.2 := by
  obtain ⟨t, m, ⟨c⟩, tw, r⟩ := w.right
  intro d s
  rcases support_triangle r s with a|a
  · obtain ⟨_, _, ⟨rfl, h⟩, b⟩ := (cone_generated tw).supportsHom_in a
    have u := z.end_q_nonnegative _ b
    rcases h with rfl|rfl
    · simpa using u
    · change 0 ≤ d.2 - 2 at u
      omega
  · have u :=
      z.incoming_q_nonnegative _ (Morita.BundledCategory.RetractOfCopies.supportsHom
          (.refl _) c.mutuallyGenerate.2 a)
    rw [neg_neg, add_zero] at u
    change 0 ≤ d.2 - 2 at u
    omega

private lemma factored_comp_zero {p : S.cohomology yy yy} (d : S.FactorsInSpan e p)
    (q : ∀ d, S.SupportsHom e x d → 0 ≤ d.2)
    {a : S.cohomology yy x} (g : Morita.Homogeneous (1, -2) a) : a ⋄ p = 0 := by
  induction d with
  | zero => rw [map_zero]
  | add _ _ u v => rw [map_add,u,v,add_zero]
  | @fact i v gi gv =>
    have k : a ⋄ v = 0 := by
      by_contra n
      have r := q _ ⟨_, g.mul gv, n⟩
      exact absurd r (by decide)
    rw [← Morita.cohomComp_assoc, k, map_zero, LinearMap.zero_apply]

private lemma comp_factors {p : S.cohomology x m} {v : S.cohomology m x}
    (gp : Morita.Homogeneous 0 p) (gv : Morita.Homogeneous 0 v)
    (q : ∀ d, S.SupportsHom e x d → 0 ≤ d.2)
    (tw : ShiftedSum S (-2) e m) : S.FactorsInSpan e (v ⋄ p) := by
  rw [← Morita.id_cohomComp p]
  refine (cone_generated tw).test (fun s => S.FactorsInSpan e (v ⋄ s ⋄ p)) ?_ ?_ ?_
  · simpa using (Morita.BundledCategory.FactorsInSpan.zero (S := S) (e := e) (x := x) (y := x))
  · intro _ _ u w
    rw [map_add, LinearMap.add_apply, map_add]
    exact u.add w
  rintro _ _ i l ⟨rfl, h⟩ gi gl
  rw [Morita.cohomComp_assoc l, ← Morita.cohomComp_assoc v]
  rcases h with rfl|rfl
  · exact .fact (by simpa using gi.mul gp) (by simpa using gv.mul gl)
  · have k : v ⋄ l = 0 := by
      by_contra n
      exact absurd (q _ ⟨_, gv.mul gl, n⟩) (by decide)
    rw [k, map_zero, LinearMap.zero_apply]
    exact .zero

lemma commutators_factor (w : TwoResolutionTriangles S e zz yy x) (z : VacuumBounds S e zz)
    (y : VacuumBounds S e yy)
    (u : Morita.DegreeZeroEnd S.underlying x) : S.ScalarModuloIdeal e u := by
  obtain ⟨t, m, ⟨c⟩, tw, r⟩ := w.left
  obtain ⟨f, g, h, tri⟩ := r.perfectTriangle
  have gf : Morita.Homogeneous (1,-2) (f ⋄ c.val) := by simpa using tri.gr₁.mul c.gr
  let a := u.cls ⋄ f ⋄ c.val
  have ga : Morita.Homogeneous (1,-2) a := by simpa using u.gr.mul gf
  have k : g ⋄ a = 0 := by
    by_contra n
    obtain ⟨_, _, ⟨rfl, h⟩, b⟩ := (cone_generated tw).supportsHom_in ⟨_, tri.gr₂.mul ga, n⟩
    have h' := y.outgoing_h_nonpositive _ b
    rcases h with rfl|rfl <;> exact absurd h' (by decide)

  obtain ⟨b, gb, hb⟩ := (tri.post yy).fg.graded_zero ga k
  let v : Morita.DegreeZeroEnd S.underlying yy := ⟨c.inv ⋄ b, by
    change Morita.Homogeneous 0 (c.inv ⋄ b)
    simpa only [neg_add_cancel] using c.grInv.mul gb⟩
  obtain ⟨d, mist⟩ := y.commutators_factor v
  refine ⟨d, ?_⟩
  have l : (u - d • 1).cls ⋄ f = 0 := by
    have i := factored_comp_zero mist (q_bound w z) gf
    change (f ⋄ c.val) ⋄ ((c.inv ⋄ b) - d • S.one yy) = 0 at i
    rw [map_sub, map_smul, Morita.cohomComp_id, Morita.cohomComp_assoc f,
        ← Morita.cohomComp_assoc c.val, c.cancel.1, Morita.id_cohomComp, hb] at i
    change (u.cls - d • S.one x) ⋄ f = 0
    dsimp only [a] at i
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, Morita.id_cohomComp]
    have j := congrArg (fun u => u ⋄ c.inv) i
    rwa [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, map_zero,
        LinearMap.zero_apply,
      Morita.cohomComp_assoc, Morita.cohomComp_assoc, c.cancel.1, Morita.cohomComp_id] at j
  obtain ⟨a, ga, ha⟩ := (tri.pre x).hf.graded_zero (u - d • 1).gr l
  unfold Morita.BundledCategory.InFactorIdeal
  rw [← ha]
  exact comp_factors tri.gr₂ ga (q_bound w z) tw

end Geometry.ExoticSphere.Charge.VerticalFiber

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

namespace Geometry.ExoticSphere.Charge.VerticalFiber
open Annulus.SimpleObjects AnnularWords Skein.SolidTorus Skein.EnhancedSewing

lemma vacuum_commutators_factor {S : Morita.BundledCategory} {obj : Word .bare → S}
    (v : SimpleDecomposition obj)
    (x : Word .bare) (n : x.n = 2) (w : x.weight = 0) (u : Morita.DegreeZeroEnd S.underlying
        (obj x)) :
    S.ScalarModuloIdeal (obj .nil) u := by
  refine Morita.BundledCategory.ScalarModuloIdeal.biproduct (v.biproduct_obj x)
    (t := x.weightLabel.highestSummand) (v.scalar _) (fun i h => ?_) u
  have m := i.tag.n_mod
  have c := i.charge
  have k := i.length_lt h
  rw [x.weightLabel_n, n] at k
  rw [x.weightLabel_charge, w] at c
  have e : i.tag = HighestWeight.nil := by
    apply HighestWeight.ext
    · rw [HighestWeight.n_nil]; omega
    · rw [c, HighestWeight.charge_nil]
  change S.RetractOfCopies (v.simple i.tag) _ 0
  rw [e]
  exact v.simple_nil.retractOfCopies

abbrev dualPair : Word .bare := (Word.letter true).append (Word.letter false)

lemma dualPair_zero : dualPair.weight = 0 := by
  unfold dualPair
  rw [Word.weight_append, Word.weight_letter, Word.weight_letter]
  rfl

variable {R : PhasedCategories} {b : CylinderOps} (H : Morita.PerfectHulls)
  (k : AnnularWords.AnnularModelAt R b models .bare)

open AnnularWords.AnnularModelAt Decomposition Annulus.MixedDiagrams Skein.TorusSlopes
  Pages.PlanarCurves

private lemma hull_support {I : Type} {A : Morita.IndexedCategory I} (L : Morita.PerfectHull A)
    {x y : I} {d} (s : L.category.SupportsHom (L.includeObj x) (L.includeObj y) d) :
      A.bundled.SupportsHom x y d :=
  support L.inclusionFunctor L.fullyFaithful s

private lemma pie_support {x y d} (s : (annulusHull H R models .bare).category.SupportsHom
    (k.wordInHull H x) (k.wordInHull H y) d) :
    d.1 ≤ 0 ∧ 0 ≤ d.2 ∧ (d.2 = 0 → d.1 = 0) := by
  unfold wordInHull at s
  obtain ⟨_, g, n⟩ := hull_support _ s
  exact k.degrees x y _ _ g n

private lemma dualPair_bounds :
    VacuumBounds _ (k.wordInHull H .nil) (k.wordInHull H dualPair) where
  end_q_nonnegative _ s := (pie_support _ _ s).2.1
  incoming_q_nonnegative _ s := (pie_support _ _ s).2.1
  outgoing_h_nonpositive _ s := (pie_support _ _ s).1
  commutators_factor := vacuum_commutators_factor (k.simpleSystem H) dualPair rfl dualPair_zero

variable {H} {F : Skein.TangleOperad.PerfectAction H R} (g : MixedEvaluation F.action)

include k in
lemma vertical_centered (h : TwoStrandResolution g) (p : FramedSlope) (hp : p.slope = (2, -1)) :
    let t := AnnularValues g (layers (OrderedSlopes.one p))
    t.Nonempty ∧ ∀ x ∈ t, ∀ u : Morita.DegreeZeroEnd (F.action.category AnnularUnit).underlying x,
      (F.action.category AnnularUnit).ScalarModuloIdeal (F.action.objectOfBasedTangle emptyTangle)
        u := by
  obtain ⟨_, row⟩ := (straight_iff _).mp k.straight dualPair
  obtain ⟨a, l, -⟩ := parallel_rows row
  have c := coil_eval g k.straight dualPair l
  rw [dualPair_zero, map_zero] at c
  have z :
      VacuumBounds (F.action.category AnnularUnit) (F.action.objectOfBasedTangle emptyTangle)
        (k.wordInHull H dualPair) :=
    dualPair_bounds H k
  obtain ⟨r, ff, e, w⟩ := h l (k.wordInHull H dualPair) c
  obtain ⟨n, t⟩ := w p hp
  exact ⟨n, fun x hx => commutators_factor (t x hx) z (z.transport r ff e)⟩

end Geometry.ExoticSphere.Charge.VerticalFiber

end

end OAI
