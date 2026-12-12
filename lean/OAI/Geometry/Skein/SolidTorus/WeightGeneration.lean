import OAI.CategoryTheory.BigradedDG.Morita.BiproductTriangles
import OAI.Geometry.ExoticSphere.Annulus.Additivity
import OAI.Geometry.ExoticSphere.Annulus.EquivariantRetracts
import OAI.Geometry.Skein.SolidTorus.CableTriangles

/-!
Parallel cores and cable normal forms generate in each weight of the solid torus.
-/

namespace OAI.Geometry.Skein.SolidTorus

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open TorusSlopes

private local instance : T2Space ExoticSphere.VertexCharge.diskBundle.X := ExoticSphere.VertexCharge.diskBundle.hausdorff

open ExoticSphere.AnnularWords EnhancedSewing ExoticSphere.Annulus.MixedDiagrams
open OAI.Geometry.Skein.PhasedTangle hiding Fiber LocalPhases
open ExoticSphere.Charge.Collar
open OAI.Algebra.BigradedComplex

namespace ParallelReduction

open ExoticSphere.Annulus.BandDuality

/-! ## Matching weights -/

theorem word_exists (k : ℤ) : ∃ x : Word .bare, x.weight = k := by
  induction k using Int.induction_on with
  | zero => exact ⟨.nil, Word.weight_nil⟩
  | succ _ ih =>
    obtain ⟨x, h⟩ := ih; exact ⟨x.append (.letter true), by rw [Word.weight_append, h, Word.weight_letter]; rfl⟩
  | pred _ ih =>
    obtain ⟨x, h⟩ := ih; exact ⟨x.append (.letter false), by rw [Word.weight_append, h, Word.weight_letter]; rfl⟩

theorem weight_coil {h : PhaseMode} {c : WordRealization h models.annulus}
    (hc : HasStraightRows models c) (w) :
    chargeIso (weight (c.obj w)) = w.weight := by
  obtain ⟨_, r⟩ := (ExoticSphere.Pages.PlanarCurves.straight_iff _).mp hc w
  exact rows_charge r

section Match

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {b : CylinderOps} {F : TangleOperad.PerfectAction H R}
  (g : MixedEvaluation F.action) (P : F.action.OperadLaws)
  (k : AnnularModelAt R b models .bare) (K : AnnularModelAt R b models .lifted)

def WordOfCharge (n : ℤ) (x : SurfaceCategory R .bare models.annulus) : Prop :=
  ∃ w : Word .bare, w.weight = n ∧ k.words.obj w = x

include g K P

private theorem match_zero (x : EnhancedSewing.PhasedTangle (nil .bare models.annulus.cylinder))
    (e : weight x = 0) :
    (SurfaceCategory R .bare models.annulus).BuiltFrom (WordOfCharge k 0) x := by
  obtain ⟨x, rfl⟩ := exists_lift_of_weight_zero g.toFramedDiagrams x e
  let J : SurfaceCategory R .bare models.annulus ⥤ₕ annularCategory F.action :=
    (H.hull (R.emptyBoundaryCategory .bare AnnularDomain)).inclusionFunctor
  let U : SurfaceCategory R .lifted models.annulus ⥤ₕ annularCategory F.action :=
    (F.action.forgetPhase (TangleOperad.Color.empty .lifted AnnularDomain)).after (H.hull (R.emptyBoundaryCategory .lifted AnnularDomain)).inclusionFunctor
  apply (CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.map_iff J
      (H.hull _).fullyFaithful).mp
  have l : (annularCategory F.action).Isomorphic (U.obj x) (J.obj x.forget) :=
    P.erase_actual (TangleOperad.Color.empty .lifted AnnularDomain) (decoratedTangle x)
  refine ((K.generates.builtFrom x).map U ?_).isomorphic l
  rintro _ ⟨w, rfl⟩
  have hx : U.obj (K.words.obj w) ∈ gradedSlopeValues g 0 (longitudes w.n) 0 := by
    have m := coil_eval g K.straight w (parallel_slopeLink _)
    rw [w.balanced rfl] at m
    exact g.normalizedValues_erase m
  have h := coil_gradedSlopeValues g k.straight w.erase
  have z : w.erase.weight = 0 := w.balanced rfl
  rw [z] at h
  exact CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.isomorphic
    (.of ⟨k.words.obj w.erase, ⟨_, z, rfl⟩, rfl⟩) (gradedSlopeValues_like h hx)

theorem match_all (n : ℤ) (x : EnhancedSewing.PhasedTangle (nil .bare models.annulus.cylinder))
    (e : chargeIso (weight x) = n) :
    (SurfaceCategory R .bare models.annulus).BuiltFrom (WordOfCharge k n) x := by
  obtain ⟨y, v⟩ := word_exists (-n)
  obtain ⟨z, u⟩ := word_exists n
  let a := k.words.obj z
  let d := k.words.obj y
  let B := labelProduct R b .bare models.annulus
  have t :=
    k.representation.nil_retract (z.append y) (by rw [Word.weight_append, u, v, add_neg_cancel])
  have r : (SurfaceCategory R .bare models.annulus).Retract emptyTangle (composeLabels b a d) :=
    t.some.trans ((k.tensorIso.app _ _).symm.retract)
  have h := match_zero g P k K (composeLabels b d x) (chargeIso.injective (by
    rw [composeLabels_weight R g.toFramedDiagrams, map_add, map_zero]
    exact (congrArg₂ (·+·) ((weight_coil k.straight y).trans v) e).trans (neg_add_cancel n)))
  refine (((h.map (B.right a) ?_).isomorphic (composeLabels_assoc P b a d x).symm).retract
    (r.map (B.left x))).isomorphic (composeLabels_unit_l P b x)
  rintro _ ⟨w, q, rfl⟩
  exact CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.isomorphic
    (.of ⟨z.append w, by rw [Word.weight_append, q, u, add_zero], rfl⟩)
    ⟨(k.tensorIso.app _ _).symm⟩

theorem match_val {n x a} (h : x ∈ g.val AnnularUnit (chargeClass n) a) :
    (annularCategory F.action).BuiltFrom (fun y => ∃ w : Word .bare, w.weight = n ∧
      F.action.objectOfBasedTangle (k.words.obj w) = y) x := by
  have b := g.val_build h
  clear h

  let J : SurfaceCategory R .bare models.annulus ⥤ₕ annularCategory F.action :=
    (H.hull (R.emptyBoundaryCategory .bare AnnularDomain)).inclusionFunctor
  induction b with
  | zero _ h => exact .zero h
  | retract r _ ih => exact .retract r ih
  | ext t _ _ iu iv =>
    obtain ⟨_, _, _, t⟩ := t.perfectTriangle
    exact .second t iu iv
  | cell i _ m _ c =>
    refine .shift c ?_
    have e : chargeIso i.wt = n := by rw [m]; exact chargeIso.apply_symm_apply _
    refine (match_all g P k K n (basedTangle _ i) e).map J ?_
    rintro _ ⟨w, v, rfl⟩
    exact .of ⟨w, v, rfl⟩

end Match

lemma loose_build {S : CategoryTheory.BigradedDG.Morita.BundledCategory} (d : S.IsComplete)
    {p : S → Prop} {x} :
    S.BuiltFrom p x ↔ S.GeneratedInDegrees id (fun i _ => p i) x := by
  constructor
  · intro h
    replace h := h.thick d
    induction h with
    | of m => exact .cell _ 0 m _ (.refl ..)
    | zero z => exact .zero _ z
    | retract r _ b => exact .retract r b
    | shift c _ b => exact b.shift d.shift.some (fun _ _ => id) c
    | @cone x _ _ t _ _ i j =>
      exact .ext (t.rotate (d.shift.some.up _)) j
        (i.shift d.shift.some (fun _ _ => id) (d.shift.some.up _))
  intro b
  induction b with
  | cell _ _ m _ c => exact .shift c (.of m)
  | zero _ h => exact .zero h
  | ext t _ _ i j =>
    obtain ⟨_, _, _, t⟩ := t.perfectTriangle; exact .second t i j
  | retract r _ b => exact .retract r b

/-! An X-layer may be arbitrarily adjoined on the outside of an already cleared word. -/

namespace SlopeReduction

abbrev negativeDouble : SlopePair := (2, -1)

abbrev negativeDiagonal : SlopePair := (1, -1)

inductive Clear : List SlopePair → Prop
  | nil : Clear []
  | core : Clear [firstSlope]
  | twist (k j) {qs} : Clear ((1,k)::qs) → Clear ((1,j)::qs)
  | peel {qs} : Clear qs → Clear (secondSlope::qs)
  | outer {ps} : Clear ps → Clear (ps ++ [negativeDouble])
  | left (ps qs) {p q a b} : ParallelReduction.SkeinTriple p q a b →
      Clear (ps ++ p::q::qs) → Clear (ps ++ b::qs) → Clear (ps ++ a::qs)
  | mid (ps qs) {p q a b} : ParallelReduction.SkeinTriple p q a b →
      Clear (ps ++ a::qs) → Clear (ps ++ b::qs) → Clear (ps ++ p::q::qs)
  | right (ps qs) {p q a b} : ParallelReduction.SkeinTriple p q a b →
      Clear (ps ++ a::qs) → Clear (ps ++ p::q::qs) → Clear (ps ++ b::qs)

def InAlphabet (p) := p = negativeDouble ∨ p = negativeDiagonal ∨ p = firstSlope

def All (l : List SlopePair) := ∀ p ∈ l, InAlphabet p

private lemma all_append {l r} : All (l ++ r) ↔ All l ∧ All r := by
  simp [All, or_imp, forall_and]

private lemma all_cons {p l} : All (p::l) ↔ InAlphabet p ∧ All l := by simp [All]

private lemma commute (ps qs) (p) (hp : InAlphabet p)
    (short : ∀ a, InAlphabet a → Clear (ps ++ a::qs))
    (prev : Clear (ps ++ p::negativeDouble::qs)) :
    Clear (ps ++ negativeDouble::p::qs) := by
  rcases hp with rfl|rfl|rfl
  · exact prev
  · have h : ParallelReduction.SkeinTriple negativeDouble negativeDiagonal firstSlope (negativeDouble+negativeDiagonal) := by unfold ParallelReduction.SkeinTriple; decide
    have e := short _ (.inr (.inr rfl))
    exact .mid ps qs h e (.left ps qs (skeinTriple_swap h) prev e)
  · have h : ParallelReduction.SkeinTriple negativeDouble firstSlope (negativeDouble+firstSlope) negativeDiagonal := by unfold ParallelReduction.SkeinTriple; decide
    have e := short _ (.inr (.inl rfl))
    exact .mid ps qs h (.right ps qs (skeinTriple_swap h) e prev) e

def Through (m : ℕ) := ∀ l : List SlopePair, l.length ≤ m → All l → Clear l

private lemma plunge {m} (short : Through m) {ps qs : List SlopePair}
    (h : All ps) (k : All qs) (e : ps.length + qs.length ≤ m) :
    Clear (ps ++ negativeDouble::qs) := by
  induction qs generalizing ps with
  | nil => exact .outer (short ps (by simpa using e) h)
  | cons p qs ih =>
    obtain ⟨hp, d⟩ := all_cons.mp k
    refine commute ps qs p hp (fun a ha =>
      short _ (by simpa using e) (all_append.mpr ⟨h,all_cons.mpr ⟨ha,d⟩⟩)) ?_
    have t : (ps ++ [p]).length + qs.length ≤ m := by
      simp only [List.length_append, List.length_cons, List.length_nil] at e ⊢; omega
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih
      (all_append.mpr ⟨h, all_cons.mpr ⟨hp, by simp [All]⟩⟩) d t

private lemma core_clear {m} (short : Through m) (w : ℤ) {qs : List SlopePair}
    (k : All qs) (e : qs.length ≤ m) :
    Clear ((1, w)::qs) := by
  cases qs with
  | nil => exact .twist 0 w Clear.core
  | cons p qs =>
    obtain ⟨hp, d⟩ := all_cons.mp k
    have small := short qs (by simpa using (Nat.le_trans (Nat.le_succ _) e)) d
    have big := short (negativeDouble::qs) e (all_cons.mpr ⟨.inl rfl, d⟩)
    have b : ParallelReduction.SkeinTriple firstSlope negativeDiagonal secondSlope negativeDouble := by unfold ParallelReduction.SkeinTriple; decide

    rcases hp with rfl|rfl|rfl
    · exact .twist 0 w (plunge short (ps := [firstSlope])
        (by simp [All,InAlphabet]) d (by simpa only [List.length_cons,List.length_nil,Nat.add_comm] using e))
    · exact .twist 0 w (.mid [] qs b small.peel big)
    · exact .twist (-1) w (.mid [] qs (skeinTriple_swap b) big small.peel)

private lemma through (m) : Through m := by
  induction m with
  | zero =>
    rintro (_|_) e k
    · exact .nil
    · simp at e
  | succ m ih =>
    rintro (_|⟨p,l⟩) e k
    · exact .nil
    replace e : l.length ≤ m := Nat.le_of_succ_le_succ e
    obtain ⟨hp, d⟩ := all_cons.mp k
    rcases hp with rfl|rfl|rfl
    · exact plunge ih (ps := []) (by simp [All]) d (by simpa)
    · exact core_clear ih (-1) d e
    · exact core_clear ih 0 d e

theorem longitudes_clear (m) : Clear (longitudes m) :=
  SlopeReduction.through _ _ le_rfl (fun _ h => .inr (.inr (List.mem_replicate.mp h).2))

variable {F : TangleOperad}

def GeneratesOn (S : CategoryTheory.BigradedDG.Morita.BundledCategory) (P : S → Prop) (A : Set S) :=
  ∀ x ∈ A, S.BuiltFrom P x

private theorem evaluate_clear (g : MixedEvaluation F) (n) (P)
    (seed : ∀ a, NegativeCabling a → GeneratesOn (annularCategory F) P
        (g.val AnnularUnit (chargeClass n) (a.place cylinderEquiv)))
    {l} (h : Clear l) (m) :
    GeneratesOn (annularCategory F) P (slopeValues g n (l ++ List.replicate m negativeDouble)) := by
  have root (m : ℕ) (b : Bool) :
      GeneratesOn (annularCategory F) P
        (slopeValues g n (if b then firstSlope :: List.replicate m negativeDouble else List.replicate m negativeDouble)) := by
    let s := chooseStack (List.replicate m negativeDouble)
    have p : HasSlopes s (List.replicate m negativeDouble) := choose_hasSlopes _
    rw [← flag_slopeValues g n p]
    have eq : s.slopes = List.replicate m negativeDouble := by
      unfold HasSlopes at p
      rwa [List.map_replicate, primitiveOrMeridian_eq (show Primitive negativeDouble from by unfold Primitive; decide)] at p
    exact seed (coreWithLayers b s)
      ⟨b, s, rfl, fun _ e => (List.mem_replicate.mp
        (show _ ∈ List.replicate m negativeDouble from eq ▸ List.mem_map_of_mem e)).2⟩
  induction h generalizing m with
  | nil => exact root m false
  | core => exact root m true
  | outer _ i =>
    rw [List.append_assoc, List.cons_append, List.nil_append]
    exact i (m+1)
  | twist j k _ i =>
    rw [List.cons_append]
    intro x h
    have c := (F.shift AnnularUnit).iso (0, -(j-k)) x
    exact .shift c.symm (i m _ ((slopeValues_curl g n _ k j c).mp h))

  | peel _ i =>
    rw [List.cons_append]
    intro x h
    obtain ⟨y, u, b, k, ⟨z⟩⟩ := (slopeValues_peel _ _ _).mp h
    exact (loose_build (F.closedUnderConesAndRetracts AnnularUnit)).mpr
      (.biproduct (F.closedUnderConesAndRetracts AnnularUnit) z
      (fun r => (loose_build (F.closedUnderConesAndRetracts AnnularUnit)).mp (.shift (k r).some (i m _ u))))

  | left ps qs d _ _ i j =>
    simp only [List.append_assoc, List.cons_append] at i j ⊢
    intro x h
    obtain ⟨_, _, y, z, t⟩ := (triple g n ps (qs ++ _) d).left h
    obtain ⟨_, _, _, t⟩ := t.perfectTriangle
    exact .first t (i m _ y) (j m _ z)
  | mid ps qs d _ _ i j =>
    simp only [List.append_assoc, List.cons_append] at i j ⊢
    intro x h
    obtain ⟨_, _, y, z, t⟩ := (triple g n ps (qs ++ _) d).middle h
    obtain ⟨_, _, _, t⟩ := t.perfectTriangle
    exact .second t (i m _ y) (j m _ z)
  | right ps qs d _ _ i j =>
    simp only [List.append_assoc, List.cons_append] at i j ⊢
    intro x h
    obtain ⟨_, _, y, z, t⟩ := (triple g n ps (qs ++ _) d).right h
    obtain ⟨_, _, _, t⟩ := t.perfectTriangle
    exact .third t (i m _ y) (j m _ z)

end SlopeReduction

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {b : CylinderOps} {F : TangleOperad.PerfectAction H R}
  (g : MixedEvaluation F.action) (P : F.action.OperadLaws)
  (k : AnnularModelAt R b models .bare) (K : AnnularModelAt R b models .lifted)

open SlopeReduction

private abbrev Pattern (good : SolidTorus.FramedLink → Prop) (n) (x) :=
  ∃ ink, (∃ t, good t ∧ ink = t.place cylinderEquiv) ∧ x ∈ g.val AnnularUnit (chargeClass n) ink

include k K P

private lemma generation (f : TransportGeneration g) (good)
    (s : ∀ n m, GeneratesOn (annularCategory F.action) (Pattern g good n)
        (slopeValues g n (longitudes m))) :
    GenerationBy g good := by
  intro h M i u pier a e x hx
  obtain ⟨w, t, r⟩ := g.orient _ (a.place cylinderEquiv)
  let n := chargeIso (cohomologyClass _ w)
  have v : (a.place cylinderEquiv).AdmitsFraming (chargeClass n) :=
    (show chargeClass n = _ from chargeIso.symm_apply_apply _).symm ▸ r.accept t
  refine f.build (allow := fun b _ => good b) v ?_ pier e x hx
  intro y l
  show (annularCategory F.action).GeneratedInDegrees id (fun z _ => Pattern g good n z) y
  apply (loose_build (F.action.closedUnderConesAndRetracts AnnularUnit)).mp
  refine (match_val g P k K l).bind ?_
  rintro _ ⟨q, a, rfl⟩
  exact s n q.n _ (show _ ∈ slopeValues g n _ from
    ⟨0, a ▸ coil_gradedSlopeValues g k.straight q⟩)

theorem parallelAndCableGeneration (f : TransportGeneration g) : ParallelAndCableGeneration g where
  parallel := generation g P k K f _ fun n m x h =>
    .of ⟨_, ⟨_, ⟨m, parallel_slopeLink m⟩, rfl⟩, h⟩
  negativeCabling := generation g P k K f _ fun n m => by
    have e := evaluate_clear g n (Pattern g NegativeCabling n)
      (fun a p _ h => .of ⟨_, ⟨a, p, rfl⟩, h⟩) (longitudes_clear m) 0
    rwa [List.replicate_zero, List.append_nil] at e

end ParallelReduction

end

end OAI.Geometry.Skein.SolidTorus
