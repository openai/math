module

public import OAI.NumberTheory.Langlands.AG.MassPush
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Degrees and masses in fiber squares
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Mass

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable {P : Space k} {i : P ⟶ X} {f : X ⟶ Y} {y : pt k ⟶ Y} {q : P ⟶ pt k}

lemma mono_pt (x : pt k ⟶ X) : Mono x :=
  ⟨fun _ _ _ => Subsingleton.elim ..⟩

lemma sq_inj (s : IsPullback i q f y) : Function.Injective (ptMap i) := by
  have := mono_pt y
  have := s.mono_fst_of_mono
  exact injective_ptMap i

lemma proj (s : IsPullback i q f y) (z : pt k ⟶ P) : (z ≫ i) ≫ f = y := by
  rw [Category.assoc, s.w, ← Category.assoc, Subsingleton.elim (z ≫ q) (𝟙 _), Category.id_comp]

variable [ChowBM k] [Biv (Space k)] [ChowModelAPI k] [CycleAPI k]

omit [ChowModelAPI k] in
lemma proper_pt [Good (pt k)] [Good X] (x : pt k ⟶ X) : BProper x := by
  refine .of_comp ?_ (.of_good (toPt X))
  rw [Subsingleton.elim (x ≫ _) (𝟙 _)]
  exact .id _

variable [Good X] [Good Y]

lemma isolated_iff (s : IsPullback i q f y) (z : pt k ⟶ P) :
    IsolatedAt f (z ≫ i) ↔ IsOpen ({bpt z} : Set P.Pt) := by
  have := (show Good (pt k) from ChowModelAPI.pt_good)
  have hi := (proper_pt y).base s.flip
  have := hi.rep.source
  have e : Topology.IsClosedEmbedding (ptMap i) :=
    .of_continuous_injective_isClosedMap (continuous_ptMap i) (sq_inj s) hi.uc.isClosedMap
  rw [e.isOpen_iff, IsolatedAt, bpt_comp]
  constructor
  · rintro ⟨t,ht,hz,h⟩
    refine ⟨t,ht, Set.Subset.antisymm (fun a ha => sq_inj s (h _ ha ?_)) (Set.singleton_subset_iff.mpr hz)⟩
    rw [s.pt_comm, s.pt_comm, eq_basePt (ptMap q a), eq_basePt (ptMap q (bpt z))]
  · rintro ⟨t,ht,eq⟩
    have hz : bpt z ∈ ptMap i ⁻¹' t := by rw [eq]; rfl
    refine ⟨t,ht,hz,fun a ha h => ?_⟩
    obtain ⟨b,rfl,_⟩ := s.exists_pt _ _ (h.trans (s.pt_comm (bpt z)))
    have : b ∈ ptMap i ⁻¹' t := ha
    rw [eq] at this
    exact congrArg _ this

variable {X' Y' : Space k} [Good X'] [Good Y']
  {g : X' ⟶ X} {g' : Y' ⟶ Y} {f' : X' ⟶ Y'}

lemma isolated_base (s : IsPullback g f' f g') (x : pt k ⟶ X') :
    IsolatedAt f' x ↔ IsolatedAt f (x ≫ g) := by
  have t := pb.isPullback f' (x ≫ f')
  have h := (isolated_iff t (fiberBpt f' x)).trans (isolated_iff (t.paste_horiz s) _).symm
  simpa only [← Category.assoc, fiberBpt, pb.lift_fst] using h

variable [Orientation k] [FlatBasic k]

lemma mass_push_single (pf : BProper f) (x : pt k ⟶ X) (w : x ≫ f = y)
    (hy : IsOpen ({bpt y} : Set Y.Pt)) (i : Function.Injective (ptMap f)) (a : CH X) :
    massAt (bpt y) (push f a) = massAt (bpt x) a := by
  rw [massAt_push pf hy (fun _ : Unit => x) (Function.injective_of_subsingleton _) ?_]
  · simp
  · ext t; simp [← w, bpt_comp, i.eq_iff, eq_comm]

variable [Good (pt k)]

lemma degree_eq (s : IsPullback i q f y) (α : Op f) (z : pt k ⟶ P)
    (hz : IsOpen ({bpt z} : Set P.Pt)) :
    α.localDegree (z ≫ i) = massAt (bpt z) (α.act s (ptClass k)) := by
  let x := z ≫ i
  have t := pb.isPullback f (x ≫ f)
  have eq : x ≫ f = y := proj s z
  let u := s.lift (pb.fst ..) (pb.snd ..) (t.w.trans (congrArg _ eq))
  have ue : u ≫ i = _ := s.lift_fst _ _ _
  have xi : fiberBpt f x ≫ u = z := s.hom_ext (by
    rw [Category.assoc, ue, fiberBpt, pb.lift_fst]) (Subsingleton.elim ..)
  have hi := (proper_pt y).base s.flip
  have hu := (proper_pt (x ≫ f)).base t.flip
  have pu := BProper.of_comp (ue.symm ▸ hu) hi.rep
  have iu : Function.Injective (ptMap u) := fun _ _ e => sq_inj t (by rw [← ue]; simp [e])
  have := hi.rep.source
  have := hu.rep.source
  have h := α.natural t s (.id _) (by rw [Category.id_comp, eq]) ue
    (Subsingleton.elim ..) (ptClass k)
  rw [push_id] at h
  rw [h, mass_push_single pu _ xi hz iu]; rfl

omit [Orientation k] [FlatBasic k] [Good (pt k)] in
lemma fiber_open {x : pt k ⟶ X} (h : IsolatedAt f x) :
    IsOpen ({bpt (fiberBpt f x)} : Set _) :=
  (isolated_iff (pb.isPullback ..) _).mp (by simp [fiberBpt,h])

lemma degree_base (s : IsPullback g f' f g') (α : Op f) {x : pt k ⟶ X'} (h : IsolatedAt f' x) :
    (α.base s).localDegree x = α.localDegree (x ≫ g) := by
  have a := degree_eq ((pb.isPullback ..).paste_horiz s) α _ (fiber_open h)
  rw [← Category.assoc, show fiberBpt f' x ≫ pb.fst .. = x from pb.lift_fst ..] at a
  rw [a, Op.localDegree, Op.base_act]

/-- When isolated on source, degree is computed by push from the image point. -/
lemma degree_push (α : Op f) (x : pt k ⟶ X) (hx : IsOpen ({bpt x} : Set X.Pt)) :
    massAt (bpt x) (α.eval (push (x ≫ f) (ptClass k))) = α.localDegree x := by
  have t := pb.isPullback f (x ≫ f)
  have p := proper_pt (x ≫ f)
  have i := p.base t.flip
  have := i.rep.source
  rw [Op.eval, Op.natural _ t _ p (Category.comp_id _) (Category.comp_id _) t.w,
    mass_push_single i (fiberBpt f x) (pb.lift_fst ..) hx (sq_inj t)]
  rfl

lemma mass_one (x : pt k ⟶ X) (hx : IsOpen ({bpt x} : Set X.Pt)) :
    massAt (bpt x) (push x (ptClass k)) = 1 := by
  have hit (a) : ptMap x a = bpt x := by rw [eq_basePt a]; rfl
  rw [massAt_push_hit (proper_pt x) hx hit, chDeg, Subsingleton.elim (toPt _) (𝟙 _),
    LinearMap.comp_apply, push_id, ptDeg_ptClass]

lemma degree_open (hf : OpenImm f) (x : pt k ⟶ X) :
    (flatOp f).localDegree x = 1 := by
  have := hf.mono
  have t : IsPullback x (𝟙 _) f (x ≫ f) := .of_vert_isIso_mono ⟨by simp⟩
  let z := 𝟙 (pt k)
  have h : IsOpen ({bpt z} : Set _) := by
    convert! isOpen_univ
    ext a
    simp [eq_basePt]
  rw [← Category.id_comp x, degree_eq t _ _ h, flatOp_act hf.bsmooth.flat, flatOp_id, Op.unit_eval]
  simpa only [z,push_id] using mass_one _ h

end OAI.NumberTheory.Langlands.AG.Mass
