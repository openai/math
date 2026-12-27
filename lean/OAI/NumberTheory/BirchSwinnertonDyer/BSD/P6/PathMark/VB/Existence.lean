module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Locus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ample

/-! # Existence of projectivization -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common CategoryTheory AlgebraicGeometry
namespace BSD.P6.PathMark.VB

variable {X Y T : QP ℚ} {E F G : VB X}

open QP

/-- Recognize points by their quotient. We use only this special form:
if a competing quotient has the very same output bundle and agrees at a
point, then its classifying map must agree at that point. -/
def Recognizes (F : VB X) (π : Y ⟶ X) {L : VB Y} (p : F.pull π ⟶ L) : Prop :=
  ∀ {T : QP ℚ} (t v : T ⟶ Y) (q : F.pull (t ≫ π) ⟶ L.pull t),
    Shows F π p (t ≫ π) q v → ∀ x, q.atPt x = (p.pull t).atPt x →
      v.hom.allApp x = t.hom.allApp x

variable {I : Type} [Finite I]

theorem move_free {u v : Y ⟶ X} (h : u = v) :
    (free X I).move h = 𝟙 (free Y I) := by cases h; rfl

theorem PsShows.agree {v t : T ⟶ ps ℚ I}
    {q : free T I ⟶ (psHyper I).pull t}
    (h : PsShows q v) {x} (hx : q.atPt x = ((psQuot I).pull t).atPt x) :
    v.hom.app x.r x.pt = t.hom.app x.r x.pt := by
  symm
  refine PS.Point.Rep.unique ?_ (PS.Point.rep_coord _)
  refine ⟨evalIso h.iso x, fun i => ?_⟩
  rw [← ps_coord t x, ← h.coord x,comp_value,comp_value,hx]
  rfl

theorem recognizes_external {H : VB Y} (p : free Y I ⟶ H)
    (h : ∀ {T : QP ℚ} (t v : T ⟶ Y) (q : free T I ⟶ H.pull t),
      Carries q (𝟙 _) (p.pull v) → ∀ x, q.atPt x = (p.pull t).atPt x →
      v.hom.app x.r x.pt = t.hom.app x.r x.pt) (X : QP ℚ) :
    Recognizes (free X I) (prodFst X Y) (p.pull (prodSnd _ _)) := by
  rintro T t v q ⟨e,k⟩ x hx
  rw [move_free] at k
  have g : v.hom.app x.r x.pt = t.hom.app x.r x.pt :=
    Prod.ext (congrArg (fun u => u.hom.app x.r x.pt) e.symm)
      (h (t ≫ prodSnd _ _) (v ≫ prodSnd _ _) q k x hx)
  exact congrArg (Sch.All.mk x.r) g

theorem recognizes_prod (X : QP ℚ) (I : Type) [Finite I] :
    Recognizes (free X I) (prodFst X (ps ℚ I)) ((psQuot I).pull (prodSnd _ _)) := by
  exact recognizes_external (psQuot I) (fun _ _ _ h _ => PsShows.agree h) X

/-! ### The closed locus of factoring quotients -/

variable {π : Y ⟶ X} {L : VB Y} {p : F.pull π ⟶ L}

namespace Surj

def factors (f : F ⟶ E) (π : Y ⟶ X) {L : VB Y} (p : F.pull π ⟶ L) :
    Set Y.space.All :=
  {x | ∀ v, (f.pull π).atPt x v = 0 → p.atPt x v = 0}

variable {f : F ⟶ E} (s : Surj f) (P : Classifies F π p)

include s in
theorem closed_factors : IsClosed (factors f π p) := by
  let h := s.pull π
  convert (h.inc ≫ p).isOpen_ne.isClosed_compl using 1
  ext x
  simp only [factors,_root_.Set.mem_ofPred_eq,Set.mem_compl_iff,not_not,ne_eq]
  constructor
  · exact fun k => LinearMap.ext fun v => k v.val v.prop
  · exact fun k v hv => DFunLike.congr_fun k ⟨v,hv⟩

/-- Every classifying lift from a factoring quotient lands in the locus. -/
theorem lands {u : T ⟶ X} {M : VB T} {q : E.pull u ⟶ M} {v}
    (h : Shows F π p u (f.pull u ≫ q) v) (x) :
    v.hom.allApp x ∈ factors f π p := by
  obtain ⟨rfl,k⟩ := h
  intro a ha
  apply (k.test x a).mp
  change q.atPt x ((f.pull π).atPt (v.hom.allApp x) a) = 0
  rw [ha,map_zero]

include s P in
/-- Through a point in the locus, find an open on which we can
replace the universal quotient by one factoring through E.
Choose a local splitting, then shrink to retain surjectivity. -/
theorem replace_at {x} (hx : x ∈ factors f π p) :
    ∃ (W : QP ℚ) (t : W ⟶ Y)
      (q : E.pull (t ≫ π) ⟶ L.pull t),
      IsOpenImmersion t.hom.scheme.left ∧ x ∈ Set.range t.hom.allApp ∧
      Surj (f.pull _ ≫ q) ∧
      ∀ w, t.hom.allApp w ∈ factors f π p →
        (f.pull _ ≫ q).atPt w = (p.pull t).atPt w := by
  obtain ⟨c,hc⟩ := Y.space.exists_affChart_contains x.pt
  let u := Y.chartι c
  obtain ⟨y,rfl⟩ := chart_hit (x := x) hc
  obtain ⟨a,ha⟩ := (s.pull (u ≫ π)).section_exists
  let b := f.pull (u ≫ π)
  let g := b ≫ a ≫ p.pull u
  have agrees (z) (hz : u.hom.allApp z ∈ factors f π p) :
      g.atPt z = (p.pull u).atPt z := by
    ext v
    change (p.pull u).atPt z (a.atPt z (b.atPt z v)) = _
    apply sub_eq_zero.mp
    refine (map_sub ((p.pull u).atPt z) _ _).symm.trans ?_
    apply hz
    change b.atPt z (a.atPt z (b.atPt z v) - v) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun t => t.atPt z (b.atPt z v)) ha
  obtain ⟨A,k⟩ := Aperture.exists_open g.isOpen_ne
  have hy : y ∈ A.range := by
    rw [k]
    apply (surject_ne (P.line.pull u) g y).mp
    rw [agrees y hx]
    exact P.surj.pull u y
  refine ⟨_, A.ι ≫ u, (a ≫ p.pull u).pull A.ι, ?_, ?_, ?_,
    fun w hw => agrees _ hw⟩
  · rw [comp_hom,Sch.scheme_comp,Over.comp_left]; infer_instance
  · obtain ⟨w,rfl⟩ := hy
    exact ⟨w,rfl⟩
  · intro w
    have : _ ∈ A.range := ⟨w,rfl⟩
    rw [k] at this
    exact (surject_ne (P.line.pull u) g _).mpr this

include s P in
theorem retracts (R : Recognizes F π p) : Retracts (factors f π p) := by
  intro x hx
  obtain ⟨W,t,q,o,h,g,k⟩ := s.replace_at P hx
  obtain ⟨v,hv⟩ := P.lift _ _ (P.line.pull t) g
  exact ⟨W,t,v,o,h,lands hv,fun w hw => R t v _ hv w (k w hw)⟩

/-! ### Universal property on the closed locus -/

include s in
theorem corresponds {M N : VB T} {u v : T ⟶ X} (w : u = v)
    (q : E.pull u ⟶ M) (r : E.pull v ⟶ N) :
    Carries (f.pull _ ≫ q) (F.move w) (f.pull _ ≫ r) ↔
      Carries q (E.move w) r := by
  subst v
  have := (s.pull u).epi
  simp only [Carries,move_id,Category.id_comp,Category.assoc,cancel_epi]

variable (i : T ⟶ Y) [IsClosedImmersion i.hom.scheme.left] [Mono i]

include s P in
theorem of_realization (k : Set.range i.hom.allApp = factors f π p) :
    Nonempty (Proj E) := by
  obtain ⟨r,hr⟩ := (s.pull (i ≫ π)).desc (p.pull i)
    (fun x => k.subset ⟨x,rfl⟩)
  have hr' {S} (v : S ⟶ T) :
      f.pull (v ≫ i ≫ π) ≫ r.pull v = p.pull (v ≫ i) :=
    congrArg (Hom.pull · v) hr
  refine ⟨T,i ≫ π,_,r,P.line.pull i,
    Surj.of_comp (f.pull _) (by rw [hr]; exact P.surj.pull i),?_,?_⟩
  · intro S M u q l a
    obtain ⟨t,h⟩ := P.lift u (f.pull _ ≫ q) l ((s.pull u).comp a)
    obtain ⟨v,rfl⟩ := lift_range_test i t fun x => k.symm.subset (lands h x)
    obtain ⟨w,c⟩ := h
    refine ⟨v,w,(s.corresponds _ _ _).mp ?_⟩
    rw [hr']; exact c
  · intro S t t' w h
    have c := (s.corresponds w _ _).mpr h
    rw [hr',hr'] at c
    exact (cancel_mono i).mp (P.ext w c)

include s P in
theorem of_quotient (R : Recognizes F π p) : Nonempty (Proj E) := by
  obtain ⟨T,i,_,_,k⟩ := realize_retracts s.closed_factors (s.retracts P R)
  exact s.of_realization P i k
end Surj

theorem proj_exists_impl (E : VB X) : Nonempty (Proj E) :=
  reduce_generated E fun {_ I _ _} s =>
    s.of_quotient (classifies_prod X I) (recognizes_prod X I)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB
