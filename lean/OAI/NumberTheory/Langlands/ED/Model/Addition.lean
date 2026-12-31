module

public import OAI.NumberTheory.Langlands.ED.Model.Basic
public import OAI.NumberTheory.Langlands.ED.Model.Group
import OAI.NumberTheory.Langlands.ED.Model.RegularLaw
import OAI.NumberTheory.Langlands.AG.MorphismsClosedPts
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Reduced

/-! # Regularity of the group law -/

namespace OAI.NumberTheory.Langlands.ED.Model

open _root_.CategoryTheory AG Space
open scoped Classical

variable {X : Space K0} {A : CommAlgCat.{0} K0}

lemma liftCoords [Algebra.FiniteType K0 A] [IsReduced A]
    {f : (A ⟶ BaseAlg) → G} (h : HasCoords f) :
    ∃ p : C A, ∀ φ, group (C.map φ p) = f φ := by
  obtain ⟨x, t, y, h⟩ := h
  have hc := coprime_of_rat (fun φ => (h φ).coprime)
  have he : y^2 = branch x t := by
    apply eq_of_rat
    intro φ
    rw [map_pow, (h φ).eqn]
    simp only [branch, map_mul, map_sub]
  obtain ⟨p, hp⟩ := exists_rep hc he
  exact ⟨p, fun φ => by rw [(hp.map φ).eq (h φ), group_realize]⟩

/-- Local regularity at a given closed point. -/
def RegularAt (f : X BaseAlg → G) (p : X BaseAlg) : Prop :=
  ∃ (A : CommAlgCat.{0} K0) (x : X A) (φ : A ⟶ BaseAlg), IsChart x ∧ X.map φ x = p ∧
    HasCoords (fun ψ => f (X.map ψ x))

lemma coords_local (f : X ⟶ C) (x : X A) :
    ZLocal A (fun φ => HasCoords fun ψ => group (f.app (X.map ψ (X.map φ x)))) := by
  apply (rep_local (f.app x)).mono
  rintro B φ ⟨u, t, y, h⟩
  exact ⟨u, t, y, fun ψ => by rw [realize_group, f.naturality, f.naturality]; exact h.map ψ⟩

lemma chartPair [IsScheme X] (f g : X ⟶ C) (p : X BaseAlg) :
    ∃ (A : CommAlgCat.{0} K0) (x : X A) (φ : A ⟶ BaseAlg),
      IsChart x ∧ X.map φ x = p ∧
      HasCoords (fun ψ => group (f.app (X.map ψ x))) ∧
      HasCoords (fun ψ => group (g.app (X.map ψ x))) := by
  obtain ⟨A, x, hx, h⟩ := IsScheme.exists_chart (ratPt p)
  obtain ⟨φ, rfl⟩ := hx.factor_rat p h
  obtain ⟨s, hs, k⟩ := ((coords_local f x).and (coords_local g x) (primeMap φ ⊥)).exists_away
  obtain ⟨ψ, e⟩ := exists_liftAway s φ (isUnit_iff_ne_zero.mpr hs)
  exact ⟨_, _, ψ, hx.away s, by rw [← X.map_comp, e], k⟩

lemma regularTurn [IsScheme X] (f : X ⟶ C) (p : X BaseAlg) :
    RegularAt (fun x => turn (group (f.app x))) p := by
  obtain ⟨A, x, φ, hx, e, h, _⟩ := chartPair f f p
  exact ⟨_, _, _, hx, e, h.turn⟩

lemma regularAdd [IsScheme X] (f g : X ⟶ C) (p : X BaseAlg) :
    RegularAt (fun x => group (f.app x) + group (g.app x)) p := by
  obtain ⟨A, x, φ, hx, rfl, h, k⟩ := chartPair f g p
  obtain ⟨s, hs, add⟩ := h.add k φ
  obtain ⟨ψ, e⟩ := exists_liftAway s φ (isUnit_iff_ne_zero.mpr hs)
  refine ⟨_, _, ψ, hx.away s, by rw [← X.map_comp, e], ?_⟩
  simpa only [X.map_comp] using add (toAway s) (isUnit_toAway _)

variable [Basic]

lemma test (hr : Reduced X) (ht : LocallyFiniteType (toPt X)) : Test X :=
  fun _ _ => Basic.proper.separated.ext_rat hr ht

lemma testOpen (hr : Reduced X) (ht : LocallyFiniteType (toPt X))
    {Y : Space K0} {f : Y ⟶ X} (h : OpenImm f) : Test Y :=
  test (h.reduced hr) ((h.locally _).comp ht)

lemma lift (hr : Reduced X) (ht : LocallyFiniteType (toPt X)) {f : X BaseAlg → G}
    (h : ∀ p, RegularAt f p) : ∃ g : X ⟶ C, ∀ p, group (g.app p) = f p := by
  choose A x φ hx he hc using h
  let i p := ofPoint (x p)
  have hi p : OpenImm (i p) := hx p
  have hj : ZarJoint i := by
    apply ZarJoint.of_open hi
    intro t
    let U := ⋃ p, Set.range (ptMap (i p))
    have hu : IsOpen U := isOpen_iUnion fun p => (hi p).pt.isOpen_range
    apply Set.mem_iUnion.mp
    by_contra hn
    obtain ⟨p, hp⟩ := ht.exists_ratPt hu.isClosed_compl.isLocallyClosed ⟨t, hn⟩
    exact hp (Set.mem_iUnion.mpr ⟨p, ratPt (X := Spec _) (φ p), congrArg ratPt (he p)⟩)
  have exists_p p : ∃ g : Spec (A p) ⟶ C, ∀ y, group (g.app y) = f ((i p).app y) := by
    have := ht.ft_chart_rat (hx p)
    have := (hx p).isReduced hr
    obtain ⟨z, hz⟩ := liftCoords (hc p)
    exact ⟨ofPoint z, hz⟩
  choose g hg using exists_p
  obtain ⟨u, hu⟩ := hj.exists_desc g (by
    intro p q B y z e
    have k : pb.fst (i p) (i q) ≫ g p = pb.snd _ _ ≫ g q :=
      testOpen hr ht (((hi q).pb_fst _).comp (hi p)) _ _ fun v =>
        group.injective ((hg p _).trans ((congrArg f v.property).trans (hg q _).symm))
    exact congrArg (·.app ⟨(y, z), e⟩) k)
  refine ⟨u, fun p => ?_⟩
  erw [← show (i p).app (φ p) = p from he p, ← comp_app, hu, hg]

public lemma lft : LocallyFiniteType (toPt C) :=
  Basic.proper.finiteType.locallyFiniteType

public lemma proper_pair : Proper (toPt (C ×ₛ C)) :=
  (Basic.proper.base (prod.isPullback C C)).comp Basic.proper

public lemma groupReady : GroupReady := by
  have r := reduced.prod reduced
  have t := proper_pair.finiteType.locallyFiniteType
  exact {
    one := test reduced lft
    two := test r t
    three := test (r.prod reduced) ((t.base (prod.isPullback _ C)).comp lft)
    add := lift r t (regularAdd prod.fst prod.snd)
    rot := lift reduced lft (regularTurn (𝟙 C)) }

end OAI.NumberTheory.Langlands.ED.Model
