module

public import OAI.NumberTheory.Langlands.AG.Probing.Resolve
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.UniversalRadicial
public import OAI.NumberTheory.Langlands.AG.MorphismsRed
public import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.ProperDescent

/-!
# Finitely many probes suffice on an exceptional locus
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [Field k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}

namespace Probing

open Langlands

variable (a b : Z ⟶ X)

def agreeSet (f : X ⟶ Y) : TopologicalSpace.Closeds Z.Pt :=
  ⟨closure {p | ∃ (A : CommAlgCat.{0} k) (z : Z A) (q : PrimeSpectrum A),
    point z q = p ∧ f.app (a.app z) = f.app (b.app z)}, isClosed_closure⟩

lemma agree_comp (f : X ⟶ Y) (g : Y ⟶ U) :
    agreeSet a b f ≤ agreeSet a b (f ≫ g) :=
  closure_mono (by
    rintro _ ⟨A,z,q,rfl,e⟩
    exact ⟨A,z,q,rfl,congrArg g.app e⟩)

lemma mem_agree (f : X ⟶ Y) (z : Z A) (e : f.app (a.app z) = f.app (b.app z))
    (q : PrimeSpectrum A) : point z q ∈ agreeSet a b f :=
  subset_closure ⟨A,z,q,rfl,e⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma agree_app (f : X ⟶ Y) (s : Separated (toPt Y))
    (z : Z A) (ha : IsField A)
    (m : ∀ q, point z q ∈ agreeSet a b f) :
    f.app (a.app z) = f.app (b.app z) := by
  let d := Space.diagonal (toPt Y)
  let g := pb.lift (a ≫ f) (b ≫ f) (show _ ≫ toPt Y = _ ≫ toPt Y by subsingleton)
  have hd : ClosedImm d := s.diagonal
  have sub : (agreeSet a b f : Set _) ⊆ ptMap g ⁻¹' range (ptMap d) := by
    refine closure_minimal ?_ (hd.universallyClosed.isClosed_range.preimage (continuous_ptMap _))
    rintro _ ⟨A,x,q,rfl,e⟩
    refine ⟨point (f.app (a.app x)) q, ?_⟩
    rw [ptMap_point,ptMap_point]
    exact congrArg (point · q) (Subtype.ext (Prod.ext rfl e))
  have := ha.isDomain
  have r : Reduced (Spec A) := by
    intro B x
    apply (mem_red _).mpr
    exact FLocal.of_forall (fun f => ⟨A,inferInstance,𝟙 A,fun _ => trivial,x ≫ f,by simp⟩)
  obtain ⟨j,eq⟩ := hd.exists_lift r (ofPoint z ≫ g) (by
    rintro _ ⟨p,rfl⟩
    rw [ptMap_comp]
    apply @sub (ptMap (ofPoint z) p)
    rw [ptMap_ofPoint]
    apply m)
  have e := congrArg (fun h => Hom.app h (𝟙 A)) eq
  change d.app _ = g.app (Z.map (𝟙 A) z) at e
  rw [Z.map_id] at e
  exact (congrArg (pb.fst ..).app e).symm.trans (congrArg (pb.snd ..).app e)

variable [ChartDimAPI k]
open TopologicalSpace

lemma final_probe (f : X ⟶ U) (q : PerfectQP U) [NoetherianSpace Z.Pt] :
    ∃ (Y : Space k) (i : X ⟶ Y) (p : Y ⟶ U), i ≫ p = f ∧ PerfectQP Y ∧
      ∀ (T : Space k), PerfectQP T → ∀ g : X ⟶ T, agreeSet a b i ≤ agreeSet a b g := by
  let S : Set (TopologicalSpace.Closeds Z.Pt) :=
    {c | ∃ (Y : Space k) (i : X ⟶ Y) (p : Y ⟶ U), i ≫ p = f ∧ PerfectQP Y ∧ c = agreeSet a b i}
  obtain ⟨_,⟨Y,i,p,e,w,rfl⟩,m⟩ := wellFounded_lt.has_min S
    ⟨_,_,f,𝟙 _,Category.comp_id _,q,rfl⟩
  refine ⟨Y,i,p,e,w,fun T h g => ?_⟩
  let j := prod.lift i g
  have l : agreeSet a b j ≤ agreeSet a b i := agree_comp a b j prod.fst
  have v : agreeSet a b i ≤ agreeSet a b j := by
    by_contra d
    exact m _ ⟨_,j,prod.fst ≫ p,e,w.prod h,rfl⟩ (lt_of_le_not_ge l d)
  exact v.trans (agree_comp a b j prod.snd)

variable (l : ℕ) [Fact l.Prime] [CharP k l] [PerfectRing k l]
variable [AmpleAPI] [EmbeddingAPI] [ExtensionAPI]

lemma finite_sense (f : X ⟶ U) (q : PerfectQP U) [NoetherianSpace Z.Pt]
    [IsPerfect l X] (L : QC.Line X) (amp : Ample L) (uc : UniversallyClosed f)
    (catcher : ∀ ⦃A : CommAlgCat.{0} k⦄, IsField A → ∀ x y : X A, f.app x = f.app y → x ≠ y →
      ∃ z, a.app z = x ∧ b.app z = y) : PerfectQP X := by
  obtain ⟨Y,i,p,e,w,v⟩ := final_probe a b f q
  have mono : FieldMono i := by
    intro A ha x y d
    by_contra n
    obtain ⟨z,rfl,rfl⟩ := catcher ha x y (by rw [← e]; exact congrArg p.app d) n
    refine n (Agree.eq ?_ ha L amp)
    intro ι _ g
    let P := ProjSpace (pt k) ι
    have qp : QP P := by
      apply ProjMap.qp
      rw [show toPt P = 𝟙 P ≫ ProjSpace.π (pt k) ι by subsingleton]
      exact ProjMap.of_closedImm (ClosedImm.of_isIso _)
    have pg := qp.perfection l
    have := pg.qcSepScheme
    let g' := perfection.homLift l g
    have eq := agree_app a b g' (QcSepScheme.sep _) z ha
      (fun r => v _ pg g' (mem_agree a b i z d r))
    rw [← perfection.homLift_proj l g]
    exact congrArg (perfection.proj l P).app eq
  have := w.qcSepScheme
  have := amp.qcSepScheme
  have := w.charted.isPerfect l
  have sp : Separated p := (show Separated (p ≫ toPt _) from QcSepScheme.sep _).of_comp
  have uc' := UniversallyClosed.of_comp (e.symm ▸ uc : UniversallyClosed (i ≫ p)) sp
  have cl := uc'.closedImm l (representable i) mono
  have r : Reduced X := (PerfectLocal.perfectPresentation l X).reduced
  obtain ⟨u,-,_⟩ := cl.redIso r _ rfl
  exact PerfectQP.of_iso (asIso u).symm (w.red uc'.isClosed_range.isLocallyClosed)


/-- Projective over a charted base; exceptional locus accounted for
by a charted space. No prior finite-type hypothesis on X. -/
theorem charted (f : X ⟶ Y) (q : Charted Y)
    [IsPerfect l X] (L : QC.Line X) (amp : RelAmple f L) (uc : UniversallyClosed f)
    (a : Z ⟶ X) (w : Charted Z)
    (catcher : ∀ ⦃A : CommAlgCat.{0} k⦄, IsField A → ∀ x y : X A,
      f.app x = f.app y → x ≠ y → ∃ z, a.app z = x) : Charted X := by
  have := q.fpqcSheaf
  refine PQPRep.charted (f := f) ?_ q amp.separated amp.representable.relFpqc.dom
  intro U V i g b sq v
  have := q.isPerfect l
  have := v.charted.isPerfect l
  have := sq.isPerfect l
  let T := pb (a ≫ f) b
  obtain ⟨c,e,h⟩ := sq.exists_lift (pb.fst (a ≫ f) b ≫ a) (pb.snd _ _)
    (by rw [Category.assoc]; exact (pb.isPullback _ _).w)
  have t : Charted T := w.pullback v.charted q (pb.isPullback _ _)
  have := (t.prod t).noetherian
  obtain ⟨_,d⟩ := v.exists_ample
  obtain ⟨_,k⟩ := ((amp.base sq).eventually_ample d).exists
  refine finite_sense (prod.fst ≫ c) (prod.snd ≫ c) l g v _ k (uc.base sq) ?_
  intro A ha
  have claim (x y : U A) (d : g.app x = g.app y) (n : x ≠ y) :
      ∃ z, c.app z = x := by
    obtain ⟨z,m⟩ := catcher ha (i.app x) (i.app y)
      (by rw [sq.w_app,d,sq.w_app]) (fun r => n (sq.app_ext r d))
    let p : T A := ⟨⟨z,g.app x⟩, (congrArg f.app m).trans (sq.w_app x)⟩
    exact ⟨p,sq.app_ext ((congrArg (fun q => Hom.app q p) e).trans m)
      (congrArg (fun q => Hom.app q p) h)⟩
  intro x y d n
  obtain ⟨z,p⟩ := claim x y d n
  obtain ⟨u,r⟩ := claim y x d.symm n.symm
  exact ⟨(z,u),p,r⟩

end Probing
end OAI.NumberTheory.Langlands.AG
