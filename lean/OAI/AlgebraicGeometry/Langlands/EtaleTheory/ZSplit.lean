module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sky
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.StrictNeighborhood
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomSplit

import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-! # Local Zariski splitting of étale charts -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

open _root_.CategoryTheory Site AG Space

variable {X Y : Spc}

def ZSplit (X : Spc) : Prop :=
  ∀ (p : etale.Pt X) (N : etale.Nhd p.x), ∃ N' : etale.Nhd p.x,
    Nonempty (N ⟶ N') ∧ OpenImm N'.u

variable [Concrete]

omit [Concrete] in
lemma ZSplit.sky (h : ZSplit X) (p : etale.Pt X) (gen : IsGenericPoint p.loc Set.univ) :
    Sky etale p.x := by
  intro q N
  obtain ⟨M,g,m⟩ := h q N
  refine ⟨M,g,(m.pb_fst _).isIso (fun t => ?_)⟩
  change t ∈ Set.range (ptMap (pb.fst ..))
  rw [(pb.isPullback p.x M.u).range_ptMap, Set.mem_preimage, ← p.loc_eq]
  let r : etale.Pt M.U := ⟨_,M.t⟩
  exact (gen.specializes (y := ptMap M.u r.loc) trivial).mem_open m.isOpenMap.isOpen_range ⟨_,rfl⟩

lemma ZSplit.openImm (h : ZSplit X) {f : Y ⟶ X} (hf : OpenImm f) : ZSplit Y := by
  intro p N
  obtain ⟨M,⟨g⟩,m⟩ := h ⟨_,p.x ≫ f⟩
    ⟨_,_,etale.comp N.chart (Spatial.chart hf),N.t,by rw [← Category.assoc,N.w]⟩
  let a : M.U ⟶ N.U := g.map
  have at_eq : M.t ≫ a = N.t := g.under
  have := hf.mono
  have ha : OpenImm (a ≫ N.u) := .of_comp (g := f) (by
    rw [Category.assoc, show a ≫ N.u ≫ f = M.u from g.over]; exact m)
  exact ⟨⟨_,_,Spatial.chart ha,M.t,by rw [← Category.assoc,at_eq,N.w]⟩,⟨⟨a,rfl,at_eq⟩⟩,ha⟩

lemma ZSplit.cover
    (h : ∀ x : X.Pt, ∃ (Y : Spc) (f : Y ⟶ X), OpenImm f ∧
      x ∈ Set.range (ptMap f) ∧ ZSplit Y) : ZSplit X := by
  intro p N
  obtain ⟨Y,f,hf,r,s⟩ := h p.loc
  obtain ⟨q,rfl⟩ := etale.map_lift (Spatial.chart hf) p r
  let t : etale.space q.probe ⟶ N.U := N.t
  have w : t ≫ N.u = q.x ≫ f := N.w
  let V : etale.Nhd q.x :=
    ⟨_,_,etale.snd f N.chart, pb.lift t q.x w, pb.lift_snd ..⟩
  obtain ⟨M,⟨g⟩,m⟩ := s q V
  let a : M.U ⟶ pb N.u f := g.map
  let e : a ≫ pb.snd _ _ = M.u := g.over
  let b : M.t ≫ a = pb.lift t q.x w := g.under
  let l := m.comp hf
  have c : M.t ≫ M.u ≫ f = q.x ≫ f := by rw [← Category.assoc,M.w]
  have d : M.t ≫ a ≫ pb.fst _ _ = t := by rw [← Category.assoc,b,pb.lift_fst]
  refine ⟨⟨_,_,Spatial.chart l,M.t,c⟩,⟨⟨a ≫ pb.fst _ _, ?_,d⟩⟩,l⟩
  change (a ≫ pb.fst _ _) ≫ N.u = M.u ≫ f
  rw [Category.assoc,pb.condition,← Category.assoc,e]

lemma ZSplit.affine [AffineLimitLaw]
    {R : Type} [CommRing R]
    (h : ∀ (P : Ideal R) [P.IsPrime], StrictLocal (Localization.AtPrime P)) :
    ZSplit (spec R) := by
  intro p N
  let z := ringOfSpec (S := (show GeoFld from p.probe)) p.x
  have := RingHom.ker_isPrime z
  have := h (RingHom.ker z)
  obtain ⟨i,g,x,e,w⟩ := StrictLocal.through_open z (Spatial.et N.chart) N.t
    (N.w.trans (sp_ringOfSpec _).symm)
  let m := Localize.openImm i
  let y : etale.space p.probe ⟶ _ := x
  have d : y ≫ g = N.t := w
  exact ⟨⟨_, _, Spatial.chart m, y, by rw [← e,← Category.assoc,d,N.w]⟩,
    ⟨⟨g,e,w⟩⟩,m⟩

omit [Concrete] in
lemma Sh.pullH_zero_comp {S : Site} (A : Sh S X) (i) (x) (f : Y ⟶ X)
    (e : A.pullH f i x = 0) {Z : Spc} {v : Z ⟶ X} (g : Z ⟶ Y) (w : g ≫ f = v) :
    A.pullH v i x = 0 := by
  subst v
  rw [← A.pullH_pullH,e,map_zero]
  rfl

lemma ZSplit.local_zero (h : ZSplit X) (A : Sh etale X) (i) (x : A.H (i+1)) (p : X.Pt) :
    ∃ (Y : Spc) (f : Y ⟶ X), OpenImm f ∧ p ∈ Set.range (ptMap f) ∧ A.pullH f _ x = 0 := by
  obtain ⟨p,rfl⟩ := etale.loc_surjective X p
  obtain ⟨N,e⟩ := A.local_zero p i x
  obtain ⟨M,⟨g⟩,m⟩ := h p N
  refine ⟨_,_,m,?_,A.pullH_zero_comp _ x N.u e g.map g.over⟩
  obtain ⟨t⟩ := (probe_point p.probe).1
  exact ⟨ptMap M.t t, by rw [← ptMap_comp,M.w]; exact (p.loc_eq t).symm⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
