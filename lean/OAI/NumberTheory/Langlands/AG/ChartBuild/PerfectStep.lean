module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.ChartBuild.Atlas
public import OAI.NumberTheory.Langlands.AG.InvSystem.Spreading
import OAI.NumberTheory.Langlands.AG.ChartBuild.Retraction

/-! # Descending a charted point along an affine limit -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.ChartBuild

open Space InvSystem
variable {k : Type} [Field k] {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
  {s : InvSystem k ι} {L : Space k} {π : ∀ i, L ⟶ s.obj i}
  (h : s.IsAffineLimit π)
  (hp : ∀ i, IsPerfect p (s.obj i))

variable {U X : Space k} {f : U ⟶ X}

private lemma chart_fp [Covers k] [ChartedAPI k]
    (hx : Charted X) (hf : PQPChart f) (hs : Function.Surjective (ptMap f)) :
    FinitePresentation f := by
  have := hf.domain.qcSepScheme
  have := (hf.domain.pb hf.domain hx f f).qcSepScheme
  have q := qcqsMap (pb.snd f f)
  have := hx.fpqcSheaf
  have s := Covers.surj hf.etale hs
  exact ⟨hf.etale.smooth.locallyFinitePresentation,
    FpqcLocal.of_surj _ (relFpqc _) s q.qc,
    FpqcLocal.of_surj _ (relFpqc _) s q.qs⟩

private lemma deck_eq {U Z : Space k} (e : U ≅ Z.perfection p)
    {W} [IsPerfect p W] {u v : W ⟶ U}
    (eq : u ≫ e.hom ≫ perfection.proj p Z = v ≫ e.hom ≫ perfection.proj p Z) :
    u = v := by
  rw [←cancel_mono e.hom]
  exact perfection.hom_ext p (by simpa only [Category.assoc])

variable [Covers k] [AffineSpreadLaw]
include h hp

private lemma stage_test (hf : PQPChart f)
    {i} {Y} {g : Y ⟶ s.obj i} (et : Etale g) (fp : FinitePresentation g)
    (u v : Y ⟶ U)
    (eq : pb.fst g (π i) ≫ u ≫ f = pb.fst g (π i) ≫ v ≫ f) :

    ∃ j, ∃ e : i ≤ j, ∀ {W} (a : W ⟶ Y) (b : W ⟶ s.obj j),
      a ≫ g = b ≫ s.map e → a ≫ u ≫ f = a ≫ v ≫ f := by
  obtain ⟨j,q,Z,c,r,d,l,sq,lim,dc,dl,lf⟩ := h.step_lift (h.source fp)
    (pb.isPullback g (π i)) hf.etale.smooth.locallyFinitePresentation
    (pb.fst g (π i) ≫ u) (v ≫ f) (by rwa [Category.assoc])
  obtain ⟨M,qp,⟨e⟩⟩ := hf.domain.exists_model p
  let z := e.hom ≫ perfection.proj p M
  obtain ⟨t,p',S,m,n,sq',equal⟩ := h.step_eq (h.source (fp.base sq)) lim (lfp_qp M)
    (c ≫ u ≫ z) (l ≫ z) rfl (by rw [←Category.assoc,dc,←Category.assoc d,dl,Category.assoc])
  have := hp t
  have := etale_perfect p ((et.base sq).base sq')
  have match' : m ≫ c ≫ u = m ≫ l := deck_eq p e (by simpa only [Category.assoc])
  refine ⟨t,q.trans p',?_⟩
  intro W a b hab
  obtain ⟨k,hk, -⟩ := (sq'.paste_horiz sq).exists_lift a b (by rwa [s.map_trans])
  have same : m ≫ c ≫ u ≫ f = m ≫ c ≫ v ≫ f := by
    rw [←lf, ←Category.assoc m l, ←match']
    simp only [Category.assoc]
  rw [←hk, Category.assoc, Category.assoc, same, Category.assoc, Category.assoc]

private lemma after_chart [FpqcSheaf X] (hf : PQPChart f)
    {i} {Y} {g : Y ⟶ s.obj i} (et : Etale g) (fp : FinitePresentation g)
    (surj : Function.Surjective (ptMap g))
    (u : Y ⟶ U) (x : L ⟶ X)
    {T} {a : T ⟶ Y} {b : T ⟶ L} (sq : IsPullback a b g (π i))
    (eq : a ≫ u ≫ f = b ≫ x) :
    ∃ j, ∃ y : s.obj j ⟶ X, π j ≫ y = x := by
  have test {W} (c : W ⟶ Y) (d : W ⟶ L) (e : c ≫ g = d ≫ π i) :
      c ≫ u ≫ f = d ≫ x := by
    obtain ⟨l,rfl,rfl⟩ := sq.exists_lift c d e
    rw [Category.assoc,eq,Category.assoc]
  let w := pb.fst g g ≫ g
  have base := (pb.isPullback g g).flip
  have ee : pb.fst w (π i) ≫ (pb.fst g g ≫ u) ≫ f =
      pb.fst w (π i) ≫ (pb.snd g g ≫ u) ≫ f := by
    rw [Category.assoc,Category.assoc (pb.snd g g), ←Category.assoc,
      test _ (pb.snd w (π i)) (by rw [Category.assoc]; exact pb.condition ..),
      ←Category.assoc, test _ (pb.snd w (π i)) (by
        rw [Category.assoc, ←pb.condition g g]; exact pb.condition ..)]
  obtain ⟨j,e,H⟩ := stage_test p h hp hf ((et.base base).comp et) ((fp.base base).comp fp) _ _ ee

  let Y' := pb g (s.map e)
  let l : Y' ⟶ Y := pb.fst _ _
  let g' : Y' ⟶ s.obj j := pb.snd _ _
  have sq' : IsPullback l g' g (s.map e) := pb.isPullback ..
  have equal : pb.fst g' g' ≫ l ≫ u ≫ f = pb.snd g' g' ≫ l ≫ u ≫ f := by
    obtain ⟨k,k1,k2⟩ := (pb.isPullback g g).exists_lift (pb.fst g' g' ≫ l) (pb.snd g' g' ≫ l)
      (by rw [Category.assoc,sq'.w,←Category.assoc,pb.condition,
          Category.assoc,←sq'.w,Category.assoc])
    specialize H k (pb.fst g' g' ≫ g') (by rw [←Category.assoc,k1,Category.assoc,sq'.w,
      Category.assoc])
    simpa only [←Category.assoc,k1,k2] using H
  have s : FpqcSurj g' := (Covers.surj et surj).base sq'
  obtain ⟨y,hy⟩ := s.joint.exists_desc (fun _ => l ≫ u ≫ f) (fun _ _ _ x y q =>
    congrArg (·.app ⟨(x, y), q⟩) equal)
  refine ⟨j,y,(s.base (pb.isPullback g' (π j))).joint.hom_ext ?_⟩
  intro _
  rw [←Category.assoc,←pb.condition,Category.assoc,hy (),←Category.assoc]
  exact test _ _ (by rw [Category.assoc,sq'.w,←Category.assoc,pb.condition,Category.assoc,h.comm])

theorem step_charted [ChartedAPI k] [IsPerfect p L] (hx : Charted X)
    (x : L ⟶ X) :
    ∃ j, ∃ y : s.obj j ⟶ X, π j ≫ y = x := by
  have := hx.fpqcSheaf
  have := h.law.qcqs
  obtain ⟨U,f,hf,surj⟩ := hx.atlas
  have big := pb.isPullback f x
  have et := hf.etale.base big
  have := ((chart_fp hx hf surj).base big).qcqsMap.scheme
  have := etale_perfect p et
  obtain ⟨i,Y,a,g,sq,fp,eg,sg⟩ := descend_etale h et (surj_base big surj)
  obtain ⟨Z,_,⟨e⟩⟩ := hf.domain.exists_model p
  obtain ⟨j,q,W,_,_,d,l,u,v,-,el,-⟩ := h.step_lift (h.source fp) sq
    (lfp_qp Z) (pb.fst f x ≫ e.hom ≫ perfection.proj p Z) (toPt _) rfl
  have := hp j
  have := etale_perfect p (eg.base u)
  refine after_chart p h hp hf (eg.base u) (fp.base u) (surj_base u sg)
    (perfection.homLift p l ≫ e.inv) x v ?_
  have e' : d ≫ perfection.homLift p l = pb.fst f x ≫ e.hom :=
    perfection.hom_ext p (by rw [Category.assoc, perfection.homLift_proj, el,Category.assoc])
  rw [Category.assoc,←Category.assoc,e',Category.assoc,Iso.hom_inv_id_assoc,pb.condition]

end OAI.NumberTheory.Langlands.AG.ChartBuild
