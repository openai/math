module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SpecialMu
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sky.SkyCut
public import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet.SpecialDimension
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Connected
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Basis
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.StrictPoint

/-! # Through a seeded normalization -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space Site IsLocalRing

variable [Concrete] {R : Type} [CommRing R] [IsLocalRing R] [StrictLocal R]
  {X : Spc} {n : ℕ}

private lemma basis [NeZero n] (m : IsUnit (n : R)) : Nonempty (Mu.Basis (spec R) n) := by
  let K := AlgebraicClosure (ResidueField R)
  let a := (algebraMap (ResidueField R) K).comp (residue R)
  let p : etale.Pt (spec R) := ⟨.of K,sp a⟩
  have u : InvertibleOn (spec R) n := InvertibleOn.spec_iff.mpr m
  have s : p.Split := StrictLocal.split_point a
  obtain ⟨_,f,o,⟨b⟩,q,e⟩ := Mu.near_basis p (u p)
  rw [← e] at s
  obtain ⟨g,-⟩ := s ⟨_,_,o,q.x,rfl⟩
  exact ⟨b.pull g⟩

omit [Concrete] in
private lemma scale [NeZero n] (b : Mu.Basis X n) (z : Subsingleton ((Mu X n).H 1)) :
    Subsingleton ((Sh.const etale X (Ab.ul (ZMod n))).H 1) := by
  let d : Ab.ul (ZMod n) ≃+ ZMod n := AddEquiv.ulift
  let e : (Sh.const etale X (Ab.ul (ZMod n))).Hom (Mu X n) :=
    Sh.fromConst (fun p => (b.scale p).comp d.toAddMonoidHom)
      (fun x => b.mem_scale (d x))
  have iso : e.Bijective := fun p => (b.scale_bijective p).comp d.bijective
  exact (iso.H _).1.subsingleton

omit [Concrete] [StrictLocal R] in
private lemma closed_special {f : X ⟶ spec R} (closed : IsClosed (Set.range (ptMap f)))
    (x : X.Pt) (D : Special f) :
    Nonempty D.space.Pt := by
  let z := (ptSpec (aff (ResidueField R))).symm (closedPoint _)
  have m : ptMap (sp (residue R)) z ∈ Set.range (ptMap f) := by
    have s : ptMap f x ⤳ ptMap (sp (residue R)) z := by
      apply (ptSpec (aff R)).isInducing.specializes_iff.mp
      rw [sp_eq_ofRingMap,ptSpec_ptMap]
      unfold z
      rw [Homeomorph.apply_symm_apply]
      change _ ⤳ PrimeSpectrum.comap (residue R) _
      rw [comap_closedPoint]
      exact specializes_closedPoint _
    exact s.mem_closed closed ⟨_,rfl⟩
  obtain ⟨y,ey⟩ := m
  obtain ⟨u,-⟩ := D.sq.exists_pt y z ey
  exact ⟨u⟩

public theorem Seed.test [IntegralBC] [AffineSpreadLaw] [LaurentGluing] [RootTest]
    [Fact n.Prime]
    {f : X ⟶ spec R}
    (p : etale.Pt X) (h : Seed (K := p.F) p.x)
    (qc : QcqsMap f) (closed : IsClosed (Set.range (ptMap f)))
    {s t : Sheet X} {x : s.A} {y : t.A} (b : Sheet.Biar s t x y)
    (sx : (s.eval f x).IsIntegral) (ty : (t.eval f y).IsIntegral)
    (m : IsUnit (n : R)) (A : Sh etale X) (k : A.Killed n) (a : A.Away f) :
    ∃ B : Sh etale X, B.Killed n ∧ B.Away f ∧ (∀ i, Subsingleton (B.H i)) ∧
      ∃ j : A.Hom B, Function.Injective (j.pt p) := by
  have : QcqsScheme (spec R) := IsAffine.qcqs (.spec _)
  have : QcqsScheme (spec (ResidueField R)) := IsAffine.qcqs (.spec _)
  have := qc.scheme
  let D : Special f := ⟨_,_,_,pb.isPullback ..⟩
  have gen : IsGenericPoint p.loc Set.univ := by
    obtain ⟨z⟩ := (probe_point p.probe).1
    rw [p.loc_eq z]
    exact h.generic _
  have := (qc.base D.sq).scheme
  have z := Sheet.Cover.zSplit b.cover h
  refine (z.sky p gen).test p D.sq ?_ ?_ A k a
  · have : PreconnectedSpace X.Pt := ⟨gen.isIrreducible.2.isPreconnected⟩
    have := closed_special closed p.loc D
    obtain ⟨_,_,_,_,fit⟩ := b.fitting_special D h sx ty n m
    have := Sheet.Cover.preconnected (Sheet.Cover.special D b.cover) fit
    have : ConnectedSpace D.space.Pt := ⟨inferInstance⟩
    exact fun _ => Sh.const_pullH_zero D.i
  · rintro (_|i)
    · obtain ⟨c⟩ := basis m
      exact scale (c.pull (D.i ≫ f)) (b.special_mu D h sx ty m)
    · have := pt_spectral D.space
      exact (Sheet.Cover.special_zSplit b.cover D h).high
        (Sheet.Cover.special_short b.cover D sx ty) _ i

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
