module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Seed.SeedRoots
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ZSplit.One
import Mathlib.RingTheory.DedekindDomain.Basic

/-! # Dimension of the special fiber -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet

open CategoryTheory NumberTheory.Langlands.AG Space ZSplit StrictLocal Polynomial IsLocalRing

variable {U : Spc} {s t : Sheet U}

private lemma short_chart (s : Sheet U) {k : Type} [Field k]
    {φ : k[X] →+* s.A} (h : φ.IsIntegral)
    {p q r : U.Pt} (l : p ⤳ q) (m : q ⤳ r) (z : r ∈ Set.range (ptMap s.u)) :
    p = q ∨ q = r := by
  have e := s.op.pt
  have y := m.mem_open e.isOpen_range z
  obtain ⟨p,rfl⟩ := l.mem_open e.isOpen_range y
  obtain ⟨q,rfl⟩ := y
  obtain ⟨r,rfl⟩ := z
  let v := ptSpec (aff s.A)
  have w {x y} (h : ptMap s.u x ⤳ ptMap s.u y) : (v x).asIdeal ≤ (v y).asIdeal :=
    (PrimeSpectrum.le_iff_specializes ..).mpr
      ((e.toIsInducing.specializes_iff.mp h).map v.continuous)
  rcases (w l).eq_or_lt with a|a
  · exact .inl (congrArg _ (v.injective (PrimeSpectrum.ext a)))
  · let := φ.toAlgebra
    have := algebraMap_isIntegral_iff.mp h
    have m' : (v q).asIdeal.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under
      (R := k[X]) _ (Ideal.IsPrime.isMaximal inferInstance
        (bot_lt_of_lt (Ideal.IsIntegral.under_lt_under a)).ne')
    exact .inr (congrArg _ (v.injective (PrimeSpectrum.ext
      (m'.eq_of_le (v r).isPrime.ne_top (w m)))))

variable {K : Type} [Field K] [IsAlgClosed K] {p : spec K ⟶ U}
  {R : Type} [CommRing R] [IsLocalRing R] {f : U ⟶ spec R}

public lemma Cover.special_short (e : Cover s t) (D : Special f)
    {x : s.A} {y : t.A} (sx : (s.eval f x).IsIntegral) (ty : (t.eval f y).IsIntegral) :
    Short D.space.Pt := by
  intro _ _ r l m
  exact (Cover.points (Cover.special D e) r).elim
    (short_chart _ (s.reval_integral f sx) l m)
    (short_chart _ (t.reval_integral f ty) l m)

variable [Concrete] [AffineLimitLaw]

private lemma Cover.local (e : Cover s t) (a : HasRoots s.A) (b : HasRoots t.A) : ZSplit U :=
  ZSplit.cover fun p => (e.points p).elim
    (fun z => ⟨_,_,s.op,z,ZSplit.affine (fun P _ => of_hasRoots (a.loc P.primeCompl))⟩)
    (fun z => ⟨_,_,t.op,z,ZSplit.affine (fun P _ => of_hasRoots (b.loc P.primeCompl))⟩)

public lemma Cover.zSplit (e : Cover s t) (h : Seed p) : ZSplit U :=
  Cover.local e (h.roots s) (h.roots t)

public lemma Cover.special_zSplit (e : Cover s t) (D : Special f) (h : Seed p) : ZSplit D.space :=
  Cover.local (Cover.special D e) (h.residue_roots _ _) (h.residue_roots _ _)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet
