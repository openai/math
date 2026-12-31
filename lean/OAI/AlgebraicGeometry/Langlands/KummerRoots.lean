module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSh
import OAI.NumberTheory.Langlands.AG.Smooth
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Algebra.Ring.GeomSum

/-! # Local lifting and uniqueness of roots -/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm

open CategoryTheory NumberTheory.Langlands.AG Space

variable {X Y : Spc} {n : ℕ} {K : Type} [Field K]

open Polynomial in
private lemma ringChart {R : Type} [CommRing R] (a : R) (k : R →+* K)
    (hn : (n : K) ≠ 0) (y : K) (hy : y ≠ 0) (he : y^n = k a) :
    ∃ (S : Type) (_ : CommRing S) (g : R →+* S) (h : S →+* K)
      (b : S), g.Etale ∧ IsUnit (n : S) ∧ IsUnit b ∧
        b^n = g a ∧ h.comp g = k ∧ h b = y := by
  have hne : n ≠ 0 := by rintro rfl; simp at hn
  let f := Polynomial.X^n - C a
  let P : StandardEtalePair R := {
    f := f
    monic_f := monic_X_pow_sub_C a hne
    g := derivative f * Polynomial.X
    cond := ⟨Polynomial.X,0,1,by simp⟩ }
  have hp {S : Type} [CommRing S] [Algebra R S] (b : S) :
      P.HasMap b ↔ b^n = algebraMap R S a ∧
        IsUnit (↑n * b^(n-1) * b) := by
    simp [P,f,StandardEtalePair.HasMap,sub_eq_zero,derivative_X_pow]
  let := k.toAlgebra
  have hy' : P.HasMap y := (hp y).mpr
    ⟨he,(hn.isUnit.mul (hy.isUnit.pow _)).mul hy.isUnit⟩
  obtain ⟨hb,hu⟩ := (hp P.X).mp P.hasMap_X
  rw [IsUnit.mul_iff,IsUnit.mul_iff] at hu
  exact ⟨_, inferInstance, algebraMap R P.Ring, (P.lift y hy').toRingHom, P.X,
    RingHom.etale_algebraMap.mpr inferInstance, hu.1.1, hu.2, hb,
    RingHom.ext fun r => (P.lift y hy').commutes r, P.lift_X y hy'⟩

lemma rootChart (x : spec K ⟶ X) (r : Func X)
    (hn : (n : K) ≠ 0) (y : K) (hy : y ≠ 0) (he : y^n = Func.test x r) :
    ∃ (V : Spc) (f : V ⟶ X) (t : spec K ⟶ V) (s : Section V),
      etale.Chart f ∧ InvertibleOn V n ∧ t ≫ f = x ∧
        s.toMul.val^n = Func.pull f r ∧ (test t s).toMul.val = y := by
  obtain ⟨R,_,i,a,hra⟩ :
      ∃ (R : Type) (_ : CommRing R) (i : X ⟶ spec R) (a : R),
        Func.base i a = r := by
    let g := Polynomial.eval₂RingHom (Int.castRingHom (Func X)) r
    refine ⟨Polynomial ℤ,inferInstance,Func.toSpec g,Polynomial.X,?_⟩
    rw [Func.base_toSpec]
    exact Polynomial.eval₂_X _ _
  subst r
  obtain ⟨S,_,g,h,b,hg,hn,hb,be,gh,e⟩ :=
    ringChart a (ringOfSpec (x ≫ i)) hn y hy he
  let f := pb.fst i (sp g)
  let j := pb.snd i (sp g)
  let t : spec K ⟶ pb i (sp g) :=
    pb.lift x (sp h) (by rw [← sp_comp,gh,sp_ringOfSpec])
  refine ⟨_,f,t,ofBase j (.ofMul hb.unit),etale.fst _ (etChart (locally_spec.mpr hg)),
    InvertibleOn.over j hn,rfl,?_,e⟩
  change Func.base j b ^ n = _
  rw [← map_pow,be, Func.pull_base,
    show f ≫ i = j ≫ sp g from pb.condition ..]
  rfl

lemma near_unit (p : etale.Pt X) (r : Func X) (h : Func.geo p r ≠ 0) :
    p.Near (fun f => IsUnit (Func.pull f r)) := by
  obtain ⟨V,f,t,s,hf,_,e,hs,_⟩ :=
    rootChart p.x r (n := 1) (by simp) _ h (pow_one _)
  rw [pow_one] at hs
  cases p
  exact ⟨V,f,hf,(congrArg IsUnit hs).mp s.toMul.isUnit,⟨_,t⟩,congrArg _ e⟩

private def indicator (n : ℕ) (r : Func X) : Func X :=
  ∑ i ∈ Finset.range n, r^i

private lemma indicator_geo (p : etale.Pt X) (hn : (n : p.F) ≠ 0)
    {r : Section X} (h : geo p r = 0) :
    Func.geo p (indicator n r.toMul.val) ≠ 0 := by
  have H : Func.geo p r.toMul.val = 1 := congrArg (fun z => z.toMul.val) h
  simpa [indicator,map_sum,H] using hn

private lemma indicator_zero {r : Section X} (hr : n • r = 0)
    (f : Y ⟶ X) (h : IsUnit (Func.pull f (indicator n r.toMul.val))) :
    res f r = 0 := by
  have hr' : r.toMul.val^n = 1 := congrArg (fun z => z.toMul.val) hr
  have h' : Func.pull f (r.toMul.val - 1) = 0 := h.mul_left_cancel (by
    rw [mul_zero,← map_mul,indicator,geom_sum_mul,hr',sub_self,map_zero])
  rw [map_sub,map_one,sub_eq_zero] at h'
  change (res f r).toMul = 1
  exact Units.ext h'

lemma torsion_near (p : etale.Pt X) (hn : (n : p.F) ≠ 0)
    {r : Section X} (hr : n • r = 0) (h : geo p r = 0) :
    p.Near (fun f => res f r = 0) := by
  obtain ⟨V,f,hf,hu,q,rfl⟩ := near_unit p _ (indicator_geo p hn h)
  exact ⟨_, f,hf,indicator_zero hr f hu,q,rfl⟩

lemma torsion_zero (hn : InvertibleOn X n)
    {r : Section X} (hr : n • r = 0) (h : ∀ p, geo p r = 0) : r = 0 :=
  indicator_zero hr (𝟙 X) (Func.isUnit _ fun p => indicator_geo p (hn p) (h p))

lemma torsion_ext (hn : InvertibleOn X n)
    {r s : Section X} (hr : n • r = 0) (hs : n • s = 0)
    (h : ∀ p, geo p r = geo p s) : r = s :=
  sub_eq_zero.mp (torsion_zero hn (by rw [nsmul_sub,hr,hs,sub_self]) (by simp [h]))

lemma root_near (p : etale.Pt X) (hn : (n : p.F) ≠ 0) (r : Section X) :
    p.Near (fun f => ∃ s, n • s = res f r) := by
  have hn' : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨y,e⟩ := IsAlgClosed.exists_pow_nat_eq (geo p r).toMul.val
    (Nat.pos_of_ne_zero hn')
  have hy : y ≠ 0 := by
    rintro rfl
    exact (geo p r).toMul.ne_zero (e.symm.trans (zero_pow hn'))
  obtain ⟨V,f,t,s,hf,_,t',e',_⟩ :=
    rootChart p.x r.toMul.val hn y hy e
  have ee : n • s = res f r := by
    change (n • s).toMul = (res f r).toMul
    exact Units.ext e'
  cases p
  exact ⟨V,f,hf,⟨s,ee⟩,⟨_,t⟩,congrArg _ t'⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm
