module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet.FitCohom
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Seed.SeedRoots
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Around
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet.Slide
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ZSplit

/-! # Special fiber cohomology in degree one -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space StrictLocal Polynomial IsLocalRing

/-- Affine test needed from Kummer. -/
public class RootTest : Prop where
  vanishes (C : Type) [CommRing C] (n : ℕ) [NeZero n] :
    InvertibleOn (spec C) n → HasRoots C →
    (∀ (L : Type) [AddCommGroup L] [Module C L],
      Module.Invertible C L → Nonempty (L ≃ₗ[C] C)) →
    Subsingleton ((Mu (spec C) n).H 1)

namespace Sheet

variable {U : Spc} {R K : Type} [CommRing R] [IsLocalRing R]
  [Field K] [IsAlgClosed K] {p : spec K ⟶ U}
  {f : U ⟶ spec R} {n : ℕ} [NeZero n]
  (D : Special f) (α : (Mu D.space n).H 1)

private def Clears (s : Sheet U) (x : s.A) (v : R[X]) : Prop :=
  ∀ {t : Sheet U} (l : Link s t), IsUnit (l.hom (s.eval f x v)) →
    (Mu D.space n).pullH (t.inc D) 1 α = 0

variable {s t : Sheet U} {x : s.A}

private lemma of_open {v : R[X]}
    {W} {u : W ⟶ spec (s.residueRing f)} (op : OpenImm u)
    (r : ∀ q, q ∈ Set.range (ptMap u) ↔
      s.red f (s.eval f x v) ∉ (ptSpec (aff _) q).asIdeal)
    (z : (Mu D.space n).pullH (u ≫ s.inc D) 1 α = 0) :
    Clears D α s x v := by
  intro t l m
  obtain ⟨i,e⟩ := l.lift_red D
  obtain ⟨k,a⟩ := op.exists_lift (sp i.hom) (by
    rintro _ ⟨q,rfl⟩
    rw [r,sp_eq_ofRingMap,ptSpec_ptMap]
    change i.hom _ ∉ (ptSpec (aff _) q).asIdeal
    rw [show i.hom (s.red f (s.eval f x v)) = _ from DFunLike.congr_fun e _]
    exact fun h => (ptSpec (aff _) q).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h (m.map (t.red f))))
  exact Sh.pullH_zero_comp _ _ _ _ z k (by rw [← Category.assoc,a]; exact i.eqn)

variable [Concrete] [AffineSpreadLaw] [RootTest]
  (unit : InvertibleOn D.space n) (h : Seed p)

include unit h in
private lemma clear_near (sx : (s.eval f x).IsIntegral)
    (v : R[X]) (m : v.Monic) :
    ∃ g : R[X], Clears D α s x (1 - v*g) := by
  let A := Mu D.space n
  let v' := v.map (residue R)
  let I := Ideal.span ({v'} : Set (ResidueField R)[X])
  have dim (P) (e : Ideal.IsPrime P) (l : I ≤ P) : P.IsMaximal :=
    e.isMaximal (by
      rintro rfl; exact (m.map (residue R)).ne_zero ((Ideal.span_singleton_le_iff_mem _).mp l))
  obtain ⟨z,mz,W,u,op,r,e⟩ := (A.pull (s.inc D)).around_vanish _
    (s.reval_integral f sx) I dim (h.residue_roots s f) 1 (A.pullH (s.inc D) 1 α)
    (fun C _ a => RootTest.vanishes C _ (unit.pull (sp a ≫ s.inc D)))
  obtain ⟨g,eg⟩ := Ideal.mem_span_singleton.mp mz
  obtain ⟨g,rfl⟩ := Polynomial.map_surjective _ residue_surjective g
  have eq : (1-v*g).map (residue R) = z := by
    rw [Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul]
    exact (congrArg (1 - ·) eg.symm).trans (sub_sub_cancel ..)
  refine ⟨g, of_open D α op (fun q => ?_) ?_⟩
  · rw [← reval_map,eq,r]
  · exact (A.pullH_pullH (s.inc D) u 1 α).symm.trans e

omit [Concrete] [AffineSpreadLaw] [RootTest] in
private lemma basic_unit (l : Link s t) (b : Basic s t x) : IsUnit (l.hom x) := by
  obtain ⟨w,i,g⟩ := exists_window s x
  obtain ⟨j⟩ := Basic.link g.basic b l
  rw [← i.comp j l]
  exact g.unit.map j.hom

include h in
public theorem Biar.special_mu [LaurentGluing] [StrictLocal R]
    {y : t.A} (b : Biar s t x y)
    (sx : (s.eval f x).IsIntegral) (ty : (t.eval f y).IsIntegral)
    (inv : IsUnit (n : R)) :
    Subsingleton ((Mu D.space n).H 1) := by
  suffices ∀ α : (Mu D.space n).H 1, α = 0 from
    ⟨fun x y => (this x).trans (this y).symm⟩
  intro α
  have u := InvertibleOn.over (D.i ≫ f) inv
  obtain ⟨a,c,ac,l,v,r,d⟩ := Leaf.find_pair _ _
    (clear_near D α u h sx) (clear_near D α u h ty)
  obtain ⟨_,i,_,s',sx'⟩ := Slide.exists_integral a sx
  obtain ⟨_,j,_,t',ty'⟩ := Slide.exists_integral c ty
  have b' := b.slide ac s' t'
  obtain ⟨_,_,_,o,fit⟩ := b'.fitting_special D h sx' ty' n inv
  exact Cover.zero (Cover.special D b'.cover) o fit u α
    (l i (basic_unit i s'.basic))
    (r j (isUnit_of_dvd_unit (map_dvd _ (map_dvd _ d)) (basic_unit j t'.basic)))

end Sheet
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
