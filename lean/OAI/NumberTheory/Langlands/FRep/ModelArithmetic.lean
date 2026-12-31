module

import OAI.NumberTheory.Langlands.FRep.ScalarBasic
public import OAI.NumberTheory.Langlands.ModelsAPI
public import OAI.NumberTheory.Langlands.Compatibility
public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.CMFilter
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.RootsMap

/-!
# CM fields from arithmetic of WD

Intersect a uniform field of definition for Weil representations
with the maximal CM field.
-/

public section

namespace OAI.NumberTheory.Langlands.FRep


private theorem lift_multiset {A B : Type} {f : A → B} (s : Multiset B)
    (h : ∀ x ∈ s, x ∈ Set.range f) : ∃ u, s = Multiset.map f u := by
  induction s using Multiset.induction with
  | empty => exact ⟨0, rfl⟩
  | cons a s ih =>
    obtain ⟨b,rfl⟩ := h a (by simp)
    obtain ⟨t,rfl⟩ := ih (fun x hx => h x (by simp [hx]))
    exact ⟨b ::ₘ t, by simp⟩

private theorem coeff_sum_range {A B : Type} [Field A] [Field B] (f : A →+* B)
    (r : Multiset B) (h : ∀ x ∈ r, x ∈ Set.range f) :
    r.sum ∈ Set.range f ∧
    ∀ i, ((r.map (Polynomial.X - Polynomial.C ·)).prod).coeff i ∈ Set.range f := by
  obtain ⟨s,rfl⟩ := lift_multiset r h
  refine ⟨⟨s.sum,map_multiset_sum f s⟩, fun i =>
    ⟨((s.map (Polynomial.X - Polynomial.C ·)).prod).coeff i, ?_⟩⟩
  rw [← Polynomial.coeff_map, Polynomial.map_multiset_prod]
  simp [Multiset.map_map]

open _root_.NumberField Filter GaloisReciprocity

variable [LocalWDData] {F : Type} [Field F] [NumberField F]
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
  {j : AlgClosure ℚ →+* QpBar p} {k : AlgClosure ℚ →+* QpBar q}
  {E : IntermediateField ℚ (AlgClosure ℚ)}


variable (X j) in
@[expose] def RootsCM : Prop :=
  ∀ v g, ∀ x ∈ (X.wd v).r.roots g,
    ∃ z ∈ maximalCM (AlgClosure ℚ), j z = x

variable (X j E) in
structure WDField : Prop where
  trace (v g) : ∃ z ∈ E, j z = (X.wd v).r.char g
  coeff (v g i) : ∃ z ∈ E, j z = ((X.wd v).r.charpoly g).coeff i

theorem RootsCM.field (h : X.RootsCM j) :
    X.WDField j (maximalCM (AlgClosure ℚ)) := by
  let C := maximalCM (AlgClosure ℚ)
  have hh v g := coeff_sum_range (j.comp (algebraMap C _)) ((X.wd v).r.roots g)
    (fun x hx => by
      obtain ⟨a,ha,rfl⟩ := h v g x hx
      exact ⟨⟨a,ha⟩,rfl⟩)
  constructor
  · intro v g
    rw [← sum_roots]
    obtain ⟨a,e⟩ := (hh v g).1
    exact ⟨a,a.property,e⟩
  · intro v g i
    rw [charpoly_eq]
    obtain ⟨a,e⟩ := (hh v g).2 i
    exact ⟨a,a.property,e⟩

theorem WDField.of_model
    (h : ∀ v, ∃ D : WD E (LocalWeil v.Comp),
      (D.map (j.comp (algebraMap E _))).Iso (X.wd v)) :
    X.WDField j E where
  trace v g := by
    obtain ⟨D,h⟩ := h v
    rw [← h.r.char]
    exact ⟨_, (D.r.char g).property, (D.r.char_map (j.comp (algebraMap E _)) g).symm⟩
  coeff v g i := by
    obtain ⟨D,h⟩ := h v
    rw [← charpoly_eq_of_char_eq h.r.char]
    change ∃ z ∈ E, j z = ((D.r.map _).charpoly g).coeff i
    rw [charpoly_map, Polynomial.coeff_map]
    exact ⟨_, ((D.r.charpoly g).coeff i).property, rfl⟩

theorem RootsCM.eventually_field (h : X.RootsCM j)
    [FiniteDimensional ℚ E] (he : X.WDField j E) :
    ∀ᶠ K in cmFilter (AlgClosure ℚ), X.WDField j K := by
  filter_upwards [cmFilter_eventually_inf_le E] with K hk
  have key {x} (a : ∃ z ∈ E, j z = x)
      (b : ∃ z ∈ maximalCM (AlgClosure ℚ), j z = x) :
      ∃ z ∈ K, j z = x := by
    obtain ⟨z,hz,rfl⟩ := a
    obtain ⟨y,hy,e⟩ := b
    obtain rfl := j.injective e
    exact ⟨_,hk ⟨hz,hy⟩,rfl⟩
  exact ⟨fun v g => key (he.trace v g) (h.field.trace v g),
    fun v g i => key (he.coeff v g i) (h.field.coeff v g i)⟩

variable [PeriodRings] [LocalWDTheory]

open WeilDegree LocalWeil

private theorem good_poly (x : X.Geometric) {v : FinPlace F} (h : X.Good v) :
    X.charpoly v.aFrob = (X.wd v).r.charpoly (frob _) := by
  rw [charpoly_eq, charpoly_eq (X.wd v).r, x.wd_roots_frob h]
  rfl

theorem RootsCM.good (h : X.RootsCM j) (x : X.Geometric)
    {v : FinPlace F} (hv : X.Good v) :
    ∀ a ∈ X.aFrobRoots v, ∃ z ∈ maximalCM (AlgClosure ℚ), j z = a := by
  rw [← x.wd_roots_frob hv]
  exact h v _

theorem WDField.over (h : X.WDField j E) (x : X.Geometric) : X.PolynomialsOver j E where
  good _ hv _ := by rw [good_poly x hv]; exact h.coeff ..
  wd := h.coeff

theorem WDField.trace_good (h : X.WDField j E) (x : X.Geometric)
    {v : FinPlace F} (hv : X.Good v) : ∃ a : E, X.char v.aFrob = j a := by
  obtain ⟨a,ha,t⟩ := h.trace v (frob _)
  rw [x.wd_char_frob hv] at t
  exact ⟨⟨a,ha⟩,t.symm⟩

theorem RootsCM.algebraic [GeoAPI] (h : X.RootsCM j) (x : X.Geometric) :
    ∀ᶠ v in cofinite, ∃ u, Multiset.map j u = X.aFrobRoots v := by
  filter_upwards [x.eventually_good] with v hv
  exact (lift_multiset _ fun a ha => (h.good x hv a ha).imp fun _ => And.right).imp
    fun _ => Eq.symm

theorem Companions.transfer_simple [CompanionsCompatibility]
    (c : X.Companions j Y k)
    {ι : QpBar p ≃+* ℂ} {κ : QpBar q ≃+* ℂ} (a : ∀ x, ι (j x) = κ (k x))
    {v : FinPlace F} (hv : X.Good v) (hq : v.p.val ≠ q)
    {z : AlgClosure ℚ} (hz : (X.charpoly v.aFrob).rootMultiplicity (j z) = 1) :
    ∃ g, (Y.charpoly g).rootMultiplicity (k z) = 1 := by
  let w := frob (LocalWeil v.Comp)
  let g := v.loc.galMap (toGalois v.Comp w)
  have hh : (Y.wd v).r.roots w = Y.roots g :=
    (c.right.loc v).localWD_roots (by rwa [v.resChar_comp]) w
  have hh' : Y.charpoly g = (Y.wd v).r.charpoly w := by
    rw [charpoly_eq,charpoly_eq (Y.wd v).r,hh]
  have e := congrFun (charpoly_eq_of_char_eq (c.compatible.wd ι κ a v).r.char) w
  change ((X.wd v).r.map _).charpoly _ = ((Y.wd v).r.map _).charpoly _ at e
  rw [charpoly_map, charpoly_map] at e
  have r : ι.toRingHom (j z) = κ.toRingHom (k z) := a _
  refine ⟨g,?_⟩
  rw [hh', Polynomial.eq_rootMultiplicity_map κ.toRingHom.injective, ← r, ← e,
    ← Polynomial.eq_rootMultiplicity_map ι.toRingHom.injective, ← good_poly c.left hv]
  exact hz

end OAI.NumberTheory.Langlands.FRep
