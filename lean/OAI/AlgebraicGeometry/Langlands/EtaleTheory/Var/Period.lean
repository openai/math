module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.BC
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Compare
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GlobalHodge
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GlobalFacts
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Panel.Label
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.NumberTheory.Langlands.FRep.ResBasic
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding

/-!
# Geometric representations from smooth proper varieties: p-adic part

Here we pass from comparison over the algebraically closed field
`QpBar` to filtered period traces with coefficients. This works for
a variety over F embedded into a p-adic field K: after extending to
`QpBar`, filter pieces are spanned by classes from F, yielding invariant
periods for K-absolute-Galois action. Apply the evaluation argument.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

open ArithmeticGeometry.Langlands NumberTheory.Langlands

open CategoryTheory

set_option autoImplicit false

variable [Cohomology] [FiniteDimensionality] [GeometricBC]
    [Hodge] [PeriodRings] [PanelComparison]

section General
variable {F : Type} [Field F] [CharZero F]
    (X : Var F) (p : ℕ) [Fact p.Prime] (n : ℕ)

omit [FiniteDimensionality] [GeometricBC] in
/-- Finiteness, in particular ensuring `hodgeTrace` makes sense for
all fields where used. -/
public lemma finite_hodge (τ : F →+* QpBar p) :
    FiniteDimensional F (Hodge.dR X n).V := by
  let b := X.changeOver τ
  obtain ⟨P,_⟩ := PanelComparison.compare p (X.change τ) n
  have := P.finite
  exact (Hodge.base X _ n _ _ b.sq).fd

section

variable {G : Type} [Group G] (δ : G →* AbsGal F) (i : G →* Gp p)

local notation "E" => QpBar p
local notation "W" => FRep.comp (raw X p n) δ
local notation "Wb" => FRep.comp (rep X p n) δ

private lemma surface {τ : F →+* E} {Y : Var E} (b : X.BaseOver τ Y)
    (hτ : ∀ g, (i g).toRingHom.comp τ = τ)
    (r : AlgClosure F →+* E) (hr : r.comp (algebraMap F _) = τ)
    (hrg : ∀ g x, r (δ g x) = i g (r x)) :
    ∃ P : Panel W (Hodge.dR Y n), Panel.Based W i P ∧
      ∀ g : End X.obj, P.Along 1 (X.rawMap p n g) (Hodge.pullEnd Y n (b.lift g)) := by
  obtain ⟨Q,hQ⟩ := PanelComparison.compare p Y n
  obtain ⟨e,he,hg⟩ := b.identify p n r hr
  let P : Panel W (Hodge.dR Y n) := Q.move e.symm
  refine ⟨P,?_,fun g => (hQ 1 (b.lift g).left (Over.w _)).move (he g).symm⟩
  intro a
  apply ((Hodge.base X Y n τ _ b.sq).span a).trans
  apply Submodule.span_mono
  let u := Hodge.pull X Y n τ _ b.sq.w
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨u.mem _ _ hx,fun g => ?_⟩
  let h := b.sq.lift b.top (Y.obj.hom ≫ sp (i g)) (by
    rw [b.sq.w, Category.assoc, ← sp_comp]
    erw [hτ])
  have ht : h ≫ b.top = b.top := b.sq.lift_fst ..
  have hb : h ≫ Y.obj.hom = Y.obj.hom ≫ sp (i g) := b.sq.lift_snd ..
  let v := Hodge.pull Y Y n (i g) h hb
  have A : P.Along (i g) ((W).ρ g) v :=
    (hQ (i g) h hb).move (hg _ _ (hrg g) h ht hb).symm
  have eq : v.fn (u.fn x) = u.fn x :=
    Hodge.comp X Y Y n _ _ _ _ _ _ _ _ _ (hτ g) ht x
  exact (A (u.fn x)).trans (congrArg P.φ eq)

private lemma compatible [PeriodRingFacts] (hi : IsOpen (Set.range i))
    (τ : F →+* fixedBase i)
    (r : AlgClosure F →+* E)
    (hr : ∀ x, r (algebraMap F _ x) = (τ x : E))
    (hrg : ∀ g x, r (δ g x) = i g (r x)) :
    (Wb).DRAdmissible i ∧
    ∀ (a : ℤ) (g : End X.obj) (t : fixedBase i →ₐ[ℚ_[p]] E),
      (Wb).labelTrace i t ((repMap p n g).restrict δ) (-a) =
        t (τ ((Hodge.pullEnd X n g).tr a)) := by
  let j := (fixedBase i).val.toRingHom.comp τ
  have hj (g) : (i g).toRingHom.comp j = j :=
    RingHom.ext fun x => (τ x).property ⟨i g,g,rfl⟩
  let Y := X.change j
  let b : X.BaseOver j Y := X.changeOver j
  obtain ⟨P,hP,h⟩ := X.surface p n δ i b hj r (RingHom.ext hr) hrg
  have := P.finite
  refine ⟨hP.admissible, fun a g t => ?_⟩
  let σ' : Gp p := AlgEquiv.ofBijective (t.liftNormal E) (AlgHom.normal_bijective _ _ _ _)
  let σ := σ'.symm
  have he (x) : σ (t x) = (x : E) := by
    rw [← show σ' (x : E) = t x from t.liftNormal_commutes E x]
    exact σ'.symm_apply_apply _
  apply σ.injective
  rw [he]
  refine Eq.trans
    (hP.label hi σ t he _ _ rfl _ (h g).one a) ?_
  exact ((Hodge.base X Y n j _ b.sq).tr _ _
    (Hodge.pullEnd_map X Y n j _ _ g (b.lift g) (b.lift_top g)) a).symm

end

variable [PeriodRingFacts]

section Local

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
private lemma at_padic (f : ClosureHom F K) (c : ClosureHom ℚ_[p] K)
    (hc : Isometry c.base) :
    ((X.rep p n).galRes f).DRAdmissible c.galMap.toMonoidHom ∧
    ∀ (a : ℤ) (g : End X.obj) (t : PEmbedding p K),
      ((X.rep p n).galRes f).labelTrace c.galMap.toMonoidHom (c.labelEquiv hc t)
          ((repMap p n g).restrict f.galMap.toMonoidHom) (-a) =
        t.val (f.base ((Hodge.pullEnd X n g).tr a)) := by
  have fin := c.finite_of_padic hc
  let τ := (c.fixedBaseEquiv hc).toRingHom.comp f.base
  let r := (c.barEquiv fin).symm.toRingHom.comp f.bar
  have hr (x) : r (algebraMap F _ x) = (τ x : QpBar p) :=
    congrArg (c.barEquiv fin).symm (f.commutes x)
  have hrg (g x) : r (f.galMap g x) = c.galMap g (r x) := by
    change (c.barEquiv fin).symm _ = c.galMap g ((c.barEquiv fin).symm _)
    apply c.bar.injective
    rw [c.bar_galMap,c.bar_barEquiv_symm,c.bar_barEquiv_symm,f.bar_galMap]
  obtain ⟨ad,h⟩ := X.compatible p n f.galMap.toMonoidHom c.galMap.toMonoidHom
    (c.isOpenEmbedding_galMap fin).isOpen_range τ r hr hrg
  exact ⟨ad,fun a g t => (h a g _).trans (c.labelEquiv_fixedBaseEquiv hc t _)⟩

lemma geo_padic (f : ClosureHom F K) : ((X.rep p n).galRes f).LocalGeometric where
  isContinuous := (X.rep_continuous p n).galRes f
  dRAdmissible h := (X.at_padic p n f _ (isometry_pClosure _ _ h)).1

public lemma local_geo (Y : Var K) : (Y.rep p n).LocalGeometric := by
  rw [← (Y.rep p n).galRes_id]
  exact Y.geo_padic p n _

end Local

end General

variable [PeriodRingFacts]
variable {F : Type} [Field F] [NumberField F]
    (X : Var F) (p : ℕ) [Fact p.Prime] (n : ℕ)

public lemma ht_trace (g : End X.obj) (τ : F →+* QpBar p) (a : ℤ) :
    (X.rep p n).htTrace τ (repMap p n g) (-a) =
      τ ((Hodge.pullEnd X n g).tr a) := by
  obtain ⟨⟨v,t⟩,rfl⟩ := pEmbeddingRes_surjective τ
  rw [pEmbeddingRes, FRep.htTrace_local]
  exact (X.at_padic p n v.loc _ (isometry_pClosure _ _ t.resChar_eq)).2 _ _ _

attribute [local instance] hodgeTrace

public theorem globalHodge : GlobalHodge where
  comparison X p _ i g _ τ a := X.ht_trace p i g τ a

public lemma ht_range : (X.rep p n).HTRange (-n) 0 := by
  intro τ i hi
  by_contra h
  let D := Hodge.dR X n
  have hz : D.fil (-i) ≤ D.fil (-i + 1) := by
    rw [Set.mem_Icc] at h
    by_cases e : 0 < i
    · exact le_trans (D.zero.ge.trans' le_top) (D.anti (by omega))
    · exact le_trans (D.anti (by omega)) ((Hodge.bound X n).le.trans bot_le)
  have eq := X.ht_trace p n (𝟙 _) τ (-i)
  rw [neg_neg,repMap_id,FRep.htTrace_id,Layers.Op.tr_zero _ hz,map_zero,
    Nat.cast_eq_zero,Multiset.count_eq_zero] at eq
  contradiction

public theorem globalGeometric
    (ram : ∀ {F : Type} [Field F] [NumberField F] (X : Var F)
      (l : ℕ) [Fact l.Prime] (i : ℕ), (X.rep l i).FinitelyRamified) :
    GlobalGeometric where
  geometric X p _ i := {
    isContinuous := X.rep_continuous p i
    finitelyRamified := ram X p i
    loc := fun v => X.geo_padic p i v.loc
  }
  htRange X p _ i := X.ht_range p i

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
