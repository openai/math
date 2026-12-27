module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh.Dimension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ShapiroH
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.UnramCohom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AmplitudeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Module

/-!
# A comparison lemma

We have a system of functors on admissible finite G-modules:
F, F_i (an arbitrary family), each sending strict SES to SES of
complexes; natural transformations from F to each F_i. We'd like to
prove the induced map on cohomology is bijective onto finite-support
tuples.

It's enough to prove:
* finite support; result in low degrees;
* kernel classes can be killed by an embedding of coefficients;
* likewise cokernel classes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.PTHigh

open _root_.CategoryTheory CategoryTheory Function CRep _root_.HomologicalComplex HomologicalComplex

section Support
variable {I : Type*} {A B : I → Type*} [∀ i, Zero (A i)] [∀ i, Zero (B i)]

/-- Finite support, dependent version. -/
def FS (x : ∀ i, A i) : Prop := {i | x i ≠ 0}.Finite

namespace FS
variable {x : ∀ i, A i} {y : ∀ i, B i}

lemma finite (hx : FS x) : {i | x i ≠ 0}.Finite := hx
lemma mono (hx : FS x) (h : ∀ i, x i = 0 → y i = 0) : FS y :=
  hx.finite.subset fun _ hi hi' => hi (h _ hi')

lemma zero : FS (0 : ∀ i, A i) :=
  Set.finite_empty.subset fun _ hi => (hi rfl).elim

lemma lift (hy : FS y) (f : ∀ i, A i → B i) (h0 : ∀ i, f i 0 = 0)
    (h : ∀ i, y i ∈ Set.range (f i)) :
    ∃ x, FS x ∧ ∀ i, f i (x i) = y i := by
  have (i : I) : ∃ x, (y i = 0 → x = 0) ∧ f i x = y i := by
    by_cases e : y i = 0
    · exact ⟨0, fun _ => rfl, (h0 i).trans e.symm⟩
    obtain ⟨x,hx⟩ := h i
    exact ⟨x, fun e' => (e e').elim, hx⟩
  choose x hx he using this
  exact ⟨x,hy.mono hx,he⟩

end FS

lemma FS.sub {D : I → Type*} [∀ i, AddGroup (D i)] {x y : ∀ i, D i}
    (hx : FS x) (hy : FS y) : FS (fun i => x i - y i) := by
  refine (hx.finite.union hy.finite).subset ?_
  intro i hi
  by_cases ex : x i = 0
  · exact .inr (fun ey => hi (sub_eq_zero.mpr (ex.trans ey.symm)))
  · exact .inl ex

end Support

variable {G : Type} [Group G] [TopologicalSpace G]
    {I : Type} {S : Finset Nat.Primes}
    {X Y Z : CRep ℤ G} {f : X ⟶ Y} {g : Y ⟶ Z}
    {F D : CRep ℤ G ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ}

abbrev HC (F : CRep ℤ G ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ)
    (j : ℤ) (X : CRep ℤ G) := (F.obj X).homology j

abbrev HM (F : CRep ℤ G ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ)
    (j : ℤ) (f : X ⟶ Y) := homologyMap (F.map f) j

abbrev act (τ : F ⟶ D) (j : ℤ) (X : CRep ℤ G) :=
  homologyMap (τ.app X) j

lemma act_map (τ : F ⟶ D) (j : ℤ) (f : X ⟶ Y) (x) :
    act τ j Y (HM F j f x) = HM D j f (act τ j X x) :=
  ConcreteCategory.congr_hom (homologyMap_square (τ.naturality f) j) x

lemma act_δ (τ : F ⟶ D) (hF : Strict F) (hD : Strict D) (e : StrictSES f g)
    (j : ℤ) (z : HC F j Z) :
    act τ (j+1) X ((hF e).δ j z) = (hD e).δ j (act τ j Z z) :=
  ConcreteCategory.congr_hom ((hF e).δ_natural (hD e) _ _ _
    (τ.naturality f).symm (τ.naturality g).symm j).symm z

variable {L : I → CRep ℤ G ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ}
    (τ : ∀ i, F ⟶ L i)

structure Comparison (j : ℤ) (X : CRep ℤ G) : Prop where
  support (x : HC F j X) : FS (fun i => act (τ i) j X x)
  inj {x y : HC F j X} : (∀ i, act (τ i) j X x = act (τ i) j X y) → x = y
  surj (y : ∀ i, HC (L i) j X) : FS y → ∃ x, ∀ i, act (τ i) j X x = y i

/-- After an admissible embedding, P holds. -/
def CanEmbed (S : Finset Nat.Primes) (X : CRep ℤ G)
    (P : ∀ Y : CRep ℤ G, (X ⟶ Y) → Prop) : Prop :=
  ∃ (Y : CRep ℤ G) (_ : DiscreteTopology Y) (f : X ⟶ Y),
    Admissible S Y ∧ Function.Injective f ∧ P Y f

lemma CanEmbed.self [DiscreteTopology X] {P : ∀ Y : CRep ℤ G, (X ⟶ Y) → Prop}
    (hx : Admissible S X) (h : P X (𝟙 X)) : CanEmbed S X P :=
  ⟨_,inferInstance,_,hx,injective_id,h⟩

structure Comparison.Data (S : Finset Nat.Primes) : Prop where
  strict : Strict F
  strictL : ∀ i, Strict (L i)
  low (j : ℤ) (hj : j ≤ 0) (X : CRep ℤ G) [DiscreteTopology X] (hx : Admissible S X) :
    Comparison τ j X
  support (j : ℤ) (hj : 0 < j) (X : CRep ℤ G) [DiscreteTopology X]
    (hx : Admissible S X) (x : HC F j X) : FS (fun i => act (τ i) j X x)
  ker (j : ℤ) (hj : 0 < j) (X : CRep ℤ G) [DiscreteTopology X]
    (hx : Admissible S X) (x : HC F j X) :
      (∀ i, act (τ i) j X x = 0) → CanEmbed S X (fun _ f => HM F j f x = 0)
  coker (j : ℤ) (hj : 0 < j) (X : CRep ℤ G) [DiscreteTopology X]
    (hx : Admissible S X) (a : ∀ i, HC (L i) j X) :
    FS a → CanEmbed S X (fun Y f =>
      ∃ y, ∀ i, act (τ i) j Y y = HM (L i) j f (a i))

variable {τ}

lemma Comparison.zero (j : ℤ) (h : Subsingleton (HC F j X))
    (hL : ∀ i, Subsingleton (HC (L i) j X)) : Comparison τ j X where
  support _ := Set.finite_empty.subset (fun i hi => (hi ((hL i).elim ..)).elim)
  inj _ := h.elim ..
  surj _ _ := ⟨0,fun i => (hL i).elim ..⟩

namespace Comparison.Data

variable (d : Comparison.Data τ S)

section Step
variable {j : ℤ} (hj : 0 < j + 1)
    (ih : ∀ X : CRep ℤ G, ∀ [DiscreteTopology X], Admissible S X → Comparison τ j X)
    [DiscreteTopology X] (hx : Admissible S X)

include d hj ih hx

private lemma inj_zero (x : HC F (j+1) X)
    (h : ∀ i, act (τ i) (j+1) X x = 0) : x = 0 := by
  obtain ⟨Y,_,f,hy,hf,hx'⟩ := d.ker _ hj X hx x h
  have e := f.strictSES_coker hf
  have := f.discrete_coker
  have hz := hy.of_surjective _ e.surjective
  obtain ⟨z,rfl⟩ := (((d.strict e).exact₁ j).ex x).mp hx'
  have hi (i) : act (τ i) j _ z ∈ Set.range (HM (L i) j f.cokerπ) :=
    (((d.strictL i e).exact₃ j).ex _).mp
      ((act_δ (τ i) d.strict (d.strictL i) e j z).symm.trans (h i))
  obtain ⟨a,ha,ea⟩ := ((ih _ hz).support z).lift _ (fun _ => map_zero _) hi
  obtain ⟨y,ey⟩ := (ih _ hy).surj a ha
  refine (((d.strict e).exact₃ j).ex z).mpr ⟨y, (ih _ hz).inj fun i => ?_⟩
  rw [act_map, ey, ea]

private lemma step : Comparison τ (j+1) X where
  support := d.support _ hj X hx
  inj {x y} h := sub_eq_zero.mp (d.inj_zero hj ih hx (x-y) (fun i => by rw [map_sub,h,sub_self]))
  surj a ha := by
    obtain ⟨Y,_,f,hy,hf,y,ey⟩ := d.coker _ hj X hx a ha
    have e := f.strictSES_coker hf
    have := f.discrete_coker
    have hz := hy.of_surjective _ e.surjective
    have hy0 : HM F (j+1) f.cokerπ y = 0 := by
      refine d.inj_zero hj ih hz _ fun i => ?_
      rw [act_map, ey]
      exact ((d.strictL i e).exact₂ _).ex.apply_apply_eq_zero _
    obtain ⟨x,rfl⟩ := (((d.strict e).exact₂ _).ex y).mp hy0
    have hi (i) : a i - act (τ i) _ X x ∈ Set.range ((d.strictL i e).δ j) := by
      refine (((d.strictL i e).exact₁ j).ex _).mp ?_
      rw [map_sub, ← act_map, ey, sub_self]
    obtain ⟨b,hb,eb⟩ := (ha.sub (d.support _ hj X hx x)).lift _ (fun _ => map_zero _) hi
    obtain ⟨z,ez⟩ := (ih _ hz).surj b hb
    refine ⟨(d.strict e).δ j z + x, fun i => ?_⟩
    rw [map_add, act_δ (τ i) d.strict (d.strictL i) e, ez, eb, sub_add_cancel]

end Step

include d in
lemma comparison (j : ℤ) :
    ∀ X : CRep ℤ G, ∀ [DiscreteTopology X], Admissible S X → Comparison τ j X := by
  rcases le_total j 0 with hj|hj
  · exact d.low j hj
  induction j, hj using Int.leInduction with
  | base => exact d.low 0 le_rfl
  | succ j hj ih => exact fun _ _ => d.step (by omega) ih

end Comparison.Data

end BSD.Common.PTHigh

/-!
# Global and local comparison fibers

Compare the fiber of global inflation with a family of local fibers
outside S (fiber of unramified inflation). On cohomology this sends
classes to tuples of finite support. The resulting comparison reduces
to effacement statements on *ordinary* global and local cohomology.
-/

namespace BSD.Common.PTHigh

open _root_.CategoryTheory CategoryTheory CRep _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex Function

section Helpers
variable {R : Type} [CommRing R]
    {X Y : CochainComplex (ModuleCat.{0} R) ℤ} (φ : X ⟶ Y)

lemma boundary_surjective (j : ℤ) (h : Function.Injective (homologyMap φ (j+1))) :
    Surjective (mappingFiber.δ φ j) := by
  intro x
  refine ((mappingFiber.exact₁ φ j).ex x).mp (h ?_)
  rw [map_zero]
  exact (mappingFiber.exact₂ φ _).ex.apply_apply_eq_zero _

open CochainComplex.mappingFiber in
private lemma cls_vanish (i j : ℤ) (h : j + 1 = i)
    (z : (mappingFiber φ).X i) (hz : (mappingFiber φ).d i (i+1) z = 0)
    (hi : Function.Injective (φ.f i))
    (hy : snd φ i j h z ∈ Set.range (φ.f j)) :
    (mappingFiber φ).cls i z hz = 0 := by
  obtain ⟨x,hx⟩ := hy
  rw [cls_eq_zero_iff' _ _ j h]
  refine ⟨pair φ j (j-1) (by omega) x 0, ?_⟩
  rw [d_pair _ _ _ _ h, _root_.map_zero, sub_zero, hx]
  have e := snd_d φ i (i+1) j rfl h z
  rw [hz, _root_.map_zero, ← hx] at e
  have : X.d j i x = fst φ i z :=
    hi ((ConcreteCategory.congr_hom (φ.comm j i) x).symm.trans
      (sub_eq_zero.mp e.symm).symm)
  rw [this, pair_eta]

end Helpers

abbrev Out (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes) :=
  {v : FPlace K // v.p ∉ S}

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (r : Ref K) (M : CRep ℤ (GalS K S))

abbrev Out.place (v : Out K S) : Place K := .finite v.val

abbrev inflate : M.cochains ⟶ M.absGal.cochains :=
  M.rest (GalS.proj K S)

abbrev absLoc (v : Place K) :
    M.absGal.cochains ⟶ (M.loc r v).cochains :=
  M.absGal.rest (r.loc v)

lemma inflate_absLoc (v : Place K) :
    inflate M ≫ absLoc r M v = M.locAt r v :=
  Nonneg.hom_ext cochains_isZero_neg (fun _ => rfl)

abbrev unr (v : Out K S) : (M.unram r v.val).cochains ⟶ (M.loc r v.place).cochains :=
  M.unramInflate r v.val v.prop

lemma square (v : Out K S) :
    M.unramAt r v.val ≫ unr r M v = inflate M ≫ absLoc r M v.place :=
  (M.unramAt_inflate ..).trans (inflate_absLoc r M _).symm

section
variable {M} {N : CRep ℤ (GalS K S)} (f : M ⟶ N)

lemma inflate_nat :
    f.cochains ≫ inflate N = inflate M ≫ f.absGal.cochains :=
  (rest_naturality f _).symm

lemma absLoc_nat (v : Place K) :
    f.absGal.cochains ≫ absLoc r N v = absLoc r M v ≫ (f.loc r v).cochains :=
  (rest_naturality f.absGal _).symm

lemma unr_nat (v : Out K S) :
    (f.unram r v.val).cochains ≫ unr r N v =
      unr r M v ≫ (f.loc r v.place).cochains :=
  unramInflate_naturality _ _ v.prop f
end

variable (K S) in
abbrev GF : CRep ℤ (GalS K S) ⥤ CochainComplex (ModuleCat ℤ) ℤ where
  obj M := mappingFiber (inflate M)
  map f := mappingFiber.map _ _ _ _ (inflate_nat f)
  map_id M := by
    apply Eq.trans _ (mappingFiber.map_id _)
    congr 1
    · exact Hom.cochains_id
    · exact Hom.cochains_id
  map_comp f g := by
    rw [← mappingFiber.map_comp]
    congr 1
    · exact Hom.cochains_comp _ _
    · exact Hom.cochains_comp f.absGal g.absGal

abbrev LF (v : Out K S) : CRep ℤ (GalS K S) ⥤ CochainComplex (ModuleCat ℤ) ℤ where
  obj M := mappingFiber (unr r M v)
  map f := mappingFiber.map _ _ _ _ (unr_nat r f v)
  map_id M := by
    apply Eq.trans _ (mappingFiber.map_id _)
    congr 1 <;> exact Hom.cochains_id
  map_comp f g := by
    rw [← mappingFiber.map_comp]
    congr 1
    · exact Hom.cochains_comp (f.unram r v.val) (g.unram r v.val)
    · exact Hom.cochains_comp (f.loc r v.place) (g.loc r v.place)

abbrev compFiber (v : Out K S) :
    mappingFiber (inflate M) ⟶ mappingFiber (unr r M v) :=
  mappingFiber.map _ _ _ _ (square r M v)

abbrev compNat (v : Out K S) : GF K S ⟶ LF r v where
  app M := compFiber r M v
  naturality X Y f := by
    dsimp only [GF, LF, compFiber]
    rw [← mappingFiber.map_comp, ← mappingFiber.map_comp]
    congr 1
    · exact unramAt_naturality _ _ f
    · exact absLoc_nat _ f _

lemma strict_GF : Strict (GF K S) :=
  fun _ _ _ i q e => mappingFiber.isSES_map (h := inflate_nat i) (h' := inflate_nat q)
    e.cochains (e.res _).cochains

lemma strict_LF (v : Out K S) : Strict (LF r v) :=
  fun _ _ _ i q e => mappingFiber.isSES_map (h := unr_nat _ i v) (h' := unr_nat _ q v)
    (e.res _).cochains (e.res _).cochains

abbrev GH (j : ℤ) := (mappingFiber (inflate M)).homology j
abbrev LH (v : Out K S) (j : ℤ) := (mappingFiber (unr r M v)).homology j

abbrev compH (v : Out K S) (j : ℤ) : GH M j ⟶ LH r M v j :=
  homologyMap (compFiber r M v) j

abbrev infH (j : ℤ) : M.H j ⟶ M.absGal.H j :=
  homologyMap (inflate M) j

abbrev locAbs (v : Place K) (j : ℤ) : M.absGal.H j ⟶ (M.loc r v).H j :=
  homologyMap (absLoc r M v) j

abbrev projG (j : ℤ) : GH M j ⟶ M.H j :=
  homologyMap (mappingFiber.π (inflate M)) j

abbrev boundG (j : ℤ) : M.absGal.H j ⟶ GH M (j+1) :=
  mappingFiber.δ (inflate M) j

abbrev boundL (v : Out K S) (j : ℤ) : (M.loc r v.place).H j ⟶ LH r M v (j+1) :=
  mappingFiber.δ (unr r M v) j

lemma compH_boundG (v : Out K S) (j : ℤ) (x) :
    compH r M v (j+1) (boundG M j x) = boundL r M v j (locAbs r M v.place j x) :=
  ConcreteCategory.congr_hom (mappingFiber.δ_natural _ _ _ _ (square r M v) j).symm x

lemma locAbs_infH (v : Place K) (j : ℤ) (x) :
    locAbs r M v j (infH M j x) = M.locAtH r v j x := by
  unfold locAbs infH
  rw [← ConcreteCategory.comp_apply, ← homologyMap_comp, inflate_absLoc]

lemma exact_projG (j : ℤ) : Function.Exact (boundG M j) (projG M (j+1)) :=
  (mappingFiber.exact₁ _ _).ex
lemma exact_infH (j : ℤ) : Function.Exact (projG M j) (infH M j) :=
  (mappingFiber.exact₂ _ _).ex
lemma exact_boundG (j : ℤ) : Function.Exact (infH M j) (boundG M j) :=
  (mappingFiber.exact₃ _ _).ex

section Outside
variable (v : Out K S)

lemma unr_injective (j : ℤ) : Function.Injective ((unr r M v).f j) := by
  have h : (unr r M v).f j ≫ (M.unramRetract r v.val).f j = 𝟙 _ :=
    congrArg (·.f j) (M.unramInflate_retract r _ v.prop)
  exact LeftInverse.injective (ConcreteCategory.congr_hom h)

lemma unramH_injective (j : ℤ) : Function.Injective (M.unramH r v.prop j) := by
  have h : M.unramH r v.prop j ≫ homologyMap (M.unramRetract r v.val) j = 𝟙 _ := by
    rw [unramH, ← homologyMap_comp, unramInflate_retract, homologyMap_id]
  exact LeftInverse.injective (ConcreteCategory.congr_hom h)

lemma boundL_surjective (j : ℤ) : Surjective (boundL r M v j) :=
  boundary_surjective _ _ (unramH_injective r M v _)

lemma boundL_eq_zero (j : ℤ) (x) : boundL r M v j x = 0 ↔ M.IsUnram r v.prop x :=
  (mappingFiber.exact₃ (unr r M v) _).ex x

end Outside

open Filter

lemma compH_support [DiscreteTopology M] (j : ℤ) (x : GH M j) :
    FS (fun v => compH r M v j x) := by
  change ∀ᶠ v in cofinite, compH r M v j x = 0
  obtain ⟨z,hz,rfl⟩ := (mappingFiber (inflate M)).exists_cls j x
  have hj : j-1+1 = j := by omega
  have ht : Tendsto (fun v : Out K S => v.val) cofinite cofinite :=
    Subtype.val_injective.tendsto_cofinite
  let y := mappingFiber.snd (inflate M) _ _ hj z
  filter_upwards [ht.eventually (M.eventually_unramLoc r (j-1) y)] with v hv
  rw [compH, homologyMap_cls]
  refine cls_vanish _ _ _ hj _ _ (unr_injective r M v j) ?_
  rw [compFiber, mappingFiber.snd_map_f]
  exact ⟨_, (hv v.prop).symm⟩

/-- Absolute class unramified at the outer places. -/
def Good (j : ℤ) (x : M.absGal.H j) : Prop :=
  ∀ v : Out K S, M.IsUnram r v.prop (locAbs r M v.place j x)

/-- Tuples on the outer places (without support condition). -/
abbrev Outer (j : ℤ) := ∀ v : Out K S, (M.loc r v.place).H j

/-- Tuple comes from an absolute class, modulo unramified. -/
def Realized (j : ℤ) (y : Outer r M j) : Prop :=
  ∃ x, ∀ v : Out K S, M.IsUnram r v.prop (locAbs r M v.place j x - y v)

variable {M} in
abbrev mapOuter {N : CRep ℤ (GalS K S)} (f : M ⟶ N) (j : ℤ)
    (y : Outer r M j) : Outer r N j :=
  fun v => (f.loc r v.place).H j (y v)

/-- Two effacement tasks suffice. In degree 0, this simply asserts (after
a monic) that absolute classes come from Γ and all outer tuples can be
realized modulo unramified. -/
structure Effacements (S : Finset Nat.Primes) (r : Ref K) : Prop where
  globalClass (j : ℤ) (hj : 0 ≤ j) (M : CRep ℤ (GalS K S)) [DiscreteTopology M]
    (hm : Admissible S M) (x : M.absGal.H j) :
    Good r M j x → CanEmbed S M (fun N f => f.absGal.H j x ∈ Set.range (infH N j))
  outer (j : ℤ) (hj : 0 ≤ j) (M : CRep ℤ (GalS K S)) [DiscreteTopology M]
    (hm : Admissible S M) (y : Outer r M j) :
    FS y → CanEmbed S M (fun N f => Realized r N j (mapOuter r f j y))

lemma compH_zero_boundG (j : ℤ) (x) :
    (∀ v, compH r M v (j+1) (boundG M j x) = 0) ↔ Good r M j x := by
  unfold Good
  refine forall_congr' fun v => ?_
  rw [compH_boundG, boundL_eq_zero]

lemma realized_iff (j : ℤ) (y : Outer r M j) :
    Realized r M j y ↔
      ∃ x, ∀ v, compH r M v (j+1) (boundG M j x) = boundL r M v j (y v) := by
  unfold Realized
  refine exists_congr fun x => forall_congr' fun v => ?_
  rw [← boundL_eq_zero, map_sub, sub_eq_zero, compH_boundG]

lemma comparison_low (j : ℤ) (hj : j ≤ 0) :
    Comparison (compNat (S := S) r) j M := by
  refine .zero j ?_ ?_
  · change Subsingleton (GH M j)
    have h : Function.Injective (infH M j) := by
      rcases hj.lt_or_eq with h|rfl
      · exact fun _ _ _ => (M.subsingleton_H_neg j h).elim ..
      · exact M.injective_restH_zero _
    obtain ⟨n,rfl⟩ : ∃ n, j = n + 1 := ⟨j-1, by omega⟩
    have := M.absGal.subsingleton_H_neg n (by omega)
    exact (boundary_surjective (inflate M) n h).subsingleton
  · intro v
    obtain ⟨n,rfl⟩ : ∃ n, j = n + 1 := ⟨j-1, by omega⟩
    have := (M.loc r v.place).subsingleton_H_neg n (by omega)
    change Subsingleton (LH r M v (n+1))
    exact (boundL_surjective r M v n).subsingleton

section
variable {M} {N : CRep ℤ (GalS K S)} (f : M ⟶ N)

abbrev gm (j : ℤ) : GH M j ⟶ GH N j := HM (GF K S) j f

abbrev lm (v : Out K S) (j : ℤ) : LH r M v j ⟶ LH r N v j := HM (LF r v) j f

lemma projG_gm (j : ℤ) (x) :
    projG N j (gm f j x) = f.H j (projG M j x) :=
  ConcreteCategory.congr_hom (mappingFiber.π_natural _ _ _ _ (inflate_nat f) j) x

lemma gm_boundG (j : ℤ) (x) :
    gm f (j+1) (boundG M j x) = boundG N j (f.absGal.H j x) :=
  ConcreteCategory.congr_hom (mappingFiber.δ_natural _ _ _ _ (inflate_nat f) j).symm x

lemma lm_boundL (v : Out K S) (j : ℤ) (x) :
    lm r f v (j+1) (boundL r M v j x) = boundL r N v j ((f.loc r v.place).H j x) :=
  ConcreteCategory.congr_hom (mappingFiber.δ_natural _ _ _ _ (unr_nat r f v) j).symm x

lemma compH_gm (v : Out K S) (j : ℤ) (x) :
    compH r N v j (gm f j x) = lm r f v j (compH r M v j x) :=
  act_map (compNat r v) j f x

lemma gm_comp {P : CRep ℤ (GalS K S)} (g : N ⟶ P) (j : ℤ) :
    gm (f ≫ g) j = gm f j ≫ gm g j :=
  (coh (GF K S) j).map_comp f g
end

variable {r} (h : Effacements S r)
include h

section
variable [DiscreteTopology M] (hm : Admissible S M)
include hm

private lemma efface_kernel (j : ℤ) (hj : 0 < j) (x : GH M j)
    (hx : ∀ v, compH r M v j x = 0) :
    CanEmbed S M (fun _ f => gm f j x = 0) := by
  obtain ⟨n,rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
  -- Efface the Γ projection first.
  have := hm.finite
  obtain ⟨N,_,_,f,k,hf,hx'⟩ := efface_H M (KilledBy.card M)
    (n+1) hj (projG M (n+1) x)
  have hn : Admissible S N := k.admissible hm.supported
  obtain ⟨a,ha⟩ := (exact_projG N n (gm f (n+1) x)).mp (by rw [projG_gm,hx'])
  -- Lift to an absolute class unramified outside.
  have hg : Good r N n a := by
    refine (compH_zero_boundG ..).mp fun v => ?_
    rw [ha, compH_gm, hx, map_zero]
  obtain ⟨P,_,g,hp,hg',e⟩ := h.globalClass n (by omega) N hn a hg
  refine ⟨_,inferInstance,f ≫ g,hp,hg'.comp hf,?_⟩
  beta_reduce
  rw [gm_comp, ConcreteCategory.comp_apply, ← ha, gm_boundG]
  exact (exact_boundG P n _).mpr e

private lemma efface_coker (j : ℤ) (hj : 0 < j) (x : ∀ v, LH r M v j) (hx : FS x) :
    CanEmbed S M (fun N f => ∃ z, ∀ v, compH r N v j z = lm r f v j (x v)) := by
  obtain ⟨n,rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
  obtain ⟨a,ha,ea⟩ := hx.lift (fun v => boundL r M v n) (fun _ => map_zero _)
    (fun v => boundL_surjective r M v n _)
  obtain ⟨N,_,f,hn,hf,e⟩ := h.outer n (by omega) M hm a ha
  obtain ⟨z,hz⟩ := (realized_iff ..).mp e
  refine ⟨_,inferInstance,f,hn,hf,boundG N n z,fun v => ?_⟩
  rw [← ea v, lm_boundL]
  exact hz v

end

private lemma data : Comparison.Data (compNat (S := S) r) S where
  strict := strict_GF
  strictL := strict_LF r
  low j hj M _ _ := comparison_low r M j hj
  support j _ M _ _ := compH_support r M j
  ker j hj M _ hm := efface_kernel M h hm j hj
  coker j hj M _ hm := efface_coker M h hm j hj

omit h

variable (r)

/-- Comparison isomorphism onto the finite-support tuples, in all degrees. -/
structure ExcisionIso : Prop where
  ext (j : ℤ) {x y : GH M j} :
    (∀ v, compH r M v j x = compH r M v j y) → x = y
  surj (j : ℤ) (x : ∀ v, LH r M v j) :
    FS x → ∃ y, ∀ v, compH r M v j y = x v

variable {r M}

include h in
lemma Effacements.iso [DiscreteTopology M] (hm : Admissible S M) :
    ExcisionIso r M where
  ext j := ((data h).comparison j M hm).inj
  surj j := ((data h).comparison j M hm).surj

lemma ExcisionIso.infH_range (e : ExcisionIso r M) (j : ℤ) (x : M.absGal.H j) :
    x ∈ Set.range (infH M j) ↔ Good r M j x := by
  rw [← exact_boundG M j x, ← compH_zero_boundG]
  refine ⟨fun h v => by rw [h, map_zero], fun h => e.ext _ (fun v => ?_)⟩
  rw [h, map_zero]

lemma exists_outer [DiscreteTopology M] (j : ℤ) (x : GH M (j+1)) :
    ∃ y : Outer r M j, FS y ∧ ∀ v, boundL r M v j (y v) = compH r M v (j+1) x :=
  (compH_support r M _ x).lift _ (fun _ => map_zero _) (fun _ => boundL_surjective ..)

lemma ExcisionIso.infH_inj [DiscreteTopology M] (e : ExcisionIso r M) (j : ℤ)
    (h : ∀ y : Outer r M j, FS y → Realized r M j y) :
    Function.Injective (infH M (j+1)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a,rfl⟩ := (exact_infH M _ x).mp hx
  obtain ⟨y,hy,ey⟩ := exists_outer (r := r) j a
  obtain ⟨z,hz⟩ := (realized_iff ..).mp (h y hy)
  exact (exact_projG M j a).mpr ⟨z,e.ext _ (fun v => (hz v).trans (ey v))⟩

/-- Finite kernel criterion via a finite set of representatives for
the cokernel in the preceding degree. -/
lemma ExcisionIso.finite_kernel [DiscreteTopology M] (e : ExcisionIso r M)
    (j : ℤ) {I : Type*} [Finite I] (b : I → Outer r M j) (hb : ∀ i, FS (b i))
    (h : ∀ y : Outer r M j, FS y → ∃ i, Realized r M j (y - b i)) :
    {x | infH M (j+1) x = 0}.Finite := by
  have (i : I) : FS (fun v => boundL r M v j (b i v)) :=
    (hb i).mono (fun v h => by rw [h, map_zero])
  choose a ha using fun i => e.surj _ _ (this i)
  refine (Set.finite_range (fun i => projG M (j+1) (a i))).subset ?_
  intro x hx
  obtain ⟨u,rfl⟩ := (exact_infH M _ x).mp hx
  obtain ⟨y,hy,ey⟩ := exists_outer (r := r) j u
  obtain ⟨i,hi⟩ := h y hy
  obtain ⟨z,hz⟩ := (realized_iff ..).mp hi
  refine ⟨i, (sub_eq_zero.mp ?_).symm⟩
  rw [← map_sub]
  refine (exact_projG M _ _).mpr ⟨z,e.ext _ fun v => ?_⟩
  rw [hz, map_sub, ha, Pi.sub_apply, map_sub, ey]

end BSD.Common.PTHigh

end OAI.NumberTheory.BirchSwinnertonDyer
