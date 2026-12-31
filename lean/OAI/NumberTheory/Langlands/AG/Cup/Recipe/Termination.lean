module

public import OAI.NumberTheory.Langlands.AG.Cup.Recipe.Dance
public import OAI.NumberTheory.Langlands.AG.Cup.Recipe.Relative
public import OAI.NumberTheory.Langlands.AG.Cup.Recipe.Scalar
import OAI.NumberTheory.Langlands.AG.Cup.Stage
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.Trdeg
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Termination of graph splitting

We test the slope of two local equations at local-domain points
whose closed point maps to a codimension-one point of the original
space. Initially, algebraic dependence gives a uniform bound.
During splitting, Euclidean subtraction decreases the bound;
thus overlap must eventually map to a smaller-dimensional set.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Cup.Recipe

open Langlands
open Space GD IsLocalRing

variable {k : Type} [Field k]
  {O X Y T : Space k} {G : GD X} {H : GD Y}
  {n : ℤ} {N : ℕ} {u : T ⟶ O} {U : Set O.Pt} {q : X ⟶ O}
  {D E : Stroke G}

def Angle (n : ℤ) (u : T ⟶ O) (U : Set O.Pt) (q : X ⟶ O)
    (D E : Stroke G) (N : ℕ) : Prop :=
  ∀ {A : CommAlgCat.{0} k} [IsDomain A] [IsLocalRing A]
    (x : X A) (t : T A),
    q.app x = u.app t →
    ptMap q (point x ⊥) ∈ U →
    HasDim (ptMap q (point x (closedPoint A))) n →
    point x (closedPoint A) ∈ D.zeros →
    point x (closedPoint A) ∈ E.zeros →
    Slope N (scalar D x) (scalar E x)

lemma Angle.symm (h : Angle n u U q D E N) : Angle n u U q E D N :=
  fun x t a b c d e ↦ (h x t a b c e d).symm

lemma Angle.step (h : Angle n u U q D E (N+1)) {p : Y ⟶ X} {P : Map H G p}
    {A B C : Stroke H} (a : (A.mul C).Same (D.pull P)) (b : (B.mul C).Same (E.pull P))
    (hne : Disjoint A.zeros B.zeros) : Angle n u U (p ≫ q) A C N := by
  intro R _ _ y t e hu hd hA hC
  have unit : IsUnit (scalar B y) :=
    (scalar_unit B y).mpr (Set.disjoint_left.mp hne hA)
  have a' := a.zeros_eq; have b' := b.zeros_eq
  rw [Stroke.zeros_mul,Stroke.zeros_pull] at a' b'
  have ha := h (p.app y) t e
    (by rw [← ptMap_point,← ptMap_comp]; exact hu)
    (by rw [← ptMap_point,← ptMap_comp]; exact hd)
    (by rw [← ptMap_point]; exact a'.le (.inl hA))
    (by rw [← ptMap_point]; exact b'.le (.inr hC))
  have r : Associated (scalar C y) (scalar B y * scalar C y) :=
    ⟨unit.unit,mul_comm _ (scalar B y)⟩
  apply Slope.drop (N := N)
    (fun g ↦ (scalar_unit _ _).mp g hA)
    (fun g ↦ (scalar_unit _ _).mp g hC)
  exact ha.assoc
    (((scalar_iso a y).trans (scalar_pull _ _ _)).symm.trans (scalar_mul _ _ _))
    ((((scalar_iso b y).trans (scalar_pull _ _ _)).symm.trans (scalar_mul _ _ _)).trans r.symm)

private lemma slope_at {u : T ⟶ X} (ht : PerfectQP T) (D E : Stroke G)
    {x y : T.Pt} (dx : HasDim x (n+1)) (dy : HasDim y n) :
    ∃ N, ∀ {A : CommAlgCat.{0} k} [IsDomain A] [IsLocalRing A]
      (t : T A), point t ⊥ = x → point t (closedPoint A) = y →
      scalar D (u.app t) ≠ 0 → scalar E (u.app t) ≠ 0 →
      ¬ IsUnit (scalar D (u.app t)) → ¬ IsUnit (scalar E (u.app t)) →
      Slope N (scalar D (u.app t)) (scalar E (u.app t)) := by
  by_cases hle : x ≤ y
  case neg =>
    exact ⟨0, fun t hx hy ↦ (hle (hx ▸ hy ▸ centered t ⊥)).elim⟩
  have lt := ht.locallyFiniteExpansion
  have := lt.scheme
  obtain ⟨ψ,hψ⟩ := centers hle
  have tr : Cardinal.toENat (Algebra.trdeg k (residue x)) <
      Cardinal.toENat (Algebra.trdeg k (residue y)) + 2 := by
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le dy.nonneg
    rw [← lt.dimCl_eq_trdeg, ← lt.dimCl_eq_trdeg, (hasDim_natCast ..).mp dy,
      (hasDim_natCast _ (n+1)).mp (by simpa using dx)]
    exact_mod_cast (show n+1 < n+2 by omega)
  let b := u.app (stalkPoint y)
  obtain ⟨N,hN⟩ := slope_bound (special y).hom (special_surjective y)
    (fun a ha ↦ notMem_maximalIdeal.mp (fun h ↦ ha ((special_eq_zero y a).mpr h)))
    ψ.hom tr (scalar D b) (scalar E b)
  refine ⟨N, ?_⟩
  intro A _ _ t hx hy dn en du eu
  obtain ⟨φ,hφ,c⟩ := hψ t hx hy
  have e : X.map φ b = u.app t := by rw [← hφ,u.naturality]
  have d := (scalar_map D φ e).symm
  have e' := (scalar_map E φ e).symm
  exact (hN φ.hom.toRingHom c (by exact d.ne_zero_iff.mpr dn)
    (by exact e'.ne_zero_iff.mpr en)
    (fun h ↦ du (d.isUnit_iff.mp h)) (fun h ↦ eu (e'.isUnit_iff.mp h))).assoc d e'

private lemma dim_jump {y x : X.Pt} (h : x < y) (hd : DimLE X (n+1))
    (dy : HasDim y n) : HasDim x (n+1) := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le dy.nonneg
  exact le_antisymm ((dimCl_le_dim x).trans hd)
    (by
      have := dimCl_add_one_le h
      rw [(hasDim_natCast ..).mp dy] at this
      change (((n+1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ _
      rw [WithBot.coe_le_coe, Nat.cast_add, Nat.cast_one]
      exact this)

private lemma dense_preimage {p : T ⟶ X} (hp : Etale p) {s : Set X.Pt} (h : Dense s) :
    Dense (ptMap p ⁻¹' s) :=
  h.preimage (hp.smooth.flat.isOpenMap hp.smooth.locallyFinitePresentation)

variable [ChartDimAPI k]

private lemma finite_slim {s : Set T.Pt} (ht : Charted T) (hc : IsClosed s) (hs : Slim s n) :
    Set.Finite {y | y ∈ s ∧ HasDim y n} := by
  have t := ht.red hc.isLocallyClosed
  apply ((t.finite_hasDim (hs.dim_red ht hc)).image (ptMap (T.red s).ι)).subset
  rintro y ⟨hy,dy⟩
  obtain ⟨y,rfl⟩ := (range_red s).ge hy
  exact ⟨_,(t.hasDim_immersion ht (ht.red_immersion hc.isLocallyClosed) _).mp dy,rfl⟩

lemma start (hx : Charted X) (dx : DimLE X (n+1)) {u : T ⟶ X} (hu : PQPChart u)
    {U : Set X.Pt} (ho : IsOpen U) (hd : Dense U)
    (hD : Disjoint U D.zeros) (hE : Disjoint U E.zeros) :
    ∃ N, Angle n u U (𝟙 X) D E N := by
  let W := ptMap u ⁻¹' U
  have ht := hu.charted
  have dt := hu.dimLE hx dx
  have hw : IsOpen W := ho.preimage (continuous_ptMap u)
  let s := {x : T.Pt | HasDim x (n+1)}
  let t := {y : T.Pt | y ∈ Wᶜ ∧ HasDim y n}
  have : Finite s := (ht.finite_hasDim dt).to_subtype
  have : Finite t := (finite_slim ht hw.isClosed_compl
    (.of_dense ht dt hw.isClosed_compl
      (by rw [compl_compl]; exact dense_preimage hu.etale hd))).to_subtype
  choose N hN using fun i : s × t ↦
    slope_at (u := u) hu.domain D E i.1.property i.2.property.2
  obtain ⟨M,hM⟩ := (Set.finite_range N).bddAbove
  refine ⟨M, ?_⟩
  intro A _ _ z a e b c d f
  rw [ptMap_id] at b c
  change z = _ at e
  subst z
  have hp : point a ⊥ ∈ W := by simpa [W,ptMap_point] using b
  have hq : point a (closedPoint A) ∈ t := by
    refine ⟨fun h ↦ Set.disjoint_left.mp hD h ?_, (hu.hasDim hx _).mp ?_⟩
    · rwa [ptMap_point]
    · rwa [ptMap_point]
  have := ht.t0
  have jump : point a ⊥ ∈ s :=
    dim_jump ((centered a ⊥).lt_of_ne (fun e ↦ hq.1 (e ▸ hp))) dt hq.2
  exact (hN (⟨_,jump⟩,⟨_,hq⟩) a rfl rfl
    ((scalar_ne _ _).mpr (Set.disjoint_left.mp hD b))
    ((scalar_ne _ _).mpr (Set.disjoint_left.mp hE b))
    (fun h ↦ (scalar_unit _ _).mp h d) (fun h ↦ (scalar_unit _ _).mp h f)).mono
      (hM (Set.mem_range_self _))

private lemma witness (ho : Charted O) (hx : Charted X)
    (hu : PQPChart u) (hs : Function.Surjective (ptMap u))
    {W : Set X.Pt} (hw : IsOpen W) (hd : Dense W) (q : X ⟶ O) (x : X.Pt) :
    ∃ (A : CommAlgCat.{0} k) (_ : IsDomain A) (_ : IsLocalRing A) (y : X A) (t : T A),
      q.app y = u.app t ∧ point y ⊥ ∈ W ∧ point y (closedPoint A) = x := by
  have p := pb.isPullback q u
  obtain ⟨a,rfl⟩ := p.range_ptMap.ge (show ptMap q x ∈ Set.range (ptMap u) from hs _)
  obtain ⟨V,f,hv,e⟩ := (hx.pb hu.charted ho q u).atlas
  obtain ⟨z,rfl⟩ := e a
  let g := f ≫ pb.fst q u
  have hg : Etale g := hv.etale.comp (ChartedAPI.etale_base hu.etale p.flip)
  have c := hv.charted.red (hw.preimage (continuous_ptMap g)).isLocallyClosed
  obtain ⟨b,hb⟩ := c.hasDimAtlas.dense_lift (f := (V.red (ptMap g ⁻¹' W)).ι)
    (by rw [DenseRange, range_red]; exact dense_preimage hg hd) z
  have := hv.domain.locallyFiniteExpansion.scheme
  obtain ⟨A,d,l,t,gen,cent⟩ := local_domain hb
  refine ⟨A,d,l, g.app t, (f ≫ pb.snd q u).app t, ?_, ?_, ?_⟩
  · exact congrArg (fun k : _ ⟶ O ↦ Space.Hom.app k (f.app t)) p.w
  · rw [← ptMap_point, gen]
    exact (range_red (ptMap g ⁻¹' W)).le ⟨b,rfl⟩
  · rw [← ptMap_point, cent, ← ptMap_comp]

lemma Angle.zero (ho : Charted O) (hu : PQPChart u) (hs : Function.Surjective (ptMap u))
    (hw : IsOpen U) (sm : Slim Uᶜ n) (hx : Charted X)
    (hd : Dense (ptMap q ⁻¹' U)) (hD : Disjoint (ptMap q ⁻¹' U) D.zeros)
    (h : Angle n u U q D E 0) :
    Slim (ptMap q '' (D.zeros ∩ E.zeros)) (n-1) := by
  apply dimSet_le_iff.mpr
  rintro _ ⟨x,⟨a,b⟩,rfl⟩
  have hu' : ptMap q x ∈ Uᶜ := fun hx ↦ Set.disjoint_left.mp hD hx a
  rw [lt_step, sub_add_cancel]
  apply (dimSet_le_iff.mp sm _ hu').lt_of_ne
  intro d
  obtain ⟨A,_,_,y,t,e,g,rfl⟩ := witness ho hx hu hs (hw.preimage (continuous_ptMap q)) hd q x
  obtain ⟨_,_,_,_,_,_⟩ := h y t e g d a b
  omega

variable [SplitAPI k]

lemma Angle.dance (ho : Charted O) (hu : PQPChart u) (hs : Function.Surjective (ptMap u))
    (hw : IsOpen U) (sm : Slim Uᶜ n) (hx : Charted X) (ha : G.Airy)
    (hd : Dense (ptMap q ⁻¹' U)) (hD : Disjoint (ptMap q ⁻¹' U) D.zeros)
    (hE : Disjoint (ptMap q ⁻¹' U) E.zeros)
    (h : Angle n u U q D E N) :
    Dance n U q D E := by
  induction N generalizing X with
  | zero => exact .tiny (h.zero ho hu hs hw sm hx hd hD)
  | succ N ih =>
    obtain ⟨Y,p,P,A,B,C,hy,hp,hi,d,a,b,ne⟩ := SplitAPI.split hx ha _
      (hw.preimage (continuous_ptMap q)) hd D E hD hE
    have eq : ptMap p ⁻¹' (ptMap q ⁻¹' U) = ptMap (p ≫ q) ⁻¹' U := by ext; simp
    rw [eq] at d
    have a' := hD.preimage (ptMap p)
    have b' := hE.preimage (ptMap p)
    rw [eq, ← D.zeros_pull P.map, ← a.zeros_eq,Stroke.zeros_mul,
      Set.disjoint_union_right] at a'
    rw [eq, ← E.zeros_pull P.map, ← b.zeros_eq,Stroke.zeros_mul,
      Set.disjoint_union_right] at b'
    have ha' := (Cart.action P).airy ha
    exact .split P hy hp hi d a b ne
      (ih hy ha' d a'.1 a'.2 (h.step a b ne))
      (ih hy ha' d b'.1 b'.2 (Angle.step h.symm b a ne.symm))

lemma dances : Dances k := by
  intro T n J ht dt ha U ho hd D E a b
  obtain ⟨_,u,hu,hs⟩ := ht.atlas
  obtain ⟨N,h⟩ := start ht dt hu ho hd a b
  have sm := Slim.of_dense ht dt ho.isClosed_compl (by rwa [compl_compl])
  have e : ptMap (𝟙 T) ⁻¹' U = U := by ext; simp
  exact h.dance ht hu hs ho sm ht ha (e.symm ▸ hd) (e.symm ▸ a) (e.symm ▸ b)

end Cup.Recipe
end OAI.NumberTheory.Langlands.AG
