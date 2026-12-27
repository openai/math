module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UltraPoints
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl

/-!
# Uniform bounds on fibers and components
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

open Filter

namespace Sch

variable {K : Type} [Field K] {X Y : Sch R}

lemma finite_fiber_pt_over {X Y : Sch K} [IsAlgClosed K] [LocallyOfFiniteType X.scheme.hom]
    (u : X ⟶ Y)
    [LocallyQuasiFinite u.scheme.left] [QuasiCompact u.scheme.left]
    (y : Y.pt (.id K)) :
    (u.app _ ⁻¹' {y}).Finite := by
  refine Set.Finite.of_finite_image ?_ support_injective.injOn
  apply (u.scheme.left.finite_preimage_singleton (Y.support y)).subset
  rintro _ ⟨x,(rfl : u.app _ x = _),rfl⟩
  exact (support_app u x).symm

lemma finite_fiber_pt (u : X ⟶ Y) [LocallyQuasiFinite u.scheme.left]
    (hX : X.FP) (hY : Y.FP) (a : R →+* K) (y : Y.pt a) :
    (u.app a ⁻¹' {y}).Finite := by
  have : QuasiCompact (u.scheme.left ≫ Y.scheme.hom) := (Over.w u.scheme) ▸ hX.qc
  have := hY.qs
  have := QuasiCompact.of_comp u.scheme.left Y.scheme.hom
  let i := algebraMap K (AlgebraicClosure K)
  have := (hX.bc (i.comp a)).lfp
  have := prop_bc (@QuasiCompact) u inferInstance (i.comp a)
  have := prop_bc (@LocallyQuasiFinite) u inferInstance (i.comp a)
  have h : (u.app _ ⁻¹' {Y.map (g := i.comp a) i rfl y}).Finite :=
    finite_fiber_pt_over (u.bc (i.comp a)) _
  refine Set.Finite.of_finite_image (h.subset ?_) ((X.map_injective_ff (i := i) ?_ rfl).injOn)
  · rintro _ ⟨x,(rfl : u.app _ x = _),rfl⟩
    exact u.naturality _ _ x
  · exact ff_field i

section Ultra

open Ultra

variable (u : X ⟶ Y) (hX : X.FP) (hY : Y.FP)
    {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)]
include hX hY

private lemma unbounded_ultra (l : Filter ℕ) [l.NeBot]
    (a : ∀ i, R →+* A i) (x : ℕ → ∀ i, X.pt (a i))
    (hy : ∀ m n i, u.app _ (x m i) = u.app _ (x n i))
    (hx : ∀ m n, m ≠ n → ∀ᶠ i in l, x m i ≠ x n i) :
    ∃ y, ¬(u.app (base l a) ⁻¹' {y}).Finite := by
  choose z hz using fun m => PtRep.of_total (l := l) hX (x m)
  have inj : Function.Injective (fun m => (z m).lim) := by
    intro m n e
    by_contra h
    obtain ⟨i,ne,s,t,e'⟩ := ((hx m n h).and (PtRep.val_eq _ _ hX e)).exists
    exact ne ((hz m i s).symm.trans (e'.trans (hz n i t)))
  refine ⟨u.app _ (z 0).lim,fun h => (Set.infinite_range_of_injective inj) (h.subset ?_)⟩
  rintro _ ⟨m,rfl⟩
  change u.app _ (z m).lim = _
  rw [← PtRep.lim_app, ← PtRep.lim_app]
  apply PtRep.lim_eq _ _ hY
  exact Eventually.of_forall fun i s t => by
    change u.app _ ((z m).val i s) = u.app _ ((z 0).val i t)
    rw [hz,hz, hy m 0]

end Ultra

private lemma impossible (u : X ⟶ Y) [LocallyQuasiFinite u.scheme.left]
    (hX : X.FP) (hY : Y.FP)
    {A : ℕ → Type} [∀ i, Field (A i)]
    (a : ∀ i, R →+* A i) (x : ∀ i, Fin (i+1) → X.pt (a i))
    (hy : ∀ i m n, u.app _ (x i m) = u.app _ (x i n))
    (hx : ∀ i, Function.Injective (x i)) : False := by
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop (α := ℕ))
  let p (i n : ℕ) : Fin (i+1) := ⟨min n i, Nat.lt_succ_of_le (min_le_right ..)⟩
  obtain ⟨y,bad⟩ := unbounded_ultra u hX hY (l : Filter ℕ) a
    (fun m i => x i (p i m)) (fun m n i => hy i _ _) (by
      intro m n h
      apply hl
      filter_upwards [eventually_ge_atTop m, eventually_ge_atTop n] with i hm hn
      intro e
      have : min m i = min n i := congrArg Fin.val (hx i e)
      exact h (by simpa [hm,hn] using this))
  let := (Ultra.field (A := A) l fun _ => Field.toIsField _).toField
  exact bad (finite_fiber_pt u hX hY _ y)

/-- Uniform bound on cardinalities of fibers on field-valued points (`finite_fiber_pt`). -/
lemma exists_bound_fiber (u : X ⟶ Y) [LocallyQuasiFinite u.scheme.left]
    (hX : X.FP) (hY : Y.FP) :
    ∃ N, ∀ (K : Type) [Field K] (a : R →+* K) (y : Y.pt a),
      Nat.card (u.app a ⁻¹' {y}) ≤ N := by
  by_contra! bad
  choose A _ a y h using bad
  have hfin (i) := (finite_fiber_pt u hX hY (a i) (y i)).fintype
  let e (i : ℕ) := Classical.choice (
    Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (i+1)) ≤ Fintype.card (u.app (a i) ⁻¹' {y i}) from by
        simpa [Nat.card_eq_fintype_card] using Nat.succ_le_of_lt (h i)))
  refine impossible u hX hY a (fun i m => (e i m).val) (fun i m n =>
    Eq.trans (e i m).property (Eq.symm (e i n).property))
    (fun i => Subtype.val_injective.comp (e i).injective)

/-- Points over a geometric point with dense support (in Y) have supports dense upstairs,
for an open morphism locally of finite type. -/
lemma dense_generic_fiber (u : X ⟶ Y) [LocallyOfFiniteType u.scheme.left]
    [IsAlgClosed K] {a : R →+* K}
    (y : Y.pt a) (hy : ∀ z, Y.support y ⤳ z)
    (hu : IsOpenMap u.scheme.left) :
    DenseRange (fun x : u.app a ⁻¹' {y} => X.support x.val) := by
  apply dense_iff_inter_open.mpr
  rintro V hV ⟨p,hp⟩
  obtain ⟨x,hx,he⟩ := (hy _).mem_open (hu V hV) (Set.mem_image_of_mem _ hp)
  let P : X.OpenSub := .ofOpens ⟨V,hV⟩
  have eP : Set.range P.ι.scheme.left = V := by simp [OpenSub.range_ι, P]
  have : LocallyOfFiniteType (P.ι ≫ u).scheme.left := by
    rw [scheme_comp, Over.comp_left]; infer_instance
  obtain ⟨q,rfl⟩ := eP.symm ▸ hx
  obtain ⟨x,h⟩ := (range_app_ac (P.ι ≫ u) y).mpr ⟨q,by simp only [scheme_comp,
    Over.comp_left, Scheme.Hom.comp_apply, he]⟩
  refine ⟨_,?_, ⟨P.ι.app _ x,h⟩,rfl⟩
  change X.support (P.ι.app a x) ∈ V
  rw [← eP, support_app]
  exact Set.mem_range_self _

def FiberDensity (X : Sch R) (N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] (a : R →+* K),
    ∃ (I : Type) (_ : Finite I) (p : I → (X.bc a).scheme.left),
      Nat.card I ≤ N ∧ DenseRange p

lemma FiberDensity.bc {N} (h : X.FiberDensity N) (b : R →+* S) :
    (X.bc b).FiberDensity N :=
  fun K _ a => h K (a.comp b)

/-- A uniform bound on numbers of irreducible components
for an étale scheme over a scheme with irreducible geometric fibers (fp schemes). -/
lemma exists_fiberDensity_etale (u : X ⟶ Y) [Etale u.scheme.left]
    (hX : X.FP) (hY : Y.FP)
    (hir : ∀ (K : Type) [Field K] (a : R →+* K), IrreducibleSpace (Y.bc a).scheme.left) :
    ∃ N, X.FiberDensity N := by
  have := Krull.lqf_unramified u.scheme.left
  obtain ⟨N,hN⟩ := exists_bound_fiber u hX hY
  refine ⟨N, fun K _ a => ?_⟩
  have := hir K a
  have := prop_bc (@Etale) u inferInstance a
  have := Krull.lqf_unramified (u.bc a).scheme.left
  obtain ⟨L,_,_,b,y,e⟩ := exists_support_ac (genericPoint (Y.bc a).scheme.left)
  refine ⟨(u.bc a).app b ⁻¹' {y}, (finite_fiber_pt (u.bc a) (hX.bc a) (hY.bc a) b y).to_subtype,
    _, hN L (b.comp a) y, dense_generic_fiber _ y (e.symm ▸ genericPoint_specializes)
      (u.bc a).scheme.left.isOpenMap⟩

lemma IsCover.exists_fiberDensity {I : Type} [Fintype I] {Z : I → Sch R}
    {u : ∀ i, Z i ⟶ X} (h : IsCover u) (hd : ∀ i, ∃ N, (Z i).FiberDensity N) :
    ∃ N, X.FiberDensity N := by
  choose N hN using hd
  refine ⟨∑ i, N i, fun K _ a => ?_⟩
  choose J _ p hp hdense using fun i => hN i K a
  refine ⟨Σ i, J i, inferInstance, fun ij => ((u ij.1).bc a).scheme.left (p ij.1 ij.2),
    ?_, dense_iff_inter_open.mpr ?_⟩
  · rw [Nat.card_sigma]
    exact Finset.sum_le_sum fun i _ => hp i
  rintro V hV ⟨x,hx⟩
  obtain ⟨i,y,rfl⟩ := (h.bc a).covers x
  obtain ⟨-,hj,j,rfl⟩ := dense_iff_inter_open.mp (hdense i) _
    (hV.preimage ((u i).bc a).scheme.left.continuous) ⟨y,hx⟩
  exact ⟨_,hj,⟨i,j⟩,rfl⟩

lemma fp_affineSpace (ι : Type) [Finite ι] : (affineSpace R ι).FP := by
  have := IsAffine.of_isIso (inv ((affineSpace R ι).probe (AffineSpace.generic R ι)))
  exact ⟨inferInstance,inferInstance,inferInstance⟩

lemma irreducible_affineSpace (ι : Type) :
    IrreducibleSpace (affineSpace K ι).scheme.left :=
  let f := (affineSpace K ι).probe (AffineSpace.generic K ι)
  f.surjective.irreducibleSpace f.continuous

/-- For a quasi-compact smooth scheme, a uniform bound on minimum size of a finite
dense set on all fibers over all fields. -/
lemma exists_fiberDensity (X : Sch R)
    [Smooth X.scheme.hom] [QuasiCompact X.scheme.hom] :
    ∃ N, X.FiberDensity N := by
  have aux (p : X.scheme.left) :
      ∃ c : X.AffChart, p ∈ c.opens ∧ ∃ N, (spec c.a).FiberDensity N := by
    obtain ⟨K,_,a,x,rfl⟩ := exists_support_field p
    obtain ⟨c,n,v,hx,_⟩ := X.exists_etale_chart x
    exact ⟨c,(c.contains_iff x).mp hx, exists_fiberDensity_etale (c.toAffine v)
      (fp_spec _ c.finitePresentation) (fp_affineSpace _) (fun _ _ _ => irreducible_affineSpace _)⟩
  choose c hc hd using aux
  obtain ⟨t,ht⟩ := (show IsAtlas c from fun p => ⟨p,hc p⟩).exists_finite
  have cov : IsCover (fun i : t => (c i).hom) :=
    ⟨fun _ => inferInstance, fun p => by
      obtain ⟨i,hi⟩ := ht p
      exact ⟨i,by rw [AffChart.range_hom]; exact hi⟩⟩
  exact cov.exists_fiberDensity (fun i => hd i)

end Sch

namespace ComponentBound

open ConnectedComponents

variable {X : Type} [TopologicalSpace X] {N : ℕ}

def Bound (X : Type) [TopologicalSpace X] (N : ℕ) : Prop :=
  Finite (ConnectedComponents X) ∧ Nat.card (ConnectedComponents X) ≤ N

lemma of_dense {I : Type} [Finite I] {p : I → X}
    (hp : DenseRange p) (hN : Nat.card I ≤ N) : Bound X N := by
  have d := surjective_coe.denseRange.comp hp continuous_coe
  have : T1Space (ConnectedComponents X) := ⟨fun x => by
    obtain ⟨y,rfl⟩ := surjective_coe x
    rw [← isQuotientMap_coe.isClosed_preimage, connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent⟩
  have c := (Set.finite_range (ConnectedComponents.mk ∘ p)).isClosed
  have s := Set.range_eq_univ.mp (c.closure_eq.symm.trans d.closure_range)
  exact ⟨Finite.of_surjective _ s,(Nat.card_le_card_of_surjective _ s).trans hN⟩

private lemma pow_factorial {I : Type} [Finite I] (e : Equiv.Perm I)
    (h : Nat.card I ≤ N) : e ^ N.factorial = 1 := by
  classical
  let _ := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨m,hm⟩ := Nat.factorial_dvd_factorial h
  rw [hm, ← Fintype.card_perm, ← Nat.card_eq_fintype_card, pow_mul, pow_card_eq_one', one_pow]

lemma orbit (h : Bound X N) {f : X → X} (hc : Continuous f) (hs : Function.Surjective f)
    (x : ℕ → X) (hx : ∀ n, f (x n) = x (n+1)) :
    x N.factorial ∈ connectedComponent (x 0) := by
  have := h.1
  have s := hc.connectedComponentsMap_surjective hs
  let e : Equiv.Perm (ConnectedComponents X) :=
    Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr s,s⟩
  have hpow (n : ℕ) : (e ^ n) (mk (x 0)) = mk (x n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, ← hx]
      exact hc.connectedComponentsMap_mk (x n)
  specialize hpow N.factorial
  rw [pow_factorial e h.2, Equiv.Perm.one_apply] at hpow
  rw [coe_eq_coe.mp hpow]
  exact mem_connectedComponent

end ComponentBound

lemma Sch.FiberDensity.bound {X : Sch R} {N} (h : X.FiberDensity N)
    {K : Type} [Field K] (a : R →+* K) :
    ComponentBound.Bound (X.bc a).scheme.left N := by
  obtain ⟨_,_,_,hN,hp⟩ := h K a
  exact ComponentBound.of_dense hp hN

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
