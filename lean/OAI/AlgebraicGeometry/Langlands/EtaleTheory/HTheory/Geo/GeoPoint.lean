module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geometry
import OAI.NumberTheory.Langlands.AG.Geom
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.ImClosed
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.AG.QIdealDescent

/-! # Rational points and discrete loci -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo
open CategoryTheory NumberTheory.Langlands.AG Space QIdeal

variable {K : Type} [Field K] {X Y : Over (spec K)}

lemma raw_w (x : basePt K ⟶ X) : raw x ≫ X.hom = 𝟙 _ := Over.w x

def origin (K : Type) [Field K] : (spec K).Pt :=
  (ptSpec (.of ℤ K)).symm (⊥ : PrimeSpectrum K)

lemma origin_sub (K : Type) [Field K] : Subsingleton (spec K).Pt := by
  constructor
  intro x y
  apply (ptSpec _).injective
  exact Subsingleton.elim (α := PrimeSpectrum K) _ _

attribute [local instance] origin_sub

def loc (x : basePt K ⟶ X) : X.left.Pt := ptMap (raw x) (origin K)

lemma range_raw (x : basePt K ⟶ X) : Set.range (ptMap (raw x)) = {loc x} := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    rw [Subsingleton.elim s (origin K)]
    rfl
  · rintro rfl
    exact ⟨_, rfl⟩

lemma point_closed (hs : Separated X.hom) (x : basePt K ⟶ X) : ClosedImm (raw x) :=
  ClosedImm.of_comp (by rw [raw_w]; exact ClosedImm.of_isIso _) hs

lemma point_defines (hs : Separated X.hom) (x : basePt K ⟶ X) :
    (ptIdeal x).Defines x.left :=
  imIdeal.defines (point_closed hs x)

lemma point_vanishing (hs : Separated X.hom) (x : basePt K ⟶ X) :
    (ptIdeal x).vanishing = {loc x} :=
  (point_defines hs x).pt_range.symm.trans (range_raw x)

variable [IsAlgClosed K]

lemma point (hx : LocallyFiniteType X.hom) (hne : Nonempty X.left.Pt) :
    Nonempty (basePt K ⟶ X) := by
  obtain ⟨a, ha⟩ := hx.exists_lift_geom (𝟙 _) (origin K) ⟨hne.some, Subsingleton.elim ..⟩
  exact ⟨Over.homMk a ha⟩

lemma loc_injective (hs : Separated X.hom) : Function.Injective (loc (X := X)) := by
  intro x y e
  have l := (point_closed hs x).finiteMap.proper.finiteType.locallyFiniteType
  obtain ⟨a, ha⟩ := l.exists_lift_geom (raw y) (origin K)
    ⟨origin K, e⟩
  have w : a = 𝟙 _ := by
    calc a = a ≫ raw x ≫ X.hom := by rw [raw_w, Category.comp_id]
         _ = _ := by rw [← Category.assoc, ha, raw_w]
  exact Over.OverMorphism.ext (show raw x = raw y by rw [← ha, w, Category.id_comp])

lemma point_disjoint (hs : Separated X.hom) {x y : basePt K ⟶ X} (hne : x ≠ y) :
    Disjoint (ptIdeal x).vanishing (ptIdeal y).vanishing := by
  rw [point_vanishing hs, point_vanishing hs]
  exact Set.disjoint_singleton.mpr ((loc_injective hs).ne hne)

omit [IsAlgClosed K] in
lemma point_good (hx : CSP X) {d : ℕ} (hd : 0 < d)
    (hxd : dim X.left = d) (x : basePt K ⟶ X) :
    (ptIdeal x).good.Nonempty := by
  rw [good, point_vanishing hx.proper.separated]
  by_contra hn
  let : Unique X.left.Pt := ⟨⟨loc x⟩, fun t => by_contra fun h => hn ⟨t, h⟩⟩
  rw [dim, Order.krullDim_eq_zero_of_unique] at hxd
  exact (Nat.cast_pos.mpr hd).ne hxd

lemma point_open (hx : LocallyFiniteType X.hom) {s : Set X.left.Pt} (hs : IsOpen s)
    (hn : s.Nonempty) : ∃ x, loc x ∈ s := by
  let j := (X.left.onSet s).ι
  let U := Over.mk (j ≫ X.hom)
  rw [← range_ptMap_onSet s] at hn
  obtain ⟨u⟩ := point (X := U) (((openImm_onSet hs).locally _).comp hx)
    (by obtain ⟨_, v, _⟩ := hn; exact ⟨v⟩)
  refine ⟨u ≫ Over.homMk j rfl, ?_⟩
  exact (range_ptMap_onSet s).subset ⟨loc u, rfl⟩

lemma unram (hx : Proper X.hom) (h : FormallyUnramified X.hom) :
    SP X ∧ Finite (basePt K ⟶ X) ∧
      ∀ n (e : Fin n ≃ (basePt K ⟶ X)), Pieces (fun i => e i) := by
  have ht := hx.finiteType.locallyFiniteType
  have := FormallyUnramified.discrete h ht (Field.toIsField K)
  have cover (t : X.left.Pt) : ∃ x : basePt K ⟶ X, t ∈ Set.range (ptMap (raw x)) := by
    obtain ⟨x, rfl⟩ := point_open ht (isOpen_discrete {t}) (Set.singleton_nonempty _)
    exact ⟨x, origin K, rfl⟩
  have ho (x : basePt K ⟶ X) : OpenImm (raw x) :=
    Diag.cancel OpenImm (by rw [raw_w]; exact OpenImm.of_isIso _) (h.unram_diag ht)
  refine ⟨⟨Locally.of_local ht.representable (fun t => ?_), hx⟩, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := cover t
    exact ⟨_, _, ho x, hx, by rw [raw_w]; exact (OpenImm.of_isIso _).locally _⟩
  · have := (hx.finiteType.quasiCompact.isQuasiCompact (IsAffine.spec _).isQuasiCompact).compact
    have : Finite X.left.Pt := finite_of_compact_of_discrete
    exact Finite.of_injective _ (loc_injective hx.separated)
  · intro n e
    refine ⟨fun i => ho _, fun {i j} hij => ?_, fun t => ?_⟩
    · change Disjoint (Set.range (ptMap (raw _))) (Set.range (ptMap (raw _)))
      rw [range_raw, range_raw]
      exact Set.disjoint_singleton.mpr ((loc_injective hx.separated).ne (e.injective.ne hij))
    · obtain ⟨x, ht⟩ := cover t
      exact ⟨e.symm x, by rw [e.apply_symm_apply]; exact ht⟩

lemma le_prod_iff {U : Space ℤ} {ι : Type} [Fintype ι] (J : QIdeal U) (I : ι → QIdeal U)
    (hd : Pairwise fun i j => Disjoint (I i).vanishing (I j).vanishing) :
    J ≤ ∏ i, I i ↔ ∀ i, J ≤ I i := by
  have eq {A} (x : U A) : (∏ i, I i).val x = ⨅ i, (I i).val x := by
    let f : QIdeal U →* Ideal A := ⟨⟨fun K => K.val x, Ideal.one_eq_top.symm⟩, fun _ _ => rfl⟩
    change f (∏ i, I i) = ⨅ i, f (I i)
    rw [map_prod, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · simp
    intro i _ j _ hij
    apply Ideal.isCoprime_iff_sup_eq.mpr
    by_contra hn
    obtain ⟨m, hm, h⟩ := Ideal.exists_le_maximal _ hn
    have hi : Space.point x ⟨m, inferInstance⟩ ∈ (I i).vanishing := (sup_le_iff.mp h).1
    exact Set.disjoint_left.mp (hd hij) hi (sup_le_iff.mp h).2
  constructor
  · intro h i A x
    exact (h x).trans ((eq x).le.trans (iInf_le _ i))
  · intro h A x
    rw [eq]
    exact le_iInf fun i => h i x

lemma locus {J : QIdeal X.left} {n : ℕ} (hx : SP X)
    (j : Y ⟶ X) (hj : J.Defines j.left)
    (hu : FormallyUnramified Y.hom) (hn : Nat.card (basePt K ⟶ Y) = n) :
    Finite (basePt K ⟶ Y) ∧ PointsLocus J n := by
  have hy := hj.closedImm.finiteMap.proper.comp hx.proper
  rw [Over.w] at hy
  obtain ⟨hs, hf, hp⟩ := unram hy hu
  let e := (Finite.equivFinOfCardEq hn).symm
  specialize hp n e
  refine ⟨hf, ?_, Y, j, hj, hs, fun i => e i, hp⟩
  let x (i : Fin n) := e i ≫ j
  have hi : Function.Injective x := by
    have := hj.mono
    intro a b h
    exact e.injective (Over.OverMorphism.ext ((cancel_mono j.left).mp (congrArg Over.Hom.left h)))
  refine ⟨x, hi, ?_⟩
  rw [← hj.imIdeal_eq]
  refine eq_of_forall_le_iff fun L => ?_
  rw [le_prod_iff, le_imIdeal]
  · constructor
    · intro h i
      rw [ptIdeal, le_imIdeal, show raw (x i) = raw (e i) ≫ j.left from rfl,
        QIdeal.pull_comp, h, pull_bot]
    · intro h
      refine (ZarJoint.of_open hp.openImm hp.cover).fpqc.ideal_ext fun i => ?_
      exact (le_imIdeal (raw (x i)) L).mp (h i)
  · exact fun _ _ hab => point_disjoint hx.proper.separated (hi.ne hab)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo
