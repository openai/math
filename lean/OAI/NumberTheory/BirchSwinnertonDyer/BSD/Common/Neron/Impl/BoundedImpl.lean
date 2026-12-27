module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Log
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Splitter.Splitter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic.TopGroup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalOpenUnits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MapTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Proofs for bounded subgroups

Discrete quotients of local points of semiabelian varieties are
finitely generated, by reduction to split tori and abelian varieties.
Applying to the quotient by any compact open subgroup yields
compactness of the bounded subgroup. Global boundedness away from
finitely many places follows by spreading to finite type over ℤ.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl
open CategoryTheory Filter Function Topology
open scoped Analytic

/-! ## Topological preliminaries -/

section

variable (A B C : Type) [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup B] [TopologicalSpace B] [AddCommGroup C] [TopologicalSpace C]

def DiscreteFG : Prop :=
  ∀ U : AddSubgroup A, IsOpen (U : Set A) → Module.Finite ℤ (A ⧸ U)

lemma DiscreteFG.of_fg [Module.Finite ℤ A] : DiscreteFG A :=
  fun U _ => Module.Finite.of_surjective
    (QuotientAddGroup.mk' U).toIntLinearMap (QuotientAddGroup.mk'_surjective U)

variable {A B C}

lemma DiscreteFG.extension (ha : DiscreteFG A) (hc : DiscreteFG C)
    {i : A →+ B} {j : B →+ C} (hex : Exact i j)
    (hi : Continuous i) (hj : IsOpenMap j) : DiscreteFG B := by
  intro U hU
  let V := U.comap i
  let W := U.map j
  have := ha V (hU.preimage hi)
  have := hc W (hj _ hU)
  let f := (QuotientAddGroup.map V U i le_rfl).toIntLinearMap
  let g := (QuotientAddGroup.map U W j (fun x hx => ⟨x,hx,rfl⟩)).toIntLinearMap
  refine Module.Finite.of_exact (f := f) (g := g.rangeRestrict) ?_ g.surjective_rangeRestrict
  intro b
  constructor
  · induction b using QuotientAddGroup.induction_on with
    | _ x =>
      intro hx
      have : j x ∈ W := (QuotientAddGroup.eq_zero_iff _).mp (congrArg Subtype.val hx)
      obtain ⟨u,hu,h⟩ := this
      obtain ⟨a,ha'⟩ := (hex (x-u)).mp (by rw [map_sub, h, sub_self])
      exact ⟨a, QuotientAddGroup.eq_iff_sub_mem.mpr (by rw [ha']; simpa using U.neg_mem hu)⟩
  · rintro ⟨a,rfl⟩
    induction a using QuotientAddGroup.induction_on with
    | _ x =>
      exact Subtype.ext (congrArg (QuotientAddGroup.mk' W) (hex.apply_apply_eq_zero x))

variable [IsTopologicalAddGroup A]

lemma DiscreteFG.compact [CompactSpace A] : DiscreteFG A := by
  intro U hU
  have := U.quotient_finite_of_isOpen hU
  exact Module.Finite.of_finite

lemma DiscreteFG.of_ker (f : A →+ B) [DiscreteTopology B] [Module.Finite ℤ B]
    (h : IsCompact (f.ker : Set A)) : DiscreteFG A := by
  have := isCompact_iff_compactSpace.mp h
  exact DiscreteFG.extension (i := f.ker.subtype) (j := f) .compact (of_fg B)
    (by intro x; simp) continuous_subtype_val (fun _ _ => isOpen_discrete _)

omit [IsTopologicalAddGroup A] in
lemma ker_eq_part [DiscreteTopology B] [IsAddTorsionFree B]
    (f : A →+ B) (hf : Continuous f) (hc : IsCompact (f.ker : Set A)) :
    f.ker = compactPart A := by
  refine le_antisymm (le_compactPart hc) (iSup₂_le fun V hV => ?_)
  have : Finite (V.map f) := (hV.image hf).finite_of_discrete
  intro x hx
  change f x = 0
  have y : (⟨f x, ⟨x,hx,rfl⟩⟩ : V.map f) = 0 := by
    exact (nsmul_eq_zero_iff.mp card_nsmul_eq_zero').resolve_right Nat.card_pos.ne'
  exact congrArg Subtype.val y

lemma DiscreteFG.conclusions (h : DiscreteFG A)
    (U : AddSubgroup A) (ho : IsOpen (U : Set A)) (hc : IsCompact (U : Set A)) :
    IsOpen (compactPart A : Set A) ∧ IsCompact (compactPart A : Set A) ∧
      Module.Finite ℤ (A ⧸ compactPart A) ∧ Module.Free ℤ (A ⧸ compactPart A) := by
  have op : IsOpen (compactPart A : Set A) := AddSubgroup.isOpen_mono (le_compactPart hc) ho
  have := h U ho
  have hd : DiscreteTopology (A ⧸ U) := QuotientAddGroup.discreteTopology_iff.mpr ho
  let T := Submodule.torsion ℤ (A ⧸ U)
  let q := QuotientAddGroup.mk' U
  let f := T.mkQ.toAddMonoidHom.comp q
  have surj : Surjective f := T.mkQ_surjective.comp (QuotientAddGroup.mk'_surjective _)
  have fin : (T : Set (A ⧸ U)).Finite := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  have compact : IsCompact (f.ker : Set A) := by
    have e : (f.ker : Set A) = ⋃ x ∈ (T : Set (A ⧸ U)), {a | q a = x} := by
      ext a
      change T.mkQ (q a) = 0 ↔ _
      simp
    rw [e]
    refine fin.isCompact_biUnion fun x _ => ?_
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective U x
    exact (show {a | q a = q b} = (Homeomorph.subRight b) ⁻¹' (U : Set A)
      from Set.ext fun _ => QuotientAddGroup.eq_iff_sub_mem).symm ▸
        (Homeomorph.subRight b).isCompact_preimage.mpr hc
  have : DiscreteTopology ((A ⧸ U) ⧸ T) := QuotientAddGroup.discreteTopology_iff.mpr (isOpen_discrete _)
  have : Module.Finite ℤ ((A ⧸ U) ⧸ T) :=
    Module.Finite.of_surjective T.mkQ T.mkQ_surjective
  have : Module.IsTorsionFree ℤ ((A ⧸ U) ⧸ T) := Submodule.QuotientTorsion.instIsTorsionFree
  have : IsAddTorsionFree ((A ⧸ U) ⧸ T) := .of_isTorsionFree ℤ _
  have : Module.Free ℤ ((A ⧸ U) ⧸ T) := Module.free_of_finite_type_torsion_free'
  have ker : f.ker = compactPart A :=
    ker_eq_part f ((continuous_of_discreteTopology (f := ⇑T.mkQ)).comp
      QuotientAddGroup.continuous_mk) compact
  refine ⟨op, ker ▸ compact, h _ op, ?_⟩
  rw [← ker]
  exact Module.Free.of_equiv
    (QuotientAddGroup.quotientKerEquivOfSurjective f surj).symm.toIntLinearEquiv

variable (A) in
lemma compact_open [T2Space A] [LocallyCompactSpace A] [TotallyDisconnectedSpace A] :
    ∃ U : AddSubgroup A, IsOpen (U : Set A) ∧ IsCompact (U : Set A) := by
  obtain ⟨k,hk,h0⟩ := exists_compact_mem_nhds (0 : A)
  obtain ⟨s,hs,s0,hsk⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp h0
  change IsClopen s at hs
  have hc := hk.of_isClosed_subset hs.1 hsk
  let P (x : A) := ∀ y ∈ s, x + y ∈ s
  have ha {x z} (hx : P x) (hz : P z) : P (x + z) :=
    fun y hy => (add_assoc x z y).symm ▸ hx _ (hz y hy)
  let U : AddSubgroup A :=
    { carrier := {x | P x ∧ P (-x)}
      zero_mem' := by simp [P]
      add_mem' := fun hx hz => ⟨ha hx.1 hz.1, by rw [neg_add]; exact ha hx.2 hz.2⟩
      neg_mem' := fun hx => ⟨hx.2, by rw [neg_neg]; exact hx.1⟩ }
  have hp : ∀ᶠ x in 𝓝 (0 : A), P x := by
    obtain ⟨u,v,hu,_,h₀,hv,h⟩ := generalized_tube_lemma
      (isCompact_singleton (x := 0)) hc (hs.2.preimage continuous_add)
      (by rintro ⟨x,y⟩ ⟨hx,hy⟩; change x = 0 at hx; simpa [hx])
    exact (eventually_mem_set.mpr (hu.mem_nhds (h₀ rfl))).mono
      (fun x hx y hy => h (a := (x,y)) ⟨hx,hv hy⟩)
  have ht : Tendsto Neg.neg (𝓝 (0 : A)) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : A)
  have ho := U.isOpen_of_mem_nhds (hp.and (ht.eventually hp))
  exact ⟨U, ho, hc.of_isClosed_subset (U.isClosed_of_isOpen ho)
    (fun x hx => by simpa using hx.1 _ s0)⟩

end

/-! ## Split tori -/

open GS

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

section

variable {ι : Type} [Finite ι]

def ordMap : (splitTorus F ι).pts F →+ (ι → ℤ) where
  toFun x i := (LocalFld.ord F (Additive.toMul (x i))).toAdd
  map_zero' := funext fun _ => congrArg _ (map_one (LocalFld.ord F))
  map_add' _ _ := funext fun _ => congrArg _ (map_mul (LocalFld.ord F) _ _)

lemma ord_ker (x : (splitTorus F ι).pts F) :
    x ∈ ordMap.ker ↔ ∀ i, ‖(Additive.toMul (x i) : Fˣ).val‖ = 1 :=
  funext_iff.trans (forall_congr' fun _ => LocalFld.ord_eq_one F)

variable (F ι)

lemma ord_cont : Continuous (ordMap (F := F) (ι := ι)) := by
  exact continuous_pi fun i => continuous_toAdd.comp ((LocalFld.continuous_ord F).comp
    ((Gm.homeo _).continuous.comp ((piπ (fun _ : ι => Gm F) i).continuous_app (.id F))))

lemma compact_ord : IsCompact ((ordMap (F := F) (ι := ι)).ker : Set ((splitTorus F ι).pts F)) := by
  let T := splitTorus (LocalInt F) ι
  let a := algebraMap (LocalInt F) F
  let f : T.pts (LocalInt F) →+ (splitTorus F ι).pts F := T.map (g := a) a rfl
  have hf : Continuous f := T.continuous_map a rfl continuous_subtype_val
  suffices ordMap.ker = f.range by
    rw [this]
    exact isCompact_range hf
  have h (x : (splitTorus F ι).pts F) :
      x ∈ ordMap.ker ↔ ∀ i, Additive.toMul (x i) ∈ (Units.map a.toMonoidHom).range := by
    unfold a
    rw [← LocalFld.ker_ord]
    exact funext_iff
  ext x
  rw [h]
  constructor
  · intro hx
    choose y hy using hx
    exact ⟨fun i => Additive.ofMul (y i), funext fun i => congrArg Additive.ofMul (hy i)⟩
  · rintro ⟨x,rfl⟩ i
    exact ⟨Additive.toMul (x i), rfl⟩

lemma fg_splitTorus : DiscreteFG ((splitTorus F ι).pts F) :=
  .of_ker ordMap (compact_ord F ι)

variable {F ι}

/-- The bounded subgroup in a split torus is exactly the unit points. -/
public theorem mem_bounded_splitTorus (x : (splitTorus F ι).pts F) :
    x ∈ (splitTorus F ι).bounded ↔ ∀ i, ‖(Additive.toMul (x i) : Fˣ).val‖ = 1 := by
  rw [bounded, ← ker_eq_part ordMap (ord_cont F ι) (compact_ord F ι)]
  exact ord_ker x

public theorem mem_bounded_Gm (x : (Gm F).pts F) :
    x ∈ (Gm F).bounded ↔ ‖(Additive.toMul x : Fˣ).val‖ = 1 := by
  let u := piLift (fun _ : Unit => 𝟙 (Gm F))
  let v := piπ (fun _ : Unit => Gm F) ()
  have h := mem_bounded_splitTorus (u.onPts _ x)
  exact ⟨fun hx => h.mp (u.bounded ⟨x,hx⟩).property (),
    fun hx => (v.bounded ⟨_, h.mpr (fun _ => hx)⟩).property⟩

end

/-! ## Semiabelian local points -/

lemma ses_open {X Y Z : GS F} {i : X ⟶ Y} {j : Y ⟶ Z} (h : SmoothExact i j) :
    IsOpenMap (j.onPts F) :=
  have : AlgebraicGeometry.Smooth j.space.scheme.left := h.smooth
  j.space.isOpenMap_app _

public theorem bounded_eq_top_of_isAV (W : GS F) [W.IsAV] :
    W.bounded = ⊤ := bounded_eq_top

variable (G : GS F)

lemma fg_pts_split [G.IsSplitSemiAV] : DiscreteFG (G.pts F) := by
  obtain ⟨T, X, i, j, hT, h⟩ := IsSplitSemiAV.exists_split_extension (G := G)
  obtain ⟨m,⟨e⟩⟩ := hT.split
  refine DiscreteFG.extension (i := (e.inv ≫ i).onPts F)
    (fg_splitTorus F _) .compact ?_ ((e.inv ≫ i).continuous_app _) (ses_open h)
  intro y
  refine (h.exact _ y).trans ?_
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := (isoPt e.symm _).surjective x
    exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_, rfl⟩

variable [G.IsSemiAV]

lemma fg_pts : DiscreteFG (G.pts F) := by
  obtain ⟨E,_,_,_,_,_,_⟩ := Splitter.exists_extension G
  let H := G.bc (algebraMap F E)
  obtain ⟨U,ho,hc⟩ := compact_open (H.pts E)
  have := fg_pts_split H U ho
  have : DiscreteTopology (H.pts E ⧸ U) := QuotientAddGroup.discreteTopology_iff.mpr ho
  let f : G.pts F →+ H.pts E := G.extend F E
  have hf : IsClosedEmbedding f :=
    G.isClosedEmbedding_map _ _ (algebraMap_isometry F E).isClosedEmbedding
  refine .of_ker ((QuotientAddGroup.mk' U).comp f) ?_
  convert! hf.isCompact_preimage hc using 1
  exact Set.ext fun _ => QuotientAddGroup.eq_zero_iff _

lemma bounded_conclusions :
    IsOpen (G.bounded : Set (G.pts F)) ∧ IsCompact (G.bounded : Set (G.pts F)) ∧
    Module.Finite ℤ (G.pts F ⧸ G.bounded) ∧ Module.Free ℤ (G.pts F ⧸ G.bounded) := by
  obtain ⟨U, ho, hc⟩ := compact_open (G.pts F)
  exact (fg_pts G).conclusions U ho hc

public theorem isOpen_bounded : IsOpen (G.bounded : Set (G.pts F)) :=
  (bounded_conclusions G).1

public theorem isCompact_bounded : IsCompact (G.bounded : Set (G.pts F)) :=
  (bounded_conclusions G).2.1

public theorem fg_quot_bounded : Module.Finite ℤ (G.pts F ⧸ G.bounded) :=
  (bounded_conclusions G).2.2.1

public theorem free_quot_bounded : Module.Free ℤ (G.pts F ⧸ G.bounded) :=
  (bounded_conclusions G).2.2.2

public theorem mem_bounded_baseChange {L : Type} [NontriviallyNormedField L] [LocalFld L]
    (f : F →+* L) (hf : Continuous f) (x : G.pts F) :
    G.map (g := f) f rfl x ∈ (G.bc f).bounded ↔ x ∈ G.bounded := by
  have h : IsProperMap f := by
    refine isProperMap_iff_tendsto_cocompact.mpr ⟨hf,?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have he : Tendsto f (𝓝[≠] 0) (𝓝[≠] 0) := by
      have hm : Set.MapsTo f {0}ᶜ {0}ᶜ := fun _ hx => (map_ne_zero f).mpr hx
      simpa using (hf.continuousWithinAt (x := 0)).tendsto_nhdsWithin hm
    simpa [Function.comp_def] using
      tendsto_inv₀_nhdsNE_zero.comp (he.comp tendsto_inv₀_cobounded')
  let u := G.map (g := f) (f := .id F) f rfl
  have hu : IsClosedEmbedding u := G.isClosedEmbedding_map f rfl
    (.of_continuous_injective_isClosedMap hf f.injective h.isClosedMap)
  have le : (G.bc f).bounded.comap u ≤ G.bounded :=
    le_bounded (hu.isCompact_preimage (isCompact_bounded (G.bc f)))
  exact ⟨fun hx => le hx, fun hx => (G.boundedBaseChange f hf ⟨x,hx⟩).property⟩

variable {X Y Z : GS F} [Y.IsSemiAV] {i : X ⟶ Y} {j : Y ⟶ Z}

public theorem mem_bounded_iff [X.IsSemiAV] (h : SmoothExact i j) (x : X.pts F) :
    i.app _ x ∈ Y.bounded ↔ x ∈ X.bounded := by
  let f := i.onPts F
  have hc : IsClosed (f.range : Set (Y.pts F)) := by
    have e : f.range = (j.onPts F).ker := AddSubgroup.ext fun y => (h.exact _ y).symm
    rw [e]
    exact isClosed_eq (j.continuous_app _) continuous_const
  have : LocallyCompactSpace f.range := hc.locallyCompactSpace
  have hi : Function.Injective f.rangeRestrict := fun _ _ e =>
    h.injective _ (congrArg Subtype.val e)
  have hc' : Continuous f.rangeRestrict := (i.continuous_app _).subtype_mk _
  have hs : Surjective f.rangeRestrict := f.rangeRestrict_surjective
  have ho := f.rangeRestrict.isOpenMap_of_sigmaCompact hs hc'
  have he : IsClosedEmbedding f := hc.isClosedEmbedding_subtypeVal.comp
    ((Equiv.ofBijective _ ⟨hi,hs⟩).toHomeomorphOfContinuousOpen hc' ho).isClosedEmbedding
  have le : Y.bounded.comap f ≤ X.bounded :=
    le_bounded (he.isCompact_preimage (isCompact_bounded Y))
  exact ⟨fun hx => le hx, fun hx => (i.bounded ⟨x,hx⟩).property⟩

public theorem finite_coker_bounded [Z.IsSemiAV] (h : SmoothExact i j) :
    Finite (Z.bounded ⧸ j.bounded.range) := by
  have := isCompact_iff_compactSpace.mp (isCompact_bounded Z)
  have e : (j.bounded.range : Set Z.bounded) =
      Subtype.val ⁻¹' ((j.onPts F) '' (Y.bounded : Set (Y.pts F))) := Set.ext fun _ => by
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,y.property,rfl⟩
    · rintro ⟨y,hy,eq⟩
      exact ⟨⟨y,hy⟩,Subtype.ext eq⟩
  apply AddSubgroup.quotient_finite_of_isOpen
  rw [e]
  exact (ses_open h _ (isOpen_bounded Y)).preimage continuous_subtype_val

/-! ## Almost-everywhere boundedness -/

variable {K : Type} [Field K] [NumberField K] [Places K]

lemma eventually_integral {R : Type} [CommRing R] [Algebra.FiniteType ℤ R]
    (f : R →+* K) : ∀ᶠ v : FPlace K in cofinite,
      ∃ g : R →+* LocalInt v.Completion,
        (algebraMap _ v.Completion).comp g = (algebraMap K v.Completion).comp f := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := R)
  filter_upwards [eventually_all.mpr (fun x : s => FPlace.eventually_norm_le_one (f x))] with v hv
  let g := (algebraMap K v.Completion).comp f
  let S := (localSubring v.Completion).toSubring.comap g
  let A : Subalgebra ℤ R := { S with algebraMap_mem' := fun z => intCast_mem S z }
  have h : ⊤ ≤ A := hs ▸ Algebra.adjoin_le (fun x hx => hv ⟨x,hx⟩)
  exact ⟨g.codRestrict (localSubring _) (fun x => h (show x ∈ _ from trivial)), rfl⟩

public theorem eventually_mem_bounded (W : GS K) [W.FiniteType] (x : W.pts K) :
    ∀ᶠ v : FPlace K in cofinite,
      W.extend K v.Completion x ∈ (W.bc (algebraMap K v.Completion)).bounded := by
  obtain ⟨R,hR,M,hM,⟨e⟩⟩ := W.descend_fg ℤ W.space_fp_of_finiteType
  have := R.fg_iff_finiteType.mp hR
  have := M.finiteType_of_space_fp hM
  obtain ⟨y,rfl⟩ := (isoPt e (.id K)).surjective x
  obtain ⟨c,hc⟩ := M.space.exists_affChart_contains (f := algebraMap R K) y
  obtain ⟨f,hf,rfl⟩ := c.exists_lift hc
  have : Algebra.FiniteType ℤ c.S := by
    have : AlgebraicGeometry.LocallyOfFiniteType M.space.scheme.hom :=
      inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType M.scheme.hom)
    apply RingHom.finiteType_algebraMap.mp
    rw [Subsingleton.elim (algebraMap ℤ c.S) (c.a.comp (algebraMap ℤ R))]
    exact c.finiteType.comp (RingHom.finiteType_algebraMap.mpr inferInstance)

  filter_upwards [eventually_integral f] with v hv
  obtain ⟨g,hg⟩ := hv
  let a := algebraMap K v.Completion
  let b := algebraMap (LocalInt v.Completion) v.Completion
  have h : b.comp (g.comp c.a) = a.comp (algebraMap R K) :=
    (congrArg (·.comp c.a) hg).trans (congrArg (a.comp ·) hf)
  let u := (e.hom.app a).comp (M.map b h)
  have hu : Continuous u := (e.hom.continuous_app _).comp
    (M.continuous_map b h continuous_subtype_val)
  apply le_bounded (U := u.range) (isCompact_range hu)
  refine ⟨M.map g rfl c.pt, ?_⟩
  refine Eq.trans ?_ (e.hom.naturality (f := .id K) a rfl (M.map f hf c.pt))
  apply congrArg (e.hom.app a)
  change M.map b h (M.map g _ _) = M.map a _ (M.map f _ _)
  rw [M.map_map, M.map_map]
  exact M.map_congr hg _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl
