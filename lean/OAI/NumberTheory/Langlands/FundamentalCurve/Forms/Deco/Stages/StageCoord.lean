module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages.StageRing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI

/-!
# Bill coordinates at finite deletion stages

For comparison with the bill definition at FC § fm:bill.
Line frame on an allowed deletion vs frame on the pooled localization:
the latter always descends, in the sense of the coordinate tuples used
in the test.

We need only the Access API finite-support property of Coord for
**injective** sub-square maps. Though stage maps needn't be injective,
given finitely many elements in the localization and in the source ring,
the former can be captured from a subalgebra of a stage mapping injectively
into the localization and containing images of the latter.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages

open CategoryTheory Sites Filter

variable {k : Type} [Field k] {R : CommAlgCat.{0} k} {d : Deco R}
    {U : Stages d} {s : U.S}

lemma stabilized (C : Subalgebra k (U.O s)) (hC : C.FG) :
    ∀ᶠ t in atTop, ∃ h : s ≤ t, ∀ x ∈ C.map (U.res h).hom, U.toMer t x = 0 → x = 0 := by
  have := C.fg_iff_finiteType.mp hC
  have := Algebra.FiniteType.isNoetherianRing k C
  let I := RingHom.ker ((U.toMer s).hom.comp C.val)
  obtain ⟨A,hA⟩ := IsNoetherian.noetherian I
  have i : (A : Set C) ⊆ I := hA ▸ Submodule.subset_span
  have : ∀ᶠ t in atTop, ∀ x ∈ (A : Set C), ∃ h : s ≤ t, U.res h x.val = 0 :=
    (eventually_all_finite A.finite_toSet).mpr (fun _ hx => toMer_zero (i hx))
  filter_upwards [eventually_ge_atTop s,this] with t ht ih
  have ker : I ≤ RingHom.ker ((U.res ht).hom.comp C.val) := by
    rw [← hA]
    exact Submodule.span_le.mpr (fun x hx => (ih x hx).choose_spec)
  refine ⟨ht, fun x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := Subalgebra.mem_map.mp hx
  rw [show U.toMer t ((U.res ht).hom y) = U.toMer s y from
    ConcreteCategory.congr_hom (U.res_toMer ht) _]
  exact fun h => ker (show (⟨y,hy⟩ : C) ∈ I from h)

variable (U) in
lemma small_square {a : Set R} (ha : a.Finite) {b : Set d.Mer} (hb : b.Finite) :
    ∀ᶠ t in atTop, ∃ C : Subalgebra k (U.O t),
      a ⊆ C.comap (U.inc t).hom ∧
      b ⊆ Set.range ((U.toMer t).hom.comp C.val) ∧ Function.Injective ((U.toMer t).hom.comp C.val) := by
  obtain ⟨s,h⟩ := ((eventually_all_finite hb).mpr (fun x _ => U.toMer_surj x)).exists
  choose v hv using show ∀ x : b, ∃ y, U.toMer s y = x.val from fun x => h x x.property
  have := hb.fintype
  let g := (U.inc s).hom '' a ∪ Set.range v
  let C := Algebra.adjoin k g
  have hg : g.Finite := (ha.image _).union (Set.finite_range v)
  filter_upwards [stabilized C ⟨hg.toFinset, by rw [hg.coe_toFinset]⟩] with t ht
  obtain ⟨p,hp⟩ := ht
  refine ⟨C.map _, ?_, ?_, (injective_iff_map_eq_zero _).mpr
    (fun x h => Subtype.ext (hp x x.property h))⟩
  · intro x hx
    exact Subalgebra.mem_map.mpr ⟨_, Algebra.subset_adjoin (.inl ⟨x,hx,rfl⟩),
      ConcreteCategory.congr_hom (U.inc_res p) x⟩
  · intro x hx
    have h : v ⟨x,hx⟩ ∈ C := Algebra.subset_adjoin (.inr (Set.mem_range_self _))
    exact ⟨⟨_,Subalgebra.mem_map.mpr ⟨_,h,rfl⟩⟩,
      (ConcreteCategory.congr_hom (U.res_toMer p) _).trans (hv _)⟩

variable [Points k] [Points.AccessAPI k]

public theorem coord_stage {n} {a : BillAtom k n} {p u} (hc : a.Coord d.mer p u) :
    ∀ᶠ s in atTop, ∃ v, a.Coord (U.inc s) p v ∧ (fun j => U.toMer s (v j)) = u := by
  obtain ⟨_,ha,_,hb,h⟩ := hc.finite_supp
  filter_upwards [U.small_square ha hb] with s hs
  obtain ⟨C,hC,hb',hi⟩ := hs
  let A := C.comap (U.inc s).hom
  let f : CommAlgCat.of k A ⟶ CommAlgCat.of k C :=
    CommAlgCat.ofHom (((U.inc s).hom.comp A.val).codRestrict C fun x => x.property)
  let r : CommAlgCat.of k A ⟶ R := CommAlgCat.ofHom A.val
  let t : CommAlgCat.of k C ⟶ U.O s := CommAlgCat.ofHom (Y := U.O s) C.val
  have eq : f ≫ t = r ≫ U.inc s := rfl
  obtain ⟨q,v,hq,eqp,hv⟩ := h f r (t ≫ U.toMer s)
    (by rw [← Category.assoc, eq, Category.assoc, U.inc_toMer])
    Subtype.val_injective hi (fun x hx => ⟨⟨_,hC hx⟩,rfl⟩) hb'
  exact ⟨_,eqp ▸ hq.map r t eq,hv⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages
