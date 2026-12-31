module

public import OAI.NumberTheory.Langlands.AG.Bev.Cuts
public import OAI.NumberTheory.Langlands.StalkSmooth
public import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.Reduced
import OAI.NumberTheory.Langlands.AG.StalkFlat
import OAI.NumberTheory.Langlands.AG.BundleDesc
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.RingTheory.Langlands.IsRegularLocalRing.Local
import OAI.NumberTheory.Langlands.Submodule
import OAI.NumberTheory.Langlands.IsBCTensor
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Algebra.Module.SpanRankOperations

/-! # Bev: local geometry

We prove vector-bundle rank of the conormal by regular local rings,
without coordinates or differentials.
-/

/-! ## Local algebra: generator counts -/

namespace OAI.NumberTheory.Langlands.AG.Bev

open Function IsLocalRing

variable {R S : Type} [CommRing R] [CommRing S]

private lemma gen_comap [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) (hf : Surjective f) (J : Ideal S) :
    (J.comap f).spanFinrank ≤ J.spanFinrank + (RingHom.ker f).spanFinrank := by
  obtain ⟨s, ns, hs⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank J.fg_of_isNoetherianRing
  obtain ⟨t, nt, ht⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (RingHom.ker f).fg_of_isNoetherianRing
  choose g hg using show Surjective f from hf
  let u := g '' (s : Set S)
  have hu : (Ideal.span u).map f = J := by
    rw [Ideal.map_span, Set.image_image, show _ = id from funext hg, Set.image_id]
    exact hs
  have e : J.comap f = Ideal.span (u ∪ (t : Set R)) := by
    change Ideal.span (t : Set R) = _ at ht
    rw [← hu, Ideal.comap_map_of_surjective f hf, Ideal.span_union, ht]
    rfl
  rw [e, ← ns, ← nt]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite
    ((s.finite_toSet.image g).union t.finite_toSet)).trans ?_
  refine (Set.ncard_union_le ..).trans ?_
  rw [Set.ncard_coe_finset]
  exact Nat.add_le_add_right (by simpa using Set.ncard_image_le (f := g) s.finite_toSet) _


public lemma gen_le [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) (hf : Surjective f) :
    (maximalIdeal R).spanFinrank ≤ (maximalIdeal S).spanFinrank + (RingHom.ker f).spanFinrank := by
  have := IsLocalHom.of_surjective f hf
  simpa only [maximalIdeal_comap] using gen_comap f hf (maximalIdeal S)

open IsRegularLocalRing RingTheory.Langlands.IsRegularLocalRing

public lemma gen_ker [IsRegularLocalRing R] [IsRegularLocalRing S] (f : R →+* S)
    (hf : Surjective f) (r : ℕ) (hd : ringKrullDim R = ringKrullDim S + r) :
    (RingHom.ker f).spanFinrank = r := by
  induction r generalizing R with
  | zero =>
    have := isDomain R
    rw [(RingHom.injective_iff_ker_eq_bot _).mp
      (injective_of_dim_le f hf (by simp [hd])), Submodule.spanFinrank_bot]
  | succ r ih =>
    have hm : (maximalIdeal R).spanFinrank = (maximalIdeal S).spanFinrank + (r+1) := by
      rwa [← Nat.cast_inj (R := WithBot ℕ∞), Nat.cast_add,
        spanFinrank_maximalIdeal, spanFinrank_maximalIdeal]
    have hlt : ringKrullDim S < ringKrullDim R := by
      rw [← spanFinrank_maximalIdeal, ← spanFinrank_maximalIdeal, Nat.cast_lt]
      omega
    obtain ⟨x,hx,hx',hz⟩ := exists_ker_param f hf hlt
    obtain ⟨reg,eq⟩ := quotient hx hx'
    have hk : Ideal.span {x} ≤ RingHom.ker f := (Ideal.span_singleton_le_iff_mem _).mpr hz
    let g := Ideal.Quotient.lift (Ideal.span {x}) f (fun _ hy => hk hy)
    have hg : Surjective g := Ideal.Quotient.lift_surjective_of_surjective _ _ hf
    have hd' : ringKrullDim (R ⧸ Ideal.span {x}) = ringKrullDim S + r := by
      rw [← spanFinrank_maximalIdeal, ← spanFinrank_maximalIdeal, ← Nat.cast_add, Nat.cast_inj]
      rw [← spanFinrank_maximalIdeal, ← spanFinrank_maximalIdeal, ← Nat.cast_add_one, Nat.cast_inj] at eq
      omega
    have hp : (Ideal.span {x}).spanFinrank = 1 := Submodule.spanFinrank_singleton
      (by rintro rfl; exact hx' (zero_mem _))
    apply le_antisymm
    · have h := gen_comap (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
        (RingHom.ker g)
      rw [Ideal.mk_ker, ih g hg hd', hp] at h
      exact h
    · have := gen_le f hf
      omega

end OAI.NumberTheory.Langlands.AG.Bev

/-! ## Stalk dimension formula and unique generic when domain -/

namespace OAI.NumberTheory.Langlands.AG.Bev

open _root_.CategoryTheory Space Order

variable {k : Type} [Field k] {X : Space k} [IsScheme X]

private lemma stalk_order (x : X.Pt) :
    Nonempty (PrimeSpectrum (stalk x) ≃o Set.Iic x) := by
  let f : (Spec (stalk x)).Pt → Set.Iic x :=
    fun p ↦ ⟨_, ptMap_ofStalk_le x p⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ e ↦ (ofStalk_embedding x).injective (congrArg Subtype.val e), fun y ↦ ?_⟩
    obtain ⟨z,e⟩ := (range_ptMap_ofStalk x).symm.subset y.2
    exact ⟨z, Subtype.ext e⟩
  exact ⟨(ptSpecOrder _).symm.trans
    { toEquiv := .ofBijective f bij
      map_rel_iff' := (ofStalk_embedding x).isInducing.specializes_iff }⟩

public lemma least_of_domain (x : X.Pt) [IsDomain (stalk x)] :
    ∃ y ≤ x, ∀ z ≤ x, y ≤ z := by
  obtain ⟨e⟩ := stalk_order x
  exact ⟨e ⊥, (e ⊥).2, fun z hz ↦ e.le_symm_apply.mp
    (show ⊥ ≤ e.symm ⟨z,hz⟩ from bot_le)⟩

private lemma dim_height (x : X.Pt) : ringKrullDim (stalk x) = height x := by
  rw [height_eq_krullDim_Iic]
  exact krullDim_eq_of_orderIso (stalk_order x).some

omit [IsScheme X] in
private lemma hmon (ht : LocallyFiniteType (toPt X)) :
    Monotone (fun x : X.Pt ↦ height x + dimCl x) := by
  have h := ht.locallyFiniteExpansion
  intro x y le
  dsimp
  by_cases hyx : y ≤ x
  · exact add_le_add (height_mono le) (coheight_anti hyx)
  have hxy : x < y := lt_of_le_not_ge le hyx
  clear le hyx
  suffices ∀ n : ℕ, dimCl x ≤ dimCl y + n → _ by
    obtain ⟨n,e⟩ := ENat.ne_top_iff_exists.mp (h.dimCl_lt_top x).ne
    exact this n (e.ge.trans le_add_self)
  intro n
  induction n generalizing x y with
  | zero =>
    intro hle
    rw [Nat.cast_zero, add_zero] at hle
    exact add_le_add (height_mono hxy.le) hle
  | succ n ih =>
    intro hle
    rw [Nat.cast_add_one, ← add_assoc] at hle
    by_cases hcov : x ⋖ y
    · rw [h.dimCl_covBy hcov, add_comm _ 1, ← add_assoc]
      exact add_le_add_left (height_add_one_le hxy) _
    obtain ⟨z,hxz,hzy⟩ := (not_covBy_iff hxy).mp hcov
    refine le_trans (ih hxz (hle.trans ?_)) (ih hzy ?_)
    · rw [add_right_comm]
      exact add_le_add_left (coheight_add_one_le hzy) _
    · exact (ENat.addLECancellable_natCast 1).add_le_add_iff_right.mp
        ((coheight_add_one_le hxz).trans hle)

public lemma dim_le_stalk (ht : LocallyFiniteType (toPt X)) {x y : X.Pt} (le : x ≤ y) :
    (dimCl x : WithBot ℕ∞) ≤ ringKrullDim (stalk y) + dimCl y := by
  rw [dim_height, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact le_trans le_add_self (hmon ht le)

public lemma dim_eq_stalk (ht : LocallyFiniteType (toPt X)) {d : ℕ} (hd : PureDim X d)
    (y : X.Pt) : ringKrullDim (stalk y) + dimCl y = d := by
  have := pt_quasiSober X
  apply le_antisymm
  · refine le_trans ?_ hd.dim_le
    have : Nonempty X.Pt := ⟨y⟩
    rw [dim_height, ← WithBot.coe_add, dim,
      krullDim_eq_iSup_height_add_coheight_of_nonempty, WithBot.coe_le_coe]
    exact le_iSup (fun x : X.Pt ↦ height x + coheight x) y
  obtain ⟨x,hx,hxy⟩ := pt_exists_isMin y
  have h := dim_le_stalk ht hxy
  rwa [hd x hx, WithBot.coe_natCast] at h

end OAI.NumberTheory.Langlands.AG.Bev

/-! ## Constant fiber-dimension criterion over a reduced finite-type base -/

namespace OAI.NumberTheory.Langlands.AG.Bev
open _root_.CategoryTheory Space QC
open IsLocalRing

variable {k : Type} [Field k] {X : Space k}

private lemma fiber_local (Q : QC X) {A : CommAlgCat.{0} k} [IsLocalRing A] (x : X A)
    {M : Type} [AddCommGroup M] [Module A M] (N : Submodule A M) (fg : N.FG)
    (e : N ≃ₗ[A] Q.obj x) :
    Q.fiberRank (point x (closedPoint A)) = N.spanFinrank := by
  let φ : A ⟶ CommAlgCat.of k (ResidueField A) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (ResidueField A))
  have hp : primeMap φ ⊥ = closedPoint A := by
    ext a
    exact residue_eq_zero_iff a
  rw [← hp, ← point_map, fiberRank_field]
  have i := (LinearEquiv.baseChange A (ResidueField A) _ _ e).trans
    (IsBC.fromTensor (R := A) (S := ResidueField A) (Q.isBC φ (rfl : X.map φ x = _)))
  rw [← i.finrank_eq, Module.finrank_eq_spanFinrank_of_free]
  exact TensorProduct.spanFinrank_top_eq_of_residueField N fg

private lemma free_local {Q : QC X} (h : Q.IsFinite)
    {r : ℕ} (hr : ∀ t, Q.fiberRank t = r)
    {A : CommAlgCat.{0} k} [IsLocalRing A] [IsReduced A] (x : X A) :
    Module.Free A (Q.obj x) := by
  have := h x
  have fg : (⊤ : Submodule A (Q.obj x)).FG := Module.Finite.fg_top
  obtain ⟨s,ns,hs⟩ := fg.exists_span_finset_card_eq_spanFinrank
  rw [← fiber_local Q x _ fg Submodule.topEquiv, hr] at ns
  let v : s → Q.obj x := fun j ↦ j.1
  have span : ⊤ ≤ Submodule.span A (Set.range v) := by
    simpa [v] using hs.ge
  apply Module.Free.of_basis (Module.Basis.mk ?_ span)
  rw [Fintype.linearIndependent_iff]
  intro f hf j
  apply IsNilpotent.eq_zero
  rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
  intro P hP
  let p : PrimeSpectrum A := ⟨P,hP⟩
  let B := residueAlg p
  let φ : A ⟶ B := toResidue p
  let y := X.map φ x
  let u := Q.mapL φ (rfl : X.map φ x = y)
  have ind : LinearIndependent B (fun j ↦ u (v j)) := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · rw [← (Q.isBC φ (rfl : X.map φ x = y)).spanMap_top, spanMap_le]
      apply le_trans span
      rw [Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨j,rfl⟩
    · rw [Fintype.card_coe, ns]
      exact (hr (point y ⊥)).symm.trans (fiberRank_field Q y)
  have hz : φ.hom (f j) = 0 := by
    refine Fintype.linearIndependent_iff.mp ind (fun j ↦ φ.hom (f j)) ?_ j
    have hu : u (∑ j, f j • v j) = 0 := by rw [hf, map_zero]
    simpa only [map_sum, u.map_smulₛₗ] using! hu
  change f j ∈ p.asIdeal
  rw [← primeMap_toResidue p ⊥]
  exact hz

private lemma rank_of_fiber [IsScheme X] (ht : LocallyFiniteType (toPt X))
    (hred : Reduced X) {Q : QC X} (h : Q.IsFinite)
    {r : ℕ} (hr : ∀ t, Q.fiberRank t = r) : Q.HasRank r := by
  suffices b : Q.IsBundle from (b.hasRank_iff _).mpr hr
  apply isBundle_of_chart
  intro A x hx
  have := hx.isReduced hred
  have := ht.finiteType_chart hx
  have := Algebra.FiniteType.isNoetherianRing k A
  have := h x
  have fp := Module.finitePresentation_of_finite A (Q.obj x)
  refine ⟨this, Module.projective_of_localization_maximal ?_⟩
  intro P hP
  let p : PrimeSpectrum A := ⟨P,hP.isPrime⟩
  have : IsReduced (atAlg p) := isReduced_localizationPreserves P.primeCompl _ inferInstance
  have := free_local h hr (X.map (toAt p) x)
  have : Module.Free (atAlg p) (LocalizedModule P.primeCompl (Q.obj x)) := Module.Free.of_equiv
    ((IsBC.fromTensor (Q.isBC (toAt p) (rfl : X.map _ x = _))).symm.trans
      (LocalizedModule.isBaseChange _ _).equiv)
  exact inferInstanceAs (Module.Projective (atAlg p) _)

end OAI.NumberTheory.Langlands.AG.Bev

/-! ## Conormal rank -/

namespace OAI.NumberTheory.Langlands.AG.Bev
open _root_.CategoryTheory Space QC

variable {k : Type} [Field k] {C Z : Space k} [IsScheme C] [IsScheme Z] {i : C ⟶ Z}

public lemma stalk_pb (hi : ClosedImm i) (x : C.Pt) :
    IsPullback (ofStalk x) (Spec.map (stalkMap i x _ le_rfl)) i (ofStalk (ptMap i x)) := by
  refine .mk' (ofStalk_map _ _ _ _).symm (fun _ _ _ h _ ↦ (cancel_mono _).mp h) ?_
  intro T a b e
  have h q : ptMap a q ≤ x := by
    apply hi.pt.isInducing.specializes_iff.mp
    rw [← ptMap_comp, e, ptMap_comp]
    exact ptMap_ofStalk_le ..
  obtain ⟨l,rfl⟩ := exists_lift_ofStalk _ _ h
  refine ⟨l, rfl, (cancel_mono (ofStalk _)).mp ?_⟩
  rw [Category.assoc, ofStalk_map, ← Category.assoc, e]

public lemma stalk_surj (hi : ClosedImm i) (x : C.Pt) :
    Function.Surjective (stalkMap i x _ le_rfl) :=
  (closedImm_spec _).mp (hi.base (stalk_pb hi x))

omit [IsScheme C] in
public lemma Cuts.injective {Q : QC Z} {m : Q ⟶ unit Z} (h : Cuts i m) {A} {z : Z A}
    (hz : Flat (ofPoint z)) : Function.Injective (m.app z) := by
  have hm := h.mono
  have := ev_leftExact_flat hz
  exact (ModuleCat.mono_iff_injective _).mp ((ev z).map_mono m)

private lemma reduced_pt : Reduced (pt k) := by
  intro A x
  rw [mem_red]
  exact FLocal.of_forall (fun _ => ⟨baseAlg k, inferInstanceAs (IsReduced k), (),
    fun _ => trivial, fromBase _, rfl⟩)

public lemma Cuts.rank {Q : QC Z} {m : Q ⟶ unit Z} (h : Cuts i m) (hC : Smooth (toPt C))
    (hZ : Smooth (toPt Z)) {c r : ℕ} (dc : PureDim C c) (dz : PureDim Z (c+r)) :
    ((QC.pull i).obj Q).HasRank r := by
  have tc := hC.locallyFinitePresentation.locallyFiniteType
  have tz := hZ.locallyFinitePresentation.locallyFiniteType
  apply rank_of_fiber tc (hC.reduced reduced_pt) ((h.finite tz).pull i)
  intro x
  let y := ptMap i x
  let z := stalkPoint y
  have := hC.regular x
  have := hZ.regular y
  have := h.defines.mono
  rw [QC.fiberRank_pull]
  change Q.fiberRank y = _
  rw [← point_stalkPoint_closed y]
  change Q.fiberRank (point z _) = _
  rw [fiber_local Q z ((imageIdeal m).val z) (IsNoetherian.noetherian _)
      (LinearEquiv.ofInjective (m.appL z) (h.injective (flat_ofStalk y))).symm,
    h.defines.val_ker z (stalk_pb h.closedImm x)]
  apply gen_ker _ (stalk_surj h.closedImm x)
  have eq : dimCl y = dimCl x :=
    tc.locallyFiniteExpansion.dimCl_mono tz.locallyFiniteExpansion i x
  have can : AddLECancellable (dimCl x : WithBot ℕ∞) := by
    obtain ⟨n,e⟩ := ENat.ne_top_iff_exists.mp (tc.locallyFiniteExpansion.dimCl_lt_top x).ne
    exact e ▸ (ENat.addLECancellable_natCast n).withBot
  have e : ringKrullDim (stalk y) + dimCl x = ringKrullDim (stalk x) + r + dimCl x := by
    rw [add_right_comm _ (r : WithBot ℕ∞), dim_eq_stalk tc dc, ← eq, dim_eq_stalk tz dz, Nat.cast_add]
  exact le_antisymm (can.add_le_add_iff_right.mp e.le) (can.add_le_add_iff_right.mp e.ge)

end OAI.NumberTheory.Langlands.AG.Bev
