module

public import OAI.NumberTheory.Langlands.AG.LengthPush
public import OAI.NumberTheory.Langlands.AG.HigherAPI
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Generic
import OAI.NumberTheory.Langlands.AG.StalkFlat
import OAI.NumberTheory.Langlands.PushExact
import OAI.NumberTheory.Langlands.AG.Small
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.QC.FiniteSES

/-!
# Proof of GLengthPushAPI

For a proper map sending a generic point to a point of the same dimension,
the leading coefficient is computed by flat base change to the local ring at
the latter point; the resulting scheme is Spec of the former residue field.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] {X Y : Space k} [FTSep X] [FTSep Y]

public theorem dimPushAPI (k : Type) [Field k] : DimPushAPI k where
  iDim_map {X Y} _ _ f x := by
    have h := (FTSep.finiteType X).locallyFiniteType.locallyFiniteExpansion
    have h' := (FTSep.finiteType Y).locallyFiniteType.locallyFiniteExpansion
    exact Int.ofNat_le.mpr (ENat.toNat_le_toNat (h.dimCl_image_le h' f x)
      (h.dimCl_lt_top x).ne)
  ptDegree_pos_iff {X Y} _ _ f x := by
    have h := (FTSep.finiteType X).locallyFiniteType
    have h' := (FTSep.finiteType Y).locallyFiniteType
    rw [ptDegree_pos h h', iDim, iDim, Int.ofNat_inj]
    conv_lhs =>
      rw [← ENat.natCast_toNat (h'.locallyFiniteExpansion.dimCl_lt_top (ptMap f x)).ne,
        ← ENat.natCast_toNat (h.locallyFiniteExpansion.dimCl_lt_top x).ne, Nat.cast_inj]

attribute [local instance] dimPushAPI

section
variable [GLengthAPI k] {f : X ⟶ Y} {x : X.Pt} {y : Y.Pt}

open GLengthAPI

/-- Variant of `isPullback_ofResidue` with a localization rather than fiber. -/
lemma stalk_square (hr : Reduced X) (hx : ∀ z, x ≤ z)
    (e : ptMap f x = y) (hd : iDim y = iDim x) :
    IsPullback (ofResidue x) (Spec.map (special y ≫ residueMap f x y e)) f (ofStalk y) := by
  have w : ofResidue x ≫ f =
      Spec.map (special y ≫ residueMap f x y e) ≫ ofStalk y := by
    rw [Spec.map_comp, Category.assoc, ← ofResidue_fac, ofResidue_map]
  refine isPullback_of_app w (fun _ _ _ h _ => app_injective _ h) ?_
  intro A s ψ eq
  have hp (p) : point s p ≤ x := by
    have hy : ptMap f (point s p) ≤ y := by
      rw [ptMap_point, eq, ← ptMap_point]
      exact ptMap_ofStalk_le ..
    by_contra hn
    have := iDim_lt (dim_finite X) (lt_of_le_not_ge (hx _) hn)
    exact this.not_ge (hd.ge.trans ((iDim_le (dim_finite Y) hy).trans (iDim_map ..)))
  obtain ⟨φ,rfl⟩ := hr.residue_lift_of_isMin (fun _ _ => hx _) s hp
  refine ⟨φ,rfl,app_injective (ofStalk y) ?_⟩
  erw [← comp_app, ← w, comp_app]
  exact eq

section
open QC

omit [GLengthAPI k] in
lemma spec_length {A K L : CommAlgCat.{0} k} (hK : IsField K) (hL : IsField L)
    (φ : A ⟶ K) (ψ : K ⟶ L) (hφ : Function.Surjective φ) (h : 0 < degAlg ψ) :
    Module.length A (((push (Spec.map (φ ≫ ψ))).obj (unit _)).obj (𝟙 A))
      = (degAlg ψ : ℕ∞) := by
  have he : ofPoint (X := Spec A) (𝟙 A) = 𝟙 _ := ofPoint_app_id (𝟙 _)
  have sq : IsPullback (𝟙 _) (Spec.map (φ ≫ ψ)) (Spec.map (φ ≫ ψ))
      (ofPoint (X := Spec A) (𝟙 A)) := by
    rw [he]
    exact .of_horiz_isIso ⟨by simp⟩
  have := isIso_pushEvMap (affine_spec _) sq
  let e := (asIso (pushEvMap sq)).app (unit _)
  refine e.toLinearEquiv.length_eq.trans ?_
  let := hK.toField
  let := hL.toField
  let := φ.hom.toRingHom.toAlgebra
  let := ψ.hom.toRingHom.toAlgebra
  let := (φ ≫ ψ).hom.toRingHom.toAlgebra
  have : IsScalarTower A K L := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite K L := (degAlg_pos hK ψ).mp h
  change Module.length A L = _
  rw [Module.length_eq_of_surjective (S := A) (R := K) hφ]
  exact Module.length_eq_finrank _ _

lemma stalk_rpush [HigherAPI] (hr : Reduced X) (hx : ∀ z, x ≤ z)
    (e : ptMap f x = y) (hd : iDim y = iDim x) (n : ℕ) :
    ((rpush f n).obj (unit X)).stalkLength y = if n = 0 then ptDegree f x else 0 := by
  have sq := stalk_square hr hx e hd
  obtain ⟨iso⟩ := HigherAPI.flat sq (flat_ofStalk _) n
  rw [stalkLength, show stalkPoint y = (ofStalk y).app (𝟙 _) from (ofPoint_id _).symm]
  refine ((ev _).mapIso (iso.app (unit X))).toLinearEquiv.length_eq.trans ?_
  let ψ := residueMap f x y e
  let g := Spec.map (special y ≫ ψ)
  change Module.length (stalk y) (((rpush g n).obj (unit _)).obj (𝟙 _)) = _
  cases n with
  | zero =>
    have h := (ptDegree_pos_iff f x).mpr (by rw [e]; exact hd)
    rw [ptDegree_eq f x y e] at h
    rw [ite_eq_left rfl, ptDegree_eq f x y e]
    exact spec_length (Field.toIsField _) (Field.toIsField _) _ _ (special_surjective _) h
  | succ n =>
    rw [ite_eq_right n.succ_ne_zero]
    have ha : Affine g := affine_spec _
    exact Module.length_eq_zero_iff.mpr
      (zero_obj_subsingleton (HigherAPI.acyclicOver_affine ha _ n) _)

end

omit [GLengthAPI k] [FTSep X] in
lemma coh (X : Space k) : (QC.unit X).CohOn Set.univ := by
  apply QC.IsFinite.cohOn
  intro A _
  exact inferInstanceAs (Module.Finite A A)

section

open G

lemma unit_cycle [HigherAPI] [GPushAPI k] (hr : Reduced X) (hx : ∀ z, x ≤ z)
    (hf : Proper f) {i : ℤ} (hd : iDim x ≤ i) :
    cycle Y i (push f Set.univ (dimLE Y i) (cl _ (QC.unit X))) =
    Cy.rawPush f (if iDim x = i then Cy.gen x else 0) := by
  have h : Set.MapsTo (ptMap f) Set.univ (dimLE Y i) := fun _ _ =>
    (iDim_map ..).trans ((iDim_le (dim_finite X) (hx _)).trans hd)
  obtain ⟨d,hd'⟩ := HigherAPI.cd f
  rw [push_cl hf h (coh _), map_altSum _ (fun n hn => K0.cl_of_isZero _ (hd' n hn _))]
  let y := ptMap f x
  let z := Cy.rawPush f (if iDim x = i then Cy.gen x else 0)
  have hy : iDim y ≤ i := (iDim_map ..).trans hd
  have aux (n : ℕ) :
      cycle Y i (cl _ ((QC.rpush f n).obj (QC.unit X))) = if n = 0 then z else 0 := by
    have hc := (coh _).rpush hf h n
    rw [cycle_cl hc]
    have hv (v : Y.Pt) (hp : ¬ (v = y ∧ iDim v = i)) :
        ((QC.rpush f n).obj (QC.unit X)).cycle i v = 0 := by
      by_contra hv
      obtain ⟨hv,e⟩ := (hc.cycle_support v).mp (Finsupp.mem_support_iff.mpr hv)
      have h' : Set.MapsTo (ptMap f) Set.univ (Set.Ici y) :=
        fun _ _ => ptMap_mono f (hx _)
      have hj : y ≤ v := ((coh _).rpush hf h' n).support hv
      have := t0 Y
      exact (iDim_lt (dim_finite Y) (hj.lt_of_ne (fun E => hp ⟨E.symm,e⟩))).not_ge
        (hy.trans e.ge)
    obtain hi | hi := hy.lt_or_eq
    · have ez : z = 0 := by
        unfold z
        split
        · rename_i he
          have hs : ptDegree f x = 0 := Nat.eq_zero_of_not_pos fun hp =>
            hi.ne (((ptDegree_pos_iff ..).mp hp).trans he)
          rw [Cy.rawPush_gen, hs, Nat.cast_zero, zero_smul]
        · rw [map_zero]
      rw [ez, ite_self]
      ext v
      exact hv v (by rintro ⟨rfl,e⟩; exact hi.ne e)
    · have ei := hd.antisymm (hi.ge.trans (iDim_map f x))
      have ez : z = (ptDegree f x : ℚ) • Cy.gen y := by
        unfold z; rw [ite_eq_left ei, Cy.rawPush_gen]
      ext v
      by_cases ev : v = y
      · subst v
        rw [hc.cycle_apply hi, QC.qLength,
          stalk_rpush hr hx (show ptMap f x = y from rfl) (hi.trans ei.symm), ez]
        split <;> simp
      · rw [hv v (fun e => ev e.1), ez]
        split
        · simp [Cy.gen_of_ne ev]
        · rfl
  rw [altSum_single (fun n => by rw [aux, ite_eq_right n.succ_ne_zero]), aux, ite_eq_left rfl]

end

end

open G GLengthAPI

omit [FTSep X] in
lemma ftSep {j : X ⟶ Y} (hj : ClosedImm j) : FTSep X := by
  let := hj.affine.qcSepScheme
  exact ⟨show FiniteType (j ≫ toPt Y) from hj.finiteMap.finiteType.comp (FTSep.finiteType _)⟩

variable [GLengthExact k] [GPushAPI k] [GBasic k]
variable (red : ∀ X : Space k, [FTSep X] → ∀ s, IsClosed s → ClosedImm (X.red s).ι)
include red

@[elab_as_elim]
lemma integral_induction {i : ℤ} {motive : filt X i → Prop} (z : filt X i)
    (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (smul : ∀ (r : ℚ) a, motive a → motive (r • a))
    (integral : ∀ (W : Space k) [FTSep W] (j : W ⟶ X) (w : W.Pt),
      ClosedImm j → Reduced W → (∀ z, w ≤ z) → iDim w ≤ i →
      Set.MapsTo (ptMap j) Set.univ (dimLE X i) →
      motive (push j Set.univ _ (cl _ (QC.unit W)))) :
    motive z := by
  refine induction_filt z zero add smul ?_
  intro x hx
  let j := (redPt x).ι
  have hj : ClosedImm j := red _ _ isClosed_closure
  let := ftSep hj
  have range : Set.range (ptMap j) = closure {x} := range_red _
  obtain ⟨w,e⟩ : x ∈ Set.range (ptMap j) := by rw [range]; exact pt_le_iff.mp le_rfl
  have h z : x ≤ ptMap j z :=
    pt_le_iff.mpr (by rw [← range]; exact Set.mem_range_self _)
  have maps : Set.MapsTo (ptMap j) Set.univ (dimLE X i) :=
    fun z _ => (iDim_le (dim_finite _) (h z)).trans hx
  have hd := (ptDegree_pos_iff j w).mp (by rw [ptDegree_mono]; decide)
  rw [pointSheaf, ← push_affine hj.finiteMap.proper hj.affine maps (coh _)]
  refine integral _ j w hj (reduced_red _) (fun z => ?_) (hd.ge.trans (maps trivial)) maps
  refine hj.pt.isInducing.specializes_iff.mp ?_
  rw [e]
  exact h z

lemma cycle_push_core [HigherAPI] {f : X ⟶ Y} (hf : Proper f) {i : ℤ} (z : filt X i) :
    cycle Y i (push f (dimLE X i) (dimLE Y i) z) =
    Cy.rawPush f (cycle X i z) := by
  induction z using integral_induction (X := X) red with
  | integral W j w hj hr hw hwd maps =>
    have hjp := hj.finiteMap.proper
    rw [← push_comp hjp hf maps (mapsTo_dimLE f i),
      unit_cycle hr hw (hjp.comp hf) hwd, unit_cycle hr hw hjp hwd, Cy.rawPush_comp]
    rfl
  | _ => simp [*]

variable (k)

public theorem gLengthPushAPI [HigherAPI] : GLengthPushAPI k where
  cycle_push := cycle_push_core red
  induction_closed {X} _ {s motive} z zero add smul closed := by
    have aux (Y : Space k) [FTSep Y] (j : Y ⟶ X) (hj : ClosedImm j)
        (h : Set.MapsTo (ptMap j) Set.univ s) :
        ∀ v, motive (push j Set.univ _ v) := by
      obtain ⟨n,hn⟩ := exists_dim_le_nat (dim_finite Y)
      have hd := Set.Subset.antisymm ((dim_le_nat (dim_finite Y) _).mp hn) (Set.subset_univ _)
      rw [hd]
      intro v
      induction v using integral_induction (X := Y) red with
      | zero => rwa [map_zero]
      | add a b ha hb => rw [map_add]; exact add _ _ ha hb
      | smul r a ha => rw [map_smul]; exact smul _ _ ha
      | integral W i w hi _ _ _ maps =>
        rw [← push_comp hi.finiteMap.proper hj.finiteMap.proper maps
          (h.mono_left (Set.subset_univ _))]
        exact closed _ _ (hi.comp hj) (by rintro _ ⟨z,rfl⟩; rw [ptMap_comp]; exact h trivial)
    refine K0.induction z zero add smul ?_
    intro M hm
    let j := (X.red M.smallSupport).ι
    have hj : ClosedImm j := red _ _ hm.finite.isClosed_smallSupport
    let := ftSep hj
    have e : ptMap j '' Set.univ = M.smallSupport :=
      Set.image_univ.trans (range_red _)
    obtain ⟨v,hv⟩ := (closed_devissage hj e).2 (cl _ M)
    have maps := Set.mapsTo_iff_image_subset.mpr e.le
    change motive (cl s M)
    rw [← incl_cl hm.support ⟨hm.finite,Set.Subset.rfl⟩,
      ← hv, incl_push hj.finiteMap.proper maps hm.support]
    exact aux _ _ hj (maps.mono_right hm.support) v

end OAI.NumberTheory.Langlands.AG
