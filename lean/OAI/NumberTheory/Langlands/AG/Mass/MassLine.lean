module

public import Mathlib.Topology.NoetherianSpace
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.Mass.MassEval
public import OAI.NumberTheory.Langlands.AG.LineCut

/-!
# Principal cuts force isolated images
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Mass

open _root_.CategoryTheory Space

variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable [ChowBM k] [Biv (Space k)] [ChowModelAPI k] [CycleAPI k]
variable [Orientation k] [FlatAPI k]
variable [Good X] [Good Y]
variable [Good (pt k)] {f : X ⟶ Y}

lemma specializes_cycle (α : Op f) (x : pt k ⟶ X) (hx : IsOpen ({bpt x} : Set X.Pt))
    (ne : α.localDegree x ≠ 0)
    (c : Cy Y) (zero : Cy.classMap Y c = 0) (hc : bpt (x ≫ f) ∈ Cy.carrier c) :
    ∃ t ∈ Cy.carrier c, bpt (x ≫ f) ∈ closure {t} ∧ t ≠ bpt (x ≫ f) := by
  by_contra! e
  let y := bpt (x ≫ f)
  have mem : y ∈ c.support := by
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hc
    obtain ⟨mt,ht⟩ := Set.mem_iUnion.mp ht
    unfold y
    exact e t (Cy.supported_carrier c mt) ht ▸ mt
  let d := massAt (bpt x) ∘ₗ α.eval
  have h : d (Cy.classMap Y c) = 0 := by rw [zero,map_zero]
  rw [Cy.as_sum c,map_sum,map_sum,Finset.sum_eq_single_of_mem y mem, map_smul, map_smul,
    Cy.classMap_gen, smul_eq_mul] at h
  · have hx0 := (mul_eq_zero.mp h).resolve_left (Finsupp.mem_support_iff.mp mem)
    exact ne ((mass_bpt _ _ hx).symm.trans (mul_eq_zero_of_right _ hx0))
  intro t ht ty
  have := mass_vanish α hx t (fun hy => ty (e t (Cy.supported_carrier c ht) hy))
  rw [map_smul,map_smul,Cy.classMap_gen,LinearMap.comp_apply,this,smul_zero]

variable [ChernAPI k] [EulerAPI k] [LineCutAPI k]

lemma minimal (α : Op f) (x : pt k ⟶ X) (hx : IsOpen ({bpt x} : Set X.Pt))
    (ne : α.localDegree x ≠ 0)
    (sep : ∀ a : Y.Pt, ¬ bpt (x ≫ f) ≤ a →
      ∃ s : (QC.unit Y).Sec, a ∉ s.zeroSet ∧ bpt (x ≫ f) ∈ s.zeroSet)
    (a : Y.Pt) (ha : a ≤ bpt (x ≫ f)) : a = bpt (x ≫ f) := by
  have ec : chern (QC.unit Y) 1 = 0 := by
    -- as SupMul.SupEuler
    have e : c1 ((QC.Line.one Y).mul (QC.Line.one Y)) = c1 (QC.Line.one Y) :=
      c1_iso (QC.tensorLid _)
    rw [c1_mul] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  have rk : (QC.unit Y).HasRank 1 := (QC.Line.one Y).isLine
  have := CycleAPI.t0 Y
  induction a using (measure (fun t : Y.Pt => (iDim t).toNat)).wf.induction with
  | h a IH =>
    by_contra e
    obtain ⟨s,hs,hb⟩ := sep a fun h => e (le_antisymm ha h)
    have carrier := (LineCutAPI.positive rk hs).2
    have mem : bpt (x ≫ f) ∈ Cy.carrier (Cy.eCut s (Cy.gen a)) := by
      rw [carrier]; exact ⟨pt_le_iff.mp ha,hb⟩
    obtain ⟨t,ht,h,hn⟩ := specializes_cycle α x hx ne _ (by
      rw [Cy.classMap_eCut rk, ec, Op.eval, Op.zero_act,LinearMap.zero_apply]) mem
    rw [carrier] at ht
    have lt : a < t := lt_of_le_of_ne (pt_le_iff.mpr ht.1) (fun he => hs (he.symm ▸ ht.2))
    refine hn (IH t ?_ (pt_le_iff.mpr h))
    have := iDim_lt (CycleAPI.dim_finite Y) lt
    have := iDim_nonneg t
    change (iDim t).toNat < (iDim a).toNat
    omega

def TracksAt (y : pt k ⟶ Y) : Prop :=
  ∀ (W : Space k) [Good W] {f : W ⟶ Y} (α : Op f) (x : pt k ⟶ W), x ≫ f = y →
    IsOpen ({bpt x} : Set W.Pt) → α.localDegree x ≠ 0 → IsOpen ({bpt y} : Set Y.Pt)

omit [ChernAPI k] [EulerAPI k] [LineCutAPI k] in
lemma transfer [Good Z] (z : pt k ⟶ Z) (i : Z ⟶ Y) (hi : IsOpenMap (ptMap i))
    (mono : ∀ {W : Space k} (f : W ⟶ Y), Function.Injective (ptMap (pb.fst f i)))
    (tr : TracksAt z) : TracksAt (z ≫ i) := by
  intro W _ f α x e hx ne
  have t := pb.isPullback f i
  let a := pb.lift x z e
  have := ((BRep.of_good _).base t).source
  have oa : IsOpen ({bpt a} : Set _) := by
    rw [← Set.preimage_image_eq {bpt a} (mono f), Set.image_singleton, ← bpt_comp, pb.lift_fst]
    exact hx.preimage (continuous_ptMap _)
  rw [bpt_comp, ← Set.image_singleton]
  refine hi _ (tr _ (α.base t) a (pb.lift_snd ..) oa ?_)
  rwa [degree_base _ _ (open_iso oa), pb.lift_fst]

open TopologicalSpace

lemma of_sep [NoetherianSpace Y.Pt] [QuasiSober Y.Pt] (y : pt k ⟶ Y)
    (sep : ∀ a : Y.Pt, ¬ bpt y ≤ a →
      ∃ s : (QC.unit Y).Sec, a ∉ s.zeroSet ∧ bpt y ∈ s.zeroSet) :
    TracksAt y := by
  intro W _ f α x e hx ne
  subst y
  let b := bpt (x ≫ f)
  obtain ⟨S,hS,cl,irr,eq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_univ (X := Y.Pt))
  have oc : IsClosed (⋃ t ∈ {t ∈ S | b ∉ t}, t) :=
    (hS.sep _).isClosed_biUnion fun t ht => cl _ ht.1
  convert! oc.isOpen_compl
  ext a
  simp only [Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro rfl' ⟨t,⟨_,h⟩,ha⟩
    subst a; exact h ha
  intro h
  obtain ⟨t,ht,ha⟩ := Set.mem_sUnion.mp (eq ▸ Set.mem_univ a)
  have hb : b ∈ t := by_contra fun hn => h ⟨t,⟨ht,hn⟩,ha⟩
  have g := ((irr t ht).isGenericPoint_genericPoint (cl t ht)).def
  rw [← g] at hb ha
  rwa [minimal α x hx ne sep _ (pt_le_iff.mpr hb), (massAt_point_closed _).closure_eq] at ha

end OAI.NumberTheory.Langlands.AG.Mass
